import Foundation
import Metal

let args = CommandLine.arguments
guard args.count >= 3, let device = MTLCreateSystemDefaultDevice(),
      let queue = device.makeCommandQueue() else {
    fatalError("expected a Metal device, probe source and input traces")
}
let program = try device.makeLibrary(source: String(contentsOfFile: args[1], encoding: .utf8), options: nil)
let pipeline = try device.makeComputePipelineState(function: program.makeFunction(name:"route")!)

func now() -> UInt64 { DispatchTime.now().uptimeNanoseconds }

@inline(never)
func cpu(_ p: UnsafePointer<UInt64>, _ count: Int, _ out: UnsafeMutablePointer<UInt32>) {
    for i in 0..<count {
        let row = p.advanced(by:i*8)
        var found: UInt32 = 6
        for j in 0..<Int(row[7] & 0xffffffff) {
            if row[0] == row[1+j] {
                found = UInt32(j)
                break
            }
        }
        out[i] = found
    }
}

func run(_ file: String) throws -> [String:Any] {
    let raw = try Data(contentsOf:URL(fileURLWithPath:file))
    let n = raw.count / 64
    precondition(n > 0 && n*64 == raw.count)
    let start = now()
    let data = raw.withUnsafeBytes { bytes in
        device.makeBuffer(bytes:bytes.baseAddress!,length:raw.count,options:.storageModeShared)!
    }
    let results = device.makeBuffer(length:n*4,options:.storageModeShared)!
    let cpuResult = UnsafeMutablePointer<UInt32>.allocate(capacity:n)
    defer { cpuResult.deallocate() }
    let p = data.contents().assumingMemoryBound(to:UInt64.self)
    let q = results.contents().assumingMemoryBound(to:UInt32.self)
    let setup = now()-start
    var histogram = [Int](repeating:0,count:7)
    for i in 0..<n {
        let length = Int(p[i*8+7] & 0xffffffff)
        precondition((1...6).contains(length))
        histogram[length]+=1
    }
    let fast = UnsafeMutablePointer<UInt32>.allocate(capacity:n)
    defer { fast.deallocate() }
    var arm:[UInt64]=[], multi:[UInt64]=[], validation:[UInt64]=[]
    var native:[UInt64]=[], metal:[UInt64]=[], kernel:[UInt64]=[]
    let width = MTLSize(width:n,height:1,depth:1)
    let group = MTLSize(width:min(256,pipeline.maxTotalThreadsPerThreadgroup),height:1,depth:1)
    for trial in 0..<23 {
        let t = now()
        cpu(p,n,cpuResult)
        let scalarEnd = now()
        hl_batch(p,UInt(n),fast)
        let armEnd = now()
        for i in 0..<n { precondition(fast[i] == cpuResult[i]) }
        let parallelStart = now()
        DispatchQueue.concurrentPerform(iterations:8) { shard in
            let base = n*shard/8, end = n*(shard+1)/8
            hl_batch(p.advanced(by:base*8), UInt(end-base), fast.advanced(by:base))
        }
        let before = now()
        let cmd = queue.makeCommandBuffer()!
        let encoder = cmd.makeComputeCommandEncoder()!
        encoder.setComputePipelineState(pipeline)
        encoder.setBuffer(data,offset:0,index:0)
        encoder.setBuffer(results,offset:0,index:1)
        encoder.dispatchThreads(width,threadsPerThreadgroup:group)
        encoder.endEncoding()
        cmd.commit()
        cmd.waitUntilCompleted()
        let end = now()
        precondition(cmd.status == .completed)
        if trial >= 2 {
            native.append(scalarEnd-t)
            arm.append(armEnd-scalarEnd)
            multi.append(before-parallelStart)
            metal.append(end-before)
            kernel.append(UInt64(1e9 * (cmd.gpuEndTime - cmd.gpuStartTime)))
        }
        for i in 0..<n {
            precondition(q[i]==cpuResult[i] && q[i]==UInt32(p[i*8+7]>>32) && fast[i]==q[i])
        }
        if trial >= 2 { validation.append(now()-end) }
    }
    let hits=(0..<n).filter{q[$0] != 6}.count
    precondition(hits>0 && hits<n)
    let poisoned = min(128,n)
    for i in 0..<poisoned { q[i]=(q[i]+1)%7 }
    let rejected=(0..<n).filter{ q[$0] != cpuResult[$0] }.count
    precondition(rejected==poisoned)
    return ["device":device.name,"case":URL(fileURLWithPath:file).deletingPathExtension().lastPathComponent,
            "rows":n,"hits":hits,"lengths":histogram,"setupNs":setup,"rejected":rejected,
            "cpuNs":native,"asmNs":arm,"asm8Ns":multi,"compareNs":validation,"metalNs":metal,"gpuNs":kernel]
}
let rows = try args.dropFirst(2).map{try run($0)}
let encoded = try JSONSerialization.data(withJSONObject:rows,options:[.prettyPrinted,.sortedKeys])
FileHandle.standardOutput.write(encoded)
