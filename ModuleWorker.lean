import ConLeche.Frontend.Olean.Records
import HyperLean.Session
import Lean.Data.Json
import Std.Async.System

open HyperLean ConLeche ConLeche.Driver ConLeche.Frontend ConLeche.Cached

structure Request where
  op : String
  parent : Nat
  fragment : String
  deriving Lean.FromJson

abbrev Sessions := Std.HashMap Nat Session

private def reply (ok : Bool) (scope elapsed : Nat) (status : String) : IO Unit := do
  IO.println (Lean.Json.mkObj [("ok",.bool ok),("handle",Lean.toJson scope),
    ("status",.str status),("elapsedNs",Lean.toJson elapsed)]).compress
  (← IO.getStdout).flush

private def serve (base : Session) : IO Unit := do
  let stdin ← IO.getStdin
  let mut states : Sessions := ({} : Sessions).insert 0 base
  let mut next := 1
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let start ← IO.monoNanosNow
    let .ok request := (Lean.Json.parse line).bind (Lean.fromJson? (α := Request)) |
      reply false 0 0 "malformed"
      continue
    let id := request.parent
    let some parent := states[id]? |
      reply false id 0 "unknown"
      continue
    if request.op == "drop" && id != 0 then
      states := states.erase id
      reply true id 0 "dropped"
      continue
    let bytes := request.fragment.toUTF8
    if bytes.size > 16777216 then
      reply false id 0 "too-large"
      continue
    if request.op == "check" then
      if parent.test bytes then
        reply true id ((← IO.monoNanosNow) - start) "checked"
      else
        reply false id ((← IO.monoNanosNow) - start) "refused"
    else if request.op == "fork" && states.size < 65 then
      match parent.child bytes with
      | none => reply false id ((← IO.monoNanosNow) - start) "refused"
      | some child =>
        states := states.insert next child
        reply true next ((← IO.monoNanosNow) - start) "forked"
        next := next + 1
    else reply false id 0 "unavailable"

def main (args : List String) : IO UInt32 := do
  let [path, moduleName, workers, action] := args | return 2
  let some n := workers.toNat? | return 2
  if n == 0 || n > 64 || (action != "serve" && action != "check") then return 2
  Std.Async.System.setEnvVar "LEAN_ABORT_ON_NONLINEAR" "1"
  Std.Async.System.setEnvVar "LEAN_ABORT_ON_PANIC" "1"
  let start ← IO.monoNanosNow
  let some target := Olean.parseModName moduleName | return 2
  let .ok records ← Olean.readOleansFull (μ := IO) [System.FilePath.mk path] #[target] none n |
    reply false 0 0 "parse"
    return 1
  if records.isEmpty then
    reply false 0 0 "empty"
    return 1
  let .ok pre := builtinPreludeE | return 3
  let ds := preparePrelude pre records
  let jobs ← Jobs.build ds
  let indexed ← IO.monoNanosNow
  let (_, result) ← checkPool .verified maxNatSizeDefault (← IO.getStderr) .off 0 n jobs
  let .ok ⟨evidence⟩ := result |
    reply false 0 0 "refused"
    return 1
  let session : Session := ⟨jobs.I.I, .checked jobs evidence⟩
  let done ← IO.monoNanosNow
  IO.println (Lean.Json.mkObj [("ok",.bool true),("status",.str "ready"),("handle",Lean.toJson 0),
    ("records",Lean.toJson records.size), ("prepared",Lean.toJson ds.size),
    ("parseIndexNs",Lean.toJson (indexed-start)),("verifyNs",Lean.toJson (done-indexed))]).compress
  (← IO.getStdout).flush
  if action == "serve" then serve session
  return 0
