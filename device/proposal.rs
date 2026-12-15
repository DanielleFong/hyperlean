// One stream per candidate. The original DAG and argument are never mutated.
// A high bit means substitute the argument lifted under this many binders.
const LIMIT: usize = 512;
const ROW: usize = LIMIT + 3;

fn propose(dag: &[[u32; 5]], root: u32, out: &mut [u32]) {
    out[0] = root;
    out[1] = u32::MAX;
    out[2] = 0;
    let [tag, a, b, _, _] = dag[root as usize];
    let body = if tag == 5 { b } else { dag[a as usize][2] };
    let mut stack = [(0, 0); 64];
    stack[0] = (body, 0);
    let mut top = 1;
    let mut edits = 0;
    let mut visits = 0;
    while top > 0 {
        visits += 1;
        if visits > 8192 {
            return;
        }
        top -= 1;
        let (id, depth) = stack[top];
        let [tag, a, b, c, range] = dag[id as usize];
        if range <= depth {
            continue;
        }
        if tag == 1 {
            if edits == LIMIT {
                return;
            }
            out[3 + edits] = if a == depth {
                0x80000000 | depth
            } else {
                a - 1
            };
            edits += 1;
            continue;
        }
        if top + 3 > stack.len() {
            return;
        }
        if tag != 6 {
            stack[top] = (b, depth + u32::from(tag != 2));
            top += 1;
        }
        if tag == 5 {
            stack[top] = (c, depth);
            top += 1;
        }
        stack[top] = (a, depth);
        top += 1;
    }
    out[2] = visits;
    out[1] = edits as u32;
}

// The host supplies disjoint, aligned arrays of validated lengths in WASM memory.
#[no_mangle]
pub unsafe extern "C" fn produce(
    ptr: *const [u32; 5],
    nodes: usize,
    ids: *const u32,
    n: usize,
    dst: *mut u32,
) {
    let dag = std::slice::from_raw_parts(ptr, nodes);
    let roots = std::slice::from_raw_parts(ids, n);
    let output = std::slice::from_raw_parts_mut(dst, n * ROW);
    for (&root, out) in roots.iter().zip(output.chunks_exact_mut(ROW)) {
        propose(dag, root, out);
    }
}
