struct Node { tag: u32, a: u32, b: u32, c: u32, loose: u32 }
@group(0) @binding(0) var<storage, read> dag: array<Node>;
@group(0) @binding(1) var<storage, read> roots: array<u32>;
@group(0) @binding(2) var<storage, read_write> output: array<u32>;

// A lane owns its entire output. A capped walk publishes only the fallback tag.
@compute @workgroup_size(32)
fn main(@builtin(global_invocation_id) id: vec3u) {
  if id.x >= arrayLength(&roots) { return; }
  let root = roots[id.x];
  let base = 515u * id.x;
  output[base] = root;
  output[base + 1] = 0xffffffffu;
  output[base + 2] = 0u;
  let term = dag[root];
  var todo: array<vec2u,64>;
  let body = select(dag[term.a].b, term.b, term.tag == 5u);
  todo[0] = vec2u(body,0u);
  var top = 1u;
  var count = 0u;
  for (var steps = 0u; steps <= 8192u; steps++) {
    if top == 0u {
      output[base + 2] = steps;
      output[base + 1] = count;
      return;
    }
    top--;
    let position = todo[top];
    let node = dag[position.x];
    let depth = position.y;
    if node.loose <= depth { continue; }
    if node.tag == 1u {
      if count == 512u { return; }
      output[base + 3 + count] = select(node.a - 1u, 0x80000000u | depth, node.a == depth);
      count++;
      continue;
    }
    if top + 3u > 64u { return; }
    if node.tag != 6u {
      todo[top] = vec2u(node.b, depth + select(1u,0u,node.tag == 2u));
      top++;
    }
    if node.tag == 5u {
      todo[top] = vec2u(node.c,depth);
      top++;
    }
    todo[top] = vec2u(node.a,depth);
    top++;
  }
}
