import HyperLean.Session

/- A persistent radix tree of checked fragments. The path to a child is
   part of its type. The directory is only an accelerator for siblings.
   Neither a digest nor a client assertion can construct a checked edge. -/
namespace HyperLean.Fragments

inductive Tree : Cache → Type where
  | empty {s} : Tree s
  | split {s} (zero one : Tree s) : Tree s
  | edge {s} (bytes : ByteArray) (next : Cache) (valid : fork s bytes = some next)
      (children : Tree next) (rest : Tree s) : Tree s

structure Edge (s : Cache) (bytes : ByteArray) where
  next : Cache
  valid : fork s bytes = some next
  children : Tree next

variable {s : Cache} {b : ByteArray}

def lookup (bytes : ByteArray) (bits : UInt64) : Tree s → Option (Edge s bytes)
  | .empty => none
  | .split left right =>
    if bits &&& 1 == 0 then lookup bytes (bits >>> 1) left
    else lookup bytes (bits >>> 1) right
  | .edge label next ok children rest =>
    if eq : label = bytes then some ⟨next, by rw [← eq]; exact ok, children⟩
    else lookup bytes bits rest

private def remove (bytes : ByteArray) : Tree s → Tree s
  | .edge label next ok children rest =>
    if label = bytes then rest
    else .edge label next ok children (remove bytes rest)
  | tree => tree

/-- Six levels of routing, then a bucket with exact byte comparisons.
    Overwriting a child keeps all of its siblings. -/
private def insert (e : Edge s b) (bits : UInt64) (tree : Tree s) : Nat → Tree s
  | 0 => .edge b e.next e.valid e.children (remove b tree)
  | depth + 1 =>
    let (l, r) := match tree with
      | .split l r => (l, r)
      | _ => (Tree.empty, Tree.empty)
    if bits &&& 1 == 0 then .split (insert e (bits >>> 1) l depth) r
    else .split l (insert e (bits >>> 1) r depth)

private def follow (tree : Tree s) (bytes : ByteArray) (key : UInt64) :
    Option (Edge s bytes × Bool) :=
  match lookup bytes key tree with
  | some edge => some (edge, true)
  | none =>
    match ok : fork s bytes with
    | none => none
    | some next => some (⟨next, ok, .empty⟩, false)

structure Visit (s : Cache) (chunks : List ByteArray) where
  result : Option Cache
  tree : Tree s
  hits : Nat
  checked : Nat
  correct : result = chunks.foldlM fork s

/-- Failed suffixes roll back the whole path. A hit still has to identify
    the same parent and the same complete bytes. The router may even be
    constant, which is useful for forcing collisions in tests. -/
def walk {s : Cache} (route : ByteArray → UInt64) (tree : Tree s) :
    (chunks : List ByteArray) → Visit s chunks
  | [] => ⟨some s, tree, 0, 0, rfl⟩
  | bytes :: tail =>
    let key := route bytes
    match step : follow tree bytes key with
    | none =>
      have bad : fork s bytes = none := by
        unfold follow at step
        split at step
        · contradiction
        · split at step
          · assumption
          · contradiction
      ⟨none, tree, 0, 1, by rw [List.foldlM_cons, bad]; rfl⟩
    | some (edge, hit) =>
      let sub := walk route edge.children tail
      let updated := if sub.result.isSome && (!hit || sub.checked != 0) then
        insert { edge with children := sub.tree } key tree 6
        else tree
      ⟨sub.result, updated, sub.hits + (if hit then 1 else 0),
        sub.checked + (if hit then 0 else 1), by
          rw [List.foldlM_cons, edge.valid]
          exact sub.correct⟩

/-- Always check the last proposal against the resulting branch. -/
def query (route : ByteArray → UInt64) (tree : Tree s) (chunks : List ByteArray)
    (leaf : ByteArray) : Option Bool :=
  (walk route tree chunks).result.map (fun parent => ask parent leaf)

theorem query_exact (route : ByteArray → UInt64) (tree : Tree s)
    (chunks : List ByteArray) (leaf : ByteArray) :
    query route tree chunks leaf =
      (chunks.foldlM fork s).map (fun parent => ask parent leaf) := by
  unfold query
  rw [Visit.correct]

#print axioms query_exact
end HyperLean.Fragments
