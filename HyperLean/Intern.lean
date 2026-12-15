import ConLeche.Kernel.Expr
import Std.Data.HashMap

/- Syntactic identity only. A shared expression may mean different things
   under different substitutions, local contexts or environments. -/
namespace HyperLean.Intern
open ConLeche

structure Pool where
  nodes : Array Expr := #[]
  routes : Std.HashMap Expr UInt32 := {}

structure Entry (before : Pool) (e : Expr) where
  pool : Pool
  id : UInt32
  hit : Bool
  points : pool.nodes[id.toNat]? = some e
  stable : ∀ (i : Nat) (x : Expr), before.nodes[i]? = some x → pool.nodes[i]? = some x

/-- A bad directory can miss a sharing opportunity. It cannot forge an ID.
    The caller must fall back if the 32-bit space is exhausted. -/
def append (p : Pool) (e : Expr) : Option (Entry p e) :=
  if bound : p.nodes.size < UInt32.size then
    let id := p.nodes.size.toUInt32
    let next := Pool.mk (p.nodes.push e) (p.routes.insert e id)
    some ⟨next, id, false, by
      have convert : id.toNat = p.nodes.size := Nat.mod_eq_of_lt bound
      simp [next, convert]
    , by
      intro i x old
      have lt : i < p.nodes.size := (Array.getElem?_eq_some_iff.mp old).choose
      simpa [next, Array.getElem?_push, lt, Nat.ne_of_lt lt] using old⟩
  else none

def intern (p : Pool) (e : Expr) : Option (Entry p e) :=
  match p.routes[e]? with
  | none => append p e
  | some id =>
    if ok : p.nodes[id.toNat]? = some e then
      some ⟨p, id, true, ok, fun _ _ h => h⟩
    else append p e

/-- The first handle remains valid across the second lookup or insertion.
    Equality of two IDs from this history implies exact term equality. -/
theorem same_id {p : Pool} {x y : Expr} (a : Entry p x) (b : Entry a.pool y)
    (eq : a.id = b.id) : x = y := by
  have old := b.stable _ _ a.points
  rw [eq, b.points] at old
  exact (Option.some.inj old).symm

/-- A pool history is a chain of witnessed appends or successful hits. -/
inductive History (origin : Pool) : Pool → Prop where
  | start : History origin origin
  | step {p : Pool} {e : Expr} (earlier : History origin p) (entry : Entry p e) :
      History origin entry.pool

theorem History.preserve {p q : Pool} (chain : History p q) {i : Nat} {x : Expr}
    (found : p.nodes[i]? = some x) : q.nodes[i]? = some x := by
  induction chain with
  | start => exact found
  | step _ entry ih => exact entry.stable i x ih

/-- The same property over arbitrarily many intermediate intern operations. -/
theorem same_id_later {p q : Pool} {x y : Expr} (a : Entry p x) (b : Entry q y)
    (chain : History a.pool q) (eq : a.id = b.id) : x = y := by
  have old := b.stable _ _ (chain.preserve a.points)
  rw [eq, b.points] at old
  exact (Option.some.inj old).symm

#print axioms same_id_later
#print axioms same_id
end HyperLean.Intern
