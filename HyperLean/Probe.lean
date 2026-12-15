import Lean

/- Register-level selection model for the six comparisons in Batch.S and
   the six iterations in Probe.metal. The flags describe equality of each
   64-bit candidate with the query. Nothing assumes keys are unique. -/
namespace HyperLean.Probe

structure Flags where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

/-- Ordered, bounded search. 6 denotes a miss. -/
def first (n : BitVec 32) (x : Flags) : BitVec 32 :=
  if 0 < n && x.a then 0 else
  if 1 < n && x.b then 1 else
  if 2 < n && x.c then 2 else
  if 3 < n && x.d then 3 else
  if 4 < n && x.e then 4 else
  if 5 < n && x.f then 5 else 6

/-- The reverse comparison order and final unsigned range test in Batch.S.
    Slots outside the active length can contain arbitrary words. -/
def registers (n : BitVec 32) (x : Flags) : BitVec 32 :=
  let r : BitVec 32 := if x.f then 5 else 6
  let r := if x.e then 4 else r
  let r := if x.d then 3 else r
  let r := if x.c then 2 else r
  let r := if x.b then 1 else r
  let r := if x.a then 0 else r
  if r < n then r else 6

theorem registers_exact (n : BitVec 32) (x : Flags) :
    registers n x = first n x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [registers, first, BitVec.lt_def]
  all_goals repeat' first | rfl | omega | split

theorem excludes_padding (n : BitVec 32) (x : Flags) (hit : registers n x ≠ 6) :
    registers n x < n ∧ registers n x < 6 := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [registers, BitVec.lt_def] at *
  all_goals split <;> simp_all <;> omega

/-- These six comparisons concern the query and the slots of one row.
    A global injection from 64 to 32 bits would be impossible. -/
def compareKeys {α : Type} [DecidableEq α] (key : α) (slot : Fin 6 → α) : Flags :=
  ⟨decide (key = slot 0), decide (key = slot 1), decide (key = slot 2),
   decide (key = slot 3), decide (key = slot 4), decide (key = slot 5)⟩

/-- An interner only has to preserve and reflect these six equalities.
    It can recycle its IDs between packets. -/
theorem compact_exact (n : BitVec 32) (key : BitVec 64) (slot : Fin 6 → BitVec 64)
    (small : BitVec 32) (ids : Fin 6 → BitVec 32)
    (faithful : ∀ i, small = ids i ↔ key = slot i) :
    registers n (compareKeys small ids) = first n (compareKeys key slot) := by
  rw [registers_exact]
  simp [compareKeys, faithful]

#print axioms compact_exact
#print axioms registers_exact
#print axioms excludes_padding
end HyperLean.Probe
