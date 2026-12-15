import ConLeche.Verify.Cached.OpsC
import HyperLean.Provenance

/- This file runs in the separate, rebuilt package where the walkers use Page.
   It does not introduce a new axiom or change the upstream proof statements. -/
namespace ConLeche.Expr

variable {s : Expr → Nat → Expr}

/-- A deliberately bad routing function, even a constant, cannot supply
    the wrong substitution. The witness is indexed by the whole walk. -/
def guardedPage (table : HTab s) (address : Nat) (e : Expr) (d : Nat) :
    Option Expr :=
  match findPage table address with
  | none => none
  | some entry => entry.hit e d (fun v => some v.val) (fun _ => none)

theorem guarded_exact (table : HTab s) {k d : Nat} {e r : Expr}
    (ok : guardedPage table k e d = some r) : r = s e d := by
  unfold guardedPage at ok
  cases lookup : findPage table k with
  | none => rw [lookup] at ok; contradiction
  | some entry =>
    rw [lookup] at ok
    simp only [PEnt.hit] at ok
    split at ok
    · rename_i hd
      cases eq : Expr.ptrDec entry.node e with
      | isFalse _ => rw [eq] at ok; contradiction
      | isTrue hn =>
        rw [eq] at ok
        change some entry.val = some r at ok
        rw [← Option.some.inj ok, entry.eq, hn, hd]
    · contradiction

/-- The assembly pre-scan stops before big naturals, at empty or promoted
    pages, or at the first possible match. Only unequal immediates can skip. -/
def seek (key : Nat) : Page s → Page s
  | .empty => .empty
  | .overflow h => .overflow h
  | .branch k x v c proof rest =>
    if key < 2^63 ∧ k < 2^63 ∧ 2*key+1 ≠ 2*k+1 then seek key rest
    else .branch k x v c proof rest

theorem immediate_injective (a b : Nat) (ha : a < 2^63) (hb : b < 2^63) :
    (BitVec.ofNat 64 (2*a+1) = BitVec.ofNat 64 (2*b+1)) ↔ a=b := by
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at eq
    rw [Nat.mod_eq_of_lt (show 2*a+1 < 2^64 by omega),
        Nat.mod_eq_of_lt (show 2*b+1 < 2^64 by omega)] at eq
    omega
  · rintro rfl
    rfl

theorem seek_exact (p : Page s) (key : Nat) : (seek key p).lookup key = p.lookup key := by
  induction p with
  | empty | overflow => rfl
  | branch k x v c h rest ih =>
    rw [seek]
    split
    · rename_i ok
      have miss : k ≠ key := by intro eq; exact ok.2.2 (by rw [eq])
      simpa [Page.lookup, miss] using ih
    · rfl

/-- Eviction, bucketing and optional pre-scan cannot change an answer
    once the proposed node and binder depth have passed the typed check. -/
theorem seek_hit (p : Page s) {k d : Nat} {e r : Expr} {entry : PEnt s}
    (found : (seek k p).lookup k = some entry)
    (node : entry.node = e) (depth : entry.depth = d) (read : entry.val = r) :
    p.lookup k = some entry ∧ r = s e d := by
  rw [seek_exact] at found
  exact ⟨found, by rw [← read, entry.eq, node, depth]⟩

#print axioms guarded_exact
#print axioms seek_exact
#print axioms immediate_injective
#print axioms seek_hit
#print axioms instantiateRevRange_spec
#print axioms instLevelParams_spec
#print axioms HyperLean.rooted
end ConLeche.Expr
