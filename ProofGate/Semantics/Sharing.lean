import ProofGate.Semantics.Validation
import LeanSquared.KernelProof.Heap

/- Force-cache and application-cache hits interpreted in the reference calculus.
   A pointer hit alone cannot discharge the stored call's grading premise. -/
namespace Megacook.ProofGate.Semantics
open ConLeche ConLeche.Sem ConLeche.Model.Rules ConLeche.SetTheory
open Megacook.LeanSquared.KernelProof Megacook.LeanSquared.KernelProof.Evaluator
open Megacook.LeanSquared.KernelProof.Heap

universe w
variable {V : Type w} [SetTheory V] {env : Env} {d : Nat}
  {M : Name → List Nat → V} {φ : Name → Nat} {extra : Lean.Expr → Lean.Expr → Prop}
  {store : Store} {qs : List Ptr} {ts us : List Thunk}

theorem force_semantics (rules : RulesOK env M φ d extra)
    {h : Evaluator.Heap} {t : Thunk} {p q : Ptr}
    (rep : Represents store h) (coh : Coherent extra h)
    (cell : store.closures p = some t) (hit : store.results p = some q) :
    ∃ v, readForced store p = some v ∧ Sim env M φ d t.decode v.decode := by
  obtain ⟨v, _, read, _, path⟩ := force_hit rep coh cell hit
  exact ⟨v, read, reductions rules path⟩

def Equivalent (env : Env) (d : Nat) (f g : Lean.Expr) : Prop :=
  ∀ {F G}, Reads f F → Reads g G → Frame d F → Frame d G →
    ConLeche.Rules.DefEq env d F G

/-- Different suspended expressions can share a forced result. Join each
    pair at that result and lift by application congruence. -/
theorem forced_spines (rules : RulesOK env M φ d extra)
    (left : Forced extra store ts qs) (right : Forced extra store us qs)
    {f g : Lean.Expr} (same : Equivalent env d f g) :
    Equivalent env d (spine f ts) (spine g us) := by
  induction left generalizing us f g with
  | nil => cases right; exact same
  | cons value step _ ih =>
    cases right with
    | @cons u _ _ tail _ other derived rest =>
      cases Option.some.inj (value.symm.trans other)
      simp only [spine]
      apply ih rest
      intro F G readF readG framedF framedG
      cases readF with
      | app rf ra =>
        cases readG with
        | app rg rb =>
          obtain ⟨ff, fa⟩ := Frame.app framedF
          obtain ⟨fg, fb⟩ := Frame.app framedG
          obtain ⟨_, lhs, r, _⟩ := reductions rules step ra fa
          obtain ⟨_, rhs, s, _⟩ := reductions rules derived rb fb
          cases lhs.unique rhs
          exact .app (same rf rg ff fg) (.redL r (.symm (.redL s .refl)))

/-- The stored call supplies an intermediate term. Its grade is essential.
    No unrestricted transitivity of conversion or raw pointer identity is
    assumed. The exact-spine case needs no such intermediate term. -/
theorem shared_result (m : Model.EnvModel V env)
    (rules : RulesOK env m.normalize.M φ d extra)
    {db : Program} {calls : Calls} {fn i q : Ptr} {slot : Apply} {old : Expr}
    (valid : ValidCalls extra db store calls)
    (arity : qs.length = (db fn).arity) (args : Forced extra store ts qs)
    (bits : Ptr → UInt64) (hit : lookup bits calls fn qs = .hit i q)
    (seen : calls i = some slot)
    (stored : Reads (spine (db fn).symbol slot.raw) old) (fo : Frame d old)
    (graded : ∀ σ, WellDenoted m.normalize.M φ σ ρ₀ old ∧
      eval m.normalize.M φ σ ρ₀ old ≠ pt) :
    ∃ v, store.values q = some v ∧ ∀ {E R}, Reads (spine (db fn).symbol ts) E →
      Reads v.decode R → DefEqSem m.normalize.M φ d E R := by
  obtain ⟨actual, found, owner, same, result⟩ := probe_exact hit
  cases Option.some.inj (found.symm.trans seen)
  obtain ⟨_, _, _, v, prev, value, path⟩ := valid i slot seen
  rw [owner] at prev path
  rw [arity] at same
  rw [← same] at prev
  rw [result] at value
  refine ⟨v, value, ?_⟩
  intro E R fresh out fe _ σ placed _ we _ ne _
  have eq := forced_spines rules args prev (f := (db fn).symbol) (g := (db fn).symbol)
    (fun left right _ _ => by cases left.unique right; exact .refl) fresh stored fe fo
  have ok : FvarsOk m.normalize.M φ σ old := fun l mem => by
    simp [(stored.scoped d).2] at mem
  have sem := defeq_sound m.normalize (Model.rulesInputsS_of _ m.normalize_offBase φ) eq
  obtain ⟨wo, no⟩ := graded σ
  obtain ⟨_, target, _, red⟩ := reductions rules path stored fo
  cases target.unique out
  exact (sem fe fo σ placed ok we wo ne no).trans ((red fo).2.2 σ ok wo no).2

end Megacook.ProofGate.Semantics
