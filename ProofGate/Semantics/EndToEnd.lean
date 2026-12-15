import ProofGate.Semantics.Session
import ProofGate.Semantics.Typing
import ProofGate.Sound

namespace Megacook.ProofGate.Semantics
open ConLeche ConLeche.Frontend ConLeche.SetTheory
universe w

private theorem to_ok {α ε : Type} {r : Except ε α} {x}
    (h : r.toOption = some x) : r = .ok x := by
  cases r <;> simp_all [Except.toOption]

theorem loaded_base (V : Type w) [SetTheory V] {input weights : ByteArray} {env : Env}
    (loaded : loadBase input weights = some env) :
    SoundInput V input ∧ ∃ ds, Cached.checkDecls .verified natOpPinSets
      Cached.maxNatSizeDefault ds = .ok env := by
  simp [loadBase, guard, Option.bind_eq_some_iff] at loaded
  obtain ⟨r, parsed, nonempty, pre, _, pass, rfl⟩ := loaded
  have checked := fold_of_checks pass
  refine ⟨verified_stream_sound V (pre := pre) (to_ok parsed) (by simpa using nonempty) ?_, _, checked⟩
  unfold Checked
  rw [checked]
  rfl

/-- The bytes have a model. The proposed application has an independently
    derived full-grade type in the very same checked environment. -/
theorem query_sound (V : Type w) [SetTheory V] {input weights : ByteArray}
    {hint : Suggestion} {fuel : Nat} {f a : Lean.Expr} {T : Expr}
    (accepted : query input weights hint fuel f a = some T) :
    SoundInput V input ∧ T ≠ .const falseName [] ∧
    ∃ env E, loadBase input weights = some env ∧ readClosed (.app f a) = some E ∧
      ConLeche.Rules.Infer env .full 0 E T := by
  simp only [query, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨env, loaded, result⟩ := accepted
  obtain ⟨base, ds, checked⟩ := loaded_base V loaded
  obtain ⟨m⟩ := Cached.checkDecls_sound (V := V) checked
  obtain ⟨E, read, derived⟩ := application_infer m result
  exact ⟨base, fun h => application_no_false V checked hint fuel f a (h ▸ result),
    env, E, loaded, read, derived⟩

end Megacook.ProofGate.Semantics
