import ProofGate.Semantics.Reuse
import ProofGate.Semantics.EndToEnd

namespace Megacook.ProofGate.Semantics
open ConLeche ConLeche.SetTheory

/-- The pair need never have been checked together. A successful result
    is a full typing derivation on the original application and the exact
    environment generated from the supplied input. -/
theorem combine_sound (V : Type w) [SetTheory V]
    {b weights : ByteArray} {env : Env} {hint : Suggestion} {fuel : Nat} {T : Expr}
    (loaded : loadBase b weights = some env)
    (entry : Conversion env hint fuel) (fn : Part (functionInfo env))
    (arg : Part (argumentInfo env)) (ok : combine entry fn arg = some T) :
    SoundInput V b ∧ T ≠ .const falseName [] ∧
    ∃ E, readClosed (.app fn.source arg.source) = some E ∧
      ConLeche.Rules.Infer env .full 0 E T := by
  rw [combine_query loaded] at ok
  obtain ⟨sound, safe, checked, E, same, read, derived⟩ := query_sound V ok
  cases Option.some.inj (same.symm.trans loaded)
  exact ⟨sound, safe, E, read, derived⟩

end Megacook.ProofGate.Semantics
