import ProofGate.Semantics.Check
import ProofGate.Semantics.Conversion
import ConLeche.Verify.Rules.Bridge
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Capstone
import ConLeche.Verify.Cached.MainC

namespace Megacook.ProofGate.Semantics
open ConLeche ConLeche.Sem ConLeche.Model.Rules ConLeche.SetTheory
open Megacook.LeanSquared.KernelProof

universe w
variable {V : Type w} [SetTheory V] {env : Env} {d : Nat}

theorem perform_sound {e result : Expr} {rule : Recipe}
    (ok : perform env d e rule = some result) :
    ConLeche.Rules.Red env d e result := by
  cases rule with
  | unchanged =>
    cases ok
    exact .refl
  | unfold => exact .delta ok
  | natConstructor =>
    cases e <;> try contradiction
    case lit l =>
      cases l <;> try contradiction
      case natVal n =>
        simp only [perform] at ok
        split at ok
        · rename_i stored
          cases ok
          exact .natLit stored
        · contradiction
  | natOp =>
    simp only [perform] at ok
    split at ok
    · simp [binaryNat, guard, Option.bind_eq_some_iff] at ok
      obtain ⟨mem, _, x, ha, y, hb, _, computed⟩ := ok
      exact .natOp mem .refl ha .refl hb computed
    · contradiction
  | verifiedWhnf =>
    unfold perform at ok
    cases h : whnf .verified false env d e with
    | error _ => rw [h] at ok; contradiction
    | ok val =>
      rw [h] at ok
      cases ok
      exact ConLeche.Rules.whnf_bridge h

/-- No honesty premise on the advice. -/
theorem validate_sound {adv : Advice} {e proposal : Lean.Expr} {E : Expr}
    (ok : validate env d adv e = some proposal) (encoded : Reads e E) :
    ∃ P, Reads proposal P ∧ ConLeche.Rules.Red env d E P := by
  unfold validate at ok
  simp [encoded.to_reader, Option.bind_eq_some_iff, guard] at ok
  obtain ⟨recipe, original, _, translated, read, expected, replay, eq, eq'⟩ := ok
  subst original
  subst translated
  exact ⟨expected, of_reader read, perform_sound replay⟩

theorem validated_rules (m : ConLeche.Model.EnvModel V env)
    (φ : Name → Nat) (d : Nat) (adv : Advice) :
    RulesOK env m.normalize.M φ d (fun e r => validate env d adv e = some r) := by
  intro e r hit E encoded _
  obtain ⟨R, out, step⟩ := validate_sound hit encoded
  exact ⟨R,out,step,red_sound m.normalize (Model.rulesInputsS_of _ m.normalize_offBase _) step⟩

/-- Every run against any accepted reference environment. The checker
    supplies an environment model, not a promise about the native evaluator. -/
theorem admitted_dispatch (V : Type w) [SetTheory V]
    {ds : Array Declaration} {pins : List NatOpPinSet} {limit : Nat}
    (base : Cached.checkDecls .verified pins limit ds = .ok env) :
    ∃ m : Model.EnvModel V env, ∀ (adv : Advice) (φ : Name → Nat) (d fuel : Nat)
        (ctx : Dispatch.Context) (t s : Lean.Expr) (T S : Expr),
      readExpr t = some T → readExpr s = some S →
      Dispatch.route ctx (Dispatch.modeled (validate env d adv) fuel) t s = .accept →
      DefEqSem m.M φ d T S := by
  obtain ⟨m⟩ := Cached.checkDecls_sound (V := V) base
  refine ⟨m.normalize, ?_⟩
  intro adv φ d fuel ctx t s T S encT encS ok
  exact accepts (of_reader encT) (of_reader encS) (validated_rules m φ d adv)
    (fun _ _ h => h) ok

end Megacook.ProofGate.Semantics
