import LeanSquared.KernelProof.Dispatch
import LeanSquared.KernelProof.Evaluator

/-!
Compose the extracted route with the proved evaluator fragment. The bridge
uses the actual model value and its field list. The C++ machine's refinement
of that fragment is a distinct, unproved obligation.
-/
namespace Megacook.LeanSquared.KernelProof.Dispatch
open Lean Evaluator

def modeled (ext : Extension) (fuel : Nat) : Machine Value where
  eval e := match run ext fuel e with
    | none => .unsupported
    | some v => .value v
  head := Value.head
  noFields v := v.fields.isEmpty

variable {extra R : Expr → Expr → Prop} {ext : Extension} {fuel : Nat}
  {ctx : Context} {t s : Expr}

/-- Only successful external rewrites need an extra reduction rule.
No assumption on complete machine executions is required. -/
theorem accept_reduces (safe : Safe extra ext)
    (ok : route ctx (modeled ext fuel) t s = .accept) :
    Reduction extra t s ∨ Reduction extra s t := by
  refine accept_sound (R := fun a b => Reduction extra a b ∨ Reduction extra b a)
    (fun h => h.symm) ?_ ok
  intro e v _ observed bare
  have hv : run ext fuel e = some v := by
    cases h : run ext fuel e with
    | none => simp [modeled, h] at observed
    | some w =>
      simp [modeled, h] at observed
      exact congrArg some observed
  have empty : v.fields = [] := List.isEmpty_iff.mp bare
  exact .inl (run_head_sound safe hv empty)

/-- Local laws on a logical relation, fixed for the duration of this call.
These are not laws about the implementation's Boolean is_def_eq function. -/
structure Laws (R : Expr → Expr → Prop) : Prop where
  refl : ∀ e, R e e
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  beta : ∀ n ty body bi arg, R (.app (.lam n ty body bi) arg) (Evaluator.instantiate body arg)
  zeta : ∀ n ty val body nd, R (.letE n ty val body nd) (Evaluator.instantiate body val)
  app : ∀ {f g}, R f g → ∀ a, R (.app f a) (.app g a)
  proj : ∀ n i, ∀ {x y}, R x y → R (.proj n i x) (.proj n i y)

theorem interprets (laws : Laws R) (derivation : Reduction R t s) : R t s := by
  induction derivation with
  | refl e => exact laws.refl e
  | beta n ty body bi arg => exact laws.beta n ty body bi arg
  | zeta n ty val body nd => exact laws.zeta n ty val body nd
  | app _ a ih => exact laws.app ih a
  | proj n i _ ih => exact laws.proj n i ih
  | rule r => exact r
  | trans _ _ ih₁ ih₂ => exact laws.trans ih₁ ih₂

theorem modeled_sound (laws : Laws R) (safe : Safe R ext)
    (ok : route ctx (modeled ext fuel) t s = .accept) : R t s := by
  cases accept_reduces safe ok with
  | inl fwd => exact interprets laws fwd
  | inr rev => exact laws.symm (interprets laws rev)

/-- The extracted callback passes both flags as false. Separate obligations
are exposed for exactly the two calls this selector can make. -/
theorem primitive_safe
    {proj : Expr → Bool → Bool → Option Expr} {nat : Expr → Option Expr}
    (projOk : ∀ e r, e.isProj = true → proj e false false = some r → R e r)
    (natOk : ∀ e r, e.isProj = false → nat e = some r → R e r) :
    Safe R (primitive proj nat) := by
  intro e r h
  cases test : e.isProj with
  | true => exact projOk e r test (by simpa [primitive, test] using h)
  | false => exact natOk e r test (by simpa [primitive, test] using h)

/-- For the fragment that uses only this callback as its external rule,
every true result is a conversion or was delegated unchanged to stock. -/
theorem primitive_origin
    {proj : Expr → Bool → Bool → Option Expr} {nat : Expr → Option Expr}
    {next : Unit → Option Bool}
    (laws : Laws R)
    (projOk : ∀ e r, e.isProj = true → proj e false false = some r → R e r)
    (natOk : ∀ e r, e.isProj = false → nat e = some r → R e r)
    (ok : resume next (route ctx (modeled (primitive proj nat) fuel) t s) = some true) :
    R t s ∨ (route ctx (modeled (primitive proj nat) fuel) t s = .stock ∧
      next () = some true) := by
  cases h : route ctx (modeled (primitive proj nat) fuel) t s with
  | accept => exact .inl (modeled_sound laws (primitive_safe projOk natOk) h)
  | stock => rw [h] at ok; exact .inr ⟨rfl, ok⟩
  | raised => rw [h] at ok; cases ok

end Megacook.LeanSquared.KernelProof.Dispatch
