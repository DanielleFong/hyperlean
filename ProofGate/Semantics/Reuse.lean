import ProofGate.Semantics.Session

/- Share successful or unsuccessful child checks, even for applications
   that have never been seen. The environment is a type index. Only the
   result for the exact conversion key is reusable across children. -/
namespace Megacook.ProofGate.Semantics
open ConLeche

def functionInfo (env : Env) (f : Lean.Expr) : Option (Expr × Expr) := do
  let F ← readClosed f
  let tf ← (inferTypeCore .verified false env 0 F).toOption
  let .forallE dom body ← (whnf .verified false env 0 tf).toOption | none
  return (dom, body)

def argumentInfo (env : Env) (a : Lean.Expr) : Option (Expr × Expr) := do
  let A ← readClosed a
  let ta ← (inferTypeCore .verified false env 0 A).toOption
  return (ta, A)

/-- A materialized result carries its source. The validity field is
    eliminated before execution. No exposed unchecked constructor. -/
structure Part (check : Lean.Expr → Option (Expr × Expr)) where
  source : Lean.Expr
  result : Option (Expr × Expr)
  valid : result = check source

def prepare (check : Lean.Expr → Option (Expr × Expr)) (e : Lean.Expr) : Part check :=
  ⟨e, check e, rfl⟩

structure Conversion (env : Env) (hint : Suggestion) (fuel : Nat) where
  actual : Expr
  expected : Expr
  answer : Option Unit
  valid : answer = convert env hint fuel actual expected

def remember (env : Env) (hint : Suggestion) (fuel : Nat) (ta dom : Expr) :
    Conversion env hint fuel :=
  ⟨ta, dom, convert env hint fuel ta dom, rfl⟩

variable {env : Env} {hint : Suggestion} {fuel : Nat}

def Conversion.lookup (entry : Conversion env hint fuel) (ta dom : Expr) : Option Unit :=
  if ta == entry.actual && dom == entry.expected then entry.answer
  else convert env hint fuel ta dom

/-- Instantiate the current result type with the current argument, regardless
    of which earlier pair supplied the conversion. -/
def combine (entry : Conversion env hint fuel)
    (fn : Part (functionInfo env)) (arg : Part (argumentInfo env)) : Option Expr := do
  let (dom, body) ← fn.result
  let (ta, A) ← arg.result
  entry.lookup ta dom
  return body.instantiate1 A

theorem Conversion.lookup_exact (entry : Conversion env hint fuel) (ta dom : Expr) :
    entry.lookup ta dom = convert env hint fuel ta dom := by
  unfold lookup
  split
  · rename_i hit
    simp at hit
    rw [hit.1, hit.2]
    exact entry.valid
  · rfl

/-- Equality includes refusals and every bit of the inferred reference
    expression. No well-formedness, trusted cache, or set-theory premise. -/
theorem combine_exact (entry : Conversion env hint fuel)
    (fn : Part (functionInfo env)) (arg : Part (argumentInfo env)) :
    combine entry fn arg = inferApp env hint fuel fn.source arg.source := by
  simp only [combine, fn.valid, arg.valid, functionInfo, argumentInfo, inferApp,
    Conversion.lookup_exact, bind_assoc]
  cases readClosed fn.source with
  | none => rfl
  | some F =>
    cases readClosed arg.source <;>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none] <;>
      cases (inferTypeCore .verified false env 0 F).toOption with
      | none => rfl
      | some tf =>
        simp only [Option.bind_some]
        cases (whnf .verified false env 0 tf).toOption with
        | none => rfl
        | some e => cases e <;> rfl

theorem combine_query {b weights : ByteArray} (loaded : loadBase b weights = some env)
    (entry : Conversion env hint fuel)
    (fn : Part (functionInfo env)) (arg : Part (argumentInfo env)) :
    combine entry fn arg = query b weights hint fuel fn.source arg.source := by
  rw [combine_exact, query, loaded]
  rfl

end Megacook.ProofGate.Semantics
