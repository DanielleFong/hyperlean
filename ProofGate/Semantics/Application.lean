import ProofGate.Semantics.Check
import Bridge

namespace Megacook.ProofGate.Semantics
open ConLeche
open Megacook.LeanSquared.KernelProof

/-- A suggestion may nominate one occurrence in a type. Both complete types
    are independently recomputed and matched against the same context. -/
inductive Hole where
  | here
  | fn (below : Hole) (argument : Expr)
  | arg (function : Expr) (below : Hole)
  | proj (name : Name) (index : Nat) (below : Hole)

def Hole.plug : Hole → Expr → Expr
  | .here, x => x
  | .fn k a, x => .app (k.plug x) a
  | .arg f k, x => .app f (k.plug x)
  | .proj n i k, x => .proj n i (k.plug x)

def readClosed (e : Lean.Expr) : Option Expr := do
  let E ← readExpr e
  guard (E.looseBVarsBounded 0)
  return E

structure Suggestion where
  whereInType : Hole
  left : Lean.Expr
  right : Lean.Expr
  advice : Advice

def convert (env : Env) (hint : Suggestion) (fuel : Nat) (ta dom : Expr) : Option Unit := do
  let t ← readClosed hint.left
  let s ← readClosed hint.right
  guard (ta == hint.whereInType.plug t)
  guard (dom == hint.whereInType.plug s)
  let machine := Dispatch.modeled (validate env 0 hint.advice) fuel
  guard (Dispatch.route ⟨false, false, true, 0⟩ machine hint.left hint.right = .accept)

/-- A single application with a conversion discharged by the validated
    evaluator. A miss is inconclusive. Only the two children are inferred
    by the reference checker. -/
def inferApp (env : Env) (hint : Suggestion) (fuel : Nat) (f a : Lean.Expr) : Option Expr := do
  let F ← readClosed f
  let A ← readClosed a
  let tf ← (inferTypeCore .verified false env 0 F).toOption
  let .forallE dom body ← (whnf .verified false env 0 tf).toOption | none
  let ta ← (inferTypeCore .verified false env 0 A).toOption
  convert env hint fuel ta dom
  return body.instantiate1 A

end Megacook.ProofGate.Semantics
