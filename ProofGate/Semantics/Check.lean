import ProofGate.Semantics.Translation
import ConLeche.Kernel.TypeChecker
import ConLeche.Rules.Rel

/- A proposal never selects its own environment, input, grade, result
   type or proof rule. Unsupported proposals simply do not fire. -/
namespace Megacook.ProofGate.Semantics
open ConLeche
open Megacook.LeanSquared.KernelProof

inductive Recipe where
  | unchanged
  | unfold
  | natConstructor
  | natOp
  | verifiedWhnf
  deriving Repr, BEq

/-- Check the operator and both inputs locally. Bounding both inputs also
    caps the cost of exponentiation and left shift on hostile advice. -/
def binaryNat (env : Env) (c : Name) (a b : Expr) : Option Expr := do
  guard (c ∈ ConLeche.Rules.natBinOpNames)
  guard ((env.find? c).isSome && natOpGuard env c)
  let x ← rawNatLit? a
  let y ← rawNatLit? b
  guard (x < 2^64 ∧ y < 64)
  natOpResult c x y

/-- Each primitive has a separate justification in Validation.lean.
    The first four are local. The fifth may cost a full head reduction. -/
def perform (env : Env) (d : Nat) (e : Expr) : Recipe → Option Expr
  | .unchanged => some e
  | .unfold => unfoldDefinition env e
  | .natConstructor =>
    match e with
    | .lit (.natVal n) => if natLitStored env then some (natLitToConstructor n) else none
    | _ => none
  | .natOp =>
    match e with
    | .app (.app (.const c []) a) b => binaryNat env c a b
    | _ => none
  | .verifiedWhnf => (whnf .verified false env d e).toOption

abbrev Advice := Lean.Expr → Option (Recipe × Lean.Expr)

/-- Exact structural equality is checked in the reference syntax. An
    unsupported level, bad reference or different result causes a miss. -/
def validate (env : Env) (d : Nat) (advice : Advice) : Evaluator.Extension := fun e => do
  let (rule, proposal) ← advice e
  let input ← readExpr e
  let output ← readExpr proposal
  let expected ← perform env d input rule
  guard (expected == output)
  return proposal

end Megacook.ProofGate.Semantics
