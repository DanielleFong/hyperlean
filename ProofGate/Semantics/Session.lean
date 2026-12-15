import ProofGate.Semantics.Application
import ProofGate.Engine

namespace Megacook.ProofGate.Semantics
open ConLeche ConLeche.Frontend

/-- Load the verified base once, then reuse it for further applications. -/
def loadBase (input weights : ByteArray) : Option Env := do
  let r ← (parseChunks [input]).toOption
  guard (!r.decls.isEmpty)
  let pre ← builtinPreludeE.toOption
  let ds := preparePrelude pre r.decls
  guard (checkAll ds weights)
  return streamEnv ds.toList

def query (input weights : ByteArray) (hint : Suggestion) (fuel : Nat)
    (f a : Lean.Expr) : Option Expr := do
  let env ← loadBase input weights
  inferApp env hint fuel f a

end Megacook.ProofGate.Semantics
