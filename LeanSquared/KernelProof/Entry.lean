import Lean.Declaration

namespace Megacook.LeanSquared.KernelProof.Entry
open Lean

inductive Method where
  | axiomOp | definitionOp | theoremOp | opaqueOp | quotOp | mutualOp | inductiveOp
  deriving DecidableEq, Repr

-- BEGIN EXTRACTED LLVM CALL TABLE
def checkedBit : Bool := true
def uncheckedBit : Bool := false
def fromIR (check : Bool) : Nat → Option (Method × Option Bool)
  | 0 => some (.axiomOp, some check)
  | 1 => some (.definitionOp, some check)
  | 2 => some (.theoremOp, some check)
  | 3 => some (.opaqueOp, some check)
  | 4 => some (.quotOp, none)
  | 5 => some (.mutualOp, some check)
  | 6 => some (.inductiveOp, none)
  | _ => none
-- END EXTRACTED LLVM CALL TABLE

def tag : Declaration → Nat
  | .axiomDecl _ => 0
  | .defnDecl _ => 1
  | .thmDecl _ => 2
  | .opaqueDecl _ => 3
  | .quotDecl => 4
  | .mutualDefnDecl _ => 5
  | .inductDecl .. => 6

def intended : Declaration → Method × Option Bool
  | .axiomDecl _ => (.axiomOp, some true)
  | .defnDecl _ => (.definitionOp, some true)
  | .thmDecl _ => (.theoremOp, some true)
  | .opaqueDecl _ => (.opaqueOp, some true)
  | .quotDecl => (.quotOp, none)
  | .mutualDefnDecl _ => (.mutualOp, some true)
  | .inductDecl .. => (.inductiveOp, none)

/-- All seven checked entry routes, under the ordinary Lean object-tag ABI.
    The two operations with no check parameter are identified explicitly. -/
theorem all_cases (d : Declaration) :
    fromIR checkedBit (tag d) = some (intended d) := by
  cases d <;> rfl

theorem no_unchecked_body (d : Declaration) (m : Method) :
    fromIR checkedBit (tag d) ≠ some (m, some false) := by
  cases d <;> simp [checkedBit, fromIR, tag]

theorem unchecked_is_different (v : TheoremVal) :
    fromIR uncheckedBit (tag (.thmDecl v)) = some (.theoremOp, some false) := rfl

theorem every_call (ds : List Declaration) :
    ds.map (fun d => fromIR checkedBit (tag d)) = ds.map (fun d => some (intended d)) :=
  List.map_congr_left fun d _ => all_cases d

end Megacook.LeanSquared.KernelProof.Entry
