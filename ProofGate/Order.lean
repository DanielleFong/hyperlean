import ProofGate.Engine

namespace Megacook.ProofGate.Order
open ConLeche ConLeche.Frontend

/-- Ordering is advice only. Cycles, fuel exhaustion and bad dependency
    guesses cannot remove a record. The verifier still checks everything. -/
def ranks (ds : Array Declaration) : Std.HashMap Name Nat := Id.run do
  let mut declared : Std.HashSet Name := {}
  for d in ds do
    for n in d.names do declared := declared.insert n
  let mut done : Std.HashMap Name Nat := {}
  let mut pending := ds
  for _ in [:min 64 ds.size] do
    let mut later := #[]
    for d in pending do
      let ready := d.usedConsts.all fun n =>
        !declared.contains n || done.contains n || d.names.contains n
      if ready then
        for n in d.names do done := done.insert n done.size
      else later := later.push d
    if later.size == pending.size || later.isEmpty then break
    pending := later
  return done

def permute (ds : Array Declaration) (priority : Declaration → Nat) : Array Declaration :=
  (ds.toList.mergeSort fun a b => priority a <= priority b).toArray

def reorder (ds : Array Declaration) : Array Declaration :=
  let rank := ranks ds
  permute ds (fun d => rank.getD (preludeKey d) rank.size)

def retry (b : ByteArray) (proposed : Bool) : Outcome :=
  if !proposed then .noProposal
  else match parseChunks [b] with
  | .error _ => .badInput
  | .ok r =>
    if r.decls.isEmpty then .empty
    else match builtinPreludeE with
    | .error _ => .missingPrelude
    | .ok pre =>
      if checkAll (preparePrelude pre (reorder r.decls)) ByteArray.empty then
        .admitted r.decls.size
      else .refused

/-- The same original bytes are the only input to either attempted check. -/
def combined (b : ByteArray) (proposed : Bool) (weights : ByteArray) : Outcome :=
  match decideFile b proposed weights with
  | .refused => retry b proposed
  | other => other

end Megacook.ProofGate.Order
