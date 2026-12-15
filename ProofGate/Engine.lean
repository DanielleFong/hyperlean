import ConLeche.Frontend.Prelude
import ConLeche.Kernel.NatOpPins
import ConLeche.Cached.StreamIndex
import LeanSquared.Parallel

/- The native check is an untrusted proposal. Only this separate executable
   decides admission. It parses its own bytes and verifies all declarations.
   A priority list can change order only. It cannot supply a theorem, type,
   environment, axiom permission, cache entry, or comparison result. -/
namespace Megacook.ProofGate
open ConLeche ConLeche.Frontend ConLeche.Cached
open Megacook.LeanSquared.Parallel

inductive Outcome where
  | noProposal | badInput | missingPrelude | empty | refused | admitted (records : Nat)
  deriving Repr, BEq

def exitCode : Outcome → UInt32
  | .admitted _ => 0
  | .noProposal => 2
  | .missingPrelude => 3
  | .badInput | .empty | .refused => 1

def admitted : Outcome → Bool
  | .admitted _ => true
  | _ => false

/-- Coordinates in a prepared array, not offsets or identifiers in raw input. -/
def schedule (n : Nat) (weights : ByteArray) : Schedule (Fin n) :=
  byPriority fun i j => (weights[i.val]?.getD 0) >= (weights[j.val]?.getD 0)

/-- An opaque fast process cannot suppress even one independent record job. -/
def checkAll (ds : Array Declaration) (weights : ByteArray) : Bool :=
  let index := (buildIndex ds).freeze
  let verify := fun i : Fin ds.size =>
    (recordJob .verified natOpPinSets maxNatSizeDefault none index i.val ds[i]).isOk
  parallelAll (schedule ds.size weights) verify (List.finRange ds.size)

def decideFile (bytes : ByteArray) (proposal : Bool) (weights : ByteArray) : Outcome :=
  if !proposal then .noProposal
  else
    match parseChunks [bytes] with
    | .error _ => .badInput
    | .ok r =>
      if r.decls.isEmpty then .empty
      else match builtinPreludeE with
      | .error _ => .missingPrelude
      | .ok pre =>
        if checkAll (preparePrelude pre r.decls) weights then .admitted r.decls.size
        else .refused

end Megacook.ProofGate
