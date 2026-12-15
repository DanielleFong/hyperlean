import ConLeche.Driver.CheckPool
import ConLeche.Driver.StreamParse
import ConLeche.Frontend.Prelude
import ConLeche.Kernel.NatOpPins

/- A handle contains only the index of successfully checked declarations.
   The client never supplies a serialized index or an acceptance bit. -/
namespace HyperLean
open ConLeche ConLeche.Frontend ConLeche.Cached ConLeche.Driver

abbrev Cache := StreamIndex

def permits (s : Cache) (d : Declaration) : Bool :=
  (recordJob .verified natOpPinSets maxNatSizeDefault none s.freeze s.firsts.size d).isOk

def extend (s : Cache) (d : Declaration) : Option Cache :=
  if permits s d then some (s.add d) else none

/-- Even a multi-declaration proposal is transactional. Failure leaves
    the parent intact. Probe-only requests avoid materializing the last index. -/
def propose (s : Cache) : List Declaration → Bool
  | [] => false
  | [d] => permits s d
  | d :: e :: ds =>
    match extend s d with
    | none => false
    | some next => propose next (e :: ds)

/-- Each fragment has its own numeric namespace and refers to named constants
    in the base. No ambient prelude is inserted during extension. -/
def fragment (bytes : ByteArray) : Option (List Declaration) := do
  let parsed ← (parseChunks [bytes]).toOption
  guard (!parsed.decls.isEmpty)
  return parsed.decls.toList

def ask (s : Cache) (bytes : ByteArray) : Bool :=
  match fragment bytes with
  | none => false
  | some ds => propose s ds

def fork (s : Cache) (bytes : ByteArray) : Option Cache := do
  let ds ← fragment bytes
  ds.foldlM extend s

end HyperLean
