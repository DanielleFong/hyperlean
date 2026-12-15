import HyperLean.Cache

namespace HyperLean
open ConLeche ConLeche.Cached ConLeche.Driver

/-- Exact chain of receipts for successful transitions. No constructor
    accepts a verdict bit, deserialized pointer or content digest alone. -/
inductive Authorized : Cache → Prop where
  | checked {ds : Array Declaration} (j : Jobs ds)
      (ok : JAll .verified maxNatSizeDefault j) : Authorized j.I.I
  | extended {s r : Cache} (old : Authorized s) (b : ByteArray)
      (ok : fork s b = some r) : Authorized r

structure Session where
  index : Cache
  evidence : Authorized index

def Session.child (parent : Session) (bytes : ByteArray) : Option Session :=
  match h : fork parent.index bytes with
  | some i => some ⟨i, .extended parent.evidence bytes h⟩
  | none => none

def Session.test (parent : Session) (bytes : ByteArray) : Bool := ask parent.index bytes

end HyperLean
