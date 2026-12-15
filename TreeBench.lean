import HyperLean.Tree
import Lean.Data.Json

/- Benchmark repeated branch submissions. All requests provide their full
   path. The last fragment is unique and goes through ask on both arms. -/
open HyperLean HyperLean.Fragments ConLeche ConLeche.Driver ConLeche.Frontend ConLeche.Cached

structure Proposal where
  path : List ByteArray
  leaf : ByteArray
  expected : Bool

def requests (length count : Nat) : IO (Array Proposal) := do
  let text ← IO.FS.readFile "examples/fresh.ndjson"
  let bad ← IO.FS.readFile "examples/fresh-wrong.ndjson"
  let make := fun (source name : String) => (source.replace "\"fresh\"" s!"\"{name}\"").toUTF8
  let mut batch := #[]
  for i in [:count] do
    -- Allocate each path separately. Byte equality has to inspect the data.
    let mut path := #[]
    for k in [:length] do
      path := path.push (make text s!"part{k}")
    let valid := i != 7 && i != 27
    let leaf := make (if valid then text else bad) s!"leaf{i}"
    batch := batch.push (Proposal.mk path.toList leaf valid)
  return batch

inductive Strategy where
  | replay
  | tree
  | handle
  deriving BEq, Repr

def Strategy.label : Strategy → String
  | .replay => "replay"
  | .tree => "tree"
  | .handle => "handle"

def trial (base : Session) (batch : Array Proposal) (length round : Nat)
    (strategy : Strategy) : IO Unit := do
  let mut tree : Tree base.index := .empty
  let mut hits := 0
  let mut checks := 0
  let mut refused := 0
  let mut saved : Option Cache := none
  let start ← IO.monoNanosNow
  for request in batch do
    let mut parent := none
    if strategy == .tree then
      let visit := walk hash tree request.path
      tree := visit.tree
      hits := hits + visit.hits
      checks := checks + visit.checked
      parent := visit.result
    else if strategy == .handle && saved.isSome then
      -- The caller already knows all prefix fragments are identical.
      parent := saved
      hits := hits + length
    else
      parent := request.path.foldlM fork base.index
      if strategy == .handle then saved := parent
      checks := checks + length
    let some s := parent | throw (IO.userError "prefix rejected")
    let verdict := ask s request.leaf
    if verdict != request.expected then throw (IO.userError "wrong answer")
    if !verdict then refused := refused + 1
  let elapsed := (← IO.monoNanosNow) - start
  unless hits + checks == batch.size * length && refused == 2 do
    throw (IO.userError "bad counters")
  IO.println (Lean.Json.mkObj [
    ("strategy", .str strategy.label), ("length", Lean.toJson length), ("round", Lean.toJson round),
    ("hits", Lean.toJson hits), ("prefixChecks", Lean.toJson checks),
    ("leafChecks", Lean.toJson batch.size), ("refused", Lean.toJson refused),
    ("elapsedNs", Lean.toJson elapsed)]).compress

def main : IO Unit := do
  let .ok parsed ← parseStreamG (μ := IO) "examples/base-zero.ndjson" 2 |
    throw (IO.userError "input")
  let .ok pre := builtinPreludeE | throw (IO.userError "prelude")
  let jobs ← Jobs.build (preparePrelude pre parsed.decls)
  let (_, result) ← checkPool .verified maxNatSizeDefault (← IO.getStderr) .off 0 2 jobs
  let .ok ⟨ok⟩ := result | throw (IO.userError "bad base")
  let base : Session := ⟨jobs.I.I, .checked jobs ok⟩
  for length in [0, 1, 8, 32, 128] do
    let batch ← requests length 32
    -- All six permutations. Include building the parent in every arm.
    let orders : List (List Strategy) :=
      [[.tree, .handle, .replay], [.replay, .handle, .tree],
       [.handle, .tree, .replay], [.replay, .tree, .handle],
       [.tree, .replay, .handle], [.handle, .replay, .tree]]
    for order in orders, round in [:6] do
      for strategy in order do
        trial base batch length round strategy
