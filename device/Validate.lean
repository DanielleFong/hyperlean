module
import all LeanExport.Parse
import Lean.Replay

open Lean

private structure Cursor where
  visits : Nat := 0
  edits : Nat := 0

private abbrev Walk := StateT Cursor (Except String)
private def high : Nat := 2147483648

-- Replay the stream on the full Lean expressions, including annotations
-- that never crossed the device boundary. Fail before using a bad shift.
private partial def applyEdits (arg : Expr) (row : Array Nat) (e : Expr)
    (depth pending : Nat) : Walk Expr := do
  let here ← get
  if here.visits == 8192 then throw "capacity"
  set {here with visits := here.visits + 1}
  if e.looseBVarRange ≤ depth then return e
  if let .bvar idx := e then
    if here.edits == 512 then throw "capacity"
    let expected := if idx == depth then high + depth else idx - 1
    let token := if row[1]! == 0 then expected else row[here.edits + 2]?.getD (2*high)
    unless token == expected do throw "wrong edit"
    modify fun s => {s with edits := here.edits + 1}
    if token ≥ high then return arg.liftLooseBVars 0 (token - high)
    return mkBVar token
  if pending + 3 > 64 then throw "capacity"
  let visit := applyEdits arg row
  match e with
  | .app f x =>
    return .app (← visit f depth (pending+1)) (← visit x depth pending)
  | .proj n i x => return .proj n i (← visit x depth pending)
  | .forallE n ty body bi =>
    return .forallE n (← visit ty depth (pending+1)) (← visit body (depth+1) pending) bi
  | .lam n ty body bi =>
    return .lam n (← visit ty depth (pending+1)) (← visit body (depth+1) pending) bi
  | .letE n ty val body nd =>
    return .letE n (← visit ty depth (pending+2)) (← visit val depth (pending+1))
      (← visit body (depth+1) pending) nd
  | _ => throw "unknown open expression"

private def redex : Expr → Option (Expr × Expr)
  | .app (.lam _ _ body _) arg => some (body, arg)
  | .letE _ _ arg body _ => some (body, arg)
  | _ => none

private def replayOne (id : Nat) (body arg : Expr) (row : Array Nat) :
    Except String (Expr × Bool) := do
  unless row.size ≥ 2 && row.size ≤ 514 && row[0]! == id do throw "wrong id or length"
  let baseline := body.instantiate1 arg
  match (applyEdits arg row body 0 0).run {} with
  | .error "capacity" =>
    unless row.size == 2 && row[1]! == 0 do throw "false success"
    return (baseline, false)
  | .error error => throw error
  | .ok (rhs,finalState) =>
    unless row[1]! == finalState.visits && row.size == finalState.edits+2 do
      throw "wrong visit or edit count"
    unless Expr.equal rhs baseline do throw "substitution mismatch"
    return (rhs, true)

private def validate (table : Std.HashMap Nat Expr) (env : Environment)
    (rows : Array (Array Nat)) : Except String Json := do
  let mut i := 0
  let mut exactCount := 0
  let mut closed := 0
  let mut closedExact := 0
  for id in [0:table.size] do
    let some lhs := table[id]? | throw "sparse expression ids"
    let some (body,arg) := redex lhs | continue
    let some row := rows[i]? | throw "missing proposal"
    let (rhs, matched) ← replayOne id body arg row
    if matched then exactCount := exactCount + 1
    if !lhs.hasLooseBVars then
      unless Kernel.isDefEqGuarded env {} lhs rhs do throw "closed conversion refused"
      closed := closed + 1
      if matched then closedExact := closedExact + 1
    i := i + 1
  unless i == rows.size do throw "extra proposal"
  return Json.mkObj [("exact",toJson exactCount),("fallback",toJson (i-exactCount)),
    ("closedCompared",toJson closed),("closedFromDevice",toJson closedExact)]

public def main (args : List String) : IO Unit := do
  let input :: scripts := args | throw <| IO.userError "expected source and proposal paths"
  let start ← IO.monoNanosNow
  let (_,state) ← IO.FS.withFile input .read fun file =>
    LeanExport.Parse.M.run LeanExport.Parse.parseFile (.ofHandle file)
  let loaded ← IO.monoNanosNow
  let pool := [`Quot.mk, `Quot.ind, `Quot.lift].foldl (fun m n => m.erase n) state.constMap
  let kernel ← (← mkEmptyEnvironment).toKernelEnv.replay pool
  for (name,ci) in state.constMap do
    unless kernel.find? name == some ci do throw <| IO.userError s!"replay mismatch {name}"
  let env := Environment.ofKernelEnv kernel
  let ready ← IO.monoNanosNow
  IO.println (Json.mkObj [("lean",toJson Lean.versionString),("declarations",toJson state.constMap.size),
    ("parseNs",toJson (loaded-start)),("replayNs",toJson (ready-loaded))]).compress
  for path in scripts do
    let raw ← IO.FS.readFile path
    let script ← IO.ofExcept <| Json.parse raw
    let rows ← IO.ofExcept <| fromJson? (α := Array (Array Nat)) script
    let t ← IO.monoNanosNow
    let answer := validate state.exprMap env rows
    let row := match answer with
      | .ok stats => stats
      | .error msg => Json.mkObj [("refused",toJson msg)]
    IO.println (Json.mkObj [("validatorNs",toJson ((← IO.monoNanosNow)-t)),("result",row)]).compress
