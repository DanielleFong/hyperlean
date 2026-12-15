import HyperLean.Intern
import ConLeche.Driver.StreamParse
import Lean.Data.Json

open ConLeche ConLeche.Driver ConLeche.Frontend HyperLean.Intern

structure Census where
  pool : Pool := {}
  hits : Nat := 0
  roots : Nat := 0
  priorHits : Nat := 0

/-- Visit both type and proof. Prune on a checked hit. A root may be
    repeated inside its own declaration or across an earlier declaration. -/
def visit (boundary : Nat) (s : Census) (e : Expr) : Option Census := do
  let entry ← intern s.pool e
  if entry.hit then
    let prior := if entry.id.toNat < boundary then 1 else 0
    return {s with pool := entry.pool, hits := s.hits + 1, priorHits := s.priorHits + prior}
  let next := {s with pool := entry.pool}
  match e with
  | .app f a | .lam f a | .forallE f a =>
    visit boundary (← visit boundary next f) a
  | .letE ty val body =>
    let r ← visit boundary next ty
    visit boundary (← visit boundary r val) body
  | .proj _ _ a | .fvar _ a => visit boundary next a
  | _ => return next

def count (decls : Array Declaration) : Option Census := do
  let mut tally : Census := {}
  for d in decls do
    let .thmDecl val proof := d | continue
    let boundary := tally.pool.nodes.size
    tally ← visit boundary tally val.type
    tally ← visit boundary tally proof
    tally := {tally with roots := tally.roots + 1}
  return tally

def main (args : List String) : IO Unit := do
  -- Deliberately wrong routing entry must never produce a hit.
  let x := Expr.bvar 0
  let y := Expr.bvar 1
  let bad := Pool.mk #[x] (({} : Std.HashMap Expr UInt32).insert y 0)
  let some good := intern bad y | throw (IO.userError "missing fallback")
  if good.hit || good.id != 1 then throw (IO.userError "alias")
  for path in args do
    let .ok parsed ← parseStreamG (μ := IO) path 2 | throw (IO.userError "parse")
    let start ← IO.monoNanosNow
    let some tally := count parsed.decls | throw (IO.userError "32-bit capacity")
    let elapsed := (← IO.monoNanosNow) - start
    IO.println (Lean.Json.mkObj [
      ("file", Lean.toJson ((System.FilePath.mk path).fileName.getD "")),
      ("theorems", Lean.toJson tally.roots), ("terms", Lean.toJson tally.pool.nodes.size),
      ("priorHits", Lean.toJson tally.priorHits), ("hits", Lean.toJson tally.hits),
      ("elapsedNs", Lean.toJson elapsed)]).compress
