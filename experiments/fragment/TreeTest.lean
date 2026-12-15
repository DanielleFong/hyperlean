import HyperLean.Tree

open HyperLean HyperLean.Fragments ConLeche ConLeche.Driver ConLeche.Frontend ConLeche.Cached

def loadBase (path : String) : IO Session := do
  let .ok parsed ← parseStreamG (μ := IO) path 2 | throw (IO.userError "parse")
  let .ok pre := builtinPreludeE | throw (IO.userError "prelude")
  let jobs ← Jobs.build (preparePrelude pre parsed.decls)
  let (_, result) ← checkPool .verified maxNatSizeDefault (← IO.getStderr) .off 0 2 jobs
  let .ok ⟨ok⟩ := result | throw (IO.userError "base")
  return ⟨jobs.I.I, .checked jobs ok⟩

def exercise (base : Session) (route : ByteArray → UInt64) : IO Unit := do
  let text ← IO.FS.readFile "examples/fresh.ndjson"
  let bad ← IO.FS.readBinFile "examples/fresh-wrong.ndjson"
  let part := fun (name : String) => (text.replace "\"fresh\"" s!"\"{name}\"").toUTF8
  let a := part "lemmaA"
  let b := part "lemmaB"
  let c := part "lemmaC"
  let d := part "lemmaD"
  let e := part "lemmaE"
  let ab := walk (s := base.index) route .empty [a,b]
  unless ab.result.isSome && ab.checked == 2 && ab.hits == 0 do throw (IO.userError "cold")
  let ac := walk route ab.tree [a,c]
  unless ac.result.isSome && ac.hits == 1 && ac.checked == 1 do throw (IO.userError "fork")
  let abd := walk route ac.tree [a,b,d]
  unless abd.result.isSome && abd.hits == 2 && abd.checked == 1 do throw (IO.userError "sibling")
  let failed := walk route abd.tree [a,c,d,bad]
  unless failed.result.isNone && failed.hits == 2 && failed.checked == 2 do throw (IO.userError "wrong suffix")
  let acd := walk route failed.tree [a,c,d]
  unless acd.result.isSome && acd.hits == 2 && acd.checked == 1 do throw (IO.userError "rollback")
  let repeatAB := walk route acd.tree [a,b,d]
  unless repeatAB.hits == 3 && repeatAB.checked == 0 do throw (IO.userError "lost child")
  unless (walk route acd.tree [a,a]).result.isNone do throw (IO.userError "duplicate")
  unless query route acd.tree [a,b,d] e == some true do throw (IO.userError "leaf")
  unless query route acd.tree [a,c,d] bad == some false do throw (IO.userError "bad leaf")
  unless query route acd.tree [a,bad] e == none do throw (IO.userError "bad path")
  unless (walk route acd.tree [ByteArray.empty]).result.isNone do throw (IO.userError "empty")

def main : IO Unit := do
  let zero ← loadBase "examples/base-zero.ndjson"
  let one ← loadBase "examples/base-one.ndjson"
  let leaf ← IO.FS.readBinFile "examples/fresh.ndjson"
  unless zero.test leaf && !one.test leaf do throw (IO.userError "wrong base")
  exercise zero hash
  exercise zero (fun _ => 0)
  IO.println "Passed parent isolation, hash and forced-collision tree tests"
