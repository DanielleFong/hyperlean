import HyperLean.Tree
import HyperLean.Provenance

namespace HyperLean.Fragments
open ConLeche ConLeche.Driver ConLeche.Frontend ConLeche.Cached ConLeche.SetTheory

/-- A successful query establishes a model for the base, precisely the
    ordered fragments traversed, and the final fresh proposal together. -/
theorem query_sound (V : Type w) [SetTheory V] {ds : Array Declaration}
    {j : Jobs ds} (all : JAll .verified maxNatSizeDefault j)
    (route : ByteArray → UInt64) (tree : Tree j.I.I) (chunks : List ByteArray)
    (leaf : ByteArray) (ok : query route tree chunks leaf = some true) :
    ∃ added p, history chunks = some added ∧ parseChunks [leaf] = .ok p ∧
      p.decls.isEmpty = false ∧ HasModel V (ds.toList ++ added ++ p.decls.toList) := by
  rw [query_exact] at ok
  obtain ⟨_, checked, pass⟩ := Option.map_eq_some_iff.mp ok
  exact rooted V all checked pass

#print axioms query_sound
end HyperLean.Fragments
