import HyperLean.Sound

namespace HyperLean
open ConLeche ConLeche.Driver ConLeche.Frontend ConLeche.Cached ConLeche.SetTheory

variable {xs : List Declaration} {s t : Cache} {b : ByteArray}

/-- The no-allocation final probe and the branch-creating check agree,
    including refusals. The empty list cannot be a parsed fragment. -/
theorem probe_of_fork (h : xs.foldlM extend s = some t) (ne : xs ≠ []) :
    propose s xs = true := by
  induction xs generalizing s with
  | nil => contradiction
  | cons d ds ih =>
    rw [List.foldlM_cons] at h
    cases step : extend s d with
    | none => rw [step] at h; contradiction
    | some next =>
      rw [step] at h
      cases ds with
      | nil =>
        simp only [propose]
        unfold extend at step
        split at step
        · assumption
        · contradiction
      | cons d' ds' =>
        simp only [propose, step]
        exact ih h (by simp)

theorem check_iff_fork : ask s b = true ↔ ∃ t, fork s b = some t := by
  cases h : fragment b with
  | none => simp [ask, fork, h]
  | some ds =>
    have ne : ds ≠ [] := by
      obtain ⟨p, _, nonempty, rfl⟩ := fragment_origin h
      simpa using nonempty
    simp only [ask, fork, h, Option.bind_eq_bind, Option.bind_some]
    exact ⟨propose_witness, fun ⟨_, ok⟩ => probe_of_fork ok ne⟩

/-- Each component is a separate export, with fresh local numbering.
    The order of named declarations along this branch is fixed. -/
def history (chunks : List ByteArray) : Option (List Declaration) :=
  (chunks.mapM fragment).map List.flatten

theorem reassemble {chunks : List ByteArray} (valid : Valid xs s)
    (committed : chunks.foldlM fork s = some t) :
    ∃ added, history chunks = some added ∧ Valid (xs ++ added) t := by
  induction chunks generalizing xs s with
  | nil =>
    simp at committed
    subst t
    exact ⟨[], rfl, by simpa using valid⟩
  | cons bytes tail ih =>
    rw [List.foldlM_cons] at committed
    cases step : fork s bytes with
    | none => rw [step] at committed; contradiction
    | some next =>
      rw [step] at committed
      simp [fork, Option.bind_eq_some_iff] at step
      obtain ⟨ds, parsed, ok⟩ := step
      obtain ⟨more, all, final⟩ := ih (valid.batch ok) committed
      refine ⟨ds ++ more, ?_, by simpa using final⟩
      unfold history at all ⊢
      simp [Option.map_eq_some_iff] at all
      obtain ⟨parts, found, rfl⟩ := all
      simp [List.mapM_cons,parsed,found]

/-- The exact original base and all bytes committed on one branch are
    covered together. A sibling branch is never a premise. -/
theorem rooted (V : Type w) [SetTheory V] {ds : Array Declaration}
    {j : Jobs ds} (all : JAll .verified maxNatSizeDefault j)
    {chunks : List ByteArray} (committed : chunks.foldlM fork j.I.I = some t)
    (pass : ask t b = true) :
    ∃ added p, history chunks = some added ∧ parseChunks [b] = .ok p ∧
      p.decls.isEmpty = false ∧ HasModel V (ds.toList ++ added ++ p.decls.toList) := by
  obtain ⟨added, h, valid⟩ := reassemble (from_pool all) committed
  obtain ⟨p, parsed, ne, model⟩ := ask_sound V valid pass
  exact ⟨added, p, h, parsed, ne, model⟩

#print axioms check_iff_fork
#print axioms reassemble
#print axioms rooted
end HyperLean
