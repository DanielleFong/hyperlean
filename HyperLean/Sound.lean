import HyperLean.Session
import HyperLean.Cache
import ProofGate.Sound

namespace HyperLean
open ConLeche ConLeche.Cached ConLeche.Frontend ConLeche.Driver ConLeche.SetTheory
universe w

abbrev Run := DeclsRun .verified natOpPinSets maxNatSizeDefault none

/-- Index agreement, a checked serial history and preservation of uniqueness.
    The declaration list and chain exist in the proof only. -/
structure Valid (xs : List Declaration) (s : Cache) : Prop where
  lookup : IndexSpec xs s
  replay : Run xs (0, mkFEnv Env.empty) (xs.length, mkFEnv (streamEnv xs))
  chain : PushChain Env.empty (mkFEnv (streamEnv xs))

variable {xs ys : List Declaration} {s r : Cache} {d : Declaration}

theorem from_pool {ds : Array Declaration} {j : Jobs ds}
    (ok : JAll .verified maxNatSizeDefault j) : Valid ds.toList j.I.I := by
  have checked : ∀ k (hk : k < ds.size), 0 ≤ k →
      recordJob .verified natOpPinSets maxNatSizeDefault none
        (buildIndex ds).freeze k ds[k] = .ok () := by
    intro k hk _
    have one := ok k hk
    rw [j.hside, j.hI] at one
    exact one
  obtain ⟨fe, replay, chain, eq⟩ := jobs_run_from (s := 0)
    (by simp [NodupNames, streamEnv, Env.empty]) checked ds.size (by omega) (by omega)
  simp only [List.take_of_length_le (show ds.toList.length ≤ ds.size by simp),
    List.take_zero, List.drop_zero] at replay chain eq
  subst fe
  rw [j.hI]
  exact ⟨buildIndex_spec ds, by rw [Array.length_toList]; exact replay, chain⟩

theorem Valid.checked (valid : Valid xs s) :
    Cached.checkDecls .verified natOpPinSets maxNatSizeDefault xs.toArray =
      .ok (streamEnv xs) := by
  apply checkDecls_of_run .verified (justify := none) (fe := mkFEnv (streamEnv xs)) (n := xs.length)
  change Run xs.toArray.toList _ _
  rw [List.toList_toArray]
  exact valid.replay

/-- The end view of a checked prefix agrees with the serial environment.
    The caller cannot smuggle a constant in by using the same numeric ID. -/
theorem Valid.twin (valid : Valid xs s) : Twin (mkFEnv (streamEnv xs)) (s.freeze.view s.firsts.size) := by
  have nd : NodupNames (streamEnv xs) := valid.chain.2.2.1 (by simp [NodupNames, Env.empty])
  have hc : (streamEnv xs).consts = (recsConsts xs).reverse := by
    simpa [Env.empty] using streamEnv_consts xs Env.empty
  unfold NodupNames at nd
  rw [hc, List.map_reverse] at nd
  rw [valid.lookup.size]
  exact viewTwin (rest := []) (by simpa using valid.lookup) rfl
    ((List.reverse_perm _).nodup_iff.mp nd)

/-- The new declaration is actually checked. Transfer the local check at
    the frozen view to a serial step with the same new constants and tables. -/
theorem Valid.push (valid : Valid xs s) (ok : permits s d = true) :
    Valid (xs ++ [d]) (s.add d) := by
  unfold permits recordJob at ok
  let old := mkFEnv (streamEnv xs)
  rcases checkRecordC_twin (mode := .verified) natOpPinSets none valid.twin d
      {maxNatSize := maxNatSizeDefault} with
    ⟨err, _, rejected⟩ | ⟨_, _, st, accepted, _, L, Q, rfl, rfl⟩
  · rw [rejected] at ok; contradiction
  have delta := checkRecordC_pushes (pins := natOpPinSets) .verified none old d
    {maxNatSize := maxNatSizeDefault} _ st accepted
  have link := checkRecordC_push (pins := natOpPinSets) .verified none valid.chain d
    {maxNatSize := maxNatSizeDefault} _ st accepted
  have step : declStep .verified natOpPinSets maxNatSizeDefault none (xs.length, old) d =
      .ok (xs.length+1, FEnv.pushDelta L Q old) := by
    simp [declStep, old, accepted]
  have next : FEnv.pushDelta L Q old = mkFEnv (streamEnv (xs ++ [d])) := by
    rw [delta, pushDelta_mkFEnv]
    congr 1
    simp [streamEnv, List.foldl_append]
  rw [next] at step
  rw [show FEnv.pushDelta L Q (mkFEnv (streamEnv xs)) = _ from next] at link
  exact ⟨valid.lookup.add d, by simpa only [List.length_append, List.length_singleton]
    using (DeclsRun.snoc .verified valid.replay step), link⟩

theorem Valid.advance (valid : Valid xs s) (ok : extend s d = some r) :
    Valid (xs ++ [d]) r := by
  unfold extend at ok
  split at ok
  · rename_i hit
    cases ok
    exact valid.push hit
  · contradiction

theorem Valid.batch (valid : Valid xs s) (ok : ys.foldlM extend s = some r) :
    Valid (xs ++ ys) r := by
  induction ys generalizing xs s with
  | nil =>
    simp at ok
    subst r
    simpa using valid
  | cons y ys ih =>
    rw [List.foldlM_cons] at ok
    cases h : extend s y with
    | none => rw [h] at ok; contradiction
    | some t =>
      rw [h] at ok
      simpa using ih (valid.advance h) ok

theorem propose_witness (ok : propose s ys = true) :
    ∃ t, ys.foldlM extend s = some t := by
  induction ys generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp only [propose] at ok
      exact ⟨s.add y, by simp [extend, ok]⟩
    | cons z zs =>
      simp only [propose] at ok
      cases h : extend s y with
      | none => rw [h] at ok; contradiction
      | some t =>
        rw [h] at ok
        rw [List.foldlM_cons, h]
        exact ih ok

theorem fragment_origin {b : ByteArray} (ok : fragment b = some ys) :
    ∃ parsed, parseChunks [b] = .ok parsed ∧ parsed.decls.isEmpty = false ∧
      parsed.decls.toList = ys := by
  unfold fragment at ok
  cases h : parseChunks [b] with
  | error e => rw [h] at ok; contradiction
  | ok p =>
    rw [h] at ok
    simp [Except.toOption, guard, Option.bind_eq_some_iff] at ok
    exact ⟨p, rfl, by simpa using ok.1, ok.2⟩

theorem Valid.forked {b : ByteArray} (valid : Valid xs s) (ok : fork s b = some r) :
    ∃ p, parseChunks [b] = .ok p ∧ p.decls.isEmpty = false ∧ Valid (xs ++ p.decls.toList) r := by
  simp [fork, Option.bind_eq_some_iff] at ok
  obtain ⟨ys, found, pass⟩ := ok
  obtain ⟨p, parsed, ne, rfl⟩ := fragment_origin found
  exact ⟨p, parsed, ne, valid.batch pass⟩

/-- Includes the original declarations and the proposed fragment. -/
def HasModel (V : Type w) [SetTheory V] (ds : List Declaration) : Prop :=
  (∃ model, IsModel V model (· ∈ constantsOf ds)) ∧
  ∀ c ∈ constantsOf ds, c.type ≠ .const falseName []

theorem Valid.model (V : Type w) [SetTheory V] (valid : Valid xs s) : HasModel V xs := by
  have ok : (Cached.checkDecls .verified natOpPinSets maxNatSizeDefault xs.toArray).isOk = true := by
    rw [valid.checked]; rfl
  have model := ConLeche.model_exists V _ _ _ ok
  change HasModel V xs
  rw [← show xs.toArray.toList = xs from List.toList_toArray]
  refine ⟨model, ?_⟩
  intro c member ty
  exact IsModel.no_False_constant model
    (checkDecls_declaresFalse_of_constant ok member ty) member ty

theorem ask_sound (V : Type w) [SetTheory V] {b : ByteArray} (valid : Valid xs s)
    (pass : ask s b = true) :
    ∃ p, parseChunks [b] = .ok p ∧ p.decls.isEmpty = false ∧ HasModel V (xs ++ p.decls.toList) := by
  unfold ask at pass
  cases h : fragment b with
  | none => rw [h] at pass; contradiction
  | some proposed =>
    rw [h] at pass
    obtain ⟨r, hr⟩ := propose_witness pass
    obtain ⟨p, parsed, ne, v⟩ := valid.forked (b := b) (r := r) (by rw [fork,h]; exact hr)
    exact ⟨p,parsed,ne,v.model V⟩

theorem Authorized.valid (auth : Authorized s) : ∃ xs, Valid xs s := by
  induction auth with
  | checked j ok => exact ⟨_, from_pool ok⟩
  | extended _ _ ok ih =>
    obtain ⟨_, valid⟩ := ih
    obtain ⟨_, _, _, next⟩ := valid.forked ok
    exact ⟨_, next⟩

/-- A single history works for every client request to the same handle.
    Each success concerns the parsed fragment together with that history. -/
theorem session_sound (V : Type w) [SetTheory V] (session : Session) :
    ∃ xs, Valid xs session.index ∧ HasModel V xs ∧
      ∀ b, session.test b = true →
      ∃ p, parseChunks [b] = .ok p ∧ p.decls.isEmpty = false ∧ HasModel V (xs ++ p.decls.toList) := by
  obtain ⟨xs, valid⟩ := session.evidence.valid
  exact ⟨xs, valid, valid.model V, fun _ pass => ask_sound V valid pass⟩

end HyperLean
