import ProofGate.Engine
import ConLeche.Verify.Cached.StreamIndex
import ConLeche.Model.IsModelJson
import ConLeche.Model.PureChecker
import ConLeche.Verify.IsModelRecords
import ConLeche.Semantics.NoFalse

/- The specification concerns the bytes of the *input*, not just a
   postcondition on our internal table. This file imports completed proofs.
   It does not import ConLeche.Challenge. -/
namespace Megacook.ProofGate
open Megacook.LeanSquared.Parallel
open ConLeche ConLeche.Frontend ConLeche.Cached ConLeche.SetTheory
universe w

def JobOK (ds : Array Declaration) (i : Fin ds.size) : Prop :=
  recordJob .verified natOpPinSets maxNatSizeDefault none (buildIndex ds).freeze i.val ds[i] =
    .ok ()

/-- Every declaration is checked at its original position, no matter how
    arbitrary the supplied priorities are. -/
theorem checks_all {ds : Array Declaration} {weights : ByteArray}
    (accepted : checkAll ds weights = true) : ∀ i : Fin ds.size, JobOK ds i := by
  unfold checkAll at accepted
  dsimp only at accepted
  rw [parallelAll_eq, List.all_eq_true] at accepted
  intro i
  have h := accepted i (List.mem_finRange i)
  unfold JobOK
  cases eq : recordJob .verified natOpPinSets maxNatSizeDefault none
      (buildIndex ds).freeze i.val ds[i] with
  | error err => rw [eq] at h; cases h
  | ok _ => rfl

theorem order_independent (ds : Array Declaration) (a b : ByteArray) :
    checkAll ds a = checkAll ds b := by
  unfold checkAll
  dsimp only
  rw [parallelAll_eq, parallelAll_eq]

theorem fold_of_checks {ds : Array Declaration} {weights : ByteArray}
    (pass : checkAll ds weights = true) :
    checkDecls .verified natOpPinSets maxNatSizeDefault ds =
      .ok (streamEnv ds.toList) := by
  exact checkDecls_of_jobs (justify := none) rfl fun i hi => checks_all pass ⟨i, hi⟩

def Checked (ds : Array Declaration) : Prop :=
  (checkDecls .verified natOpPinSets maxNatSizeDefault ds).isOk = true

theorem decomposition {b : ByteArray} {candidate : Bool} {weights : ByteArray}
    (accept : admitted (decideFile b candidate weights) = true) :
    candidate = true ∧ ∃ pre r, builtinPreludeE = .ok pre ∧ parseChunks [b] = .ok r ∧
      r.decls.isEmpty = false ∧ Checked (preparePrelude pre r.decls) := by
  cases candidate with
  | false => contradiction
  | true =>
    refine ⟨rfl, ?_⟩
    unfold decideFile at accept
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accept
    split at accept
    · contradiction
    · rename_i r parsed
      cases nonempty : r.decls.isEmpty with
      | true => rw [nonempty] at accept; contradiction
      | false =>
        simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at accept
        split at accept
        · contradiction
        · rename_i pre found
          split at accept
          · rename_i ok
            refine ⟨pre, r, found, parsed, nonempty, ?_⟩
            unfold Checked
            rw [fold_of_checks ok]
            rfl
          · contradiction

/-- A set-theoretic model of all original constants plus an explicit
    exclusion of any constant with the literal type False. The set-theory
    parameter is visible, as it is in the upstream model theorem. -/
def SoundInput (V : Type w) [SetTheory V] (b : ByteArray) : Prop :=
  ∃ r, parseChunks [b] = .ok r ∧ r.decls.isEmpty = false ∧
    (∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)) ∧
    ∀ c ∈ constantsOf r.decls.toList, c.type ≠ .const falseName []

theorem verified_stream_sound (V : Type w) [SetTheory V]
    {b : ByteArray} {pre : PreludeIx} {r : ParseResultD}
    (parsed : parseChunks [b] = .ok r) (nonempty : r.decls.isEmpty = false)
    (checked : Checked (preparePrelude pre r.decls)) : SoundInput V b := by
  have model := ConLeche.model_exists V _ _ _ checked
  refine ⟨r, parsed, nonempty, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := model
    exact ⟨m, hm.anti fun _ => constantsOf_preparePrelude⟩
  · intro c hc ty
    have member := constantsOf_preparePrelude (pre := pre) hc
    exact IsModel.no_False_constant model
      (checkDecls_declaresFalse_of_constant checked member ty) member ty

/-- No honesty assumption about the caller or the C++ accelerator. The
    executable gate itself checks all records on the very bytes named here. -/
theorem admission_sound (V : Type w) [SetTheory V]
    (b : ByteArray) (candidate : Bool) (weights : ByteArray)
    (accept : admitted (decideFile b candidate weights) = true) : SoundInput V b := by
  obtain ⟨_, pre, r, _, parsed, nonempty, checked⟩ := decomposition accept
  exact verified_stream_sound V parsed nonempty checked

theorem exit_zero_iff (v : Outcome) : exitCode v = 0 ↔ admitted v = true := by
  cases v <;> simp [exitCode, admitted]

theorem success_requires_proposal (bytes : ByteArray) (hints : ByteArray) :
    exitCode (decideFile bytes false hints) ≠ 0 := by
  change (2 : UInt32) ≠ 0
  decide

/-- Corresponds to the status chosen by main after a successful read.
    It covers all serialized declaration kinds, not only theorems. -/
theorem zero_exit_sound (V : Type w) [SetTheory V]
    (bytes : ByteArray) (nativeSaysYes : Bool) (hints : ByteArray)
    (ok : exitCode (decideFile bytes nativeSaysYes hints) = 0) : SoundInput V bytes :=
  admission_sound V bytes nativeSaysYes hints ((exit_zero_iff _).mp ok)

theorem file_order_independent (bytes : ByteArray) (proposal : Bool) (a b : ByteArray) :
    decideFile bytes proposal a = decideFile bytes proposal b := by
  unfold decideFile
  split
  · rfl
  · cases parseChunks [bytes] with
    | error => rfl
    | ok r =>
      simp only
      split
      · rfl
      · cases builtinPreludeE with
        | error => rfl
        | ok pre =>
          simp only
          rw [order_independent _ a b]

end Megacook.ProofGate
