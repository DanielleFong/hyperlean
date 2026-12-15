import ProofGate.Order
import ProofGate.Sound
import ConLeche.Model.PureChecker
import ConLeche.Model.IsModelJson
import ConLeche.Semantics.NoFalse
import ConLeche.Verify.IsModelRecords

namespace Megacook.ProofGate.Order
open ConLeche ConLeche.Frontend ConLeche.SetTheory
universe w

/-- No condition even on an adversarial priority function. -/
theorem permutation (ds : Array Declaration) (priority : Declaration → Nat) :
    (permute ds priority).toList.Perm ds.toList := by
  unfold permute
  rw [List.toList_toArray]
  apply List.mergeSort_perm

theorem original_covered {ds : Array Declaration} {pre : PreludeIx} {c : ConstantInfo}
    (hc : c ∈ constantsOf ds.toList) :
    c ∈ constantsOf (preparePrelude pre (reorder ds)).toList := by
  apply constantsOf_preparePrelude
  obtain ⟨d, hd, member⟩ := mem_constantsOf.mp hc
  have p : (reorder ds).toList.Perm ds.toList := permutation ds _
  exact mem_constantsOf.mpr ⟨d, p.mem_iff.mpr hd, member⟩

theorem retry_sound (V : Type w) [SetTheory V] (bytes : ByteArray) (proposal : Bool)
    (ok : exitCode (retry bytes proposal) = 0) : SoundInput V bytes := by
  have pass := (exit_zero_iff _).mp ok
  unfold retry at pass
  split at pass
  · contradiction
  · split at pass
    · contradiction
    · rename_i r parsed
      cases nonempty : r.decls.isEmpty with
      | true => rw [nonempty] at pass; contradiction
      | false =>
        simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at pass
        split at pass
        · contradiction
        · rename_i pre found
          split at pass
          · rename_i good
            have validated : Checked (preparePrelude pre (reorder r.decls)) := by
              unfold Checked
              rw [fold_of_checks good]
              rfl
            have model := ConLeche.model_exists V _ _ _ validated
            refine ⟨r, parsed, nonempty, ?_, ?_⟩
            · obtain ⟨m, hm⟩ := model
              exact ⟨m, hm.anti fun _ => original_covered⟩
            · intro c hc ty
              have member := original_covered (pre := pre) hc
              exact IsModel.no_False_constant model
                (checkDecls_declaresFalse_of_constant validated member ty) member ty
          · contradiction

theorem combined_sound (V : Type w) [SetTheory V] (bytes : ByteArray)
    (proposal : Bool) (weights : ByteArray)
    (ok : exitCode (combined bytes proposal weights) = 0) : SoundInput V bytes := by
  unfold combined at ok
  split at ok
  · exact retry_sound V bytes proposal ok
  · exact zero_exit_sound V bytes proposal weights ok

end Megacook.ProofGate.Order
