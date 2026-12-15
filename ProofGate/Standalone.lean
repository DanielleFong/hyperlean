import ProofGate.Sound

/- What would justify removing the independent pass?  Keep the native
   acceptance relation abstract until it has a source-level semantics.
   In particular, do not substitute the gated predicate for NativeAccept. -/
namespace Megacook.ProofGate.Standalone
open ConLeche ConLeche.Frontend ConLeche.Cached ConLeche.SetTheory
open Megacook.LeanSquared.Parallel
universe w

/-- This is the remaining semantic goal on checked, closed export runs.
    It is not asserted for the C ABI's explicit unchecked entry point. -/
def RawSound (V : Type w) [SetTheory V] (NativeAccept : ByteArray → Prop) : Prop :=
  ∀ b, NativeAccept b → SoundInput V b

def Decodes (b : ByteArray) (pre : PreludeIx) (r : ParseResultD) : Prop :=
  builtinPreludeE = .ok pre ∧ parseChunks [b] = .ok r ∧ r.decls.isEmpty = false

/-- A sufficient route through the reference semantics. Each job sees only
    the constants before its own index. This includes the prepared prelude. -/
def Covers (ds : Array Declaration) : Prop := ∀ i : Fin ds.size, JobOK ds i

def RefinesJobs (NativeAccept : ByteArray → Prop) : Prop :=
  ∀ b, NativeAccept b →
    ∃ pre r, Decodes b pre r ∧ Covers (preparePrelude pre r.decls)

/-- Needed for exact acceptance preservation when deleting the gate. -/
def NoVeto (NativeAccept : ByteArray → Prop) : Prop :=
  ∀ b, NativeAccept b → ∀ hints, exitCode (decideFile b true hints) = 0

theorem covering_succeeds (ds : Array Declaration) (h : Covers ds) (weights : ByteArray) :
    checkAll ds weights = true := by
  unfold checkAll
  dsimp only
  rw [parallelAll_eq, List.all_eq_true]
  intro i _
  have ok := h i
  unfold JobOK at ok
  rw [ok]
  rfl

/-- An equivalence about the work still required. Neither side is assumed
    true for the native binary. The parser, data and jobs all matter. -/
theorem obligations_iff (NativeAccept : ByteArray → Prop) :
    RefinesJobs NativeAccept ↔ NoVeto NativeAccept := by
  constructor
  · intro covered b ok hints
    obtain ⟨pre,r,⟨h₀,h₁,h₂⟩,jobs⟩ := covered b ok
    unfold decideFile
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h₀, h₁, h₂,
      covering_succeeds _ jobs hints]
    rfl
  · intro admittedAll b ok
    have accepted := (exit_zero_iff _).mp (admittedAll b ok ByteArray.empty)
    unfold decideFile at accepted
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
    split at accepted
    · contradiction
    · rename_i r parsed
      cases nonempty : r.decls.isEmpty with
      | true => rw [nonempty] at accepted; contradiction
      | false =>
        simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at accepted
        split at accepted
        · contradiction
        · rename_i pre found
          split at accepted
          · rename_i pass
            exact ⟨pre, r, ⟨found, parsed, nonempty⟩, checks_all pass⟩
          · contradiction

/-- Conditional theorem only. Proving the premise from actual C++ executions
    (or a direct semantic proof without this conservative reference) is open. -/
theorem sound_of_refinement (V : Type w) [SetTheory V] (NativeAccept : ByteArray → Prop)
    (refinement : RefinesJobs NativeAccept) : RawSound V NativeAccept := by
  intro b accepted
  exact zero_exit_sound V b true ByteArray.empty
    ((obligations_iff NativeAccept).mp refinement b accepted ByteArray.empty)

end Megacook.ProofGate.Standalone
