import ProofGate.Semantics.Validation
import ProofGate.Semantics.Application

namespace Megacook.ProofGate.Semantics
open ConLeche ConLeche.Sem ConLeche.Model.Rules ConLeche.SetTheory
open Megacook.LeanSquared.KernelProof
universe w
variable {V : Type w} [SetTheory V] {env : Env} {d : Nat} {hint : Suggestion} {fuel : Nat}

theorem readClosed_ok {e E} (h : readClosed e = some E) :
    Reads e E ∧ Frame 0 E ∧ E.fvarLeaves = [] := by
  simp [readClosed, guard, Option.bind_eq_some_iff] at h
  obtain ⟨reader, bound⟩ := h
  have enc := of_reader reader
  obtain ⟨ws, leaves⟩ := enc.scoped 0
  exact ⟨enc, ⟨ws, bound, fun l mem => by simp [leaves] at mem⟩, leaves⟩

theorem Hole.congr (k : Hole) {x y} (h : ConLeche.Rules.DefEq env d x y) :
    ConLeche.Rules.DefEq env d (k.plug x) (k.plug y) := by
  induction k with
  | here => exact h
  | fn _ _ ih => exact .app ih .refl
  | arg _ _ ih => exact .app .refl ih
  | proj _ _ _ ih => exact .proj ih

theorem convert_sound (m : Model.EnvModel V env) {ta dom}
    (ok : convert env hint fuel ta dom = some ()) :
    ConLeche.Rules.DefEq env 0 ta dom := by
  simp [convert, Option.bind_eq_some_iff, guard] at ok
  obtain ⟨T, ht, S, hs, rfl, rfl, routed⟩ := ok
  obtain ⟨rt, ft, _⟩ := readClosed_ok ht
  obtain ⟨rs, fs, _⟩ := readClosed_ok hs
  have rules : RulesOK env m.normalize.M (fun _ => 0) 0 (fun e f => validate env 0 hint.advice e = some f) :=
    validated_rules m (fun _ => 0) 0 hint.advice
  apply Hole.congr
  cases Dispatch.accept_reduces (extra := fun e f => validate env 0 hint.advice e = some f)
      (fun _ _ h => h) routed with
  | inl h =>
    obtain ⟨_, out, red, _⟩ := reductions rules h rt ft
    cases out.unique rs
    exact .redL red .refl
  | inr h =>
    obtain ⟨_, out, red, _⟩ := reductions rules h rs fs
    cases out.unique rt
    exact .symm (.redL red .refl)

private theorem fromOption {α ε : Type} {r : Except ε α} {x}
    (h : r.toOption = some x) : r = .ok x := by
  cases r <;> simp_all [Except.toOption]

theorem application_infer (m : Model.EnvModel V env) {f a T}
    (ok : inferApp env hint fuel f a = some T) :
    ∃ E, readClosed (.app f a) = some E ∧ ConLeche.Rules.Infer env .full 0 E T := by
  simp [inferApp, Option.bind_eq_some_iff] at ok
  obtain ⟨F, rf, A, ra, tf, funOk, pi, reduced, rest⟩ := ok
  cases pi <;> try contradiction
  case forallE dom body =>
    simp [Option.bind_eq_some_iff] at rest
    obtain ⟨ta, argOk, ⟨_, accepted⟩, rfl⟩ := rest
    obtain ⟨hf, ff, _⟩ := readClosed_ok rf
    obtain ⟨ha, fa, _⟩ := readClosed_ok ra
    refine ⟨.app F A, ?_, .app (ConLeche.Rules.inferTypeCore_bridge (fromOption funOk))
      (ConLeche.Rules.whnf_bridge (fromOption reduced))
      (fun _ => ConLeche.Rules.inferTypeCore_bridge (fromOption argOk))
      (fun _ => convert_sound m accepted)⟩
    simp [readClosed, guard, (Reads.app hf ha).to_reader, Expr.looseBVarsBounded, ff.2.1, fa.2.1]

open ConLeche.Model ConLeche.SetModel

theorem application_member (m : Model.EnvModel V env) {f a T}
    (ok : inferApp env hint fuel f a = some T) :
    ∃ E, readClosed (.app f a) = some E ∧ ∀ φ : Name → Nat,
      WellDenotedTy m.normalize.M φ σ₀ ρ₀ T ∧
      eval m.normalize.M φ σ₀ ρ₀ E ∈ˢ eval m.normalize.M φ σ₀ ρ₀ T := by
  obtain ⟨E, read, derived⟩ := application_infer m ok
  obtain ⟨_, framed, leaves⟩ := readClosed_ok read
  refine ⟨E, read, fun φ => ?_⟩
  have inferred : InferSemFull m.normalize.M φ 0 E T :=
    infer_sound m.normalize (rulesInputsS_of _ m.normalize_offBase φ) derived
  exact ((inferred framed).2.2 σ₀ (fun l mem => by simp [leaves] at mem)).2

/-- Exclusion for the executable application checker. No honesty premise on
    the suggested occurrence, terms, result, or reduction algorithm. -/
theorem application_no_false (V : Type w) [SetTheory V]
    {ds : Array Declaration} {pins : List NatOpPinSet} {limit : Nat}
    (base : Cached.checkDecls .verified pins limit ds = .ok env)
    (hint : Suggestion) (fuel : Nat) (f a : Lean.Expr) :
    inferApp env hint fuel f a ≠ some (.const falseName []) := by
  intro bad
  obtain ⟨m⟩ := Cached.checkDecls_sound (V := V) base
  obtain ⟨E, _, member⟩ := application_member m bad
  obtain ⟨ty, mem⟩ := member (fun _ => 0)
  cases stored : env.find? falseName with
  | none =>
    apply ty.2.ne_pt
    rw [eval_const, List.map_nil, m.normalize_offBase.pt stored]
  | some ci =>
    have reserved : reservedBasisNames.contains falseName = true := by decide
    have pinned : m.normalize.M falseName [] = SetTheory.empty :=
      m.normalize.laws.basis_pinned.val stored reserved
        (by rw [m.normalize.laws.basis_pinned.lps_length stored reserved]; rfl)
        (by simp +decide [pinnedVal, pinnedValAt]) (by decide)
    rw [eval_const, List.map_nil, pinned] at mem
    exact not_mem_empty _ mem

end Megacook.ProofGate.Semantics
