import ProofGate.Semantics.Translation
import Bridge
import ConLeche.Model.Rules.RedSound

/- Interpret the closure evaluator's derivations in ConLeche's graded
   set-theoretic semantics. No untyped, unconditional beta law is assumed. -/
namespace Megacook.ProofGate.Semantics

open ConLeche ConLeche.Sem ConLeche.Model.Rules ConLeche.SetTheory
open Megacook.LeanSquared.KernelProof

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}
  {env : Env} {d : Nat} {extra : Lean.Expr → Lean.Expr → Prop}

/-- Forward simulation on a framed input. The target may use binder names
    different from those of the source, and the output must translate too. -/
def Sim (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat)
    (e f : Lean.Expr) : Prop :=
  ∀ {E}, Reads e E → Frame d E → ∃ F, Reads f F ∧ ConLeche.Rules.Red env d E F ∧ RedSem M φ d E F

/-- Only primitive rewrites need their own semantic argument. -/
def RulesOK (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat)
    (rules : Lean.Expr → Lean.Expr → Prop) : Prop :=
  ∀ {e f}, rules e f → Sim env M φ d e f

private theorem frame_proj {name : Name} {i : Nat} {e : Expr}
    (h : Frame d (.proj name i e)) : Frame d e := by
  obtain ⟨hw, hb, hl⟩ := h
  simp only [Expr.WScoped] at hw
  simp only [Expr.looseBVarsBounded] at hb
  exact ⟨hw, hb, fun l mem => hl l (by simpa [Expr.fvarLeaves] using mem)⟩

theorem reductions {e f : Lean.Expr} (rules : RulesOK env M φ d extra)
    (h : Evaluator.Reduction extra e f) : Sim env M φ d e f := by
  induction h with
  | refl e =>
    exact fun enc _ => ⟨_, enc, .refl, Red.refl_sound⟩
  | beta n t b bi a =>
    intro E enc framed
    cases enc with
    | app fn arg =>
      cases fn with
      | lam _ _ ht body =>
        exact ⟨_, body.instantiate arg (Frame.app framed).2.2.1, .beta, Red.beta_sound⟩
  | zeta n t v b nd =>
    intro E enc framed
    cases enc with
    | letE _ _ ht value body =>
      exact ⟨_, body.instantiate value (Frame.zeta framed).1.2.1, .zeta, Red.zeta_sound⟩
  | app _ a ih =>
    intro E enc framed
    cases enc with
    | app fn arg =>
      obtain ⟨F, out, step, proof⟩ := ih fn (Frame.app framed).1
      exact ⟨_, .app out arg, .appFn step, Red.appFn_sound proof⟩
  | proj n i _ ih =>
    intro E enc framed
    cases enc with
    | proj _ _ obj =>
      obtain ⟨F, out, step, proof⟩ := ih obj (frame_proj framed)
      exact ⟨_, .proj n i out, .projArg step, Red.projArg_sound proof⟩
  | rule h => exact rules h
  | trans _ _ ih₁ ih₂ =>
    intro E enc framed
    obtain ⟨mid, middle, l, left⟩ := ih₁ enc framed
    obtain ⟨F, out, r, right⟩ := ih₂ middle (left framed).1
    exact ⟨F, out, .trans l r, Red.trans_sound left right⟩

/-- The core machine needs no proof obligations on primitives. -/
theorem core_run {e : Lean.Expr} {v : Evaluator.Value} {fuel : Nat}
    (h : Evaluator.run (fun _ => none) fuel e = some v) : Sim env M φ d e v.decode :=
  reductions (fun impossible => False.elim impossible) (Evaluator.run_core_sound h)

theorem sim_eq {e f E F} (sim : Sim env M φ d e f) (left : Reads e E) (right : Reads f F) :
    DefEqSem M φ d E F := by
  intro frame _ σ ok _ wd _ nonpoint _
  obtain ⟨F', out, _, sound⟩ := sim left frame
  obtain rfl := out.unique right
  exact ((sound frame).2.2 σ ok wd nonpoint).2

/-- Use the *actual graded motive* that the semantic checker uses for
    definitional equality. Either orientation of the extracted route works. -/
theorem accepts {ext : Evaluator.Extension} {fuel : Nat} {ctx : Dispatch.Context}
    {t s : Lean.Expr} {T S : Expr} (ht : Reads t T) (hs : Reads s S)
    (rules : RulesOK env M φ d extra) (safe : Evaluator.Safe extra ext)
    (ok : Dispatch.route ctx (Dispatch.modeled ext fuel) t s = .accept) :
    DefEqSem M φ d T S := by
  cases Dispatch.accept_reduces safe ok with
  | inl step => exact sim_eq (reductions rules step) ht hs
  | inr step =>
    intro ft fs σ vt vs wt ws nt ns
    exact (sim_eq (reductions rules step) hs ht fs ft σ vs vt ws wt ns nt).symm

end Megacook.ProofGate.Semantics
