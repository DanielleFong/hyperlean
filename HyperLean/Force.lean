import LeanSquared.KernelProof.ForceLoop
import ProofGate.Semantics.Sharing

/-! Interpret physical recursive traces in the pinned ConLeche calculus.
No post-recursion representation or global equivalence of a native checker
is assumed. Only explicit external steps need a simulation. -/
namespace Megacook.ProofGate.Semantics.Force
open ConLeche ConLeche.Sem ConLeche.SetTheory ConLeche.Model.Rules
open Megacook.LeanSquared.KernelProof
open Megacook.LeanSquared.KernelProof.Heap
open Megacook.LeanSquared.KernelProof.ForceLoop

universe w
variable {V : Type w} [SetTheory V] {env : Env} {d : Nat}
  {M : Name → List Nat → V} {φ : Name → Nat} {extra : Lean.Expr → Lean.Expr → Prop}
  {s out : State} {h : Abstract} {t : Evaluator.Thunk} {p q : Ptr}

theorem return_sim (rules : RulesOK env M φ d extra) (ok : Valid extra s h)
    (cell : s.mem.closures p = some t) (run : Exec extra s (.force p t) (.ret q) out) :
    ∃ v, out.mem.values q = some v ∧ readForced out.mem p = some v ∧ Sim env M φ d t.decode v.decode := by
  obtain ⟨_, _, _, v, _, _, addr, readback, _, step⟩ := recursive_force run ok cell
  exact ⟨v, addr, readback, reductions rules step⟩

/-- In particular the original, untrusted proposal need not be correct
    when each candidate external step is filtered by the verified checker. -/
theorem validated_force (m : Model.EnvModel V env)
    (adv : Advice) (φ : Name → Nat) (d : Nat)
    (ok : Valid (fun a b => validate env d adv a = some b) s h)
    (cell : s.mem.closures p = some t)
    (run : Exec (fun a b => validate env d adv a = some b) s (.force p t) (.ret q) out) :
    ∃ v, out.mem.values q = some v ∧ readForced out.mem p = some v ∧
      Sim env m.normalize.M φ d t.decode v.decode :=
  return_sim (validated_rules m φ d adv) ok cell run

/-- New primitive case. The argument may need an entire force derivation
    before the Nat.succ rule sees a literal. -/
theorem force_succ (m : Model.EnvModel V env)
    (rules : RulesOK env m.normalize.M φ d extra) (ok : Valid extra s h)
    (cell : s.mem.closures p = some t) (run : Exec extra s (.force p t) (.ret q) out)
    (stored : natLitStored env = true) {n : Nat}
    (literal : out.mem.values q = some ⟨.lit (.natVal n), []⟩) :
    Sim env m.normalize.M φ d (.app (.const ``Nat.succ []) t.decode) (.lit (.natVal (n+1))) := by
  obtain ⟨v, addr, _, sim⟩ := return_sim rules ok cell run
  cases Option.some.inj (addr.symm.trans literal)
  intro E encoded framed
  cases encoded with
  | app fn arg =>
    cases fn with
    | const _ levels =>
      cases levels
      obtain ⟨W, readW, red, _⟩ := sim arg (Frame.app framed).2
      change Reads (.lit (.natVal n)) W at readW
      cases readW
      have final : ConLeche.Rules.Red env d _ (.lit (.natVal (n+1))) :=
        .natSucc stored red rfl
      exact ⟨_, .lit _, final, red_sound m.normalize (Model.rulesInputsS_of _ m.normalize_offBase _) final⟩

/-- For a hit with different raw arguments, derive the current forced
    spine and the table's post-loop validity. Keep the grading of the
    historical call explicit, as required by ConLeche's model. -/
theorem loop_shared (m : Model.EnvModel V env)
    (rules : RulesOK env m.normalize.M φ d extra)
    {db : Program} {calls : Calls} {fn i : Ptr} {slot : Apply} {old : Expr}
    {ts : List Evaluator.Thunk} {ps qs : List Ptr}
    (ok : Valid extra s h) (loop : Loop extra s ps ts qs out)
    (table : ValidCalls extra db s.mem calls)
    (arity : ps.length = (db fn).arity)
    (bits : Ptr → UInt64) (hit : lookup bits calls fn qs = .hit i q)
    (seen : calls i = some slot)
    (stored : Reads (Evaluator.spine (db fn).symbol slot.raw) old) (fo : Frame d old)
    (graded : ∀ σ, WellDenoted m.normalize.M φ σ ρ₀ old ∧
      eval m.normalize.M φ σ ρ₀ old ≠ pt) :
    ∃ v, out.mem.values q = some v ∧ ∀ {E R}, Reads (Evaluator.spine (db fn).symbol ts) E →
      Reads v.decode R → DefEqSem m.normalize.M φ d E R := by
  obtain ⟨stable, forced, _⟩ := loop_sound loop ok
  exact shared_result m rules (table.preserve stable.values)
    ((loop_length loop).1.symm.trans arity) forced bits hit seen stored fo graded

end Megacook.ProofGate.Semantics.Force
