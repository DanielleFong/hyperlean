module
public import Lean.Expr
import all Lean.Expr

/-!
The added decision route in Lean 4.36.0. Entry is after quick_is_def_eq
returns l_undef. Stock means control passes to the original reflection test.
The extractor checks the marked fragment against the actual release AST.
-/
@[expose] public section
namespace Megacook.LeanSquared.KernelProof.Dispatch
open Lean

structure Context where
  checkingEquations : Bool
  diagnostics : Bool
  safe : Bool
  maxHeartbeat : Nat

inductive Route where
  | accept
  | stock
  | raised
  deriving Repr, DecidableEq

/-- Unsupported is caught. Other exceptions propagate. Divergence is outside
this model of completed observations. -/
inductive Outcome (V : Type) where
  | value (v : V)
  | unsupported
  | raised

/-- The observation of Machine(env(), primitive) on an expression. Its closure
fixes the environment, primitive callback and starting evaluator state. -/
structure Machine (V : Type) where
  eval : Expr → Outcome V
  head : V → Expr
  noFields : V → Bool

def truth : Expr := .const ``Bool.true []

def emptyLevels : Expr → Bool
  | .const _ [] => true
  | _ => false

/-- C++ get_app_num_args increments a 32-bit unsigned counter on this target. -/
def appCount (e : Expr) : UInt32 := e.getAppNumArgs.toUInt32

-- BEGIN CLANG DISPATCH
def primitive (reduceProj : Expr → Bool → Bool → Option Expr)
    (reduceNat : Expr → Option Expr) (e : Expr) : Option Expr :=
  (bif (Expr.isProj e) then (reduceProj e false false) else (reduceNat e))

def outer (ctx : Context) (t s : Expr) : Bool :=
  (((((!ctx.checkingEquations) &&
    (!ctx.diagnostics)) &&
    ctx.safe) &&
    ((Expr.isConstOf t ``Bool.true) || (Expr.isConstOf s ``Bool.true))) &&
    (ctx.maxHeartbeat == 0))

def inner (right : Bool) (t s term : Expr) : Bool :=
  ((((((emptyLevels (bif right then s else t)) &&
    (Expr.isConstOf (Expr.getAppFn term) ``Decidable.decide)) &&
    ((appCount term) == 2)) &&
    (!(Expr.hasFVar term))) &&
    (!(Expr.hasMVar term))) &&
    (!(Expr.hasLooseBVars term)))

def candidate (ctx : Context) (t s : Expr) : Option Expr :=
  bif outer ctx t s then
    let right := (Expr.isConstOf s ``Bool.true)
    let term := (bif right then t else s)
    bif inner right t s term then some term else none
  else none

def finish {V : Type} (m : Machine V) : Outcome V → Route
  | .value v => bif (((m.noFields v) &&
      (Expr.isConstOf (m.head v) ``Bool.true)) &&
      (emptyLevels (m.head v))) then .accept else .stock
  | .unsupported => .stock
  | .raised => .raised

def route {V : Type} (ctx : Context) (m : Machine V) (t s : Expr) : Route :=
  match candidate ctx t s with
  | none => .stock
  | some term => finish m (m.eval term)
-- END CLANG DISPATCH

/-- These are the checks performed by the call site. They do not establish
well-typedness or the correctness of the evaluator. -/
def Eligible (ctx : Context) (term : Expr) : Prop :=
  ctx.checkingEquations = false ∧ ctx.diagnostics = false ∧ ctx.safe = true ∧
  ctx.maxHeartbeat = 0 ∧ term.getAppFn.isConstOf ``Decidable.decide = true ∧
  appCount term = 2 ∧ term.hasFVar = false ∧ term.hasMVar = false ∧
  term.hasLooseBVars = false

private theorem count_lower_bound (e : Expr) (n : Nat) : n ≤ e.getAppNumArgsAux n := by
  induction e generalizing n <;> try exact Nat.le_refl n
  case app f a ih _ => exact Nat.le_trans (Nat.le_succ n) (ih (n + 1))

/-- A two-argument spelling follows only with the C++ counter's range bound.
The guard tests the decision head by name, so its levels remain existential. -/
theorem Eligible.shape {ctx : Context} {e : Expr}
    (ok : Eligible ctx e) (bounded : e.getAppNumArgs < 2 ^ 32) :
    ∃ us p instanceArg, e = .app (.app (.const ``Decidable.decide us) p) instanceArg := by
  obtain ⟨_, _, _, _, named, count, _⟩ := ok
  have arity := congrArg UInt32.toNat count
  rw [appCount, Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt bounded] at arity
  change e.getAppNumArgs = 2 at arity
  cases e with
  | app f instanceArg =>
    cases f with
    | app head p =>
      cases head with
      | app g x =>
        have impossible := count_lower_bound g 3
        change g.getAppNumArgsAux 3 = 2 at arity
        rw [arity] at impossible
        contradiction
      | const n us =>
        have eq : n = ``Decidable.decide := by
          simpa [Expr.getAppFn, Expr.isConstOf] using named
        subst n
        exact ⟨us, p, instanceArg, rfl⟩
      | _ => cases named
    | _ => cases arity
  | _ => cases arity

private theorem exact_true {e : Expr} (named : e.isConstOf ``Bool.true = true)
    (empty : emptyLevels e = true) : e = truth := by
  cases e <;> try cases empty
  case const n us =>
    cases us with
    | cons => cases empty
    | nil =>
      have h : n = ``Bool.true := by simpa [Expr.isConstOf] using named
      rw [h]
      rfl

/-- The expression evaluated is exactly one original operand. The other one
must be the zero-universe-argument constant Bool.true. -/
theorem candidate_spec {ctx : Context} {t s term : Expr}
    (picked : candidate ctx t s = some term) :
    Eligible ctx term ∧ ((t = term ∧ s = truth) ∨ (s = term ∧ t = truth)) := by
  cases right : s.isConstOf ``Bool.true with
  | true =>
    simp [candidate, outer, inner, right] at picked
    obtain ⟨⟨⟨⟨flag, quiet⟩, safe⟩, budget⟩,
      ⟨⟨⟨⟨⟨⟨empty, decide⟩, arity⟩, free⟩, noMeta⟩, loose⟩, rfl⟩⟩ := picked
    exact ⟨⟨flag, quiet, safe, budget, decide, arity, free, noMeta, loose⟩,
      .inl ⟨rfl, exact_true right empty⟩⟩
  | false =>
    simp [candidate, outer, inner, right] at picked
    obtain ⟨⟨⟨⟨⟨flag, quiet⟩, safe⟩, left⟩, budget⟩,
      ⟨⟨⟨⟨⟨⟨empty, decide⟩, arity⟩, free⟩, noMeta⟩, loose⟩, rfl⟩⟩ := picked
    exact ⟨⟨flag, quiet, safe, budget, decide, arity, free, noMeta, loose⟩,
      .inr ⟨rfl, exact_true left empty⟩⟩

variable {V : Type} {m : Machine V} {ctx : Context} {t s : Expr}

/-- Exact acceptance condition, with no semantic assumptions on evaluation. -/
theorem accept_iff :
    route ctx m t s = .accept ↔
      ∃ e v, candidate ctx t s = some e ∧ m.eval e = .value v ∧
        m.noFields v = true ∧ m.head v = truth := by
  constructor
  · intro ok
    cases picked : candidate ctx t s with
    | none => rw [route, picked] at ok; cases ok
    | some e =>
      cases observed : m.eval e with
      | unsupported => simp [route, picked, observed, finish] at ok
      | raised => simp [route, picked, observed, finish] at ok
      | value v =>
        simp [route, picked, observed, finish] at ok
        exact ⟨e, v, rfl, observed, ok.1, exact_true ok.2.1 ok.2.2⟩
  · rintro ⟨e, v, picked, observed, bare, head⟩
    simp [route, picked, observed, finish, bare, head, truth, emptyLevels, Expr.isConstOf]

/-- Only the selected, fieldless evaluation needs a derivation. R can be
logical conversion in a fixed environment and local context. -/
theorem accept_sound {R : Expr → Expr → Prop}
    (symm : ∀ {x y}, R x y → R y x)
    (evalSound : ∀ e v, Eligible ctx e → m.eval e = .value v →
      m.noFields v = true → R e (m.head v))
    (ok : route ctx m t s = .accept) : R t s := by
  obtain ⟨e, v, picked, observed, bare, head⟩ := accept_iff.mp ok
  obtain ⟨eligible, orientation⟩ := candidate_spec picked
  have eq := evalSound e v eligible observed bare
  rw [head] at eq
  rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eq
  · exact symm eq

/-- Only the catch for need::Unsupported converts an exception to fallthrough.
No global rejection is manufactured from an operational failure. -/
theorem raised_iff :
    route ctx m t s = .raised ↔
      ∃ e, candidate ctx t s = some e ∧ m.eval e = .raised := by
  cases picked : candidate ctx t s with
  | none => simp [route, picked]
  | some e =>
    cases observed : m.eval e with
    | value v =>
      simp only [route, picked, observed, finish]
      cases gate : (m.noFields v && (m.head v).isConstOf ``Bool.true && emptyLevels (m.head v)) <;>
        simp [observed]
    | raised => simp [route, picked, observed, finish]
    | unsupported => simp [route, picked, observed, finish]

/-- Any normal case without a positive witness falls through, independently
of the result of the original checker. -/
theorem stock_iff :
    route ctx m t s = .stock ↔
      (¬ ∃ e v, candidate ctx t s = some e ∧ m.eval e = .value v ∧
        m.noFields v = true ∧ m.head v = truth) ∧
      (¬ ∃ e, candidate ctx t s = some e ∧ m.eval e = .raised) := by
  rw [← accept_iff, ← raised_iff]
  cases route ctx m t s <;> simp

theorem unsupported_stock {e : Expr} (picked : candidate ctx t s = some e)
    (unsupported : m.eval e = .unsupported) : route ctx m t s = .stock := by
  simp [route, picked, unsupported, finish]

theorem equation_checks_bypass (checking : ctx.checkingEquations = true) :
    route ctx m t s = .stock := by
  simp [route, candidate, outer, checking]

/-- The original continuation can inspect the post-probe machine state.
No assumption of identical resource counters or cache contents is built in. -/
def resume (next : Unit → Option Bool) : Route → Option Bool
  | .stock => next ()
  | .accept => some true
  | .raised => none

/-- Any affirmative answer either has a new conversion proof or came from the
original continuation. In particular there is no assumption of stock soundness. -/
theorem success_origin {R : Expr → Expr → Prop} {next : Unit → Option Bool}
    (symm : ∀ {x y}, R x y → R y x)
    (evalSound : ∀ e v, Eligible ctx e → m.eval e = .value v →
      m.noFields v = true → R e (m.head v))
    (ok : resume next (route ctx m t s) = some true) :
    R t s ∨ (route ctx m t s = .stock ∧ next () = some true) := by
  cases h : route ctx m t s with
  | accept => exact .inl (accept_sound symm evalSound h)
  | stock =>
    rw [h] at ok
    exact .inr ⟨rfl, ok⟩
  | raised => rw [h] at ok; cases ok

end Megacook.LeanSquared.KernelProof.Dispatch
