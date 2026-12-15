import LeanSquared.KernelProof.Evaluator
import ConLeche.Verify.Subst

/- A partial relation between actual Lean syntax and the pinned reference
   calculus. No placeholder for a local, level metavariable or expression
   metavariable. Erasure covers binder annotations and metadata only. -/
namespace Megacook.ProofGate.Semantics
open ConLeche
open Megacook.LeanSquared.KernelProof

def level : Lean.Level → Option Level
  | .zero => some .zero
  | .param n => some (.param (Name.ofLeanName n))
  | .succ u => Level.succ <$> level u
  | .max a b => return .max (← level a) (← level b)
  | .imax a b => return .imax (← level a) (← level b)
  | .mvar _ => none

def literal : Lean.Literal → Literal
  | .natVal n => .natVal n
  | .strVal s => .strVal s

inductive Reads : Lean.Expr → Expr → Prop where
  | bvar (i) : Reads (.bvar i) (.bvar i)
  | sort {u v} (h : level u = some v) : Reads (.sort u) (.sort v)
  | const (n) {us : List Lean.Level} {vs} (h : us.mapM level = some vs) :
      Reads (.const n us) (.const (Name.ofLeanName n) vs)
  | lit (l) : Reads (.lit l) (.lit (literal l))
  | app {f a F A} (hf : Reads f F) (ha : Reads a A) : Reads (.app f a) (.app F A)
  | lam (n bi) {t b T B} (ht : Reads t T) (hb : Reads b B) :
      Reads (.lam n t b bi) (.lam T B)
  | pi (n bi) {t b T B} (ht : Reads t T) (hb : Reads b B) :
      Reads (.forallE n t b bi) (.forallE T B)
  | letE (n nd) {t v b T V B} (ht : Reads t T) (hv : Reads v V) (hb : Reads b B) :
      Reads (.letE n t v b nd) (.letE T V B)
  | proj (n i) {e E} (he : Reads e E) : Reads (.proj n i e) (.proj (Name.ofLeanName n) i E)
  | metadata (md) {e E} (he : Reads e E) : Reads (.mdata md e) E

def readExpr : Lean.Expr → Option Expr
  | .bvar i => some (.bvar i)
  | .sort u => Expr.sort <$> level u
  | .const n us => Expr.const (Name.ofLeanName n) <$> us.mapM level
  | .lit l => some (.lit (literal l))
  | .app f a => return .app (← readExpr f) (← readExpr a)
  | .lam _ t b _ => return .lam (← readExpr t) (← readExpr b)
  | .forallE _ t b _ => return .forallE (← readExpr t) (← readExpr b)
  | .letE _ t v b _ => return .letE (← readExpr t) (← readExpr v) (← readExpr b)
  | .proj n i e => Expr.proj (Name.ofLeanName n) i <$> readExpr e
  | .mdata _ e => readExpr e
  | .mvar _ | .fvar _ => none

theorem Reads.scoped {e E} (h : Reads e E) (d : Nat) :
    Expr.WScoped d E ∧ E.fvarLeaves = [] := by
  induction h <;> simp_all [Expr.WScoped, Expr.fvarLeaves]

theorem Reads.to_reader {e E} (h : Reads e E) : readExpr e = some E := by
  induction h <;> simp_all [readExpr]

theorem Reads.unique {e E F} (a : Reads e E) (b : Reads e F) : E = F :=
  Option.some.inj (a.to_reader.symm.trans b.to_reader)

theorem of_reader {e E} (h : readExpr e = some E) : Reads e E := by
  induction e generalizing E <;> simp [readExpr, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  case bvar => subst E; constructor
  case lit => subst E; constructor
  case sort => obtain ⟨_, eq, rfl⟩ := h; exact .sort eq
  case const => obtain ⟨_, eq, rfl⟩ := h; exact .const _ eq
  case app f a hf ha => obtain ⟨_, x, _, y, rfl⟩ := h; exact .app (hf x) (ha y)
  case lam n t b bi ht hb => obtain ⟨_, x, _, y, rfl⟩ := h; exact .lam n bi (ht x) (hb y)
  case forallE n t b bi ht hb => obtain ⟨_, x, _, y, rfl⟩ := h; exact .pi n bi (ht x) (hb y)
  case letE n t v b nd ht hv hb =>
    obtain ⟨_, x, _, y, _, z, rfl⟩ := h; exact .letE n nd (ht x) (hv y) (hb z)
  case proj n i e ih => obtain ⟨_, x, rfl⟩ := h; exact .proj n i (ih x)
  case mdata md e ih => exact .metadata md (ih h)

private theorem shift_under {k : Nat} {f : Nat → Nat}
    (hf : ∀ i, f i = if i ≥ k then i+1 else i) :
    ∀ i, Evaluator.underRen f i = if i ≥ k+1 then i+1 else i := by
  intro i
  cases i with
  | zero => simp [Evaluator.underRen]
  | succ i => simp [Evaluator.underRen, hf]; split <;> rfl

theorem Reads.shift {e E} (h : Reads e E) (k : Nat) (f : Nat → Nat)
    (hf : ∀ i, f i = if i ≥ k then i+1 else i) :
    Reads (Evaluator.rename f e) (Expr.liftLooseBVars 1 k E) := by
  induction h generalizing k f with
  | bvar i =>
    simp only [Evaluator.rename, Expr.liftLooseBVars, hf]
    split <;> exact .bvar _
  | sort ok => exact .sort ok
  | const n ok => exact .const n ok
  | lit x => exact .lit x
  | app _ _ a b => exact .app (a k f hf) (b k f hf)
  | lam n bi _ _ a b => exact .lam n bi (a k f hf) (b _ _ (shift_under hf))
  | pi n bi _ _ a b => exact .pi n bi (a k f hf) (b _ _ (shift_under hf))
  | letE n nd _ _ _ a b c => exact .letE n nd (a k f hf) (b k f hf) (c _ _ (shift_under hf))
  | proj n i _ a => exact .proj n i (a k f hf)
  | metadata d _ a => exact .metadata d (a k f hf)

def Matches (sub : Evaluator.Sub) (v : Expr) (k : Nat) : Prop :=
  ∀ i, Reads (sub i) ((Expr.bvar i).instantiate1 v k)

private theorem matches_under {sub : Evaluator.Sub} {v k} (h : Matches sub v k)
    (closed : Expr.looseBVarsBounded 0 v = true) : Matches (Evaluator.under sub) v (k+1) := by
  intro i
  cases i with
  | zero => simp [Evaluator.under, Evaluator.push, Expr.instantiate1]; exact .bvar _
  | succ i =>
    have x := (h i).shift 0 Nat.succ (by intro j; simp)
    have lift : Expr.liftLooseBVars 1 0 v = v := by
      simpa [Expr.instantiate1Lift, Expr.instantiate1] using
        Expr.instantiate1Lift_eq_instantiate1 closed (.bvar 1) 1
    simp only [Evaluator.under, Evaluator.push]
    by_cases same : i = k
    · subst i; simpa [Expr.instantiate1, lift] using x
    · by_cases lt : k < i
      · have dec : i - 1 + 1 = i := by omega
        simpa [Expr.instantiate1, same, lt, Expr.liftLooseBVars, dec, show i>k from lt] using x
      · simpa [Expr.instantiate1, same, show ¬i>k from lt, Expr.liftLooseBVars] using x

theorem Reads.subst {e E} (h : Reads e E) {v : Expr}
    (closed : Expr.looseBVarsBounded 0 v = true) {sub k} (hs : Matches sub v k) :
    Reads (Evaluator.subst sub e) (E.instantiate1 v k) := by
  induction h generalizing sub k with
  | bvar i => exact hs i
  | sort ok => exact .sort ok
  | const n ok => exact .const n ok
  | lit x => exact .lit x
  | app _ _ a b => exact .app (a hs) (b hs)
  | lam n bi _ _ a b => exact .lam n bi (a hs) (b (matches_under hs closed))
  | pi n bi _ _ a b => exact .pi n bi (a hs) (b (matches_under hs closed))
  | letE n nd _ _ _ a b c => exact .letE n nd (a hs) (b hs) (c (matches_under hs closed))
  | proj n i _ a => exact .proj n i (a hs)
  | metadata d _ a => exact .metadata d (a hs)

theorem Reads.instantiate {e E v V} (h : Reads e E) (arg : Reads v V)
    (closed : Expr.looseBVarsBounded 0 V = true) :
    Reads (Evaluator.instantiate e v) (E.instantiate1 V) := by
  apply h.subst closed
  intro i
  cases i with
  | zero => simpa [Expr.instantiate1, Evaluator.push] using arg
  | succ i => simp [Expr.instantiate1, Evaluator.push]; exact .bvar _

end Megacook.ProofGate.Semantics
