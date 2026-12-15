import ProofGate.Semantics.ReuseSound
import HyperLean.Sound

namespace HyperLean.Binder
open ConLeche Megacook.ProofGate.Semantics

/-- An explicit source transformation. No freshness requirement is needed
because occurrences refer to binders by de Bruijn index. -/
structure Retag where
  name : Lean.Name → Lean.Name
  info : Lean.BinderInfo → Lean.BinderInfo

def retag (r : Retag) : Lean.Expr → Lean.Expr
  | .app f a => .app (retag r f) (retag r a)
  | .lam n t b bi => .lam (r.name n) (retag r t) (retag r b) (r.info bi)
  | .forallE n t b bi => .forallE (r.name n) (retag r t) (retag r b) (r.info bi)
  | .letE n t v b nd => .letE (r.name n) (retag r t) (retag r v) (retag r b) nd
  | .proj n i e => .proj n i (retag r e)
  | .mdata d e => .mdata d (retag r e)
  | e => e

theorem retag_read (r : Retag) (e : Lean.Expr) : readExpr (retag r e) = readExpr e := by
  induction e <;> simp_all [retag, readExpr]

theorem retag_closed (r : Retag) (e : Lean.Expr) : readClosed (retag r e) = readClosed e := by
  unfold readClosed
  rw [retag_read]

/-- Two failed translations never constitute a match. -/
private def presentEq {α : Type} [DecidableEq α] : Option α → Option α → Bool
  | some x, some y => decide (x = y)
  | _, _ => false

private theorem presentEq_sound {α : Type} [DecidableEq α] {x y : Option α}
    (h : presentEq x y = true) : ∃ z, x = some z ∧ y = some z := by
  cases x <;> cases y <;> simp [presentEq] at h
  exact ⟨_, rfl, congrArg some h.symm⟩

/-- Compare the actual Lean trees. Ignore binder names and lambda/Pi binder
annotations only. Preserve let flags. Decline open local constants, holes,
arbitrary metadata and levels the reference calculus cannot translate. -/
def same : Lean.Expr → Lean.Expr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => presentEq (level u) (level v)
  | .const c us, .const d vs =>
    decide (c = d) && presentEq (us.mapM level) (vs.mapM level)
  | .lit l, .lit r => decide (literal l = literal r)
  | .app f a, .app g b => same f g && same a b
  | .lam _ t b _, .lam _ u c _ => same t u && same b c
  | .forallE _ t b _, .forallE _ u c _ => same t u && same b c
  | .letE _ t v b nd, .letE _ u w c md =>
    nd == md && same t u && same v w && same b c
  | .proj n i a, .proj m j b => decide (n = m) && i == j && same a b
  | _, _ => false

/-- Every supported term still hits after arbitrary binder retagging.
Unsupported terms remain misses. -/
theorem retag_hit (r : Retag) (e : Lean.Expr) :
    same e (retag r e) = same e e := by
  induction e <;> simp_all [retag, same]

/-- No extensional equality law for Lean.Expr's native BEq is needed. -/
theorem same_reads {a b : Lean.Expr} (h : same a b = true) :
    ∃ E, Reads a E ∧ Reads b E := by
  induction a generalizing b <;> cases b <;> simp [same] at h
  case bvar.bvar => subst_vars; exact ⟨_, .bvar _, .bvar _⟩
  case sort.sort =>
    obtain ⟨_, x, y⟩ := presentEq_sound h
    exact ⟨_, .sort x, .sort y⟩
  case const.const =>
    obtain ⟨rfl, levels⟩ := h
    obtain ⟨_, x, y⟩ := presentEq_sound levels
    exact ⟨_, .const _ x, .const _ y⟩
  case lit.lit =>
    refine ⟨_, .lit _, ?_⟩
    rw [h]
    exact .lit _
  case app.app f a hf ha _ _ =>
    obtain ⟨_, x, y⟩ := hf h.1
    obtain ⟨_, s, t⟩ := ha h.2
    exact ⟨_, .app x s, .app y t⟩
  case lam.lam n t b bi ht hb _ _ _ _ =>
    obtain ⟨_, x, y⟩ := ht h.1
    obtain ⟨_, s, t⟩ := hb h.2
    exact ⟨_, .lam _ _ x s, .lam _ _ y t⟩
  case forallE.forallE n t b bi ht hb _ _ _ _ =>
    obtain ⟨_, x, y⟩ := ht h.1
    obtain ⟨_, s, t⟩ := hb h.2
    exact ⟨_, .pi _ _ x s, .pi _ _ y t⟩
  case letE.letE n t v b nd ht hv hb _ _ _ _ _ =>
    obtain ⟨_, x, y⟩ := ht h.1.1.2
    obtain ⟨_, u, v⟩ := hv h.1.2
    obtain ⟨_, s, t⟩ := hb h.2
    exact ⟨_, .letE _ _ x u s, .letE _ _ y v t⟩
  case proj.proj n i a ha _ _ _ =>
    obtain ⟨⟨rfl, rfl⟩, step⟩ := h
    obtain ⟨_, x, y⟩ := ha step
    exact ⟨_, .proj _ _ x, .proj _ _ y⟩

theorem same_read {a b : Lean.Expr} (h : same a b = true) :
    readExpr a = readExpr b := by
  obtain ⟨_, x, y⟩ := same_reads h
  exact x.to_reader.trans y.to_reader.symm

theorem same_closed {a b : Lean.Expr} (h : same a b = true) :
    readClosed a = readClosed b := by
  unfold readClosed
  rw [same_read h]


/-! Theorem records and ordered prefix reuse. -/

def readTheorem (item : Lean.TheoremVal) : Option Declaration := do
  let ty ← readClosed item.type
  let proof ← readClosed item.value
  return .thmDecl ⟨Name.ofLeanName item.name,
    item.levelParams.map Name.ofLeanName, ty⟩ proof

def sameTheorem (x y : Lean.TheoremVal) : Bool :=
  decide (x.name = y.name) && decide (x.levelParams = y.levelParams) &&
    decide (x.all = y.all) && same x.type y.type && same x.value y.value

theorem same_theorem {x y : Lean.TheoremVal} (ok : sameTheorem x y = true) :
    readTheorem x = readTheorem y := by
  simp [sameTheorem] at ok
  obtain ⟨⟨⟨⟨name, params⟩, _⟩, ty⟩, proof⟩ := ok
  unfold readTheorem
  rw [name, params, same_closed ty, same_closed proof]

def retagTheorem (r : Retag) (item : Lean.TheoremVal) : Lean.TheoremVal :=
  {item with type := retag r item.type, value := retag r item.value}

theorem retag_record (r : Retag) (item : Lean.TheoremVal) :
    readTheorem (retagTheorem r item) = readTheorem item := by
  simp only [readTheorem, retagTheorem, retag_closed]

/-- Non-theorem positions must be exactly equal in the reference syntax. -/
inductive Atom where
  | theoremInput (value : Lean.TheoremVal)
  | fixed (value : Declaration)

def lower : Atom → Option Declaration
  | .theoremInput x => readTheorem x
  | .fixed x => some x

def sameAtom : Atom → Atom → Bool
  | .theoremInput x, .theoremInput y => sameTheorem x y
  | .fixed x, .fixed y => decide (x = y)
  | _, _ => false

theorem same_lower {x y : Atom} (ok : sameAtom x y = true) :
    lower x = lower y := by
  cases x <;> cases y <;> simp [sameAtom, lower] at ok ⊢
  · exact same_theorem ok
  · exact ok

def sameBranch : List Atom → List Atom → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameAtom x y && sameBranch xs ys
  | _, _ => false

theorem branch_exact {xs ys : List Atom} (ok : sameBranch xs ys = true) :
    xs.mapM lower = ys.mapM lower := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sameBranch]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.mapM_cons, List.mapM_cons, same_lower head, ih rest]

def run (s : Cache) (xs : List Atom) : Option Cache := do
  let ds ← xs.mapM lower
  ds.foldlM extend s

/-- A typed record of actual HyperLean transitions, tied to the parent index.
The validity proof is erased at runtime. -/
structure Receipt (s : Cache) where
  original : List Atom
  result : Option Cache
  valid : result = run s original

def prepareBranch (s : Cache) (xs : List Atom) : Receipt s := ⟨xs, run s xs, rfl⟩

variable {s : Cache}

def transfer (r : Receipt s) (xs : List Atom) : Option Cache :=
  if sameBranch r.original xs then r.result else run s xs

theorem transfer_exact (r : Receipt s) (xs : List Atom) : transfer r xs = run s xs := by
  unfold transfer
  split
  · rename_i hit
    rw [r.valid]
    unfold run
    rw [branch_exact hit]
  · rfl

/-- The replacement can be a prefix of a genuinely new request. The suffix
always runs on the transferred state or a fresh one after a miss. -/
def appendFresh (r : Receipt s) (xs tail : List Atom) : Option Cache :=
  (transfer r xs).bind fun next => run next tail

theorem append_exact (r : Receipt s) (xs tail : List Atom) :
    appendFresh r xs tail = run s (xs ++ tail) := by
  rw [appendFresh, transfer_exact]
  unfold run
  rw [List.mapM_append]
  cases xs.mapM lower <;> cases tail.mapM lower <;>
    simp [List.foldlM_append, Option.bind_eq_bind] <;>
    split <;> simp_all

/-- The semantic conclusion is about the translated replacement and suffix,
under the very same authorized base. No relation between two ambient
environments is assumed. -/
theorem append_model (V : Type w) [ConLeche.SetTheory V]
    {history : List Declaration} (base : Valid history s)
    (r : Receipt s) {xs tail : List Atom} {out : Cache}
    (ok : appendFresh r xs tail = some out) :
    ∃ ds, (xs ++ tail).mapM lower = some ds ∧ Valid (history ++ ds) out ∧
      HasModel V (history ++ ds) := by
  rw [append_exact, run] at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨ds, translated, checked⟩ := ok
  have valid := base.batch checked
  exact ⟨ds, translated, valid, valid.model V⟩

/-! Reusing two independently prepared application children. -/

open Megacook.LeanSquared.KernelProof

theorem substitution_exact {body body' arg arg' : Lean.Expr} {A : Expr}
    (b : same body body' = true) (a : same arg arg' = true)
    (closed : readClosed arg = some A) :
    readExpr (Evaluator.instantiate body arg) =
      readExpr (Evaluator.instantiate body' arg') := by
  obtain ⟨_, left, right⟩ := same_reads b
  obtain ⟨raw, frame, _⟩ := readClosed_ok closed
  have other : readClosed arg' = some A := (same_closed a).symm.trans closed
  obtain ⟨raw', _, _⟩ := readClosed_ok other
  exact (left.instantiate raw frame.2.1).to_reader.trans
    (right.instantiate raw' frame.2.1).to_reader.symm

private def relabel {check : Lean.Expr → Option (Expr × Expr)}
    (preserves : ∀ {a b}, same a b = true → check a = check b)
    (saved : Part check) (fresh : Lean.Expr) : Part check :=
  if hit : same saved.source fresh then
    ⟨fresh, saved.result, saved.valid.trans (preserves hit)⟩
  else prepare check fresh

private theorem relabel_source {check : Lean.Expr → Option (Expr × Expr)}
    (preserves : ∀ {a b}, same a b = true → check a = check b)
    (saved : Part check) (fresh : Lean.Expr) :
    (relabel preserves saved fresh).source = fresh := by
  unfold relabel
  split <;> rfl

variable {env : Env} {hint : Suggestion} {fuel : Nat}

theorem same_function {a b : Lean.Expr} (hit : same a b = true) :
    functionInfo env a = functionInfo env b := by
  unfold functionInfo
  rw [same_closed hit]

theorem same_argument {a b : Lean.Expr} (hit : same a b = true) :
    argumentInfo env a = argumentInfo env b := by
  unfold argumentInfo
  rw [same_closed hit]

def reapply (entry : Conversion env hint fuel) (fn : Part (functionInfo env))
    (arg : Part (argumentInfo env)) (f a : Lean.Expr) : Option Expr :=
  combine entry (relabel same_function fn f) (relabel same_argument arg a)

theorem reapply_exact (entry : Conversion env hint fuel) (fn : Part (functionInfo env))
    (arg : Part (argumentInfo env)) (f a : Lean.Expr) :
    reapply entry fn arg f a = inferApp env hint fuel f a := by
  rw [reapply, combine_exact, relabel_source, relabel_source]

/-- Full inference and exclusion for the replacement, even when only one
child was reused or neither one matched. The base bytes are independently
parsed and checked by the reference loader. -/
theorem reapply_sound (V : Type w) [ConLeche.SetTheory V]
    {b weights : ByteArray} {f a : Lean.Expr} {T : Expr}
    (loaded : loadBase b weights = some env) (entry : Conversion env hint fuel)
    (fn : Part (functionInfo env)) (arg : Part (argumentInfo env))
    (ok : reapply entry fn arg f a = some T) :
    Megacook.ProofGate.SoundInput V b ∧ T ≠ .const falseName [] ∧
    ∃ E, readClosed (.app f a) = some E ∧ ConLeche.Rules.Infer env .full 0 E T := by
  have result := combine_sound V loaded entry (relabel same_function fn f)
    (relabel same_argument arg a) ok
  rw [relabel_source, relabel_source] at result
  exact result

end HyperLean.Binder
