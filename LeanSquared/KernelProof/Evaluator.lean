import Lean.Declaration

/-!
A fuel-bounded call-by-need machine for a fragment of the experimental
evaluator. Terms are Lean.Expr. Substitution below is structural so that its
binder laws can be proved without appealing to the opaque C++ primitive.
Reduction describes syntax, independently of machine states or memo entries.
-/

namespace Megacook.LeanSquared.KernelProof.Evaluator
open Lean

abbrev Sub := Nat → Expr

def push (v : Expr) (σ : Sub) : Sub
  | 0 => v
  | i + 1 => σ i

def underRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (f i).succ

/-- Rename loose indices, leaving bound indices fixed. -/
def rename (f : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar (f i)
  | .app g a => .app (rename f g) (rename f a)
  | .lam n t b bi => .lam n (rename f t) (rename (underRen f) b) bi
  | .forallE n t b bi => .forallE n (rename f t) (rename (underRen f) b) bi
  | .letE n t v b nd => .letE n (rename f t) (rename f v) (rename (underRen f) b) nd
  | .mdata d e => .mdata d (rename f e)
  | .proj n i e => .proj n i (rename f e)
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit v => .lit v

def under (σ : Sub) : Sub := push (.bvar 0) (fun i => rename Nat.succ (σ i))

def subst (σ : Sub) : Expr → Expr
  | .bvar i => σ i
  | .app g a => .app (subst σ g) (subst σ a)
  | .lam n t b bi => .lam n (subst σ t) (subst (under σ) b) bi
  | .forallE n t b bi => .forallE n (subst σ t) (subst (under σ) b) bi
  | .letE n t v b nd => .letE n (subst σ t) (subst σ v) (subst (under σ) b) nd
  | .mdata d e => .mdata d (subst σ e)
  | .proj n i e => .proj n i (subst σ e)
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit v => .lit v

/-- A simultaneous substitution square, stated pointwise so it also applies
to open terms with arbitrary surrounding binders. -/
private theorem rename_square (e : Expr) (f g h k : Nat → Nat)
    (square : ∀ i, f (g i) = h (k i)) :
    rename f (rename g e) = rename h (rename k e) := by
  induction e generalizing f g h k <;> try rfl
  case bvar i => exact congrArg Expr.bvar (square i)
  all_goals
    have lifted : ∀ i, underRen f (underRen g i) = underRen h (underRen k i) := by
      intro i
      cases i with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (square j)
    simp only [rename]
    congr 1 <;> solve | apply_assumption <;> assumption

private theorem rename_subst (e : Expr) (f g : Nat → Nat) (σ τ : Sub)
    (square : ∀ i, rename f (σ i) = τ (g i)) :
    rename f (subst σ e) = subst τ (rename g e) := by
  induction e generalizing f g σ τ <;> try rfl
  case bvar i => exact square i
  all_goals
    have lifted : ∀ i, rename (underRen f) (under σ i) = under τ (underRen g i) := by
      intro i
      cases i with
      | zero => rfl
      | succ j =>
        exact (rename_square (σ j) (underRen f) Nat.succ Nat.succ f (fun _ => rfl)).trans
          (congrArg (rename Nat.succ) (square j))
    simp only [rename, subst]
    congr 1 <;> solve | apply_assumption <;> assumption

theorem subst_comp (e : Expr) (σ τ υ : Sub)
    (square : ∀ i, subst τ (σ i) = υ i) :
    subst τ (subst σ e) = subst υ e := by
  induction e generalizing σ τ υ <;> try rfl
  case bvar i => exact square i
  all_goals
    have lifted : ∀ i, subst (under τ) (under σ i) = under υ i := by
      intro i
      cases i with
      | zero => rfl
      | succ j =>
        exact (rename_subst (σ j) Nat.succ Nat.succ τ (under τ) (fun _ => rfl)).symm.trans
          (congrArg (rename Nat.succ) (square j))
    simp only [subst]
    congr 1 <;> solve | apply_assumption <;> assumption

private theorem subst_cancel (e : Expr) (f : Nat → Nat) (σ : Sub)
    (cancel : ∀ i, σ (f i) = .bvar i) : subst σ (rename f e) = e := by
  induction e generalizing f σ <;> try rfl
  case bvar i => exact cancel i
  all_goals
    have lifted : ∀ i, under σ (underRen f i) = .bvar i := by
      intro i
      cases i with
      | zero => rfl
      | succ j => exact congrArg (rename Nat.succ) (cancel j)
    simp only [rename, subst]
    congr 1 <;> solve | apply_assumption <;> assumption

private theorem subst_identity (e : Expr) (σ : Sub) (identity : ∀ i, σ i = .bvar i) :
    subst σ e = e := by
  induction e generalizing σ <;> try rfl
  case bvar i => exact identity i
  all_goals
    have lifted : ∀ i, under σ i = .bvar i := by
      intro i
      cases i with
      | zero => rfl
      | succ j => exact congrArg (rename Nat.succ) (identity j)
    simp only [subst]
    congr 1 <;> solve | apply_assumption <;> assumption

theorem subst_empty (e : Expr) : subst Expr.bvar e = e :=
  subst_identity e _ (fun _ => rfl)

def instantiate (body arg : Expr) : Expr := subst (push arg Expr.bvar) body

/-- The closure machine adds a binding instead of traversing the body.
This identity shows why that delayed operation implements beta and zeta. -/
theorem instantiate_under (body arg : Expr) (σ : Sub) :
    instantiate (subst (under σ) body) arg = subst (push arg σ) body := by
  apply subst_comp
  intro i
  cases i with
  | zero => rfl
  | succ j => exact subst_cancel (σ j) Nat.succ (push arg Expr.bvar) (fun _ => rfl)

/-! ### Reference reduction -/

/-- Additional rules may model environment-dependent operations. Only an
explicitly admitted step of this relation can justify such an operation. -/
inductive Reduction (extra : Expr → Expr → Prop) : Expr → Expr → Prop where
  | refl (e : Expr) : Reduction extra e e
  | beta (n : Name) (t body : Expr) (bi : BinderInfo) (arg : Expr) :
      Reduction extra (.app (.lam n t body bi) arg) (instantiate body arg)
  | zeta (n : Name) (t v body : Expr) (nd : Bool) :
      Reduction extra (.letE n t v body nd) (instantiate body v)
  | app {f g : Expr} (step : Reduction extra f g) (a : Expr) :
      Reduction extra (.app f a) (.app g a)
  | proj (n : Name) (i : Nat) {s t : Expr} (step : Reduction extra s t) :
      Reduction extra (.proj n i s) (.proj n i t)
  | rule {s t : Expr} (admitted : extra s t) : Reduction extra s t
  | trans {a b c : Expr} (left : Reduction extra a b) (right : Reduction extra b c) :
      Reduction extra a c

abbrev Extension := Expr → Option Expr

def Safe (extra : Expr → Expr → Prop) (ext : Extension) : Prop :=
  ∀ e r, ext e = some r → extra e r

/-! ### Suspended terms and the argument stack -/

mutual
  inductive Thunk where
    | hold (address : Nat) (code : Expr) (locals : Locals)
  inductive Locals where
    | nil
    | cons (arg : Thunk) (tail : Locals)
end

def Thunk.address : Thunk → Nat
  | .hold a _ _ => a

def Thunk.code : Thunk → Expr
  | .hold _ c _ => c

def Thunk.locals : Thunk → Locals
  | .hold _ _ l => l

def Locals.lookup : Locals → Nat → Option Thunk
  | .nil, _ => none
  | .cons t _, 0 => some t
  | .cons _ env, i + 1 => env.lookup i

mutual
  /-- Readback for proofs. The beta and let transitions never perform it. -/
  def Thunk.decode : Thunk → Expr
    | .hold _ c l => subst l.decode c
  def Locals.decode : Locals → Sub
    | .nil => Expr.bvar
    | .cons t l => push t.decode l.decode
end

theorem Thunk.readback (t : Thunk) : subst t.locals.decode t.code = t.decode := by
  cases t
  rfl

theorem Locals.lookup_sound (env : Locals) (i : Nat) (t : Thunk)
    (found : env.lookup i = some t) : env.decode i = t.decode := by
  induction i generalizing env with
  | zero =>
    cases env with
    | nil => contradiction
    | cons x xs => exact congrArg Thunk.decode (Option.some.inj found)
  | succ i ih =>
    cases env with
    | nil => contradiction
    | cons x xs => exact ih xs found

def spine : Expr → List Thunk → Expr
  | e, [] => e
  | e, t :: stack => spine (.app e t.decode) stack

structure Value where
  head : Expr
  fields : List Thunk

def Value.decode (v : Value) := spine v.head v.fields

variable {extra : Expr → Expr → Prop} {ext : Extension}

theorem Reduction.stack {a b : Expr} (r : Reduction extra a b) (args : List Thunk) :
    Reduction extra (spine a args) (spine b args) := by
  induction args generalizing a b with
  | nil => exact r
  | cons t ts ih => exact ih (r.app t.decode)

/-! ### Immutable allocations and a mutable-result model -/

/-- Allocation indices model pointer identity within one run. The origin map
records which exact closure was allocated. Execution only inspects the address
counter and cache. No expression equality oracle or digest is involved. -/
structure Heap where
  next : Nat
  origin : Nat → Option Thunk
  cache : Nat → Option Value

def Heap.empty : Heap := ⟨0, fun _ => none, fun _ => none⟩

def Heap.fresh (h : Heap) (c : Expr) (l : Locals) : Thunk :=
  .hold h.next c l

def Heap.allocate (h : Heap) (c : Expr) (l : Locals) : Heap :=
  ⟨h.next + 1,
   fun i => if i = h.next then some (h.fresh c l) else h.origin i,
   fun i => if i = h.next then none else h.cache i⟩

def Heap.remember (h : Heap) (t : Thunk) (v : Value) : Heap :=
  {h with cache := fun i => if i = t.address then some v else h.cache i}

/-- Only a closure allocated at that precise address may read the slot. -/
def Known (h : Heap) (t : Thunk) : Prop :=
  t.address < h.next ∧ h.origin t.address = some t

def Ready (h : Heap) (l : Locals) : Prop :=
  ∀ i t, l.lookup i = some t → Known h t

def Pending (h : Heap) (args : List Thunk) : Prop :=
  ∀ t ∈ args, Known h t

def Extends (h g : Heap) : Prop :=
  ∀ t, Known h t → Known g t

structure Coherent (extra : Expr → Expr → Prop) (h : Heap) : Prop where
  locals : ∀ t, Known h t → Ready h t.locals
  cached : ∀ t, Known h t → ∀ v, h.cache t.address = some v → Reduction extra t.decode v.decode

variable {h g j : Heap} {env : Locals} {args : List Thunk} {t : Thunk} {v : Value}

theorem ready_nil (h : Heap) : Ready h .nil := by
  intro i x impossible
  contradiction

theorem pending_nil (h : Heap) : Pending h [] := by
  intro x impossible
  cases impossible

theorem Ready.cons (tail : Ready h env) (known : Known h t) :
    Ready h (.cons t env) := by
  intro i x found
  cases i with
  | zero => exact (Option.some.inj found : t = x) ▸ known
  | succ i => exact tail i x found

theorem Pending.cons (tail : Pending h args) (known : Known h t) : Pending h (t :: args) := by
  intro x mem
  cases mem with
  | head => exact known
  | tail _ rest => exact tail x rest

theorem Extends.refl (h : Heap) : Extends h h := fun _ k => k

theorem Extends.trans (a : Extends h g) (b : Extends g j) : Extends h j :=
  fun x ok => b x (a x ok)

theorem Extends.ready (more : Extends h g) (valid : Ready h env) : Ready g env :=
  fun i x found => more x (valid i x found)

theorem Extends.pending (more : Extends h g) (valid : Pending h args) : Pending g args :=
  fun x mem => more x (valid x mem)

theorem Heap.extends_allocate (h : Heap) (code : Expr) (l : Locals) :
    Extends h (h.allocate code l) := by
  intro x ok
  refine ⟨Nat.lt_succ_of_lt ok.1, ?_⟩
  exact (ite_eq_right (Nat.ne_of_lt ok.1)).trans ok.2

theorem Heap.fresh_known (h : Heap) (code : Expr) (l : Locals) :
    Known (h.allocate code l) (h.fresh code l) :=
  ⟨Nat.lt_succ_self _, ite_eq_left rfl⟩

private theorem old_or_new {code : Expr} (ok : Known (h.allocate code env) t) :
    Known h t ∨ t = h.fresh code env := by
  by_cases newest : t.address = h.next
  · exact .inr (Option.some.inj (ok.2.symm.trans (ite_eq_left newest)))
  · refine .inl ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ok.1) newest, ?_⟩
    exact (ite_eq_right newest).symm.trans ok.2

theorem Coherent.empty (extra : Expr → Expr → Prop) : Coherent extra Heap.empty :=
  ⟨fun _ k => False.elim (Nat.not_lt_zero _ k.1),
   fun _ k => False.elim (Nat.not_lt_zero _ k.1)⟩

theorem Coherent.allocate (ok : Coherent extra h) (code : Expr) (l : Ready h env) :
    Coherent extra (h.allocate code env) := by
  constructor
  · intro x known
    apply (h.extends_allocate code env).ready
    cases old_or_new known with
    | inl old => exact ok.locals x old
    | inr fresh => subst x; exact l
  · intro x known w hit
    cases old_or_new known with
    | inl old =>
      exact ok.cached x old w ((ite_eq_right (Nat.ne_of_lt old.1)).symm.trans hit)
    | inr fresh =>
      subst x
      have impossible : (none : Option Value) = some w := (ite_eq_left rfl).symm.trans hit
      contradiction

theorem Coherent.remember (ok : Coherent extra h) (known : Known h t)
    (derived : Reduction extra t.decode v.decode) : Coherent extra (h.remember t v) := by
  refine ⟨ok.locals, ?_⟩
  intro x live w hit
  by_cases same : x.address = t.address
  · have equal : x = t := by
      apply Option.some.inj
      exact live.2.symm.trans ((congrArg h.origin same).trans known.2)
    have vw : v = w := Option.some.inj ((ite_eq_left same).symm.trans hit)
    rw [equal, ← vw]
    exact derived
  · exact ok.cached x live w ((ite_eq_right same).symm.trans hit)

/-! ### Executable machine -/

abbrev Result := Option (Value × Heap)

def install (t : Thunk) : Result → Result
  | none => none
  | some (v, g) => some (v, g.remember t v)

/-- A step consumes fuel before making a recursive call. The bound measures
derivation height. A lookup with pending arguments resumes the original code.
A lookup without pending arguments forces the thunk and saves its value.
Only constants with their full spine and projections of evaluated targets
can consult the extension. -/
def machine (ext : Extension) : Nat → Heap → Expr → Locals → List Thunk → Result
  | 0, _, _, _, _ => none
  | k + 1, h, e, l, stack =>
    match e with
    | .app f a =>
      machine ext k (h.allocate a l) f l (h.fresh a l :: stack)
    | .lam _ _ b _ =>
      match stack with
      | [] => none
      | t :: rest => machine ext k h b (.cons t l) rest
    | .letE _ _ a b _ =>
      machine ext k (h.allocate a l) b (.cons (h.fresh a l) l) stack
    | .bvar i =>
      match l.lookup i with
      | none => none
      | some t =>
        match stack with
        | _ :: _ => machine ext k h t.code t.locals stack
        | [] =>
          match h.cache t.address with
          | some value => some (value, h)
          | none =>
            install t (machine ext k h t.code t.locals [])
    | .const n us =>
      match ext (spine (.const n us) stack) with
      | some replacement => machine ext k h replacement .nil []
      | none => some (⟨.const n us, stack⟩, h)
    | .proj n i obj =>
      match machine ext k h obj l [] with
      | none => none
      | some (value, h') =>
        match ext (.proj n i value.decode) with
        | none => none
        | some field => machine ext k h' field .nil stack
    | .lit (.natVal n) =>
      match stack with
      | [] => some (⟨.lit (.natVal n), []⟩, h)
      | _ :: _ => none
    | .lit (.strVal _) => none
    | .sort _ => none
    | .mdata _ _ => none
    | .forallE _ _ _ _ => none
    | .fvar _ => none
    | .mvar _ => none

def run (ext : Extension) (fuel : Nat) (e : Expr) : Option Value :=
  (machine ext fuel .empty e .nil []).map Prod.fst

/-- A successful evaluation must be justified by a reduction, preserve the
cache invariant, and keep every previously allocated closure valid. A local
failure returns no usable answer or mutated heap. -/
def Ensures (extra : Expr → Expr → Prop) (h : Heap) (e : Expr) : Result → Prop
  | none => True
  | some (value, finalHeap) =>
    Reduction extra e value.decode ∧ Coherent extra finalHeap ∧ Extends h finalHeap

theorem Ensures.before {e f : Expr} {out : Result}
    (post : Ensures extra g f out) (prior : Reduction extra e f) (more : Extends h g) :
    Ensures extra h e out := by
  cases out with
  | none => trivial
  | some pair =>
    cases pair
    exact ⟨prior.trans post.1, post.2.1, more.trans post.2.2⟩

/-- Force a suspended argument. Cache insertion is allowed only after
a successful recursive evaluation. Heap extension keeps its address live. -/
private theorem force_result (known : Known h t) {out : Result}
    (post : Ensures extra h t.decode out) :
    Ensures extra h t.decode (install t out) := by
  cases out with
  | none => trivial
  | some pair =>
    cases pair
    exact ⟨post.1, post.2.1.remember (post.2.2 t known) post.1, post.2.2⟩

/-- Simulation for arbitrary code, environments, pending arguments and
coherent starting stores. The relation and the extension function are
independent parameters. Each successful external rewrite must be justified. -/
theorem machine_sound (safe : Safe extra ext) (fuel : Nat) (heap : Heap) (e : Expr)
    (l : Locals) (stack : List Thunk) (ok : Coherent extra heap)
    (ready : Ready heap l) (live : Pending heap stack) :
    Ensures extra heap (spine (subst l.decode e) stack) (machine ext fuel heap e l stack) := by
  induction fuel generalizing heap e l stack with
  | zero => trivial
  | succ k ih =>
    unfold machine
    cases e with
    | app f a =>
      have more := heap.extends_allocate a l
      have next := ih _ f _ _ (ok.allocate a ready) (more.ready ready)
        ((more.pending live).cons (heap.fresh_known a l))
      exact next.before (.refl _) more
    | lam name type body bi =>
      cases stack with
      | nil => trivial
      | cons arg rest =>
        have binding := ready.cons (live arg (.head rest))
        have remaining : Pending heap rest := fun x h => live x (.tail arg h)
        have next := ih _ body _ _ ok binding remaining
        have step := Reduction.beta (extra := extra) name (subst l.decode type)
          (subst (under l.decode) body) bi arg.decode
        rw [instantiate_under] at step
        exact next.before (step.stack rest) (.refl heap)
    | letE name type value body nd =>
      have more := heap.extends_allocate value l
      have binding := (more.ready ready).cons (heap.fresh_known value l)
      have next := ih _ body _ _ (ok.allocate value ready) binding (more.pending live)
      have step := Reduction.zeta (extra := extra) name (subst l.decode type)
        (subst l.decode value) (subst (under l.decode) body) nd
      rw [instantiate_under] at step
      exact next.before (step.stack stack) more
    | bvar i =>
      cases found : l.lookup i with
      | none => simp only [found]; trivial
      | some arg =>
        have known := ready i arg found
        have next := ih _ arg.code _ stack ok (ok.locals arg known) live
        rw [arg.readback] at next
        simp only [found, subst, l.lookup_sound i arg found]
        cases stack with
        | cons a rest => exact next
        | nil =>
          cases hit : heap.cache arg.address with
          | some value => exact ⟨ok.cached arg known value hit, ok, .refl heap⟩
          | none => exact force_result known next
    | const n us =>
      simp only [subst]
      cases fired : ext (spine (.const n us) stack) with
      | none => exact ⟨.refl _, ok, .refl heap⟩
      | some replacement =>
        have next := ih _ replacement _ _ ok (ready_nil heap) (pending_nil heap)
        rw [Locals.decode, subst_empty, spine] at next
        exact next.before (.rule (safe _ _ fired)) (.refl heap)
    | proj n i obj =>
      have start := ih _ obj _ _ ok ready (pending_nil heap)
      simp only [subst]
      cases computed : machine ext k heap obj l [] with
      | none => trivial
      | some pair =>
        obtain ⟨value, heap'⟩ := pair
        rw [computed] at start
        dsimp only
        cases fired : ext (.proj n i value.decode) with
        | none => trivial
        | some field =>
          have more := start.2.2
          have next := ih _ field _ stack start.2.1 (ready_nil heap') (more.pending live)
          rw [Locals.decode, subst_empty] at next
          have first := Reduction.proj n i start.1
          have second := Reduction.rule (extra := extra) (safe _ _ fired)
          exact next.before ((first.trans second).stack stack) more
    | lit literal =>
      cases literal with
      | strVal _ => trivial
      | natVal n =>
        cases stack with
        | nil => exact ⟨.refl _, ok, .refl heap⟩
        | cons _ _ => trivial
    | _ => trivial

theorem run_sound {fuel : Nat} {e : Expr} (safe : Safe extra ext)
    (ok : run ext fuel e = some v) : Reduction extra e v.decode := by
  have post := machine_sound safe fuel .empty e .nil []
    (.empty extra) (ready_nil _) (pending_nil _)
  rw [Locals.decode, subst_empty, spine] at post
  unfold run at ok
  cases result : machine ext fuel .empty e .nil [] with
  | none => rw [result] at ok; contradiction
  | some pair =>
    obtain ⟨value, heap⟩ := pair
    rw [result] at ok post
    have eq : value = v := Option.some.inj ok
    subst v
    exact post.1

theorem run_head_sound {extra : Expr → Expr → Prop} {ext : Extension}
    {fuel : Nat} {e : Expr} {v : Value}
    (safe : Safe extra ext) (ok : run ext fuel e = some v)
    (empty : v.fields = []) : Reduction extra e v.head := by
  have valid := run_sound safe ok
  rw [Value.decode, empty, spine] at valid
  exact valid

theorem run_core_sound {fuel : Nat} {e : Expr} {v : Value}
    (ok : run (fun _ => none) fuel e = some v) :
    Reduction (fun _ _ => False) e v.decode :=
  run_sound (fun _ _ impossible => by contradiction) ok

/-! ### Optimizations that preserve readback -/

/-- Syntactic support at binder depth zero. Under a binder an outer
occurrence has its slot shifted by one. Domains are included as well. -/
def Uses : Expr → Nat → Prop
  | .bvar j, i => i = j
  | .app f a, i => Uses f i ∨ Uses a i
  | .lam _ t b _, i => Uses t i ∨ Uses b (i + 1)
  | .forallE _ t b _, i => Uses t i ∨ Uses b (i + 1)
  | .letE _ t a b _, i => Uses t i ∨ Uses a i ∨ Uses b (i + 1)
  | .mdata _ e, i => Uses e i
  | .proj _ _ e, i => Uses e i
  | .fvar _, _ => False
  | .mvar _, _ => False
  | .const _ _, _ => False
  | .sort _, _ => False
  | .lit _, _ => False

private theorem under_agree {σ τ : Sub} {body : Expr}
    (same : ∀ i, Uses body (i + 1) → σ i = τ i) :
    ∀ i, Uses body i → under σ i = under τ i := by
  intro i used
  cases i with
  | zero => rfl
  | succ i => exact congrArg (rename Nat.succ) (same i used)

/-- Equal substitutions on the actual support are sufficient, including
unused middle slots, shadowing under binders and arbitrary open arguments. -/
theorem subst_agrees (e : Expr) (σ τ : Sub)
    (same : ∀ i, Uses e i → σ i = τ i) : subst σ e = subst τ e := by
  induction e generalizing σ τ <;> try rfl
  case bvar j => exact same j rfl
  case app f a hf ha =>
    rw [subst, subst, hf σ τ (fun i h => same i (.inl h)),
        ha σ τ (fun i h => same i (.inr h))]
  case lam n t b bi ht hb =>
    rw [subst, subst, ht σ τ (fun i h => same i (.inl h)),
        hb _ _ (under_agree (fun i h => same i (.inr h)))]
  case forallE n t b bi ht hb =>
    rw [subst, subst, ht σ τ (fun i h => same i (.inl h)),
        hb _ _ (under_agree (fun i h => same i (.inr h)))]
  case letE n t a b nd ht ha hb =>
    rw [subst, subst, ht σ τ (fun i h => same i (.inl h)),
        ha σ τ (fun i h => same i (.inr (.inl h))),
        hb _ _ (under_agree (fun i h => same i (.inr (.inr h))))]
  case proj n i e he => rw [subst, subst, he σ τ same]
  case mdata d e he => rw [subst, subst, he σ τ same]

theorem Known.unique {a b : Thunk} (left : Known h a) (right : Known h b)
    (same : a.address = b.address) : a = b :=
  Option.some.inj (left.2.symm.trans ((congrArg h.origin same).trans right.2))

/-- The hash can choose any candidate whatsoever. Every used index must be
covered by the mask and compared by allocation identity in the same arena. -/
theorem capture_agreement (e : Expr) {l r : Locals} (left : Ready h l) (right : Ready h r)
    (mask : Nat → Bool) (covers : ∀ i, Uses e i → mask i = true)
    (checked : ∀ i, mask i = true → ∃ x y, l.lookup i = some x ∧
      r.lookup i = some y ∧ x.address = y.address) :
    subst l.decode e = subst r.decode e := by
  apply subst_agrees
  intro i used
  obtain ⟨x, y, xl, yr, address⟩ := checked i (covers i used)
  have equal := (left i x xl).unique (right i y yr) address
  exact (l.lookup_sound i x xl).trans
    ((congrArg Thunk.decode equal).trans (r.lookup_sound i y yr).symm)

/-- Reuse of a result across closures with matching captures. The original
result must already be certified by the heap invariant. -/
theorem capture_hit {code : Expr} {old current : Locals} {a : Nat}
    (ok : Coherent extra h) (known : Known h (.hold a code old))
    (ready : Ready h current) (mask : Nat → Bool)
    (covers : ∀ i, Uses code i → mask i = true)
    (checked : ∀ i, mask i = true → ∃ x y, current.lookup i = some x ∧
      old.lookup i = some y ∧ x.address = y.address)
    (hit : h.cache a = some v) :
    Reduction extra (subst current.decode code) v.decode := by
  have previous : Ready h old := ok.locals _ known
  rw [capture_agreement code ready previous mask covers checked]
  exact ok.cached _ known v hit

/-- A closed code node may share its thunk across all environments. -/
theorem closed_thunk (e : Expr) (closed : ∀ i, ¬ Uses e i) (l : Locals) :
    subst l.decode e = e :=
  (subst_agrees e l.decode Expr.bvar (fun i occurs => False.elim (closed i occurs))).trans
    (subst_empty e)

/-- Consuming a prefix of lambdas in one block stores arguments in reverse
binding order, exactly the order of the de Bruijn lookup frame. -/
structure Binder where
  name : Name
  domain : Expr
  info : BinderInfo

def lambdas : List Binder → Expr → Expr
  | [], body => body
  | b :: bs, body => .lam b.name b.domain (lambdas bs body) b.info

def bindAll : Locals → List Thunk → Locals
  | l, [] => l
  | l, x :: xs => bindAll (.cons x l) xs

theorem grouped_beta (extra : Expr → Expr → Prop) (bs : List Binder)
    (body : Expr) (l : Locals) (actual rest : List Thunk)
    (arity : bs.length = actual.length) :
    Reduction extra
      (spine (subst l.decode (lambdas bs body)) (actual ++ rest))
      (spine (subst (bindAll l actual).decode body) rest) := by
  induction bs generalizing l actual with
  | nil =>
    cases actual with
    | nil => exact .refl _
    | cons _ _ => contradiction
  | cons b bs ih =>
    cases actual with
    | nil => contradiction
    | cons x xs =>
      have step := Reduction.beta (extra := extra) b.name (subst l.decode b.domain)
        (subst (under l.decode) (lambdas bs body)) b.info x.decode
      rw [instantiate_under] at step
      exact (step.stack (xs ++ rest)).trans (ih (.cons x l) xs (Nat.succ.inj arity))

/-- An extension may establish several reference steps at once. -/
theorem Reduction.flatten {s t : Expr} (path : Reduction (Reduction extra) s t) :
    Reduction extra s t := by
  induction path with
  | refl => exact .refl _
  | beta => exact .beta _ _ _ _ _
  | zeta => exact .zeta _ _ _ _ _
  | app _ a ih => exact ih.app a
  | proj n i _ ih => exact ih.proj n i
  | rule valid => exact valid
  | trans _ _ left right => exact left.trans right

/-! ### Concrete declaration and projection fragment

The table contains real Lean.ConstantInfo entries. The two reference rules
for unfolding are deliberately restricted to empty level parameter lists.
The theorem below concerns the specified table, without assuming its entries
have been kernel-checked. Connecting it to conversion requires that additional
environment invariant. -/

abbrev Decls := Name → Option ConstantInfo

def apps : Expr → List Expr → Expr
  | e, [] => e
  | e, x :: xs => apps (.app e x) xs

theorem Reduction.apps_right {s t : Expr} (r : Reduction extra s t) (args : List Expr) :
    Reduction extra (apps s args) (apps t args) := by
  induction args generalizing s t with
  | nil => exact r
  | cons x xs ih => exact ih (r.app x)

/-- A structural lookup keeps the field-index proof independent of
the library indexing instance. -/
def fieldAt : List Expr → Nat → Option Expr
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => fieldAt xs i

private theorem field_after_drop (xs : List Expr) (params i : Nat) :
    fieldAt (xs.drop params) i = fieldAt xs (params + i) := by
  induction params generalizing xs with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [Nat.succ_add]
      exact ih xs

/-- Reference rules fire on a bare constant or an already exposed
constructor, independently of the algorithm for finding the head or field. -/
inductive DeclRule (db : Decls) : Expr → Expr → Prop where
  | definition (n : Name) (d : DefinitionVal)
      (found : db n = some (.defnInfo d)) (safe : d.safety = .safe)
      (mono : d.levelParams = []) : DeclRule db (.const n []) d.value
  | proof (n : Name) (d : TheoremVal)
      (found : db n = some (.thmInfo d)) (mono : d.levelParams = []) :
      DeclRule db (.const n []) d.value
  | field (s n : Name) (i : Nat) (us : List Level) (xs : List Expr)
      (d : ConstructorVal) (v : Expr)
      (found : db n = some (.ctorInfo d)) (safe : d.isUnsafe = false)
      (levels : us.length = d.levelParams.length) (family : d.induct = s)
      (arity : xs.length = d.numParams + d.numFields) (inBounds : i < d.numFields)
      (atIndex : fieldAt xs (d.numParams + i) = some v) :
      DeclRule db (.proj s i (apps (.const n us) xs)) v

/-- Pull off the argument spine, retaining its original application order. -/
def expose : Expr → List Expr → Option (Name × List Level × List Expr)
  | .app f a, xs => expose f (a :: xs)
  | .const n us, xs => some (n, us, xs)
  | .lam _ _ _ _, _ => none
  | .forallE _ _ _ _, _ => none
  | .letE _ _ _ _ _, _ => none
  | .bvar _, _ => none
  | .proj _ _ _, _ => none
  | .lit _, _ => none
  | .fvar _, _ => none
  | .mvar _, _ => none
  | .sort _, _ => none
  | .mdata _ _, _ => none

theorem expose_exact {n : Name} {us : List Level} {args : List Expr}
    (e : Expr) (rest : List Expr) (found : expose e rest = some (n, us, args)) :
    apps e rest = apps (.const n us) args := by
  induction e generalizing rest <;> try contradiction
  case app f a hf _ => exact hf (a :: rest) found
  case const m ls =>
    have eq : (m, ls, rest) = (n, us, args) := Option.some.inj found
    cases eq
    rfl

def body? (db : Decls) (n : Name) : Option Expr :=
  match db n with
  | some (.defnInfo d) =>
    match d.safety, d.levelParams with
    | .safe, [] => some d.value
    | .safe, _ :: _ => none
    | .unsafe, _ => none
    | .partial, _ => none
  | some (.thmInfo d) =>
    match d.levelParams with
    | [] => some d.value
    | _ :: _ => none
  | some (.axiomInfo _) => none
  | some (.opaqueInfo _) => none
  | some (.quotInfo _) => none
  | some (.inductInfo _) => none
  | some (.ctorInfo _) => none
  | some (.recInfo _) => none
  | none => none

theorem body_sound {db : Decls} {n : Name} {e : Expr}
    (ok : body? db n = some e) : DeclRule db (.const n []) e := by
  unfold body? at ok
  split at ok
  · rename_i d found
    split at ok
    · rename_i safe mono
      cases ok
      exact .definition n d found safe mono
    all_goals contradiction
  · rename_i d found
    split at ok
    · rename_i mono
      cases ok
      exact .proof n d found mono
    · contradiction
  all_goals contradiction

def delta (db : Decls) (e : Expr) : Option Expr :=
  match expose e [] with
  | some (n, [], args) => (body? db n).map (fun body => apps body args)
  | some (_, _ :: _, _) => none
  | none => none

theorem delta_sound {db : Decls} {e r : Expr} (ok : delta db e = some r) :
    Reduction (DeclRule db) e r := by
  unfold delta at ok
  split at ok
  · rename_i n args exposed
    cases body : body? db n with
    | none => rw [body] at ok; contradiction
    | some value =>
      rw [body] at ok
      have step := Reduction.rule (body_sound body)
      have original : e = apps (.const n []) args := expose_exact e [] exposed
      have result : apps value args = r := Option.some.inj ok
      rw [original, ← result]
      exact step.apps_right args
  all_goals contradiction

/-- Compare the entire hierarchical name, ignoring cached hashes. -/
def sameName : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p a, .str q b => if a = b then sameName p q else false
  | .num p a, .num q b => if a = b then sameName p q else false
  | .anonymous, .num _ _ => false
  | .anonymous, .str _ _ => false
  | .str _ _, .anonymous => false
  | .str _ _, .num _ _ => false
  | .num _ _, .anonymous => false
  | .num _ _, .str _ _ => false

theorem sameName_sound (p q : Name) (yes : sameName p q = true) : p = q := by
  induction p generalizing q with
  | anonymous => cases q <;> first | rfl | contradiction
  | str p a ih =>
    cases q <;> try contradiction
    rw [sameName] at yes
    split at yes
    · rename_i eq
      rw [ih _ yes, eq]
    · contradiction
  | num p a ih =>
    cases q <;> try contradiction
    rw [sameName] at yes
    split at yes
    · rename_i eq
      rw [ih _ yes, eq]
    · contradiction

def project (db : Decls) (s : Name) (i : Nat) (obj : Expr) : Option Expr :=
  match expose obj [] with
  | some (n, us, args) =>
    match db n with
    | some (.ctorInfo d) =>
      if d.isUnsafe = false ∧ us.length = d.levelParams.length ∧ sameName d.induct s = true ∧
         args.length = d.numParams + d.numFields ∧ i < d.numFields then
        fieldAt (args.drop d.numParams) i
      else none
    | some (.axiomInfo _) => none
    | some (.defnInfo _) => none
    | some (.thmInfo _) => none
    | some (.opaqueInfo _) => none
    | some (.quotInfo _) => none
    | some (.inductInfo _) => none
    | some (.recInfo _) => none
    | none => none
  | none => none

theorem project_sound {db : Decls} {s : Name} {i : Nat} {obj r : Expr}
    (ok : project db s i obj = some r) : DeclRule db (.proj s i obj) r := by
  unfold project at ok
  split at ok
  · rename_i n us args exposed
    split at ok
    · rename_i d found
      split at ok
      · rename_i checks
        obtain ⟨safe, levels, family, arity, bound⟩ := checks
        have original : obj = apps (.const n us) args := expose_exact obj [] exposed
        rw [original]
        rw [field_after_drop] at ok
        exact .field s n i us args d r found safe levels (sameName_sound _ _ family) arity bound ok
      · contradiction
    all_goals contradiction
  · contradiction

def declarationStep (db : Decls) : Extension
  | .proj n i obj => project db n i obj
  | .app f a => delta db (.app f a)
  | .const n us => delta db (.const n us)
  | .lam _ _ _ _ => none
  | .forallE _ _ _ _ => none
  | .letE _ _ _ _ _ => none
  | .bvar _ => none
  | .lit _ => none
  | .fvar _ => none
  | .mvar _ => none
  | .sort _ => none
  | .mdata _ _ => none

theorem declaration_safe (db : Decls) :
    Safe (Reduction (DeclRule db)) (declarationStep db) := by
  intro e r hit
  unfold declarationStep at hit
  split at hit
  · exact .rule (project_sound hit)
  · exact delta_sound hit
  · exact delta_sound hit
  all_goals contradiction

/-- Concrete unconditional simulation with safe monomorphic unfolding,
exact constructor projections, lazy binding and memoized demand. -/
theorem run_declarations_sound {db : Decls} {fuel : Nat} {e : Expr} {v : Value}
    (ok : run (declarationStep db) fuel e = some v) :
    Reduction (DeclRule db) e v.decode :=
  (run_sound (declaration_safe db) ok).flatten

/-! ### Recursor stack layout

Given a matched rule, this is the pure list specification of the in-place
argument shuffle. Choosing that rule and reducing the major are separate
obligations. The constructor and recursor may have different parameter counts.
-/

def recArgs (r : RecursorVal) (d : ConstructorVal)
    (args major : List Thunk) : List Thunk :=
  args.take (r.numParams + r.numMotives + r.numMinors) ++
    (major.drop d.numParams ++ args.drop (r.getMajorIdx + 1))

private theorem drop_prefix (xs ys : List Thunk) (n : Nat) :
    (xs ++ ys).drop (xs.length + n) = ys.drop n := by
  induction xs with
  | nil => rw [List.length_nil, Nat.zero_add]; rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_add, List.cons_append, List.drop_succ_cons]
    exact ih

theorem recursor_layout (r : RecursorVal) (d : ConstructorVal)
    (pre indices params fields extraArgs : List Thunk) (major : Thunk)
    (preSize : pre.length = r.numParams + r.numMotives + r.numMinors)
    (indexSize : indices.length = r.numIndices)
    (paramSize : params.length = d.numParams) :
    recArgs r d (pre ++ (indices ++ major :: extraArgs)) (params ++ fields) =
      pre ++ (fields ++ extraArgs) := by
  unfold recArgs RecursorVal.getMajorIdx
  rw [← preSize, ← indexSize, ← paramSize, List.take_left, List.drop_left,
      Nat.add_assoc, drop_prefix, drop_prefix]
  rfl

/-! ### Frame trimming and support checks -/

/-- A structural range, deliberately independent of Expr.data, whose packed
bits are maintained by the native runtime. -/
def width : Expr → Nat
  | .bvar i => i + 1
  | .app f a => max (width f) (width a)
  | .lam _ t b _ => max (width t) (width b - 1)
  | .forallE _ t b _ => max (width t) (width b - 1)
  | .letE _ t a b _ => max (max (width t) (width a)) (width b - 1)
  | .mdata _ e => width e
  | .proj _ _ e => width e
  | .const _ _ => 0
  | .sort _ => 0
  | .lit _ => 0
  | .mvar _ => 0
  | .fvar _ => 0

private theorem lt_left {i m : Nat} (n : Nat) (p : i < m) : i < max m n := by
  rw [Nat.max_def]
  split
  · rename_i le
    exact Nat.lt_of_lt_of_le p le
  · exact p

private theorem lt_right {i n : Nat} (m : Nat) (p : i < n) : i < max m n := by
  rw [Nat.max_def]
  split
  · exact p
  · rename_i gt
    exact Nat.lt_of_lt_of_le p (Nat.le_of_not_ge gt)

private theorem under_width {i n : Nat} (h : i + 1 < n) : i < n - 1 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact Nat.lt_of_succ_lt_succ h

theorem uses_lt_width (e : Expr) (i : Nat) (used : Uses e i) : i < width e := by
  induction e generalizing i <;> try contradiction
  case bvar j => exact (show i = j from used).symm ▸ Nat.lt_succ_self i
  case app f a hf ha =>
    exact Or.elim used (fun h => lt_left _ (hf i h)) (fun h => lt_right _ (ha i h))
  case lam n t b bi ht hb =>
    exact Or.elim used (fun h => lt_left _ (ht i h))
      (fun h => lt_right _ (under_width (hb _ h)))
  case forallE n t b bi ht hb =>
    exact Or.elim used (fun h => lt_left _ (ht i h))
      (fun h => lt_right _ (under_width (hb _ h)))
  case letE n t a b nd ht ha hb =>
    rcases used with h | h | h
    · exact lt_left _ (lt_left _ (ht i h))
    · exact lt_left _ (lt_right _ (ha i h))
    · exact lt_right _ (under_width (hb _ h))
  case proj n j e he => exact he i used
  case mdata d e he => exact he i used

def Locals.take : Nat → Locals → Locals
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | n + 1, .cons t l => .cons t (l.take n)

theorem Locals.take_exact (l : Locals) (n i : Nat) (hi : i < n) :
    (l.take n).decode i = l.decode i := by
  induction n generalizing i l with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons t l =>
      cases i with
      | zero => rfl
      | succ i => exact ih l i (Nat.lt_of_succ_lt_succ hi)

/-- The machine can discard outer bindings beyond the body's required width. -/
theorem trimmed_frame (e : Expr) (l : Locals) :
    subst (l.take (width e)).decode e = subst l.decode e :=
  subst_agrees e _ _ (fun i used => l.take_exact _ i (uses_lt_width e i used))

theorem grouped_trimmed (extra : Expr → Expr → Prop) (bs : List Binder)
    (body : Expr) (l : Locals) (actual rest : List Thunk)
    (arity : bs.length = actual.length) :
    Reduction extra (spine (subst l.decode (lambdas bs body)) (actual ++ rest))
      (spine (subst ((bindAll l actual).take (width body)).decode body) rest) := by
  rw [trimmed_frame]
  exact grouped_beta extra bs body l actual rest arity

/-- Query a particular loose slot, shifting the query under binders. -/
def mentions : Expr → Nat → Bool
  | .bvar j, i => decide (i = j)
  | .app f a, i => mentions f i || mentions a i
  | .lam _ t b _, i => mentions t i || mentions b (i + 1)
  | .forallE _ t b _, i => mentions t i || mentions b (i + 1)
  | .letE _ t a b _, i => mentions t i || (mentions a i || mentions b (i + 1))
  | .mdata _ e, i => mentions e i
  | .proj _ _ e, i => mentions e i
  | .fvar _, _ => false
  | .mvar _, _ => false
  | .const _ _, _ => false
  | .sort _, _ => false
  | .lit _, _ => false

private theorem or_yes_left {a : Bool} (b : Bool) (ha : a = true) : (a || b) = true := by
  rw [ha]; rfl

private theorem or_yes_right {b : Bool} (a : Bool) (hb : b = true) : (a || b) = true := by
  rw [hb]; cases a <;> rfl

theorem mentions_covers (e : Expr) (i : Nat) (used : Uses e i) :
    mentions e i = true := by
  induction e generalizing i <;> try contradiction
  case bvar j => exact decide_eq_true (show i = j from used)
  case app f a hf ha =>
    exact Or.elim used (fun h => or_yes_left _ (hf i h)) (fun h => or_yes_right _ (ha i h))
  case lam n t b bi ht hb =>
    exact Or.elim used (fun h => or_yes_left _ (ht i h)) (fun h => or_yes_right _ (hb _ h))
  case forallE n t b bi ht hb =>
    exact Or.elim used (fun h => or_yes_left _ (ht i h)) (fun h => or_yes_right _ (hb _ h))
  case letE n t a b nd ht ha hb =>
    rcases used with h | h | h
    · exact or_yes_left _ (ht i h)
    · exact or_yes_right _ (or_yes_left _ (ha i h))
    · exact or_yes_right _ (or_yes_right _ (hb _ h))
  case proj n j e he => exact he i used
  case mdata d e he => exact he i used

/-- The bounded capture check need only test marked indices in [0,width).
Address identity is used only after both frames are valid in this heap. -/
theorem sparse_hit {code : Expr} {old current : Locals} {a : Nat}
    (ok : Coherent extra h) (known : Known h (.hold a code old))
    (ready : Ready h current)
    (checked : ∀ i, i < width code → mentions code i = true →
      ∃ x y, current.lookup i = some x ∧ old.lookup i = some y ∧ x.address = y.address)
    (hit : h.cache a = some v) :
    Reduction extra (subst current.decode code) v.decode := by
  let mask := fun i => if i < width code then mentions code i else false
  apply capture_hit ok known ready mask _ _ hit
  · intro i used
    dsimp [mask]
    rw [ite_eq_left (uses_lt_width code i used)]
    exact mentions_covers code i used
  · intro i marked
    dsimp [mask] at marked
    split at marked
    · rename_i inside
      exact checked i inside marked
    · contradiction

/-! ### Fallback boundary -/

/-- Model only completed observations. Exceptions from the host and
nontermination are outside this total, fuel-bounded semantics. -/
def withFallback (ext : Extension) (fuel : Nat) (e : Expr)
    (accept : Value → Bool) (stock : Bool) : Bool :=
  match run ext fuel e with
  | none => stock
  | some value => if accept value then true else stock

theorem fallback_exact {fuel : Nat} {e : Expr} (accept : Value → Bool)
    (stock : Bool) (failed : run ext fuel e = none) :
    withFallback ext fuel e accept stock = stock := by
  rw [withFallback, failed]

theorem added_acceptance {fuel : Nat} {e : Expr} {accept : Value → Bool}
    (safe : Safe extra ext) (accepted : withFallback ext fuel e accept false = true) :
    ∃ value, run ext fuel e = some value ∧ accept value = true ∧
      Reduction extra e value.decode := by
  unfold withFallback at accepted
  split at accepted
  · contradiction
  · rename_i value completed
    split at accepted
    · rename_i chosen
      exact ⟨value, completed, chosen, run_sound safe completed⟩
    · contradiction

/-! ### Executable candidate checks

The allocator supplies a candidate of the same source code. The numeric
slot comparison below does not inspect Expr equality or trust a hash.
The number eight is the C++ cutoff for sparse capture sharing.
-/

def sameSlot (l r : Locals) (i : Nat) : Bool :=
  match l.lookup i, r.lookup i with
  | some a, some b => decide (a.address = b.address)
  | some _, none => false
  | none, _ => false

def checkCaptures (code : Expr) (l r : Locals) : Nat → Bool
  | 0 => true
  | n + 1 =>
    if mentions code n then
      if sameSlot l r n then checkCaptures code l r n else false
    else checkCaptures code l r n

private theorem capture_checked {code : Expr} {l r : Locals} {n : Nat}
    (yes : checkCaptures code l r n = true) (i : Nat) (hi : i < n)
    (used : mentions code i = true) :
    ∃ x y, l.lookup i = some x ∧ r.lookup i = some y ∧ x.address = y.address := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [checkCaptures] at yes
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with before | equal
    · apply ih _ before
      split at yes
      · split at yes
        · exact yes
        · contradiction
      · exact yes
    · subst i
      rw [ite_eq_left used] at yes
      split at yes
      · rename_i same
        unfold sameSlot at same
        split at same
        · rename_i x y a b
          exact ⟨x, y, a, b, of_decide_eq_true same⟩
        all_goals contradiction
      · contradiction

def reuse (heap : Heap) (address : Nat) (code : Expr) (old current : Locals) : Option Value :=
  if width code ≤ 8 then
    if checkCaptures code current old (width code) then heap.cache address else none
  else none

/-- A candidate can come from any hash policy. Its address must identify
the exact stored code and frame, and the new frame must be live. The
executable scan, rather than a premise, discharges capture agreement. -/
theorem reuse_sound {code : Expr} {old current : Locals} {a : Nat}
    (ok : Coherent extra h) (known : Known h (.hold a code old))
    (ready : Ready h current) (result : reuse h a code old current = some v) :
    Reduction extra (subst current.decode code) v.decode := by
  unfold reuse at result
  split at result
  · split at result
    · rename_i checked
      exact sparse_hit ok known ready (capture_checked checked) result
    · contradiction
  · contradiction

end Megacook.LeanSquared.KernelProof.Evaluator
