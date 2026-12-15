import LeanSquared.KernelProof.Heap

/-!
Finite executions of recursive force and the ordinary application, binding
and return paths. The physical store and a ghost allocation ordinal are
threaded through the rules. No rule has an abstract post-heap, a reduction
proof for a recursive call or a cache validity postcondition as a premise.
-/
namespace Megacook.LeanSquared.KernelProof.ForceLoop
open Lean Evaluator Heap

abbrev Abstract := Evaluator.Heap
abbrev Relation := Expr → Expr → Prop

structure State where
  mem : Store
  next : Nat

def initial : State := ⟨.empty, 0⟩

def State.fresh (s : State) (e : Expr) (l : Locals) : Thunk := .hold s.next e l
def State.delay (s : State) (p : Ptr) (b : Arena) (e : Expr) (l : Locals) : State :=
  ⟨s.mem.newThunk p b (s.fresh e l), s.next + 1⟩
def State.value (s : State) (q : Ptr) (b : Arena) (v : Value) : State :=
  ⟨s.mem.newValue q b v, s.next⟩
def State.write (s : State) (p q : Ptr) : State := ⟨s.mem.write p q, s.next⟩

inductive Job where
  | eval (code : Expr) (locals : Locals) (args : List Thunk)
  | force (p : Ptr) (cell : Thunk)

inductive Exit where
  | ret (q : Ptr)
  | unsupported
  | raised
  deriving DecidableEq, Repr

inductive Thrown : Exit → Prop where
  | unsupported : Thrown .unsupported
  | raised : Thrown .raised

/-- Allocation and force use physical cell indices. In the lookup rule the
    frame must point to the exact suspended closure. The stack path resumes
    the closure directly, bypassing the force cache. -/
inductive Exec (extra : Relation) : State → Job → Exit → State → Prop where
  | stop {s j x} (failure : Thrown x) : Exec extra s j x s
  | hit {s : State} {p t q} (hit : s.mem.results p = some q) :
      Exec extra s (.force p t) (.ret q) s
  | miss {s : State} {p} {t : Thunk} {q out} (cold : s.mem.results p = none)
      (child : Exec extra s (.eval t.code t.locals []) (.ret q) out) :
      Exec extra s (.force p t) (.ret q) (out.write p q)
  | unwind {s : State} {p} {t : Thunk} {x out} (cold : s.mem.results p = none)
      (failure : Thrown x) (child : Exec extra s (.eval t.code t.locals []) x out) :
      Exec extra s (.force p t) x out
  | lookup {s : State} {i} {l : Locals} {t p x out}
      (localSlot : l.lookup i = some t) (cell : s.mem.closures p = some t)
      (child : Exec extra s (.force p t) x out) :
      Exec extra s (.eval (.bvar i) l []) x out
  | resume {s i} {l : Locals} {t a rest x out} (localSlot : l.lookup i = some t)
      (child : Exec extra s (.eval t.code t.locals (a :: rest)) x out) :
      Exec extra s (.eval (.bvar i) l (a :: rest)) x out
  | app {s : State} {f a l stack p b x out}
      (slot : reserve s.mem.arena thunkBytes = some (p,b))
      (child : Exec extra (s.delay p b a l) (.eval f l (s.fresh a l :: stack)) x out) :
      Exec extra s (.eval (.app f a) l stack) x out
  | lam {s n d body bi l t stack x out}
      (child : Exec extra s (.eval body (.cons t l) stack) x out) :
      Exec extra s (.eval (.lam n d body bi) l (t :: stack)) x out
  | letE {s : State} {n d a body nd l stack p b x out}
      (slot : reserve s.mem.arena thunkBytes = some (p,b))
      (child : Exec extra (s.delay p b a l) (.eval body (.cons (s.fresh a l) l) stack) x out) :
      Exec extra s (.eval (.letE n d a body nd) l stack) x out
  | frame {s : State} {e l stack n p b x out}
      (slot : Heap.frame s.mem.arena n = some (some p,b))
      (child : Exec extra ⟨{s.mem with arena := b}, s.next⟩ (.eval e l stack) x out) :
      Exec extra s (.eval e l stack) x out
  | constant {s : State} {n us l args q b}
      (slot : reserve s.mem.arena valueBytes = some (q,b)) :
      Exec extra s (.eval (.const n us) l args) (.ret q) (s.value q b ⟨.const n us, args⟩)
  | literal {s : State} {n l q b} (slot : reserve s.mem.arena valueBytes = some (q,b)) :
      Exec extra s (.eval (.lit (.natVal n)) l []) (.ret q) (s.value q b ⟨.lit (.natVal n), []⟩)
  | rewrite {s n us l args r x out}
      (step : extra (spine (.const n us) args) r)
      (child : Exec extra s (.eval r .nil []) x out) :
      Exec extra s (.eval (.const n us) l args) x out

structure Valid (extra : Relation) (s : State) (h : Abstract) : Prop where
  rep : Represents s.mem h
  coherent : Coherent extra h
  sync : s.next = h.next

def Live (s : State) (h : Abstract) : Job → Prop
  | .force p t => s.mem.closures p = some t
  | .eval _ l stack => Ready h l ∧ Pending h stack

def read : Job → Expr
  | .force _ t => t.decode
  | .eval e l stack => spine (subst l.decode e) stack

/-- Old cells, values, and *published pointers* survive every child call.
    The last condition is stronger than preservation of readback alone. -/
structure Stable (s out : State) : Prop where
  cells : ∀ p t, s.mem.closures p = some t → out.mem.closures p = some t
  values : Preserves s.mem out.mem
  hot : ∀ p t q, s.mem.closures p = some t → s.mem.results p = some q →
    out.mem.results p = some q

def Answer (extra : Relation) (src : Expr) (out : State) : Exit → Prop
  | .ret q => ∃ v, out.mem.values q = some v ∧ Reduction extra src v.decode
  | .unsupported | .raised => True

structure Post (extra : Relation) (s : State) (h : Abstract) (src : Expr) (x : Exit)
    (out : State) : Prop where
  heap : ∃ final, Valid extra out final ∧ Extends h final
  stable : Stable s out
  answer : Answer extra src out x

variable {extra : Relation} {s out before : State} {h h' : Abstract} {j : Job}
  {p q : Ptr} {t : Thunk} {x : Exit} {a b : Expr}

theorem initial_valid (extra : Relation) : Valid extra initial .empty :=
  ⟨empty_represents, Coherent.empty _, rfl⟩

theorem Stable.refl (s : State) : Stable s s :=
  ⟨fun _ _ e => e, fun _ _ e => e, fun _ _ _ _ e => e⟩

theorem Stable.trans (left : Stable s before) (right : Stable before out) : Stable s out :=
  ⟨fun p t cell => right.cells p t (left.cells p t cell),
   fun q v val => right.values q v (left.values q v val),
   fun p t q cell hot => right.hot p t q (left.cells p t cell) (left.hot p t q cell hot)⟩

theorem Post.prepend (done : Post extra before h' b x out) (more : Extends h h')
    (keep : Stable s before) (step : Reduction extra a b) : Post extra s h a x out := by
  obtain ⟨final, valid, grows⟩ := done.heap
  refine ⟨⟨final, valid, more.trans grows⟩, keep.trans done.stable, ?_⟩
  cases x with
  | ret q =>
    obtain ⟨v, found, path⟩ := done.answer
    exact ⟨v, found, step.trans path⟩
  | _ => trivial

private theorem delay_ok {l : Locals} {b : Arena} (ok : Valid extra s h)
    (ready : Ready h l) (slot : reserve s.mem.arena thunkBytes = some (p,b)) (e : Expr) :
    Valid extra (s.delay p b e l) (h.allocate e l) ∧ Stable s (s.delay p b e l) ∧
    Known (h.allocate e l) (s.fresh e l) := by
  have fresh : s.fresh e l = h.fresh e l := by rw [State.fresh, ok.sync]; rfl
  have placed := Heap.placed ok.rep.valid (by decide) slot
  have diff (i : Ptr) (u : Thunk) (old : s.mem.closures i = some u) : i ≠ p :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < thunkBytes))
      (no_overlap placed (ok.rep.thunkBound i u old)))
  refine ⟨⟨?_, ok.coherent.allocate e ready, congrArg Nat.succ ok.sync⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [State.delay, fresh]; exact ok.rep.newThunk slot e l
  · intro i u old
    exact (ite_eq_right (diff i u old)).trans old
  · exact fun _ _ val => val
  · intro i u r old hot
    exact (ite_eq_right (diff i u old)).trans hot
  · rw [fresh]; exact h.fresh_known e l

private theorem finished {b : Arena} (ok : Valid extra s h)
    (slot : reserve s.mem.arena valueBytes = some (q,b)) (v : Value) :
    Post extra s h v.decode (.ret q) (s.value q b v) := by
  refine ⟨⟨h, ⟨ok.rep.newValue slot v, ok.coherent, ok.sync⟩, .refl _⟩,
    ⟨fun _ _ e => e, newValue_preserves ok.rep (Heap.placed ok.rep.valid (by decide) slot) v,
      fun _ _ _ _ e => e⟩, v, ?_, .refl _⟩
  exact ite_eq_left rfl


/-- After the child returns, its inductive conclusion supplies the readback
    and the *same* closure. No successful evaluation of the body is assumed. -/
private theorem commit {q : Ptr} (cell : s.mem.closures p = some t)
    (cold : s.mem.results p = none)
    (child : Post extra s h t.decode (.ret q) out) :
    Post extra s h t.decode (.ret q) (out.write p q) := by
  obtain ⟨final, valid, more⟩ := child.heap
  obtain ⟨v, found, path⟩ := child.answer
  have live := child.stable.cells p t cell
  have publication := publish valid.rep valid.coherent live found path
  refine ⟨⟨final.remember t v, ⟨publication.1, publication.2.1, valid.sync⟩,
    fun u hu => more u hu⟩, ⟨child.stable.cells, child.stable.values, ?_⟩, v, found, path⟩
  intro i u r old hot
  have ne : i ≠ p := by
    intro same
    subst i
    rw [cold] at hot
    contradiction
  exact (publication.2.2.2 i ne).trans (child.stable.hot i u r old hot)

/-- Induction over the combined evaluation/force trace, including nested
    allocation and publication. Even an exceptional exit preserves every
    earlier hot pointer, all old closures, and all value readbacks. -/
theorem simulate (run : Exec extra s j x out)
    (ok : Valid extra s h) (live : Live s h j) : Post extra s h (read j) x out := by
  induction run generalizing h with
  | stop failure =>
    refine ⟨⟨_, ok, .refl _⟩, .refl _, ?_⟩
    cases failure <;> trivial
  | hit hit =>
    obtain ⟨v, value, _, _, path⟩ := force_hit ok.rep ok.coherent live hit
    exact ⟨⟨_, ok, .refl _⟩, .refl _, v, value, path⟩
  | @miss s p t q final cold child ih =>
    have next := ih ok ⟨ok.coherent.locals t (ok.rep.live p t live), pending_nil h⟩
    rw [read, spine, t.readback] at next
    exact commit live cold next
  | @unwind s p t x final _ _ child ih =>
    have next := ih ok ⟨ok.coherent.locals t (ok.rep.live p t live), pending_nil h⟩
    rw [read, spine, t.readback] at next
    exact next
  | @lookup s i l t p x final localSlot cell child ih =>
    rw [read, subst, l.lookup_sound i t localSlot, spine]
    exact ih ok cell
  | @resume s i l t a rest x final localSlot child ih =>
    have next := ih ok ⟨ok.coherent.locals t (live.1 i t localSlot), live.2⟩
    rw [read, t.readback] at next
    rw [read, subst, l.lookup_sound i t localSlot]
    exact next
  | @app s f a l stack p b x final slot child ih =>
    obtain ⟨valid, stable, known⟩ := delay_ok ok live.1 slot a
    have more := h.extends_allocate a l
    have next := ih valid ⟨more.ready live.1, (more.pending live.2).cons known⟩
    exact next.prepend more stable (.refl _)
  | @lam s n d body bi l t stack x final child ih =>
    have ready := live.1.cons (live.2 t (.head stack))
    have next := ih ok ⟨ready, fun w hw => live.2 w (.tail t hw)⟩
    have step := Reduction.beta (extra := extra) n (subst l.decode d)
      (subst (under l.decode) body) bi t.decode
    rw [instantiate_under] at step
    exact next.prepend (.refl _) (.refl _) (step.stack stack)
  | @letE s n d a body nd l stack p b x final slot child ih =>
    obtain ⟨valid, stable, known⟩ := delay_ok ok live.1 slot a
    have more := h.extends_allocate a l
    have next := ih valid ⟨(more.ready live.1).cons known, more.pending live.2⟩
    have step := Reduction.zeta (extra := extra) n (subst l.decode d)
      (subst l.decode a) (subst (under l.decode) body) nd
    rw [instantiate_under] at step
    exact next.prepend more stable (step.stack stack)
  | @frame s e l stack n p b x final slot child ih =>
    have next := ih (h := h) ⟨ok.rep.frame slot, ok.coherent, ok.sync⟩
      live
    exact next.prepend (.refl _) ⟨fun _ _ e => e, fun _ _ e => e, fun _ _ _ _ e => e⟩ (.refl _)
  | @constant s n us l args q b slot => exact finished ok slot ⟨.const n us, args⟩
  | @literal s n l q b slot => exact finished ok slot ⟨.lit (.natVal n), []⟩
  | @rewrite s n us l args r x final step child ih =>
    have next := ih ok ⟨ready_nil _, pending_nil _⟩
    rw [read, Locals.decode, subst_empty, spine] at next
    exact next.prepend (.refl _) (.refl _) (.rule step)

/-! ### Which result slots can be touched by a recursive call? -/

/-- Capture reachability includes the root thunk itself. -/
inductive Reaches (u : Thunk) : Thunk → Prop where
  | self : Reaches u u
  | through {t v : Thunk} {i} (slot : t.locals.lookup i = some v)
      (tail : Reaches u v) : Reaches u t

def Free (u : Thunk) (l : Locals) : Prop :=
  ∀ i t, l.lookup i = some t → ¬Reaches u t

def Avoid (u : Thunk) : Job → Prop
  | .force _ t => ¬Reaches u t
  | .eval _ l stack => Free u l ∧ ∀ t ∈ stack, ¬Reaches u t

private theorem lookup_smaller {l : Locals} {i} (hit : l.lookup i = some t) :
    sizeOf t < sizeOf l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => contradiction
    | cons a tail =>
      change some a = some t at hit
      cases hit
      simp only [Locals.cons.sizeOf_spec]
      omega
  | succ i ih =>
    cases l with
    | nil => contradiction
    | cons a tail =>
      have lt := ih (l := tail) hit
      simp only [Locals.cons.sizeOf_spec]
      omega

private theorem environment_smaller (t : Thunk) : sizeOf t.locals < sizeOf t := by
  cases t
  simp only [Thunk.locals, Thunk.hold.sizeOf_spec]
  omega

theorem Reaches.size {u : Thunk} (reach : Reaches u t) : sizeOf u ≤ sizeOf t := by
  induction reach with
  | self => exact Nat.le_refl _
  | through found _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_trans (lookup_smaller found) (environment_smaller _)))

theorem own_locals_free (t : Thunk) : Free t t.locals := by
  intro i u slot reach
  exact Nat.not_lt_of_ge reach.size (Nat.lt_trans (lookup_smaller slot) (environment_smaller t))

private theorem Free.cons {l : Locals} {u : Thunk} (tail : Free u l) (head : ¬Reaches u t) :
    Free u (.cons t l) := by
  intro i v hit
  cases i with
  | zero => cases (show some t = some v from hit); exact head
  | succ i => exact tail i v hit

private theorem fresh_free {l : Locals} {u : Thunk} (ok : Valid extra s h)
    (cell : s.mem.closures p = some u) (clean : Free u l) (code : Expr) :
    ¬Reaches u (s.fresh code l) := by
  have lt : u.address < s.next := by rw [ok.sync]; exact (ok.rep.live p u cell).1
  intro reach
  cases reach with
  | self => exact Nat.lt_irrefl _ lt
  | through slot tail => exact clean _ _ slot tail

private theorem fresh_away {b : Arena} {i : Ptr} {u : Thunk}
    (ok : Valid extra s h) (cell : s.mem.closures i = some u)
    (slot : reserve s.mem.arena thunkBytes = some (p,b)) (code : Expr) (l : Locals) :
    (s.delay p b code l).mem.results i = s.mem.results i := by
  have bound := no_overlap (Heap.placed ok.rep.valid (by decide) slot) (ok.rep.thunkBound i u cell)
  have ne : i ≠ p := Nat.ne_of_lt (Nat.lt_of_lt_of_le
    (Nat.lt_add_of_pos_right (by decide : 0 < thunkBytes)) bound)
  exact ite_eq_right ne

/-- No changes to the result field of an unreachable live thunk. This
    includes arbitrary new thunk allocations and both exceptional outcomes. -/
theorem unchanged {i : Ptr} {u : Thunk} (run : Exec extra s j x out)
    (ok : Valid extra s h) (live : Live s h j)
    (cell : s.mem.closures i = some u) (free : Avoid u j) :
    out.mem.results i = s.mem.results i := by
  induction run generalizing h with
  | stop | hit | constant | literal => rfl
  | @miss s p t q final cold child ih =>
    have ne : i ≠ p := by
      intro same
      subst p
      have eq := Option.some.inj (cell.symm.trans live)
      subst t
      exact free .self
    have disjoint : Free u t.locals := fun _ _ slot path => free (.through slot path)
    have stable := ih ok ⟨ok.coherent.locals t (ok.rep.live p t live), pending_nil h⟩ cell
      ⟨disjoint, fun _ mem => by cases mem⟩
    exact (ite_eq_right ne).trans stable
  | @unwind s p t x final _ _ child ih =>
    have disjoint : Free u t.locals := fun _ _ slot path => free (.through slot path)
    exact ih ok ⟨ok.coherent.locals t (ok.rep.live p t live), pending_nil h⟩ cell
      ⟨disjoint, fun _ mem => by cases mem⟩
  | lookup slot ptr child ih => exact ih ok ptr cell (free.1 _ _ slot)
  | @resume s k l t a rest x final slot child ih =>
    have disjoint : Free u t.locals := fun _ _ ix path => free.1 k t slot (.through ix path)
    exact ih ok ⟨ok.coherent.locals t (live.1 k t slot), live.2⟩ cell ⟨disjoint, free.2⟩
  | @app s f a l stack p b x final slot child ih =>
    obtain ⟨valid, stable, known⟩ := delay_ok ok live.1 slot a
    have more := h.extends_allocate a l
    refine (ih valid ⟨more.ready live.1, (more.pending live.2).cons known⟩
      (stable.cells i u cell) ⟨free.1, ?_⟩).trans (fresh_away ok cell slot a l)
    intro v mem
    cases mem with
    | head => exact fresh_free ok cell free.1 a
    | tail _ inStack => exact free.2 _ inStack
  | @lam s n d body bi l t stack x final child ih =>
    exact ih ok ⟨live.1.cons (live.2 _ (.head _)), fun w hw => live.2 w (.tail t hw)⟩ cell
      ⟨free.1.cons (free.2 _ (.head _)), fun w hw => free.2 w (.tail t hw)⟩
  | @letE s n d a body nd l stack p b x final slot child ih =>
    obtain ⟨valid, stable, known⟩ := delay_ok ok live.1 slot a
    have more := h.extends_allocate a l
    exact (ih valid ⟨(more.ready live.1).cons known, more.pending live.2⟩
      (stable.cells i u cell) ⟨free.1.cons (fresh_free ok cell free.1 a), free.2⟩).trans
      (fresh_away ok cell slot a l)
  | frame slot child ih =>
    exact ih (h := h) ⟨ok.rep.frame slot, ok.coherent, ok.sync⟩ live cell free
  | rewrite step child ih =>
    exact ih ok ⟨ready_nil _, pending_nil _⟩ cell
      ⟨by intro _ _ hit; contradiction, fun _ mem => by cases mem⟩

theorem during_force (child : Exec extra s (.eval t.code t.locals []) x out)
    (ok : Valid extra s h) (cell : s.mem.closures p = some t) :
    out.mem.results p = s.mem.results p :=
  unchanged child ok ⟨ok.coherent.locals t (ok.rep.live p t cell), pending_nil h⟩ cell
    ⟨own_locals_free t, fun _ mem => by cases mem⟩

theorem throw_no_publish (run : Exec extra s (.force p t) x out)
    (failure : Thrown x) (ok : Valid extra s h) (cell : s.mem.closures p = some t) :
    out.mem.results p = s.mem.results p := by
  cases run with
  | stop => rfl
  | hit | miss => cases failure
  | unwind _ _ child => exact during_force child ok cell


theorem returned_slot (run : Exec extra s (.force p t) (.ret q) out) :
    out.mem.results p = some q := by
  cases run with
  | stop failure => cases failure
  | hit hit => exact hit
  | miss => exact ite_eq_left rfl
  | unwind _ failure => cases failure

theorem recursive_force (run : Exec extra s (.force p t) (.ret q) out)
    (ok : Valid extra s h) (cell : s.mem.closures p = some t) :
    out.mem.closures p = some t ∧ out.mem.results p = some q ∧
    ∃ final v, Valid extra out final ∧ Extends h final ∧
      out.mem.values q = some v ∧ readForced out.mem p = some v ∧
      final.cache t.address = some v ∧ Reduction extra t.decode v.decode := by
  have done := simulate run ok cell
  obtain ⟨final, valid, more⟩ := done.heap
  have survives := done.stable.cells p t cell
  have written := returned_slot run
  obtain ⟨v, val, readback, hit, step⟩ := force_hit valid.rep valid.coherent survives written
  exact ⟨survives, written, final, v, valid, more, val, readback, hit, step⟩

/-- A repetition in the same state can return through the pointer-hit rule
    with no child. It need not allocate a new copy of the value. -/
theorem second_demand (run : Exec extra s (.force p t) (.ret q) out) :
    Exec extra out (.force p t) (.ret q) out := .hit (returned_slot run)

/-- Force each argument in source order. A repeated address may occur
    anywhere. The remaining calls start from the preceding post-store. -/
inductive Loop (extra : Relation) :
    State → List Ptr → List Thunk → List Ptr → State → Prop where
  | nil {s : State} : Loop extra s [] [] [] s
  | cons {s : State} {p : Ptr} {t : Thunk} {q : Ptr} {mid : State} {ps ts qs} {out : State}
      (cell : s.mem.closures p = some t) (one : Exec extra s (.force p t) (.ret q) mid)
      (rest : Loop extra mid ps ts qs out) :
      Loop extra s (p :: ps) (t :: ts) (q :: qs) out

variable {ps qs : List Ptr} {ts : List Thunk} {db : Program} {calls : Calls} {fn i : Ptr}

theorem loop_length (run : Loop extra s ps ts qs out) :
    ps.length = qs.length ∧ ts.length = qs.length := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem loop_sound (run : Loop extra s ps ts qs out) (ok : Valid extra s h) :
    Stable s out ∧ Forced extra out.mem ts qs ∧
    ∃ final, Valid extra out final ∧ Extends h final ∧ Pending final ts := by
  induction run generalizing h with
  | nil => exact ⟨.refl _, .nil, h, ok, .refl _, pending_nil _⟩
  | @cons s p t q mid ps ts qs out cell one rest ih =>
    have head := simulate one ok cell
    obtain ⟨v, val, path⟩ := head.answer
    obtain ⟨middle, valid, more⟩ := head.heap
    obtain ⟨stable, forced, final, valid', more', pending⟩ := ih valid
    exact ⟨head.stable.trans stable, .cons (stable.values _ _ val) path forced,
      final, valid', more.trans more', pending.cons ((more.trans more') t (ok.rep.live p t cell))⟩

/-- Even a throwing next demand leaves a successful prefix's values live,
    its already hot result slots intact, and the failing thunk unchanged. -/
theorem loop_exception {mid : State}
    (prefixRun : Loop extra s ps ts qs mid) (ok : Valid extra s h)
    (cell : mid.mem.closures p = some t) (next : Exec extra mid (.force p t) x out)
    (failure : Thrown x) :
    Stable s out ∧ Stable mid out ∧ Forced extra out.mem ts qs ∧
    out.mem.results p = mid.mem.results p ∧ ∃ final, Valid extra out final ∧ Extends h final := by
  obtain ⟨stable, forced, middle, valid, more, _⟩ := loop_sound prefixRun ok
  have post := simulate next valid cell
  obtain ⟨final, finalOK, last⟩ := post.heap
  exact ⟨stable.trans post.stable, post.stable, forced.preserve post.stable.values,
    throw_no_publish next failure valid cell, final, finalOK, more.trans last⟩

/-- A successful physical force loop discharges the argument relation
    required by the generic memo theorem. Different thunks need Conv. -/
theorem loop_hit (run : Loop extra s ps ts qs out) (ok : Valid extra s h)
    (table : ValidCalls extra db s.mem calls) (arity : ps.length = (db fn).arity)
    (bits : Ptr → UInt64) (hit : lookup bits calls fn qs = .hit i q) :
    ∃ v, out.mem.values q = some v ∧ Conv extra (spine (db fn).symbol ts) v.decode := by
  obtain ⟨stable, forced, _⟩ := loop_sound run ok
  exact memo_hit (table.preserve stable.values) ((loop_length run).1.symm.trans arity) forced bits hit

/-- Execute a miss body on the post-loop heap. The write uses the actual
    returned pointer. A valid post-recursion table or value is not a premise. -/
theorem loop_store {mid : State}
    (run : Loop extra s ps ts qs mid) (ok : Valid extra s h)
    (table : ValidCalls extra db s.mem calls)
    (good : 0 < (db fn).arity ∧ (db fn).arity ≤ arityLimit)
    (arity : ps.length = (db fn).arity)
    (unfolding : extra (db fn).symbol (db fn).body)
    (body : Exec extra mid (.eval (db fn).body .nil ts) (.ret q) out)
    (index : Nat) :
    ValidCalls extra db out.mem (insert calls index fn qs q ts) ∧
    ∃ v, out.mem.values q = some v ∧ Reduction extra (spine (db fn).symbol ts) v.decode := by
  obtain ⟨stable, forced, middle, valid, _, pending⟩ := loop_sound run ok
  have post := simulate body valid ⟨ready_nil _, pending⟩
  obtain ⟨v, value, step⟩ := post.answer
  rw [read, Locals.decode, subst_empty] at step
  have path := ((Reduction.rule unfolding).stack ts).trans step
  have table' := table.preserve (stable.trans post.stable).values
  exact ⟨table'.store good ((loop_length run).1.symm.trans arity)
    (forced.preserve post.stable.values) value path index, v, value, path⟩

/-! ### A concrete nested force, including a frame allocation -/

def identityTerm (n : Nat) : Expr :=
  .app (.lam `x (.const ``Nat []) (.bvar 0) .default) (.lit (.natVal n))

def coldRoot (n : Nat) := initial.delay 0 ⟨1,24⟩ (identityTerm n) .nil
def rootThunk (n : Nat) := initial.fresh (identityTerm n) .nil

/-- Start empty, reserve a closure, suspend the argument, reserve an
    eight-byte frame and force the captured argument. Both writes point
    to the same 32-byte value. A second demand requires no evaluation. -/
theorem nested_identity (n : Nat) :
    let noRule : Relation := fun _ _ => False
    ∃ final, Exec noRule (coldRoot n) (.force 0 (rootThunk n)) (.ret 56) final ∧
      final.mem.results 0 = some 56 ∧ final.mem.results 24 = some 56 ∧
      final.mem.values 56 = some ⟨.lit (.natVal n), []⟩ ∧
      Exec noRule final (.force 0 (rootThunk n)) (.ret 56) final ∧
      Reduction noRule (identityTerm n) (.lit (.natVal n)) := by
  intro noRule
  let s := coldRoot n
  let e := Expr.lit (.natVal n)
  let arg := s.fresh e .nil
  let delayed := s.delay 24 ⟨1,48⟩ e .nil
  let framed : State := ⟨{delayed.mem with arena := ⟨1,56⟩}, delayed.next⟩
  let loaded := framed.value 56 ⟨1,88⟩ ⟨e, []⟩
  let saved := loaded.write 24 56
  let final := saved.write 0 56
  have fetched : Exec noRule framed (.force 24 arg) (.ret 56) saved :=
    .miss rfl (.literal (b := ⟨1,88⟩)
      (by change reserve ⟨1,56⟩ valueBytes = some (56, ⟨1,88⟩); decide))
  have readArg : Exec noRule framed (.eval (.bvar 0) (.cons arg .nil) []) (.ret 56) saved :=
    .lookup (p := 24) (t := arg) rfl rfl fetched
  have run : Exec noRule s (.force 0 (rootThunk n)) (.ret 56) final :=
    .miss rfl (.app (p := 24) (b := ⟨1,48⟩)
      (by change reserve ⟨1,24⟩ thunkBytes = some (24, ⟨1,48⟩); decide)
      (.frame (n := 1) (p := 48) (b := ⟨1,56⟩)
        (by change Heap.frame ⟨1,48⟩ 1 = some (some 48, ⟨1,56⟩); decide) (.lam readArg)))
  have valid : Valid noRule s (Evaluator.Heap.empty.allocate (identityTerm n) .nil) :=
    (delay_ok (p := 0) (b := ⟨1,24⟩) (initial_valid noRule) (ready_nil _) rfl (identityTerm n)).1
  obtain ⟨v, ptr, path⟩ := (simulate run valid rfl).answer
  have literal : final.mem.values 56 = some ⟨e, []⟩ := rfl
  cases Option.some.inj (ptr.symm.trans literal)
  refine ⟨final, run, rfl, rfl, literal, second_demand run, ?_⟩
  change Reduction noRule (subst Expr.bvar (identityTerm n)) e at path
  rwa [subst_empty] at path

end Megacook.LeanSquared.KernelProof.ForceLoop
