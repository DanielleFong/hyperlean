import Lean

/-!
Fixed declaration replay. A scheduler permutes jobs, never the declarations
from which their input snapshots were built. Theorems concern Lean values.
The runtime, parser and implementation of kernel externs remain trusted.
-/

namespace Megacook.LeanSquared.Parallel

abbrev Step (S D : Type) := S → D → Option S

structure Job (S D : Type) where
  before : S
  decl : D
  after : S

variable {S D α : Type}

/-- Reference fold. An unsuccessful addition terminates the replay. -/
def serial (check : Step S D) (start : S) : List D → Option S
  | [] => some start
  | d :: ds => (check start d).bind fun next => serial check next ds

/-- The reference retains exactly the successful result of an ordinary
Except-valued fold. Error payloads are intentionally erased. -/
theorem serial_toOption {E : Type} (step : S → D → Except E S) (start : S) (ds : List D) :
    serial (fun s d => (step s d).toOption) start ds =
      (ds.foldlM step start).toOption := by
  induction ds generalizing start with
  | nil => rfl
  | cons d ds ih =>
    rw [serial]
    change _ = (step start d >>= fun next => ds.foldlM step next).toOption
    cases h : step start d with
    | error _ => rfl
    | ok next => exact ih next

/-- A proposed state may be wrong. Its only role here is to describe jobs. -/
def plan (predict : Step S D) (start : S) : List D → Option (List (Job S D) × S)
  | [] => some ([], start)
  | d :: ds =>
    match predict start d with
    | none => none
    | some next =>
      match plan predict next ds with
      | none => none
      | some (tail, finish) => some (⟨start, d, next⟩ :: tail, finish)

/-- Recompute the transition on the exact pre-insertion snapshot. -/
def validate (check : Step S D) (guard : S → S → Bool) (j : Job S D) : Bool :=
  match check j.before j.decl with
  | none => false
  | some actual => guard actual j.after

/-- Scheduling certificates cover full jobs, including each snapshot and input.
Multiplicity matters even for repeated declarations. -/
structure Schedule (α : Type) where
  batches : List α → List (List α)
  covers : ∀ jobs, (batches jobs).flatten.Perm jobs

private theorem singleton_batches (jobs : List α) :
    (jobs.map (fun j => [j])).flatten = jobs := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]

def byPriority (higher : α → α → Bool) : Schedule α where
  batches jobs := (jobs.mergeSort higher).map fun j => [j]
  covers jobs := by
    rw [singleton_batches]
    exact List.mergeSort_perm jobs higher

/-- A real two-batch split. The priority predicate has no proof obligation. -/
def partition (first : α → Bool) : Schedule α where
  batches jobs := [jobs.filter first, jobs.filter fun j => !first j]
  covers jobs := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.filter_append_perm first jobs

def reverseOrder : Schedule α where
  batches jobs := jobs.reverse.map fun j => [j]
  covers jobs := by
    rw [singleton_batches]
    exact List.reverse_perm jobs

/-- A raw schedule may be proposed by an untrusted priority algorithm. The
coverage check compares indices, so it works even on opaque state types.
This small reference implementation uses list indexing and permutation tests. -/
def covered (indices : List (List Nat)) (n : Nat) : Bool :=
  indices.flatten.isPerm (List.range n)

private theorem canonical_indices (jobs : List α) :
    (List.range jobs.length).filterMap (fun i => jobs[i]?) = jobs := by
  have h : (List.range jobs.length).map (fun i => jobs[i]?) = jobs.map some := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range]
      exact List.getElem?_eq_getElem (by simpa using hj)
  have eq := congrArg (List.filterMap id) h
  simpa only [List.filterMap_map, Function.id_comp, List.filterMap_some] using eq

theorem covered_perm {indices : List (List Nat)} {jobs : List α}
    (ok : covered indices jobs.length = true) :
    (indices.map (List.filterMap fun i => jobs[i]?)).flatten.Perm jobs := by
  have p : indices.flatten.Perm (List.range jobs.length) := List.isPerm_iff.mp ok
  have q := p.filterMap (fun i => jobs[i]?)
  rw [List.filterMap_flatten, canonical_indices] at q
  exact q

/-- Invalid external plans are replaced by a canonical schedule. -/
def auditedOrder (indices : List (List Nat)) : Schedule α where
  batches jobs :=
    if covered indices jobs.length then indices.map (List.filterMap fun i => jobs[i]?)
    else [jobs]
  covers jobs := by
    split
    · exact covered_perm (by assumption)
    · simp

/-- Separate launch and join. The specification of Task.spawn is pure. -/
@[noinline] private def launch (f : α → Bool) (batch : List α) : Task Bool :=
  Task.spawn fun _ => batch.all f

def parallelAll (s : Schedule α) (f : α → Bool) (jobs : List α) : Bool :=
  let tasks := (s.batches jobs).map (launch f)
  (tasks.map Task.get).all id

-- Direct inductions keep the scheduling and replay theorems axiom-free.
private theorem append_all (xs ys : List α) (f : α → Bool) :
    (xs ++ ys).all f = (xs.all f && ys.all f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.all_cons, List.all_cons, ih, Bool.and_assoc]

private theorem perm_all {xs ys : List α} (p : xs.Perm ys) (f : α → Bool) :
    xs.all f = ys.all f := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun b => f x && b) ih
  | swap x y l => exact Bool.and_left_comm (f y) (f x) (l.all f)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem batch_all (batches : List (List α)) (f : α → Bool) :
    ((batches.map (launch f)).map Task.get).all id = batches.flatten.all f := by
  induction batches with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.map_cons, List.all_cons, ih, List.flatten_cons, append_all]
    rfl

theorem parallelAll_eq (s : Schedule α) (f : α → Bool) (jobs : List α) :
    parallelAll s f jobs = jobs.all f := by
  unfold parallelAll
  exact (batch_all _ f).trans (perm_all (s.covers jobs) f)

/-- The returned state is the last prediction. Acceptance requires successful
validation of every transition along the chain from the supplied start. -/
def replay (s : Schedule (Job S D)) (check predict : Step S D)
    (guard : S → S → Bool) (start : S) (ds : List D) : Option S :=
  match plan predict start ds with
  | none => none
  | some (jobs, finish) =>
    bif parallelAll s (validate check guard) jobs then some finish else none

/-- The producer never swaps, duplicates or substitutes a declaration. -/
theorem plan_inputs {predict : Step S D} {start finish : S} {ds : List D}
    {jobs : List (Job S D)} (built : plan predict start ds = some (jobs, finish)) :
    jobs.map Job.decl = ds := by
  induction ds generalizing start jobs with
  | nil =>
    cases built
    rfl
  | cons d ds ih =>
    cases hp : predict start d with
    | none => rw [plan, hp] at built; cases built
    | some next =>
      cases ht : plan predict next ds with
      | none => simp only [plan, hp, ht] at built; cases built
      | some pair =>
        obtain ⟨tail, last⟩ := pair
        simp only [plan, hp, ht] at built
        cases built
        rw [List.map_cons, ih ht]

private theorem perm_map {β : Type} {xs ys : List α} (f : α → β) (p : xs.Perm ys) :
    (xs.map f).Perm (ys.map f) := by
  induction p with
  | nil => exact .nil
  | cons x _ ih => exact .cons (f x) ih
  | swap x y l => exact .swap (f x) (f y) (l.map f)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem scheduled_inputs (s : Schedule (Job S D))
    {predict : Step S D} {start finish : S} {ds : List D} {jobs : List (Job S D)}
    (built : plan predict start ds = some (jobs, finish)) :
    ((s.batches jobs).flatten.map Job.decl).Perm ds := by
  have p := perm_map Job.decl (s.covers jobs)
  rw [plan_inputs built] at p
  exact p

/-- All schedules give the same result, even if the producer is wrong. -/
theorem schedule_irrelevant (a b : Schedule (Job S D)) (check predict : Step S D)
    (guard : S → S → Bool) (start : S) (ds : List D) :
    replay a check predict guard start ds = replay b check predict guard start ds := by
  cases h : plan predict start ds with
  | none => rw [replay, replay, h]
  | some pair =>
    obtain ⟨jobs, last⟩ := pair
    unfold replay
    rw [h]
    exact congrArg (fun ok => bif ok then some last else none)
      ((parallelAll_eq a _ jobs).trans (parallelAll_eq b (validate check guard) jobs).symm)

/-- The guard need only certify actual successor states for the same input.
This is an explicit premise, including when the guard ignores its arguments. -/
def Agreement (check predict : Step S D) (guard : S → S → Bool) : Prop :=
  ∀ before d actual proposed,
    check before d = some actual → predict before d = some proposed →
    guard actual proposed = true → actual = proposed

private theorem split_true {a b : Bool} (ok : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases ok
  | true => exact ⟨rfl, ok⟩

/-- Agreement can be confined to the jobs of one execution, with no
assumption about unreachable kernel environments. -/
def AgreementOn (jobs : List (Job S D)) (check predict : Step S D)
    (guard : S → S → Bool) : Prop :=
  ∀ j ∈ jobs, ∀ actual, check j.before j.decl = some actual →
    predict j.before j.decl = some j.after → guard actual j.after = true → actual = j.after

theorem plan_sound {check predict : Step S D} {guard : S → S → Bool}
    {ds : List D} {start finish : S} {jobs : List (Job S D)}
    (built : plan predict start ds = some (jobs, finish))
    (agree : AgreementOn jobs check predict guard)
    (valid : jobs.all (validate check guard) = true) :
    serial check start ds = some finish := by
  induction ds generalizing start jobs with
  | nil =>
    cases built
    rfl
  | cons d ds ih =>
    cases hp : predict start d with
    | none => rw [plan, hp] at built; cases built
    | some next =>
      cases ht : plan predict next ds with
      | none => simp only [plan, hp, ht] at built; cases built
      | some pair =>
        obtain ⟨tail, last⟩ := pair
        simp only [plan, hp, ht] at built
        cases built
        obtain ⟨head, rest⟩ := split_true (List.all_cons ▸ valid)
        cases hc : check start d with
        | none => simp only [validate, hc] at head; cases head
        | some actual =>
          have eq : actual = next :=
            agree _ (.head _) actual hc hp (by simpa only [validate, hc] using head)
          rw [serial, hc, eq]
          exact ih ht (fun j hj => agree j (.tail _ hj)) rest

theorem replay_sound_on {check predict : Step S D} {guard : S → S → Bool}
    {s : Schedule (Job S D)} {ds : List D} {start finish : S}
    (agree : ∀ jobs, plan predict start ds = some (jobs, finish) →
      AgreementOn jobs check predict guard)
    (accepted : replay s check predict guard start ds = some finish) :
    serial check start ds = some finish := by
  cases h : plan predict start ds with
  | none => rw [replay, h] at accepted; cases accepted
  | some pair =>
    obtain ⟨jobs, last⟩ := pair
    cases valid : jobs.all (validate check guard) with
    | false =>
      simp only [replay, h, parallelAll_eq, valid] at accepted
      cases accepted
    | true =>
      simp only [replay, h, parallelAll_eq, valid] at accepted
      cases accepted
      exact plan_sound h (agree jobs h) valid

theorem replay_sound {check predict : Step S D} {guard : S → S → Bool}
    (agree : Agreement check predict guard)
    {s : Schedule (Job S D)} {ds : List D} {start finish : S}
    (accepted : replay s check predict guard start ds = some finish) :
    serial check start ds = some finish :=
  replay_sound_on (fun _ _ j _ actual => agree j.before j.decl actual j.after) accepted

/-- Completeness requires the producer to follow every successful checked step.
There is no condition on what it proposes for a rejected declaration. -/
def Follows (check predict : Step S D) (guard : S → S → Bool) : Prop :=
  ∀ before d actual, check before d = some actual →
    predict before d = some actual ∧ guard actual actual = true

private theorem plan_complete {check predict : Step S D} {guard : S → S → Bool}
    (follows : Follows check predict guard) {ds : List D} {start finish : S}
    (ok : serial check start ds = some finish) :
    ∃ jobs, plan predict start ds = some (jobs, finish) ∧
      jobs.all (validate check guard) = true := by
  induction ds generalizing start with
  | nil =>
    have e : start = finish := Option.some.inj ok
    exact ⟨[], by subst finish; rfl, rfl⟩
  | cons d ds ih =>
    cases hc : check start d with
    | none => rw [serial, hc] at ok; cases ok
    | some next =>
      obtain ⟨hp, eq⟩ := follows start d next hc
      obtain ⟨tail, ht, valid⟩ := ih (start := next) (by simpa only [serial, hc, Option.bind_some] using ok)
      refine ⟨⟨start, d, next⟩ :: tail, ?_, ?_⟩
      · rw [plan, hp]
        change (match plan predict next ds with
          | none => none
          | some (js, endState) => some (Job.mk start d next :: js, endState)) = _
        rw [ht]
      · simp only [List.all_cons, validate, hc, eq, valid]
        rfl

theorem replay_complete {check predict : Step S D} {guard : S → S → Bool}
    (follows : Follows check predict guard) (s : Schedule (Job S D))
    {ds : List D} {start finish : S} (ok : serial check start ds = some finish) :
    replay s check predict guard start ds = some finish := by
  obtain ⟨jobs, built, valid⟩ := plan_complete follows ok
  simp only [replay, built, parallelAll_eq, valid]
  rfl

theorem replay_eq_serial {check predict : Step S D} {guard : S → S → Bool}
    (agree : Agreement check predict guard) (follows : Follows check predict guard)
    (s : Schedule (Job S D)) (start : S) (ds : List D) :
    replay s check predict guard start ds = serial check start ds := by
  cases h : serial check start ds with
  | some finish => exact replay_complete follows s h
  | none =>
    cases r : replay s check predict guard start ds with
    | none => rfl
    | some finish =>
      have contra := replay_sound agree r
      rw [h] at contra
      contradiction

/-- A genuine executable post-state equality guard for decidable states.
There is no premise about the accuracy of the predictor. -/
def guarded [DecidableEq S] (s : Schedule (Job S D)) (check predict : Step S D)
    (start : S) (ds : List D) : Option S :=
  replay s check predict (fun actual proposed => decide (actual = proposed)) start ds

theorem guarded_sound [DecidableEq S] {s : Schedule (Job S D)}
    {check predict : Step S D} {start finish : S} {ds : List D}
    (ok : guarded s check predict start ds = some finish) :
    serial check start ds = some finish :=
  replay_sound (guard := fun x y => decide (x = y)) (predict := predict)
    (fun _ _ _ _ _ _ h => of_decide_eq_true h) ok

/-- Recompute serially on any failed guard or failed prediction. The fallback
is lazy. It starts from the original state and never reuses a speculative state. -/
def withFallback [DecidableEq S] (s : Schedule (Job S D)) (check predict : Step S D)
    (start : S) (ds : List D) : Option S :=
  match guarded s check predict start ds with
  | some finish => some finish
  | none => serial check start ds

theorem withFallback_eq [DecidableEq S] (s : Schedule (Job S D))
    (check predict : Step S D) (start : S) (ds : List D) :
    withFallback s check predict start ds = serial check start ds := by
  unfold withFallback
  cases h : guarded s check predict start ds with
  | none => rfl
  | some _ => exact (guarded_sound h).symm

/-- Rechecking the checked producer is redundant but unconditional. This serves
as a runnable oracle for the transformation on opaque state types. -/
def checkedPlan (s : Schedule (Job S D)) (check : Step S D)
    (start : S) (ds : List D) : Option S :=
  replay s check check (fun _ _ => true) start ds

theorem checkedPlan_eq (s : Schedule (Job S D)) (check : Step S D) (start : S) (ds : List D) :
    checkedPlan s check start ds = serial check start ds := by
  apply replay_eq_serial
  · exact fun _ _ _ _ left right _ => Option.some.inj (left.symm.trans right)
  · exact fun _ _ _ ok => ⟨ok, rfl⟩

open Lean

/-- Same limits and cancellation setting as the native fixed-export checker. -/
def kernelStep : Step Kernel.Environment Declaration :=
  fun env d => (env.addDeclCore 0 0 d none).toOption

/-- Only these three forms are provisionally inserted in the bodies experiment. -/
def isBody : Declaration → Bool
  | .thmDecl _ | .defnDecl _ | .opaqueDecl _ => true
  | _ => false

/-- Takes an ordered stream of declarations after grouping inductives. -/
def provisional : Step Kernel.Environment Declaration :=
  fun env d =>
    if isBody d then (env.addDeclWithoutChecking d).toOption
    else kernelStep env d

abbrev KernelSchedule := Schedule (Job Kernel.Environment Declaration)

/-- The benchmark's worker only tests success. Its simulation obligation is
explicit. Equality of names, hashes or final declaration counts is insufficient. -/
def shadow (s : KernelSchedule) (env : Kernel.Environment) (ds : List Declaration) :=
  replay s kernelStep provisional (fun _ _ => true) env ds

theorem shadow_order (a b : KernelSchedule) (env : Kernel.Environment)
    (ds : List Declaration) : shadow a env ds = shadow b env ds :=
  schedule_irrelevant a b kernelStep provisional (fun _ _ => true) env ds

/-- Concrete proof obligation for just the speculative steps in one plan.
Checked steps discharge their own obligation by determinism. -/
def BodyAgreement (jobs : List (Job Kernel.Environment Declaration)) : Prop :=
  ∀ j ∈ jobs, isBody j.decl = true → ∀ actual,
    kernelStep j.before j.decl = some actual →
    (j.before.addDeclWithoutChecking j.decl).toOption = some j.after →
    actual = j.after

theorem shadow_sound_on {s : KernelSchedule} {env finish : Kernel.Environment}
    {ds : List Declaration}
    (agree : ∀ jobs, plan provisional env ds = some (jobs, finish) → BodyAgreement jobs)
    (ok : shadow s env ds = some finish) :
    serial kernelStep env ds = some finish := by
  refine replay_sound_on ?_ ok
  intro jobs built j hj actual checked proposed _
  unfold provisional at proposed
  split at proposed
  · exact agree jobs built j hj (by assumption) actual checked proposed
  · exact Option.some.inj (checked.symm.trans proposed)

theorem shadow_sound
    (sameSuccessor : ∀ env d actual proposed,
      kernelStep env d = some actual → provisional env d = some proposed →
      actual = proposed)
    {s : KernelSchedule} {env finish : Kernel.Environment} {ds : List Declaration}
    (ok : shadow s env ds = some finish) :
    serial kernelStep env ds = some finish :=
  replay_sound (predict := provisional) (guard := fun _ _ => true)
    (fun e d a p hc hp _ => sameSuccessor e d a p hc hp) ok

/-- Sufficient for equality on success and failure. No premise is needed on
a rejected step. This law is *not* postulated as an axiom. -/
theorem shadow_eq_serial
    (extendsChecked : ∀ env d actual, isBody d = true → kernelStep env d = some actual →
      (env.addDeclWithoutChecking d).toOption = some actual)
    (s : KernelSchedule) (env : Kernel.Environment) (ds : List Declaration) :
    shadow s env ds = serial kernelStep env ds := by
  have follows : Follows kernelStep provisional (fun _ _ => true) := by
    intro before d actual checked
    refine ⟨?_, rfl⟩
    unfold provisional
    split
    · exact extendsChecked before d actual (by assumption) checked
    · exact checked
  apply replay_eq_serial _ follows
  intro before d actual proposed checked predicted _
  exact Option.some.inj ((follows before d actual checked).1.symm.trans predicted)

theorem checkedKernel_eq (s : KernelSchedule) (env : Kernel.Environment)
    (ds : List Declaration) :
    checkedPlan s kernelStep env ds = serial kernelStep env ds :=
  checkedPlan_eq s kernelStep env ds

/-- Bridge to the exact ordered stock kernel fold at a successful result.
This theorem assumes agreement only on provisional body steps in this plan. -/
theorem shadow_implies_kernel_fold {s : KernelSchedule} {env finish : Kernel.Environment}
    {ds : List Declaration}
    (agree : ∀ jobs, plan provisional env ds = some (jobs, finish) → BodyAgreement jobs)
    (ok : shadow s env ds = some finish) :
    ds.foldlM (fun (e : Kernel.Environment) d => e.addDeclCore 0 0 d none) env =
      Except.ok finish := by
  have exactResult := shadow_sound_on agree ok
  unfold kernelStep at exactResult
  rw [serial_toOption] at exactResult
  cases h : ds.foldlM (fun (e : Kernel.Environment) d => e.addDeclCore 0 0 d none) env with
  | error _ => rw [h] at exactResult; cases exactResult
  | ok state =>
    rw [h] at exactResult
    exact congrArg Except.ok (Option.some.inj exactResult)

end Megacook.LeanSquared.Parallel
