import LeanSquared.KernelProof.Evaluator
import Lean.Util.InstantiateLevelParams

/-!
Checked iota reduction for the explicit-constructor branch of the compiled
reducer. A reference redex, a recognizer over expressions, and the machine's
recorded argument order are separate. The table and level substitution are
parameters shared by the model and its specification. This file proves
syntactic simulation. It does not certify the C++ memory implementation or
the typing of declarations supplied in the table.
-/

namespace Megacook.LeanSquared.KernelProof.Recursor
open Lean Evaluator

abbrev Instantiate := Expr → List Name → List Level → Expr

def leading (r : RecursorVal) : Nat := r.numParams + r.numMotives + r.numMinors

/-- The matched rule must be the first one for this constructor. -/
inductive First (ctor : Name) : List RecursorRule → RecursorRule → Prop where
  | here (rule : RecursorRule) (tail : List RecursorRule) (matchesName : rule.ctor = ctor) :
      First ctor (rule :: tail) rule
  | skip {tail : List RecursorRule} {selected : RecursorRule} (rule : RecursorRule)
      (diff : rule.ctor ≠ ctor) (later : First ctor tail selected) :
      First ctor (rule :: tail) selected

def choose (ctor : Name) : List RecursorRule → Option RecursorRule
  | [] => none
  | rule :: tail => if sameName rule.ctor ctor then some rule else choose ctor tail

theorem sameName_self (n : Name) : sameName n n = true := by
  induction n with
  | anonymous => rfl
  | str p a ih => rw [sameName, ite_eq_left rfl, ih]
  | num p a ih => rw [sameName, ite_eq_left rfl, ih]

theorem choose_exact (ctor : Name) (rules : List RecursorRule) (q : RecursorRule) :
    choose ctor rules = some q ↔ First ctor rules q := by
  constructor
  · induction rules with
    | nil => intro h; contradiction
    | cons r rs ih =>
      rw [choose]
      split
      · rename_i eq
        intro result
        cases result
        exact .here _ _ (sameName_sound _ _ eq)
      · rename_i diff
        intro result
        exact .skip r (fun eq => diff (eq ▸ sameName_self _)) (ih result)
  · intro found
    induction found with
    | here r rs eq =>
      rw [choose, eq, ite_eq_left (sameName_self _)]
    | skip r diff _ ih =>
      rw [choose, ite_eq_right (fun eq => diff (sameName_sound _ _ eq))]
      exact ih

/-- A reference iota rule. This description has no stack offsets, slicing,
padding, hash checks, or callbacks. Extra arguments are outside the redex. -/
inductive Iota (db : Decls) (inst : Instantiate) : Expr → Expr → Prop where
  | fire (fn ctor : Name) (us vs : List Level) (r : RecursorVal) (d : ConstructorVal)
      (rule : RecursorRule) (pre indices params fields : List Expr)
      (recInfo : db fn = some (.recInfo r)) (recSafe : r.isUnsafe = false)
      (recLevels : us.length = r.levelParams.length)
      (ctorInfo : db ctor = some (.ctorInfo d)) (ctorSafe : d.isUnsafe = false)
      (ctorLevels : vs.length = d.levelParams.length)
      (matching : First ctor r.rules rule)
      (before : pre.length = leading r) (indexCount : indices.length = r.numIndices)
      (paramCount : params.length = d.numParams) (fieldCount : fields.length = d.numFields)
      (ruleCount : d.numFields = rule.nfields) :
      Iota db inst
        (.app (apps (apps (.const fn us) pre) indices)
              (apps (apps (.const ctor vs) params) fields))
        (apps (apps (inst rule.rhs r.levelParams us) pre) fields)

/-- Context closure includes argument reduction because the recursor must
force a major premise in argument position. This relation is directional. -/
inductive Red (db : Decls) (inst : Instantiate) : Expr → Expr → Prop where
  | refl (e : Expr) : Red db inst e e
  | trans {x y z : Expr} (left : Red db inst x y) (right : Red db inst y z) : Red db inst x z
  | app {f g : Expr} (step : Red db inst f g) (arg : Expr) :
      Red db inst (.app f arg) (.app g arg)
  | arg (f : Expr) {x y : Expr} (step : Red db inst x y) :
      Red db inst (.app f x) (.app f y)
  | proj (n : Name) (i : Nat) {x y : Expr} (step : Red db inst x y) :
      Red db inst (.proj n i x) (.proj n i y)
  | beta (n : Name) (t body : Expr) (bi : BinderInfo) (arg : Expr) :
      Red db inst (.app (.lam n t body bi) arg) (Evaluator.instantiate body arg)
  | zeta (n : Name) (t value body : Expr) (nd : Bool) :
      Red db inst (.letE n t value body nd) (Evaluator.instantiate body value)
  | decl {x y : Expr} (step : DeclRule db x y) : Red db inst x y
  | natZero : Red db inst (.lit (.natVal 0)) (.const ``Nat.zero [])
  | natSucc (n : Nat) :
      Red db inst (.lit (.natVal (n + 1))) (.app (.const ``Nat.succ []) (.lit (.natVal n)))
  | iota {x y : Expr} (step : Iota db inst x y) : Red db inst x y

variable {db : Decls} {inst : Instantiate} {e result : Expr}

theorem Red.trailing {x y : Expr} (step : Red db inst x y) (more : List Expr) :
    Red db inst (apps x more) (apps y more) := by
  induction more generalizing x y with
  | nil => exact step
  | cons a rest ih => exact ih (step.app a)

theorem Red.of_reduction (path : Reduction (Red db inst) e result) :
    Red db inst e result := by
  induction path with
  | refl => exact .refl _
  | beta => exact .beta _ _ _ _ _
  | zeta => exact .zeta _ _ _ _ _
  | app _ a ih => exact ih.app a
  | proj n i _ ih => exact ih.proj n i
  | rule r => exact r
  | trans _ _ left right => exact .trans left right

theorem Red.of_declaration (path : Reduction (DeclRule db) e result) :
    Red db inst e result := by
  induction path with
  | refl => exact .refl _
  | beta => exact .beta _ _ _ _ _
  | zeta => exact .zeta _ _ _ _ _
  | app _ a ih => exact ih.app a
  | proj n i _ ih => exact ih.proj n i
  | rule r => exact .decl r
  | trans _ _ left right => exact .trans left right

theorem apps_append (e : Expr) (xs ys : List Expr) :
    apps e (xs ++ ys) = apps (apps e xs) ys := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih => exact ih (.app e x)

/-- Split exactly n arguments. A short list is a failure, never a padded
or truncated application. -/
def cut {α : Type} : Nat → List α → Option (List α × List α)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    match cut n xs with
    | some (front, rest) => some (x :: front, rest)
    | none => none

theorem cut_exact {α : Type} {n : Nat} {xs front rest : List α}
    (h : cut n xs = some (front, rest)) :
    front.length = n ∧ xs = front ++ rest := by
  induction n generalizing xs front with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [cut] at h
      split at h
      · rename_i f t hit
        cases h
        obtain ⟨len, eq⟩ := ih hit
        exact ⟨congrArg Nat.succ len, congrArg (List.cons x) eq⟩
      · contradiction

theorem cut_append {α : Type} (xs ys : List α) :
    cut xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons, List.cons_append, cut, ih]

structure Call where
  pre : List Expr
  indices : List Expr
  major : Expr
  trailing : List Expr

def parseCall (r : RecursorVal) (args : List Expr) : Option Call :=
  match cut (leading r) args with
  | none => none
  | some (pre, rest) =>
    match cut r.numIndices rest with
    | some (indices, major :: trailing) => some ⟨pre, indices, major, trailing⟩
    | some (_, []) => none
    | none => none

theorem parse_exact {r : RecursorVal} {args : List Expr} {call : Call}
    (parsed : parseCall r args = some call) :
    call.pre.length = leading r ∧ call.indices.length = r.numIndices ∧
    args = call.pre ++ (call.indices ++ call.major :: call.trailing) := by
  unfold parseCall at parsed
  split at parsed
  · contradiction
  · rename_i pre rest start
    split at parsed
    · rename_i indices major trailing middle
      cases parsed
      obtain ⟨p, first⟩ := cut_exact start
      obtain ⟨i, second⟩ := cut_exact middle
      exact ⟨p, i, first.trans (congrArg (List.append pre) second)⟩
    all_goals contradiction

/-- One literal view, as in nat_lit_to_constructor. The predecessor stays
a literal, so even a large natural requires just one new application. -/
def literalView : Expr → Expr
  | .lit (.natVal 0) => .const ``Nat.zero []
  | .lit (.natVal (k + 1)) => .app (.const ``Nat.succ []) (.lit (.natVal k))
  | .lit (.strVal s) => .lit (.strVal s)
  | .const n us => .const n us
  | .app f a => .app f a
  | .bvar i => .bvar i
  | .lam n t b bi => .lam n t b bi
  | .forallE n t b bi => .forallE n t b bi
  | .letE n t v b nd => .letE n t v b nd
  | .sort u => .sort u
  | .mvar x => .mvar x
  | .fvar x => .fvar x
  | .proj n i x => .proj n i x
  | .mdata d x => .mdata d x

theorem literal_sound (x : Expr) : Red db inst x (literalView x) := by
  cases x <;> try exact .refl _
  case lit v =>
    cases v with
    | strVal _ => exact .refl _
    | natVal k =>
      cases k with
      | zero => exact .natZero
      | succ n => exact .natSucc n

structure Major where
  ctor : Name
  levels : List Level
  info : ConstructorVal
  params : List Expr
  fields : List Expr

def asCtor : Option ConstantInfo → Option ConstructorVal
  | some (.ctorInfo d) => some d
  | some (.defnInfo _) => none
  | some (.thmInfo _) => none
  | some (.axiomInfo _) => none
  | some (.opaqueInfo _) => none
  | some (.quotInfo _) => none
  | some (.inductInfo _) => none
  | some (.recInfo _) => none
  | none => none

def asRec : Option ConstantInfo → Option RecursorVal
  | some (.recInfo d) => some d
  | some (.defnInfo _) => none
  | some (.thmInfo _) => none
  | some (.axiomInfo _) => none
  | some (.opaqueInfo _) => none
  | some (.quotInfo _) => none
  | some (.inductInfo _) => none
  | some (.ctorInfo _) => none
  | none => none

theorem asCtor_exact {info : Option ConstantInfo} {d : ConstructorVal}
    (found : asCtor info = some d) : info = some (.ctorInfo d) := by
  cases info with
  | none => contradiction
  | some entry => cases entry <;> cases found <;> rfl

theorem asRec_exact {info : Option ConstantInfo} {r : RecursorVal}
    (found : asRec info = some r) : info = some (.recInfo r) := by
  cases info with
  | none => contradiction
  | some entry => cases entry <;> cases found <;> rfl

/-- Reconstruct the constructor validation normally supplied by constructing
a Value in need.h. Names are compared structurally, including numeric parts. -/
def unpack (db : Decls) (obj : Expr) : Option Major :=
  match expose obj [] with
  | none => none
  | some (ctor, vs, args) =>
    match asCtor (db ctor) with
    | none => none
    | some d =>
      match cut d.numParams args with
      | none => none
      | some (params, fields) =>
        if d.isUnsafe = false ∧ vs.length = d.levelParams.length ∧
           sameName d.name ctor = true ∧ fields.length = d.numFields ∧ args.length ≤ 128 then
          some ⟨ctor, vs, d, params, fields⟩
        else none

structure Exposed (db : Decls) (obj : Expr) (m : Major) : Prop where
  found : db m.ctor = some (.ctorInfo m.info)
  safe : m.info.isUnsafe = false
  levels : m.levels.length = m.info.levelParams.length
  named : m.info.name = m.ctor
  paramCount : m.params.length = m.info.numParams
  fieldCount : m.fields.length = m.info.numFields
  original : obj = apps (apps (.const m.ctor m.levels) m.params) m.fields

theorem unpack_exact {obj : Expr} {m : Major} (ok : unpack db obj = some m) :
    Exposed db obj m := by
  unfold unpack at ok
  split at ok
  · contradiction
  · rename_i ctor vs args visible
    split at ok
    · contradiction
    · rename_i d loaded
      split at ok
      · contradiction
      · rename_i params fields splitArgs
        split at ok
        · rename_i valid
          cases ok
          obtain ⟨safe, levels, named, count, _⟩ := valid
          obtain ⟨size, eq⟩ := cut_exact splitArgs
          have origin : obj = apps (.const ctor vs) args := expose_exact obj [] visible
          rw [eq, apps_append] at origin
          exact ⟨asCtor_exact loaded, safe, levels, sameName_sound _ _ named, size, count, origin⟩
        · contradiction

/-- The target capacity is equivalent to leaving the trailing arguments
in place in a 128-slot array and fitting the new prefix before them. -/
def fire (db : Decls) (inst : Instantiate) (us : List Level) (r : RecursorVal)
    (call : Call) (forced : Expr) : Option Expr :=
  match unpack db (literalView forced) with
  | none => none
  | some m =>
    match choose m.info.name r.rules with
    | none => none
    | some q =>
      let rhs := inst q.rhs r.levelParams us
      if m.info.numFields = q.nfields ∧
         leading r + m.info.numFields + call.trailing.length ≤ 128 ∧ width rhs = 0 then
        some (apps rhs (call.pre ++ (m.fields ++ call.trailing)))
      else none

/-- The original major may need computation. Only that argument changes
before the single iota step. Contextual closure places the same untouched
suffix on both sides of the reduction. -/
theorem fire_sound {fn : Name} {us : List Level} {r : RecursorVal} {args : List Expr}
    {call : Call} {forced : Expr}
    (found : db fn = some (.recInfo r)) (safe : r.isUnsafe = false)
    (levels : us.length = r.levelParams.length)
    (parsed : parseCall r args = some call)
    (demand : Red db inst call.major forced)
    (ok : fire db inst us r call forced = some result) :
    Red db inst (apps (.const fn us) args) result := by
  obtain ⟨pre, indices, order⟩ := parse_exact parsed
  unfold fire at ok
  split at ok
  · contradiction
  · rename_i m unwrapped
    have major := unpack_exact unwrapped
    split at ok
    · contradiction
    · rename_i q selected
      dsimp only at ok
      split at ok
      · rename_i checked
        cases ok
        rw [major.named] at selected
        have rule := (choose_exact _ _ _).mp selected
        have head := Iota.fire (db := db) (inst := inst) fn m.ctor us m.levels r m.info
          q call.pre call.indices m.params m.fields found safe levels major.found
          major.safe major.levels rule pre indices major.paramCount major.fieldCount checked.1
        have computed := demand.trans (literal_sound forced)
        rw [major.original] at computed
        have step := Red.arg (apps (apps (.const fn us) call.pre) call.indices) computed
        rw [order, apps_append, apps_append, apps, apps_append, apps_append]
        exact (step.trans (.iota head)).trailing call.trailing
      · contradiction

def tryRec (db : Decls) (inst : Instantiate) (force : Extension) (e : Expr) : Option Expr :=
  match expose e [] with
  | none => none
  | some (fn, us, args) =>
    match asRec (db fn) with
    | none => none
    | some r =>
      if r.isUnsafe = false ∧ us.length = r.levelParams.length ∧
         sameName r.name fn = true ∧ args.length ≤ 128 then
        match parseCall r args with
        | none => none
        | some call =>
          match force call.major with
          | none => none
          | some value => fire db inst us r call value
      else none

theorem tryRec_safe {force : Extension} (demand : Safe (Red db inst) force) :
    Safe (Red db inst) (tryRec db inst force) := by
  intro original out hit
  unfold tryRec at hit
  split at hit
  · contradiction
  · rename_i fn us args visible
    split at hit
    · contradiction
    · rename_i r loaded
      split at hit
      · rename_i guarded
        split at hit
        · contradiction
        · rename_i call parsed
          split at hit
          · contradiction
          · rename_i forced reduced
            have spineEq : original = apps (.const fn us) args := expose_exact original [] visible
            rw [spineEq]
            exact fire_sound (asRec_exact loaded) guarded.1 guarded.2.1 parsed
              (demand _ _ reduced) hit
      · contradiction

/-! ### Executable extension

Use a bounded, strictly shallower evaluator to expose a major premise.
Re-evaluating its readback makes the proof independent of sharing across
the boundary. The native call instead uses the live thunk and memo table.
-/

def demandWith (ext : Extension) (fuel : Nat) (e : Expr) : Option Expr :=
  (Evaluator.run ext fuel e).map Value.decode

theorem demand_safe {ext : Extension} (fuel : Nat)
    (safe : Safe (Red db inst) ext) : Safe (Red db inst) (demandWith ext fuel) := by
  intro e out hit
  unfold demandWith at hit
  cases done : Evaluator.run ext fuel e with
  | none => rw [done] at hit; contradiction
  | some v =>
    rw [done] at hit
    have resultEq : v.decode = out := Option.some.inj hit
    rw [← resultEq]
    exact Red.of_reduction (Evaluator.run_sound safe done)

def extension (db : Decls) (inst : Instantiate) : Nat → Extension
  | 0 => declarationStep db
  | k + 1 => fun e =>
    match declarationStep db e with
    | some out => some out
    | none => tryRec db inst (demandWith (extension db inst k) (k + 1)) e

theorem extension_safe (db : Decls) (inst : Instantiate) (depth : Nat) :
    Safe (Red db inst) (extension db inst depth) := by
  induction depth with
  | zero => exact fun e r fired => Red.of_declaration (declaration_safe db e r fired)
  | succ k ih =>
    intro e r fired
    rw [extension] at fired
    dsimp only at fired
    split at fired
    · rename_i out found
      cases fired
      exact Red.of_declaration (declaration_safe db _ _ found)
    · exact tryRec_safe (demand_safe _ ih) e r fired

/-- Underlying machine derivation, retaining the function-position contexts
used by the general evaluator. It has no external safety premise. -/
theorem run_reduction {depth fuel : Nat} {v : Value}
    (ok : Evaluator.run (extension db inst depth) fuel e = some v) :
    Reduction (Red db inst) e v.decode :=
  Evaluator.run_sound (extension_safe db inst depth) ok

theorem run_sound {depth fuel : Nat} {v : Value}
    (ok : Evaluator.run (extension db inst depth) fuel e = some v) :
    Red db inst e v.decode := Red.of_reduction (run_reduction ok)

theorem head_sound {depth fuel : Nat} {v : Value}
    (ok : Evaluator.run (extension db inst depth) fuel e = some v)
    (empty : v.fields = []) : Red db inst e v.head :=
  Red.of_reduction (Evaluator.run_head_sound (extension_safe db inst depth) ok empty)

/-- Concrete universe substitution uses Lean's expression utility. Its
implementation is shared by both sides. This does not identify the utility
with the C++ kernel's instantiate_lparams implementation. -/
theorem lean_extension_safe (db : Decls) (depth : Nat) :
    Safe (Red db Expr.instantiateLevelParams)
      (extension db Expr.instantiateLevelParams depth) :=
  extension_safe db _ depth

/-! ### Success in the other direction

For an explicit well-shaped redex meeting the machine limits, exhibit the
exact instruction result. This rules out an implementation that declines
every input yet vacuously satisfies a one-way implication.
-/

theorem expose_apps (head : Expr) (xs extra : List Expr) :
    expose (apps head xs) extra = expose head (xs ++ extra) := by
  induction xs generalizing head with
  | nil => rfl
  | cons x xs ih => exact ih (.app head x)

theorem literal_apps (head : Expr) (args : List Expr) (stable : literalView head = head) :
    literalView (apps head args) = apps head args := by
  induction args generalizing head with
  | nil => exact stable
  | cons x xs ih => exact ih (.app head x) rfl

private theorem append_empty {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem unpack_constructor (ctor : Name) (vs : List Level) (d : ConstructorVal)
    (params fields : List Expr)
    (known : db ctor = some (.ctorInfo d)) (safe : d.isUnsafe = false)
    (levels : vs.length = d.levelParams.length) (name : d.name = ctor)
    (p : params.length = d.numParams) (f : fields.length = d.numFields)
    (fits : (params ++ fields).length ≤ 128) :
    unpack db (apps (.const ctor vs) (params ++ fields)) =
      some ⟨ctor, vs, d, params, fields⟩ := by
  unfold unpack
  rw [expose_apps, append_empty, expose]
  dsimp only
  rw [known, asCtor]
  dsimp only
  rw [← p, cut_append]
  dsimp only
  rw [ite_eq_left ⟨safe, levels, name ▸ sameName_self _, f, fits⟩]

theorem parse_complete (r : RecursorVal) (call : Call)
    (pre : call.pre.length = leading r) (indices : call.indices.length = r.numIndices) :
    parseCall r (call.pre ++ (call.indices ++ call.major :: call.trailing)) = some call := by
  unfold parseCall
  rw [← pre, cut_append]
  dsimp only
  rw [← indices, cut_append]

theorem fire_complete (call : Call) (r : RecursorVal) (us : List Level)
    (ctor : Name) (vs : List Level) (d : ConstructorVal) (q : RecursorRule)
    (params fields : List Expr)
    (known : db ctor = some (.ctorInfo d)) (safe : d.isUnsafe = false)
    (levels : vs.length = d.levelParams.length) (name : d.name = ctor)
    (p : params.length = d.numParams) (f : fields.length = d.numFields)
    (fits : (params ++ fields).length ≤ 128)
    (first : First ctor r.rules q) (ruleSize : d.numFields = q.nfields)
    (capacity : leading r + d.numFields + call.trailing.length ≤ 128)
    (closed : width (inst q.rhs r.levelParams us) = 0) :
    fire db inst us r call (apps (.const ctor vs) (params ++ fields)) =
      some (apps (inst q.rhs r.levelParams us) (call.pre ++ (fields ++ call.trailing))) := by
  unfold fire
  rw [literal_apps _ _ rfl, unpack_constructor _ _ _ _ _ known safe levels name p f fits]
  dsimp only
  rw [name, (choose_exact _ _ _).mpr first]
  dsimp only
  rw [ite_eq_left ⟨ruleSize, capacity, closed⟩]

/-! ### Projection and actual suspended fields -/

private theorem length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, List.length_cons, List.length_cons, Nat.succ_add, ih]

private theorem field_offset (params fields : List Expr) (i : Nat) :
    fieldAt (params ++ fields) (params.length + i) = fieldAt fields i := by
  induction params with
  | nil => rw [List.length_nil, Nat.zero_add]; rfl
  | cons x xs ih => rw [List.length_cons, Nat.succ_add]; exact ih

/-- Select the same address as fields[ctor.numParams + index]. -/
def projectSlot (db : Decls) (s : Name) (i : Nat) (obj : Expr) : Option Expr :=
  match unpack db obj with
  | none => none
  | some m =>
    if sameName m.info.induct s ∧ i < m.info.numFields then
      fieldAt (m.params ++ m.fields) (m.info.numParams + i)
    else none

/-- For a constructor accepted by the object validator, direct offset
selection agrees with dropping all parameters first, including failure on
a mismatched structure name or out-of-range field. -/
theorem projection_exact {obj : Expr} {m : Major} (loaded : unpack db obj = some m)
    (s : Name) (i : Nat) :
    projectSlot db s i obj = Evaluator.project db s i obj := by
  have valid := unpack_exact loaded
  unfold projectSlot Evaluator.project
  rw [loaded]
  dsimp only
  rw [valid.original, ← apps_append, expose_apps, append_empty, expose]
  dsimp only
  rw [valid.found]
  dsimp only
  have size : (m.params ++ m.fields).length = m.info.numParams + m.info.numFields :=
    by rw [length_append, valid.paramCount, valid.fieldCount]
  split
  · rename_i allowed
    rw [ite_eq_left ⟨valid.safe, valid.levels, allowed.1, size, allowed.2⟩,
      ← valid.paramCount, List.drop_left, field_offset]
  · rename_i blocked
    exact (ite_eq_right (fun h => blocked ⟨h.2.2.1, h.2.2.2.2⟩)).symm

theorem projectSlot_safe {obj field : Expr} {s : Name} {i : Nat}
    (hit : projectSlot db s i obj = some field) : DeclRule db (.proj s i obj) field := by
  cases h : unpack db obj with
  | none => rw [projectSlot, h] at hit; contradiction
  | some m =>
    rw [projection_exact h] at hit
    exact project_sound hit

theorem Red.stack {a b : Expr} (h : Red db inst a b) (args : List Evaluator.Thunk) :
    Red db inst (spine a args) (spine b args) := by
  induction args generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (h.app x.decode)

/-- Forcing the target then resuming a suspended field preserves *every*
pending argument. The field itself need not be a value. -/
theorem projection_resume {s : Name} {i : Nat} {obj : Expr} {value : Value}
    {field : Evaluator.Thunk} (pending : List Evaluator.Thunk)
    (demand : Red db inst obj value.decode)
    (hit : projectSlot db s i value.decode = some field.decode) :
    Red db inst (spine (.proj s i obj) pending) (spine field.decode pending) :=
  ((Red.proj s i demand).trans (.decl (projectSlot_safe hit))).stack pending

/-- Readback of the evaluator stack in application order. -/
theorem read_spine (head : Expr) (args : List Evaluator.Thunk) :
    spine head args = apps head (args.map Evaluator.Thunk.decode) := by
  induction args generalizing head with
  | nil => rfl
  | cons t ts ih => exact ih (.app head t.decode)

private theorem map_append {α β : Type} (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (f x)) ih

private theorem map_length {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

def readSlot : List Evaluator.Thunk → Nat → Option Evaluator.Thunk
  | [], _ => none
  | t :: _, 0 => some t
  | _ :: ts, i + 1 => readSlot ts i

theorem field_of_thunk (xs : List Evaluator.Thunk) (i : Nat) (t : Evaluator.Thunk)
    (stored : readSlot xs i = some t) :
    fieldAt (xs.map Evaluator.Thunk.decode) i = some t.decode := by
  induction xs generalizing i with
  | nil => cases i <;> contradiction
  | cons x xs ih =>
    cases i with
    | zero => cases stored; rfl
    | succ i => exact ih i stored

/-- The projection proof can start from an actual thunk slot. Constructor
formation guarantees its arity and metadata at the native call site. -/
theorem projection_from_slot {obj : Expr} {ctor : Name} {vs : List Level}
    {d : ConstructorVal} {args pending : List Evaluator.Thunk} {i : Nat}
    {field : Evaluator.Thunk}
    (demand : Red db inst obj (spine (.const ctor vs) args))
    (found : db ctor = some (.ctorInfo d)) (safe : d.isUnsafe = false)
    (levels : vs.length = d.levelParams.length)
    (arity : args.length = d.numParams + d.numFields) (bound : i < d.numFields)
    (stored : readSlot args (d.numParams + i) = some field) :
    Red db inst (spine (.proj d.induct i obj) pending) (spine field.decode pending) := by
  rw [read_spine] at demand
  have rule := DeclRule.field d.induct ctor i vs _ d _ found safe levels rfl
    ((map_length _ _).trans arity) bound (field_of_thunk _ _ _ stored)
  exact ((Red.proj d.induct i demand).trans (.decl rule)).stack pending

/-- A direct bridge from suspended evaluator arguments through the existing
stack-shuffle function. The rule is selected by execution, not supplied as
an arbitrary member of the environment's rule list. -/
theorem recursor_from_slots {fn ctor : Name} {us vs : List Level}
    {r : RecursorVal} {d : ConstructorVal} {q : RecursorRule}
    (pre indices params fields trailing : List Evaluator.Thunk) (major : Evaluator.Thunk)
    (found : db fn = some (.recInfo r)) (safe : r.isUnsafe = false)
    (levels : us.length = r.levelParams.length)
    (loaded : db ctor = some (.ctorInfo d)) (ctorSafe : d.isUnsafe = false)
    (ctorLevels : vs.length = d.levelParams.length)
    (selected : choose ctor r.rules = some q)
    (before : pre.length = leading r) (indexCount : indices.length = r.numIndices)
    (paramCount : params.length = d.numParams) (fieldCount : fields.length = d.numFields)
    (ruleCount : d.numFields = q.nfields)
    (forced : Red db inst major.decode (spine (.const ctor vs) (params ++ fields))) :
    Red db inst (spine (.const fn us) (pre ++ (indices ++ major :: trailing)))
      (spine (inst q.rhs r.levelParams us)
        (recArgs r d (pre ++ (indices ++ major :: trailing)) (params ++ fields))) := by
  have rule := Iota.fire (db := db) (inst := inst) fn ctor us vs r d q
    (pre.map Evaluator.Thunk.decode) (indices.map Evaluator.Thunk.decode)
    (params.map Evaluator.Thunk.decode) (fields.map Evaluator.Thunk.decode)
    found safe levels loaded ctorSafe ctorLevels ((choose_exact _ _ _).mp selected)
    ((map_length _ _).trans before) ((map_length _ _).trans indexCount)
    ((map_length _ _).trans paramCount) ((map_length _ _).trans fieldCount) ruleCount
  rw [read_spine, map_append, apps_append] at forced
  rw [recursor_layout _ _ _ _ _ _ _ _ before indexCount paramCount]
  rw [read_spine, map_append, map_append, List.map_cons, apps_append, apps_append, apps]
  rw [read_spine, map_append, map_append, apps_append, apps_append]
  exact ((Red.arg _ forced).trans (.iota rule)).trailing _

/-! ### Pending array semantics

A buffer is read at natural-number slot offsets. The source of memmove is
the old snapshot, so the theorem includes overlap in either direction.
The major fields are a separate immutable source, as in the arena model.
-/

abbrev Buffer (α : Type) := Nat → α

def Holds {α : Type} (mem : Buffer α) : Nat → List α → Prop
  | _, [] => True
  | start, x :: xs => mem start = x ∧ Holds mem (start + 1) xs

variable {α : Type} {m n : Buffer α} {a b : Nat} {xs ys : List α}

theorem Holds.append (xs : List α) (ys : List α) (mem : Buffer α) (offset : Nat) :
    Holds mem offset (xs ++ ys) ↔
    Holds mem offset xs ∧ Holds mem (offset + xs.length) ys := by
  induction xs generalizing offset with
  | nil => exact ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  | cons x xs ih =>
    have shift : offset + (x :: xs).length = offset + 1 + xs.length := by
      rw [List.length_cons, Nat.add_succ, Nat.add_comm (offset + 1), Nat.add_succ, Nat.add_comm]
    rw [shift]
    constructor
    · intro h
      have parts := (ih (offset + 1)).mp h.2
      exact ⟨⟨h.1, parts.1⟩, parts.2⟩
    · intro h
      exact ⟨h.1.1, (ih (offset + 1)).mpr ⟨h.1.2, h.2⟩⟩

theorem Holds.transfer (h : Holds m a xs)
    (same : ∀ i, i < xs.length → n (b + i) = m (a + i)) : Holds n b xs := by
  induction xs generalizing a b with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨(same 0 (Nat.succ_pos _)).trans h.1, ih h.2 ?_⟩
    intro i inside
    have step := same (i + 1) (Nat.succ_lt_succ inside)
    rw [Nat.add_assoc b, Nat.add_assoc a, Nat.add_comm 1]
    exact step

private theorem add_cancel (i j : Nat) : i + j - i = j := by
  induction i with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ i ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

private theorem restore_sub {i j : Nat} (h : j ≤ i) : i - j + j = i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

private theorem fits_before {base count stop : Nat} (h : base + count ≤ stop) :
    base ≤ stop - count := by
  induction count generalizing stop with
  | zero => exact h
  | succ count ih =>
    cases stop with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

def copyBlock (out src : Buffer α) (dst fromSlot count : Nat) : Buffer α := fun j =>
  if j < dst then out j
  else if j < dst + count then src (fromSlot + (j - dst))
  else out j

theorem copy_exact (out : Buffer α) (dst : Nat) (valid : Holds m a xs) :
    Holds (copyBlock out m dst a xs.length) dst xs := by
  apply valid.transfer
  intro i hi
  unfold copyBlock
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right dst i)),
      ite_eq_left (Nat.add_lt_add_left hi dst), add_cancel]

/-- Pointers count slots, not bytes. rest points just past the major.
Subtract the number of fields, then the number of retained arguments. -/
def start (rest numFields numPre : Nat) := rest - numFields - numPre

theorem start_exact {rest numFields numPre : Nat} (h : numPre + numFields ≤ rest) :
    start rest numFields numPre + numPre + numFields = rest := by
  unfold start
  rw [restore_sub (fits_before h)]
  exact restore_sub (Nat.le_trans (Nat.le_add_left _ _) h)

def splice (pending major : Buffer α) (first rest numPre numParams numFields : Nat) : Buffer α :=
  let dst := start rest numFields numPre
  let moved := copyBlock pending pending dst first numPre
  copyBlock moved major (dst + numPre) numParams numFields

/-- Even if the destination overlaps the old prefix, copying its snapshot,
writing constructor fields, then reading the untouched suffix is equivalent
to concatenating the three reference lists. -/
theorem splice_exact {pending major : Buffer α} {first rest : Nat}
    {pre fields tail : List α} {paramCount : Nat}
    (before : Holds pending first pre)
    (payload : Holds major paramCount fields)
    (after : Holds pending rest tail)
    (space : pre.length + fields.length ≤ rest) :
    Holds (splice pending major first rest pre.length paramCount fields.length)
      (start rest fields.length pre.length) (pre ++ (fields ++ tail)) := by
  let dst := start rest fields.length pre.length
  have stop : dst + pre.length + fields.length = rest := start_exact space
  apply (Holds.append _ _ _ _).mpr
  constructor
  · apply (copy_exact pending dst before).transfer
    intro i hi
    exact ite_eq_left (Nat.add_lt_add_left hi dst)
  · apply (Holds.append _ _ _ _).mpr
    constructor
    · exact copy_exact _ _ payload
    · rw [stop]
      apply after.transfer
      intro i _
      have hi₂ : dst + pre.length + fields.length ≤ rest + i := by
        rw [stop]; exact Nat.le_add_right _ _
      have hi₁ : dst + pre.length ≤ rest + i :=
        Nat.le_trans (Nat.le_add_right _ _) hi₂
      have hi₀ : dst ≤ rest + i := Nat.le_trans (Nat.le_add_right _ _) hi₁
      unfold splice
      unfold copyBlock
      rw [ite_eq_right (Nat.not_lt_of_ge hi₁), ite_eq_right (Nat.not_lt_of_ge hi₂),
          ite_eq_right (Nat.not_lt_of_ge hi₀), ite_eq_right (Nat.not_lt_of_ge hi₁)]

/-- The full slot-level result. An input window ending at 128 becomes
another window ending at 128. Its readback is a reduction of the original
recursor application, including all arguments after the major. -/
theorem native_window {fn ctor : Name} {us vs : List Level}
    {r : RecursorVal} {d : ConstructorVal} {q : RecursorRule}
    (pre indices params fields trailing : List Evaluator.Thunk) (major : Evaluator.Thunk)
    (found : db fn = some (.recInfo r)) (safe : r.isUnsafe = false)
    (levels : us.length = r.levelParams.length)
    (loaded : db ctor = some (.ctorInfo d)) (ctorSafe : d.isUnsafe = false)
    (ctorLevels : vs.length = d.levelParams.length)
    (selected : choose ctor r.rules = some q)
    (before : pre.length = leading r) (indexCount : indices.length = r.numIndices)
    (paramCount : params.length = d.numParams) (fieldCount : fields.length = d.numFields)
    (ruleCount : d.numFields = q.nfields)
    (forced : Red db inst major.decode (spine (.const ctor vs) (params ++ fields)))
    (pending payload : Buffer Evaluator.Thunk) (first : Nat)
    (window : Holds pending first (pre ++ (indices ++ major :: trailing)))
    (object : Holds payload 0 (params ++ fields))
    (endsAt : first + r.getMajorIdx + 1 + trailing.length = 128)
    (space : leading r + d.numFields ≤ first + r.getMajorIdx + 1) :
    let rest := first + r.getMajorIdx + 1
    let dst := start rest d.numFields (leading r)
    let written := splice pending payload first rest (leading r) d.numParams d.numFields
    let output := recArgs r d (pre ++ (indices ++ major :: trailing)) (params ++ fields)
    Holds written dst output ∧ dst + output.length = 128 ∧
    Red db inst (spine (.const fn us) (pre ++ (indices ++ major :: trailing)))
      (spine (inst q.rhs r.levelParams us) output) := by
  refine ⟨?_, ?_, recursor_from_slots pre indices params fields trailing major found safe
    levels loaded ctorSafe ctorLevels selected before indexCount paramCount fieldCount
    ruleCount forced⟩
  · obtain ⟨front, middle⟩ := (Holds.append _ _ _ _).mp window
    have tail := ((Holds.append _ _ _ _).mp middle).2.2
    have data := ((Holds.append _ _ _ _).mp object).2
    rw [Nat.zero_add] at data
    have offset : first + pre.length + indices.length + 1 = first + r.getMajorIdx + 1 := by
      rw [before, indexCount, Nat.add_assoc first]
      rfl
    rw [offset] at tail
    rw [← before, ← fieldCount] at space
    have placed := splice_exact front data tail space
    rw [before, paramCount, fieldCount] at placed
    rw [recursor_layout _ _ _ _ _ _ _ _ before indexCount paramCount]
    exact placed
  · rw [recursor_layout _ _ _ _ _ _ _ _ before indexCount paramCount, length_append,
        length_append, before, fieldCount, ← Nat.add_assoc, ← Nat.add_assoc,
        start_exact space]
    exact endsAt

/-! ### Correspondence with the stock recursor helpers -/

/-- Entry construction instantiates every RHS in advance. Stock reduction
first chooses a rule and instantiates just the selected RHS. -/
def prepare (inst : Instantiate) (params : List Name) (us : List Level) (q : RecursorRule) :
    RecursorRule := {q with rhs := inst q.rhs params us}

theorem preinstantiate_exact (inst : Instantiate) (params : List Name) (us : List Level)
    (ctor : Name) (rules : List RecursorRule) :
    choose ctor (rules.map (prepare inst params us)) =
      (choose ctor rules).map (prepare inst params us) := by
  induction rules with
  | nil => rfl
  | cons q tail ih =>
    simp only [List.map_cons, choose]
    change (if sameName q.ctor ctor then some (prepare inst params us q)
            else choose ctor (tail.map (prepare inst params us))) = _
    split
    · rfl
    · exact ih

private theorem sub_tail (a b : Nat) : a + b - b = a := by
  rw [Nat.add_comm]
  exact add_cancel b a

/-- Stock takes the last rule.nfields constructor arguments. The compiled
path skips the constructor parameter count. Matching field counts suffice
even when the recursor has a different number of parameters. -/
theorem stock_fields_exact {d : ConstructorVal} {rule : RecursorRule}
    (params fields : List α)
    (p : params.length = d.numParams) (f : fields.length = d.numFields)
    (matched : d.numFields = rule.nfields) :
    (params ++ fields).drop ((params ++ fields).length - rule.nfields) =
      (params ++ fields).drop d.numParams := by
  rw [length_append, ← matched, ← f, sub_tail, p]

private theorem le_cancel_right {x y : Nat} (z : Nat) (ok : x + z ≤ y + z) : x ≤ y := by
  induction z with
  | zero => exact ok
  | succ z ih => exact ih (Nat.le_of_succ_le_succ ok)

/-- Link the expression recognizer's output-length guard to the native
pointer check prior to subtracting the new prefix and fields from rest. -/
theorem capacity_exact {rest tail front fields : Nat} (atEnd : rest + tail = 128) :
    front + fields + tail ≤ 128 ↔ front + fields ≤ rest := by
  rw [← atEnd]
  exact ⟨le_cancel_right tail, fun h => Nat.add_le_add_right h tail⟩

/-- A native-style successful result with actual bounded major evaluation.
The only major premise hypothesis is a concrete run yielding a constructor.
No semantic oracle for force, rule selection or stack mutation is needed. -/
theorem window_from_evaluation {fn ctor : Name} {us vs : List Level}
    {r : RecursorVal} {d : ConstructorVal} {q : RecursorRule} {depth fuel : Nat}
    (pre indices params fields trailing : List Evaluator.Thunk) (major : Evaluator.Thunk)
    (found : db fn = some (.recInfo r)) (safe : r.isUnsafe = false)
    (levels : us.length = r.levelParams.length)
    (loaded : db ctor = some (.ctorInfo d)) (ctorSafe : d.isUnsafe = false)
    (ctorLevels : vs.length = d.levelParams.length)
    (selected : choose ctor r.rules = some q)
    (before : pre.length = leading r) (indexCount : indices.length = r.numIndices)
    (paramCount : params.length = d.numParams) (fieldCount : fields.length = d.numFields)
    (ruleCount : d.numFields = q.nfields)
    (computed : Evaluator.run (extension db inst depth) fuel major.decode =
      some ⟨.const ctor vs, params ++ fields⟩)
    (pending payload : Buffer Evaluator.Thunk) (first : Nat)
    (window : Holds pending first (pre ++ (indices ++ major :: trailing)))
    (object : Holds payload 0 (params ++ fields))
    (endsAt : first + r.getMajorIdx + 1 + trailing.length = 128)
    (fits : leading r + d.numFields + trailing.length ≤ 128) :
    let rest := first + r.getMajorIdx + 1
    let dst := start rest d.numFields (leading r)
    let written := splice pending payload first rest (leading r) d.numParams d.numFields
    let output := recArgs r d (pre ++ (indices ++ major :: trailing)) (params ++ fields)
    Holds written dst output ∧ dst + output.length = 128 ∧
    Red db inst (spine (.const fn us) (pre ++ (indices ++ major :: trailing)))
      (spine (inst q.rhs r.levelParams us) output) :=
  native_window pre indices params fields trailing major found safe levels loaded
    ctorSafe ctorLevels selected before indexCount paramCount fieldCount ruleCount
    (run_sound computed) pending payload first window object endsAt ((capacity_exact endsAt).mp fits)

end Megacook.LeanSquared.KernelProof.Recursor
