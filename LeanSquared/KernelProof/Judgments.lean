import Lean.Declaration

/-!
Checked theorem admission for the monomorphic propositional fragment.
Inputs are original Lean expressions, with de Bruijn indices for local proofs.
Propositions never depend on proof variables, so substitution in a codomain
is vacuous. The executable code rejects unsupported syntax.
-/
namespace Megacook.LeanSquared.KernelProof.Judgments
open Lean

abbrev Context := List Expr
abbrev Judgment := Context → Expr → Expr → Prop
abbrev Relation := Expr → Expr → Prop
abbrev Compare := Expr → Expr → Bool

def propSort : Expr := .sort .zero

/-- The old environment supplies safe, monomorphic proposition symbols and
    facts. The occupied test also covers names outside the fragment. -/
structure Signature where
  atom : Name → Bool
  fact : Name → Option Expr
  occupied : Name → Bool

inductive Formula where
  | top
  | bot
  | atom (name : Name)
  | arr (domain body : Formula)
  deriving DecidableEq, Repr

/-- Canonicalize only nondependent implication, the definition of Not,
    binder names and binder annotations. No proof variable can occur here. -/
def decode (g : Signature) : Expr → Option Formula
  | .const n [] =>
    if n = ``True then some .top
    else if n = ``False then some .bot
    else if g.atom n then some (.atom n) else none
  | .forallE _ d b _ =>
    match decode g d, decode g b with
    | some a, some c => some (.arr a c)
    | _, _ => none
  | .app (.const n []) d =>
    if n = ``Not then
      match decode g d with
      | some a => some (.arr a .bot)
      | none => none
    else none
  | _ => none

def Recognized (g : Signature) (e : Expr) : Prop := ∃ p, decode g e = some p

/-- Local rules. In particular application needs a typed argument in the
    domain and let needs a checked right-hand side. No inference function
    or final admission predicate occurs in these rules. -/
structure Rules (g : Signature) (J : Judgment) (R : Relation) : Prop where
  builtin : ∀ Γ n, n = ``True ∨ n = ``False ∨ g.atom n = true →
    J Γ (.const n []) propSort
  arrow : ∀ Γ n d b bi, J Γ d propSort → J (d :: Γ) b propSort →
    J Γ (.forallE n d b bi) propSort
  neg : ∀ Γ d, J Γ d propSort → J Γ (.app (.const ``Not []) d) propSort
  localVar : ∀ Γ i a, Γ[i]? = some a → Recognized g a → J Γ (.bvar i) a
  constant : ∀ Γ n a, g.fact n = some a → Recognized g a → J Γ (.const n []) a
  intro : ∀ Γ n d e bi b, J Γ d propSort → J (d :: Γ) e b → Recognized g b →
    J Γ (.lam n d e bi) (.forallE n d b bi)
  elim : ∀ Γ n d b bi f a, J Γ f (.forallE n d b bi) → J Γ a d →
    Recognized g b → J Γ (.app f a) b
  letRule : ∀ Γ n d v e nd b, J Γ d propSort → J Γ v d → J (d :: Γ) e b →
    Recognized g b → J Γ (.letE n d v e nd) b
  metadata : ∀ Γ m e b, J Γ e b → Recognized g b → J Γ (.mdata m e) b
  convert : ∀ Γ e a b, J Γ e a → J Γ b propSort → R a b → J Γ e b
/-- An inductive declarative derivation, retaining the original proof
    expression at every node. Its rules have no calls to infer or addTheorem. -/
inductive HasType (g : Signature) (R : Relation) : Context → Expr → Expr → Prop where
  | builtin : ∀ Γ n, n = ``True ∨ n = ``False ∨ g.atom n = true →
    HasType g R Γ (.const n []) propSort
  | arrow : ∀ Γ n d b bi, HasType g R Γ d propSort → HasType g R (d :: Γ) b propSort →
    HasType g R Γ (.forallE n d b bi) propSort
  | neg : ∀ Γ d, HasType g R Γ d propSort → HasType g R Γ (.app (.const ``Not []) d) propSort
  | localVar : ∀ Γ i a, Γ[i]? = some a → Recognized g a → HasType g R Γ (.bvar i) a
  | constant : ∀ Γ n a, g.fact n = some a → Recognized g a → HasType g R Γ (.const n []) a
  | intro : ∀ Γ n d e bi b, HasType g R Γ d propSort → HasType g R (d :: Γ) e b → Recognized g b →
    HasType g R Γ (.lam n d e bi) (.forallE n d b bi)
  | elim : ∀ Γ n d b bi f a, HasType g R Γ f (.forallE n d b bi) → HasType g R Γ a d →
    Recognized g b → HasType g R Γ (.app f a) b
  | letRule : ∀ Γ n d v e nd b, HasType g R Γ d propSort → HasType g R Γ v d → HasType g R (d :: Γ) e b →
    Recognized g b → HasType g R Γ (.letE n d v e nd) b
  | metadata : ∀ Γ m e b, HasType g R Γ e b → Recognized g b → HasType g R Γ (.mdata m e) b
  | convert : ∀ Γ e a b, HasType g R Γ e a → HasType g R Γ b propSort → R a b → HasType g R Γ e b

theorem derivation_rules (g : Signature) (R : Relation) : Rules g (HasType g R) R where
  builtin := HasType.builtin
  arrow := HasType.arrow
  neg := HasType.neg
  localVar := HasType.localVar
  constant := HasType.constant
  intro := HasType.intro
  elim := HasType.elim
  letRule := HasType.letRule
  metadata := HasType.metadata
  convert := HasType.convert

variable {g : Signature} {J : Judgment} {R : Relation} {cmp : Compare}

private theorem parts {n d b bi p}
    (ok : decode g (.forallE n d b bi) = some p) :
    ∃ x y, decode g d = some x ∧ decode g b = some y ∧ p = .arr x y := by
  simp only [decode] at ok
  split at ok
  · exact ⟨_, _, by assumption, by assumption, (Option.some.inj ok).symm⟩
  · contradiction

theorem proposition_checked (laws : Rules g J R) (Γ : Context) (e : Expr)
    (ok : Recognized g e) : J Γ e propSort := by
  obtain ⟨p, hp⟩ := ok
  induction e generalizing Γ p with
  | const n us =>
    cases us with
    | cons => contradiction
    | nil =>
      apply laws.builtin
      by_cases a : n = ``True
      · exact .inl a
      by_cases b : n = ``False
      · exact .inr (.inl b)
      simp only [decode, ite_eq_right a, ite_eq_right b] at hp
      split at hp
      · exact .inr (.inr (by assumption))
      · contradiction
  | forallE n d b bi hd hb =>
    obtain ⟨_, _, h1, h2, _⟩ := parts hp
    exact laws.arrow _ _ _ _ _ (hd _ _ h1) (hb _ _ h2)
  | app f d _ hd =>
    cases f <;> try contradiction
    case const n us _ =>
      cases us with
      | cons => contradiction
      | nil =>
        simp only [decode] at hp
        split at hp
        · rename_i h
          subst n
          split at hp
          · exact laws.neg _ _ (hd _ _ (by assumption))
          · contradiction
        · contradiction
  | _ => contradiction

def checkedType (g : Signature) (ty : Expr) : Option Expr :=
  if (decode g ty).isSome then some ty else none

/-- Checked mode only. A binding consumes one de Bruijn slot. Terms in the
    local stack are closed propositions. Body and type are checked in the
    pre-insertion environment throughout. -/
def infer (g : Signature) (cmp : Compare) (Γ : Context) : Expr → Option Expr
  | .bvar i => Γ[i]?.bind (checkedType g)
  | .const n [] => (g.fact n).bind (checkedType g)
  | .lam n d e bi =>
    if (decode g d).isSome then
      match infer g cmp (d :: Γ) e with
      | some b => some (.forallE n d b bi)
      | none => none
    else none
  | .app f a =>
    match infer g cmp Γ f, infer g cmp Γ a with
    | some (.forallE _ d b _), some actual => if cmp actual d then some b else none
    | _, _ => none
  | .letE _ d v e _ =>
    if (decode g d).isSome then
      match infer g cmp Γ v with
      | some actual => if cmp actual d then infer g cmp (d :: Γ) e else none
      | none => none
    else none
  | .mdata _ e => infer g cmp Γ e
  | _ => none

abbrev Positive (cmp : Compare) (R : Relation) : Prop :=
  ∀ a b, cmp a b = true → R a b

private theorem lookup_ok {slot : Option Expr} {a : Expr}
    (h : slot.bind (checkedType g) = some a) : slot = some a ∧ Recognized g a := by
  cases slot with
  | none => contradiction
  | some b =>
    change checkedType g b = some a at h
    unfold checkedType at h
    split at h
    · rename_i valid
      cases h
      exact ⟨rfl, Option.isSome_iff_exists.mp valid⟩
    · contradiction

theorem infer_sound (laws : Rules g J R) (pos : Positive cmp R)
    {Γ : Context} {e a : Expr} (success : infer g cmp Γ e = some a) :
    J Γ e a ∧ Recognized g a := by
  induction e generalizing Γ a with
  | bvar i =>
    have h := lookup_ok (g := g) (slot := Γ[i]?) success
    exact ⟨laws.localVar _ _ _ h.1 h.2, h.2⟩
  | const n us =>
    cases us with
    | cons => contradiction
    | nil =>
      have h := lookup_ok (g := g) (slot := g.fact n) success
      exact ⟨laws.constant _ _ _ h.1 h.2, h.2⟩
  | mdata m e ih =>
    have h := ih (Γ := Γ) (a := a) success
    exact ⟨laws.metadata _ _ _ _ h.1 h.2, h.2⟩
  | lam n d e bi _ ih =>
    simp only [infer] at success
    split at success
    · rename_i form
      split at success
      · rename_i b body
        cases success
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp form
        obtain ⟨typed, y, hy⟩ := ih body
        exact ⟨laws.intro _ _ _ _ _ _ (proposition_checked laws _ _ ⟨_, hx⟩)
          typed ⟨_, hy⟩, .intro (.arr x y) (by simp [decode, hx, hy])⟩
      · contradiction
    · contradiction
  | app f arg hf ha =>
    simp only [infer] at success
    split at success
    · rename_i n d b bi actual fOk aOk
      split at success
      · rename_i equal
        cases success
        obtain ⟨fn, _, pi⟩ := hf fOk
        obtain ⟨_, _, dOk, bOk, _⟩ := parts pi
        have argD := laws.convert _ _ _ _ (ha aOk).1
          (proposition_checked laws _ _ ⟨_, dOk⟩) (pos _ _ equal)
        exact ⟨laws.elim _ _ _ _ _ _ _ fn argD ⟨_, bOk⟩, ⟨_, bOk⟩⟩
      · contradiction
    · contradiction
  | letE n d v e nd _ hv he =>
    simp only [infer] at success
    split at success
    · rename_i form
      split at success
      · rename_i actual vOk
        split at success
        · rename_i equal
          have prop := proposition_checked laws Γ d (Option.isSome_iff_exists.mp form)
          have val := laws.convert _ _ _ _ (hv vOk).1 prop (pos _ _ equal)
          have body := he success
          exact ⟨laws.letRule _ _ _ _ _ _ _ prop val body.1 body.2, body.2⟩
        · contradiction
      · contradiction
    · contradiction
  | _ => contradiction


/-- Structural check for the fragment, independent of native metadata.
    A de Bruijn reference must have been opened by an enclosing binder. -/
def closedAt (depth : Nat) : Expr → Bool
  | .const _ [] => true
  | .bvar i => decide (i < depth)
  | .app f a => closedAt depth f && closedAt depth a
  | .lam _ d e _ | .forallE _ d e _ => closedAt depth d && closedAt (depth+1) e
  | .letE _ d v e _ => closedAt depth d && closedAt depth v && closedAt (depth+1) e
  | .mdata _ e => closedAt depth e
  | _ => false

def header (g : Signature) (v : TheoremVal) : Bool :=
  !g.occupied v.name && decide v.levelParams.Nodup && closedAt 0 v.type &&
    (decode g v.type).isSome

/-- The checked path in environment::add_theorem. Checking a header sees
    the original type. The proposition and final conversion tests use the
    shared type. Only the original theorem can be returned for insertion. -/
structure Operations where
  share : Expr → Expr
  checkHeader : TheoremVal → Bool
  isProp : Expr → Bool
  closed : Expr → Bool
  checkValue : Expr → List Name → Option Expr
  compare : Expr → Expr → Bool

-- BEGIN CLANG THEOREM
def projected (ops : Operations) (check : Bool) (v : TheoremVal) : Option TheoremVal :=
  if check then
    let value := ops.share v.value
    let type := ops.share v.type
    if ops.checkHeader v && ops.isProp type && ops.closed value then
      match ops.checkValue value v.levelParams with
      | some actual => if ops.compare actual type then some v else none
      | none => none
    else none
  else some v
-- END CLANG THEOREM

theorem projected_exact (ops : Operations) (v out : TheoremVal) :
    projected ops true v = some out ↔
      out = v ∧ ops.checkHeader v = true ∧ ops.isProp (ops.share v.type) = true ∧
      ops.closed (ops.share v.value) = true ∧
      ∃ actual, ops.checkValue (ops.share v.value) v.levelParams = some actual ∧
        ops.compare actual (ops.share v.type) = true := by
  cases h : ops.checkValue (ops.share v.value) v.levelParams with
  | none => simp [projected, h]
  | some actual =>
    by_cases eq : ops.compare actual (ops.share v.type) = true
    · simp [projected, h, eq, and_assoc]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨d.symm, a, b, c⟩, fun ⟨a, b, c, d⟩ => ⟨b, c, d, a.symm⟩⟩
    · simp [projected, h, eq]

/-- A concrete instantiation of the call sequence. Unused universe names
    are checked for duplicates. Every occurrence of a universe is excluded
    by the monomorphic syntax recognized by decode and infer. -/
def addTheorem (g : Signature) (cmp : Compare) (share : Expr → Expr) :=
  projected {
    share, checkHeader := header g, isProp := fun e => (decode g e).isSome,
    closed := closedAt 0, checkValue := fun e _ => infer g cmp [] e, compare := cmp
  }

/-- The comparison side condition ranges over positive local conversions,
    not over theorem admission. Sharing needs equality only on the two inputs. -/
theorem admission_sound (laws : Rules g J R) (pos : Positive cmp R)
    {share : Expr → Expr} {v out : TheoremVal}
    (sameValue : share v.value = v.value) (sameType : share v.type = v.type)
    (ok : addTheorem g cmp share true v = some out) :
    out = v ∧ g.occupied v.name = false ∧ v.levelParams.Nodup ∧
    closedAt 0 v.type = true ∧ closedAt 0 v.value = true ∧
    J [] v.type propSort ∧ J [] v.value v.type := by
  simp only [addTheorem, projected, sameValue, sameType, ite_true] at ok
  split at ok
  · rename_i gate
    simp only [header, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at gate
    obtain ⟨⟨⟨⟨⟨fresh, nodup⟩, tyClosed⟩, _⟩, form⟩, closed⟩ := gate
    split at ok
    · rename_i actual checked
      split at ok
      · rename_i equal
        have ht := proposition_checked laws [] v.type (Option.isSome_iff_exists.mp form)
        have hv := (infer_sound laws pos checked).1
        exact ⟨(Option.some.inj ok).symm, fresh, nodup, tyClosed, closed, ht,
          laws.convert _ _ _ _ hv ht (pos _ _ equal)⟩
      · contradiction
    · contradiction
  · contradiction

/-! A concrete interpretation. Every previously available fact must hold in
the selected valuation. The only builtin logical operations are True, False,
nondependent Pi and Not. -/

abbrev Valuation := Name → Prop

def Holds (M : Valuation) : Formula → Prop
  | .top => True
  | .bot => False
  | .atom n => M n
  | .arr d b => Holds M d → Holds M b

def Valid (g : Signature) (M : Valuation) : Prop :=
  ∀ n a, g.fact n = some a → ∃ p, decode g a = some p ∧ Holds M p

def Satisfied (g : Signature) (M : Valuation) (Γ : Context) : Prop :=
  ∀ (i : Nat) a, Γ[i]? = some a → ∃ p, decode g a = some p ∧ Holds M p

def Models (g : Signature) (M : Valuation) : Judgment := fun Γ e a =>
  (a = propSort ∧ Recognized g e) ∨
  ∃ p, decode g a = some p ∧ (Satisfied g M Γ → Holds M p)

abbrev Equivalent (g : Signature) : Relation := fun a b => decode g a = decode g b

def compareTypes (g : Signature) : Compare :=
  fun a b => (decode g a).isSome && decide (Equivalent g a b)

theorem compare_positive (g : Signature) : Positive (compareTypes g) (Equivalent g) :=
  fun _ _ ok => of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

theorem original_derivation {v out : TheoremVal}
    (ok : addTheorem g (compareTypes g) id true v = some out) :
    HasType g (Equivalent g) [] v.type propSort ∧
    HasType g (Equivalent g) [] v.value v.type := by
  have h := admission_sound (derivation_rules g _) (compare_positive g) rfl rfl ok
  exact h.2.2.2.2.2

variable {M : Valuation} {Γ : Context} {e a : Expr}

private theorem form_of_model (h : Models g M Γ e propSort) : Recognized g e := by
  rcases h with h | ⟨_, absurd, _⟩
  · exact h.2
  · contradiction

private theorem holds_of_model {p : Formula} (h : Models g M Γ e a)
    (shape : decode g a = some p) (sat : Satisfied g M Γ) : Holds M p := by
  rcases h with ⟨rfl, _⟩ | ⟨q, hq, valid⟩
  · contradiction
  · cases Option.some.inj (shape.symm.trans hq)
    exact valid sat

private theorem extend_context {p : Formula} (sat : Satisfied g M Γ)
    (shape : decode g a = some p) (proof : Holds M p) : Satisfied g M (a :: Γ) := by
  intro i b found
  cases i with
  | zero =>
    change some a = some b at found
    cases found
    exact ⟨p, shape, proof⟩
  | succ i => exact sat i b found

theorem semantic_rules (valid : Valid g M) : Rules g (Models g M) (Equivalent g) where
  builtin Γ n ok := by
    refine .inl ⟨rfl, ?_⟩
    unfold Recognized
    simp only [decode]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · rcases ok with h | h | h <;> contradiction
  arrow Γ n d b bi left right := by
    obtain ⟨x, hx⟩ := form_of_model left
    obtain ⟨y, hy⟩ := form_of_model right
    exact .inl ⟨rfl, .intro (.arr x y) (by simp [decode, hx, hy])⟩
  neg Γ d hd := by
    obtain ⟨x, hx⟩ := form_of_model hd
    exact .inl ⟨rfl, .intro (.arr x .bot) (by simp [decode, hx])⟩
  localVar Γ i a found form := by
    obtain ⟨x, hx⟩ := form
    refine .inr ⟨x, hx, ?_⟩
    intro sat
    obtain ⟨y, hy, proof⟩ := sat i a found
    cases Option.some.inj (hx.symm.trans hy)
    exact proof
  constant Γ n a found _ := by
    obtain ⟨x, hx, proof⟩ := valid n a found
    exact .inr ⟨x, hx, fun _ => proof⟩
  intro Γ n d e bi b hd he hb := by
    obtain ⟨x, hx⟩ := form_of_model hd
    obtain ⟨y, hy⟩ := hb
    refine .inr ⟨.arr x y, by simp [decode, hx, hy], ?_⟩
    intro sat proof
    exact holds_of_model he hy (extend_context sat hx proof)
  elim Γ n d b bi f a hf ha _ := by
    rcases hf with ⟨absurd, _⟩ | ⟨p, hp, implication⟩
    · contradiction
    obtain ⟨x, y, hx, hy, rfl⟩ := parts hp
    exact .inr ⟨y, hy, fun sat => implication sat (holds_of_model ha hx sat)⟩
  letRule Γ n d v e nd b hd hv he hb := by
    obtain ⟨x, hx⟩ := form_of_model hd
    obtain ⟨y, hy⟩ := hb
    refine .inr ⟨y, hy, ?_⟩
    intro sat
    exact holds_of_model he hy (extend_context sat hx (holds_of_model hv hx sat))
  metadata Γ m e b h form := by
    obtain ⟨p, shape⟩ := form
    exact .inr ⟨p, shape, holds_of_model h shape⟩
  convert Γ e a b ha hb same := by
    obtain ⟨p, shape⟩ := form_of_model hb
    exact .inr ⟨p, shape, holds_of_model ha (same.trans shape)⟩

/-- The exact theorem checked in the old environment denotes a true
    proposition. No native decision procedure appears among the premises. -/
theorem admitted_holds (valid : Valid g M) {v out : TheoremVal}
    (ok : addTheorem g (compareTypes g) id true v = some out) :
    ∃ p, decode g out.type = some p ∧ Holds M p := by
  obtain ⟨rfl, _, _, _, _, ht, hv⟩ := admission_sound
    (semantic_rules valid) (compare_positive g) rfl rfl ok
  obtain ⟨p, shape⟩ := form_of_model ht
  refine ⟨p, shape, holds_of_model hv shape ?_⟩
  intro i a impossible
  cases i <;> contradiction

/-- Install only a fact under a fresh name. No new proposition symbol or
    definition is added, so the interpretation of earlier types is stable. -/
def install (g : Signature) (v : TheoremVal) : Signature where
  atom := g.atom
  fact n := if n = v.name then some v.type else g.fact n
  occupied n := if n = v.name then true else g.occupied n

theorem decode_stable (g : Signature) (v : TheoremVal) (e : Expr) :
    decode (install g v) e = decode g e := by
  induction e with
  | const n us => cases us <;> rfl
  | forallE _ _ _ _ hd hb => simp only [decode, hd, hb]
  | app f a _ ha =>
    cases f <;> try rfl
    case const n us _ =>
      cases us with
      | cons => rfl
      | nil => simp only [decode, ha]
  | _ => rfl

theorem install_preserves (valid : Valid g M) {v out : TheoremVal}
    (ok : addTheorem g (compareTypes g) id true v = some out) :
    Valid (install g out) M := by
  intro n a found
  rw [decode_stable]
  change (if n = out.name then some out.type else g.fact n) = some a at found
  split at found
  · cases found
    exact admitted_holds valid ok
  · exact valid _ _ found

def replay (g : Signature) : List TheoremVal → Option Signature
  | [] => some g
  | v :: rest =>
    match addTheorem g (compareTypes g) id true v with
    | none => none
    | some out => replay (install g out) rest

theorem replay_preserves {result : Signature} (valid : Valid g M) (ds : List TheoremVal)
    (ok : replay g ds = some result) : Valid result M := by
  induction ds generalizing g with
  | nil => cases ok; exact valid
  | cons v rest ih =>
    rw [replay] at ok
    split at ok
    · contradiction
    · rename_i out accepted
      exact ih (install_preserves valid accepted) ok

theorem no_false {result : Signature} (valid : Valid g M) (ds : List TheoremVal)
    (ok : replay g ds = some result) (n : Name) :
    result.fact n ≠ some (.const ``False []) := by
  intro bad
  obtain ⟨p, shape, holds⟩ := replay_preserves valid ds ok _ _ bad
  change some Formula.bot = some p at shape
  cases shape
  exact holds

/-- A concrete nonempty starting table. True.intro is the only proof
    constant, and its denotation is established here. -/
def base : Signature where
  atom := fun _ => false
  fact n := if n = ``True.intro then some (.const ``True []) else none
  occupied n := [``False, ``True, ``True.intro, ``Not].contains n

theorem base_valid (M : Valuation) : Valid base M := by
  intro n a found
  change (if n = ``True.intro then some (.const ``True []) else none) = some a at found
  split at found
  · cases found; exact ⟨.top, rfl, True.intro⟩
  · contradiction

theorem base_no_false {result : Signature} (ds : List TheoremVal)
    (ok : replay base ds = some result) (n : Name) :
    result.fact n ≠ some (.const ``False []) :=
  no_false (base_valid (fun _ => False)) ds ok n

def wrong : TheoremVal where
  name := `Bad
  levelParams := []
  type := .const ``False []
  value := .const ``True.intro []

theorem final_check_matters :
    addTheorem base (compareTypes base) id true wrong = none ∧
    addTheorem base (fun _ _ => true) id true wrong = some wrong ∧
    addTheorem base (compareTypes base) id false wrong = some wrong := by
  exact ⟨rfl, rfl, rfl⟩

/-- A false term sharing operation could replace the original False target
    by True before the final conversion, while installing the original. -/
def corruptShare : Expr → Expr
  | .const n [] => if n = ``False then .const ``True [] else .const n []
  | e => e

theorem sharing_matters :
    addTheorem base (compareTypes base) corruptShare true wrong = some wrong := rfl


/-- Failure to compare one local type can fabricate False even when the
    final conversion compares the correct inferred type to the exact goal. -/
def badApplication : Expr :=
  .app (.lam `h wrong.type (.bvar 0) .default) wrong.value

def badLet : Expr :=
  .letE `h wrong.type wrong.value (.bvar 0) false

theorem local_comparisons_matter :
    infer base (compareTypes base) [] badApplication = none ∧
    infer base (compareTypes base) [] badLet = none ∧
    infer base (fun _ _ => true) [] badApplication = some wrong.type ∧
    infer base (fun _ _ => true) [] badLet = some wrong.type ∧
    compareTypes base wrong.type wrong.type = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Megacook.LeanSquared.KernelProof.Judgments
