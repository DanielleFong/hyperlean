import LeanSquared.KernelProof.Evaluator

/-!
A page-offset store for the arm64 compiled reducer. Pointers are allocation
identities during one Machine lifetime. A byte offset stands for a page and
an offset inside it, never the numerical value of the malloc address.
-/
namespace Megacook.LeanSquared.KernelProof.Heap
open Lean Evaluator

abbrev Ptr := Nat

-- BEGIN NATIVE LAYOUT
def pageSize : Nat := 262144
def pageLimit : Nat := 640
def frameLimit : Nat := 128
def ptrBytes : Nat := 8
def thunkBytes : Nat := 24
def valueBytes : Nat := 32
def callsSize : Nat := 16384
def probes : Nat := 8
def arityLimit : Nat := 3
def llvmThunkRoll (cursor : BitVec 64) : Bool := (cursor + (-262121)).ult (-262145)
def llvmValueRoll (cursor : BitVec 64) : Bool := (cursor + (-262113)).ult (-262145)
-- END NATIVE LAYOUT

/-- These are the unsigned wraparound comparisons emitted by Apple Clang,
including the exact-fit case. The premise is the allocator invariant. -/
theorem llvm_thunk_roll (x : BitVec 64) (bound : x.toNat ≤ pageSize) :
    llvmThunkRoll x = true ↔ x.toNat + thunkBytes > pageSize := by
  rw [llvmThunkRoll, BitVec.ult_iff_toNat_lt, BitVec.toNat_add]
  change (x.toNat + 18446744073709289495) % 18446744073709551616 < 18446744073709289471 ↔ _
  unfold pageSize at bound
  unfold thunkBytes pageSize
  omega

theorem llvm_value_roll (x : BitVec 64) (bound : x.toNat ≤ pageSize) :
    llvmValueRoll x = true ↔ x.toNat + valueBytes > pageSize := by
  rw [llvmValueRoll, BitVec.ult_iff_toNat_lt, BitVec.toNat_add]
  change (x.toNat + 18446744073709289503) % 18446744073709551616 < 18446744073709289471 ↔ _
  unfold pageSize at bound
  unfold valueBytes pageSize
  omega

structure Arena where
  pages : Nat
  cursor : Nat
  deriving Repr, DecidableEq

def Arena.initial : Arena := ⟨0, pageSize⟩

def Arena.used (a : Arena) : Nat :=
  if a.pages = 0 then 0 else (a.pages - 1) * pageSize + a.cursor

def Arena.Valid (a : Arena) : Prop :=
  a.pages ≤ pageLimit ∧ a.cursor ≤ pageSize ∧ a.cursor % ptrBytes = 0 ∧
  (a.pages = 0 → a.cursor = pageSize)

/-- The placement-new and pointer-frame paths share this bump operation.
A failed reservation corresponds to Unsupported. -/
def reserve (a : Arena) (n : Nat) : Option (Ptr × Arena) :=
  if a.cursor + n > pageSize then
    if a.pages < pageLimit then some (a.pages * pageSize, ⟨a.pages + 1, n⟩)
    else none
  else some (a.used, {a with cursor := a.cursor + n})

def frame (a : Arena) (n : Nat) : Option (Option Ptr × Arena) :=
  if n = 0 then some (none, a)
  else if n ≤ frameLimit then
    (reserve a (n * ptrBytes)).map fun (p, b) => (some p, b)
  else none

structure Placed (a : Arena) (n : Nat) (p : Ptr) (b : Arena) : Prop where
  valid : b.Valid
  fresh : a.used ≤ p
  aligned : p % ptrBytes = 0
  last : b.used = p + n
  nonempty : 0 < b.pages
  first : (b.pages - 1) * pageSize ≤ p
  inPage : p + n ≤ b.pages * pageSize
  withinCap : b.used ≤ pageLimit * pageSize

theorem initial_valid : Arena.initial.Valid := by
  unfold Arena.Valid Arena.initial pageSize ptrBytes pageLimit
  decide

theorem placed {a b : Arena} {n p : Nat} (ok : a.Valid)
    (size : 0 < n ∧ n ≤ pageSize ∧ n % ptrBytes = 0)
    (got : reserve a n = some (p,b)) : Placed a n p b := by
  unfold reserve at got
  unfold Arena.Valid pageSize pageLimit ptrBytes at ok
  unfold pageSize ptrBytes at size
  split at got
  · split at got
    · cases got
      constructor <;> simp [Arena.Valid, Arena.used, pageSize, ptrBytes, pageLimit] at * <;>
        (try split) <;> try omega
      · rw [Nat.mul_mod]; simp
      · rw [Nat.succ_mul]; exact Nat.add_le_add_left size.2.1 _
    · contradiction
  · cases got
    constructor <;> simp [Arena.Valid, Arena.used, pageSize, ptrBytes, pageLimit] at * <;>
      (try split) <;> try omega
    · rw [Nat.add_mod, Nat.mul_mod]; simp [ok.2.2.1]
    · rename_i fit positive
      rw [Nat.add_assoc]
      have bound := Nat.add_le_add_left fit ((a.pages - 1) * 262144)
      rw [← Nat.succ_mul, show (a.pages - 1).succ = a.pages by omega] at bound
      exact bound

theorem frame_placed {a b : Arena} {n p : Nat}
    (ok : a.Valid) (got : frame a n = some (some p,b)) :
    0 < n ∧ n ≤ frameLimit ∧ Placed a (n * ptrBytes) p b := by
  unfold frame at got
  split at got
  · cases got
  · rename_i nonzero
    split at got
    · rename_i small
      cases h : reserve a (n * ptrBytes) with
      | none => rw [h] at got; cases got
      | some pair =>
        obtain ⟨addr,next⟩ := pair
        rw [h] at got
        cases got
        refine ⟨Nat.pos_of_ne_zero nonzero, small, placed ok ?_ h⟩
        unfold frameLimit at small
        unfold pageSize ptrBytes
        omega
    · contradiction

theorem no_overlap {a b : Arena} {n p old size : Nat}
    (alloc : Placed a n p b) (live : old + size ≤ a.used) : old + size ≤ p :=
  Nat.le_trans live alloc.fresh

/-! ### Physical slots and the abstract evaluator heap -/

/-- Code and locals are the readback of the two immutable pointer fields.
The abstract allocation ordinal is ghost information in the Thunk. -/
structure Store where
  arena : Arena
  closures : Ptr → Option Thunk
  results : Ptr → Option Ptr
  values : Ptr → Option Value

def Store.empty : Store := ⟨.initial, fun _ => none, fun _ => none, fun _ => none⟩

def put {α : Type} (table : Ptr → Option α) (key : Ptr) (entry : Option α) :
    Ptr → Option α := fun p => if p = key then entry else table p

private theorem at_key {α : Type} (table : Ptr → Option α) (p : Ptr) (x : Option α) :
    put table p x p = x := ite_eq_left rfl

private theorem away {α : Type} {table : Ptr → Option α} {p q : Ptr} {x : Option α}
    (ne : q ≠ p) : put table p x q = table q := ite_eq_right ne

def Slot (vals : Ptr → Option Value) : Option Ptr → Option Value → Prop
  | none, v => v = none
  | some q, v => ∃ w, vals q = some w ∧ v = some w

structure Represents (m : Store) (h : Evaluator.Heap) : Prop where
  valid : m.arena.Valid
  thunkBound : ∀ p t, m.closures p = some t → p + thunkBytes ≤ m.arena.used
  valueBound : ∀ q v, m.values q = some v → q + valueBytes ≤ m.arena.used
  live : ∀ p t, m.closures p = some t → Known h t
  distinct : ∀ p q t u, m.closures p = some t → m.closures q = some u →
    t.address = u.address → p = q
  cache : ∀ p t, m.closures p = some t → Slot m.values (m.results p) (h.cache t.address)

variable {m : Store} {h : Evaluator.Heap} {t : Thunk} {v : Value}
variable {p q : Ptr} {b : Arena} {extra : Expr → Expr → Prop}

theorem empty_represents : Represents Store.empty Evaluator.Heap.empty := by
  constructor
  · exact initial_valid
  all_goals intros; contradiction

def Store.newThunk (m : Store) (p : Ptr) (b : Arena) (t : Thunk) : Store :=
  {m with arena := b, closures := put m.closures p (some t), results := put m.results p none}

def Store.newValue (m : Store) (q : Ptr) (b : Arena) (v : Value) : Store :=
  {m with arena := b, values := put m.values q (some v)}

def Store.write (m : Store) (p q : Ptr) : Store :=
  {m with results := put m.results p (some q)}

theorem Represents.write (ok : Represents m h)
    (cell : m.closures p = some t) (value : m.values q = some v) :
    Represents (m.write p q) (h.remember t v) := by
  refine ⟨ok.valid, ok.thunkBound, ok.valueBound, ok.live, ok.distinct, ?_⟩
  intro i u found
  change m.closures i = some u at found
  by_cases eq : i = p
  · subst i
    have e := Option.some.inj (found.symm.trans cell)
    subst u
    exact show Slot m.values (put m.results p (some q) p) _ from by
      rw [at_key]
      exact ⟨v, value, ite_eq_left rfl⟩
  · have ne : u.address ≠ t.address := fun same => eq (ok.distinct i p u t found cell same)
    change Slot m.values (put m.results p (some q) i) _
    rw [away eq]
    unfold Evaluator.Heap.remember
    dsimp only
    rw [ite_eq_right ne]
    exact ok.cache _ _ found


/-- Frame blocks consume arena space while leaving existing slot and
value maps untouched. Initializing frame contents is a separate obligation. -/
theorem Represents.frame (ok : Represents m h) {n : Nat}
    (got : frame m.arena n = some (some p,b)) :
    Represents {m with arena := b} h := by
  have a := (frame_placed ok.valid got).2.2
  have mono := Nat.le_trans a.fresh (Nat.le.intro a.last.symm)
  exact ⟨a.valid, fun i t cell => Nat.le_trans (ok.thunkBound i t cell) mono,
    fun i v val => Nat.le_trans (ok.valueBound i v val) mono,
    ok.live, ok.distinct, ok.cache⟩

/-- Every previously materialized value survives. The payload cache in Value
is deliberately absent from the readback (head and fields). -/
def Preserves (m n : Store) : Prop :=
  ∀ q v, m.values q = some v → n.values q = some v

theorem newValue_preserves (ok : Represents m h) (alloc : Placed m.arena valueBytes q b)
    (v : Value) : Preserves m (m.newValue q b v) := by
  intro i w old
  have lt := no_overlap alloc (ok.valueBound i w old)
  have ne : i ≠ q := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < valueBytes)) lt)
  exact (away ne).trans old

theorem Represents.newValue (ok : Represents m h)
    (got : reserve m.arena valueBytes = some (q,b)) (v : Value) :
    Represents (m.newValue q b v) h := by
  have a := placed ok.valid (by unfold valueBytes pageSize ptrBytes; decide) got
  have monotone := Nat.le_trans a.fresh (Nat.le.intro a.last.symm)
  refine ⟨a.valid, ?_, ?_, ok.live, ok.distinct, ?_⟩
  · exact fun i u old => Nat.le_trans (ok.thunkBound i u old) monotone
  · intro i w found
    by_cases eq : i = q
    · subst i; exact Nat.le_of_eq a.last.symm
    · exact Nat.le_trans (ok.valueBound i w ((away eq).symm.trans found)) monotone
  · intro i u old
    have linked := ok.cache i u old
    change Slot (m.newValue q b v).values (m.results i) _
    cases hx : m.results i with
    | none => rw [hx] at linked; exact linked
    | some addr =>
      rw [hx] at linked
      obtain ⟨w, bound, same⟩ := linked
      exact ⟨w, newValue_preserves ok a v addr w bound, same⟩

theorem Represents.newThunk (ok : Represents m h)
    (got : reserve m.arena thunkBytes = some (p,b)) (code : Expr) (l : Locals) :
    Represents (m.newThunk p b (h.fresh code l)) (h.allocate code l) := by
  have a := placed ok.valid (by unfold thunkBytes pageSize ptrBytes; decide) got
  have monotone := Nat.le_trans a.fresh (Nat.le.intro a.last.symm)
  have differs (i : Ptr) (u : Thunk) (prior : m.closures i = some u) :
      u.address ≠ h.next := Nat.ne_of_lt (ok.live i u prior).1
  refine ⟨a.valid, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u found
    by_cases eq : i = p
    · subst i; exact Nat.le_of_eq a.last.symm
    · exact Nat.le_trans (ok.thunkBound i u ((away eq).symm.trans found)) monotone
  · exact fun i w old => Nat.le_trans (ok.valueBound i w old) monotone
  · intro i u found
    by_cases eq : i = p
    · subst i
      have hu : h.fresh code l = u := Option.some.inj ((at_key _ _ _).symm.trans found)
      subst u; exact h.fresh_known code l
    · exact h.extends_allocate code l u (ok.live i u ((away eq).symm.trans found))
  · intro i j u w left right same
    by_cases ei : i = p
    · subst i
      have hu : h.fresh code l = u := Option.some.inj ((at_key _ _ _).symm.trans left)
      subst u
      by_cases ej : j = p
      · exact ej.symm
      · exact False.elim (differs j w ((away ej).symm.trans right) same.symm)
    · have old := (show m.closures i = some u from (away ei).symm.trans left)
      by_cases ej : j = p
      · subst j
        have hw : h.fresh code l = w := Option.some.inj ((at_key _ _ _).symm.trans right)
        subst w; exact False.elim (differs i u old same)
      · exact ok.distinct i j u w old ((away ej).symm.trans right) same
  · intro i u found
    change Slot m.values (put m.results p none i) _
    by_cases eq : i = p
    · subst i
      have hu : h.fresh code l = u := Option.some.inj ((at_key _ _ _).symm.trans found)
      subst u
      rw [at_key]
      exact ite_eq_left rfl
    · have old := (show m.closures i = some u from (away eq).symm.trans found)
      unfold Evaluator.Heap.allocate
      dsimp only
      rw [away eq, ite_eq_right (differs i u old)]
      exact ok.cache i u old

/-- Physical pointer chasing on the fast path in Machine::force. -/
def readForced (m : Store) (p : Ptr) : Option Value :=
  (m.results p).bind m.values

theorem force_hit (rep : Represents m h) (coh : Coherent extra h)
    (cell : m.closures p = some t) (hit : m.results p = some q) :
    ∃ v, m.values q = some v ∧ readForced m p = some v ∧
      h.cache t.address = some v ∧ Reduction extra t.decode v.decode := by
  have linked := rep.cache p t cell
  rw [hit] at linked
  obtain ⟨w, value, same⟩ := linked
  exact ⟨w, value, by rw [readForced, hit]; exact value,
    same, coh.cached t (rep.live p t cell) w same⟩

/-- Publishing a returned value updates only this closure. The store here is
the post-recursion store, so earlier nested changes are not discarded. -/
theorem publish (rep : Represents m h) (coh : Coherent extra h)
    (cell : m.closures p = some t) (value : m.values q = some v)
    (derived : Reduction extra t.decode v.decode) :
    Represents (m.write p q) (h.remember t v) ∧
    Coherent extra (h.remember t v) ∧
    readForced (m.write p q) p = some v ∧
    ∀ i, i ≠ p → (m.write p q).results i = m.results i := by
  refine ⟨rep.write cell value, coh.remember (rep.live p t cell) derived, ?_, ?_⟩
  · change (put m.results p (some q) p).bind m.values = _
    rw [at_key]; exact value
  · exact fun _ ne => away ne

/-- For a miss delegated to the verified evaluator, derive the stored result
from its actual execution. The caller must still exhibit the physical readback
of the recursive call, including survival of the original closure. -/
theorem force_miss {ext : Extension} {fuel : Nat} {after : Store} {h' : Evaluator.Heap}
    (rep : Represents m h) (coh : Coherent extra h) (safe : Safe extra ext)
    (cell : m.closures p = some t) (miss : m.results p = none)
    (ran : machine ext fuel h t.code t.locals [] = some (v,h'))
    (post : Represents after h') (survives : after.closures p = some t)
    (result : after.values q = some v) :
    h.cache t.address = none ∧ Represents (after.write p q) (h'.remember t v) ∧
    Coherent extra (h'.remember t v) ∧ Reduction extra t.decode v.decode ∧
    readForced (after.write p q) p = some v := by
  have empty := rep.cache p t cell
  rw [miss] at empty
  have spec := machine_sound safe fuel h t.code t.locals [] coh
    (coh.locals t (rep.live p t cell)) (pending_nil h)
  rw [ran, spine, t.readback] at spec
  have install := publish post spec.2.1 survives result spec.1
  exact ⟨empty,install.1,install.2.1,spec.1,install.2.2.1⟩

/-- Concrete cold miss followed by a hit. All allocation, miss, recursive
execution and readback premises are discharged for this immutable atom.
The proof concerns the evaluator's syntax, without assuming a typing context. -/
theorem cold_then_hot (name : Name) (levels : List Level) :
    let e := Expr.const name levels
    let t := Evaluator.Heap.empty.fresh e .nil
    let v : Value := ⟨e, []⟩
    let cold := Store.empty.newThunk 0 ⟨1,24⟩ t
    let loaded := cold.newValue 24 ⟨1,56⟩ v
    let hot := loaded.write 0 24
    let h := Evaluator.Heap.empty.allocate e .nil
    Represents hot (h.remember t v) ∧
    Coherent (fun _ _ => False) (h.remember t v) ∧
    readForced hot 0 = some v ∧ Reduction (fun _ _ => False) t.decode v.decode := by
  intro e t v cold loaded hot h
  have first : Represents cold h :=
    empty_represents.newThunk (by rfl) e .nil
  have second : Represents loaded h :=
    first.newValue (by change reserve ⟨1,24⟩ valueBytes = some (24, ⟨1,56⟩); decide) v
  have coh : Coherent (fun _ _ => False) h :=
    (Coherent.empty _).allocate e (ready_nil _)
  have safe : Safe (fun _ _ => False) (fun _ => none) :=
    fun _ _ impossible => by cases impossible
  have ran : machine (fun _ => none) 1 h t.code t.locals [] = some (v,h) := by
    rfl
  have written := force_miss (p:=0) (q:=24) first coh safe rfl rfl ran second rfl rfl
  exact ⟨written.2.1, written.2.2.1, written.2.2.2.2, written.2.2.2.1⟩

/-! ### Generic memoized applications

A hit compares forced *value* pointers. Original argument expressions may
differ, so the directional reduction relation would be too strong here.
Use the symmetric application congruence generated by evaluator reductions.
-/

inductive Conv (extra : Expr → Expr → Prop) : Expr → Expr → Prop where
  | reduce {x y} (path : Reduction extra x y) : Conv extra x y
  | symm {x y} (eq : Conv extra x y) : Conv extra y x
  | trans {x y z} (xy : Conv extra x y) (yz : Conv extra y z) : Conv extra x z
  | app {f g x y} (fn : Conv extra f g) (arg : Conv extra x y) :
      Conv extra (.app f x) (.app g y)

theorem Conv.interpret {R : Expr → Expr → Prop}
    (red : ∀ {x y}, Reduction extra x y → R x y)
    (symmetric : ∀ {x y}, R x y → R y x)
    (chain : ∀ {x y z}, R x y → R y z → R x z)
    (congr : ∀ {f g x y}, R f g → R x y → R (.app f x) (.app g y))
    {a b : Expr} (h : Conv extra a b) : R a b := by
  induction h with
  | reduce step => exact red step
  | symm _ ih => exact symmetric ih
  | trans _ _ ih₁ ih₂ => exact chain ih₁ ih₂
  | app _ _ ih₁ ih₂ => exact congr ih₁ ih₂

/-- The force loop can interleave allocations. Each pointer still denotes
the immutable readback it had when that argument was evaluated. -/
inductive Forced (extra : Expr → Expr → Prop) (m : Store) :
    List Thunk → List Ptr → Prop where
  | nil : Forced extra m [] []
  | cons {t q v ts qs} (value : m.values q = some v)
      (step : Reduction extra t.decode v.decode) (tail : Forced extra m ts qs) :
      Forced extra m (t :: ts) (q :: qs)

variable {ts us : List Thunk} {qs : List Ptr} {m' : Store}

theorem Forced.ofHit (rep : Represents m h) (coh : Coherent extra h)
    (cell : m.closures p = some t) (hit : m.results p = some q)
    (tail : Forced extra m ts qs) : Forced extra m (t :: ts) (q :: qs) := by
  obtain ⟨_, value, _, _, step⟩ := force_hit rep coh cell hit
  exact .cons value step tail

theorem Forced.preserve (args : Forced extra m ts qs) (stable : Preserves m m') :
    Forced extra m' ts qs := by
  induction args with
  | nil => exact .nil
  | cons value step _ ih => exact .cons (stable _ _ value) step ih

/-- Matching the ordered value addresses gives a common reduct of each
argument, even when the two source thunks have different code. -/
theorem Forced.congruent {f g : Expr}
    (left : Forced extra m ts qs) (right : Forced extra m us qs)
    (same : Conv extra f g) : Conv extra (spine f ts) (spine g us) := by
  induction left generalizing f g us with
  | nil => cases right; exact same
  | cons value step _ ih =>
    cases right with
    | @cons u _ _ restArgs _ other derived rest =>
      cases Option.some.inj (value.symm.trans other)
      exact ih (us := restArgs) rest (.app same (.trans (.reduce step) (.symm (.reduce derived))))

/-- Entry identity fixes the instantiated function, definition and call arity
within one comparison. The C++ slot stores three pointers. Only the prefix
of the entry's arity is observable, even after a shorter overwrite. -/
structure Function where
  symbol : Expr
  body : Expr
  arity : Nat

abbrev Program := Ptr → Function

structure Apply where
  fn : Ptr
  args : List Ptr
  result : Ptr
  /-- Ghost argument list at the last write. Never inspected by probe. -/
  raw : List Thunk

abbrev Calls := Nat → Option Apply

inductive Probe where
  | hit (slotIndex value : Ptr)
  | miss (index : Nat)
  deriving DecidableEq, Repr

/-- Physical pointer words influence scheduling only. No injectivity or
collision resistance of the hash is needed. -/
def bucket (bits : Ptr → UInt64) (fn : Ptr) (values : List Ptr) : Nat :=
  let seed : UInt64 := bits fn >>> 3
  let h := values.foldl (fun acc ptr => (acc : UInt64) * (103 : UInt64) + (bits ptr >>> 3)) seed
  ((h * 11400714819323198485) >>> 50).toNat

def advance (i : Nat) : Nat := (i + 1) &&& 16383

def probe (calls : Calls) (fn : Ptr) (values : List Ptr) : Nat → Nat → Probe
  | 0, i => .miss i
  | fuel + 1, i =>
    match calls i with
    | none => .miss i
    | some slot =>
      if slot.fn = fn ∧ values = slot.args.take values.length then .hit i slot.result
      else probe calls fn values fuel (advance i)

def lookup (bits : Ptr → UInt64) (calls : Calls) (fn : Ptr) (values : List Ptr) : Probe :=
  probe calls fn values probes (bucket bits fn values)

theorem advance_bound (i : Nat) : advance i < callsSize :=
  Nat.lt_succ_of_le (Nat.and_le_right (n := i + 1) (m := 16383))

theorem advance_wrap (i : Nat) : advance i = (i+1) % callsSize :=
  Nat.and_two_pow_sub_one_eq_mod (i+1) 14

variable {db : Program} {calls : Calls} {fn : Ptr} {i : Nat}

theorem probe_exact {fuel index : Nat} (found : probe calls fn qs fuel i = .hit index q) :
    ∃ slot, calls index = some slot ∧ slot.fn = fn ∧
      qs = slot.args.take qs.length ∧ slot.result = q := by
  induction fuel generalizing i with
  | zero => cases found
  | succ fuel ih =>
    rw [probe] at found
    cases atIndex : calls i with
    | none => rw [atIndex] at found; cases found
    | some slot =>
      simp only [atIndex] at found
      split at found
      · rename_i same
        cases found
        exact ⟨slot, atIndex, same.1, same.2, rfl⟩
      · exact ih found

/-- The stored justification talks about the original call and original
argument thunks, never about future queries. -/
def ValidSlot (extra : Expr → Expr → Prop) (db : Program) (m : Store) (slot : Apply) : Prop :=
  let entry := db slot.fn
  0 < entry.arity ∧ entry.arity ≤ arityLimit ∧ slot.args.length = arityLimit ∧
  ∃ v, Forced extra m slot.raw (slot.args.take entry.arity) ∧
    m.values slot.result = some v ∧
    Reduction extra (spine entry.symbol slot.raw) v.decode

def ValidCalls (extra : Expr → Expr → Prop) (db : Program) (m : Store) (calls : Calls) : Prop :=
  ∀ i slot, calls i = some slot → ValidSlot extra db m slot

theorem empty_calls (extra : Expr → Expr → Prop) (db : Program) (m : Store) :
    ValidCalls extra db m (fun _ => none) := by
  intro i slot impossible
  cases impossible

theorem ValidCalls.preserve (valid : ValidCalls extra db m calls)
    (stable : Preserves m m') : ValidCalls extra db m' calls := by
  intro i slot hit
  obtain ⟨pos, cap, len, w, prev, value, step⟩ := valid i slot hit
  exact ⟨pos, cap, len, w, prev.preserve stable, stable _ _ value, step⟩

theorem memo_hit (valid : ValidCalls extra db m calls)
    (arity : qs.length = (db fn).arity) (actual : Forced extra m ts qs)
    (bits : Ptr → UInt64) (hit : lookup bits calls fn qs = .hit i q) :
    ∃ v, m.values q = some v ∧ Conv extra (spine (db fn).symbol ts) v.decode := by
  obtain ⟨slot, found, owner, same, result⟩ := probe_exact hit
  obtain ⟨_, _, _, w, prev, value, path⟩ := valid i slot found
  rw [owner] at prev path
  rw [arity] at same
  rw [← same] at prev
  rw [result] at value
  exact ⟨w, value, .trans (actual.congruent prev (.reduce (.refl _))) (.reduce path)⟩

/-- A strictly stronger conclusion for the exact original call. Pointer
equality of forced arguments alone does not establish this premise. -/
theorem memo_hit_exact (valid : ValidCalls extra db m calls)
    (bits : Ptr → UInt64) (hit : lookup bits calls fn qs = .hit i q)
    {slot : Apply} (seen : calls i = some slot)
    (same : spine (db fn).symbol ts = spine (db fn).symbol slot.raw) :
    ∃ v, m.values q = some v ∧ Reduction extra (spine (db fn).symbol ts) v.decode := by
  obtain ⟨actual, found, owner, _, result⟩ := probe_exact hit
  cases Option.some.inj (found.symm.trans seen)
  obtain ⟨_, _, _, w, _, value, path⟩ := valid i slot seen
  rw [owner] at path
  rw [result] at value
  rw [same]
  exact ⟨w, value, path⟩

theorem bucket_bound (bits : Ptr → UInt64) (f : Ptr) (args : List Ptr) :
    bucket bits f args < callsSize := by
  unfold bucket
  dsimp only
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
  exact UInt64.toNat_lt _

def Probe.index : Probe → Nat
  | .hit j _ => j
  | .miss j => j

theorem probe_bound {fuel : Nat} {result : Probe} (bound : i < callsSize)
    (step : probe calls fn qs fuel i = result) :
    result.index < callsSize := by
  induction fuel generalizing i with
  | zero => cases step; exact bound
  | succ fuel ih =>
    rw [probe] at step
    cases h : calls i with
    | none => rw [h] at step; cases step; exact bound
    | some slot =>
      simp only [h] at step
      split at step
      · cases step; exact bound
      · exact ih (advance_bound i) step

/-- The entry has a fixed arity. C++ copies only the active prefix. -/
def priorArgs (calls : Calls) (i : Nat) : List Ptr :=
  match calls i with
  | some slot => slot.args
  | none => [0,0,0]

def insert (calls : Calls) (i fn : Ptr) (qs : List Ptr) (q : Ptr) (ts : List Thunk) : Calls :=
  let copied := qs ++ (priorArgs calls i).drop qs.length
  put calls i (some ⟨fn, copied, q, ts⟩)

theorem ValidCalls.store (valid : ValidCalls extra db m calls)
    (good : 0 < (db fn).arity ∧ (db fn).arity ≤ arityLimit)
    (arity : qs.length = (db fn).arity)
    (args : Forced extra m ts qs) (value : m.values q = some v)
    (path : Reduction extra (spine (db fn).symbol ts) v.decode) (index : Nat) :
    ValidCalls extra db m (insert calls index fn qs q ts) := by
  intro j slot found
  unfold insert at found
  by_cases atSlot : j = index
  · subst j
    have len : (priorArgs calls index).length = arityLimit := by
      unfold priorArgs
      cases h : calls index with
      | none => rfl
      | some old => exact (valid index old h).2.2.1
    rw [at_key] at found
    cases found
    refine ⟨good.1, good.2, ?_, v, ?_, value, path⟩
    · dsimp only
      rw [List.length_append, List.length_drop, len, arity]
      exact Nat.add_sub_of_le good.2
    · dsimp only
      rw [← arity, List.take_left]
      exact args
  · exact valid j slot ((away atSlot).symm.trans found)

/-- A completed evaluation of the instantiated body justifies a write into
*any* chosen slot. It may have been replaced during recursive evaluation.
The reduction premise is only the local definition-unfolding rule. -/
theorem memo_miss {ext : Extension} {fuel : Nat} {out : Evaluator.Heap}
    (safe : Safe extra ext) (coh : Coherent extra h) (live : Pending h ts)
    (unfolding : extra (db fn).symbol (db fn).body)
    (ran : machine ext fuel h (db fn).body .nil ts = some (v,out))
    (actual : Forced extra m ts qs)
    (stable : Preserves m m') (value : m'.values q = some v)
    (after : ValidCalls extra db m' calls)
    (good : 0 < (db fn).arity ∧ (db fn).arity ≤ arityLimit)
    (arity : qs.length = (db fn).arity) (index : Nat) :
    ValidCalls extra db m' (insert calls index fn qs q ts) ∧
    Reduction extra (spine (db fn).symbol ts) v.decode := by
  have result := machine_sound safe fuel h (db fn).body .nil ts coh (ready_nil h) live
  rw [ran] at result
  have evaluated : Reduction extra (spine (db fn).body ts) v.decode := by
    rw [← subst_empty (db fn).body]
    exact result.1
  have path := ((Reduction.rule unfolding).stack ts).trans evaluated
  exact ⟨after.store good arity (actual.preserve stable) value path index, path⟩

/-- Probe examines the newly written slot first. This does not require
any assumptions about hash quality or about prior occupancy. -/
theorem probe_first (calls : Calls) (i fn q : Ptr) (ts : List Thunk)
    (qs : List Ptr) (fuel : Nat) :
    probe (insert calls i fn qs q ts) fn qs (fuel+1) i = .hit i q := by
  rw [probe]
  have hit : insert calls i fn qs q ts i =
      some ⟨fn, qs ++ (priorArgs calls i).drop qs.length, q, ts⟩ := at_key _ _ _
  simp only [hit, List.take_left, and_self, ite_true]

/-- Round trip from one checked computation to a different raw argument
list sharing its forced pointers. No preexisting memo invariant is needed. -/
theorem first_reuse {ext : Extension} {fuel : Nat} {out : Evaluator.Heap}
    (safe : Safe extra ext) (coh : Coherent extra h) (live : Pending h ts)
    (unfolding : extra (db fn).symbol (db fn).body)
    (ran : machine ext fuel h (db fn).body .nil ts = some (v,out))
    (old : Forced extra m ts qs) (value : m.values q = some v)
    (good : 0 < (db fn).arity ∧ (db fn).arity ≤ arityLimit)
    (arity : qs.length = (db fn).arity)
    (new : Forced extra m us qs) (bits : Ptr → UInt64) :
    let i := bucket bits fn qs
    let written := insert (fun _ => none) i fn qs q ts
    lookup bits written fn qs = .hit i q ∧
      Conv extra (spine (db fn).symbol us) v.decode := by
  intro i written
  have valid : ValidCalls extra db m written :=
    (memo_miss safe coh live unfolding ran old (fun _ _ h => h) value
      (empty_calls extra db m) good arity i).1
  have hit : lookup bits written fn qs = .hit i q :=
    probe_first (fun _ => none) i fn q ts qs 7
  obtain ⟨w, pointer, same⟩ := memo_hit valid arity new bits hit
  cases Option.some.inj (pointer.symm.trans value)
  exact ⟨hit, same⟩

end Megacook.LeanSquared.KernelProof.Heap
