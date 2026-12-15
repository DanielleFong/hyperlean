import Lean.Expr

/-! Unsigned word model of lean_expr_mk_data on the pinned arm64 target.
The pointer input is its ptrtoint result. None denotes a panic branch.
The four flag arguments are canonical Boolean bytes. -/
namespace Megacook.LeanSquared.KernelProof.Range
open Lean

abbrev Word := BitVec 64

def guarded (p : Word) : Bool :=
  decide ((p &&& 1) ≠ 0 ∧ p.toNat ≤ 2097151)

def tagged (n : Nat) : Word := BitVec.ofNat 64 (2*n+1)

def pack (hash p : Word) (depth : BitVec 32) (fv mv lv lp : Bool) : Word :=
  let d := BitVec.ofNat 64 (min depth.toNat 255)
  let range := (p <<< 43) &&& 0xfffff00000000000#64
  let base := (range ||| (hash &&& 4294967295#64)) ||| (d <<< 32)
  base + (BitVec.ofNat 64 fv.toNat <<< 40) + (BitVec.ofNat 64 mv.toNat <<< 41) +
    (BitVec.ofNat 64 lv.toNat <<< 42) + (BitVec.ofNat 64 lp.toNat <<< 43)

def run (hash p : Word) (depth : BitVec 32) (fv mv lv lp : Bool) : Option Word :=
  if guarded p then some (pack hash p depth fv mv lv lp) else none

theorem tagged_guard (n : Nat) (scalar : n < 2^63) :
    guarded (tagged n) = true ↔ n ≤ 1048575 := by
  simp only [guarded, tagged, decide_eq_true_eq, Ne, BitVec.toNat_eq, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  change (¬ (((2*n+1) % 2^64) &&& (2^1-1)) = 0) ∧ _ ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem masked (p : Word) :
    (p <<< 43) &&& 0xfffff00000000000#64 = (p >>> 1) <<< 44 := by
  change (p <<< 43) &&& (BitVec.allOnes 64 <<< 44) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 44
  · simp [h]
  · have h' : ¬i < 43 := by omega
    have j : i - 44 < 64 := by omega
    have k : 1 + (i-44) = i-43 := by omega
    simp [hi, h, h', j, k]

private theorem fields (hash p : Word) (depth : BitVec 32) (fv mv lv lp : Bool)
    (valid : guarded p = true) :
    (pack hash p depth fv mv lv lp).toNat =
      (p.toNat / 2) * 2^44 + (min depth.toNat 255) * 2^32 + hash.toNat % 2^32 +
      fv.toNat * 2^40 + mv.toNat * 2^41 + lv.toNat * 2^42 + lp.toNat * 2^43 := by
  have bound := (of_decide_eq_true valid).2
  have bits (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have h1 := bits fv
  have h2 := bits mv
  have h3 := bits lv
  have h4 := bits lp
  simp only [pack, masked]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_or,
    BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have high : (p.toNat / 2 ^ 1) <<< 44 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have middle : min depth.toNat 255 <<< 32 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have low : hash.toNat % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  have rest : min depth.toNat 255 <<< 32 + hash.toNat % 2^32 < 2^44 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt high, Nat.mod_eq_of_lt (show min depth.toNat 255 < 2^64 by omega),
    Nat.mod_eq_of_lt middle, show 4294967295 % 2^64 = 2^32-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.or_assoc, Nat.or_comm (hash.toNat % 2^32),
    ← Nat.shiftLeft_add_eq_or_of_lt low, ← Nat.shiftLeft_add_eq_or_of_lt rest]
  simp only [Nat.shiftLeft_eq]
  omega


private theorem flag_decode (w k : UInt64) (b : Bool)
    (bit : w.toNat / 2^(k.toNat % 64) % 2 = b.toNat) :
    (((w >>> k) &&& 1) == 1) = b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (1 : UInt64).toNat = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  change w.toNat / 2^(k.toNat % 64) % 2 = 1 ↔ b = true
  rw [bit]
  cases b <;> decide

set_option maxHeartbeats 1000000 in
theorem pack_roundtrip (hash p : Word) (depth : BitVec 32) (fv mv lv lp : Bool)
    (valid : guarded p = true) :
    let w : Expr.Data := UInt64.ofNat (pack hash p depth fv mv lv lp).toNat
    w.looseBVarRange.toNat = p.toNat / 2 ∧
    w.approxDepth.toNat = min depth.toNat 255 ∧ w.hash.toNat = hash.toNat % 2^32 ∧
    w.hasFVar = fv ∧ w.hasExprMVar = mv ∧ w.hasLevelMVar = lv ∧ w.hasLevelParam = lp := by
  let w : UInt64 := UInt64.ofNat (pack hash p depth fv mv lv lp).toNat
  have eqn := fields hash p depth fv mv lv lp valid
  have h : (w : UInt64).toNat = (pack hash p depth fv mv lv lp).toNat := by
    exact (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (BitVec.isLt _))
  have bound := (of_decide_eq_true valid).2
  have bits (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have h1 := bits fv
  have h2 := bits mv
  have h3 := bits lv
  have h4 := bits lp
  refine ⟨?_, ?_, ?_, flag_decode w 40 fv ?_, flag_decode w 41 mv ?_,
    flag_decode w 42 lv ?_, flag_decode w 43 lp ?_⟩
  · change (((w : UInt64) >>> (44 : UInt64)).toUInt32).toNat = _
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h]
    change ((pack hash p depth fv mv lv lp).toNat / 2^44) % 2^32 = _
    omega
  · change ((((w : UInt64) >>> (32 : UInt64)) &&& 255).toUInt8).toNat = _
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, show (255 : UInt64).toNat = 2^8-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, h]
    change (((pack hash p depth fv mv lv lp).toNat / 2^32) % 2^8) % 2^8 = _
    omega
  · change (w : UInt64).toUInt32.toUInt64.toNat = _
    rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, h]
    omega
  · change w.toNat / 2^40 % 2 = _
    omega
  · change w.toNat / 2^41 % 2 = _
    omega
  · change w.toNat / 2^42 % 2 = _
    omega
  · change w.toNat / 2^43 % 2 = _
    omega


/-- The high shift is unsigned-only. Depth and Boolean shifts also stay
    below the signed boundary, as required by the LLVM flags. -/
theorem shift_bounds (p : Word) (depth : BitVec 32) (valid : guarded p = true) :
    p.toNat <<< 43 < 2^64 ∧ min depth.toNat 255 <<< 32 < 2^63 ∧
    ∀ b : Bool, b.toNat <<< 40 < 2^63 ∧ b.toNat <<< 41 < 2^63 ∧
      b.toNat <<< 42 < 2^63 ∧ b.toNat <<< 43 < 2^63 := by
  have bound := (of_decide_eq_true valid).2
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.shiftLeft_eq]; omega
  · rw [Nat.shiftLeft_eq]; omega
  · intro b; cases b <;> decide

theorem non_scalar_panics (hash p : Word) (depth : BitVec 32) (fv mv lv lp : Bool)
    (even : p &&& 1 = 0) : run hash p depth fv mv lv lp = none := by
  unfold run
  split
  · rename_i ok
    exact False.elim ((of_decide_eq_true ok).1 even)
  · rfl

/-- A bvar stores its index plus one. This includes both directions of
    the bound and recovers that exact value from Lean's own field reader. -/
theorem bvar_roundtrip (hash : Word) (index : Nat) (scalar : index + 1 < 2^63) :
    (∃ w : Word, run hash (tagged (index+1)) 0 false false false false = some w ∧
      (Expr.Data.looseBVarRange (UInt64.ofNat w.toNat)).toNat = index + 1)
      ↔ index < 1048575 := by
  have test := tagged_guard (index+1) scalar
  constructor
  · rintro ⟨w, ok, _⟩
    unfold run at ok
    split at ok
    · exact test.mp (by assumption)
    · contradiction
  · intro small
    have valid := test.mpr small
    refine ⟨_, by unfold run; rw [ite_eq_left valid], ?_⟩
    rw [(pack_roundtrip hash _ 0 false false false false valid).1]
    rw [tagged, BitVec.toNat_ofNat]
    omega


/-- Both LLVM or-disjoint annotations are justified. -/
theorem disjoint_fields (p hash : Word) (depth : BitVec 32) :
    let hi := (p <<< 43) &&& 0xfffff00000000000#64
    let lo := hash &&& 4294967295#64
    let mid := BitVec.ofNat 64 (min depth.toNat 255) <<< 32
    hi &&& lo = 0#64 ∧ (hi ||| lo) &&& mid = 0#64 := by
  simp only [masked]
  have lo (i : Nat) (h : 32 ≤ i) : (4294967295#64).getLsbD i = false := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show 4294967295 < 2^32 by decide)
        (Nat.pow_le_pow_right (by decide) h))]
    simp
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : i < 44
    · simp [BitVec.getLsbD_shiftLeft, h]
    · rw [BitVec.getLsbD_and, BitVec.getLsbD_and, lo i (by omega)]
      simp
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat]
    by_cases h : i < 32
    · simp [h]
    · have low := lo i (by omega)
      rw [BitVec.getLsbD_ofNat] at low
      rw [low]
      by_cases k : i < 44
      · simp [k]
      · have d := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
          (show min depth.toNat 255 < 2^8 by omega)
          (Nat.pow_le_pow_right (by decide) (show 8 ≤ i-32 by omega)))
        simp [d]

end Megacook.LeanSquared.KernelProof.Range
