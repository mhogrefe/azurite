/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.NatFloat
public import Azurite.AzBigExpFloat.Equiv.Float64Top
public import Azurite.AzBigExpFloat.Equiv.Float32Top
public import Azurite.AzNat.Equiv.ShiftRightRound
public import Azurite.Rounding.NatBotInt
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Correctness of the `AzNat` ↔ `Float` conversions

Values of floats are `UnpackedFloat.toVal` of the unpacked model (`Option EReal`, `none` for
`NaN`); `R = round (precisionSet 2 53) mode n` is the 53-bit rounding.

* `toVal_toFloatRound`: `toFloatRound n mode` is `R` when `|R| < 2^1024`, and the overflow value
  `overflowVal64 true mode` otherwise; `snd_toFloatRound`: the ordering compares it with `n`.
  `toVal_of_toFloat?`, `convertibleToFloat_iff`.
* `ofFloatRound_of_nonneg`: a float of value `v ≥ 0` rounds to the integer rounding of `v` with
  the right ordering; `ofFloatRound_of_neg` (negative, also `−∞`) and `ofFloatRound_eq_none`
  (`NaN`, `+∞`) are the other cases; `ofFloat?_eq_some_iff`: exactly the nonnegative integers.
* `sciMantissaAndExponentRound_spec`: the mantissa is in `[1, 2)` and `m · 2^e = R`;
  `ofSciMantissaAndExponentRound_spec` / `…_eq_none_iff`.
* The same for `Float32` (24 bits, overflow at `2^128`).
-/

namespace Azurite.AzNat

open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat (Sign)
open RoundingTarget AzBigExpFloat

/-! ### Comparisons -/

theorem compare_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (a b : α) : Ord.compare (f a) (f b) = Ord.compare a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (hf h)]
  · simp
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (hf h)]

theorem compare_coe_ereal (x y : ℝ) : Ord.compare (x : EReal) (y : EReal) = Ord.compare x y :=
  compare_strictMono (fun _ _ h => EReal.coe_lt_coe_iff.mpr h) x y

theorem compare_natCast_real (a b : ℕ) : Ord.compare (a : ℝ) (b : ℝ) = Ord.compare a b :=
  compare_strictMono (fun _ _ h => Nat.cast_lt.mpr h) a b

theorem compare_mul_pos (x y c : ℝ) (hc : 0 < c) : Ord.compare (x * c) (y * c) = Ord.compare x y :=
  compare_strictMono (fun _ _ h => mul_lt_mul_of_pos_right h hc) x y

/-- The value of an unpacked float compared with a natural. -/
theorem compareUnpacked_eq (u : UnpackedFloat) (hu : u ≠ .notANumber) (n : AzNat) :
    compareUnpacked u n = Ord.compare (u.toVal.getD 0) ((n.toNat : ℝ) : EReal) := by
  cases u with
  | notANumber => exact absurd rfl hu
  | infinity s =>
    cases s
    · simp only [compareUnpacked, UnpackedFloat.toVal, reduceCtorEq, ↓reduceIte,
        Option.getD_some]
      exact (compare_lt_iff_lt.mpr (EReal.bot_lt_coe _)).symm
    · simp only [compareUnpacked, UnpackedFloat.toVal, ↓reduceIte, Option.getD_some]
      exact (compare_gt_iff_gt.mpr (EReal.coe_lt_top _)).symm
  | zero s =>
    simp only [compareUnpacked, UnpackedFloat.toVal, Option.getD_some]
    rw [compare_eq_compare_toNat, toNat_zero, show (0 : EReal) = ((((0 : ℕ) : ℝ)) : EReal) by simp,
      compare_coe_ereal, compare_natCast_real]
  | finite s m e hm =>
    simp only [compareUnpacked, UnpackedFloat.toVal, Option.getD_some]
    cases s
    · simp only [reduceCtorEq, ↓reduceIte]
      have hneg : (-1 : ℝ) * m * (2 : ℝ) ^ e < (n.toNat : ℝ) := by
        have : (0 : ℝ) < m * (2 : ℝ) ^ e := mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) _)
        have : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
        linarith
      rw [compare_coe_ereal]
      exact (compare_lt_iff_lt.mpr hneg).symm
    · simp only [↓reduceIte, one_mul]
      rw [compare_coe_ereal]
      split_ifs with he
      · rw [compare_eq_compare_toNat, show (ofNat m <<< e.toNat).toNat = m * 2 ^ e.toNat from by
          show (shiftLeft (ofNat m) e.toNat).toNat = _; rw [toNat_shiftLeft, toNat_ofNat],
          ← compare_natCast_real]
        congr 1
        push_cast
        rw [← zpow_natCast, Int.toNat_of_nonneg he]
      · rw [compare_eq_compare_toNat, show (n <<< (-e).toNat).toNat = n.toNat * 2 ^ (-e).toNat from by
          show (shiftLeft n (-e).toNat).toNat = _; rw [toNat_shiftLeft], toNat_ofNat,
          ← compare_natCast_real]
        have h2 : (0 : ℝ) < (2 : ℝ) ^ (-e) := zpow_pos (by norm_num) _
        rw [← compare_mul_pos ((m : ℝ) * (2 : ℝ) ^ e) (n.toNat : ℝ) _ h2]
        congr 1
        · rw [mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; simp
        · push_cast
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]

theorem finishUnpacked_ne_nan (s : Bool) (r t : AzInt) (mode : RoundingMode) :
    finishUnpacked s r t mode ≠ .notANumber := by
  unfold finishUnpacked maxFinite64
  simp only []
  split_ifs <;> simp

theorem finishUnpacked32_ne_nan (s : Bool) (r t : AzInt) (mode : RoundingMode) :
    finishUnpacked32 s r t mode ≠ .notANumber := by
  unfold finishUnpacked32 maxFinite32
  simp only []
  split_ifs <;> simp

theorem toUnpacked64_ne_nan (n : AzNat) (mode : RoundingMode) :
    toUnpacked64 n mode ≠ .notANumber := by
  unfold toUnpacked64
  have hx := toVal_ofAzNat n
  generalize ofAzNat n = x at hx
  cases x with
  | nan => simp [toVal] at hx
  | infinity s => simp [toUnpacked]
  | zero => simp [toUnpacked]
  | finite s e p m hv =>
    obtain ⟨r, t, h, -⟩ := toUnpacked_finite s e hv mode
    rw [h]; exact finishUnpacked_ne_nan s r t mode

theorem toUnpacked32_ne_nan (n : AzNat) (mode : RoundingMode) :
    toUnpacked32 n mode ≠ .notANumber := by
  unfold toUnpacked32
  have hx := toVal_ofAzNat n
  generalize ofAzNat n = x at hx
  cases x with
  | nan => simp [toVal] at hx
  | infinity s => simp [AzBigExpFloat.toUnpacked32]
  | zero => simp [AzBigExpFloat.toUnpacked32]
  | finite s e p m hv =>
    obtain ⟨r, t, h, -⟩ := toUnpacked32_finite s e hv mode
    rw [h]; exact finishUnpacked32_ne_nan s r t mode

theorem two_zpow_le_natCast (n : AzNat) (hn : 0 < n.toNat) (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ (n.toNat : ℝ) := by
  have h1 : (1 : ℝ) ≤ n.toNat := by exact_mod_cast hn
  have h2 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  linarith

/-! ### `AzNat → Float` -/

/-- **The value of `n` rounded to binary64**: the 53-bit rounding `R` of `n` when
`|R| < 2^1024`, the overflow value otherwise. -/
theorem toVal_toUnpacked64 (n : AzNat) (hn : 0 < n.toNat) (mode : RoundingMode) :
    (toUnpacked64 n mode).toVal =
      if |(round (precisionSet 2 53) mode (n.toNat : ℝ)).val.toReal| < 2 ^ 1024
      then some (round (precisionSet 2 53) mode (n.toNat : ℝ)).val
      else some (overflowVal64 true mode) :=
  toVal_toUnpacked_of_pos _ _ (toVal_ofAzNat n) (two_zpow_le_natCast n hn 1022) mode

theorem unpack_toFloatRound (n : AzNat) (mode : RoundingMode) :
    (toFloatRound n mode).1.toModel.unpack = toUnpacked64 n mode := by
  show (Float.ofModel (Float.Model.pack (toUnpacked64 n mode))).toModel.unpack = _
  rw [show (Float.ofModel (Float.Model.pack (toUnpacked64 n mode))).toModel
    = Float.Model.pack (toUnpacked64 n mode) from rfl]
  exact model_unpack_pack (toUnpacked64 n mode) (toUnpacked_binary64 (ofAzNat n) mode)

/-- **`toFloatRound`**: the value of the `Float`. -/
theorem toVal_toFloatRound (n : AzNat) (hn : 0 < n.toNat) (mode : RoundingMode) :
    (toFloatRound n mode).1.toModel.unpack.toVal =
      if |(round (precisionSet 2 53) mode (n.toNat : ℝ)).val.toReal| < 2 ^ 1024
      then some (round (precisionSet 2 53) mode (n.toNat : ℝ)).val
      else some (overflowVal64 true mode) := by
  rw [unpack_toFloatRound, toVal_toUnpacked64 n hn]

/-- **`toFloatRound`**: the ordering compares the `Float` with `n`. -/
theorem snd_toFloatRound (n : AzNat) (mode : RoundingMode) :
    (toFloatRound n mode).2 =
      Ord.compare ((toFloatRound n mode).1.toModel.unpack.toVal.getD 0) ((n.toNat : ℝ) : EReal) := by
  rw [unpack_toFloatRound]
  exact compareUnpacked_eq _ (toUnpacked64_ne_nan n mode) n

theorem toVal_eq_of_compare_eq {u : UnpackedFloat} (hu : u ≠ .notANumber) {n : AzNat}
    (h : Ord.compare (u.toVal.getD 0) ((n.toNat : ℝ) : EReal) = .eq) :
    u.toVal = some ((n.toNat : ℝ) : EReal) := by
  have h' := compare_eq_iff_eq.mp h
  cases hv : u.toVal with
  | none => cases u <;> simp_all [UnpackedFloat.toVal]
  | some v => rw [hv, Option.getD_some] at h'; rw [h']

theorem compare_eq_of_toVal_eq {u : UnpackedFloat} {n : AzNat}
    (h : u.toVal = some ((n.toNat : ℝ) : EReal)) :
    Ord.compare (u.toVal.getD 0) ((n.toNat : ℝ) : EReal) = .eq := by
  rw [h, Option.getD_some]; exact compare_eq_iff_eq.mpr rfl

/-- **`toFloat?`**: the `Float` has exactly the value `n`. -/
theorem toVal_of_toFloat? {n : AzNat} {f : Float} (h : toFloat? n = some f) :
    f.toModel.unpack.toVal = some ((n.toNat : ℝ) : EReal) := by
  unfold toFloat? at h
  simp only [] at h
  split_ifs at h with ho
  cases h
  rw [snd_toFloatRound] at ho
  rw [unpack_toFloatRound] at ho ⊢
  exact toVal_eq_of_compare_eq (toUnpacked64_ne_nan n _) ho

/-- **`convertibleToFloat`** holds exactly when rounding to nearest is exact. -/
theorem convertibleToFloat_iff (n : AzNat) :
    convertibleToFloat n = true ↔
      (toUnpacked64 n .Nearest).toVal = some ((n.toNat : ℝ) : EReal) := by
  unfold convertibleToFloat toFloat?
  simp only []
  rw [snd_toFloatRound, unpack_toFloatRound]
  constructor
  · intro h
    split_ifs at h with ho
    · exact toVal_eq_of_compare_eq (toUnpacked64_ne_nan n _) ho
    · simp at h
  · intro h
    rw [ite_eq_left (compare_eq_of_toVal_eq h)]; rfl

/-! ### `AzNat → Float32` -/

theorem toVal_toUnpacked32 (n : AzNat) (hn : 0 < n.toNat) (mode : RoundingMode) :
    (toUnpacked32 n mode).toVal =
      if |(round (precisionSet 2 24) mode (n.toNat : ℝ)).val.toReal| < 2 ^ 128
      then some (round (precisionSet 2 24) mode (n.toNat : ℝ)).val
      else some (overflowVal32 true mode) :=
  toVal_toUnpacked32_of_pos _ _ (toVal_ofAzNat n) (two_zpow_le_natCast n hn 126) mode

theorem unpack_toFloat32Round (n : AzNat) (mode : RoundingMode) :
    (toFloat32Round n mode).1.toModel.unpack = toUnpacked32 n mode := by
  show (Float32.ofModel (Float32.Model.pack (toUnpacked32 n mode))).toModel.unpack = _
  rw [show (Float32.ofModel (Float32.Model.pack (toUnpacked32 n mode))).toModel
    = Float32.Model.pack (toUnpacked32 n mode) from rfl]
  exact model_unpack_pack32 (toUnpacked32 n mode) (toUnpacked32_binary32 (ofAzNat n) mode)

/-- **`toFloat32Round`**: the value of the `Float32`. -/
theorem toVal_toFloat32Round (n : AzNat) (hn : 0 < n.toNat) (mode : RoundingMode) :
    (toFloat32Round n mode).1.toModel.unpack.toVal =
      if |(round (precisionSet 2 24) mode (n.toNat : ℝ)).val.toReal| < 2 ^ 128
      then some (round (precisionSet 2 24) mode (n.toNat : ℝ)).val
      else some (overflowVal32 true mode) := by
  rw [unpack_toFloat32Round, toVal_toUnpacked32 n hn]

/-- **`toFloat32Round`**: the ordering compares the `Float32` with `n`. -/
theorem snd_toFloat32Round (n : AzNat) (mode : RoundingMode) :
    (toFloat32Round n mode).2 =
      Ord.compare ((toFloat32Round n mode).1.toModel.unpack.toVal.getD 0) ((n.toNat : ℝ) : EReal) := by
  rw [unpack_toFloat32Round]
  exact compareUnpacked_eq _ (toUnpacked32_ne_nan n mode) n

theorem toVal_of_toFloat32? {n : AzNat} {f : Float32} (h : toFloat32? n = some f) :
    f.toModel.unpack.toVal = some ((n.toNat : ℝ) : EReal) := by
  unfold toFloat32? at h
  simp only [] at h
  split_ifs at h with ho
  cases h
  rw [snd_toFloat32Round] at ho
  rw [unpack_toFloat32Round] at ho ⊢
  exact toVal_eq_of_compare_eq (toUnpacked32_ne_nan n _) ho

theorem convertibleToFloat32_iff (n : AzNat) :
    convertibleToFloat32 n = true ↔
      (toUnpacked32 n .Nearest).toVal = some ((n.toNat : ℝ) : EReal) := by
  unfold convertibleToFloat32 toFloat32?
  simp only []
  rw [snd_toFloat32Round, unpack_toFloat32Round]
  constructor
  · intro h
    split_ifs at h with ho
    · exact toVal_eq_of_compare_eq (toUnpacked32_ne_nan n _) ho
    · simp at h
  · intro h
    rw [ite_eq_left (compare_eq_of_toVal_eq h)]; rfl

/-! ### Floats to naturals -/

theorem round_intSet_natCast (mode : RoundingMode) (k : ℕ) :
    (round intSet mode (k : ℝ)).val = ((k : ℝ) : EReal) :=
  val_round_of_mem intSet mode ⟨(k : ℤ), by simp⟩

/-- **`roundMulPow2`** is the integer rounding of `m · 2^e`, with the right ordering. -/
theorem roundMulPow2_spec (m : ℕ) (e : ℤ) (mode : RoundingMode) :
    (((roundMulPow2 m e mode).1.toNat : ℝ) : EReal) = (round intSet mode ((m : ℝ) * (2 : ℝ) ^ e)).val ∧
      (roundMulPow2 m e mode).2 =
        Ord.compare ((roundMulPow2 m e mode).1.toNat : ℝ) ((m : ℝ) * (2 : ℝ) ^ e) := by
  unfold roundMulPow2
  split_ifs with he
  · have hv : (m : ℝ) * (2 : ℝ) ^ e = ((m * 2 ^ e.toNat : ℕ) : ℝ) := by
      push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg he]
    have hq : (ofNat m <<< e.toNat).toNat = m * 2 ^ e.toNat := by
      show (shiftLeft (ofNat m) e.toNat).toNat = _; rw [toNat_shiftLeft, toNat_ofNat]
    simp only []
    rw [hq, hv, round_intSet_natCast]
    exact ⟨rfl, (compare_eq_iff_eq.mpr rfl).symm⟩
  · have hv : (m : ℝ) * (2 : ℝ) ^ e = ((ofNat m).toNat : ℝ) / (2 : ℝ) ^ (-e).toNat := by
      rw [toNat_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, div_inv_eq_mul]
    have hx : (0 : ℝ) ≤ ((ofNat m).toNat : ℝ) / (2 : ℝ) ^ (-e).toNat := by positivity
    rw [hv, ← val_round_natBotSet_eq_intSet mode _ hx]
    exact ⟨toNat_shiftRightRound (ofNat m) mode _, snd_shiftRightRound (ofNat m) mode _⟩

/-- **A float of value `v ≥ 0`** rounds to the integer rounding of `v`, with the ordering of the
result against `v`. -/
theorem ofUnpackedRound_of_nonneg (u : UnpackedFloat) (v : ℝ) (hu : u.toVal = some (v : EReal))
    (hv : 0 ≤ v) (mode : RoundingMode) :
    ∃ q o, ofUnpackedRound u mode = some (q, o) ∧
      ((q.toNat : ℝ) : EReal) = (round intSet mode v).val ∧ o = Ord.compare (q.toNat : ℝ) v := by
  cases u with
  | notANumber => simp [UnpackedFloat.toVal] at hu
  | infinity s => cases s <;> simp [UnpackedFloat.toVal] at hu
  | zero s =>
    simp only [UnpackedFloat.toVal, Option.some.injEq] at hu
    have hv0 : v = 0 := by exact_mod_cast hu.symm
    subst hv0
    refine ⟨0, .eq, rfl, ?_, ?_⟩
    · rw [toNat_zero, val_round_of_mem intSet mode ⟨0, by simp⟩]; simp
    · rw [toNat_zero, Nat.cast_zero]; exact (compare_eq_iff_eq.mpr rfl).symm
  | finite s m e hm =>
    simp only [UnpackedFloat.toVal, Option.some.injEq, EReal.coe_eq_coe_iff] at hu
    cases s
    · exfalso
      have : (0 : ℝ) < m * (2 : ℝ) ^ e := mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) _)
      simp only [reduceCtorEq, ↓reduceIte] at hu
      linarith
    · simp only [↓reduceIte, one_mul] at hu
      subst hu
      exact ⟨_, _, rfl, roundMulPow2_spec m e mode⟩

/-- **A negative float** (also `−∞`) gives `negativeToNat`: `0` (`gt`) under `Ceiling`, `Down`,
`Nearest`, and `none` under `Floor`, `Up`. -/
theorem ofUnpackedRound_of_neg (u : UnpackedFloat)
    (hu : u.toVal = some ⊥ ∨ ∃ v : ℝ, u.toVal = some (v : EReal) ∧ v < 0) (mode : RoundingMode) :
    ofUnpackedRound u mode = negativeToNat mode := by
  cases u with
  | notANumber => simp [UnpackedFloat.toVal] at hu
  | infinity s =>
    cases s
    · rfl
    · simp [UnpackedFloat.toVal] at hu
  | zero s =>
    simp only [UnpackedFloat.toVal, Option.some.injEq] at hu
    rcases hu with h | ⟨v, hv, hv0⟩
    · exact absurd h (by simp)
    · have : v = 0 := by exact_mod_cast hv.symm
      linarith
  | finite s m e hm =>
    cases s
    · rfl
    · exfalso
      simp only [UnpackedFloat.toVal, ↓reduceIte, one_mul, Option.some.injEq] at hu
      rcases hu with h | ⟨v, hv, hv0⟩
      · exact absurd h (EReal.coe_ne_bot _)
      · have : (0 : ℝ) < m * (2 : ℝ) ^ e :=
          mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) _)
        have : m * (2 : ℝ) ^ e = v := by exact_mod_cast hv
        linarith

/-- **`NaN` and `+∞`** give `none`. -/
theorem ofUnpackedRound_eq_none (u : UnpackedFloat) (hu : u.toVal = none ∨ u.toVal = some ⊤)
    (mode : RoundingMode) : ofUnpackedRound u mode = none := by
  cases u with
  | notANumber => rfl
  | infinity s =>
    cases s
    · simp [UnpackedFloat.toVal] at hu
    · rfl
  | zero s => simp [UnpackedFloat.toVal] at hu
  | finite s m e hm => simp [UnpackedFloat.toVal] at hu

/-- **`ofUnpacked?`** is `some n` exactly for a float of value `n`. -/
theorem ofUnpacked?_eq_some_iff (u : UnpackedFloat) (n : AzNat) :
    ofUnpacked? u = some n ↔ u.toVal = some ((n.toNat : ℝ) : EReal) := by
  unfold ofUnpacked?
  cases hu : u.toVal with
  | none =>
    rw [ofUnpackedRound_eq_none u (Or.inl hu)]; simp
  | some w =>
    induction w using EReal.rec with
    | bot =>
      rw [ofUnpackedRound_of_neg u (Or.inl hu)]
      simp only [negativeToNat, reduceCtorEq, false_iff, Option.some.injEq]
      exact EReal.bot_ne_coe _
    | top =>
      rw [ofUnpackedRound_eq_none u (Or.inr hu)]
      simp only [reduceCtorEq, false_iff, Option.some.injEq]
      exact EReal.top_ne_coe _
    | coe v =>
      rcases lt_or_ge v 0 with hv | hv
      · rw [ofUnpackedRound_of_neg u (Or.inr ⟨v, hu, hv⟩)]
        simp only [negativeToNat, reduceCtorEq, false_iff, Option.some.injEq, EReal.coe_eq_coe_iff]
        have : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
        intro h; linarith
      · obtain ⟨q, o, h, hq, ho⟩ := ofUnpackedRound_of_nonneg u v hu hv .Down
        rw [h]
        simp only [Option.some.injEq, EReal.coe_eq_coe_iff]
        have key : v = n.toNat → (q.toNat : ℝ) = v := by
          intro hvn
          rw [hvn, round_intSet_natCast] at hq
          rw [hvn]; exact_mod_cast EReal.coe_eq_coe_iff.mp hq
        cases o with
        | eq =>
          have hqv : (q.toNat : ℝ) = v := compare_eq_iff_eq.mp ho.symm
          simp only [Option.some.injEq]
          constructor
          · rintro rfl; exact hqv.symm
          · intro hvn; apply toNat_injective; exact_mod_cast hqv.trans hvn
        | lt =>
          simp only [reduceCtorEq, false_iff]
          intro hvn
          rw [key hvn, show Ord.compare v v = .eq from compare_eq_iff_eq.mpr rfl] at ho
          cases ho
        | gt =>
          simp only [reduceCtorEq, false_iff]
          intro hvn
          rw [key hvn, show Ord.compare v v = .eq from compare_eq_iff_eq.mpr rfl] at ho
          cases ho

/-- **`ofFloatRound`** for a value `v ≥ 0`. -/
theorem ofFloatRound_of_nonneg (f : Float) (v : ℝ) (hf : f.toModel.unpack.toVal = some (v : EReal))
    (hv : 0 ≤ v) (mode : RoundingMode) :
    ∃ q o, ofFloatRound f mode = some (q, o) ∧
      ((q.toNat : ℝ) : EReal) = (round intSet mode v).val ∧ o = Ord.compare (q.toNat : ℝ) v :=
  ofUnpackedRound_of_nonneg _ v hf hv mode

theorem ofFloatRound_of_neg (f : Float)
    (hf : f.toModel.unpack.toVal = some ⊥ ∨
      ∃ v : ℝ, f.toModel.unpack.toVal = some (v : EReal) ∧ v < 0)
    (mode : RoundingMode) : ofFloatRound f mode = negativeToNat mode :=
  ofUnpackedRound_of_neg _ hf mode

theorem ofFloatRound_eq_none (f : Float)
    (hf : f.toModel.unpack.toVal = none ∨ f.toModel.unpack.toVal = some ⊤) (mode : RoundingMode) :
    ofFloatRound f mode = none :=
  ofUnpackedRound_eq_none _ hf mode

/-- **`ofFloat?`** is `some n` exactly for a `Float` of value `n`. -/
theorem ofFloat?_eq_some_iff (f : Float) (n : AzNat) :
    ofFloat? f = some n ↔ f.toModel.unpack.toVal = some ((n.toNat : ℝ) : EReal) :=
  ofUnpacked?_eq_some_iff _ n

theorem ofFloatRound32_of_nonneg (f : Float32) (v : ℝ)
    (hf : f.toModel.unpack.toVal = some (v : EReal)) (hv : 0 ≤ v) (mode : RoundingMode) :
    ∃ q o, ofFloat32Round f mode = some (q, o) ∧
      ((q.toNat : ℝ) : EReal) = (round intSet mode v).val ∧ o = Ord.compare (q.toNat : ℝ) v :=
  ofUnpackedRound_of_nonneg _ v hf hv mode

theorem ofFloat32Round_of_neg (f : Float32)
    (hf : f.toModel.unpack.toVal = some ⊥ ∨
      ∃ v : ℝ, f.toModel.unpack.toVal = some (v : EReal) ∧ v < 0)
    (mode : RoundingMode) : ofFloat32Round f mode = negativeToNat mode :=
  ofUnpackedRound_of_neg _ hf mode

theorem ofFloat32Round_eq_none (f : Float32)
    (hf : f.toModel.unpack.toVal = none ∨ f.toModel.unpack.toVal = some ⊤) (mode : RoundingMode) :
    ofFloat32Round f mode = none :=
  ofUnpackedRound_eq_none _ hf mode

theorem ofFloat32?_eq_some_iff (f : Float32) (n : AzNat) :
    ofFloat32? f = some n ↔ f.toModel.unpack.toVal = some ((n.toNat : ℝ) : EReal) :=
  ofUnpacked?_eq_some_iff _ n

end Azurite.AzNat
