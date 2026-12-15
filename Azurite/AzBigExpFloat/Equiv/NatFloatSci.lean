/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.NatFloat
public import Azurite.AzNat.Equiv.ConversionChecked
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Correctness of the scientific mantissa and exponent of an `AzNat`

* `sciRoundCore_spec`: `n` rounded to `p` bits is `m · 2^(e − (p − 1))` with
  `2^(p−1) ≤ m < 2^p`, and the ordering compares it with `n`.
* `sciMantissaAndExponentRound_spec`: the `Float` mantissa `M` lies in `[1, 2)`,
  `M · 2^e = round (precisionSet 2 53) mode n`, and the ordering compares it with `n`; `none`
  exactly for `n = 0`. `sciMantissaAndExponentRound32_spec` for `Float32`.
* `ofSciUnpackedRound_spec`: for a mantissa of value `M ∈ [1, 2)` the result is the integer
  rounding of `M · 2^e`; `ofSciUnpackedRound_eq_none`: `none` for any other mantissa.
-/

namespace Azurite.AzNat

open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat (Sign)
open RoundingTarget AzBigExpFloat

theorem natCast_bounds_size (m : ℕ) (hm : 0 < m) :
    (2 : ℝ) ^ ((m.size : ℤ) - 1) ≤ m ∧ (m : ℝ) < (2 : ℝ) ^ (m.size : ℤ) := by
  have hs : 1 ≤ m.size := Nat.size_pos.mpr hm
  have hlo : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.mp (by omega)
  have hhi : m < 2 ^ m.size := Nat.lt_size_self m
  constructor
  · rw [show ((m.size : ℤ) - 1) = ((m.size - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    exact_mod_cast hlo
  · rw [zpow_natCast]; exact_mod_cast hhi

theorem precScale_natCast (n : AzNat) (hn : 0 < n.toNat) (p : ℕ) :
    precScale 2 p (n.toNat : ℝ) = (2 : ℝ) ^ ((n.size : ℤ) - p) := by
  unfold precScale
  have hs : 1 ≤ n.toNat.size := Nat.size_pos.mpr hn
  have hlog : Int.log 2 |(n.toNat : ℝ)| = (n.size : ℤ) - 1 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Int.log_natCast, ← size_toNat]
    have : Nat.log 2 n.toNat = n.toNat.size - 1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
      exact ⟨Nat.lt_size.mp (by omega), by rw [Nat.sub_add_cancel hs]; exact Nat.lt_size_self _⟩
    rw [this]; omega
  push_cast
  rw [hlog]; congr 1; ring

theorem size_eq_succ_iff (r : AzNat) (p : ℕ) (hr : r.toNat ≤ 2 ^ p) :
    r.size = p + 1 ↔ r.toNat = 2 ^ p := by
  have h1 := size_le_iff_lt_two_pow r p
  have h2 : r.size ≤ p + 1 := (size_le_iff_lt_two_pow r (p + 1)).mpr
    (lt_of_le_of_lt hr (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  constructor
  · intro h; have : ¬ r.toNat < 2 ^ p := fun h' => by have := h1.mpr h'; omega
    omega
  · intro h; have : ¬ r.size ≤ p := fun h' => by have := h1.mp h'; omega
    omega

/-- **The rounding step of `sciRoundCore`**: the rounded significand `r` is the integer rounding
of `n / 2^(s − p)` (`s` the bit length), with the ordering against it. -/
theorem sciRound_step (n : AzNat) (hn : 0 < n.toNat) (p : ℕ) (mode : RoundingMode) :
    let r := if n.size ≤ p then (n <<< (p - n.size), Ordering.eq)
      else n.shiftRightRound mode (n.size - p)
    ((r.1.toNat : ℤ) = toInt (round intSet mode ((n.toNat : ℝ) / (2 : ℝ) ^ ((n.size : ℤ) - p)))) ∧
      r.2 = Ord.compare (r.1.toNat : ℝ) ((n.toNat : ℝ) / (2 : ℝ) ^ ((n.size : ℤ) - p)) := by
  intro r
  by_cases hs : n.size ≤ p
  · have hr : r = (n <<< (p - n.size), Ordering.eq) := ite_eq_left hs
    have hq : (n <<< (p - n.size)).toNat = n.toNat * 2 ^ (p - n.size) := by
      show (shiftLeft n _).toNat = _; rw [toNat_shiftLeft]
    have hy : (n.toNat : ℝ) / (2 : ℝ) ^ ((n.size : ℤ) - p) = ((n.toNat * 2 ^ (p - n.size) : ℕ) : ℝ) := by
      rw [show ((n.size : ℤ) - p) = -((p - n.size : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        div_inv_eq_mul]
      push_cast; ring
    rw [hr, hy, hq]
    refine ⟨?_, (compare_eq_iff_eq.mpr rfl).symm⟩
    rw [show ((n.toNat * 2 ^ (p - n.size) : ℕ) : ℝ) = (((n.toNat * 2 ^ (p - n.size) : ℕ) : ℤ) : ℝ)
      by push_cast; rfl, toInt_round_intCast]
  · have hr : r = n.shiftRightRound mode (n.size - p) := ite_eq_right hs
    have hy : (n.toNat : ℝ) / (2 : ℝ) ^ ((n.size : ℤ) - p) = (n.toNat : ℝ) / (2 : ℝ) ^ (n.size - p) := by
      rw [show ((n.size : ℤ) - p) = ((n.size - p : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hr, hy]
    refine ⟨?_, snd_shiftRightRound n mode _⟩
    have h1 := toNat_shiftRightRound n mode (n.size - p)
    have hx : (0 : ℝ) ≤ (n.toNat : ℝ) / (2 : ℝ) ^ (n.size - p) := by positivity
    rw [val_round_natBotSet_eq_intSet mode _ hx, ← toInt_spec] at h1
    have h3 := EReal.coe_eq_coe_iff.mp h1
    exact_mod_cast h3

/-- **`sciRoundCore`**: `n` rounded to `p` bits is `m · 2^(e − (p − 1))` with
`2^(p−1) ≤ m < 2^p`. -/
theorem sciRoundCore_spec (n : AzNat) (hn : 0 < n.toNat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    2 ^ (p - 1) ≤ (sciRoundCore n p mode).1.toNat ∧ (sciRoundCore n p mode).1.toNat < 2 ^ p ∧
      (round (precisionSet 2 p) mode (n.toNat : ℝ)).val =
        ((((sciRoundCore n p mode).1.toNat : ℝ) *
          (2 : ℝ) ^ (((sciRoundCore n p mode).2.1 : ℤ) - (p - 1 : ℕ)) : ℝ) : EReal) ∧
      (sciRoundCore n p mode).2.2 = Ord.compare (((sciRoundCore n p mode).1.toNat : ℝ) *
          (2 : ℝ) ^ (((sciRoundCore n p mode).2.1 : ℤ) - (p - 1 : ℕ))) (n.toNat : ℝ) := by
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  obtain ⟨hr, ho⟩ := sciRound_step n hn p mode
  unfold sciRoundCore
  simp only []
  generalize hR : (if n.size ≤ p then (n <<< (p - n.size), Ordering.eq)
      else n.shiftRightRound mode (n.size - p)) = r at hr ho
  have hs : 1 ≤ n.size := by rw [← size_toNat]; exact Nat.size_pos.mpr hn
  have hscale := precScale_natCast n hn p
  set y := (n.toNat : ℝ) / (2 : ℝ) ^ ((n.size : ℤ) - p) with hy
  have h2s : (0 : ℝ) < (2 : ℝ) ^ ((n.size : ℤ) - p) := zpow_pos (by norm_num) _
  have hn0 : (n.toNat : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- `y ∈ [2^(p−1), 2^p)`
  obtain ⟨hnlo, hnhi⟩ := natCast_bounds_size n.toNat hn
  rw [size_toNat] at hnlo hnhi
  have hylo : (2 : ℝ) ^ ((p : ℤ) - 1) ≤ |y| := by
    rw [abs_of_nonneg (by positivity), hy, le_div_iff₀ h2s, ← zpow_add₀ two_ne_zero]
    convert hnlo using 2; ring
  have hyhi : |y| < (2 : ℝ) ^ (p : ℤ) := by
    rw [abs_of_nonneg (by positivity), hy, div_lt_iff₀ h2s, ← zpow_add₀ two_ne_zero]
    convert hnhi using 2; ring
  obtain ⟨hb1, hb2⟩ := abs_toInt_round_bounds p (by omega) mode y hylo (by exact_mod_cast hyhi)
  rw [← hr, abs_of_nonneg (by positivity)] at hb1 hb2
  have hr1 : 2 ^ (p - 1) ≤ r.1.toNat := by exact_mod_cast hb1
  have hr2 : r.1.toNat ≤ 2 ^ p := by exact_mod_cast hb2
  have hval : (round (precisionSet 2 p) mode (n.toNat : ℝ)).val =
      (((r.1.toNat : ℝ) * (2 : ℝ) ^ ((n.size : ℤ) - p) : ℝ) : EReal) := by
    rw [val_round_precisionSet mode _ hn0, hscale, ← hy, ← hr]; push_cast; rfl
  have hord : r.2 = Ord.compare ((r.1.toNat : ℝ) * (2 : ℝ) ^ ((n.size : ℤ) - p)) (n.toNat : ℝ) := by
    rw [ho, ← compare_mul_pos _ _ _ h2s, hy, div_mul_cancel₀ _ h2s.ne']
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  by_cases hc : r.1.size = p + 1
  · have hpow : r.1.toNat = 2 ^ p := (size_eq_succ_iff r.1 p hr2).mp hc
    rw [ite_eq_left hc]
    simp only []
    have hsh : (r.1 >>> 1).toNat = 2 ^ (p - 1) := by
      show (shiftRight r.1 1).toNat = _
      rw [toNat_shiftRight, hpow, show p = (p - 1) + 1 by omega, pow_succ]; simp
    have hv : ((2 ^ (p - 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((n.size : ℤ) - ((p - 1 : ℕ) : ℤ)) =
        (r.1.toNat : ℝ) * (2 : ℝ) ^ ((n.size : ℤ) - p) := by
      rw [hpow, hp1]
      push_cast
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; omega
    rw [hsh, hv]
    exact ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (by omega), hval, hord⟩
  · have hlt : r.1.toNat < 2 ^ p := by
      rcases lt_or_eq_of_le hr2 with h | h
      · exact h
      · exact absurd ((size_eq_succ_iff r.1 p hr2).mpr h) hc
    rw [ite_eq_right hc]
    simp only []
    have hv : (2 : ℝ) ^ (((n.size - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ ((n.size : ℤ) - p) := by
      congr 1; omega
    rw [hv]
    exact ⟨hr1, hlt, hval, hord⟩

/-! ### The `Float` mantissa -/

theorem sciUnpacked_eq (m : AzNat) (p : ℕ) (hp64 : p ≤ 64)
    (hm : 2 ^ (p - 1) ≤ m.toNat) (hm2 : m.toNat < 2 ^ p) :
    ∃ h, sciUnpacked m p = .finite .positive m.toNat (-((p : ℤ) - 1)) h := by
  have hpos : 0 < m.toNat := lt_of_lt_of_le (Nat.two_pow_pos _) hm
  have hsm : smallToNat m = m.toNat :=
    smallToNat_eq m (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by norm_num) hp64))
  refine ⟨hpos, ?_⟩
  unfold sciUnpacked
  simp only []
  rw [dite_eq_left (by rw [hsm]; exact hpos)]
  simp [hsm]

theorem toVal_sciUnpacked (m : AzNat) (p : ℕ) (hp64 : p ≤ 64)
    (hm : 2 ^ (p - 1) ≤ m.toNat) (hm2 : m.toNat < 2 ^ p) :
    (sciUnpacked m p).toVal = some (((m.toNat : ℝ) * (2 : ℝ) ^ (-((p : ℤ) - 1)) : ℝ) : EReal) := by
  obtain ⟨h, he⟩ := sciUnpacked_eq m p hp64 hm hm2
  rw [he]
  simp [UnpackedFloat.toVal]

theorem mantissa_bounds (m : ℕ) (p : ℕ) (hp : 1 ≤ p) (hm : 2 ^ (p - 1) ≤ m) (hm2 : m < 2 ^ p) :
    1 ≤ (m : ℝ) * (2 : ℝ) ^ (-((p : ℤ) - 1)) ∧ (m : ℝ) * (2 : ℝ) ^ (-((p : ℤ) - 1)) < 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((p : ℤ) - 1) := zpow_pos (by norm_num) _
  have hpe : (2 : ℝ) ^ ((p : ℤ) - 1) = ((2 ^ (p - 1) : ℕ) : ℝ) := by
    rw [show ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; rfl
  rw [zpow_neg, ← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ h2, one_mul, hpe]; exact_mod_cast hm
  · rw [div_lt_iff₀ h2, hpe]
    have : m < 2 * 2 ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp]; exact hm2
    exact_mod_cast this

/-- The common shape of both specifications: `M · 2^e` with `M = m · 2^-(p−1)`. -/
theorem sci_value (m : ℕ) (p e : ℕ) (hp : 1 ≤ p) :
    ((m : ℝ) * (2 : ℝ) ^ (-((p : ℤ) - 1))) * (2 : ℝ) ^ e =
      (m : ℝ) * (2 : ℝ) ^ ((e : ℤ) - (p - 1 : ℕ)) := by
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) e, ← zpow_add₀ two_ne_zero]
  congr 2; omega

/-- **`sciMantissaAndExponentRound`**: the mantissa `M ∈ [1, 2)`, `M · 2^e` is the 53-bit
rounding of `n`, and the ordering compares it with `n`. -/
theorem sciMantissaAndExponentRound_spec (n : AzNat) (hn : 0 < n.toNat) (mode : RoundingMode) :
    ∃ m e o, sciMantissaAndExponentRound n mode = some (m, e, o) ∧
      ∃ M : ℝ, m.toModel.unpack.toVal = some (M : EReal) ∧ 1 ≤ M ∧ M < 2 ∧
        (round (precisionSet 2 53) mode (n.toNat : ℝ)).val = ((M * 2 ^ e : ℝ) : EReal) ∧
        o = Ord.compare (M * 2 ^ e) (n.toNat : ℝ) := by
  obtain ⟨h1, h2, hv, ho⟩ := sciRoundCore_spec n hn 53 mode
  have hne : n.limbs.size ≠ 0 := fun h => by
    rw [(toNat_eq_zero_iff n).mpr h] at hn; omega
  have hdef : sciMantissaAndExponentRound n mode =
      some (Float.ofModel (Float.Model.pack (sciUnpacked (sciRoundCore n 53 mode).1 53)),
        (sciRoundCore n 53 mode).2.1, (sciRoundCore n 53 mode).2.2) := by
    unfold sciMantissaAndExponentRound; rw [ite_eq_right hne]
  refine ⟨_, _, _, hdef, ?_⟩
  have hb : (sciUnpacked (sciRoundCore n 53 mode).1 53).Binary64 := by
    obtain ⟨h, he⟩ := sciUnpacked_eq (sciRoundCore n 53 mode).1 53 (by norm_num) h1 h2
    rw [he]; left; exact ⟨h1, h2, by norm_num, by norm_num⟩
  have hun : (Float.ofModel (Float.Model.pack (sciUnpacked (sciRoundCore n 53 mode).1 53))).toModel.unpack
      = sciUnpacked (sciRoundCore n 53 mode).1 53 := model_unpack_pack _ hb
  obtain ⟨hM1, hM2⟩ := mantissa_bounds _ 53 (by norm_num) h1 h2
  refine ⟨_, by rw [hun, toVal_sciUnpacked _ 53 (by norm_num) h1 h2], hM1, hM2, ?_, ?_⟩
  · rw [hv, sci_value _ 53 _ (by norm_num)]
  · rw [ho, sci_value _ 53 _ (by norm_num)]

/-- `sciMantissaAndExponentRound` is `none` exactly for `0`. -/
theorem sciMantissaAndExponentRound_zero (mode : RoundingMode) :
    sciMantissaAndExponentRound 0 mode = none := rfl

/-- **`sciMantissaAndExponentRound32`**: the same with a `Float32` mantissa and 24 bits. -/
theorem sciMantissaAndExponentRound32_spec (n : AzNat) (hn : 0 < n.toNat) (mode : RoundingMode) :
    ∃ m e o, sciMantissaAndExponentRound32 n mode = some (m, e, o) ∧
      ∃ M : ℝ, m.toModel.unpack.toVal = some (M : EReal) ∧ 1 ≤ M ∧ M < 2 ∧
        (round (precisionSet 2 24) mode (n.toNat : ℝ)).val = ((M * 2 ^ e : ℝ) : EReal) ∧
        o = Ord.compare (M * 2 ^ e) (n.toNat : ℝ) := by
  obtain ⟨h1, h2, hv, ho⟩ := sciRoundCore_spec n hn 24 mode
  have hne : n.limbs.size ≠ 0 := fun h => by
    rw [(toNat_eq_zero_iff n).mpr h] at hn; omega
  have hdef : sciMantissaAndExponentRound32 n mode =
      some (Float32.ofModel (Float32.Model.pack (sciUnpacked (sciRoundCore n 24 mode).1 24)),
        (sciRoundCore n 24 mode).2.1, (sciRoundCore n 24 mode).2.2) := by
    unfold sciMantissaAndExponentRound32; rw [ite_eq_right hne]
  refine ⟨_, _, _, hdef, ?_⟩
  have hb : (sciUnpacked (sciRoundCore n 24 mode).1 24).Binary32 := by
    obtain ⟨h, he⟩ := sciUnpacked_eq (sciRoundCore n 24 mode).1 24 (by norm_num) h1 h2
    rw [he]; left; exact ⟨h1, h2, by norm_num, by norm_num⟩
  have hun : (Float32.ofModel (Float32.Model.pack
      (sciUnpacked (sciRoundCore n 24 mode).1 24))).toModel.unpack
      = sciUnpacked (sciRoundCore n 24 mode).1 24 := model_unpack_pack32 _ hb
  obtain ⟨hM1, hM2⟩ := mantissa_bounds _ 24 (by norm_num) h1 h2
  refine ⟨_, by rw [hun, toVal_sciUnpacked _ 24 (by norm_num) h1 h2], hM1, hM2, ?_, ?_⟩
  · rw [hv, sci_value _ 24 _ (by norm_num)]
  · rw [ho, sci_value _ 24 _ (by norm_num)]

theorem sciMantissaAndExponentRound32_zero (mode : RoundingMode) :
    sciMantissaAndExponentRound32 0 mode = none := rfl

/-! ### From a scientific mantissa -/

theorem size_ofNat_eq (m : ℕ) : (ofNat m).size = m.size := by
  rw [← size_toNat, toNat_ofNat]

/-- **`ofSciUnpackedRound`**: for a mantissa of value `M ∈ [1, 2)` the result is the integer
rounding of `M · 2^E`, with the ordering against it. -/
theorem ofSciUnpackedRound_spec (u : UnpackedFloat) (M : ℝ) (hu : u.toVal = some (M : EReal))
    (h1 : 1 ≤ M) (h2 : M < 2) (E : ℕ) (mode : RoundingMode) :
    ∃ q o, ofSciUnpackedRound u E mode = some (q, o) ∧
      ((q.toNat : ℝ) : EReal) = (round intSet mode (M * 2 ^ E)).val ∧
      o = Ord.compare (q.toNat : ℝ) (M * 2 ^ E) := by
  cases u with
  | notANumber => simp [UnpackedFloat.toVal] at hu
  | infinity s => cases s <;> simp [UnpackedFloat.toVal] at hu
  | zero s =>
    simp only [UnpackedFloat.toVal, Option.some.injEq] at hu
    have : M = 0 := by exact_mod_cast hu.symm
    linarith
  | finite s m e hm =>
    simp only [UnpackedFloat.toVal, Option.some.injEq, EReal.coe_eq_coe_iff] at hu
    have hpos : (0 : ℝ) < m * (2 : ℝ) ^ e := mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) _)
    cases s
    · simp only [reduceCtorEq, ↓reduceIte] at hu; linarith
    · simp only [↓reduceIte, one_mul] at hu
      obtain ⟨hb1, hb2⟩ := natCast_bounds_size m hm
      have hlo : (2 : ℝ) ^ ((m.size : ℤ) - 1 + e) ≤ M := by
        rw [zpow_add₀ two_ne_zero, ← hu]
        exact mul_le_mul_of_nonneg_right hb1 (zpow_nonneg (by norm_num) _)
      have hhi : M < (2 : ℝ) ^ ((m.size : ℤ) + e) := by
        rw [zpow_add₀ two_ne_zero, ← hu]
        exact mul_lt_mul_of_pos_right hb2 (zpow_pos (by norm_num) _)
      have ha : (0 : ℤ) < m.size + e := by
        have : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ ((m.size : ℤ) + e) := by rw [zpow_zero]; linarith
        exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
      have hb : (m.size : ℤ) - 1 + e < 1 := by
        have : (2 : ℝ) ^ ((m.size : ℤ) - 1 + e) < (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; linarith
        exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
      have hk : ((ofNat m).size : ℤ) + e = 1 := by rw [size_ofNat_eq]; omega
      have hdef : ofSciUnpackedRound (.finite .positive m e hm) E mode =
          some (roundMulPow2 m (e + E) mode) := by
        show (if Sign.positive = .positive ∧ ((ofNat m).size : ℤ) + e = 1 then
          some (roundMulPow2 m (e + E) mode) else none) = _
        rw [ite_eq_left ⟨rfl, hk⟩]
      have hval : (m : ℝ) * (2 : ℝ) ^ (e + (E : ℤ)) = M * 2 ^ E := by
        rw [zpow_add₀ two_ne_zero, zpow_natCast, ← hu, mul_assoc]
      obtain ⟨hq, ho⟩ := roundMulPow2_spec m (e + E) mode
      rw [hval] at hq ho
      exact ⟨_, _, hdef, hq, ho⟩

/-- **`ofSciUnpackedRound` is `none`** for any mantissa whose value is not in `[1, 2)`. -/
theorem ofSciUnpackedRound_eq_none (u : UnpackedFloat) (E : ℕ) (mode : RoundingMode)
    (hu : ¬ ∃ M : ℝ, u.toVal = some (M : EReal) ∧ 1 ≤ M ∧ M < 2) :
    ofSciUnpackedRound u E mode = none := by
  cases u with
  | finite s m e hm =>
    show (if s = .positive ∧ ((ofNat m).size : ℤ) + e = 1 then
      some (roundMulPow2 m (e + E) mode) else none) = none
    rw [ite_eq_right]
    rintro ⟨rfl, hk⟩
    apply hu
    rw [size_ofNat_eq] at hk
    obtain ⟨hb1, hb2⟩ := natCast_bounds_size m hm
    refine ⟨m * (2 : ℝ) ^ e, by simp [UnpackedFloat.toVal], ?_, ?_⟩
    · calc (1 : ℝ) = (2 : ℝ) ^ ((m.size : ℤ) - 1) * (2 : ℝ) ^ e := by
            rw [← zpow_add₀ two_ne_zero, show (m.size : ℤ) - 1 + e = 0 by omega, zpow_zero]
        _ ≤ m * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right hb1 (zpow_nonneg (by norm_num) _)
    · calc (m : ℝ) * (2 : ℝ) ^ e < (2 : ℝ) ^ (m.size : ℤ) * (2 : ℝ) ^ e :=
            mul_lt_mul_of_pos_right hb2 (zpow_pos (by norm_num) _)
        _ = 2 := by
            rw [← zpow_add₀ two_ne_zero, show (m.size : ℤ) + e = 1 by omega, zpow_one]
  | _ => rfl

theorem ofSciMantissaAndExponentRound_spec (f : Float) (M : ℝ)
    (hf : f.toModel.unpack.toVal = some (M : EReal)) (h1 : 1 ≤ M) (h2 : M < 2) (E : ℕ)
    (mode : RoundingMode) :
    ∃ q o, ofSciMantissaAndExponentRound f E mode = some (q, o) ∧
      ((q.toNat : ℝ) : EReal) = (round intSet mode (M * 2 ^ E)).val ∧
      o = Ord.compare (q.toNat : ℝ) (M * 2 ^ E) :=
  ofSciUnpackedRound_spec _ M hf h1 h2 E mode

theorem ofSciMantissaAndExponentRound_eq_none (f : Float) (E : ℕ) (mode : RoundingMode)
    (hf : ¬ ∃ M : ℝ, f.toModel.unpack.toVal = some (M : EReal) ∧ 1 ≤ M ∧ M < 2) :
    ofSciMantissaAndExponentRound f E mode = none :=
  ofSciUnpackedRound_eq_none _ E mode hf

theorem ofSciMantissaAndExponentRound32_spec (f : Float32) (M : ℝ)
    (hf : f.toModel.unpack.toVal = some (M : EReal)) (h1 : 1 ≤ M) (h2 : M < 2) (E : ℕ)
    (mode : RoundingMode) :
    ∃ q o, ofSciMantissaAndExponentRound32 f E mode = some (q, o) ∧
      ((q.toNat : ℝ) : EReal) = (round intSet mode (M * 2 ^ E)).val ∧
      o = Ord.compare (q.toNat : ℝ) (M * 2 ^ E) :=
  ofSciUnpackedRound_spec _ M hf h1 h2 E mode

theorem ofSciMantissaAndExponentRound32_eq_none (f : Float32) (E : ℕ) (mode : RoundingMode)
    (hf : ¬ ∃ M : ℝ, f.toModel.unpack.toVal = some (M : EReal) ∧ 1 ≤ M ∧ M < 2) :
    ofSciMantissaAndExponentRound32 f E mode = none :=
  ofSciUnpackedRound_eq_none _ E mode hf

end Azurite.AzNat
