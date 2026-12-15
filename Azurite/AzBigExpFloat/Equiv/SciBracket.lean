/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.SciBracket
public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.InfiniteToNaN
public import Azurite.AzBigExpFloat.Equiv.DirectedRounding

@[expose] public section

/-!
# The bracket of `n · 10^e`, and Ziv's certificate

* `pow10DirAux_floor`, `pow10DirAux_ceil`, `pow10Bracket_spec`: the directed powers of ten
  bracket `10^e` within the factors `(1 ± 2 · 2^(−w))^(3|e|)`.
* `sciBracket_spec`, `sciApprox_spec`: the bracket encloses `± n · 10^e`, with width at most
  `n · 10^e · sciWidthFactor (3|e| − 1) w` at working precision `w ≥ 2`, which tends to `0`
  (`tendsto_sciWidthFactor`).
* `sci_ne_dyadic`, `sci_not_mem_floatSet`: when `|e|` exceeds `p` plus the bit length of `n`,
  the value `± n · 10^e` is no float of precision `p + 1` (no rounding boundary at precision
  `p`): written as `M · 2^k` with `|M| < 2^(p+1)`, the power `5^|e|` would divide `M` (for
  `e > 0`) or `n` (for `e < 0`), and it is larger than both.
* `sciApprox_isSome_exists`: so Ziv's loop on `sciApprox` terminates
  (`exists_isSome_of_not_mem_threshold`), which makes `ofSciBigRound` free of fuel.
-/

namespace Azurite.AzBigExpFloat

/-- A finite float's precision is positive. -/
theorem pos_of_precision?_eq_some (x : AzBigExpFloat) (P : ℕ) (hP : x.precision? = some P) :
    0 < P := by
  cases x with
  | finite s e p m hv => simp only [precision?, Option.some.injEq] at hP; subst hP; exact hv.pos
  | _ => simp [precision?] at hP

/-! ### Exponents of any size -/

open RoundingTarget in
/-- Rounding a real gives a real, the value of the rounding in `floatSet`. -/
theorem roundVal_real (w : ℕ) [NeZero w] (mode : RoundingMode) (x : ℝ) :
    ∃ y : ℝ, (roundVal w mode (some (x : EReal))).1.toVal = some (y : EReal) ∧
      (y : EReal) = (RoundingTarget.round (floatSet w) mode x).val := by
  have hv := (roundVal_coe w mode x).1
  cases hr : (roundVal w mode (some (x : EReal))).1 with
  | nan => rw [hr] at hv; simp [toVal] at hv
  | infinity s => exact absurd hr (roundVal_coe_not_infinity w mode x s)
  | zero =>
    refine ⟨0, by simp [toVal], ?_⟩
    rw [hr] at hv
    simp only [toVal_zero, Option.some.injEq] at hv
    rw [EReal.coe_zero, hv]
  | finite s e q m h =>
    refine ⟨finiteVal s e m, rfl, ?_⟩
    rw [hr] at hv
    simpa [toVal] using hv

/-! ### Directed powers of ten -/

/-- One squaring rounded down: from `X a^C ≤ h ≤ X`, a product `s` with `h² a ≤ s ≤ h²` is
between `X² a^(2C+1)` and `X²`. -/
theorem floor_sq_step {a X h s : ℝ} {C : ℕ} (ha0 : 0 ≤ a) (hX : 0 ≤ X) (hlo : X * a ^ C ≤ h)
    (hhi : h ≤ X) (hs1 : s ≤ h * h) (hs2 : h * h * a ≤ s) :
    X * X * a ^ (2 * C + 1) ≤ s ∧ s ≤ X * X := by
  have h0 : 0 ≤ X * a ^ C := by positivity
  have hh0 : 0 ≤ h := h0.trans hlo
  have hsq : X * a ^ C * (X * a ^ C) ≤ h * h := mul_le_mul hlo hlo h0 hh0
  refine ⟨?_, hs1.trans (mul_le_mul hhi hhi hh0 hX)⟩
  calc X * X * a ^ (2 * C + 1) = X * a ^ C * (X * a ^ C) * a := by ring
    _ ≤ h * h * a := mul_le_mul_of_nonneg_right hsq ha0
    _ ≤ s := hs2

/-- One squaring rounded up: from `X ≤ h ≤ X b^C`, a product `s` with `h² ≤ s ≤ h² b` is
between `X²` and `X² b^(2C+1)`. -/
theorem ceil_sq_step {b X h s : ℝ} {C : ℕ} (hb0 : 0 ≤ b) (hX : 0 ≤ X) (hlo : X ≤ h)
    (hhi : h ≤ X * b ^ C) (hs1 : h * h ≤ s) (hs2 : s ≤ h * h * b) :
    X * X ≤ s ∧ s ≤ X * X * b ^ (2 * C + 1) := by
  have hh0 : 0 ≤ h := hX.trans hlo
  refine ⟨(mul_le_mul hlo hlo hX hh0).trans hs1, ?_⟩
  have hsq : h * h ≤ X * b ^ C * (X * b ^ C) := mul_le_mul hhi hhi hh0 (hh0.trans hhi)
  calc s ≤ h * h * b := hs2
    _ ≤ X * b ^ C * (X * b ^ C) * b := mul_le_mul_of_nonneg_right hsq hb0
    _ = X * X * b ^ (2 * C + 1) := by ring

/-- A rounding down at precision `w` loses at most the factor `1 − 2 · 2^(−w)`. -/
theorem FloorOf.mul_ge {w : ℕ} {x r : ℝ} (h : FloorOf w x r) :
    x * (1 - 2 * (1 / 2 : ℝ) ^ w) ≤ r := by
  have := h.ge; nlinarith

/-- A rounding up at precision `w` gains at most the factor `1 + 2 · 2^(−w)`. -/
theorem CeilOf.le_mul {w : ℕ} {x r : ℝ} (h : CeilOf w x r) :
    r ≤ x * (1 + 2 * (1 / 2 : ℝ) ^ w) := by
  have := h.2; nlinarith

theorem one_sub_two_half_pow_bounds {w : ℕ} (hw : 2 ≤ w) :
    1 / 2 ≤ 1 - 2 * (1 / 2 : ℝ) ^ w ∧ 1 - 2 * (1 / 2 : ℝ) ^ w ≤ 1 := by
  have h1 : (1 / 2 : ℝ) ^ w ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ w := by positivity
  constructor <;> nlinarith

/-- **The power `10^n` rounded down at every product**: between `10^n (1 − δ)^(3n−1)` and
`10^n`, `δ = 2 · 2^(−w)`. -/
theorem pow10DirAux_floor (w : ℕ) [NeZero w] (hw : 2 ≤ w) :
    ∀ (fuel : ℕ) (n : AzNat), n.toNat < 2 ^ fuel →
      ∃ r : ℝ, (pow10DirAux w .Floor fuel n).toVal = some (r : EReal) ∧
        (10 : ℝ) ^ n.toNat * (1 - 2 * (1 / 2 : ℝ) ^ w) ^ (3 * n.toNat - 1) ≤ r ∧
        r ≤ (10 : ℝ) ^ n.toNat
  | 0, n, hn => by
    rw [pow_zero, Nat.lt_one_iff] at hn
    refine ⟨1, by rw [pow10DirAux]; exact toVal_one', ?_, ?_⟩ <;> simp [hn]
  | fuel + 1, n, hn => by
    obtain ⟨ha1, ha2⟩ := one_sub_two_half_pow_bounds hw
    set a : ℝ := 1 - 2 * (1 / 2 : ℝ) ^ w with ha
    have ha0 : 0 ≤ a := by linarith
    rw [pow10DirAux]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0]
      refine ⟨1, toVal_one', ?_, ?_⟩ <;> simp [h0, AzNat.toNat_zero]
    rw [ite_eq_right h0]
    have hn0 : n.toNat ≠ 0 := fun h => h0 (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
    set m := n.toNat / 2 with hm
    have hsh : (n.shiftRight 1).toNat = m := by rw [AzNat.toNat_shiftRight, pow_one]
    obtain ⟨h, hh, hlo, hhi⟩ := pow10DirAux_floor w hw fuel (n.shiftRight 1)
      (by rw [hsh, pow_succ] at *; omega)
    rw [hsh] at hlo hhi
    have hX : (0 : ℝ) ≤ 10 ^ m := by positivity
    have hh0 : 0 ≤ h := (by positivity : (0 : ℝ) ≤ 10 ^ m * a ^ (3 * m - 1)).trans hlo
    obtain ⟨sv, hsv, hsf⟩ := mulFloor_err hh hh w (mul_nonneg hh0 hh0)
    obtain ⟨hs1, hs2⟩ := floor_sq_step ha0 hX hlo hhi hsf.le hsf.mul_ge
    have hX2 : (10 : ℝ) ^ m * 10 ^ m = 10 ^ (2 * m) := by ring
    rw [hX2] at hs1 hs2
    by_cases ho : n.isOdd = true
    · rw [ite_eq_left ho]
      have hodd : n.toNat = 2 * m + 1 := by
        have := (AzNat.isOdd_iff n).mp ho; rw [Nat.odd_iff] at this; omega
      have hs0 : 0 ≤ sv := hsf.nonneg
      obtain ⟨r, hr, hrf⟩ := mulFloor_err hsv (toVal_ofAzNat (AzNat.ofNat 10)) w
        (mul_nonneg hs0 (Nat.cast_nonneg _))
      rw [AzNat.toNat_ofNat] at hrf
      refine ⟨r, hr, ?_, ?_⟩
      · have h1 := hrf.mul_ge
        rw [hodd]
        calc (10 : ℝ) ^ (2 * m + 1) * a ^ (3 * (2 * m + 1) - 1)
            ≤ 10 ^ (2 * m) * a ^ (2 * (3 * m - 1) + 1) * 10 * a := by
              have : a ^ (3 * (2 * m + 1) - 1) ≤ a ^ (2 * (3 * m - 1) + 1 + 1) :=
                pow_le_pow_of_le_one ha0 ha2 (by omega)
              calc (10 : ℝ) ^ (2 * m + 1) * a ^ (3 * (2 * m + 1) - 1)
                  ≤ 10 ^ (2 * m + 1) * a ^ (2 * (3 * m - 1) + 1 + 1) :=
                    mul_le_mul_of_nonneg_left this (by positivity)
                _ = _ := by ring
          _ ≤ sv * 10 * a := by
              have := mul_le_mul_of_nonneg_right hs1 (by norm_num : (0 : ℝ) ≤ 10)
              exact mul_le_mul_of_nonneg_right this ha0
          _ ≤ r := by push_cast at h1; linarith
      · rw [hodd, pow_succ]
        have := hrf.le; push_cast at this
        nlinarith
    · rw [ite_eq_right ho]
      have heven : n.toNat = 2 * m := by
        have : ¬ Odd n.toNat := fun h => ho ((AzNat.isOdd_iff n).mpr h)
        rw [Nat.not_odd_iff] at this; omega
      refine ⟨sv, hsv, ?_, by rw [heven]; exact hs2⟩
      rw [heven]
      calc (10 : ℝ) ^ (2 * m) * a ^ (3 * (2 * m) - 1)
          ≤ 10 ^ (2 * m) * a ^ (2 * (3 * m - 1) + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0 ha2 (by omega)) (by positivity)
        _ ≤ sv := hs1

/-- **The power `10^n` rounded up at every product**: between `10^n` and `10^n (1 + δ)^(3n−1)`,
`δ = 2 · 2^(−w)`. -/
theorem pow10DirAux_ceil (w : ℕ) [NeZero w] :
    ∀ (fuel : ℕ) (n : AzNat), n.toNat < 2 ^ fuel →
      ∃ r : ℝ, (pow10DirAux w .Ceiling fuel n).toVal = some (r : EReal) ∧
        (10 : ℝ) ^ n.toNat ≤ r ∧
        r ≤ (10 : ℝ) ^ n.toNat * (1 + 2 * (1 / 2 : ℝ) ^ w) ^ (3 * n.toNat - 1)
  | 0, n, hn => by
    rw [pow_zero, Nat.lt_one_iff] at hn
    refine ⟨1, by rw [pow10DirAux]; exact toVal_one', ?_, ?_⟩ <;> simp [hn]
  | fuel + 1, n, hn => by
    set b : ℝ := 1 + 2 * (1 / 2 : ℝ) ^ w with hb
    have hb1 : 1 ≤ b := by have : (0 : ℝ) ≤ (1 / 2) ^ w := by positivity
                           linarith
    have hb0 : 0 ≤ b := by linarith
    rw [pow10DirAux]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0]
      refine ⟨1, toVal_one', ?_, ?_⟩ <;> simp [h0, AzNat.toNat_zero]
    rw [ite_eq_right h0]
    set m := n.toNat / 2 with hm
    have hsh : (n.shiftRight 1).toNat = m := by rw [AzNat.toNat_shiftRight, pow_one]
    obtain ⟨h, hh, hlo, hhi⟩ := pow10DirAux_ceil w fuel (n.shiftRight 1)
      (by rw [hsh, pow_succ] at *; omega)
    rw [hsh] at hlo hhi
    have hX : (0 : ℝ) ≤ 10 ^ m := by positivity
    have hh0 : 0 ≤ h := hX.trans hlo
    obtain ⟨sv, hsv, hsc⟩ := mulCeiling_err hh hh w (mul_nonneg hh0 hh0)
    obtain ⟨hs1, hs2⟩ := ceil_sq_step hb0 hX hlo hhi hsc.ge hsc.le_mul
    have hX2 : (10 : ℝ) ^ m * 10 ^ m = 10 ^ (2 * m) := by ring
    rw [hX2] at hs1 hs2
    by_cases ho : n.isOdd = true
    · rw [ite_eq_left ho]
      have hodd : n.toNat = 2 * m + 1 := by
        have := (AzNat.isOdd_iff n).mp ho; rw [Nat.odd_iff] at this; omega
      have hs0 : 0 ≤ sv := (by positivity : (0 : ℝ) ≤ 10 ^ (2 * m)).trans hs1
      obtain ⟨r, hr, hrc⟩ := mulCeiling_err hsv (toVal_ofAzNat (AzNat.ofNat 10)) w
        (mul_nonneg hs0 (Nat.cast_nonneg _))
      rw [AzNat.toNat_ofNat] at hrc
      refine ⟨r, hr, ?_, ?_⟩
      · rw [hodd, pow_succ]
        have := hrc.ge; push_cast at this
        nlinarith
      · have h1 := hrc.le_mul
        push_cast at h1
        rw [hodd]
        calc r ≤ sv * 10 * b := h1
          _ ≤ 10 ^ (2 * m) * b ^ (2 * (3 * m - 1) + 1) * 10 * b := by
              have := mul_le_mul_of_nonneg_right hs2 (by norm_num : (0 : ℝ) ≤ 10)
              exact mul_le_mul_of_nonneg_right this hb0
          _ = 10 ^ (2 * m + 1) * b ^ (2 * (3 * m - 1) + 1 + 1) := by ring
          _ ≤ 10 ^ (2 * m + 1) * b ^ (3 * (2 * m + 1) - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
    · rw [ite_eq_right ho]
      have heven : n.toNat = 2 * m := by
        have : ¬ Odd n.toNat := fun h => ho ((AzNat.isOdd_iff n).mpr h)
        rw [Nat.not_odd_iff] at this; omega
      have hn0 : n.toNat ≠ 0 := fun h => h0 (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
      refine ⟨sv, hsv, by rw [heven]; exact hs1, ?_⟩
      rw [heven]
      calc sv ≤ 10 ^ (2 * m) * b ^ (2 * (3 * m - 1) + 1) := hs2
        _ ≤ 10 ^ (2 * m) * b ^ (3 * (2 * m) - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)

theorem toNat_lt_two_pow_size (n : AzNat) : n.toNat < 2 ^ n.size := by
  have := Nat.lt_size_self n.toNat
  rwa [AzNat.size_toNat] at this

/-- **The bracket of `10^e`**: positive reals around `10^e`, the lower end at least
`10^e a^(K+1)` and the upper end at most `10^e b^(K+1) / a^(K+1)`, for `K = 3|e| − 1`,
`a = 1 − δ`, `b = 1 + δ`, `δ = 2 · 2^(−max(w, 2))`. -/
theorem pow10Bracket_spec (e : AzInt) (w : ℕ) :
    ∃ lv hv : ℝ, (pow10Bracket e w).1.toVal = some (lv : EReal) ∧
      (pow10Bracket e w).2.toVal = some (hv : EReal) ∧ 0 < lv ∧
      lv ≤ (10 : ℝ) ^ e.toInt ∧ (10 : ℝ) ^ e.toInt ≤ hv ∧
      (10 : ℝ) ^ e.toInt * (1 - 2 * (1 / 2 : ℝ) ^ max w 2) ^ (3 * e.abs.toNat - 1 + 1) ≤ lv ∧
      hv ≤ (10 : ℝ) ^ e.toInt * ((1 + 2 * (1 / 2 : ℝ) ^ max w 2) ^ (3 * e.abs.toNat - 1 + 1) /
        (1 - 2 * (1 / 2 : ℝ) ^ max w 2) ^ (3 * e.abs.toNat - 1 + 1)) := by
  set v := max w 2 with hv
  have hv2 : 2 ≤ v := le_max_right _ _
  have : NeZero v := ⟨by omega⟩
  obtain ⟨ha1, ha2⟩ := one_sub_two_half_pow_bounds hv2
  set a : ℝ := 1 - 2 * (1 / 2 : ℝ) ^ v with ha
  set b : ℝ := 1 + 2 * (1 / 2 : ℝ) ^ v with hb
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ v := by positivity
  have hb1 : 1 ≤ b := by linarith
  have ha0 : 0 < a := by linarith
  have hab : a * b ≤ 1 := by nlinarith
  set N := e.abs.toNat with hN
  set K := 3 * N - 1 with hK
  have hP : (0 : ℝ) < 10 ^ N := by positivity
  obtain ⟨lo, hlo, hlo1, hlo2⟩ := pow10DirAux_floor v hv2 e.abs.size e.abs
    (toNat_lt_two_pow_size _)
  obtain ⟨hi, hhi, hhi1, hhi2⟩ := pow10DirAux_ceil v e.abs.size e.abs (toNat_lt_two_pow_size _)
  rw [← hN] at hlo1 hlo2 hhi1 hhi2
  rw [← hK] at hlo1 hhi2
  have haK : 0 < a ^ K := pow_pos ha0 K
  have haK1 : a ^ K ≤ 1 := pow_le_one₀ ha0.le ha2
  have hbK1 : 1 ≤ b ^ K := one_le_pow₀ hb1
  have hlo0 : 0 < lo := (mul_pos hP haK).trans_le hlo1
  -- `b^K ≤ b^(K+1) / a^(K+1)`
  have hbig : b ^ K ≤ b ^ (K + 1) / a ^ (K + 1) := by
    rw [le_div_iff₀ (pow_pos ha0 _)]
    calc b ^ K * a ^ (K + 1) ≤ b ^ K * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le ha2) (by positivity)
      _ ≤ b ^ (K + 1) := by rw [mul_one]; exact pow_le_pow_right₀ hb1 (by omega)
  unfold pow10Bracket
  by_cases hs : e.sign = true
  · have hT : (10 : ℝ) ^ e.toInt = 10 ^ N := by
      rw [show e.toInt = (N : ℤ) by unfold AzInt.toInt; simp [hs, hN], zpow_natCast]
    simp only [← hv, hs, ↓reduceIte, hT]
    refine ⟨lo, hi, hlo, hhi, hlo0, hlo2, hhi1, ?_, ?_⟩
    · calc (10 : ℝ) ^ N * a ^ (K + 1) ≤ 10 ^ N * a ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha2 (by omega)) hP.le
        _ ≤ lo := hlo1
    · exact hhi2.trans (mul_le_mul_of_nonneg_left hbig hP.le)
  · have hs' : e.sign = false := by simpa using hs
    have hT : (10 : ℝ) ^ e.toInt = 1 / 10 ^ N := by
      rw [show e.toInt = -(N : ℤ) by unfold AzInt.toInt; simp [hs', hN], zpow_neg, zpow_natCast,
        one_div]
    simp only [← hv, hs', Bool.false_eq_true, ↓reduceIte, hT]
    have hhi0 : 0 < hi := hP.trans_le hhi1
    obtain ⟨l, hl, hlf⟩ := divFloor_err toVal_one' hhi hhi0 zero_le_one v
    obtain ⟨h, hh, hhc⟩ := divCeiling_err toVal_one' hlo hlo0 zero_le_one v
    have hl1 := hlf.mul_ge
    have hh1 := hhc.le_mul
    have hPK : 0 < 10 ^ N * a ^ K := mul_pos hP haK
    -- lower end
    have hlow : 1 / 10 ^ N * a ^ (K + 1) ≤ l := by
      have h1 : 1 / (10 ^ N * b ^ K) ≤ 1 / hi :=
        one_div_le_one_div_of_le hhi0 hhi2
      have h2 : 1 / 10 ^ N * a ^ (K + 1) ≤ 1 / (10 ^ N * b ^ K) * a := by
        rw [pow_succ, one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hP
          (mul_pos hP (by positivity)), ← mul_assoc]
        have : (a * b) ^ K ≤ 1 := pow_le_one₀ (by positivity) hab
        rw [mul_pow] at this
        have := mul_le_mul_of_nonneg_left this (mul_nonneg hP.le ha0.le)
        nlinarith [this]
      calc 1 / 10 ^ N * a ^ (K + 1) ≤ 1 / (10 ^ N * b ^ K) * a := h2
        _ ≤ 1 / hi * a := mul_le_mul_of_nonneg_right h1 ha0.le
        _ ≤ l := hl1
    refine ⟨l, h, hl, hh, ?_, ?_, ?_, hlow, ?_⟩
    · exact (mul_pos (by positivity) (pow_pos ha0 _)).trans_le hlow
    · exact hlf.le.trans (one_div_le_one_div_of_le hP hhi1)
    · exact (one_div_le_one_div_of_le hlo0 hlo2).trans hhc.ge
    · calc h ≤ 1 / lo * b := hh1
        _ ≤ 1 / (10 ^ N * a ^ K) * b :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hPK hlo1) (by linarith)
        _ ≤ 1 / 10 ^ N * (b ^ (K + 1) / a ^ (K + 1)) := by
            rw [one_div_mul_eq_div, one_div_mul_eq_div, div_div,
              div_le_div_iff₀ hPK (mul_pos (pow_pos ha0 _) hP)]
            have hb' : b * a ≤ b ^ (K + 1) := by
              calc b * a ≤ b * 1 := mul_le_mul_of_nonneg_left ha2 (by linarith)
                _ ≤ b ^ (K + 1) := by
                    rw [mul_one]; exact le_self_pow₀ hb1 (by omega)
            have := mul_le_mul_of_nonneg_left hb' (mul_nonneg hP.le haK.le)
            calc b * (a ^ (K + 1) * 10 ^ N) = 10 ^ N * a ^ K * (b * a) := by ring
              _ ≤ 10 ^ N * a ^ K * b ^ (K + 1) := this
              _ = _ := by ring

/-! ### The bracket -/

/-- The width factor of `sciBracket` at precision `w` for `K = 3|e| − 1`:
`b^(K+2) / a^(K+2) − a^(K+2)` with `a = 1 − 2 · 2^(−w)`, `b = 1 + 2 · 2^(−w)`. -/
noncomputable def sciWidthFactor (K w : ℕ) : ℝ :=
  (1 + 2 * (1 / 2 : ℝ) ^ w) ^ (K + 2) / (1 - 2 * (1 / 2 : ℝ) ^ w) ^ (K + 2) -
    (1 - 2 * (1 / 2 : ℝ) ^ w) ^ (K + 2)

theorem tendsto_sciWidthFactor (K : ℕ) :
    Filter.Tendsto (sciWidthFactor K) Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun w : ℕ => 2 * (1 / 2 : ℝ) ^ w) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  have ha : Filter.Tendsto (fun w : ℕ => 1 - 2 * (1 / 2 : ℝ) ^ w) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  have hb : Filter.Tendsto (fun w : ℕ => 1 + 2 * (1 / 2 : ℝ) ^ w) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hu
  have := ((hb.pow (K + 2)).div (ha.pow (K + 2)) (by norm_num)).sub (ha.pow (K + 2))
  rw [one_pow, div_one, sub_self] at this
  exact this

/-- **The bracket of `n · 10^e`**: both ends are reals around the value, at most
`n · 10^e · sciWidthFactor (3|e| − 1) w` apart, for `w ≥ 2`. -/
theorem sciBracket_spec (n : AzNat) (e : AzInt) (w : ℕ) (hw : 2 ≤ w) :
    ∃ lv hv : ℝ, (sciBracket n e w).1.toVal = some (lv : EReal) ∧
      (sciBracket n e w).2.toVal = some (hv : EReal) ∧
      lv ≤ (n.toNat : ℝ) * 10 ^ e.toInt ∧ (n.toNat : ℝ) * 10 ^ e.toInt ≤ hv ∧
      hv - lv ≤ (n.toNat : ℝ) * 10 ^ e.toInt * sciWidthFactor (3 * e.abs.toNat - 1) w := by
  have : NeZero w := ⟨by omega⟩
  obtain ⟨tl, th, htl, hth, htl0, htlT, hTth, htlw, hthw⟩ := pow10Bracket_spec e w
  rw [max_eq_left hw] at htlw hthw
  obtain ⟨ha1, ha2⟩ := one_sub_two_half_pow_bounds hw
  set a : ℝ := 1 - 2 * (1 / 2 : ℝ) ^ w with ha
  set b : ℝ := 1 + 2 * (1 / 2 : ℝ) ^ w with hb
  set T : ℝ := 10 ^ e.toInt with hT
  set N : ℝ := (n.toNat : ℝ) with hN
  set K := 3 * e.abs.toNat - 1 with hK
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hT0 : 0 < T := by positivity
  have ha0 : 0 < a := by linarith
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ w := by positivity
  have hb1 : 1 ≤ b := by linarith
  have hth0 : 0 ≤ th := hT0.le.trans hTth
  obtain ⟨lv, hlv, hL⟩ := mulFloor_err (toVal_ofAzNat n) htl w (mul_nonneg hN0 htl0.le)
  obtain ⟨hv, hhv, hH⟩ := mulCeiling_err (toVal_ofAzNat n) hth w (mul_nonneg hN0 hth0)
  unfold sciBracket
  refine ⟨lv, hv, hlv, hhv, ?_, ?_, ?_⟩
  · exact hL.le.trans (mul_le_mul_of_nonneg_left htlT hN0)
  · exact (mul_le_mul_of_nonneg_left hTth hN0).trans hH.ge
  · have h1 : N * T * a ^ (K + 2) ≤ lv := by
      calc N * T * a ^ (K + 2) = N * (T * a ^ (K + 1)) * a := by ring
        _ ≤ N * tl * a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htlw hN0) ha0.le
        _ ≤ lv := hL.mul_ge
    have h2 : hv ≤ N * T * (b ^ (K + 2) / a ^ (K + 2)) := by
      have hba : b ≤ b / a := le_div_self (by linarith) ha0 ha2
      calc hv ≤ N * th * b := hH.le_mul
        _ ≤ N * (T * (b ^ (K + 1) / a ^ (K + 1))) * (b / a) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hthw hN0) hba (by linarith)
              (mul_nonneg hN0 (by positivity))
        _ = N * T * (b ^ (K + 2) / a ^ (K + 2)) := by
            field_simp
            ring
    have : hv - lv ≤ N * T * (b ^ (K + 2) / a ^ (K + 2)) - N * T * a ^ (K + 2) := by linarith
    calc hv - lv ≤ _ := this
      _ = N * T * sciWidthFactor K w := by rw [sciWidthFactor]; ring

/-- **The bracket of `± n · 10^e` for Ziv's loop**: two exact reals around the value, at most
`n · 10^e · sciWidthFactor (3|e| − 1) w` apart, for `w ≥ 2`. -/
theorem sciApprox_spec (nonneg : Bool) (n : AzNat) (e : AzInt) (w : ℕ) (hw : 2 ≤ w) :
    ∃ lv hv : ℝ, Rounds (sciApprox nonneg n e w).1 lv ∧ Rounds (sciApprox nonneg n e w).2 hv ∧
      lv ≤ (if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e.toInt ∧
      (if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e.toInt ≤ hv ∧
      hv - lv ≤ (n.toNat : ℝ) * 10 ^ e.toInt * sciWidthFactor (3 * e.abs.toNat - 1) w := by
  obtain ⟨lv, hv, hl, hh, h₁, h₂, h₃⟩ := sciBracket_spec n e w hw
  cases nonneg with
  | true =>
    refine ⟨lv, hv, fun q _ m => setPrecRound_eq_roundVal hl q m,
      fun q _ m => setPrecRound_eq_roundVal hh q m, ?_, ?_, h₃⟩ <;>
      simp only [↓reduceIte, one_mul]
    · exact h₁
    · exact h₂
  | false =>
    have hl' : (-(sciBracket n e w).1).toVal = some ((-lv : ℝ) : EReal) := by
      rw [toVal_neg, hl]; rfl
    have hh' : (-(sciBracket n e w).2).toVal = some ((-hv : ℝ) : EReal) := by
      rw [toVal_neg, hh]; rfl
    refine ⟨-hv, -lv, fun q _ m => setPrecRound_eq_roundVal hh' q m,
      fun q _ m => setPrecRound_eq_roundVal hl' q m, ?_, ?_, by linarith⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_le_neg_iff]
    · exact h₂
    · exact h₁

/-! ### The value is not a rounding boundary -/

theorem padicValRat_five_ten : padicValRat 5 (10 : ℚ) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show (10 : ℚ) = 2 * 5 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValRat.of_nat, Nat.Prime.multiplicity_self,
    multiplicity_primes (by decide)]
  norm_num

theorem padicValRat_five_two : padicValRat 5 (2 : ℚ) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_primes (by decide)]
  rfl

/-- `N · 10^e` with `|e|` beyond `p` and the bit length of `N` is not `M · 2^k` with
`|M| < 2^(p+1)`: the power `5^|e|` would divide `M` (for `e > 0`) or `N` (for `e < 0`). -/
theorem sci_ne_dyadic (N : ℕ) (hN : 0 < N) (L p : ℕ) (hL : N < 2 ^ L) (e : ℤ)
    (hbig : p + L < e.natAbs) (M k : ℤ) (hM : M.natAbs < 2 ^ (p + 1)) :
    (N : ℚ) * 10 ^ e ≠ M * 2 ^ k := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro h
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at h
    exact (mul_ne_zero hNq (zpow_ne_zero _ (by norm_num))) h
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
  have hv := congrArg (padicValRat 5) h
  rw [padicValRat.mul hNq (zpow_ne_zero _ (by norm_num)),
    padicValRat.mul hMq (zpow_ne_zero _ (by norm_num)), padicValRat.zpow, padicValRat.zpow,
    padicValRat_five_ten, padicValRat_five_two, padicValRat.of_nat, padicValRat.of_int,
    mul_one, mul_zero, add_zero] at hv
  have h25 : ∀ a : ℕ, 2 ^ a ≤ 5 ^ a := fun a => Nat.pow_le_pow_left (by norm_num) a
  have hMn : M.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM0
  rcases Int.natAbs_eq e with he | he
  · -- `e > 0`: `5^|e|` divides `M`
    have hle : e.natAbs ≤ multiplicity 5 M.natAbs := by
      have : (e.natAbs : ℤ) ≤ (padicValInt 5 M : ℤ) := by rw [← hv, ← he]; omega
      exact_mod_cast (show ((e.natAbs : ℕ) : ℤ) ≤ ((multiplicity 5 M.natAbs : ℕ) : ℤ) from this)
    have hdvd := (multiplicity_dvd_iff_le hMn).mpr hle
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hMn) hdvd
    have h2 : 2 ^ (p + 1) ≤ 2 ^ e.natAbs := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := h25 e.natAbs
    omega
  · -- `e < 0`: `5^|e|` divides `N`
    have hle : e.natAbs ≤ multiplicity 5 N := by
      have : (e.natAbs : ℤ) ≤ (multiplicity 5 N : ℤ) := by
        have : (0 : ℤ) ≤ (padicValInt 5 M : ℤ) := Int.natCast_nonneg _
        omega
      exact_mod_cast this
    have hdvd := (multiplicity_dvd_iff_le hN.ne').mpr hle
    have h1 := Nat.le_of_dvd hN hdvd
    have h2 : 2 ^ L ≤ 2 ^ e.natAbs := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := h25 e.natAbs
    omega

/-- **`± n · 10^e` is not a rounding boundary** at precision `p` when `|e|` exceeds `p` plus
the bit length of `n`. -/
theorem sci_not_mem_floatSet (nonneg : Bool) (n : AzNat) (hn : n ≠ 0) (e : ℤ) (p : ℕ) [NeZero p]
    (hbig : p + n.size < e.natAbs) :
    ((((if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e : ℝ)) : EReal) ∉ floatSet (p + 1) := by
  have hNpos : 0 < n.toNat :=
    Nat.pos_of_ne_zero fun h => hn (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
  have hNr : (0 : ℝ) < (n.toNat : ℝ) := by exact_mod_cast hNpos
  have hT : (0 : ℝ) < (10 : ℝ) ^ e := by positivity
  set v : ℝ := (if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e with hv
  have hv0 : v ≠ 0 := by
    have h : (n.toNat : ℝ) * 10 ^ e ≠ 0 := (mul_pos hNr hT).ne'
    rw [hv]
    cases nonneg
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; exact neg_ne_zero.mpr h
    · simp only [↓reduceIte, one_mul]; exact h
  intro hB
  obtain ⟨M, k, hMk, hlog⟩ := boundary_repr p v hB hv0
  -- `|M| < 2^(p+1)`
  have hlt : |v| < (2 : ℝ) ^ (Int.log 2 |v| + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |v|
    exact_mod_cast this
  have hle : (2 : ℝ) ^ (Int.log 2 |v| + 1) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ ((p : ℤ) + 1) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have habs : |v| = |(M : ℝ)| * (2 : ℝ) ^ k := by
    rw [hMk, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k)]
  have hMlt : |(M : ℝ)| < (2 : ℝ) ^ ((p : ℤ) + 1) := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have : |(M : ℝ)| * (2 : ℝ) ^ k < (2 : ℝ) ^ ((p : ℤ) + 1) * (2 : ℝ) ^ k := by
      rw [← habs]; linarith
    exact lt_of_mul_lt_mul_right this h2k.le
  have hMn : M.natAbs < 2 ^ (p + 1) := by
    have h : ((M.natAbs : ℕ) : ℝ) < ((2 ^ (p + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      exact_mod_cast hMlt
    exact_mod_cast h
  have hsize : n.toNat < 2 ^ n.size := by
    rw [← AzNat.size_toNat]; exact Nat.lt_size_self _
  -- the equation over `ℚ`, with the sign moved into `M`
  refine sci_ne_dyadic n.toNat hNpos n.size p hsize e hbig (if nonneg then M else -M) k
    (by cases nonneg <;> simpa using hMn) ?_
  apply Rat.cast_injective (α := ℝ)
  rw [hv] at hMk
  cases nonneg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMk ⊢ <;> push_cast <;> linarith

/-! ### Ziv's certificate -/

/-- **Ziv's loop on the bracket of `± n · 10^e` terminates** when `|e|` exceeds `p` plus the bit
length of `n`: the value is no rounding boundary, and the bracket shrinks to it. -/
theorem sciApprox_isSome_exists (nonneg : Bool) (n : AzNat) (hn : n ≠ 0) (e : ℤ) (p : ℕ)
    [NeZero p] (mode : RoundingMode) (hbig : p + n.size < e.natAbs) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (sciApprox nonneg n (AzInt.ofInt e) (w₀ * 2 ^ f)).1
      (sciApprox nonneg n (AzInt.ofInt e) (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hNr : (0 : ℝ) < (n.toNat : ℝ) := by
    have : 0 < n.toNat :=
      Nat.pos_of_ne_zero fun h => hn (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
    exact_mod_cast this
  have hv0 : (if nonneg then 1 else -1) * (n.toNat : ℝ) * (10 : ℝ) ^ e ≠ 0 := by
    have h : (n.toNat : ℝ) * 10 ^ e ≠ 0 := (mul_pos hNr (by positivity)).ne'
    cases nonneg
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; exact neg_ne_zero.mpr h
    · simp only [↓reduceIte, one_mul]; exact h
  refine exists_isSome_of_not_mem_threshold p mode _ hv0
    (sci_not_mem_floatSet nonneg n hn e p hbig)
    (fun w => (n.toNat : ℝ) * 10 ^ e * sciWidthFactor (3 * (AzInt.ofInt e).abs.toNat - 1) w) ?_ 2
    (fun w hw => ?_) w₀ hw₀
  · simpa using (tendsto_sciWidthFactor _).const_mul ((n.toNat : ℝ) * 10 ^ e)
  · have h := sciApprox_spec nonneg n (AzInt.ofInt e) w hw
    rw [AzInt.toInt_ofInt] at h
    exact h

end Azurite.AzBigExpFloat
