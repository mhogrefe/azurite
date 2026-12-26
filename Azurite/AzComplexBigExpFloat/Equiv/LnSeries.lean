/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnSeries
public import Azurite.AzComplexBigExpFloat.Equiv.ExpSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# Correctness of the series of `ln |1 + ζ|`

`lnSeriesEnclC_spec`: `lnSeriesEnclC x y g t w` encloses `ln |1 + ζ| − t` with a width of at most
`(60 |ln |1 + ζ| − t| + 64) 2^(−w)`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open scoped Nat

/-- The partial sum of `Re ln(1 + ζ)` through degree `N`. -/
noncomputable def reLogSum (ζ : ℂ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, (-1) ^ i * (ζ ^ (i + 1)).re / (i + 1)

theorem re_logTaylor (ζ : ℂ) (N : ℕ) : (Complex.logTaylor (N + 1) ζ).re = reLogSum ζ N := by
  rw [Complex.logTaylor, sum_range_succ', reLogSum]
  simp only [Nat.cast_zero, div_zero, add_zero, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  have h : ((-1 : ℂ)) ^ (n + 1 + 1) * ζ ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
      = (((-1 : ℝ) ^ n / ((n : ℝ) + 1) : ℝ) : ℂ) * ζ ^ (n + 1) := by
    push_cast
    rw [pow_succ, pow_succ]
    ring
  rw [h, Complex.re_ofReal_mul]
  ring

/-- The tail of the series. -/
theorem abs_reLog_tail {ζ : ℂ} {g : ℤ} (hg : g ≤ -1) (hz : ‖ζ‖ ≤ 2 ^ g) {N : ℕ} (hN : 1 ≤ N) :
    |Real.log ‖1 + ζ‖ - reLogSum ζ N| ≤ ((2 : ℝ) ^ g) ^ (N + 1) := by
  have h12 : ‖ζ‖ ≤ 1 / 2 := hz.trans (by
    calc (2 : ℝ) ^ g ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two hg
      _ = 1 / 2 := by norm_num)
  rw [← re_logTaylor, ← Complex.log_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((Complex.norm_log_sub_logTaylor_le N (by linarith)).trans ?_)
  have hp : ‖ζ‖ ^ (N + 1) ≤ ((2 : ℝ) ^ g) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg ζ) hz (N + 1)
  have hi : (1 - ‖ζ‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hN' : (2 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hN
  have h0 : 0 ≤ ‖ζ‖ ^ (N + 1) := by positivity
  rw [div_le_iff₀ (by linarith)]
  calc ‖ζ‖ ^ (N + 1) * (1 - ‖ζ‖)⁻¹ ≤ ‖ζ‖ ^ (N + 1) * 2 := mul_le_mul_of_nonneg_left hi h0
    _ ≤ ((2 : ℝ) ^ g) ^ (N + 1) * (N + 1) := mul_le_mul hp hN' (by norm_num) (by positivity)

variable {x y : AzBigExpFloat}

theorem toVal_lnSeriesTermC {N i : ℕ} (hi : i < N) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (j : ℕ) :
    (exactMul (if i % 2 = 0 then ofAzNat (AzNat.factorial i) else -ofAzNat (AzNat.factorial i))
      (expSeriesTerm false N x y (i + 1) j)).toVal = some (((N ! : ℝ) * ((-1) ^ i / (i + 1) *
        ((i + 1).choose j * (fval x ^ (i + 1 - j) * fval y ^ j) * cPart false (Complex.I ^ j))) : ℝ)
          : EReal) := by
  have hf : (ofAzNat (AzNat.factorial i)).toVal = some (((i ! : ℕ) : ℝ) : EReal) := by
    rw [toVal_ofAzNat, AzNat.toNat_factorial]
  have hc : (if i % 2 = 0 then ofAzNat (AzNat.factorial i) else -ofAzNat (AzNat.factorial i)).toVal
      = some (((-1 : ℝ) ^ i * (i ! : ℕ) : ℝ) : EReal) := by
    split_ifs with h
    · rw [hf, (Nat.even_iff.mpr h).neg_one_pow, one_mul]
    · rw [toVal_neg_of_coe hf, (Nat.odd_iff.mpr (by omega)).neg_one_pow, neg_one_mul]
  rw [toVal_exactMul_coe hc (toVal_expSeriesTerm false (by omega) hx hy j)]
  congr 2
  have h1 : ((i + 1)! : ℝ) = (i + 1) * (i ! : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  have h2 : (i ! : ℝ) ≠ 0 := by positivity
  have h3 : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [h1]
  field_simp

theorem realSum_lnSeriesTermsC (N : ℕ) (hx : x.isFinite = true) (hy : y.isFinite = true) :
    realSum (lnSeriesTermsC N x y) = (N ! : ℝ) * reLogSum ((fval x : ℂ) + fval y * Complex.I) N := by
  unfold lnSeriesTermsC
  rw [realSum_flatMap_range, reLogSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [realSum_map_range]
  have hc := cPart_pow false (fval x) (fval y) (i + 1)
  rw [show ∀ c : ℂ, cPart false c = c.re from fun c => by simp [cPart]] at hc
  rw [hc, mul_div_assoc, sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fval_of_toVal_coe (toVal_lnSeriesTermC (mem_range.mp hi) hx hy j)]
  ring

theorem isFinite_lnSeriesTermsC (N : ℕ) (hx : x.isFinite = true) (hy : y.isFinite = true) :
    ∀ z ∈ lnSeriesTermsC N x y, z.isFinite = true := by
  intro z hz
  unfold lnSeriesTermsC at hz
  obtain ⟨i, hi, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
  exact isFinite_of_toVal_coe (toVal_lnSeriesTermC (List.mem_range.mp hi) hx hy j)

/-- **The series encloses `ln |1 + ζ| − t`**, with an error relative to this difference. -/
theorem lnSeriesEnclC_spec (hx : x.isFinite = true) (hy : y.isFinite = true) {g : AzInt}
    (hg : g.toInt ≤ -1) (hz : ‖(fval x : ℂ) + fval y * Complex.I‖ ≤ (2 : ℝ) ^ g.toInt)
    {t : AzBigExpFloat} (htf : t.isFinite = true) {w : ℕ} (hw : 1 ≤ w) :
    AEncl (lnSeriesEnclC x y g t w)
      (Real.log ‖1 + ((fval x : ℂ) + fval y * Complex.I)‖ - fval t)
      ((60 * |Real.log ‖1 + ((fval x : ℂ) + fval y * Complex.I)‖ - fval t| + 64)
        * (1 / 2 : ℝ) ^ w) := by
  have : NeZero w := ⟨by omega⟩
  set z := (fval x : ℂ) + fval y * Complex.I with hzdef
  set v := Real.log ‖1 + z‖ - fval t with hv
  have hN5 : 4 ≤ lnSeriesCountC g w := by unfold lnSeriesCountC; exact Nat.le_add_left _ _
  have hTu' : ((2 : ℝ) ^ g.toInt) ^ (1 + lnSeriesCountC g w) ≤ (1 / 2 : ℝ) ^ w := by
    refine le_trans ?_ (expSeriesCount_tail hg 1 w)
    exact pow_le_pow_of_le_one (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
      (by unfold lnSeriesCountC; omega)
  have htl := abs_reLog_tail hg hz (N := lnSeriesCountC g w) (by omega)
  unfold lnSeriesEnclC
  dsimp only
  set N := lnSeriesCountC g w with hN
  rw [add_comm 1 N] at hTu'
  set u := (1 / 2 : ℝ) ^ w with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    calc u ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      _ = 1 / 2 := pow_one _
  set F : ℝ := (N ! : ℝ) with hF
  have hF0 : 0 < F := by positivity
  set s := reLogSum z N - fval t with hs
  set T := ((2 : ℝ) ^ g.toInt) ^ (N + 1) with hT
  have hT0 : 0 < T := by positivity
  have htail : |v - s| ≤ T := by rw [hv, hs, sub_sub_sub_cancel_right]; exact htl
  obtain ⟨ht1', ht2'⟩ := abs_le.mp htail
  have hFv : (ofAzNat (AzNat.factorial N)).toVal = some (F : EReal) := by
    rw [toVal_ofAzNat, AzNat.toNat_factorial]
  have hFt := toVal_neg_of_coe (toVal_exactMul_coe hFv (toVal_of_isFinite htf))
  generalize hLdef : -exactMul (ofAzNat (AzNat.factorial N)) t :: lnSeriesTermsC N x y = L
  have hL : ∀ mode, sumPrecRound L w mode = roundVal w mode (some ((F * s : ℝ) : EReal)) :=
    fun mode => by
    have hfin : ∀ x' ∈ L, x'.isFinite = true := fun x' hx' => by
      rw [← hLdef] at hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact isFinite_of_toVal_coe hFt
      · exact isFinite_lnSeriesTermsC N hx hy x' hx'
    have hsum : realSum L = F * s := by
      rw [← hLdef, realSum_cons, fval_of_toVal_coe hFt, realSum_lnSeriesTermsC N hx hy, hs]
      ring
    rw [sumPrecRound_eq, Spec.sum_of_isFinite hfin, hsum]
  generalize ofAzNat (AzNat.factorial N) = Ff at hFv
  have hTv : (powerOf2 (g * (AzNat.ofNat (N + 1)).toAzInt)).toVal = some (T : EReal) := by
    rw [toVal_powerOf2, AzInt.toInt_mul, AzNat.toInt_toAzInt, AzNat.toNat_ofNat, zpow_mul,
      zpow_natCast]
  obtain ⟨s₁, hs₁, h1a, h1b⟩ := roundVal_floor_abs w (F * s)
  obtain ⟨s₂, hs₂, h2a, h2b⟩ := roundVal_ceiling_abs w (F * s)
  rw [← hL] at hs₁ hs₂
  obtain ⟨q₁, hq₁, h3a, h3b⟩ := divFloor_abs hs₁ hFv hF0.ne' w
  obtain ⟨q₂, hq₂, h4a, h4b⟩ := divCeiling_abs hs₂ hFv hF0.ne' w
  obtain ⟨r₁, hr₁, h5a, h5b⟩ := subFloor_abs hq₁ hTv w
  obtain ⟨r₂, hr₂, h6a, h6b⟩ := addCeiling_abs hq₂ hTv w
  rw [← hu] at h1b h2b h3b h4b h5b h6b
  have hFs : |F * s| = F * |s| := by rw [abs_mul, abs_of_pos hF0]
  rw [hFs] at h1b h2b
  obtain ⟨c1, c2, c3⟩ := expSeries_arith hF0 hu0 hu1 hT0 hTu' ht1' ht2' h1a h1b h2a h2b h3a h3b h4a
    h4b h5a h5b h6a h6b
  exact ⟨r₁, r₂, hr₁, hr₂, c1, c2, c3⟩

end Azurite.AzBigExpFloat
