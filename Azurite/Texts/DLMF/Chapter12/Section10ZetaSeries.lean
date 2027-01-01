/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10AiryCoeff

@[expose] public section

/-!
# DLMF 12.10.41: `t` in powers of `ζ`

`ζ³ = 2(t − 1)³k²` with `k = ∫₀¹ 3v²(1 + ½v²(t − 1))^{½}dv` (`pcfζ_cube`).
Expanding `k` and inverting the series gives the five printed coefficients, with an error `O(ζ⁶)`.
-/

open Complex Set Filter Topology
open scoped Real Interval

namespace Azurite.DLMF

/-- `√(1 + x) = 1 + x/2 − x²/8 + x³/16 − 5x⁴/128 + 7x⁵/256 + O(x⁶)`. -/
theorem abs_sqrt_taylor_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |√(1 + x) - (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 - 5 * x ^ 4 / 128 + 7 * x ^ 5 / 256)| ≤ |x| ^ 6 := by
  obtain ⟨l, u⟩ := abs_le.1 hx
  set T := 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 - 5 * x ^ 4 / 128 + 7 * x ^ 5 / 256 with hT
  have h0 : 0 ≤ 1 + x := by linarith
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg (1 + x)
  have x2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have x2' : 0 ≤ x ^ 2 := sq_nonneg x
  have b1 : |x * x ^ 2| ≤ 1 / 8 := by rw [abs_mul, abs_of_nonneg x2']; nlinarith [abs_nonneg x]
  obtain ⟨b2, b3⟩ := abs_le.1 b1
  have hT1 : 1 / 2 ≤ T := by
    have e : T = 1 + x / 2 - x ^ 2 * (1 / 8 - x / 16 + 5 * x ^ 2 / 128 - 7 * (x * x ^ 2) / 256) := by rw [hT]; ring
    rw [e]; nlinarith
  set Q := (49 * x ^ 4 - 140 * x ^ 3 + 324 * x ^ 2 - 768 * x + 2688) / 65536 with hQ
  have hQb : |Q| ≤ 1 / 2 := by
    have e4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    have e3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hQ, e4, e3, abs_le]; constructor <;> nlinarith
  have e : √(1 + x) - T = -(x ^ 6 * Q) / (√(1 + x) + T) := by
    rw [eq_div_iff (by positivity)]
    have hTQ : 1 + x - T ^ 2 = -(x ^ 6 * Q) := by rw [hT, hQ]; ring
    linear_combination hs + hTQ
  rw [e, abs_div, abs_neg, abs_mul, abs_pow, abs_of_pos (show 0 < √(1 + x) + T by positivity), div_le_iff₀ (by positivity)]
  have h6 : 0 ≤ |x| ^ 6 := by positivity
  calc |x| ^ 6 * |Q| ≤ |x| ^ 6 * (1 / 2) := mul_le_mul_of_nonneg_left hQb h6
    _ ≤ |x| ^ 6 * (√(1 + x) + T) := mul_le_mul_of_nonneg_left (by linarith) h6

/-- `ζ³ = 2(t − 1)³k²`, `k = 1 + 3s/20 − 3s²/224 + s³/384 − 15s⁴/22528 + 21s⁵/106496 + O(s⁶)`, `s = t − 1`. -/
theorem pcfζ_cube {s : ℝ} (hs : |s| ≤ 1 / 2) (hs0 : s ≠ 0) (hL : LGAiry ((1 + s : ℝ) : ℂ) (pcfζc ((1 + s : ℝ) : ℂ)) (pcfφc ((1 + s : ℝ) : ℂ))) : ∃ k : ℝ,
    |k - (1 + 3 * s / 20 - 3 * s ^ 2 / 224 + s ^ 3 / 384 - 15 * s ^ 4 / 22528 + 21 * s ^ 5 / 106496)| ≤ |s| ^ 6 ∧ pcfζ (1 + s) ^ 3 = 2 * s ^ 3 * k ^ 2 ∧ 0 < pcfζ (1 + s) / s := by
  obtain ⟨l, u⟩ := abs_le.1 hs
  have hx : |(1 + s) - 1| < 1 := by rw [add_sub_cancel_left]; linarith
  have hx' : ‖((1 + s : ℝ) : ℂ) - 1‖ < 1 := by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real]; exact hx
  obtain ⟨κ, hκ, e1, e2, -⟩ := pcfζc_real hx
  have hζ : pcfζ (1 + s) = s * κ := by
    have h1 := (hL.unique (lgAiry_real (by linarith) (fun h => hs0 (by linarith))).1).1
    rw [e2] at h1
    have := ofReal_injective h1; rw [← this]; ring
  have hK := lgKf_ofReal hx
  have hκ3 : κ ^ 3 = (3 / 2 * (lgKf ((1 + s : ℝ) : ℂ)).re) ^ 2 := by
    have h1 := (lgκf_facts hx').2.2.1
    rw [e1, hK, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hκ.le, ← ofReal_mul] at h1
    rw [← ofReal_injective h1, ← Real.rpow_mul_natCast hκ.le]; norm_num
  set k := ∫ v in (0 : ℝ)..1, 3 * v ^ 2 * √(1 + v ^ 2 * s / 2) with hk
  have hKk : 3 / 2 * (lgKf ((1 + s : ℝ) : ℂ)).re = √2 * k := by
    have h1 : lgKf ((1 + s : ℝ) : ℂ) = ((∫ v in (0 : ℝ)..1, 2 * v ^ 2 * (√2 * √(1 + v ^ 2 * s / 2)) : ℝ) : ℂ) := by
      rw [lgKf, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le zero_le_one] at hv
      have h2 : 0 ≤ 1 + v ^ 2 * s / 2 := by nlinarith [hv.1, hv.2, pow_le_one₀ (n := 2) hv.1 hv.2, sq_nonneg v]
      have e : (2 + (v : ℂ) ^ 2 * (((1 + s : ℝ) : ℂ) - 1)) = ((2 * (1 + v ^ 2 * s / 2) : ℝ) : ℂ) := by push_cast; ring
      show 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (((1 + s : ℝ) : ℂ) - 1)) ^ (1 / 2 : ℂ) = _
      rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le]; push_cast; ring
    rw [h1, ofReal_re, hk, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ => by ring
  refine ⟨k, ?_, ?_, by rw [hζ, mul_div_cancel_left₀ _ hs0]; exact hκ⟩
  · -- the Taylor polynomial, integrated
    have hc1 : Continuous fun v : ℝ => 3 * v ^ 2 * √(1 + v ^ 2 * s / 2) := by fun_prop
    set T : ℝ → ℝ := fun v => 3 * v ^ 2 * (1 + (v ^ 2 * s / 2) / 2 - (v ^ 2 * s / 2) ^ 2 / 8 + (v ^ 2 * s / 2) ^ 3 / 16 - 5 * (v ^ 2 * s / 2) ^ 4 / 128 + 7 * (v ^ 2 * s / 2) ^ 5 / 256) with hT
    have hc2 : Continuous T := by simp only [hT]; fun_prop
    have hTi : ∫ v in (0 : ℝ)..1, T v = 1 + 3 * s / 20 - 3 * s ^ 2 / 224 + s ^ 3 / 384 - 15 * s ^ 4 / 22528 + 21 * s ^ 5 / 106496 := by
      have hd (v : ℝ) : HasDerivAt (fun v : ℝ => v ^ 3 + 3 * s / 20 * v ^ 5 - 3 * s ^ 2 / 224 * v ^ 7 + s ^ 3 / 384 * v ^ 9 - 15 * s ^ 4 / 22528 * v ^ 11 + 21 * s ^ 5 / 106496 * v ^ 13) (T v) v := by
        refine (((((((hasDerivAt_pow 3 v).add ((hasDerivAt_pow 5 v).const_mul (3 * s / 20))).sub ((hasDerivAt_pow 7 v).const_mul (3 * s ^ 2 / 224))).add ((hasDerivAt_pow 9 v).const_mul (s ^ 3 / 384))).sub
          ((hasDerivAt_pow 11 v).const_mul (15 * s ^ 4 / 22528))).add ((hasDerivAt_pow 13 v).const_mul (21 * s ^ 5 / 106496)))).congr_deriv ?_
        simp only [hT]; push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc2.intervalIntegrable _ _)]; ring
    rw [← hTi, hk, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hb : ∀ v ∈ Ι (0 : ℝ) 1, ‖3 * v ^ 2 * √(1 + v ^ 2 * s / 2) - T v‖ ≤ |s| ^ 6 := fun v hv => by
      rw [uIoc_of_le zero_le_one] at hv
      have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv.1.le hv.2
      have h1 : |v ^ 2 * s / 2| ≤ |s| / 2 := by rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg v), abs_two]; nlinarith [abs_nonneg s]
      have h2 := abs_sqrt_taylor_le (h1.trans (by linarith))
      have h3 : |v ^ 2 * s / 2| ^ 6 ≤ (|s| / 2) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) h1 6
      rw [Real.norm_eq_abs, show 3 * v ^ 2 * √(1 + v ^ 2 * s / 2) - T v = 3 * v ^ 2 * (√(1 + v ^ 2 * s / 2) - (1 + (v ^ 2 * s / 2) / 2 - (v ^ 2 * s / 2) ^ 2 / 8 + (v ^ 2 * s / 2) ^ 3 / 16 -
        5 * (v ^ 2 * s / 2) ^ 4 / 128 + 7 * (v ^ 2 * s / 2) ^ 5 / 256)) by simp only [hT]; ring, abs_mul, abs_of_nonneg (by positivity)]
      have h4 : (|s| / 2) ^ 6 = |s| ^ 6 / 64 := by ring
      have h5 : 0 ≤ |s| ^ 6 := by positivity
      calc _ ≤ 3 * (|s| ^ 6 / 64) := mul_le_mul (by linarith) (h2.trans (h3.trans_eq h4)) (abs_nonneg _) (by norm_num)
        _ ≤ _ := by linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa using this
  · rw [hζ, mul_pow, hκ3, hKk, mul_pow, Real.sq_sqrt two_pos.le]; ring

/-- The remainders of the truncated series `k²s³ = R³`, `P(R) = s`. -/
theorem lg_series_rem₁ : ∃ q : ℝ → ℝ, Continuous q ∧ ∀ s : ℝ, s ^ 3 * (1 + 3 * s / 20 - 3 * s ^ 2 / 224 + s ^ 3 / 384 - 15 * s ^ 4 / 22528 + 21 * s ^ 5 / 106496) ^ 2 -
    (s + s ^ 2 / 10 - 2 * s ^ 3 / 175 + 37 * s ^ 4 / 15750 - 1849 * s ^ 5 / 3031875) ^ 3 = s ^ 8 * q s :=
  ⟨fun s => 6321363049*s^7/27869801526123046875 - 126495637*s^6/48259396582031250 + 3378805188323822861*s^5/54732902464880640000000000 - 875802391947181*s^4/1804381399941120000000 + 10975925755391*s^3/6682894073856000000 - 2603631881*s^2/376696320000000 + 41562028331*s/678053376000000 + 71237/131381250, by fun_prop, fun s => by ring⟩

theorem lg_series_rem₂ : ∃ q : ℝ → ℝ, Continuous q ∧ ∀ s R : ℝ, R = s + s ^ 2 / 10 - 2 * s ^ 3 / 175 + 37 * s ^ 4 / 15750 - 1849 * s ^ 5 / 3031875 → (R - 1 / 10 * R ^ 2 + 11 / 350 * R ^ 3 - 823 / 63000 * R ^ 4 + 150653 / 24255000 * R ^ 5) - s = s ^ 6 * q s :=
  ⟨fun s => -3255834644943211964597*s^19/6213806696843924101162433624267578125000 + 65151910147592667761*s^18/6455903061656025040168762207031250000 - 163779253233340801069*s^17/1291180612331205008033752441406250000 + 109607165457159335153*s^16/73781749276068857601928710937500000 - 10975454266628316943*s^15/1204599988180716042480468750000000 + 986300567825196061*s^14/27875041048809958007812500000000 - 52051088679213677*s^13/8517373653803042724609375000000 - 131811942214301549*s^12/38936565274528195312500000000 + 143600127449581123*s^11/6489427545754699218750000000 - 1303272688139749*s^10/12641741972249414062500000 + 5703783261949*s^9/13377504732539062500000 + 156567695051869*s^8/32106011358093750000000 - 722787507143413*s^7/32106011358093750000000 + 65000775403*s^6/741264331500000000 - 106285252193*s^5/185316082875000000 - 1094632549*s^4/201704580000000 + 768306709*s^3/78440670000000 - 12561397*s^2/611226000000 + 2797*s/10125000 + 20917/6930000, by fun_prop, fun s R hR => by rw [hR]; ring⟩

theorem lg_cube_root_bounds {m k : ℝ} (hm : 0 < m) (h : m ^ 3 = k ^ 2) (h1 : 4 / 5 ≤ k) (h2 : k ≤ 6 / 5) : 1 / 2 ≤ m ∧ m ≤ 2 := by
  constructor
  · by_contra h0; have := pow_lt_pow_left₀ (not_le.1 h0) hm.le three_ne_zero; nlinarith
  · by_contra h0; have := pow_lt_pow_left₀ (not_le.1 h0) (by norm_num) three_ne_zero; nlinarith

theorem lg_poly_lipschitz {w R : ℝ} (hw1 : |w| ≤ 1) (hR1 : |R| ≤ 1) : |(w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5) - (R - 1 / 10 * R ^ 2 + 11 / 350 * R ^ 3 - 823 / 63000 * R ^ 4 + 150653 / 24255000 * R ^ 5)| ≤ 4 * |w - R| := by
  have e : (w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5) - (R - 1 / 10 * R ^ 2 + 11 / 350 * R ^ 3 - 823 / 63000 * R ^ 4 + 150653 / 24255000 * R ^ 5) =
      (w - R) * (1 - 1 / 10 * (w + R) + 11 / 350 * (w ^ 2 + w * R + R ^ 2) - 823 / 63000 * ((w + R) * (w ^ 2 + R ^ 2)) + 150653 / 24255000 * (w ^ 4 + w ^ 3 * R + w ^ 2 * R ^ 2 + w * R ^ 3 + R ^ 4)) := by ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have p (a b : ℕ) : |w ^ a * R ^ b| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) hw1) (pow_le_one₀ (abs_nonneg _) hR1) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have p' (a b : ℕ) := abs_le.1 (p a b)
  obtain ⟨w1, w2⟩ := abs_le.1 hw1
  obtain ⟨r1, r2⟩ := abs_le.1 hR1
  obtain ⟨l20, u20⟩ := p' 2 0
  obtain ⟨l11, u11⟩ := p' 1 1
  obtain ⟨l02, u02⟩ := p' 0 2
  obtain ⟨l30, u30⟩ := p' 3 0
  obtain ⟨l21, u21⟩ := p' 2 1
  obtain ⟨l12, u12⟩ := p' 1 2
  obtain ⟨l03, u03⟩ := p' 0 3
  obtain ⟨l40, u40⟩ := p' 4 0
  obtain ⟨l31, u31⟩ := p' 3 1
  obtain ⟨l22, u22⟩ := p' 2 2
  obtain ⟨l13, u13⟩ := p' 1 3
  obtain ⟨l04, u04⟩ := p' 0 4
  simp only [pow_zero, mul_one, one_mul, pow_one] at l20 u20 l11 u11 l02 u02 l30 u30 l21 u21 l12 u12 l03 u03 l40 u40 l31 u31 l22 u22 l13 u13 l04 u04
  rw [abs_le]; constructor <;> linarith

theorem lg_K_bounds {s : ℝ} (hs : |s| ≤ 1 / 4) : 9 / 10 ≤ (1 + 3 * s / 20 - 3 * s ^ 2 / 224 + s ^ 3 / 384 - 15 * s ^ 4 / 22528 + 21 * s ^ 5 / 106496) ∧ (1 + 3 * s / 20 - 3 * s ^ 2 / 224 + s ^ 3 / 384 - 15 * s ^ 4 / 22528 + 21 * s ^ 5 / 106496) ≤ 11 / 10 := by
  obtain ⟨l, u⟩ := abs_le.1 hs
  have p (n : ℕ) (hn : 2 ≤ n) : |s ^ n| ≤ 1 / 16 := by
    rw [abs_pow]
    calc |s| ^ n ≤ |s| ^ 2 := pow_le_pow_of_le_one (abs_nonneg s) (by linarith) hn
      _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
      _ = 1 / 16 := by norm_num
  obtain ⟨a2, b2⟩ := abs_le.1 (p 2 le_rfl); obtain ⟨a3, b3⟩ := abs_le.1 (p 3 (by norm_num))
  obtain ⟨a4, b4⟩ := abs_le.1 (p 4 (by norm_num)); obtain ⟨a5, b5⟩ := abs_le.1 (p 5 (by norm_num))
  constructor <;> linarith

theorem lg_R_bounds {s : ℝ} (hs : |s| ≤ 1 / 4) : ∃ m : ℝ, (s + s ^ 2 / 10 - 2 * s ^ 3 / 175 + 37 * s ^ 4 / 15750 - 1849 * s ^ 5 / 3031875) = s * m ∧ 1 / 2 ≤ m ∧ m ≤ 2 := by
  obtain ⟨l, u⟩ := abs_le.1 hs
  have p (n : ℕ) (hn : 2 ≤ n) : |s ^ n| ≤ 1 / 16 := by
    rw [abs_pow]
    calc |s| ^ n ≤ |s| ^ 2 := pow_le_pow_of_le_one (abs_nonneg s) (by linarith) hn
      _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
      _ = 1 / 16 := by norm_num
  obtain ⟨a2, b2⟩ := abs_le.1 (p 2 le_rfl); obtain ⟨a3, b3⟩ := abs_le.1 (p 3 (by norm_num)); obtain ⟨a4, b4⟩ := abs_le.1 (p 4 (by norm_num))
  exact ⟨1 + s / 10 - 2 * s ^ 2 / 175 + 37 * s ^ 3 / 15750 - 1849 * s ^ 4 / 3031875, by ring, by linarith, by linarith⟩

/-- Comparison of `w`, `w³ = s³k²`, with `R`, `R³ = s³K² − s⁸q`. -/
theorem lg_root_compare {s w R k K q B m m' : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 1 / 4) (hw : w = s * m') (hR : R = s * m) (hm : 1 / 2 ≤ m) (hm' : 1 / 2 ≤ m')
    (hw3 : w ^ 3 = s ^ 3 * k ^ 2) (hR3 : s ^ 3 * K ^ 2 - R ^ 3 = s ^ 8 * q) (hq : |q| ≤ B) (hk : |k - K| ≤ |s| ^ 6) (h0 : 0 ≤ k + K) (h4 : k + K ≤ 4) :
    |w - R| ≤ 4 * (4 + B) * |s| ^ 6 := by
  have hS : 0 < |s| := abs_pos.2 hs0
  set D := m' ^ 2 + m' * m + m ^ 2 with hD
  have hDp : 1 / 4 ≤ D := by rw [hD]; nlinarith
  have e : s ^ 2 * ((w - R) * D) = s ^ 3 * ((k - K) * (k + K)) + s ^ 8 * q := by
    have e3 : s ^ 2 * D = w ^ 2 + w * R + R ^ 2 := by rw [hw, hR, hD]; ring
    linear_combination (w - R) * e3 + hw3 - hR3 * (-1)
  have b1 : |s ^ 3 * ((k - K) * (k + K)) + s ^ 8 * q| ≤ |s| ^ 3 * (|s| ^ 6 * 4) + |s| ^ 8 * B := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hk h4 h0 (by positivity)) (by positivity)
    · rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left hq (by positivity)
  rw [← e, abs_mul, abs_pow, abs_mul, abs_of_pos (by linarith : 0 < D)] at b1
  have b2 : |s| ^ 3 * (|s| ^ 6 * 4) ≤ |s| ^ 8 * 4 := by
    have : |s| ^ 3 * (|s| ^ 6 * 4) = |s| ^ 8 * 4 * |s| := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have b3 : |s| ^ 2 * (|w - R| * D) ≤ |s| ^ 2 * (|s| ^ 6 * (4 + B)) := by
    refine (b1.trans (add_le_add_left b2 _)).trans_eq ?_; ring
  have b4 := le_of_mul_le_mul_left b3 (by positivity)
  have b5 : |w - R| * (1 / 4) ≤ |w - R| * D := mul_le_mul_of_nonneg_left hDp (abs_nonneg _)
  linarith

/-- **DLMF 12.10.41**, as an asymptotic expansion: with `w = 2^{−1/3}ζ`,
`t = 1 + w − w²/10 + (11/350)w³ − (823/63000)w⁴ + (1 50653/242 55000)w⁵ + O(w⁶)`, `t → 1`. -/
theorem dlmf_12_10_41 : (fun t : ℝ => t - (1 + 2 ^ (-(1 / 3) : ℝ) * pcfζ t - 1 / 10 * (2 ^ (-(1 / 3) : ℝ) * pcfζ t) ^ 2 + 11 / 350 * (2 ^ (-(1 / 3) : ℝ) * pcfζ t) ^ 3 -
    823 / 63000 * (2 ^ (-(1 / 3) : ℝ) * pcfζ t) ^ 4 + 150653 / 24255000 * (2 ^ (-(1 / 3) : ℝ) * pcfζ t) ^ 5)) =O[𝓝 1] fun t => (2 ^ (-(1 / 3) : ℝ) * pcfζ t) ^ 6 := by
  obtain ⟨r, hr0, -, hdisk⟩ := exists_lgAiry_disk
  obtain ⟨q₁, hq₁, id₁⟩ := lg_series_rem₁
  obtain ⟨q₂, hq₂, id₂⟩ := lg_series_rem₂
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn hq₁.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn hq₂.continuousOn
  have hB1 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 ⟨by norm_num, by norm_num⟩)
  have hB2 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0 ⟨by norm_num, by norm_num⟩)
  refine Asymptotics.IsBigO.of_bound ((4 * (4 * (4 + B₁)) + B₂) * 64) ?_
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (lt_min hr0 (by norm_num : (0 : ℝ) < 1 / 4))] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s := ⟨t - 1, by ring⟩
  rw [add_sub_cancel_left] at ht
  have hsr : |s| < r := ht.trans_le (min_le_left _ _)
  have hs4 : |s| ≤ 1 / 4 := (ht.trans_le (min_le_right _ _)).le
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [add_zero, pcfζ_one]; simp
  obtain ⟨l, u⟩ := abs_le.1 hs4
  have hne : ((1 + s : ℝ) : ℂ) ≠ 1 := fun h => hs0 (by have h' : (1 + s : ℝ) = 1 := by exact_mod_cast h
                                                       linarith)
  have hL := (hdisk ((1 + s : ℝ) : ℂ) (by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, add_sub_cancel_left]; exact hsr.le) (by simp) hne).1
  obtain ⟨k, hk, hcube, hpos⟩ := pcfζ_cube (by linarith) hs0 hL
  have hK := lg_K_bounds hs4
  obtain ⟨m, hm, hm1, hm2⟩ := lg_R_bounds hs4
  have i1 := id₁ s
  have i2 := id₂ s _ rfl
  generalize (1 + 3 * s / 20 - 3 * s ^ 2 / 224 + s ^ 3 / 384 - 15 * s ^ 4 / 22528 + 21 * s ^ 5 / 106496) = K at hk hK i1
  generalize (s + s ^ 2 / 10 - 2 * s ^ 3 / 175 + 37 * s ^ 4 / 15750 - 1849 * s ^ 5 / 3031875) = R at hm i1 i2
  have hsI : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith, by linarith⟩
  have q1 := hB₁ s hsI
  have q2 := hB₂ s hsI
  rw [Real.norm_eq_abs] at q1 q2
  generalize q₁ s = Q₁ at i1 q1
  generalize q₂ s = Q₂ at i2 q2
  have hw3 : (2 ^ (-(1 / 3) : ℝ) * pcfζ (1 + s)) ^ 3 = s ^ 3 * k ^ 2 := by
    rw [mul_pow, hcube, ← Real.rpow_mul_natCast two_pos.le, show (-(1 / 3) * ((3 : ℕ) : ℝ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
  have hwpos : 0 < 2 ^ (-(1 / 3) : ℝ) * pcfζ (1 + s) / s := by rw [mul_div_assoc]; positivity
  generalize 2 ^ (-(1 / 3) : ℝ) * pcfζ (1 + s) = w at hw3 hwpos ⊢
  clear hcube hpos hL hdisk hB₁ hB₂ id₁ id₂ hq₁ hq₂
  obtain ⟨m', rfl⟩ : ∃ m', w = s * m' := ⟨w / s, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hs0] at hwpos
  have hS : 0 < |s| := abs_pos.2 hs0
  have hS6 : |s| ^ 6 ≤ 1 / 4096 := (pow_le_pow_left₀ hS.le hs4 6).trans_eq (by norm_num)
  obtain ⟨kl, ku⟩ := abs_le.1 hk
  have hm'3 : m' ^ 3 = k ^ 2 := by rw [mul_pow] at hw3; exact mul_left_cancel₀ (pow_ne_zero 3 hs0) hw3
  obtain ⟨n1, n2⟩ := lg_cube_root_bounds hwpos hm'3 (by linarith [hK.1]) (by linarith [hK.2])
  have hdiff := lg_root_compare hs0 hs4 rfl hm hm1 n1 hw3 i1 q1 hk (by linarith [hK.1]) (by linarith [hK.2])
  have habs {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : |s * x| ≤ 1 ∧ |s| ≤ 2 * |s * x| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < x)]; constructor <;> nlinarith
  obtain ⟨hw1, hwS⟩ := habs n1 n2
  have hR1 : |R| ≤ 1 := by rw [hm]; exact (habs hm1 hm2).1
  generalize s * m' = w at *
  have hP := lg_poly_lipschitz hw1 hR1
  have hfin : |s - (w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5)| ≤ (4 * (4 * (4 + B₁)) + B₂) * |s| ^ 6 := by
    have e : s - (w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5) = -(((w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5) - (R - 1 / 10 * R ^ 2 + 11 / 350 * R ^ 3 - 823 / 63000 * R ^ 4 + 150653 / 24255000 * R ^ 5)) + s ^ 6 * Q₂) := by linear_combination -i2
    rw [e, abs_neg]
    have b7 : |s ^ 6 * Q₂| ≤ |s| ^ 6 * B₂ := by rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left q2 (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add (hP.trans (mul_le_mul_of_nonneg_left hdiff (by norm_num))) b7).trans_eq ?_)
    ring
  have h7 : |s| ^ 6 ≤ 64 * |w| ^ 6 := (pow_le_pow_left₀ hS.le hwS 6).trans_eq (by ring)
  have e1 : (1 + s) - (1 + w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5) = s - (w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, e1, mul_assoc]
  exact hfin.trans (mul_le_mul_of_nonneg_left h7 (by positivity))

end Azurite.DLMF
