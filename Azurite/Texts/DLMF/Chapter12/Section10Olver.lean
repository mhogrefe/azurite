/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Bound

@[expose] public section

/-!
# DLMF §12.10: the uniform expansion in Olver's normalization

* `exists_lg_bound`: `U(−½cμ², μt√2)` against Temme's coefficients `Tₛ`, uniformly for all half-lines `LGLine c m y x₁` (`m` fixed).
* `pcfGr μ = Γ(½ + ½μ²)/(√(2π)e^{−½μ²}(½μ²)^{½μ²})`. For `c = −1` the expansion holds on the whole real line, and its two ends give `1/pcfGr` as a series in the
  `Tₛ(−1)` (`exists_pcfGr_bound`), hence the constant which relates the families `Tₛ` and `Qₛ`: with `pcfgr c μ = ½(1 + pcfGr^{c})`,
  `pcfgr c μ·∑cˢQₛ(1)μ^{−2s} = 1 + O(μ^{−2n})` (`exists_lgG_bound`).
* `exists_lgQ_bound`, `exists_lgQD_bound`: the expansions of `U` and `U′` with Olver's coefficients `Qₛ`, `Vₛ`.
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-! ### Bounds on a line -/

theorem lgp_norm_sq_le {c t : ℂ} (hc : ‖c‖ = 1) (h : lgq c t ∈ slitPlane) {m : ℝ} (hm : 0 < m) (hq : m ≤ ‖lgq c t‖) : ‖lgp c t‖ ≤ 1 + 1 / m := by
  have h1 := lgp_sq h
  have h2 : ‖lgp c t‖ ^ 2 ≤ 1 + 1 / m := by
    rw [← norm_pow, show lgp c t ^ 2 = 1 + c / lgq c t by rw [← h1]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, hc]
    gcongr
  have h3 : 0 ≤ 1 / m := by positivity
  nlinarith [norm_nonneg (lgp c t), sq_nonneg (‖lgp c t‖ - 1)]

theorem lgr_weight {c t : ℂ} (hc : ‖c‖ = 1) (h : lgq c t ∈ slitPlane) {m X : ℝ} (hm : 0 < m) (hX : 1 ≤ X) (hq : m * X ≤ ‖lgq c t‖) :
    ‖lgr c t‖ * ‖(lgp c t ^ 2 - 1) ^ 2‖ ≤ 1 / (√m * m) * X⁻¹ := by
  have hq0 : 0 < ‖lgq c t‖ := norm_pos_iff.2 (lgq_ne_zero h)
  have hr2 : ‖lgr c t‖ ^ 2 = ‖lgq c t‖ := by rw [← norm_pow, lgr_sq]
  have hr0 : 0 < ‖lgr c t‖ := norm_pos_iff.2 (lgr_ne_zero h)
  have hX0 : 0 < X := by linarith
  have hrm : √m ≤ ‖lgr c t‖ := by
    refine Real.sqrt_le_iff.2 ⟨hr0.le, ?_⟩
    rw [hr2]; exact (le_mul_of_one_le_right hm.le hX).trans hq
  rw [lgp_sq h, norm_pow, norm_div, hc, ← hr2]
  have h2 : √m * (m * X) ≤ ‖lgr c t‖ * ‖lgr c t‖ ^ 2 := mul_le_mul hrm (by rw [hr2]; exact hq) (by positivity) hr0.le
  have hsm : 0 < √m := Real.sqrt_pos.2 hm
  calc ‖lgr c t‖ * (1 / ‖lgr c t‖ ^ 2) ^ 2 = 1 / (‖lgr c t‖ * ‖lgr c t‖ ^ 2) := by field_simp
    _ ≤ 1 / (√m * (m * X)) := one_div_le_one_div_of_le (by positivity) h2
    _ = _ := by field_simp

/-- A polynomial is bounded on a disk. -/
theorem exists_aeval_bound (P : ℚ[X]) (r : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℂ, ‖p‖ ≤ r → ‖aeval p P‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (Polynomial.continuous_aeval P).continuousOn
  exact ⟨max B 0, le_max_right _ _, fun p hp => (hB p (by simpa using hp)).trans (le_max_left _ _)⟩

theorem hasDerivAt_arctan_tail (K x : ℝ) : HasDerivAt (fun x => K * (π / 2 - Real.arctan x)) (-(K * (1 + x ^ 2)⁻¹)) x := by
  have := ((Real.hasDerivAt_arctan x).const_sub (π / 2)).const_mul K
  exact this.congr_deriv (by rw [one_div]; ring)

theorem arctan_tail_bounds {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : 0 ≤ K * (π / 2 - Real.arctan x) ∧ K * (π / 2 - Real.arctan x) ≤ K * π :=
  ⟨mul_nonneg hK (by linarith [Real.arctan_lt_pi_div_two x]), mul_le_mul_of_nonneg_left (by linarith [Real.neg_pi_div_two_lt_arctan x]) hK⟩

/-- Uniform bound, `n ≥ 1`. -/
theorem exists_lg_bound_pos {b c : ℂ} (hbc : b * c = 1) (hcn : ‖c‖ = 1) {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : n ≠ 0) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    ∀ y x₁ : ℝ, LGLineSlit c m y x₁ → ∀ x, x₁ ≤ x →
    ‖lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / lgH c μ - lgS lgT b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C / (μ ^ 2) ^ n ∧
    ‖lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I) / lgH c μ - lgSD lgT b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C * μ ^ 2 / (μ ^ 2) ^ n := by
  have hbn : ‖b‖ = 1 := by have := congrArg norm hbc; rwa [norm_mul, hcn, mul_one, norm_one] at this
  obtain ⟨B, hB0, hB⟩ := exists_aeval_bound (derivative (lgT n)) (1 + 1 / m)
  have hπ := Real.pi_pos
  set A := 1 / (√m * m) with hA
  have hA0 : 0 ≤ A := by positivity
  set K₀ := (5 * (1 + 1 / m) ^ 2 + 2) / 4 * A with hK₀
  have hK0 : 0 ≤ K₀ := by positivity
  refine ⟨2 * (2 * B * A * π), max 1 (2 * (K₀ * π)), by positivity, le_max_left _ _, fun μ hμ hu y x₁ hL x hx => ?_⟩
  have hu0 : 0 < μ ^ 2 := by positivity
  have hX (x : ℝ) : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hw (x : ℝ) (hx : x₁ ≤ x) := lgr_weight hcn (hL x hx).1 hm (hX x) (hL x hx).2.2
  have hp (x : ℝ) (hx : x₁ ≤ x) : ‖lgp c (x + y * I)‖ ≤ 1 + 1 / m := lgp_norm_sq_le hcn (hL x hx).1 hm ((le_mul_of_one_le_right hm.le (hX x)).trans (hL x hx).2.2)
  set M₀ := 2 * B * A * (μ ^ 2 / (μ ^ 2) ^ n) with hM₀
  have hM0 : 0 ≤ M₀ := by positivity
  have h := lg_bound_core hbc hμ hL hn (K := fun x => K₀ * (π / 2 - Real.arctan x)) (k := fun x => K₀ * (1 + x ^ 2)⁻¹) (M := fun x => M₀ * (π / 2 - Real.arctan x))
    (mm := fun x => M₀ * (1 + x ^ 2)⁻¹) (fun x _ => hasDerivAt_arctan_tail K₀ x) (fun x _ => hasDerivAt_arctan_tail M₀ x) (fun x _ => (arctan_tail_bounds hK0 x).1)
    (fun x _ => (arctan_tail_bounds hM0 x).1) (fun x hx => ?_) (fun x hx => ?_) (by linarith [(arctan_tail_bounds hK0 x₁).2, (le_max_right 1 (2 * (K₀ * π))).trans hu]) hx
  · have hMx := (arctan_tail_bounds hM0 x).2
    constructor
    · refine h.1.trans ((mul_le_mul_of_nonneg_left hMx (by positivity)).trans_eq ?_)
      rw [hM₀]; field_simp
    · refine h.2.trans ((mul_le_mul_of_nonneg_left hMx (by positivity)).trans_eq ?_)
      rw [hM₀]; ring
  · have h1 : ‖1 / 4 * (5 * lgp c (x + y * I) ^ 2 - 2)‖ ≤ (5 * (1 + 1 / m) ^ 2 + 2) / 4 := by
      rw [norm_mul]
      have h2 : ‖5 * lgp c (x + y * I) ^ 2 - 2‖ ≤ 5 * (1 + 1 / m) ^ 2 + 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat]
        have := pow_le_pow_left₀ (norm_nonneg _) (hp x hx) 2
        linarith
      rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; linarith
    rw [norm_mul, norm_mul (b ^ 2), norm_pow, hbn, one_pow, one_mul, lgκ, norm_mul (1 / 4 * (5 * lgp c (x + y * I) ^ 2 - 2)), mul_left_comm]
    calc _ ≤ (5 * (1 + 1 / m) ^ 2 + 2) / 4 * (A * (1 + x ^ 2)⁻¹) := mul_le_mul h1 (hw x hx) (by positivity) (by positivity)
      _ = _ := by rw [hK₀]; ring
  · have h1 := hB _ (hp x hx)
    have e : ‖lgr c (x + y * I) * (2 * (b ^ n * (-b * (lgp c (x + y * I) ^ 2 - 1) ^ 2 * aeval (lgp c (x + y * I)) (derivative (lgT n)))) * ((μ ^ 2 : ℝ) : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ n)‖ =
        2 * ‖aeval (lgp c (x + y * I)) (derivative (lgT n))‖ * (‖lgr c (x + y * I)‖ * ‖(lgp c (x + y * I) ^ 2 - 1) ^ 2‖) * (μ ^ 2 / (μ ^ 2) ^ n) := by
      simp only [norm_mul, norm_div, norm_pow, norm_neg, hbn, one_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le, one_mul, Complex.norm_ofNat]; ring
    rw [e]
    calc _ ≤ 2 * B * (A * (1 + x ^ 2)⁻¹) * (μ ^ 2 / (μ ^ 2) ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (hw x hx) (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [hM₀]; ring

theorem exists_lg_bound_mul {b c : ℂ} (hbc : b * c = 1) (hcn : ‖c‖ = 1) {m : ℝ} (hm : 0 < m) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    ∀ y x₁ : ℝ, LGLineSlit c m y x₁ → ∀ x, x₁ ≤ x →
    ‖lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / lgH c μ - lgS lgT b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C / (μ ^ 2) ^ n ∧
    ‖lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I) / lgH c μ - lgSD lgT b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C * μ ^ 2 / (μ ^ 2) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨C, u₀, hC, hu, h⟩ := exists_lg_bound_pos hbc hcn hm one_ne_zero
    refine ⟨1 + C, u₀, by positivity, hu, fun μ hμ hu' y x₁ hL x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h μ hμ hu' y x₁ hL x hx
    have hu1 : 1 ≤ μ ^ 2 := hu.trans hu'
    have e1 : lgS lgT b 1 (μ ^ 2) (lgp c (x + y * I)) = 1 := by simp [lgS, lgT_zero]
    have e2 : lgSD lgT b 1 (μ ^ 2) (lgp c (x + y * I)) = 0 := by simp [lgSD, lgT_zero]
    rw [e1, pow_one] at h1
    rw [e2, pow_one, sub_zero, mul_div_assoc, div_self (by positivity), mul_one] at h2
    simp only [lgS, lgSD, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
    constructor
    · have h3 := norm_le_norm_add_norm_sub' (lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / lgH c μ) 1
      rw [norm_one] at h3
      have h4 : C / μ ^ 2 ≤ C := div_le_self hC hu1
      linarith
    · refine h2.trans ?_
      nlinarith
  · exact exists_lg_bound_pos hbc hcn hm hn.ne'

theorem exists_lg_bound {c : ℂ} (hc : c ^ 2 = 1) {m : ℝ} (hm : 0 < m) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    ∀ y x₁ : ℝ, LGLine c m y x₁ → ∀ x, x₁ ≤ x →
    ‖lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / lgH c μ - lgS lgT c n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C / (μ ^ 2) ^ n ∧
    ‖lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I) / lgH c μ - lgSD lgT c n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C * μ ^ 2 / (μ ^ 2) ^ n := by
  have hcn : ‖c‖ = 1 := by
    have : ‖c‖ ^ 2 = 1 := by rw [← norm_pow, hc, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 this
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_lg_bound_mul (b := c) (c := c) (by rw [← sq, hc]) hcn hm n
  exact ⟨C, u₀, hC, hu, fun μ hμ hu y x₁ hL => h μ hμ hu y x₁ hL.slit⟩

/-! ### `Γ(½ + ½μ²)` from the two ends of the real line -/

/-- `Γ(½ + ½μ²)/(√(2π)e^{−½μ²}(½μ²)^{½μ²})`. -/
noncomputable def pcfGr (μ : ℝ) : ℝ := Real.Gamma (1 / 2 + μ ^ 2 / 2) / (√(2 * π) * Real.exp (-(μ ^ 2 / 2)) * (μ ^ 2 / 2) ^ (μ ^ 2 / 2))

theorem pcfGr_pos {μ : ℝ} (hμ : 0 < μ) : 0 < pcfGr μ := by
  have := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + μ ^ 2 / 2 by positivity)
  unfold pcfGr; positivity

theorem lgLine_neg_one (x₁ : ℝ) : LGLine (-1) 1 0 x₁ := fun x _ => by
  have e : lgq (-1) ((x : ℂ) + (0 : ℝ) * I) = ((1 + x ^ 2 : ℝ) : ℂ) := by rw [lgq]; push_cast; ring
  have h0 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  refine ⟨by rw [e]; exact ofReal_mem_slitPlane h0, ?_, by rw [e, Complex.norm_real, Real.norm_of_nonneg h0.le, one_mul]⟩
  rw [lgr, e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h0.le, ← Real.sqrt_eq_rpow]
  simp only [ofReal_zero, zero_mul, add_zero, add_re, ofReal_re]
  have : |x| < √(1 + x ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  linarith [neg_abs_le x]

theorem lgr_neg_arg (c t : ℂ) : lgr c (-t) = lgr c t ∧ lgρ c (-t) = lgρ c t := by constructor <;> simp [lgr, lgρ, lgq]

/-- `ξ̄(−x) = −ξ̄(x)`. -/
theorem lgξ_neg_real (x : ℝ) : lgξ (-1) (-(x : ℂ)) = -lgξ (-1) x := by
  have h0 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hr : lgr (-1) x = (√(1 + x ^ 2) : ℝ) := by
    rw [lgr, show lgq (-1) (x : ℂ) = ((1 + x ^ 2 : ℝ) : ℂ) by rw [lgq]; push_cast; ring, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h0.le, ← Real.sqrt_eq_rpow]
  have h1 : |x| < √(1 + x ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  have h2 : 0 < x + √(1 + x ^ 2) := by linarith [neg_abs_le x]
  have h3 : 0 < -x + √(1 + x ^ 2) := by linarith [le_abs_self x]
  have h4 : (-x + √(1 + x ^ 2)) = (x + √(1 + x ^ 2))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have := Real.sq_sqrt h0.le; linear_combination this
  rw [lgξ, lgξ, (lgr_neg_arg _ _).1, hr, show (-(x : ℂ) + (√(1 + x ^ 2) : ℝ)) = ((-x + √(1 + x ^ 2) : ℝ) : ℂ) by push_cast; rfl, h4,
    show ((x : ℂ) + (√(1 + x ^ 2) : ℝ)) = ((x + √(1 + x ^ 2) : ℝ) : ℂ) by push_cast; rfl, ← ofReal_log h2.le, ← ofReal_log (by positivity), Real.log_inv]
  push_cast; ring

theorem pcfGr_eq {μ : ℝ} (hμ : 0 < μ) : √(2 * π) / Gamma (1 / 2 + μ ^ 2 / 2) * (lgH (-1) μ)⁻¹ * cexp ((μ ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) - μ ^ 2 * (1 / 4 + 1 / 2 * Real.log 2)) =
    ((pcfGr μ)⁻¹ : ℝ) := by
  have hu : 0 < μ ^ 2 := by positivity
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + μ ^ 2 / 2 by positivity)
  have hl : Real.log (μ ^ 2 / 2) = 2 * Real.log (μ * √2) - 2 * Real.log 2 := by
    have h1 : μ ^ 2 / 2 = (μ * √2) ^ 2 / 2 ^ 2 := by rw [mul_pow, Real.sq_sqrt two_pos.le]; ring
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have e1 : Gamma (1 / 2 + (μ : ℂ) ^ 2 / 2) = (Real.Gamma (1 / 2 + μ ^ 2 / 2) : ℝ) := by rw [← Complex.Gamma_ofReal]; congr 1; push_cast; rfl
  have e2 : (lgH (-1) μ)⁻¹ * cexp ((μ ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) - μ ^ 2 * (1 / 4 + 1 / 2 * Real.log 2)) =
      ((Real.exp (-(μ ^ 2 / 2)) * (μ ^ 2 / 2) ^ (μ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, hl, lgH, ← Complex.exp_neg, ← Complex.exp_add]; push_cast; congr 1; ring
  rw [mul_assoc, e2, e1, pcfGr]
  have hs : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  push_cast
  rw [inv_div]
  ring

/-- `1/pcfGr = ∑_{s<n}(−1)ˢTₛ(−1)μ^{−2s} + O(μ^{−2n})`. -/
theorem exists_pcfGr_bound (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ‖((pcfGr μ)⁻¹ : ℝ) - lgS lgT (-1) n (μ ^ 2) (-1)‖ ≤ C / (μ ^ 2) ^ n := by
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_lg_bound (c := -1) (by norm_num) one_pos n
  refine ⟨C, u₀, hC, hu, fun μ hμ hu' => ?_⟩
  have hπ := Real.pi_pos
  have hs := sqrt_two_sq_c
  obtain ⟨t1, t2, t3, -⟩ := tendsto_line_lg (-1) 0
  -- `Y(−x)`
  have hG : Gamma (1 / 2 + (μ : ℂ) ^ 2 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [show (1 / 2 + (μ : ℂ) ^ 2 / 2) = ((1 / 2 + μ ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]; positivity)
  have hne : ∀ k : ℕ, 1 / 2 + (μ : ℂ) ^ 2 / 2 ≠ -k := fun k hk => hG (by rw [hk, Complex.Gamma_neg_nat_eq_zero])
  obtain ⟨C₁, h9⟩ := (dlmf_12_9_neg ((μ : ℂ) ^ 2 / 2) (δ := π / 8) (by positivity) 1).1 hne
  have hm : 0 < μ * √2 := by positivity
  have hlogx : Tendsto (fun x : ℝ => ((Real.log (μ * √2 * x) : ℝ) : ℂ)) atTop (sectorInf (-(π / 4 - π / 8)) (π / 4 - π / 8)) :=
    (tendsto_log_sectorInf (by linarith) (by linarith)).comp (tendsto_id.const_mul_atTop hm)
  have hW : Tendsto (fun x : ℝ => pcfLG (-1) μ (-(x : ℂ)) / (√(2 * π) / Gamma (1 / 2 + (μ : ℂ) ^ 2 / 2) * (cexp (1 / 4 * (μ * (√2 : ℝ) * x) ^ 2) *
      cexp (((μ : ℂ) ^ 2 / 2 - 1 / 2) * (Real.log (μ * √2) + Real.log x))))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ((tendsto_exp_neg_two_re _ _ C₁).comp hlogx)
    filter_upwards [hlogx.eventually (sectorInf_eventually _ _ 0), eventually_gt_atTop 0] with x hx hx0
    obtain ⟨ρ, hρ, e⟩ := h9 _ (abs_le.2 hx.2) hx.1
    have e1 : cexp ((Real.log (μ * √2 * x) : ℝ) : ℂ) = μ * (√2 : ℝ) * x := by rw [← ofReal_exp, Real.exp_log (by positivity)]; push_cast; rfl
    have e2 : ((Real.log (μ * √2 * x) : ℝ) : ℂ) = Real.log (μ * √2) + Real.log x := by rw [Real.log_mul hm.ne' hx0.ne']; push_cast; rfl
    have e3 : pcfBs ((μ : ℂ) ^ 2 / 2) 1 (μ * (√2 : ℝ) * x) = 1 := by simp [pcfBs]
    rw [e1, e2, e3] at e
    have hs0 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have e4 : pcfLG (-1) μ (-(x : ℂ)) = pcfU ((μ : ℂ) ^ 2 / 2) (-(μ * (√2 : ℝ) * x)) := by rw [pcfLG]; congr 1 <;> ring
    rw [e4, e, mul_div_cancel_left₀ _ (mul_ne_zero (div_ne_zero hs0 hG) (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))), add_sub_cancel_left]
    simpa using hρ
  have hY : Tendsto (fun x : ℝ => lgY (-1) (μ ^ 2) (pcfLG (-1) μ) (-(x : ℂ)) / lgH (-1) μ) atTop (𝓝 ((pcfGr μ)⁻¹ : ℝ)) := by
    have hE := (((t1.const_mul (-((μ ^ 2 : ℝ) : ℂ))).add t2).const_add (((μ : ℂ) ^ 2 / 2 - 1 / 2) * Real.log (μ * √2))).cexp
    have h1 := ((hE.mul hW).const_mul (√(2 * π) / Gamma (1 / 2 + (μ : ℂ) ^ 2 / 2))).mul_const (lgH (-1) μ)⁻¹
    have e0 : √(2 * π) / Gamma (1 / 2 + (μ : ℂ) ^ 2 / 2) * (cexp (((μ : ℂ) ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) + (-((μ ^ 2 : ℝ) : ℂ) * -(-1 / 4 + -1 / 2 * Real.log 2) + 0)) * 1) * (lgH (-1) μ)⁻¹ =
        ((pcfGr μ)⁻¹ : ℝ) := by
      rw [← pcfGr_eq hμ, mul_one, mul_right_comm]; congr 2; push_cast; ring
    rw [e0] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hs0 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hq0 : lgq (-1) (x : ℂ) ≠ 0 := by
      have := (lgLine_neg_one x x le_rfl).1
      rw [ofReal_zero, zero_mul, add_zero] at this; exact slitPlane_ne_zero this
    simp only [ofReal_zero, zero_mul, add_zero]
    rw [lgY, lgξ_neg_real, (lgr_neg_arg _ _).2, div_eq_mul_inv _ (lgH (-1) μ), lgρ, cpow_def_of_ne_zero hq0]
    have e : cexp (((μ : ℂ) ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) + (-((μ ^ 2 : ℝ) : ℂ) * (lgξ (-1) x - 1 / 2 * (x : ℂ) ^ 2 + -1 / 2 * log x) + (1 / 4 * log (lgq (-1) x) - 1 / 2 * log x))) =
        cexp (log (lgq (-1) x) * (1 / 4)) * cexp (((μ ^ 2 : ℝ) : ℂ) * -lgξ (-1) x) * (cexp (1 / 4 * (μ * (√2 : ℝ) * x) ^ 2) * cexp (((μ : ℂ) ^ 2 / 2 - 1 / 2) * (Real.log (μ * √2) + Real.log x))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ofReal_log hx.le]; congr 1; push_cast
      linear_combination (-(1 / 4) * (μ : ℂ) ^ 2 * x ^ 2) * hs
    rw [e]
    have n1 := Complex.exp_ne_zero (1 / 4 * (μ * (√2 : ℝ) * x) ^ 2)
    have n2 := Complex.exp_ne_zero (((μ : ℂ) ^ 2 / 2 - 1 / 2) * (Real.log (μ * √2) + Real.log x))
    generalize cexp (1 / 4 * (μ * (√2 : ℝ) * x) ^ 2) = E₁ at n1 ⊢
    generalize cexp (((μ : ℂ) ^ 2 / 2 - 1 / 2) * (Real.log (μ * √2) + Real.log x)) = E₂ at n2 ⊢
    generalize Gamma (1 / 2 + (μ : ℂ) ^ 2 / 2) = G at hG ⊢
    field_simp
  have hS : Tendsto (fun x : ℝ => lgS lgT (-1) n (μ ^ 2) (lgp (-1) (-(x : ℂ)))) atTop (𝓝 (lgS lgT (-1) n (μ ^ 2) (-1))) := by
    have hcont : Continuous (lgS lgT (-1) n (μ ^ 2)) := by
      unfold lgS; exact continuous_finsetSum _ fun s _ => (continuous_const.mul (Polynomial.continuous_aeval _)).div_const _
    refine (hcont.tendsto (-1)).comp (t3.neg.congr fun x => ?_)
    rw [ofReal_zero, zero_mul, add_zero, lgp, lgp, (lgr_neg_arg _ _).1, neg_div]
  refine le_of_tendsto (hY.sub hS).norm (Eventually.of_forall fun x => ?_)
  have := (h μ hμ hu' 0 (-x) (lgLine_neg_one _) (-x) le_rfl).1
  rwa [ofReal_zero, zero_mul, add_zero, ofReal_neg] at this

end Azurite.DLMF
