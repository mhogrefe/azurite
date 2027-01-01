/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Count1

@[expose] public section

/-!
# §7.13(i)–(ii): locating the solutions of `erfc v = c`

Let `erfc v = c > 0` with `v` in the sector `π/4 < ph v < π/2`. With two terms of 7.12.1,
`erfc v = e^{−v²}(1 + h)/(√π v)`, where `h = −1/(2v²) + η₂`, `|η₂| ≤ C/|v|⁴`. Taking logarithms
gives
the exact identity (`log_identity`)

  `s = 2πik − ln(c√π) − ½ Log s + Log(1 + h)`,  `s = v²`, for some integer `k`.

Write `s = s₀ + d` with `s₀ = 2iλ²`, `λ² = (k − ⅛)π`, and `μ = ln(cλ√(2π))`. Then
`d = −μ − ½ Log(1 + d/s₀) + Log(1 + h)`, and therefore `d = −μ + (μ − 1)/(2s₀) + O(μ²/λ⁴)`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Two terms of 7.12.1 -/

/-- `η₂` with `erfc v = e^{−v²}(1 − 1/(2v²) + η₂(v))/(√π v)`. -/
noncomputable def erfcEta2 (v : ℂ) : ℂ := erfc v * (√π * v * cexp (v ^ 2)) - 1 + 1 / (2 * v ^ 2)

theorem erfc_eq_eta2 {v : ℂ} (hv : v ≠ 0) :
    erfc v = cexp (-v ^ 2) / (√π * v) * (1 + (-(1 / (2 * v ^ 2)) + erfcEta2 v)) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have he : cexp (-v ^ 2) * cexp (v ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [erfcEta2]
  field_simp
  linear_combination (-(erfc v * ((√π : ℝ) : ℂ) * v * (2 * v ^ 2))) * he

/-- `|η₂(v)| ≤ C/|v|⁴` in `|ph v| ≤ π/2`. -/
theorem norm_erfcEta2_le : ∃ C : ℝ, ∀ v : ℂ, v ≠ 0 → |arg v| ≤ π / 2 →
    ‖erfcEta2 v‖ ≤ C / ‖v‖ ^ 4 := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := dlmf_7_12_1 2 (δ := π / 4) (by positivity) (by linarith)
  refine ⟨C * √π, fun v hv harg => ?_⟩
  have h := (hC v hv (by linarith)).1
  have hs : 0 < √π := Real.sqrt_pos.2 hπ
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have he : ‖cexp (-v ^ 2)‖ * ‖cexp (v ^ 2)‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, norm_one]
  have e : erfcEta2 v = (erfc v - erfcAsymp 2 v) * (√π * v * cexp (v ^ 2)) := by
    rw [erfcEta2, erfcAsymp]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_one, ascPochhammer_one,
      Polynomial.eval_X]
    have hs' : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
    have he' : cexp (-v ^ 2) * cexp (v ^ 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    field_simp
    linear_combination (2 * v ^ 6 - v ^ 4) * he'
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc ‖erfc v - erfcAsymp 2 v‖ * (√π * ‖v‖ * ‖cexp (v ^ 2)‖)
      ≤ C * (‖cexp (-v ^ 2)‖ / ‖v‖ ^ (2 * 2 + 1)) * (√π * ‖v‖ * ‖cexp (v ^ 2)‖) := by gcongr
    _ = C * √π / ‖v‖ ^ 4 * (‖cexp (-v ^ 2)‖ * ‖cexp (v ^ 2)‖) := by field_simp
    _ = _ := by rw [he, mul_one]

/-! ### The logarithmic identity -/

theorem log_sq_eq {v : ℂ} (hv : |arg v| < π / 2) : Complex.log (v ^ 2) = 2 * Complex.log v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have e : v ^ 2 = cexp (2 * Complex.log v) := by
    rw [show (2 : ℂ) * Complex.log v = ((2 : ℕ) : ℂ) * Complex.log v by norm_num,
      Complex.exp_natCast_mul, exp_log hv0]
  rw [e, log_exp] <;> simp [log_im] <;> rw [abs_lt] at hv <;> linarith

/-- **The logarithmic identity**: if `erfc v = c > 0`, `|ph v| < π/2` and `1 + h ≠ 0` (where
`h = −1/(2v²) + η₂(v)`), then `v² = 2πik − ln(c√π) − ½ Log v² + Log(1 + h)` for some integer `k`. -/
theorem log_identity {v : ℂ} {c : ℝ} (hc : 0 < c) (hv0 : v ≠ 0) (harg : |arg v| < π / 2)
    (hcv : erfc v = c) (hh : 1 + (-(1 / (2 * v ^ 2)) + erfcEta2 v) ≠ 0) :
    ∃ k : ℤ, v ^ 2 = 2 * π * I * k - Real.log (c * √π) - Complex.log (v ^ 2) / 2 +
      Complex.log (1 + (-(1 / (2 * v ^ 2)) + erfcEta2 v)) := by
  set h := -(1 / (2 * v ^ 2)) + erfcEta2 v
  have hs : (0 : ℝ) < c * √π := mul_pos hc (Real.sqrt_pos.2 Real.pi_pos)
  have heq : cexp (-v ^ 2) * (1 + h) = ((c * √π : ℝ) : ℂ) * v := by
    have hc' : (c : ℂ) = cexp (-v ^ 2) / (√π * v) * (1 + h) := by
      rw [← hcv]; exact erfc_eq_eta2 hv0
    have hs' : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
    push_cast
    rw [hc']
    field_simp
  have hexp : cexp (-v ^ 2 + Complex.log (1 + h) - Real.log (c * √π) - Complex.log v) = 1 := by
    have hs0 : ((c * √π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, exp_log hh, exp_log hv0, ← ofReal_exp,
      Real.exp_log hs, heq]
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨-n, ?_⟩
  rw [log_sq_eq harg]
  push_cast
  linear_combination -hn

/-! ### Estimates -/

theorem norm_log_le_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖Complex.log z‖ ≤ Real.log ‖z‖ + π := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im, abs_of_nonneg (Real.log_nonneg hz)]
  gcongr
  exact abs_arg_le_pi z

theorem log_I_mul_one_add {ℓ : ℝ} (hℓ : 0 < ℓ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Complex.log ((2 * ℓ : ℝ) * I * (1 + w)) =
      ((Real.log (2 * ℓ) : ℝ) : ℂ) + π / 2 * I + Complex.log (1 + w) := by
  have hπ := Real.pi_pos
  obtain ⟨hre, harg⟩ := re_pos_abs_arg_one_add_le hw (by norm_num)
  have h1 : (1 : ℂ) + w ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have h2 : ((2 * ℓ : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (by positivity)) I_ne_zero
  have ha : arg (((2 * ℓ : ℝ) : ℂ) * I) = π / 2 := by
    rw [arg_ofReal_mul (by positivity) _, arg_I]
  have hlt : |arg (1 + w)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [log_mul h2 h1 (by rw [ha]; rw [abs_lt] at hlt; constructor <;> linarith)]
  congr 1
  apply Complex.ext
  · rw [log_re]; simp [abs_of_pos hℓ]
  · rw [log_im, ha]; simp

theorem norm_log_one_add_sub_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have := Complex.norm_log_one_add_sub_self_le (z := z) (by linarith)
  refine this.trans ?_
  have : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z‖ ^ 2 := by ring

/-- First-order bound from the fixed-point equation `d = −μ − ½ Log(1 + d/s₀) + Log(1 + h)`. -/
theorem fix_first {d h s₀ : ℂ} {μ ℓ : ℝ} (hℓ : 24 ≤ ℓ) (hμ : 1 ≤ μ) (hs₀ : ‖s₀‖ = 2 * ℓ)
    (hfix : d = -(μ : ℂ) - Complex.log (1 + d / s₀) / 2 + Complex.log (1 + h))
    (hw : ‖d / s₀‖ ≤ 1 / 2) (hh : ‖h‖ ≤ 1 / ℓ) :
    ‖d + μ‖ ≤ 3 * μ / ℓ ∧ ‖d‖ ≤ 2 * μ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hh2 : ‖h‖ ≤ 1 / 2 := hh.trans (by rw [div_le_div_iff₀ hℓ0 (by norm_num)]; linarith)
  have hlogw := Complex.norm_log_one_add_half_le_self hw
  have hlogh := Complex.norm_log_one_add_half_le_self hh2
  have e : d + μ = -(Complex.log (1 + d / s₀) / 2) + Complex.log (1 + h) := by
    linear_combination hfix
  have h1 : ‖d + μ‖ ≤ 3 / 4 * ‖d / s₀‖ + 3 / 2 * (1 / ℓ) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_div, Complex.norm_ofNat]
    have := hlogh.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    linarith
  have hdle : ‖d‖ ≤ μ + 1 / 2 := by
    have : ‖d + μ‖ ≤ 1 / 2 := by
      refine h1.trans ?_
      have : 1 / ℓ ≤ 1 / 24 := by rw [div_le_div_iff₀ hℓ0 (by norm_num)]; linarith
      linarith
    have := norm_sub_le (d + μ) (μ : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith
  have hwd : ‖d / s₀‖ ≤ (μ + 1 / 2) / (2 * ℓ) := by
    rw [norm_div, hs₀]; gcongr
  have hdm : ‖d + μ‖ ≤ 3 * μ / ℓ := by
    calc ‖d + μ‖ ≤ 3 / 4 * ‖d / s₀‖ + 3 / 2 * (1 / ℓ) := h1
      _ ≤ 3 / 4 * ((μ + 1 / 2) / (2 * ℓ)) + 3 / 2 * (1 / ℓ) := by gcongr
      _ = (3 / 8 * μ + 3 / 16 + 3 / 2) / ℓ := by field_simp; ring
      _ ≤ 3 * μ / ℓ := by gcongr; linarith
  refine ⟨hdm, ?_⟩
  have := norm_sub_le (d + μ) (μ : ℂ)
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
  have h2 : 3 * μ / ℓ ≤ μ := by rw [div_le_iff₀ hℓ0]; nlinarith
  linarith

/-- Second-order bound from the fixed-point equation. -/
theorem fix_second {d η s₀ : ℂ} {μ ℓ B : ℝ} (hℓ : 24 ≤ ℓ) (hμ : 1 ≤ μ) (hs₀ : ‖s₀‖ = 2 * ℓ)
    (hfix : d = -(μ : ℂ) - Complex.log (1 + d / s₀) / 2 +
      Complex.log (1 + (-(1 / (2 * (s₀ + d))) + η)))
    (hw : ‖d / s₀‖ ≤ 1 / 2) (hs : 4 / 5 * (2 * ℓ) ≤ ‖s₀ + d‖)
    (hh : ‖-(1 / (2 * (s₀ + d))) + η‖ ≤ 1 / ℓ) (hη : ‖η‖ ≤ B / ℓ ^ 2) :
    ‖d + μ - (μ - 1) / (2 * s₀)‖ ≤ (6 + B) * μ ^ 2 / ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  set h := -(1 / (2 * (s₀ + d))) + η with hh_def
  obtain ⟨hdm, hdle⟩ := fix_first hℓ hμ hs₀ hfix hw hh
  have hs₀0 : s₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hs₀; linarith
  have hs0 : s₀ + d ≠ 0 := fun h0 => by rw [h0, norm_zero] at hs; nlinarith
  have hh2 : ‖h‖ ≤ 1 / 2 := hh.trans (by rw [div_le_div_iff₀ hℓ0 (by norm_num)]; linarith)
  have hwb : ‖d / s₀‖ ≤ μ / ℓ := by
    rw [norm_div, hs₀, div_le_div_iff₀ (by linarith) hℓ0]; nlinarith
  have hkey : d + μ - (μ - 1) / (2 * s₀) =
      -((d + μ) / (2 * s₀)) + d / (2 * (s₀ + d) * s₀) + η -
        (Complex.log (1 + d / s₀) - d / s₀) / 2 + (Complex.log (1 + h) - h) := by
    have e1 : d + μ = -(d / s₀ / 2) + h - (Complex.log (1 + d / s₀) - d / s₀) / 2 +
        (Complex.log (1 + h) - h) := by linear_combination hfix
    have alg : -(d / s₀ / 2) + h - (μ - 1) / (2 * s₀) + (d + μ) / (2 * s₀) -
        d / (2 * (s₀ + d) * s₀) - η = 0 := by
      rw [hh_def]; field_simp; ring
    linear_combination e1 + alg
  rw [hkey]
  have b1 : ‖(d + μ) / (2 * s₀)‖ ≤ μ / ℓ ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_two, hs₀]
    calc ‖d + μ‖ / (2 * (2 * ℓ)) ≤ 3 * μ / ℓ / (2 * (2 * ℓ)) := by gcongr
      _ ≤ μ / ℓ ^ 2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have b2 : ‖d / (2 * (s₀ + d) * s₀)‖ ≤ 2 * μ / ℓ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two, hs₀]
    calc ‖d‖ / (2 * ‖s₀ + d‖ * (2 * ℓ)) ≤ (2 * μ) / (2 * (4 / 5 * (2 * ℓ)) * (2 * ℓ)) := by
          gcongr
      _ ≤ 2 * μ / ℓ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have b4 : ‖(Complex.log (1 + d / s₀) - d / s₀) / 2‖ ≤ μ ^ 2 / ℓ ^ 2 := by
    rw [norm_div, Complex.norm_two]
    calc ‖Complex.log (1 + d / s₀) - d / s₀‖ / 2 ≤ ‖d / s₀‖ ^ 2 / 2 := by
          gcongr; exact norm_log_one_add_sub_le_sq hw
      _ ≤ (μ / ℓ) ^ 2 / 2 := by gcongr
      _ ≤ μ ^ 2 / ℓ ^ 2 := by rw [div_pow]; linarith [div_nonneg (sq_nonneg μ) (sq_nonneg ℓ)]
  have b5 : ‖Complex.log (1 + h) - h‖ ≤ 1 / ℓ ^ 2 := by
    refine (norm_log_one_add_sub_le_sq hh2).trans ?_
    calc ‖h‖ ^ 2 ≤ (1 / ℓ) ^ 2 := by gcongr
      _ = 1 / ℓ ^ 2 := by ring
  have hB : 0 ≤ B := by
    have := (norm_nonneg η).trans hη
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at this) (by positivity)
  calc ‖-((d + μ) / (2 * s₀)) + d / (2 * (s₀ + d) * s₀) + η -
        (Complex.log (1 + d / s₀) - d / s₀) / 2 + (Complex.log (1 + h) - h)‖
      ≤ μ / ℓ ^ 2 + 2 * μ / ℓ ^ 2 + B / ℓ ^ 2 + μ ^ 2 / ℓ ^ 2 + 1 / ℓ ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            (by rw [norm_neg]; exact b1) b2)) hη)) b4)) b5)
    _ ≤ (6 + B) * μ ^ 2 / ℓ ^ 2 := by
        rw [← add_div, ← add_div, ← add_div, ← add_div]
        gcongr
        nlinarith [mul_nonneg hB (by nlinarith : (0 : ℝ) ≤ μ ^ 2 - 1)]

/-- The a priori bound: from the logarithmic identity, `d = s − 2πi(k − ⅛)` has `|d| ≤ |s|/4`, and
`k ≥ 1`. -/
theorem loc_apriori {s h : ℂ} {L : ℝ} {k : ℤ}
    (hk : s = 2 * π * I * k - L - Complex.log s / 2 + Complex.log (1 + h))
    (hh : ‖h‖ ≤ 1 / 2) (hS : (π / 4 + |L| + π / 2 + 1) ^ 2 + 64 ≤ ‖s‖) (him : 0 < s.im) :
    ‖s - ((2 * ((k - 1 / 8) * π) : ℝ) : ℂ) * I‖ ≤ ‖s‖ / 4 ∧ 1 ≤ k := by
  have hπ := Real.pi_pos
  set A : ℝ := π / 4 + |L| + π / 2 + 1
  have hs0 : 0 < ‖s‖ := by nlinarith [sq_nonneg A]
  set d : ℂ := s - ((2 * ((k - 1 / 8) * π) : ℝ) : ℂ) * I with hd_def
  have hd_eq : d = π / 4 * I - L - Complex.log s / 2 + Complex.log (1 + h) := by
    rw [hd_def]; nth_rewrite 1 [hk]; push_cast; ring
  have hlogs := norm_log_le_of_one_le (z := s) (by nlinarith [sq_nonneg A])
  have hlogh := Complex.norm_log_one_add_half_le_self hh
  have hlogS : Real.log ‖s‖ ≤ 2 * √‖s‖ := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs0)
    rw [Real.log_sqrt hs0.le] at this
    linarith
  have h1 : ‖d‖ ≤ π / 4 + |L| + (Real.log ‖s‖ + π) / 2 + 3 / 2 * (1 / 2) := by
    rw [hd_eq]
    have e1 : ‖(π : ℂ) / 4 * I‖ = π / 4 := by
      rw [norm_mul, norm_I, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hπ, Complex.norm_ofNat]
    have e2 : ‖(L : ℂ)‖ = |L| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have e3 : ‖Complex.log s / 2‖ = ‖Complex.log s‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    calc ‖(π : ℂ) / 4 * I - L - Complex.log s / 2 + Complex.log (1 + h)‖
        ≤ ‖(π : ℂ) / 4 * I‖ + ‖(L : ℂ)‖ + ‖Complex.log s / 2‖ + ‖Complex.log (1 + h)‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by
          rw [e1, e2, e3]
          gcongr
          exact hlogh.trans (by linarith)
  have hsq8 : 8 ≤ √‖s‖ := by
    rw [show (8 : ℝ) = √64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg A])
  have hsqA : A ≤ √‖s‖ := (le_abs_self A).trans (Real.abs_le_sqrt (by linarith))
  have hsq : √‖s‖ ^ 2 = ‖s‖ := Real.sq_sqrt hs0.le
  have hd1 : ‖d‖ ≤ ‖s‖ / 4 := by
    refine h1.trans ?_
    simp only [A] at hsqA
    nlinarith
  refine ⟨hd1, ?_⟩
  have hres : |s.re| ≤ ‖s‖ / 4 := by
    have : s.re = d.re := by rw [hd_def]; simp
    rw [this]; exact (abs_re_le_norm d).trans hd1
  have himsq : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hims2 : ‖s‖ / 2 ≤ s.im := by
    have : s.re ^ 2 ≤ (‖s‖ / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hres 2
    nlinarith
  have hsim : s.im - d.im = 2 * ((k - 1 / 8) * π) := by rw [hd_def]; simp
  have := (abs_im_le_norm d).trans hd1
  rw [abs_le] at this
  have h2 : (0 : ℝ) < k - 1 / 8 := by nlinarith
  have : (0 : ℝ) < k := by linarith
  exact_mod_cast this

/-- **The localization estimate.** For `c > 0` there are `S₀`, `B` such that every solution of
`erfc v = c` with `0 < ℜv < ℑv` and `|v|² ≥ S₀` has, for some integer `k ≥ 1`, with
`ℓ = (k − ⅛)π`, `s₀ = 2iℓ` and `μ = ln(c√π) + ½ ln(2ℓ)`:
`μ ≥ 1`, `ℓ ≥ 24`, `|v² − s₀ + μ| ≤ 3μ/ℓ` and `|v² − s₀ + μ − (μ − 1)/(2s₀)| ≤ (6 + B)μ²/ℓ²`. -/
theorem loc_estimate {c : ℝ} (hc : 0 < c) : ∃ S₀ B : ℝ, 0 ≤ B ∧ ∀ v : ℂ, 0 < v.re → v.re < v.im →
    erfc v = c → S₀ ≤ ‖v‖ ^ 2 → ∃ k : ℤ, 1 ≤ k ∧
      1 ≤ Real.log (c * √π) + Real.log (2 * ((k - 1 / 8) * π)) / 2 ∧ 24 ≤ (k - 1 / 8) * π ∧
      3 / 4 * ‖v‖ ^ 2 ≤ 2 * ((k - 1 / 8) * π) ∧
      ‖v ^ 2 - ((2 * ((k - 1 / 8) * π) : ℝ) : ℂ) * I +
          (Real.log (c * √π) + Real.log (2 * ((k - 1 / 8) * π)) / 2 : ℝ)‖ ≤
        3 * (Real.log (c * √π) + Real.log (2 * ((k - 1 / 8) * π)) / 2) / ((k - 1 / 8) * π) ∧
      ‖v ^ 2 - ((2 * ((k - 1 / 8) * π) : ℝ) : ℂ) * I +
          (Real.log (c * √π) + Real.log (2 * ((k - 1 / 8) * π)) / 2 : ℝ) -
          ((Real.log (c * √π) + Real.log (2 * ((k - 1 / 8) * π)) / 2 : ℝ) - 1) /
            (2 * (((2 * ((k - 1 / 8) * π) : ℝ) : ℂ) * I))‖ ≤
        (6 + B) * (Real.log (c * √π) + Real.log (2 * ((k - 1 / 8) * π)) / 2) ^ 2 /
          ((k - 1 / 8) * π) ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨C₂, hC₂⟩ := norm_erfcEta2_le
  set L := Real.log (c * √π)
  set A : ℝ := π / 4 + |L| + π / 2 + 1
  refine ⟨max (max (2 * (|C₂| + 1)) (A ^ 2 + 64)) (4 / 3 * Real.exp (2 * (1 + |L|))), |C₂| + 1,
    by positivity, fun v hre hlt hcv hS => ?_⟩
  have hv0 : v ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have harg : |arg v| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  set s := v ^ 2 with hs_def
  have hns : ‖s‖ = ‖v‖ ^ 2 := by rw [hs_def, norm_pow]
  have hS1 : 2 * (|C₂| + 1) ≤ ‖s‖ := hns ▸ (le_max_left _ _).trans ((le_max_left _ _).trans hS)
  have hS3 : A ^ 2 + 64 ≤ ‖s‖ := hns ▸ (le_max_right _ _).trans ((le_max_left _ _).trans hS)
  have hS4 : 4 / 3 * Real.exp (2 * (1 + |L|)) ≤ ‖s‖ := hns ▸ (le_max_right _ _).trans hS
  have hs0 : 0 < ‖s‖ := by nlinarith [sq_nonneg A]
  have hη : ‖erfcEta2 v‖ ≤ (|C₂| + 1) / ‖s‖ ^ 2 := by
    have := hC₂ v hv0 harg.le
    rw [show ‖v‖ ^ 4 = ‖s‖ ^ 2 by rw [hns]; ring] at this
    exact this.trans (by gcongr; linarith [le_abs_self C₂])
  set h : ℂ := -(1 / (2 * v ^ 2)) + erfcEta2 v with hh_def
  have hhb : ‖h‖ ≤ 1 / ‖s‖ := by
    have e1 : ‖-(1 / (2 * v ^ 2))‖ = 1 / (2 * ‖s‖) := by
      rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_two, ← hs_def]
    have e2 : (|C₂| + 1) / ‖s‖ ^ 2 ≤ 1 / (2 * ‖s‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc ‖h‖ ≤ 1 / (2 * ‖s‖) + (|C₂| + 1) / ‖s‖ ^ 2 := by
          rw [← e1]; exact (norm_add_le _ _).trans (by gcongr)
      _ ≤ 1 / ‖s‖ := by
          have e3 : 1 / (2 * ‖s‖) + 1 / (2 * ‖s‖) = 1 / ‖s‖ := by field_simp; ring
          linarith
  have hh2 : ‖h‖ ≤ 1 / 2 := hhb.trans (by
    rw [div_le_div_iff₀ hs0 (by norm_num)]; nlinarith [sq_nonneg A])
  have hh0 : 1 + h ≠ 0 := by
    have := (re_pos_abs_arg_one_add_le hh2 le_rfl).1
    intro h0; rw [h0, zero_re] at this; exact lt_irrefl _ this
  obtain ⟨k, hk⟩ := log_identity hc hv0 harg hcv hh0
  rw [← hh_def, ← hs_def] at hk
  have him : 0 < s.im := by rw [hs_def, sq]; simp; nlinarith
  obtain ⟨hd1, hk1⟩ := loc_apriori hk hh2 hS3 him
  refine ⟨k, hk1, ?_⟩
  set ℓ : ℝ := (k - 1 / 8) * π with hℓ_def
  set μ : ℝ := L + Real.log (2 * ℓ) / 2 with hμ_def
  set s₀ : ℂ := ((2 * ℓ : ℝ) : ℂ) * I with hs₀_def
  set d : ℂ := s - s₀ with hd_def
  have hℓ0 : 0 < ℓ := by
    simp only [ℓ]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hns₀ : ‖s₀‖ = 2 * ℓ := by
    rw [hs₀_def, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hs₀b : 3 / 4 * ‖s‖ ≤ ‖s₀‖ := by
    have := norm_sub_norm_le s s₀; linarith
  have hs₀b' : ‖s₀‖ ≤ 5 / 4 * ‖s‖ := by
    have := norm_sub_norm_le s₀ s
    have e : ‖s₀ - s‖ = ‖d‖ := by rw [hd_def, ← norm_neg, neg_sub]
    rw [e] at this; linarith
  have hℓ24 : 24 ≤ ℓ := by nlinarith [sq_nonneg A]
  have hs₀0 : s₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hns₀; linarith
  have hw : ‖d / s₀‖ ≤ 1 / 3 := by
    rw [norm_div, div_le_iff₀ (by rw [hns₀]; linarith)]; linarith
  have hw2 : ‖d / s₀‖ ≤ 1 / 2 := by linarith
  have hsw : s = s₀ * (1 + d / s₀) := by field_simp; simp only [hd_def]; ring
  have hlogsplit : Complex.log s =
      ((Real.log (2 * ℓ) : ℝ) : ℂ) + π / 2 * I + Complex.log (1 + d / s₀) := by
    rw [hsw, hs₀_def]; exact log_I_mul_one_add hℓ0 hw2
  have hfix : d = -(μ : ℂ) - Complex.log (1 + d / s₀) / 2 +
      Complex.log (1 + (-(1 / (2 * (s₀ + d))) + erfcEta2 v)) := by
    have e : s₀ + d = v ^ 2 := by simp only [hd_def, hs_def]; ring
    rw [e, ← hh_def]
    have hkℓ : (2 * π * I * k : ℂ) = ((2 * ℓ : ℝ) : ℂ) * I + π / 4 * I := by
      simp only [ℓ]; push_cast; ring
    rw [hμ_def]
    push_cast at hlogsplit hs₀_def hkℓ ⊢
    linear_combination hd_def + hk - (1 / 2) * hlogsplit + hkℓ - hs₀_def
  have hμ1 : 1 ≤ μ := by
    simp only [μ]
    have : Real.exp (2 * (1 + |L|)) ≤ 2 * ℓ := by rw [← hns₀]; nlinarith
    have := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at this
    linarith [neg_abs_le L]
  have hsd : s₀ + d = s := by simp only [hd_def]; ring
  have hs45 : 4 / 5 * (2 * ℓ) ≤ ‖s₀ + d‖ := by rw [hsd, ← hns₀]; linarith
  have hh' : ‖-(1 / (2 * (s₀ + d))) + erfcEta2 v‖ ≤ 1 / ℓ := by
    rw [hsd, hs_def, ← hh_def]
    refine hhb.trans ?_
    rw [div_le_div_iff₀ hs0 hℓ0]; rw [hns₀] at hs₀b'; linarith
  have hη' : ‖erfcEta2 v‖ ≤ (|C₂| + 1) / ℓ ^ 2 := by
    refine hη.trans ?_
    have : 8 / 5 * ℓ ≤ ‖s‖ := by rw [hns₀] at hs₀b'; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0.le (by linarith) 2) (by positivity)
  have hF := fix_first hℓ24 hμ1 hns₀ hfix hw2 hh'
  have hS := fix_second hℓ24 hμ1 hns₀ hfix hw2 hs45 hh' hη'
  refine ⟨hμ1, hℓ24, ?_, hF.1, hS⟩
  rw [← hns, ← hns₀]; exact hs₀b

end Azurite.DLMF
