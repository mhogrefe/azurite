/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.LogGammaStirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

/-!
# Stirling's series for a complex argument, in the form that the complex gamma function uses

For `y` in the right half plane, with Binet's function `J` (`DLMF.stirlingJ`),

  `Γ(y) = exp ((y − ½) ln y − y + ½ ln (2π) + J(y))`,   `J(y) = ∑_{k=1}^{n−1} (−1)^(k+1) a_k / y^(2k−1) + R_n(y)`,

`a_k` the positive coefficients `stirlingCoeffT`.

* `stirlingJ_eq_sum_add`: the series with its remainder `R_n = DLMF.stirlingSeriesRem n`.
* `norm_stirlingSeriesRem_le`: `|R_n(y)| ≤ U^n a_n / |y|^(2n−1)` with `U = 2|y| / (|y| + Re y) = sec² (½ ph y)`
  (DLMF §5.11(ii), `DLMF.dlmf_5_11_ii_complex`).
* `abs_im_stirlingSeriesRem_le`: `|Im R_n(x + ib)| ≤ |b| U^(n+1) (2n−1) a_n / x^(2n)`.  The remainder is real on the real axis and its
  derivative is the remainder of the series of `ψ` (`hasDerivAt_stirlingSeriesRem`), so the imaginary part is as small as `b`: this keeps
  the relative accuracy of the imaginary part of `Γ(x + ib)` for a tiny `b`.
* `Gamma_mul_prod`: `Γ(u + δ) = Γ(u) ∏_{j<δ} (u + j)`; `gamma_mul_prod_eq_exp`: the two together.
* `gamma_reflect`: `Γ(z) sin (πz) Γ(1 − z) = π` off the real axis, and `sin_pi_mul_eq`: the sine at `k + d + ib`.
-/

namespace Azurite.CGamma

open Complex Finset
open scoped Real

/-! ### The series -/

/-- The term of index `i + 1` of Stirling's series at a complex argument. -/
noncomputable def stirlingTermC (i : ℕ) (y : ℂ) : ℂ := (((-1 : ℝ) ^ i * stirlingCoeffT (i + 1) : ℝ) : ℂ) / y ^ (2 * i + 1)

/-- The first neglected term in terms of the positive coefficients. -/
theorem stirlingFirst_eq_term {n : ℕ} (hn : 1 ≤ n) (y : ℂ) : DLMF.stirlingFirst n y = stirlingTermC (n - 1) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb := bernoulli_div_eq_stirlingCoeffT (k := m + 1) (by omega)
  have hb' : (bernoulli (2 * (m + 1)) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) * (2 * ((m + 1 : ℕ) : ℂ) - 1))
      = (((-1 : ℝ) ^ (m + 1 + 1) * stirlingCoeffT (m + 1) : ℝ) : ℂ) := by
    rw [← hb]; push_cast; ring
  rw [DLMF.stirlingFirst_eq (by omega), stirlingTermC, show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show (-1 : ℝ) ^ m = (-1) ^ (m + 1 + 1) by rw [pow_succ, pow_succ]; ring, ← hb', div_div]

/-- **Stirling's series with its remainder**, for every `n ≥ 1`. -/
theorem stirlingJ_eq_sum_add {n : ℕ} (hn : 1 ≤ n) (y : ℂ) :
    DLMF.stirlingJ y = ∑ i ∈ range (n - 1), stirlingTermC i y + DLMF.stirlingSeriesRem n y := by
  induction n, hn using Nat.le_induction with
  | base => simp [DLMF.stirlingSeriesRem, DLMF.stirlingSeriesCoeff]
  | succ n hn ih =>
    rw [ih, DLMF.stirlingSeriesRem_succ hn, stirlingFirst_eq_term hn, show n + 1 - 1 = (n - 1) + 1 by omega, sum_range_succ]
    ring

/-! ### The remainder -/

/-- `sec² (½ ph y) = 2|y| / (|y| + Re y)` on the slit plane. -/
theorem inv_cos_half_arg_sq {y : ℂ} (hy : y ∈ slitPlane) : (Real.cos (arg y / 2))⁻¹ ^ 2 = 2 * ‖y‖ / (‖y‖ + y.re) := by
  have hy0 := slitPlane_ne_zero hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hc := DLMF.cos_half_arg_pos hy
  have h2 : Real.cos (arg y / 2) ^ 2 = (‖y‖ + y.re) / (2 * ‖y‖) := by
    rw [Real.cos_sq, show 2 * (arg y / 2) = arg y by ring, Complex.cos_arg hy0]
    field_simp
  have hpos : 0 < ‖y‖ + y.re := by
    have : 0 < Real.cos (arg y / 2) ^ 2 := by positivity
    rw [h2] at this
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  rw [inv_pow, h2, inv_div]

/-- `U = 2|y| / (|y| + Re y)` is at least `1`. -/
theorem one_le_secSq {y : ℂ} (hy : 0 < y.re) : 1 ≤ 2 * ‖y‖ / (‖y‖ + y.re) := by
  have h := Complex.re_le_norm y
  rw [le_div_iff₀ (by linarith [norm_nonneg y])]
  linarith

theorem mem_slitPlane_of_re_pos {y : ℂ} (hy : 0 < y.re) : y ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hy)

/-- **The remainder of Stirling's series**: `|R_n(y)| ≤ U^n a_n / |y|^(2n−1)`. -/
theorem norm_stirlingSeriesRem_le {n : ℕ} (hn : 1 ≤ n) {y : ℂ} (hy : y ∈ slitPlane) :
    ‖DLMF.stirlingSeriesRem n y‖ ≤ (2 * ‖y‖ / (‖y‖ + y.re)) ^ n * (stirlingCoeffT n / ‖y‖ ^ (2 * n - 1)) := by
  have h := DLMF.dlmf_5_11_ii_complex hn hy
  have e : ‖DLMF.stirlingFirst n y‖ = stirlingCoeffT n / ‖y‖ ^ (2 * n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [stirlingFirst_eq_term (by omega), stirlingTermC, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_pos (stirlingCoeffT_pos (by omega)), show m + 1 - 1 = m by omega,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  rwa [e, pow_mul, inv_cos_half_arg_sq hy] at h

/-- The derivative of the remainder of Stirling's series is the remainder of the series of `ψ`. -/
theorem hasDerivAt_stirlingSeriesRem {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (DLMF.stirlingSeriesRem n) (DLMF.psiRem n z) z := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 2 * n - 1 = m ∧ 2 * n = m + 1 := ⟨2 * n - 1, rfl, by omega⟩
  have hJ := (DLMF.hasDerivAt_stirlingJ hz).differentiableAt.hasDerivAt
  have hterm : ∀ s ∈ range m, HasDerivAt (fun w : ℂ => DLMF.stirlingSeriesCoeff s * w ^ (-(s : ℤ)))
      (DLMF.stirlingSeriesCoeff s * ((-(s : ℤ) : ℤ) * z ^ (-(s : ℤ) - 1))) z := fun s _ =>
    (hasDerivAt_zpow (-(s : ℤ)) z (Or.inl hz0)).const_mul _
  have hd := hJ.fun_sub (HasDerivAt.fun_sum hterm)
  have hf : DLMF.stirlingSeriesRem n = fun w => DLMF.stirlingJ w - ∑ s ∈ range m, DLMF.stirlingSeriesCoeff s * w ^ (-(s : ℤ)) := by
    funext w; rw [DLMF.stirlingSeriesRem, hm1]
  have e : deriv DLMF.stirlingJ z - ∑ s ∈ range m, DLMF.stirlingSeriesCoeff s * ((-(s : ℤ) : ℤ) * z ^ (-(s : ℤ) - 1))
      = DLMF.psiRem n z := by
    rw [DLMF.psiRem, DLMF.digamma_eq_log_sub_add_deriv hz, hm2, sum_range_succ']
    have e2 : ∀ s ∈ range m, DLMF.psiCoeff (s + 1) * z ^ (-((s + 1 : ℕ) : ℤ))
        = (if s = 0 then -1 / (2 * z) else 0) + DLMF.stirlingSeriesCoeff s * ((-(s : ℤ) : ℤ) * z ^ (-(s : ℤ) - 1)) := fun s _ => by
      by_cases hs : s = 0
      · subst hs
        simp only [DLMF.psiCoeff, DLMF.stirlingSeriesCoeff, zero_add, ↓reduceIte, one_ne_zero, Nat.cast_one, zpow_neg, zpow_one,
          zero_mul, add_zero]
        field_simp
      · rw [ite_eq_right hs, zero_add, DLMF.psiCoeff, ite_eq_right (by omega), ite_eq_right (by omega), DLMF.stirlingSeriesCoeff,
          ite_eq_right hs, show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by push_cast; ring]
        have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
        have hs1 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : s + 1 ≠ 0)
        push_cast
        field_simp
    rw [sum_congr rfl e2, sum_add_distrib, sum_ite_eq' (range m) 0 fun _ => -1 / (2 * z),
      ite_eq_left (mem_range.mpr (by omega))]
    simp only [DLMF.psiCoeff, ↓reduceIte, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    ring
  rw [← e, hf]
  exact hd

/-- The remainder is real on the positive real axis. -/
theorem stirlingSeriesRem_ofReal_im {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) : (DLMF.stirlingSeriesRem n (x : ℂ)).im = 0 := by
  rw [DLMF.stirlingSeriesRem_ofReal hn hx, ofReal_im]

/-- `2r / (r + x)` grows with `r`. -/
theorem secSq_mono {x r r' : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (h : r ≤ r') : 2 * r / (r + x) ≤ 2 * r' / (r' + x) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The imaginary part of the remainder**: `|Im R_n(x + ib)| ≤ |b| U^(n+1) (2n−1) a_n / x^(2n)`. -/
theorem abs_im_stirlingSeriesRem_le {n : ℕ} (hn : 1 ≤ n) {y : ℂ} (hy : 0 < y.re) :
    |(DLMF.stirlingSeriesRem n y).im| ≤
      |y.im| * ((2 * ‖y‖ / (‖y‖ + y.re)) ^ (n + 1) * (((2 * n - 1 : ℕ) : ℝ) * stirlingCoeffT n / y.re ^ (2 * n))) := by
  set x := y.re with hx
  set U := 2 * ‖y‖ / (‖y‖ + x) with hU
  have hU1 : 1 ≤ U := one_le_secSq hy
  have hcoef := stirlingCoeffT_pos hn
  set C := U ^ (n + 1) * (((2 * n - 1 : ℕ) : ℝ) * stirlingCoeffT n / x ^ (2 * n)) with hC
  -- the bound of the derivative on the segment from `x` to `y`
  have hseg : ∀ w ∈ segment ℝ (x : ℂ) y, w.re = x ∧ ‖w‖ ≤ ‖y‖ := fun w hw => by
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hw
    have hre : (α • (x : ℂ) + β • y).re = x := by
      simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_zero]
      rw [← hx]; nlinarith
    have him : (α • (x : ℂ) + β • y).im = β * y.im := by
      simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul, add_zero, zero_add]
    refine ⟨hre, ?_⟩
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    rw [Complex.normSq_apply, Complex.normSq_apply, hre, him, ← hx]
    have hβ1 : β ≤ 1 := by linarith
    nlinarith [mul_self_nonneg y.im, mul_nonneg hβ (sub_nonneg.mpr hβ1)]
  have hbound : ∀ w ∈ segment ℝ (x : ℂ) y, ‖DLMF.psiRem n w‖ ≤ C := fun w hw => by
    obtain ⟨hre, hnw⟩ := hseg w hw
    have hw' : w ∈ slitPlane := mem_slitPlane_of_re_pos (by rw [hre]; exact hy)
    have hw0 := slitPlane_ne_zero hw'
    have hnw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hxw : x ≤ ‖w‖ := by rw [← hre]; exact Complex.re_le_norm w
    have h := DLMF.dlmf_5_11_ii_psi_complex hn hw'
    have hc := DLMF.cos_half_arg_pos hw'
    have hc1 : 1 ≤ (Real.cos (arg w / 2))⁻¹ := (one_le_inv₀ hc).mpr (Real.cos_le_one _)
    have hsec : (Real.cos (arg w / 2))⁻¹ ^ (2 * n + 1) ≤ U ^ (n + 1) := by
      calc (Real.cos (arg w / 2))⁻¹ ^ (2 * n + 1) ≤ (Real.cos (arg w / 2))⁻¹ ^ (2 * (n + 1)) :=
            pow_le_pow_right₀ hc1 (by omega)
        _ = (2 * ‖w‖ / (‖w‖ + w.re)) ^ (n + 1) := by rw [pow_mul, inv_cos_half_arg_sq hw']
        _ ≤ U ^ (n + 1) := by
            rw [hre]
            exact pow_le_pow_left₀ (by positivity) (secSq_mono hy hnw0.le hnw) _
    have hfirst : ‖DLMF.psiFirst n w‖ ≤ ((2 * n - 1 : ℕ) : ℝ) * stirlingCoeffT n / x ^ (2 * n) := by
      have hb := bernoulli_div_eq_stirlingCoeffT hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h21 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hB : |(bernoulli (2 * n) : ℝ)| = 2 * n * (2 * n - 1) * stirlingCoeffT n := by
        have : (bernoulli (2 * n) : ℝ) = 2 * n * (2 * n - 1) * ((-1) ^ (n + 1) * stirlingCoeffT n) := by
          rw [← hb]; field_simp
        rw [this, abs_mul, abs_mul (2 * (n : ℝ)), abs_mul ((-1 : ℝ) ^ (n + 1)), abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hcoef, abs_of_pos h21, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
      rw [DLMF.psiFirst_eq hn, norm_div, norm_neg, norm_mul, norm_pow, norm_mul, Complex.norm_ratCast, Complex.norm_natCast,
        Complex.norm_ofNat, show ((bernoulli (2 * n) : ℚ) : ℝ) = (bernoulli (2 * n) : ℝ) from rfl, hB, Nat.cast_sub (by omega)]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : x ^ (2 * n) ≤ ‖w‖ ^ (2 * n) := pow_le_pow_left₀ hy.le hxw _
      have h0 : 0 ≤ (2 * (n : ℝ) - 1) * stirlingCoeffT n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg h0 (by positivity : (0 : ℝ) ≤ 2 * n))]
    calc ‖DLMF.psiRem n w‖ ≤ (Real.cos (arg w / 2))⁻¹ ^ (2 * n + 1) * ‖DLMF.psiFirst n w‖ := h
      _ ≤ U ^ (n + 1) * (((2 * n - 1 : ℕ) : ℝ) * stirlingCoeffT n / x ^ (2 * n)) :=
          mul_le_mul hsec hfirst (norm_nonneg _) (by positivity)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := DLMF.stirlingSeriesRem n) (f' := DLMF.psiRem n)
    (s := segment ℝ (x : ℂ) y) (fun w hw => (hasDerivAt_stirlingSeriesRem hn
      (mem_slitPlane_of_re_pos (by rw [(hseg w hw).1]; exact hy))).hasDerivWithinAt) hbound (convex_segment _ _)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hyx : ‖y - (x : ℂ)‖ = |y.im| := by
    have : y - (x : ℂ) = (y.im : ℂ) * I := by apply Complex.ext <;> simp [hx]
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc |(DLMF.stirlingSeriesRem n y).im| = |(DLMF.stirlingSeriesRem n y - DLMF.stirlingSeriesRem n (x : ℂ)).im| := by
        rw [sub_im, stirlingSeriesRem_ofReal_im hn hy, sub_zero]
    _ ≤ ‖DLMF.stirlingSeriesRem n y - DLMF.stirlingSeriesRem n (x : ℂ)‖ := Complex.abs_im_le_norm _
    _ ≤ C * ‖y - (x : ℂ)‖ := hmv
    _ = |y.im| * C := by rw [hyx, mul_comm]

/-! ### The shift and the reflection -/

/-- `Γ(u + δ) = Γ(u) ∏_{j<δ} (u + j)` in the right half plane. -/
theorem Gamma_mul_prod {u : ℂ} (hu : 0 < u.re) (δ : ℕ) : Gamma (u + δ) = Gamma u * ∏ j ∈ range δ, (u + j) := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    have h0 : u + (δ : ℂ) ≠ 0 := fun h => by
      have := congrArg re h
      simp only [add_re, natCast_re, zero_re] at this
      linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
    rw [show u + ((δ + 1 : ℕ) : ℂ) = u + (δ : ℂ) + 1 by push_cast; ring, Complex.Gamma_add_one _ h0, ih, prod_range_succ]
    ring

/-- The exponent of Stirling's formula without Binet's function. -/
noncomputable def stirlingMain (y : ℂ) : ℂ := (y - 1 / 2) * Complex.log y - y + ((Real.log (2 * π) / 2 : ℝ) : ℂ)

/-- **Stirling's formula after a shift**: `Γ(u) ∏_{j<δ} (u + j) = exp (stirlingMain y + J(y))`, `y = u + δ`. -/
theorem gamma_mul_prod_eq_exp {u : ℂ} (hu : 0 < u.re) (δ : ℕ) :
    Gamma u * ∏ j ∈ range δ, (u + j) = cexp (stirlingMain (u + δ) + DLMF.stirlingJ (u + δ)) := by
  have hy : u + (δ : ℂ) ∈ slitPlane := mem_slitPlane_of_re_pos (by
    simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
  rw [← Gamma_mul_prod hu, DLMF.Gamma_eq_exp_stirlingJ hy, stirlingMain]
  congr 2
  rw [show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log (by positivity)]
  push_cast
  ring

/-- **The reflection formula** off the real axis. -/
theorem gamma_reflect {z : ℂ} (hz : z.im ≠ 0) : Gamma z * (Complex.sin (π * z) * Gamma (1 - z)) = π := by
  have hs : Complex.sin (π * z) ≠ 0 := fun h => by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have : z = k := by
      have : (π : ℂ) * z = π * k := by rw [hk]; ring
      exact mul_left_cancel₀ hπ this
    rw [this] at hz
    simp at hz
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [mul_comm (Complex.sin _), ← mul_assoc, h, div_mul_cancel₀ _ hs]

/-- `sin (π (k + d + ib)) = (−1)^k (sin (πd) cosh (πb) + i cos (πd) sinh (πb))`. -/
theorem sin_pi_mul_eq (k : ℤ) (d b : ℝ) :
    Complex.sin (π * ((k : ℂ) + d + b * I)) = (((-1 : ℝ) ^ k : ℝ) : ℂ) *
      ⟨Real.sin (π * d) * Real.cosh (π * b), Real.cos (π * d) * Real.sinh (π * b)⟩ := by
  have e : (π : ℂ) * ((k : ℂ) + d + b * I) = ((π * d : ℝ) : ℂ) + ((π * b : ℝ) : ℂ) * I + k * π := by push_cast; ring
  rw [e, Complex.sin_antiperiodic.add_int_mul_eq, Int.cast_negOnePow, Complex.sin_add_mul_I, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  congr 1
  · push_cast; rfl
  · apply Complex.ext <;>
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;> ring

end Azurite.CGamma
