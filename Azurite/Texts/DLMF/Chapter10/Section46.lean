/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section6
public import Azurite.Texts.DLMF.Chapter5.Section9Hankel
public import Azurite.Texts.DLMF.Chapter6.Section2Sine
public import Azurite.Texts.DLMF.Chapter7.Section6
public import Azurite.Texts.DLMF.Chapter10.Section25Def

@[expose] public section

/-!
# DLMF §10.46: the generalized Bessel function and the Mittag-Leffler function

`φ(ρ, β; z) = ∑ z^k/(k! Γ(ρk + β))`, `ρ > −1` (`wrightPhi`), and `E_{a,b}(z) = ∑ z^k/Γ(ak + b)`, `a > 0`
(`mittagLefflerE`). Both series converge for all `z` and define entire functions
(`mittagLefflerE_entire`, `wrightPhi_entire`): `1/|Γ(ak + b)|` decreases faster than any geometric sequence
(5.6.7 and `Γ(x) ≥ M^{x−1}e^{−M}`), and for `−1 < ρ < 0` the reflection formula and `Γ(p)Γ(q) ≤ Γ(p+q)` give
`1/(k!|Γ(ρk + β)|) ≤ C/Γ((1+ρ)k + ℜβ)`.

The Laplace transform of `φ`, for `ρ > 0`, is `laplace_wrightPhi`; `−1 < ρ < 0` is in `Section46Laplace`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 10.46.1**: the generalized Bessel function `φ(ρ, β; z) = ∑ z^k/(k! Γ(ρk + β))`, `ρ > −1`. -/
noncomputable def wrightPhi (ρ : ℝ) (β z : ℂ) : ℂ := ∑' k : ℕ, z ^ k / (k ! * Gamma (ρ * k + β))

/-- **DLMF 10.46.3**: the Mittag-Leffler function `E_{a,b}(z) = ∑ z^k/Γ(ak + b)`, `a > 0`. -/
noncomputable def mittagLefflerE (a : ℝ) (b z : ℂ) : ℂ := ∑' k : ℕ, z ^ k / Gamma (a * k + b)

/-! ### Convergence -/

/-- `Γ(x) ≥ M^{x−1}e^{−M}`, `x ≥ 1`, `M > 0`. -/
theorem rpow_mul_exp_neg_le_Gamma {x M : ℝ} (hx : 1 ≤ x) (hM : 0 < M) :
    M ^ (x - 1) * Real.exp (-M) ≤ Real.Gamma x := by
  have hi := Real.GammaIntegral_convergent (show 0 < x by linarith)
  have hsub : Ioi M ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hM.le
  rw [Real.Gamma_eq_integral (by linarith), ← integral_exp_neg_Ioi M, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on ((integrableOn_exp_neg_Ioi M).const_mul _) (hi.mono_set hsub)
    measurableSet_Ioi fun t ht => ?_) (setIntegral_mono_set hi ?_ (ae_of_all _ fun x hx => hsub hx))
  · have ht' : M ≤ t := le_of_lt ht
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le ht' (by linarith)) (Real.exp_pos _).le
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have : (0 : ℝ) < t := ht
    simp only [Pi.zero_apply]; positivity

/-- `1/|Γ(w)| ≤ C/Γ(ℜw)`, `ℜw ≥ ½`, with `C` depending on `ℑw` only. -/
theorem norm_inv_Gamma_le_inv_Gamma_re {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖(Gamma w)⁻¹‖ ≤ √(Real.cosh (π * w.im)) * (Real.Gamma w.re)⁻¹ := by
  have h := dlmf_5_6_7 hw w.im
  rw [re_add_im] at h
  have hc := Real.cosh_pos (π * w.im)
  have hG := Real.Gamma_pos_of_pos (show 0 < w.re by linarith)
  have hs : 0 < √(Real.cosh (π * w.im)) := Real.sqrt_pos.2 hc
  rw [one_div, Real.sqrt_inv] at h
  rw [norm_inv]
  calc _ ≤ ((√(Real.cosh (π * w.im)))⁻¹ * Real.Gamma w.re)⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by rw [mul_inv, inv_inv]

theorem eventually_linear_ge {a : ℝ} (ha : 0 < a) (c m : ℝ) : ∀ᶠ k : ℕ in atTop, m ≤ a * k + c :=
  (tendsto_atTop_add_const_right _ c
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).eventually_ge_atTop m

/-- The Mittag-Leffler series converges for all `z`, `a > 0`, `b ∈ ℂ`. -/
theorem mittagLefflerE_coeff {a : ℝ} (ha : 0 < a) (b : ℂ) :
    IsEntireCoeff fun k => (Gamma (a * k + b))⁻¹ := fun R hR => by
  set M : ℝ := (2 * R + 1) ^ a⁻¹ with hM
  have h2 : 0 < 2 * R + 1 := by linarith
  have hM0 : 0 < M := Real.rpow_pos_of_pos h2 _
  set K : ℝ := √(Real.cosh (π * b.im)) * (M ^ (b.re - 1) * Real.exp (-M))⁻¹ with hK
  refine Summable.of_norm_bounded_eventually_nat (g := fun k => K * (1 / 2) ^ k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K) ?_
  filter_upwards [eventually_linear_ge ha b.re 1] with k hk
  have hre : ((a : ℂ) * k + b).re = a * k + b.re := by simp
  have him : ((a : ℂ) * k + b).im = b.im := by simp
  have h1 := norm_inv_Gamma_le_inv_Gamma_re (w := a * k + b) (by rw [hre]; linarith)
  rw [hre, him] at h1
  have h3 := rpow_mul_exp_neg_le_Gamma hk hM0
  have h4 : M ^ (a * k + b.re - 1) = (2 * R + 1) ^ k * M ^ (b.re - 1) := by
    rw [show a * k + b.re - 1 = a * k + (b.re - 1) by ring, Real.rpow_add hM0, Real.rpow_mul hM0.le, hM,
      ← Real.rpow_mul h2.le, inv_mul_cancel₀ ha.ne', Real.rpow_one, Real.rpow_natCast]
  rw [h4] at h3
  have h5 : (Real.Gamma (a * k + b.re))⁻¹ ≤ ((2 * R + 1) ^ k * M ^ (b.re - 1) * Real.exp (-M))⁻¹ :=
    inv_anti₀ (by positivity) h3
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (pow_nonneg hR k)]
  have h6 : R ^ k * ((2 * R + 1) ^ k)⁻¹ ≤ (1 / 2) ^ k := by
    rw [← inv_pow, ← mul_pow, ← div_eq_mul_inv]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_div_iff₀ h2 two_pos]; linarith
  calc _ ≤ √(Real.cosh (π * b.im)) * ((2 * R + 1) ^ k * M ^ (b.re - 1) * Real.exp (-M))⁻¹ * R ^ k := by
        gcongr; exact h1.trans (by gcongr)
    _ = K * (R ^ k * ((2 * R + 1) ^ k)⁻¹) := by rw [hK, mul_assoc ((2 * R + 1) ^ k), mul_inv]; ring
    _ ≤ _ := by gcongr

/-- `Γ(p)Γ(q) ≤ Γ(p + q)`, `p, q ≥ 1`. -/
theorem Gamma_mul_Gamma_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Real.Gamma p * Real.Gamma q ≤ Real.Gamma (p + q) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := p) (t := q) (by simpa using by linarith)
    (by simpa using by linarith)
  have hB : ‖betaIntegral p q‖ ≤ 1 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := fun x : ℝ => (x : ℂ) ^ ((p : ℂ) - 1) * (1 - (x : ℂ)) ^ ((q : ℂ) - 1)) fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        have e1 : (x : ℂ) ^ ((p : ℂ) - 1) = ((x ^ (p - 1) : ℝ) : ℂ) := by
          rw [ofReal_cpow hx.1.le]; push_cast; rfl
        have e2 : (1 - (x : ℂ)) ^ ((q : ℂ) - 1) = (((1 - x) ^ (q - 1) : ℝ) : ℂ) := by
          rw [ofReal_cpow (by linarith [hx.2])]; push_cast; rfl
        have a1 := Real.rpow_le_one hx.1.le hx.2 (show 0 ≤ p - 1 by linarith)
        have a2 := Real.rpow_le_one (show 0 ≤ 1 - x by linarith [hx.2]) (by linarith [hx.1])
          (show 0 ≤ q - 1 by linarith)
        have a3 := Real.rpow_nonneg hx.1.le (p - 1)
        have a4 := Real.rpow_nonneg (show 0 ≤ 1 - x by linarith [hx.2]) (q - 1)
        rw [e1, e2, norm_mul, norm_real, norm_real, Real.norm_of_nonneg a3, Real.norm_of_nonneg a4]
        exact (mul_le_mul a1 a2 a4 zero_le_one).trans (one_mul 1).le
    simpa [betaIntegral] using h1
  have hG := Real.Gamma_pos_of_pos (show 0 < p + q by linarith)
  have h2 := congrArg norm h
  rw [← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, norm_mul, norm_mul,
    norm_real, norm_real, norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le, Real.norm_of_nonneg hG.le] at h2
  rw [h2]
  exact mul_le_of_le_one_right hG.le hB

/-- The series 10.46.1 converges for all `z`, `ρ > −1`, `β ∈ ℂ`. -/
theorem wrightPhi_coeff {ρ : ℝ} (hρ : -1 < ρ) (β : ℂ) :
    IsEntireCoeff fun k => ((k ! : ℂ) * Gamma (ρ * k + β))⁻¹ := fun R hR => by
  have hfac : ∀ k : ℕ, (1 : ℝ) ≤ k ! := fun k => by exact_mod_cast Nat.factorial_pos k
  rcases lt_trichotomy ρ 0 with h | h | h
  · -- `−1 < ρ < 0`: reflection
    set q : ℕ → ℝ := fun k => (1 + ρ) * k + β.re with hq
    have hc := (mittagLefflerE_coeff (a := 1 + ρ) (by linarith) (β.re : ℂ)) R hR
    set K : ℝ := Real.exp (π * |β.im|) / π with hK
    refine Summable.of_norm_bounded_eventually_nat (hc.mul_left K) ?_
    filter_upwards [eventually_linear_ge (show 0 < 1 + ρ by linarith) β.re 1,
      eventually_linear_ge (show 0 < -ρ by linarith) (1 - β.re) 1] with k h1 h2
    set w : ℂ := ρ * k + β with hw
    have hwre : (1 - w).re = -ρ * k + (1 - β.re) := by simp [hw]; ring
    have hwim : (π * w).im = π * β.im := by simp [hw]
    have hG0 : Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hwre]; linarith)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hrefl : (Gamma w)⁻¹ = Gamma (1 - w) * Complex.sin (π * w) / π := by
      have h3 := Complex.Gamma_mul_Gamma_one_sub w
      have h4 : Gamma w = π / (Complex.sin (π * w) * Gamma (1 - w)) := by
        rw [← div_div, eq_div_iff hG0]; exact h3
      rw [h4, inv_div]; ring
    have hn1 : ‖Gamma (1 - w)‖ ≤ Real.Gamma (-ρ * k + (1 - β.re)) := by
      rw [← hwre]
      have := dlmf_5_6_6 (x := (1 - w).re) (fun m e => by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [hwre] at e; linarith) (1 - w).im
      rwa [re_add_im, abs_of_pos (Real.Gamma_pos_of_pos (by rw [hwre]; linarith))] at this
    have hn2 : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |β.im|) := by
      refine (norm_sin_le_exp_abs_im _).trans (le_of_eq ?_)
      rw [hwim, abs_mul, abs_of_pos Real.pi_pos]
    have hqpos := Real.Gamma_pos_of_pos (show 0 < (1 + ρ) * k + β.re by linarith)
    have hB := Gamma_mul_Gamma_le h2 h1
    rw [show -ρ * k + (1 - β.re) + ((1 + ρ) * k + β.re) = k + 1 by ring, Real.Gamma_nat_eq_factorial] at hB
    have hkf : (0 : ℝ) < k ! := by linarith [hfac k]
    have hB2 : Real.Gamma (-ρ * k + (1 - β.re)) * ((k ! : ℝ))⁻¹ ≤ (Real.Gamma ((1 + ρ) * k + β.re))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hkf, inv_mul_eq_div, le_div_iff₀ hqpos]; exact hB
    have hE : ‖(Gamma (((1 + ρ : ℝ) : ℂ) * k + (β.re : ℂ)))⁻¹‖ = (Real.Gamma ((1 + ρ) * k + β.re))⁻¹ := by
      rw [show ((1 + ρ : ℝ) : ℂ) * k + (β.re : ℂ) = (((1 + ρ) * k + β.re : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, norm_inv, norm_real, Real.norm_of_nonneg hqpos.le]
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (pow_nonneg hR k), hE, mul_inv, hrefl, norm_mul, norm_inv,
      Complex.norm_natCast, norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hΓ := Real.Gamma_pos_of_pos (show 0 < -ρ * k + (1 - β.re) by linarith)
    calc _ ≤ (k ! : ℝ)⁻¹ * (Real.Gamma (-ρ * k + (1 - β.re)) * Real.exp (π * |β.im|) / π) * R ^ k := by gcongr
      _ = K * (Real.Gamma (-ρ * k + (1 - β.re)) * (k ! : ℝ)⁻¹ * R ^ k) := by rw [hK]; ring
      _ ≤ _ := by gcongr
  · subst h
    refine ((Real.summable_pow_div_factorial R).mul_left ‖(Gamma β)⁻¹‖).congr fun k => ?_
    beta_reduce
    rw [ofReal_zero, zero_mul, zero_add, mul_inv, norm_mul, norm_inv (k ! : ℂ), Complex.norm_natCast]; ring
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (mittagLefflerE_coeff h β R hR)
    beta_reduce
    rw [mul_inv, norm_mul, norm_inv (k ! : ℂ), Complex.norm_natCast]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hfac k))

theorem wrightPhi_eq_pseries (ρ : ℝ) (β z : ℂ) :
    wrightPhi ρ β z = pseries (fun k => ((k ! : ℂ) * Gamma (ρ * k + β))⁻¹) z :=
  tsum_congr fun k => by rw [div_eq_mul_inv, mul_comm]

theorem mittagLefflerE_eq_pseries (a : ℝ) (b z : ℂ) :
    mittagLefflerE a b z = pseries (fun k => (Gamma (a * k + b))⁻¹) z :=
  tsum_congr fun k => by rw [div_eq_mul_inv, mul_comm]

/-- **DLMF 10.46.1**: the series converges to `φ(ρ, β; z)` for all `β, z ∈ ℂ`, `ρ > −1`. -/
theorem dlmf_10_46_1 {ρ : ℝ} (hρ : -1 < ρ) (β z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / (k ! * Gamma (ρ * k + β))) (wrightPhi ρ β z) :=
  (((wrightPhi_coeff hρ β).summable z).congr fun k => by rw [div_eq_mul_inv, mul_comm]).hasSum

/-- **DLMF 10.46.3**: the series converges to `E_{a,b}(z)` for all `b, z ∈ ℂ`, `a > 0`. -/
theorem dlmf_10_46_3 {a : ℝ} (ha : 0 < a) (b z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / Gamma (a * k + b)) (mittagLefflerE a b z) :=
  (((mittagLefflerE_coeff ha b).summable z).congr fun k => by rw [div_eq_mul_inv, mul_comm]).hasSum

/-- `φ(ρ, β; z)` is entire in `z`, `ρ > −1`. -/
theorem wrightPhi_entire {ρ : ℝ} (hρ : -1 < ρ) (β : ℂ) : Differentiable ℂ (wrightPhi ρ β) := by
  rw [show wrightPhi ρ β = _ from funext (wrightPhi_eq_pseries ρ β)]
  exact fun z => ((wrightPhi_coeff hρ β).hasDerivAt z).differentiableAt

/-- `E_{a,b}(z)` is entire in `z`, `a > 0`. -/
theorem mittagLefflerE_entire {a : ℝ} (ha : 0 < a) (b : ℂ) : Differentiable ℂ (mittagLefflerE a b) := by
  rw [show mittagLefflerE a b = _ from funext (mittagLefflerE_eq_pseries a b)]
  exact fun z => ((mittagLefflerE_coeff ha b).hasDerivAt z).differentiableAt

/-! ### Special cases -/

/-- **DLMF 10.46.2**: `I_ν(z) = (½z)^νφ(1, ν + 1; ¼z²)`. -/
theorem dlmf_10_46_2 (ν z : ℂ) : besselI ν z = (1 / 2 * z) ^ ν * wrightPhi 1 (ν + 1) (1 / 4 * z ^ 2) := by
  rw [besselI, wrightPhi]
  congr 1
  refine tsum_congr fun k => ?_
  rw [ofReal_one, one_mul, show (k : ℂ) + (ν + 1) = ν + k + 1 by ring]

/-- The companion of 10.46.2 for `J_ν` (10.2.2): `J_ν(z) = (½z)^νφ(1, ν + 1; −¼z²)`. -/
theorem besselJ_eq_wrightPhi (ν z : ℂ) :
    besselJ ν z = (1 / 2 * z) ^ ν * wrightPhi 1 (ν + 1) (-(1 / 4 * z ^ 2)) := by
  rw [besselJ_eq_mul_besselE, besselE, wrightPhi]
  congr 1
  refine tsum_congr fun k => ?_
  rw [ofReal_one, one_mul, show (k : ℂ) + (ν + 1) = ν + k + 1 by ring, besselC, neg_pow (1 / 4 * z ^ 2)]
  ring

/-- `E_{1,1}(z) = e^z`. -/
theorem mittagLefflerE_one_one (z : ℂ) : mittagLefflerE 1 1 z = cexp z := by
  refine (dlmf_10_46_3 one_pos 1 z).unique ?_
  have h := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun k => ?_
  rw [ofReal_one, one_mul, Complex.Gamma_nat_eq_factorial]

/-- `E_{2,1}(z²) = cosh z`. -/
theorem mittagLefflerE_two_one (z : ℂ) : mittagLefflerE 2 1 (z ^ 2) = Complex.cosh z := by
  refine (dlmf_10_46_3 two_pos 1 (z ^ 2)).unique ((Complex.hasSum_cosh z).congr_fun fun k => ?_)
  rw [show ((2 : ℝ) : ℂ) * k + 1 = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial,
    pow_mul]

/-- `E_{1/2,1}(iz) = w(z) = e^{−z²}erfc(−iz)` (7.6.3). -/
theorem mittagLefflerE_half_one (z : ℂ) : mittagLefflerE (1 / 2) 1 (I * z) = faddeeva z := by
  refine (dlmf_10_46_3 (by norm_num) 1 (I * z)).unique ((dlmf_7_6_3 z).congr_fun fun k => ?_)
  rw [show ((1 / 2 : ℝ) : ℂ) * k = k / 2 by push_cast; ring]

/-! ### The Laplace transform, `ρ > 0` -/

/-- `∫₀^∞ t^ke^{−st} dt = k!/s^{k+1}`, `ℜs > 0`. -/
theorem integral_pow_mul_cexp_neg {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * cexp (-(s * t))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-(s * t)) = (k ! : ℂ) / s ^ (k + 1) := by
  have hk : 0 < ((k : ℂ) + 1).re := by simp; positivity
  have h1 := integrableOn_cpow_sub_one_mul_cexp_neg hk hs
  have h2 := integral_cpow_mul_cexp_neg hk hs
  simp only [add_sub_cancel_right, cpow_natCast] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  rw [Complex.Gamma_nat_eq_factorial, cpow_neg, show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
    cpow_natCast]
  rfl

/-- "The Laplace transform of `φ(ρ, β; z)` can be expressed in terms of the Mittag-Leffler function" (§10.46),
`ρ > 0`: `∫₀^∞ e^{−st}φ(ρ, β; zt) dt = s^{−1}E_{ρ,β}(z/s)`, `ℜs > 0`. -/
theorem laplace_wrightPhi {ρ : ℝ} (hρ : 0 < ρ) (β z : ℂ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * wrightPhi ρ β (z * t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * wrightPhi ρ β (z * t) = 1 / s * mittagLefflerE ρ β (z / s) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  set F : ℕ → ℝ → ℂ := fun k t => z ^ k / (k ! * Gamma (ρ * k + β)) * ((t : ℂ) ^ k * cexp (-(s * t))) with hF
  have hint : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k => (integral_pow_mul_cexp_neg hs k).1.const_mul _
  have hval : ∀ k, ∫ t in Ioi (0 : ℝ), F k t = 1 / s * ((z / s) ^ k / Gamma (ρ * k + β)) := fun k => by
    have hkf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [hF, integral_const_mul, (integral_pow_mul_cexp_neg hs k).2, div_pow, pow_succ]
    field_simp
  have hnorm : ∀ k, ∫ t in Ioi (0 : ℝ), ‖F k t‖ = 1 / s.re * (‖(Gamma (ρ * k + β))⁻¹‖ * (‖z‖ / s.re) ^ k) :=
    fun k => by
      have hkf : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have e : ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ = ‖z‖ ^ k / (k !) * ‖(Gamma (ρ * k + β))⁻¹‖ *
          (t ^ ((k + 1 : ℝ) - 1) * Real.exp (-(s.re * t))) := fun t ht => by
        have ht0 : (0 : ℝ) < t := ht
        have h1 : ‖cexp (-(s * t))‖ = Real.exp (-(s.re * t)) := by rw [Complex.norm_exp]; simp
        rw [hF, norm_mul, norm_div, norm_mul, norm_mul, h1, norm_pow, norm_pow, norm_real,
          Real.norm_of_nonneg ht0.le, Complex.norm_natCast, norm_inv, add_sub_cancel_right, Real.rpow_natCast]
        rw [div_mul_eq_div_div]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hs, Real.Gamma_nat_eq_factorial,
        show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, div_pow, div_pow,
        one_pow, pow_succ]
      field_simp
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    simp only [hnorm]
    exact (mittagLefflerE_coeff hρ β (‖z‖ / s.re) (by positivity)).mul_left _
  have hpt : ∀ t : ℝ, HasSum (fun k => F k t) (cexp (-(s * t)) * wrightPhi ρ β (z * t)) := fun t => by
    refine ((dlmf_10_46_1 (by linarith : -1 < ρ) β (z * t)).mul_left (cexp (-(s * t)))).congr_fun fun k => ?_
    rw [hF, mul_pow]; ring
  have h1 := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [(hpt _).tsum_eq] at h1
  refine ⟨?_, h1.unique ?_⟩
  · have hc : Continuous fun t : ℝ => cexp (-(s * t)) * wrightPhi ρ β (z * t) :=
      (by fun_prop : Continuous fun t : ℝ => cexp (-(s * t))).mul
        ((wrightPhi_entire (by linarith : -1 < ρ) β).continuous.comp (by fun_prop))
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    have h2 : ∀ t : ℝ, ‖cexp (-(s * t)) * wrightPhi ρ β (z * t)‖ₑ ≤ ∑' k, ‖F k t‖ₑ := fun t => by
      rw [← (hpt t).tsum_eq]; exact eNorm_tsum_le_tsum_eNorm
    refine lt_of_le_of_lt (lintegral_mono h2) ?_
    rw [lintegral_tsum fun k => (hint k).1.eNorm]
    simp only [← fun k => ofReal_integral_norm_eq_lintegral_eNorm (hint k)]
    exact hsum.tsum_ofReal_lt_top
  · simp only [hval]
    exact (dlmf_10_46_3 hρ β (z / s)).mul_left (1 / s)

end Azurite.DLMF
