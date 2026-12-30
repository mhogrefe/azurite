/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11SaddleComplex

@[expose] public section

/-!
# §8.11(iv): `γ*(1 − a, −x)` for large `a`, bounded `(x − a)/(2a)^{1/2}` (8.11.11)

**The function.** `incGammaStarW b w = e^{−bw}(1 − Γ(b, e^w)/Γ(b))` is `γ*(b, e^w)` on the Riemann
surface of the logarithm: it is `incGammaStarCont b (e^w)` for `|ℑw| < π` (`incGammaStarW_log`)
and has period `2πi` in `w` (`incGammaStarW_add_two_pi_I`, from 8.19.18), so it is a
single-valued function of `z = e^w`. `γ*(1 − a, −x)` is its value at `w = ln x + πi`; it is real
(`incGammaStarW_neg_real`).

**The proof** (Tricomi). With `U(x) = Γ(1 − a, x e^{πi})`,
`x^{1−a} γ*(1 − a, −x) = −cos(πa) + (sin(πa) Γ(a)/π) ℜ(e^{πia} U(x))`, and
`e^{πia} U(x) = e^{πia} U(a) + ∫_a^x e^t t^{−a} dt`. The first term is `Γ(z + 1, z)` at
`z = a e^{πi}`: by 8.11.12 on the ray `ph z = π` (`saddleG_bound`),
`ℜ(e^{πia} U(a)) = a^{−a} e^a (2/3 + O(1/a))`. The integral is expanded as in 8.11.10.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-- `γ*(b, e^w)` on the Riemann surface of the logarithm. -/
noncomputable def incGammaStarW (b w : ℂ) : ℂ :=
  cexp (-(b * w)) * (1 - incGammaUpperW b w * (Gamma b)⁻¹)

theorem incGammaStarW_log (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaStarW b (Complex.log z) = incGammaStarCont b z := by
  rw [incGammaStarW, incGammaStarCont, incGammaUpperW_log b hz,
    cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
  congr 2; ring

theorem inv_Gamma_mul_inv_Gamma_one_sub (b : ℂ) :
    (Gamma b)⁻¹ * (Gamma (1 - b))⁻¹ = Complex.sin (π * b) / π := by
  rw [← mul_inv, Complex.Gamma_mul_Gamma_one_sub, inv_div]

/-- **8.2.9 on the Riemann surface**, in the form `1 − Γ(b, ze^{2πi})/Γ(b) = e^{2πib}(1 − Γ(b, z)/Γ(b))`. -/
theorem one_sub_incGammaUpperW_add_two_pi_I (b w : ℂ) :
    1 - incGammaUpperW b (w + 2 * π * I) * (Gamma b)⁻¹ =
      cexp (2 * π * I * b) * (1 - incGammaUpperW b w * (Gamma b)⁻¹) := by
  have h := eiC_eq (1 - b) w
  rw [eiC_eq_connConst, connConst] at h
  have e1 : cexp (2 * π * I * (1 - b)) = (cexp (2 * π * I * b))⁻¹ := by
    rw [← Complex.exp_neg, show 2 * π * I * (1 - b) = -(2 * π * I * b) + 2 * π * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have e2 : cexp (π * I * (1 - b)) = -(cexp (π * I * b))⁻¹ := by
    rw [← Complex.exp_neg, show (π : ℂ) * I * (1 - b) = -(π * I * b) + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have e3 : cexp (2 * π * I * b) = cexp (π * I * b) ^ 2 := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hs : Complex.sin (π * b) = (cexp (-(π * I * b)) - cexp (π * I * b)) * I / 2 := by
    rw [Complex.sin]; congr 3 <;> ring_nf
  have hG := inv_Gamma_mul_inv_Gamma_one_sub b
  rw [hs, Complex.exp_neg] at hG
  have hE : cexp (π * I * b) ≠ 0 := Complex.exp_ne_zero _
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [e1, e2, e3, div_eq_mul_inv] at h
  simp only [incGammaUpperW]
  rw [e3]
  have hk : cexp (π * I * b) ^ 2 * (cexp (π * I * b) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 hE)
  have hEi : cexp (π * I * b) * (cexp (π * I * b))⁻¹ = 1 := mul_inv_cancel₀ hE
  have hG2 : 2 * π * ((Gamma b)⁻¹ * (Gamma (1 - b))⁻¹) =
      ((cexp (π * I * b))⁻¹ - cexp (π * I * b)) * I := by
    rw [hG]; field_simp
  have hI : I ^ 2 = -1 := I_sq
  generalize (cexp (π * I * b) ^ 2)⁻¹ = k at *
  generalize (cexp (π * I * b))⁻¹ = Ei at *
  generalize cexp (π * I * b) = E at *
  generalize eiP (1 - b) (w + 2 * π * I) = X at *
  generalize eiP (1 - b) w = Y at *
  generalize (Gamma b)⁻¹ = g at *
  generalize (Gamma (1 - b))⁻¹ = g' at *
  linear_combination (-(E ^ 2 * g)) * h + (X * g) * hk + (I * Ei * E ^ 2) * hG2 +
    (I ^ 2 * ((E * Ei + 1) - E ^ 2)) * hEi + (1 - E ^ 2) * hI

/-- `γ*(b, e^w)` has period `2πi` in `w`: it is a single-valued function of `z = e^w`. -/
theorem incGammaStarW_add_two_pi_I (b w : ℂ) :
    incGammaStarW b (w + 2 * π * I) = incGammaStarW b w := by
  rw [incGammaStarW, one_sub_incGammaUpperW_add_two_pi_I, incGammaStarW, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; ring

theorem incGammaStarW_conj (b w : ℂ) :
    incGammaStarW (starRingEnd ℂ b) (starRingEnd ℂ w) = starRingEnd ℂ (incGammaStarW b w) := by
  simp only [incGammaStarW, map_mul, map_sub, map_one, map_neg, ← Complex.exp_conj, map_inv₀,
    incGammaUpperW_conj, Complex.Gamma_conj]

/-- `γ*(b, −x)` is real for real `b` and `x > 0`. -/
theorem incGammaStarW_neg_real (b : ℝ) (x : ℝ) :
    starRingEnd ℂ (incGammaStarW b (Real.log x + π * I)) = incGammaStarW b (Real.log x + π * I) := by
  rw [← incGammaStarW_conj, Complex.conj_ofReal, ← incGammaStarW_add_two_pi_I]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `U(x) = Γ(1 − a, x e^{πi})`. -/
noncomputable def tricomiU (a x : ℝ) : ℂ := incGammaUpperW (1 - a) (Real.log x + π * I)

theorem cexp_neg_one_sub_mul {a x : ℝ} (hx : 0 < x) :
    cexp (-((1 - (a : ℂ)) * (Real.log x + π * I))) = -((x ^ (a - 1) : ℝ) : ℂ) * cexp (π * I * a) := by
  rw [show -((1 - (a : ℂ)) * (Real.log x + π * I)) =
      ((Real.log x * (a - 1) : ℝ) : ℂ) + π * I * a + -(π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hx]
  ring

/-- `x^{1−a} γ*(1 − a, −x) = −cos(πa) + (1/Γ(1 − a)) ℜ(e^{πia} U(x))`. -/
theorem incGammaStarW_neg_eq {a x : ℝ} (hx : 0 < x) :
    incGammaStarW (1 - a) (Real.log x + π * I) =
      ((x ^ (a - 1) * (-Real.cos (π * a) + (Real.Gamma (1 - a))⁻¹ *
        (cexp (π * I * a) * tricomiU a x).re) : ℝ) : ℂ) := by
  have hreal := incGammaStarW_neg_real (1 - a) x
  rw [show (((1 - a : ℝ) : ℂ)) = 1 - (a : ℂ) by push_cast; ring] at hreal
  have hre := Complex.conj_eq_iff_re.1 hreal
  rw [← hre]
  congr 1
  rw [incGammaStarW, cexp_neg_one_sub_mul hx, ← tricomiU,
    show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv]
  have e : -((x ^ (a - 1) : ℝ) : ℂ) * cexp (π * I * a) *
      (1 - tricomiU a x * ((Real.Gamma (1 - a))⁻¹ : ℝ)) =
      ((x ^ (a - 1) : ℝ) : ℂ) * (-cexp (π * I * a) +
        (((Real.Gamma (1 - a))⁻¹ : ℝ) : ℂ) * (cexp (π * I * a) * tricomiU a x)) := by ring
  rw [e, re_ofReal_mul, add_re, neg_re, re_ofReal_mul,
    show (π : ℂ) * I * a = ((π * a : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- `d/dx (e^{πia} U(x)) = e^x x^{−a}`. -/
theorem hasDerivAt_tricomiU (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => cexp (π * I * a) * tricomiU a x)
      ((Real.exp x * x ^ (-a) : ℝ) : ℂ) x := by
  have hin : HasDerivAt (fun x : ℝ => ((Real.log x : ℝ) : ℂ) + π * I) ((x⁻¹ : ℝ) : ℂ) x :=
    ((Real.hasDerivAt_log hx.ne').ofReal_comp).add_const _
  have h1 := (hasDerivAt_eiP (1 - (1 - (a : ℂ))) ((Real.log x : ℝ) + π * I)).comp x hin
  have h2 := h1.const_mul (cexp (π * I * a))
  refine h2.congr_deriv ?_
  have hexp : cexp (((Real.log x : ℝ) : ℂ) + π * I) = -(x : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hx]; ring
  have hpow : cexp ((1 - (1 - (1 - (a : ℂ)))) * (((Real.log x : ℝ) : ℂ) + π * I)) =
      -(((x ^ (1 - a) : ℝ) : ℂ)) * (cexp (π * I * a))⁻¹ := by
    rw [← Complex.exp_neg, show (1 - (1 - (1 - (a : ℂ)))) * (((Real.log x : ℝ) : ℂ) + π * I) =
        ((Real.log x * (1 - a) : ℝ) : ℂ) + -(π * I * a) + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos hx]
    ring
  have hE : cexp (π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hxa : x ^ (1 - a) = x * x ^ (-a) := by
    rw [show 1 - a = 1 + -a by ring, Real.rpow_add hx, Real.rpow_one]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [eiF, hexp, hpow, neg_neg, hxa]
  push_cast
  field_simp

/-- `e^{πia} U(x) = e^{πia} U(a) + ∫_a^x e^t t^{−a} dt`. -/
theorem tricomiU_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    cexp (π * I * a) * tricomiU a x =
      cexp (π * I * a) * tricomiU a a + ((∫ t in a..x, Real.exp t * t ^ (-a) : ℝ) : ℂ) := by
  have hpos : ∀ t ∈ [[a, x]], 0 < t := fun t ht => by
    rcases le_total a x with h | h
    · rw [uIcc_of_le h] at ht; exact lt_of_lt_of_le ha ht.1
    · rw [uIcc_of_ge h] at ht; exact lt_of_lt_of_le hx ht.1
  have hcont : ContinuousOn (fun t : ℝ => ((Real.exp t * t ^ (-a) : ℝ) : ℂ)) [[a, x]] := by
    intro t ht
    exact (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.mul
      (Real.continuousAt_rpow_const t (-a) (Or.inl (hpos t ht).ne')))).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_tricomiU a (hpos t ht)) (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_ofReal] at h
  rw [h]; ring

/-- `e^{πia} U(a) = −a^{1−a} e^a · saddleG(ln a + πi)`. -/
theorem tricomiU_self {a : ℝ} (ha : 0 < a) :
    cexp (π * I * a) * tricomiU a a =
      -((a ^ (1 - a) * Real.exp a : ℝ) : ℂ) * saddleG (Real.log a + π * I) := by
  have hexp : cexp (((Real.log a : ℝ) : ℂ) + π * I) = -(a : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log ha]; ring
  have hE2 : cexp (-(a : ℂ)) = ((Real.exp (-a) : ℝ) : ℂ) := by push_cast; rfl
  rw [saddleG, hexp, show -(a : ℂ) + 1 = 1 - (a : ℂ) by ring, ← tricomiU,
    cexp_neg_one_sub_mul ha, hE2]
  have h1 : a ^ (1 - a) * a ^ (a - 1) = 1 := by rw [← Real.rpow_add ha]; simp
  have h2 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have h1' : ((a ^ (1 - a) : ℝ) : ℂ) * ((a ^ (a - 1) : ℝ) : ℂ) = 1 := by exact_mod_cast h1
  have h2' : ((Real.exp a : ℝ) : ℂ) * ((Real.exp (-a) : ℝ) : ℂ) = 1 := by exact_mod_cast h2
  simp only [Complex.ofReal_mul]
  linear_combination (-(cexp (π * I * a) * tricomiU a a)) *
    (((a ^ (1 - a) : ℝ) : ℂ) * ((a ^ (a - 1) : ℝ) : ℂ) * h2' + h1')

/-! ### The saddle value on `ph z = π` -/

theorem re_cexp_neg_mul_log_add (c : ℝ) {a : ℝ} :
    (cexp (-((c : ℂ) * (Real.log a + π * I)))).re =
      Real.exp (-(c * Real.log a)) * Real.cos (c * π) := by
  rw [Complex.exp_re]
  simp [Real.cos_neg]

theorem re_saddleSum_three {a : ℝ} (ha : 0 < a) :
    (saddleSum 3 (Real.log a + π * I)).re = -(2 / 3) / a := by
  have hA1 : saddleA 1 = 2 / 3 := by
    rw [saddleA, stirlingA_one]; norm_num [Real.Gamma_one]
  have h32 : Real.cos (3 / 2 * π) = 0 := by
    rw [show 3 / 2 * π = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have h12 : Real.cos (1 / 2 * π) = 0 := by
    rw [show 1 / 2 * π = π / 2 by ring, Real.cos_pi_div_two]
  simp only [saddleSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    add_re, re_ofReal_mul, re_cexp_neg_mul_log_add]
  norm_num [h32, h12, hA1, Real.cos_pi, Real.exp_neg, Real.exp_log ha]
  field_simp

theorem re_saddleG_bound :
    ∃ C A : ℝ, 1 ≤ A ∧ ∀ a : ℝ, A ≤ a →
      |(saddleG (Real.log a + π * I)).re + 2 / 3 / a| ≤ C / a ^ 2 := by
  obtain ⟨C, R, hC⟩ := saddleG_bound 3
  refine ⟨C, max (Real.exp R) 1, le_max_right _ _, fun a ha => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le one_pos (le_of_max_le_right ha)
  have hR : R ≤ Real.log a := by
    rw [← Real.log_exp R]; exact Real.log_le_log (Real.exp_pos R) (le_of_max_le_left ha)
  have h := hC (Real.log a + π * I) (by simp [abs_of_pos Real.pi_pos]) (by simpa using hR)
  have hre : (saddleG (Real.log a + π * I)).re + 2 / 3 / a =
      (saddleG (Real.log a + π * I) - saddleSum 3 (Real.log a + π * I)).re := by
    rw [sub_re, re_saddleSum_three ha0]; ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans (h.trans (le_of_eq ?_))
  have : (((Real.log a : ℝ) : ℂ) + π * I).re = Real.log a := by simp
  rw [this, show -(((3 + 1 : ℕ) : ℝ) / 2 * Real.log a) = Real.log a * (-2) by push_cast; ring,
    ← Real.rpow_def_of_pos ha0, Real.rpow_neg ha0.le, div_eq_mul_inv]
  norm_num

/-! ### Stirling's formula with error `O(1/a)` -/

theorem stirling_bound :
    ∃ K A : ℝ, 1 ≤ A ∧ ∀ a : ℝ, A ≤ a →
      |Real.Gamma a * a ^ (-a) * Real.exp a * Real.sqrt a - Real.sqrt (2 * π)| ≤ K / a := by
  obtain ⟨K, A, hA, hK⟩ := laplace_full_bound
  refine ⟨K, A, hA, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith
  have h := hK a ha
  have hG := Gamma_add_one_eq_laplace ha0
  rw [Real.Gamma_add_one ha0.ne', Real.rpow_add_one ha0.ne'] at hG
  have h1 : a ^ a * a ^ (-a) = 1 := by rw [← Real.rpow_add ha0]; simp
  have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have hval : Real.Gamma a * a ^ (-a) * Real.exp a =
      ∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ)) := by
    have hG' : Real.Gamma a = a ^ a * Real.exp (-a) *
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ)) := by
      have := mul_left_cancel₀ ha0.ne' (show a * Real.Gamma a = a * (a ^ a * Real.exp (-a) *
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ))) by rw [hG]; ring)
      exact this
    rw [hG']
    linear_combination (∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ))) *
      (a ^ a * a ^ (-a) * h2 + h1)
  rw [hval, mul_comm]
  exact h

/-! ### The integral `∫_a^x e^t t^{−a} dt` -/

/-- `|e^{a p(1 + w/√a)} − e^{w²/2}(1 − w³/(3√a))| ≤ (w⁶ + 2w⁴) e^{3w²/4}/a`, `|w| ≤ √a/4`. -/
theorem laplace_shift_bound_pos {a w : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ Real.sqrt a / 4) :
    |Real.exp (a * laplaceP (1 + w / Real.sqrt a)) -
        Real.exp (w ^ 2 / 2) * (1 - w ^ 3 / (3 * Real.sqrt a))| ≤
      (w ^ 6 + 2 * w ^ 4) * Real.exp (3 * w ^ 2 / 4) / a := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt a := ⟨_, rfl⟩
  rw [← hs] at hw ⊢
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by linarith)
  have hsa : a = s ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  subst hsa
  obtain ⟨v, hv⟩ : ∃ v, v = w / s := ⟨_, rfl⟩
  have hvw : w = v * s := by rw [hv]; field_simp
  rw [← hv]
  subst hvw
  have hv4 : |v| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hs0] at hw
    nlinarith [abs_nonneg v]
  have hE := abs_log_one_add_sub_le (show |v| ≤ 1 / 2 by linarith)
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.log (1 + v) - v + v ^ 2 / 2 - v ^ 3 / 3 := ⟨_, rfl⟩
  rw [← hEdef] at hE
  obtain ⟨hu1, hu2⟩ := shift_u_bounds (s := s) hv4 hE
  set u := s ^ 2 * (v ^ 3 / 3 + E) with hu
  have hp : s ^ 2 * laplaceP (1 + v) = (v * s) ^ 2 / 2 + -u := by
    rw [laplaceP, hu, hEdef]; ring
  have h3 : (v * s) ^ 3 / (3 * s) = s ^ 2 * (v ^ 3 / 3) := by field_simp
  have hdiff : Real.exp (s ^ 2 * laplaceP (1 + v)) -
      Real.exp ((v * s) ^ 2 / 2) * (1 - (v * s) ^ 3 / (3 * s)) =
      Real.exp ((v * s) ^ 2 / 2) * ((Real.exp (-u) - 1 - -u) - s ^ 2 * E) := by
    rw [hp, Real.exp_add, h3, hu]; ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hs2 : 0 < s ^ 2 := by positivity
  have haE : |s ^ 2 * E| ≤ 2 * (v * s) ^ 4 / s ^ 2 := by
    rw [abs_mul, abs_of_pos hs2]
    calc s ^ 2 * |E| ≤ s ^ 2 * (2 * v ^ 4) := mul_le_mul_of_nonneg_left hE hs2.le
      _ = 2 * (v * s) ^ 4 / s ^ 2 := by field_simp
  have hu1' : |(-u)| ≤ (v * s) ^ 2 / 4 := by rw [abs_neg, mul_pow]; linarith
  have hu2' : (-u) ^ 2 ≤ (v * s) ^ 6 / s ^ 2 := by
    have : (v * s) ^ 6 / s ^ 2 = s ^ 4 * v ^ 6 := by rw [div_eq_iff hs2.ne']; ring
    rw [this, neg_sq]; exact hu2
  have hq : |(Real.exp (-u) - 1 - -u) - s ^ 2 * E| ≤
      (v * s) ^ 6 / s ^ 2 * Real.exp ((v * s) ^ 2 / 4) + 2 * (v * s) ^ 4 / s ^ 2 := by
    refine (abs_sub _ _).trans (add_le_add ((abs_exp_sub_one_sub_le_sq_mul_exp (-u)).trans ?_) haE)
    exact mul_le_mul hu2' (Real.exp_le_exp.2 hu1') (Real.exp_pos _).le (by positivity)
  generalize v * s = w at *
  have hm : Real.exp (w ^ 2 / 2) * Real.exp (w ^ 2 / 4) = Real.exp (3 * w ^ 2 / 4) := by
    rw [← Real.exp_add]; ring_nf
  have hm2 : Real.exp (w ^ 2 / 2) ≤ Real.exp (3 * w ^ 2 / 4) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg w])
  calc Real.exp (w ^ 2 / 2) * |(Real.exp (-u) - 1 - -u) - s ^ 2 * E| ≤
      Real.exp (w ^ 2 / 2) * (w ^ 6 / s ^ 2 * Real.exp (w ^ 2 / 4) + 2 * w ^ 4 / s ^ 2) :=
        mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    _ = w ^ 6 / s ^ 2 * (Real.exp (w ^ 2 / 2) * Real.exp (w ^ 2 / 4)) +
        2 * w ^ 4 / s ^ 2 * Real.exp (w ^ 2 / 2) := by ring
    _ ≤ w ^ 6 / s ^ 2 * Real.exp (3 * w ^ 2 / 4) + 2 * w ^ 4 / s ^ 2 * Real.exp (3 * w ^ 2 / 4) := by
        rw [hm]; gcongr
    _ = (w ^ 6 + 2 * w ^ 4) * Real.exp (3 * w ^ 2 / 4) / s ^ 2 := by ring

/-- `∫_a^{a + √a b} e^t t^{−a} dt = a^{−a} e^a √a ∫₀^b e^{a p(1 + s/√a)} ds`. -/
theorem integral_exp_mul_rpow_neg {a b : ℝ} (ha : 0 < a) (hb : -Real.sqrt a < b) :
    ∫ t in a..(a + Real.sqrt a * b), Real.exp t * t ^ (-a) =
      a ^ (-a) * Real.exp a * Real.sqrt a *
        ∫ s in (0 : ℝ)..b, Real.exp (a * laplaceP (1 + s / Real.sqrt a)) := by
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsub := intervalIntegral.integral_comp_add_mul (fun t : ℝ => Real.exp t * t ^ (-a))
    (a := 0) (b := b) hs0.ne' a
  simp only [mul_zero, add_zero, smul_eq_mul] at hsub
  have hcongr : ∫ s in (0 : ℝ)..b, Real.exp (a + Real.sqrt a * s) * (a + Real.sqrt a * s) ^ (-a) =
      a ^ (-a) * Real.exp a * ∫ s in (0 : ℝ)..b, Real.exp (a * laplaceP (1 + s / Real.sqrt a)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : -Real.sqrt a < s := by
      rcases le_total 0 b with h | h
      · rw [uIcc_of_le h] at hs; linarith [hs.1]
      · rw [uIcc_of_ge h] at hs; linarith [hs.1]
    have hv : 0 < 1 + s / Real.sqrt a := by
      have : -1 < s / Real.sqrt a := by rw [lt_div_iff₀ hs0]; linarith
      linarith
    have ht : a + Real.sqrt a * s = a * (1 + s / Real.sqrt a) := by
      field_simp; linear_combination s * hsa
    rw [ht, Real.mul_rpow ha.le hv.le, Real.rpow_def_of_pos hv, laplaceP]
    have he : Real.exp (a * (1 + s / Real.sqrt a)) * Real.exp (Real.log (1 + s / Real.sqrt a) * -a) =
        Real.exp a * Real.exp (a * (1 + s / Real.sqrt a - 1 - Real.log (1 + s / Real.sqrt a))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination a ^ (-a) * he
  rw [hcongr] at hsub
  have : ∫ t in a..(a + Real.sqrt a * b), Real.exp t * t ^ (-a) = Real.sqrt a *
      ((Real.sqrt a)⁻¹ * ∫ t in a..(a + Real.sqrt a * b), Real.exp t * t ^ (-a)) := by
    field_simp
  rw [this, ← hsub]; ring

theorem integral_exp_half_sq (y : ℝ) :
    ∫ s in (0 : ℝ)..(Real.sqrt 2 * y), Real.exp (s ^ 2 / 2) =
      Real.sqrt 2 * (Real.exp (y ^ 2) * dawsonR y) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (fun s : ℝ => Real.exp (s ^ 2 / 2))
    (c := Real.sqrt 2) h2 (a := 0) (b := y)
  simp only [mul_zero, smul_eq_mul] at h
  have hc : ∫ t in (0 : ℝ)..y, Real.exp ((Real.sqrt 2 * t) ^ 2 / 2) =
      ∫ t in (0 : ℝ)..y, Real.exp (t ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; congr 1; ring
  rw [hc] at h
  rw [dawsonR, ← mul_assoc (Real.exp (y ^ 2)), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul, h]
  field_simp

theorem integral_cube_exp_half_sq (b : ℝ) :
    ∫ s in (0 : ℝ)..b, s ^ 3 * Real.exp (s ^ 2 / 2) = (b ^ 2 - 2) * Real.exp (b ^ 2 / 2) + 2 := by
  have hF : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (s ^ 2 - 2) * Real.exp (s ^ 2 / 2))
      (x ^ 3 * Real.exp (x ^ 2 / 2)) x := by
    intro x
    have h := ((hasDerivAt_pow 2 x).sub_const 2).mul (((hasDerivAt_pow 2 x).div_const 2).exp)
    refine h.congr_deriv ?_
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (fun x _ => hF x) ((by fun_prop : Continuous fun s : ℝ => s ^ 3 * Real.exp (s ^ 2 / 2)
      ).intervalIntegrable _ _)
  rw [h]; norm_num

/-- The final estimate. -/
theorem tricomi_estimate {D r K ReG C₁ J J₀ J₁ C₂ M₀ M₁ a : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r)
    (hD : |D - r| ≤ K / a) (hG : |ReG + 2 / 3 / a| ≤ C₁ / a ^ 2)
    (hJ : |J - (J₀ - J₁ / (3 * Real.sqrt a))| ≤ C₂ / a) (hJ₀ : |J₀| ≤ M₀) (hJ₁ : |2 - J₁| ≤ M₁) :
    |D * (J - Real.sqrt a * ReG) - r * (J₀ + (2 - J₁) / (3 * Real.sqrt a))| ≤
      (K * (M₀ + M₁) + (r + K) * (C₁ + C₂)) / a := by
  have ha0 : 0 < a := by linarith
  have hs1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 ha
  have hs0 : 0 < Real.sqrt a := by linarith
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans hD
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => by linarith [h.2]
  have hC₁ : 0 ≤ C₁ := by
    have := (abs_nonneg _).trans hG
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => by
      have := pow_pos ha0 2; linarith [h.2]
  have hC₂ : 0 ≤ C₂ := by
    have := (abs_nonneg _).trans hJ
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => by linarith [h.2]
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans hJ₀
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans hJ₁
  set X := J - Real.sqrt a * ReG with hX
  set X₀ := J₀ + (2 - J₁) / (3 * Real.sqrt a) with hX₀
  have hXX : |X - X₀| ≤ (C₁ + C₂) / a := by
    have hq : Real.sqrt a / a = 1 / Real.sqrt a := by
      rw [div_eq_div_iff ha0.ne' hs0.ne']; nlinarith [hsa]
    have e : X - X₀ = (J - (J₀ - J₁ / (3 * Real.sqrt a))) - Real.sqrt a * (ReG + 2 / 3 / a) := by
      rw [hX, hX₀]; linear_combination (2 / 3) * hq
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hs0]
    have h1 : Real.sqrt a * |ReG + 2 / 3 / a| ≤ C₁ / a := by
      calc Real.sqrt a * |ReG + 2 / 3 / a| ≤ Real.sqrt a * (C₁ / a ^ 2) :=
            mul_le_mul_of_nonneg_left hG hs0.le
        _ ≤ a * (C₁ / a ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = C₁ / a := by field_simp
    rw [add_div]; linarith
  have hX₀b : |X₀| ≤ M₀ + M₁ := by
    refine (abs_add_le _ _).trans (add_le_add hJ₀ ?_)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.sqrt a)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hJ₁
  have hDb : |D| ≤ r + K := by
    have h1 : |D| ≤ |D - r| + |r| := by
      have := abs_add_le (D - r) r; rwa [sub_add_cancel] at this
    rw [abs_of_nonneg hr] at h1
    have : K / a ≤ K := div_le_self hK ha
    linarith
  have e2 : D * X - r * X₀ = D * (X - X₀) + (D - r) * X₀ := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have t1 : |D| * |X - X₀| ≤ (r + K) * ((C₁ + C₂) / a) :=
    mul_le_mul hDb hXX (abs_nonneg _) (by positivity)
  have t2 : |D - r| * |X₀| ≤ K / a * (M₀ + M₁) :=
    mul_le_mul hD hX₀b (abs_nonneg _) (by positivity)
  calc _ ≤ (r + K) * ((C₁ + C₂) / a) + K / a * (M₀ + M₁) := add_le_add t1 t2
    _ = _ := by ring

/-! ### 8.11.11 -/

theorem inv_Gamma_one_sub {a : ℝ} (ha : 0 < a) :
    (Real.Gamma (1 - a))⁻¹ = Real.sin (π * a) / π * Real.Gamma a := by
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h := Real.Gamma_mul_Gamma_one_sub a
  have h2 : (Real.Gamma (1 - a))⁻¹ = Real.Gamma a * (Real.Gamma a * Real.Gamma (1 - a))⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]
  rw [h2, h, inv_div]; ring

/-- The integral of the model `e^{σ²/2}(1 − σ³/(3√a))`. -/
theorem integral_tricomi_model (a y : ℝ) :
    ∫ σ in (0 : ℝ)..(Real.sqrt 2 * y), Real.exp (σ ^ 2 / 2) * (1 - σ ^ 3 / (3 * Real.sqrt a)) =
      Real.sqrt 2 * (Real.exp (y ^ 2) * dawsonR y) -
        ((2 * y ^ 2 - 2) * Real.exp (y ^ 2) + 2) / (3 * Real.sqrt a) := by
  have h0 : IntervalIntegrable (fun σ : ℝ => Real.exp (σ ^ 2 / 2)) volume 0 (Real.sqrt 2 * y) :=
    (by fun_prop : Continuous fun σ : ℝ => Real.exp (σ ^ 2 / 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun σ : ℝ => σ ^ 3 * Real.exp (σ ^ 2 / 2) / (3 * Real.sqrt a))
      volume 0 (Real.sqrt 2 * y) :=
    (by fun_prop : Continuous fun σ : ℝ =>
      σ ^ 3 * Real.exp (σ ^ 2 / 2) / (3 * Real.sqrt a)).intervalIntegrable _ _
  have hsplit : ∀ σ : ℝ, Real.exp (σ ^ 2 / 2) * (1 - σ ^ 3 / (3 * Real.sqrt a)) =
      Real.exp (σ ^ 2 / 2) - σ ^ 3 * Real.exp (σ ^ 2 / 2) / (3 * Real.sqrt a) := fun σ => by ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub h0 h3, intervalIntegral.integral_div, integral_exp_half_sq,
    integral_cube_exp_half_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  congr 3; ring_nf

theorem abs_le_of_mem_uIoc_zero {σ b B : ℝ} (hσ : σ ∈ Ι (0 : ℝ) b) (hbB : |b| ≤ B) : |σ| ≤ B := by
  refine le_trans ?_ hbB
  rcases le_total 0 b with h | h
  · rw [uIoc_of_le h] at hσ
    rw [abs_of_pos hσ.1, abs_of_nonneg h]; exact hσ.2
  · rw [uIoc_of_ge h] at hσ
    rw [abs_of_nonpos hσ.2, abs_of_nonpos h]; linarith [hσ.1]

theorem tricomi_J_bound {a b B : ℝ} (ha1 : 1 ≤ a) (hbB : |b| ≤ B) (hBs : B ≤ Real.sqrt a / 4) :
    |(∫ σ in (0 : ℝ)..b, Real.exp (a * laplaceP (1 + σ / Real.sqrt a))) -
      ∫ σ in (0 : ℝ)..b, Real.exp (σ ^ 2 / 2) * (1 - σ ^ 3 / (3 * Real.sqrt a))| ≤
      B * ((B ^ 6 + 2 * B ^ 4) * Real.exp (3 * B ^ 2 / 4)) / a := by
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hbB
  have hi1 : IntervalIntegrable (fun σ : ℝ => Real.exp (a * laplaceP (1 + σ / Real.sqrt a)))
      volume 0 b := by
    refine ContinuousOn.intervalIntegrable fun σ hσ => ?_
    have hσ' : -Real.sqrt a < σ := by
      have hb' := (abs_le.1 (hbB.trans hBs)).1
      rcases le_total 0 b with h | h
      · rw [uIcc_of_le h] at hσ; linarith [hσ.1]
      · rw [uIcc_of_ge h] at hσ; linarith [hσ.1]
    have hv : 0 < 1 + σ / Real.sqrt a := by
      have : -1 < σ / Real.sqrt a := by rw [lt_div_iff₀ hs0]; linarith
      linarith
    have hin : ContinuousAt (fun σ : ℝ => 1 + σ / Real.sqrt a) σ := by fun_prop
    have hl : ContinuousAt (fun σ : ℝ => laplaceP (1 + σ / Real.sqrt a)) σ :=
      ContinuousAt.comp (g := laplaceP) (f := fun σ : ℝ => 1 + σ / Real.sqrt a)
        (continuousAt_laplaceP hv) hin
    exact (continuousAt_const.mul hl).rexp.continuousWithinAt
  have hi2 : IntervalIntegrable
      (fun σ : ℝ => Real.exp (σ ^ 2 / 2) * (1 - σ ^ 3 / (3 * Real.sqrt a))) volume 0 b :=
    (by fun_prop : Continuous fun σ : ℝ =>
      Real.exp (σ ^ 2 / 2) * (1 - σ ^ 3 / (3 * Real.sqrt a))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (B ^ 6 + 2 * B ^ 4) *
    Real.exp (3 * B ^ 2 / 4) / a) fun σ hσ => ?_).trans ?_
  · have hσB := abs_le_of_mem_uIoc_zero hσ hbB
    have hσ2 : σ ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) hσB 2
    rw [Real.norm_eq_abs]
    refine (laplace_shift_bound_pos ha1 (hσB.trans hBs)).trans ?_
    refine div_le_div_of_nonneg_right ?_ ha0.le
    have h6 : σ ^ 6 ≤ B ^ 6 := by
      rw [show σ ^ 6 = (σ ^ 2) ^ 3 by ring, show B ^ 6 = (B ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (sq_nonneg σ) hσ2 3
    have h4 : σ ^ 4 ≤ B ^ 4 := by
      rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, show B ^ 4 = (B ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg σ) hσ2 2
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith))
      (Real.exp_pos _).le (by positivity)
  · rw [sub_zero]
    calc (B ^ 6 + 2 * B ^ 4) * Real.exp (3 * B ^ 2 / 4) / a * |b| ≤
        (B ^ 6 + 2 * B ^ 4) * Real.exp (3 * B ^ 2 / 4) / a * B :=
          mul_le_mul_of_nonneg_left hbB (by positivity)
      _ = _ := by ring

theorem abs_integral_exp_half_sq_le {b B : ℝ} (hbB : |b| ≤ B) :
    |∫ σ in (0 : ℝ)..b, Real.exp (σ ^ 2 / 2)| ≤ B * Real.exp (B ^ 2 / 2) := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (B ^ 2 / 2))
    fun σ hσ => ?_).trans ?_
  · have hσB := abs_le_of_mem_uIoc_zero hσ hbB
    have hσ2 : σ ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) hσB 2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right hbB (Real.exp_pos _).le

theorem tricomi_target {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (2 * Real.sqrt π * dawsonR y + 2 / 3 * Real.sqrt (2 * π / a) * (1 - y ^ 2)) *
      Real.exp (y ^ 2) = Real.sqrt (2 * π) * (Real.sqrt 2 * (Real.exp (y ^ 2) * dawsonR y) +
        (2 - ((2 * y ^ 2 - 2) * Real.exp (y ^ 2) + 2)) / (3 * Real.sqrt a)) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  linear_combination (-(Real.sqrt π * dawsonR y * Real.exp (y ^ 2))) * h2

/-- **DLMF 8.11.11**: with `x = a + (2a)^{1/2} y`, as `a → +∞`,
`γ*(1 − a, −x) = x^{a−1} (−cos(πa) + (sin(πa)/π)(2√π F(y) + ⅔ (2π/a)^{1/2} (1 − y²)) e^{y²} +
O(a^{−1}))`, uniformly for bounded real `y` (`|y| ≤ Y`); `F` is Dawson's integral. -/
theorem dlmf_8_11_11 (Y : ℝ) :
    ∃ C A₀ : ℝ, ∀ a : ℝ, A₀ ≤ a → ∀ y : ℝ, |y| ≤ Y →
      0 < a + Real.sqrt (2 * a) * y ∧
      ‖incGammaStarW (1 - a) (Real.log (a + Real.sqrt (2 * a) * y) + π * I) -
        (((a + Real.sqrt (2 * a) * y) ^ (a - 1) * (-Real.cos (π * a) + Real.sin (π * a) / π *
          ((2 * Real.sqrt π * dawsonR y + 2 / 3 * Real.sqrt (2 * π / a) * (1 - y ^ 2)) *
            Real.exp (y ^ 2))) : ℝ) : ℂ)‖ ≤
        C * (a + Real.sqrt (2 * a) * y) ^ (a - 1) / a := by
  obtain ⟨C₁, A₁, hA₁, hG⟩ := re_saddleG_bound
  obtain ⟨K, A₂, hA₂, hSt⟩ := stirling_bound
  set B := Real.sqrt 2 * |Y| with hB
  have hB0 : 0 ≤ B := by positivity
  set C₂ := B * ((B ^ 6 + 2 * B ^ 4) * Real.exp (3 * B ^ 2 / 4)) with hC₂
  set M₀ := B * Real.exp (B ^ 2 / 2) with hM₀
  set M₁ := (2 + B ^ 2) * Real.exp (B ^ 2 / 2) with hM₁
  set r := Real.sqrt (2 * π) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨K * (M₀ + M₁) + (r + K) * (C₁ + C₂), max (max A₁ A₂) (16 * B ^ 2 + 1),
    fun a ha y hy => ?_⟩
  have haA₁ : A₁ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
  have haA₂ : A₂ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
  have haB : 16 * B ^ 2 + 1 ≤ a := (le_max_right _ _).trans ha
  have ha1 : 1 ≤ a := hA₁.trans haA₁
  have ha0 : 0 < a := by linarith
  set s := Real.sqrt a with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ha0
  have hsa : s ^ 2 = a := Real.sq_sqrt ha0.le
  set b := Real.sqrt 2 * y with hb
  have hbB : |b| ≤ B := by
    rw [hb, hB, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left (hy.trans (le_abs_self Y)) (Real.sqrt_nonneg 2)
  have hBs : B ≤ s / 4 := by
    have h2 : B ^ 2 ≤ (s / 4) ^ 2 := by rw [div_pow, hsa]; linarith
    exact (pow_le_pow_iff_left₀ hB0 (by positivity) two_ne_zero).1 h2
  have hxa : Real.sqrt (2 * a) * y = s * b := by
    rw [Real.sqrt_mul (by norm_num), hs, hb]; ring
  rw [hxa]
  have hbs : -s < b := by linarith [(abs_le.1 hbB).1]
  have hx0 : 0 < a + s * b := by
    have : -(s / 4) ≤ b := by linarith [(abs_le.1 hbB).1]
    nlinarith
  refine ⟨hx0, ?_⟩
  -- the pieces
  set ReG := (saddleG (Real.log a + π * I)).re with hReG
  set J := ∫ σ in (0 : ℝ)..b, Real.exp (a * laplaceP (1 + σ / s)) with hJ
  set D := Real.Gamma a * a ^ (-a) * Real.exp a * s with hD
  have hR : (cexp (π * I * a) * tricomiU a (a + s * b)).re =
      -(a ^ (1 - a) * Real.exp a) * ReG + a ^ (-a) * Real.exp a * s * J := by
    rw [tricomiU_eq ha0 hx0, add_re, ofReal_re, tricomiU_self ha0, ← Complex.ofReal_neg,
      re_ofReal_mul, integral_exp_mul_rpow_neg ha0 hbs]
  have hcR : (Real.Gamma (1 - a))⁻¹ * (cexp (π * I * a) * tricomiU a (a + s * b)).re =
      Real.sin (π * a) / π * (D * (J - s * ReG)) := by
    rw [hR, inv_Gamma_one_sub ha0, hD]
    have h1 : a ^ (1 - a) = s ^ 2 * a ^ (-a) := by
      rw [hsa, show 1 - a = 1 + -a by ring, Real.rpow_add ha0, Real.rpow_one]
    rw [h1]; ring
  -- the model
  set J₀ := Real.sqrt 2 * (Real.exp (y ^ 2) * dawsonR y) with hJ₀
  set J₁ := (2 * y ^ 2 - 2) * Real.exp (y ^ 2) + 2 with hJ₁
  have hmodel := integral_tricomi_model a y
  rw [← hb, ← hs, ← hJ₀, ← hJ₁] at hmodel
  have hb2 : b ^ 2 = 2 * y ^ 2 := by rw [hb, mul_pow, Real.sq_sqrt (by norm_num)]
  have hbsq : b ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hbB 2
  have hJb : |J - (J₀ - J₁ / (3 * s))| ≤ C₂ / a := by
    rw [← hmodel, hJ, hC₂]; exact tricomi_J_bound ha1 hbB hBs
  have hJ₀b : |J₀| ≤ M₀ := by
    have h := integral_exp_half_sq y
    rw [← hb, ← hJ₀] at h
    rw [← h, hM₀]; exact abs_integral_exp_half_sq_le hbB
  have hJ₁b : |2 - J₁| ≤ M₁ := by
    rw [hJ₁, show 2 - ((2 * y ^ 2 - 2) * Real.exp (y ^ 2) + 2) = (2 - b ^ 2) * Real.exp (b ^ 2 / 2) by
      rw [hb2]; ring_nf, abs_mul, abs_of_pos (Real.exp_pos _), hM₁]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith only [hbsq])) (Real.exp_pos _).le
      (by positivity)
    calc |2 - b ^ 2| ≤ |(2 : ℝ)| + |b ^ 2| := abs_sub _ _
      _ = 2 + b ^ 2 := by rw [abs_of_nonneg (sq_nonneg b)]; norm_num
      _ ≤ 2 + B ^ 2 := by linarith only [hbsq]
  have hest := tricomi_estimate ha1 hr0 (hSt a haA₂) (hG a haA₁) hJb hJ₀b hJ₁b
  rw [← hD, ← hReG] at hest
  -- the target
  have htarget : (2 * Real.sqrt π * dawsonR y + 2 / 3 * Real.sqrt (2 * π / a) * (1 - y ^ 2)) *
      Real.exp (y ^ 2) = r * (J₀ + (2 - J₁) / (3 * s)) := tricomi_target ha0 y
  rw [incGammaStarW_neg_eq hx0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hcR,
    htarget, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_mul]
  have hsin : |Real.sin (π * a) / π| ≤ 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])
  have hxp := Real.rpow_pos_of_pos hx0 (a - 1)
  calc (a + s * b) ^ (a - 1) * (|Real.sin (π * a) / π| *
        |D * (J - s * ReG) - r * (J₀ + (2 - J₁) / (3 * s))|) ≤
      (a + s * b) ^ (a - 1) * (1 * ((K * (M₀ + M₁) + (r + K) * (C₁ + C₂)) / a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsin hest (abs_nonneg _) zero_le_one) hxp.le
    _ = _ := by ring

end Azurite.DLMF
