/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section3

@[expose] public section

/-!
# §8.4: special values of the incomplete gamma functions

* 8.4.1, 8.4.4–8.4.6 are the Chapter 6/7 identities `dlmf_7_11_1`, `dlmf_6_11_1`, `dlmf_7_11_2`
  and §8.3's `incGammaUpper_one_left`, restated (for `ℜz > 0` where DLMF's principal `(z²)^a`
  needs it).
* 8.4.2 is the value of 8.2.7 at `z = 0` and the limit of `γ*(a, z)` there; 8.2.6 itself gives a
  junk value at `0`.
* 8.4.3 is 8.2.7 with the substitution `t = u²`.
* 8.4.7–8.4.10 (`eₙ`, 8.4.11: `expPartialSum`) hold for every `z`. The proof is the FTC with
  `(e^{−w} eₙ(w))′ = −e^{−w} wⁿ/n!`, along `[0, z]` and along the ray.
* The recurrence `Γ(a + 1, z) = a Γ(a, z) + z^a e^{−z}` (DLMF 8.8.2, `incGammaUpper_add_one`)
  follows by integration by parts along the ray. It gives:
  - 8.4.14, by induction from 8.4.6;
  - the first form of 8.4.15, by downward induction from `Γ(0, z) = E₁(z)`.
* 8.4.12 uses the continuation `γ*(a, z) = z^{−a}(1 − Γ(a, z)/Γ(a))` with Lean's entire `1/Γ`
  (`1/Γ(−n) = 0`). It is entire in `a` (`differentiable_incGammaStarCont`) and agrees with
  `γ*` for `ℜa > 0`.
* 8.4.13 uses DLMF's definition 8.19.1 of `E_p` (`genExpIntE`).

**Deferred.** The second form of 8.4.15,
`((−1)ⁿ/n!)(ψ(n + 1) − ln z) − z^{−n} ∑_{k≠n} (−z)ᵏ/(k!(k − n))`, waits for the series of §8.7. DLMF
obtains it as the limit `a → −n` of 8.7.3.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 8.4.11: the exponential partial sums -/

/-- **DLMF 8.4.11**: `eₙ(z) = ∑_{k=0}^{n} zᵏ/k!`. -/
noncomputable def expPartialSum (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range (n + 1), z ^ k / k !

/-- `eₙ′ = eₙ − zⁿ/n!`. -/
theorem hasDerivAt_expPartialSum (n : ℕ) (z : ℂ) :
    HasDerivAt (expPartialSum n) (expPartialSum n z - z ^ n / n !) z := by
  induction n with
  | zero =>
    have : expPartialSum 0 = fun _ => 1 := funext fun w => by simp [expPartialSum]
    rw [this]; simpa [expPartialSum] using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have he : expPartialSum (n + 1) = fun w => expPartialSum n w + w ^ (n + 1) / (n + 1)! :=
      funext fun w => by rw [expPartialSum, sum_range_succ]; rfl
    rw [he]
    refine (ih.add ((hasDerivAt_pow (n + 1) z).div_const _)).congr_deriv ?_
    simp only
    rw [Nat.factorial_succ]
    have : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    push_cast
    field_simp
    ring

/-- `(e^{−w} eₙ(w))′ = −e^{−w} wⁿ/n!`. -/
theorem hasDerivAt_exp_neg_mul_expPartialSum (n : ℕ) (w : ℂ) :
    HasDerivAt (fun w => cexp (-w) * expPartialSum n w) (-(cexp (-w) * w ^ n / n !)) w := by
  refine ((hasDerivAt_id w).neg.cexp.mul (hasDerivAt_expPartialSum n w)).congr_deriv ?_
  simp only [Pi.neg_apply, id]; ring

/-! ### 8.4.7–8.4.10 -/

/-- **DLMF 8.4.7**: `γ(n + 1, z) = n!(1 − e^{−z} eₙ(z))`. -/
theorem dlmf_8_4_7 (n : ℕ) (z : ℂ) :
    incGammaLower ((n : ℂ) + 1) z = n ! * (1 - cexp (-z) * expPartialSum n z) := by
  rw [incGammaLower, show (n : ℂ) + 1 - 1 = (n : ℕ) by ring]
  simp only [cpow_natCast]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => -((n ! : ℂ) * (cexp (-(z * s)) * expPartialSum n (z * s))))
      ((z * s) ^ n * cexp (-(z * s)) * z) s := by
    intro s _
    have h := ((hasDerivAt_exp_neg_mul_expPartialSum n (z * s)).comp (s : ℂ)
      ((hasDerivAt_id (s : ℂ)).const_mul z)).comp_ofReal
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    refine (h.const_mul (n ! : ℂ)).neg.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => (z * s) ^ n * cexp (-(z * s)) * z).intervalIntegrable
      _ _)]
  simp [expPartialSum, Finset.sum_range_succ']
  ring

theorem norm_pow_mul_exp_shift_le (z : ℂ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(z + s) ^ n * cexp (-(z + s))‖ ≤
      Real.exp (‖z‖) * ((‖z‖ + 1 + s) ^ (n : ℝ) * Real.exp (-s)) := by
  rw [norm_mul, norm_pow, Complex.norm_exp]
  have h1 : ‖z + s‖ ≤ ‖z‖ + 1 + s := by
    calc ‖z + s‖ ≤ ‖z‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 + s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]; linarith
  have h2 : Real.exp (-(z + s)).re ≤ Real.exp ‖z‖ * Real.exp (-s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [neg_re, add_re, ofReal_re]
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  rw [Real.rpow_natCast]
  calc ‖z + s‖ ^ n * Real.exp (-(z + s)).re
      ≤ (‖z‖ + 1 + s) ^ n * (Real.exp ‖z‖ * Real.exp (-s)) := by
        gcongr
    _ = _ := by ring

/-- **DLMF 8.4.8**: `Γ(n + 1, z) = n! e^{−z} eₙ(z)`, every `z`. -/
theorem dlmf_8_4_8 (n : ℕ) (z : ℂ) :
    incGammaUpper ((n : ℂ) + 1) z = n ! * cexp (-z) * expPartialSum n z := by
  rw [incGammaUpper, show (n : ℂ) + 1 - 1 = (n : ℕ) by ring]
  simp only [cpow_natCast]
  have hR : 0 < ‖z‖ + 1 := by positivity
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  set Ψ : ℝ → ℂ := fun s => -((n ! : ℂ) * (cexp (-(z + s)) * expPartialSum n (z + s))) with hΨ
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt Ψ ((z + s) ^ n * cexp (-(z + s))) s := by
    intro s _
    have h := ((hasDerivAt_exp_neg_mul_expPartialSum n (z + s)).comp (s : ℂ)
      ((hasDerivAt_id (s : ℂ)).const_add z)).comp_ofReal
    refine (h.const_mul (n ! : ℂ)).neg.congr_deriv ?_
    field_simp
  have hint : IntegrableOn (fun s : ℝ => (z + s) ^ n * cexp (-(z + s))) (Ioi 0) := by
    refine ((integrableOn_add_rpow_mul_exp_neg hR (n : ℝ)).const_mul (Real.exp ‖z‖)).mono'
      ((by fun_prop : Continuous fun s : ℝ => (z + s) ^ n * cexp (-(z + s))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        norm_pow_mul_exp_shift_le z n (le_of_lt hs))
  have hlim : Tendsto Ψ atTop (𝓝 0) := by
    -- `Ψ = −n! ∑ₖ (z+s)ᵏ e^{−(z+s)}/k!`, each term → 0
    have hk : ∀ k : ℕ, Tendsto (fun s : ℝ => (z + s) ^ k * cexp (-(z + s))) atTop (𝓝 0) := by
      intro k
      have h := (tendsto_add_rpow_mul_exp_neg hR (k : ℝ)).const_mul (Real.exp ‖z‖)
      rw [mul_zero] at h
      refine squeeze_zero_norm' ?_ h
      filter_upwards [eventually_ge_atTop 0] with s hs
      exact norm_pow_mul_exp_shift_le z k hs
    have hsum : Tendsto (fun s : ℝ => ∑ k ∈ range (n + 1),
        ((z + s) ^ k * cexp (-(z + s))) / k !) atTop (𝓝 0) := by
      have := tendsto_finsetSum (range (n + 1)) fun k _ => (hk k).div_const (k ! : ℂ)
      simpa using this
    have := (hsum.const_mul (n ! : ℂ)).neg
    simp only [mul_zero, neg_zero] at this
    refine this.congr fun s => ?_
    simp only [hΨ, expPartialSum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  simp [hΨ]
  ring

theorem Gamma_natCast_add_one (n : ℕ) : Gamma ((n : ℂ) + 1) = n ! := Gamma_nat_eq_factorial n

/-- **DLMF 8.4.9**: `P(n + 1, z) = 1 − e^{−z} eₙ(z)`. -/
theorem dlmf_8_4_9 (n : ℕ) (z : ℂ) :
    incGammaP ((n : ℂ) + 1) z = 1 - cexp (-z) * expPartialSum n z := by
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [incGammaP, dlmf_8_4_7, Gamma_natCast_add_one]
  field_simp

/-- **DLMF 8.4.10**: `Q(n + 1, z) = e^{−z} eₙ(z)`. -/
theorem dlmf_8_4_10 (n : ℕ) (z : ℂ) :
    incGammaQ ((n : ℂ) + 1) z = cexp (-z) * expPartialSum n z := by
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [incGammaQ, dlmf_8_4_8, Gamma_natCast_add_one]
  field_simp

/-! ### 8.4.1–8.4.6 -/

/-- **DLMF 8.4.1**: `γ(½, z²) = 2 ∫₀^z e^{−t²} dt = √π erf z` (`ℜz > 0`; the integral along
`[0, z]`). For `ℜz < 0` the first equality fails (`dlmf_7_11_1_neg`). -/
theorem dlmf_8_4_1 {z : ℂ} (hz : 0 < z.re) :
    incGammaLower (1 / 2) (z ^ 2) = 2 * ∫ s in (0 : ℝ)..1, cexp (-(z * s) ^ 2) * z ∧
      incGammaLower (1 / 2) (z ^ 2) = √π * erf z := by
  have h := dlmf_7_11_1 hz
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h2 : incGammaLower (1 / 2) (z ^ 2) = √π * erf z := by rw [h]; field_simp
  refine ⟨?_, h2⟩
  rw [h2, erf_eq, erfPrim]
  field_simp

/-- **DLMF 8.4.2**: `γ*(a, 0) = 1/Γ(a + 1)`, as the value of 8.2.7 and as the limit of
`γ*(a, z)` at `z = 0` (where 8.2.6 itself gives a junk value); `ℜa > 0`. -/
theorem dlmf_8_4_2 {a : ℂ} (ha : 0 < a.re) :
    1 / Gamma a * incGammaJ (a - 1) 0 = 1 / Gamma (a + 1) ∧
      Tendsto (incGammaStar a) (𝓝[≠] 0) (𝓝 (1 / Gamma (a + 1))) := by
  have hJ0 : incGammaJ (a - 1) 0 = 1 / a := by
    rw [incGammaJ]
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have h := integral_cpow (a := 0) (b := 1) (r := a - 1) (Or.inl (by simp; linarith))
    rw [h]
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
    simp [zero_cpow ha0]
  have hval : 1 / Gamma a * incGammaJ (a - 1) 0 = 1 / Gamma (a + 1) := by
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
    rw [hJ0, Complex.Gamma_add_one a ha0]; field_simp
  refine ⟨hval, ?_⟩
  rw [← hval]
  have hc := ((differentiable_incGammaStar_integral ha).continuous.tendsto 0)
  refine (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [dlmf_8_2_7 hz, incGammaJ]

/-- **DLMF 8.4.3**: `γ*(½, −z²) = (2e^{z²}/(z√π)) F(z)`, `z ≠ 0` (`F` = Dawson's integral). -/
theorem dlmf_8_4_3 {z : ℂ} (hz : z ≠ 0) :
    incGammaStar (1 / 2) (-z ^ 2) = 2 * cexp (z ^ 2) / (z * √π) * dawson z := by
  have hz2 : -z ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hz)
  rw [dlmf_8_2_7 hz2, Complex.Gamma_one_half_eq, dawson]
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * cexp (-(-z ^ 2 * t))
  have himg := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun u : ℝ => u ^ 2) (f' := fun u => 2 * u) measurableSet_Ioo
    (fun x _ => (hasDerivAt_pow 2 x).hasDerivWithinAt.congr_deriv (by simp))
    (fun a ha b hb h => (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 h) g
  rw [image_sq_Ioo] at himg
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, |2 * u| • g (u ^ 2) = 2 * cexp ((z * u) ^ 2) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hsq : (((u ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) = (u : ℂ)⁻¹ := by
      rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg,
        cpow_half_eq_of_sq (v := (u : ℂ)) (by push_cast; ring) (by simpa using hu0)]
    simp only [g]
    rw [hsq, abs_of_pos (by positivity), real_smul]
    push_cast
    field_simp
  have hL : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * cexp (-(-z ^ 2 * t))) =
      ∫ u in (0 : ℝ)..1, 2 * cexp ((z * u) ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact himg.trans (setIntegral_congr_fun measurableSet_Ioo hpt)
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  rw [hL, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    show (π : ℂ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) from ofReal_cpow_one_half Real.pi_pos.le,
    Complex.exp_neg]
  field_simp

/-- **DLMF 8.4.4**: `Γ(0, z) = ∫_z^∞ t^{−1} e^{−t} dt = E₁(z)` (`dlmf_6_11_1`). -/
theorem dlmf_8_4_4 (z : ℂ) : incGammaUpper 0 z = expIntE₁ z := (dlmf_6_11_1 z).symm

/-- **DLMF 8.4.5**: `Γ(1, z) = e^{−z}`. -/
theorem dlmf_8_4_5 (z : ℂ) : incGammaUpper 1 z = cexp (-z) := incGammaUpper_one_left z

/-- **DLMF 8.4.6**: `Γ(½, z²) = 2 ∫_z^∞ e^{−t²} dt = √π erfc z` (`ℜz > 0`). -/
theorem dlmf_8_4_6 {z : ℂ} (hz : 0 < z.re) :
    incGammaUpper (1 / 2) (z ^ 2) = 2 * ∫ s in Ioi (0 : ℝ), cexp (-(z + s) ^ 2) ∧
      incGammaUpper (1 / 2) (z ^ 2) = √π * erfc z := by
  have h := dlmf_7_11_2 hz
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h2 : incGammaUpper (1 / 2) (z ^ 2) = √π * erfc z := by rw [h]; field_simp
  refine ⟨?_, h2⟩
  rw [h2, erfc]
  field_simp

/-! ### The recurrence `Γ(a + 1, z) = a Γ(a, z) + z^a e^{−z}` (8.8.2) -/

/-- **DLMF 8.8.2**: `Γ(a + 1, z) = a Γ(a, z) + z^a e^{−z}`, `z ∉ (−∞, 0]`, every `a` (integration
by parts along the ray). -/
theorem incGammaUpper_add_one (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper (a + 1) z = a * incGammaUpper a z + z ^ a * cexp (-z) := by
  have hc := slitScale_pos hz
  have hzb : z ∈ Metric.ball z (slitScale z / 2) := Metric.mem_ball_self (by positivity)
  set Ψ : ℝ → ℂ := fun s => -((z + s) ^ a * cexp (-(z + s))) with hΨ
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt Ψ
      ((z + s) ^ (a + 1 - 1) * cexp (-(z + s)) - a * ((z + s) ^ (a - 1) * cexp (-(z + s)))) s := by
    intro s hs
    have hsl := (slit_shift hz hzb hs).1
    have h1 := (((hasDerivAt_id (s : ℂ)).const_add z).cpow_const (c := a) (by simpa using hsl))
      |>.comp_ofReal
    have h2 := (((hasDerivAt_id (s : ℂ)).const_add z).neg.cexp).comp_ofReal
    refine (h1.mul h2).neg.congr_deriv ?_
    simp only [id, add_sub_cancel_right, Pi.neg_apply]; ring
  have hint : IntegrableOn (fun s : ℝ => (z + s) ^ (a + 1 - 1) * cexp (-(z + s)) -
      a * ((z + s) ^ (a - 1) * cexp (-(z + s)))) (Ioi 0) :=
    (integrableOn_cpow_mul_exp_shift hz _).sub ((integrableOn_cpow_mul_exp_shift hz _).const_mul a)
  have hlim : Tendsto Ψ atTop (𝓝 0) := by
    have hR : 0 < ‖z‖ + slitScale z / 2 := by positivity
    have h := (tendsto_add_rpow_mul_exp_neg hR a.re)
    have h' := ((tendsto_const_nhds (x := (slitScale z / 2) ^ a.re)).mul
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).add h
    rw [mul_zero, zero_add] at h'
    have h'' := h'.const_mul (Real.exp (π * |a.im|) * Real.exp (‖z‖ + slitScale z / 2))
    rw [mul_zero] at h''
    refine squeeze_zero_norm' ?_ h''
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [hΨ, norm_neg]
    refine (norm_cpow_mul_exp_shift_le hz hzb hs a).trans (le_of_eq ?_)
    simp only [Function.comp_apply]; ring
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  rw [integral_sub (integrableOn_cpow_mul_exp_shift hz _)
    ((integrableOn_cpow_mul_exp_shift hz _).const_mul a), integral_const_mul] at hF
  rw [incGammaUpper, incGammaUpper]
  simp only [hΨ, Complex.ofReal_zero, add_zero, zero_sub, neg_neg] at hF
  linear_combination hF

/-! ### 8.4.13: the generalized exponential integral -/

/-- **DLMF 8.19.1**: the generalized exponential integral `E_p(z) = z^{p−1} Γ(1 − p, z)`. -/
noncomputable def genExpIntE (p z : ℂ) : ℂ := z ^ (p - 1) * incGammaUpper (1 - p) z

/-- **DLMF 8.4.13**: `Γ(1 − n, z) = z^{1−n} Eₙ(z)` (`z ≠ 0`). -/
theorem dlmf_8_4_13 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    incGammaUpper (1 - n) z = z ^ (1 - (n : ℂ)) * genExpIntE n z := by
  rw [genExpIntE, ← mul_assoc, ← cpow_add _ _ hz]; simp

/-! ### 8.4.12: the continuation of `γ*` in `a` -/

/-- The continuation of `γ*(a, z)` to all `a` (`z ∉ (−∞, 0]`):
`z^{−a}(1 − Γ(a, z)/Γ(a))`, with the entire `1/Γ`. -/
noncomputable def incGammaStarCont (a z : ℂ) : ℂ := z ^ (-a) * (1 - incGammaUpper a z * (Gamma a)⁻¹)

theorem incGammaStarCont_eq {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaStarCont a z = incGammaStar a z := by
  have hG := Gamma_ne_zero_of_re_pos ha
  have h3 := dlmf_8_2_3 ha hz
  rw [incGammaStarCont, incGammaStar, incGammaP,
    show incGammaLower a z = Gamma a - incGammaUpper a z by linear_combination h3]
  field_simp

/-- **DLMF §8.2(ii)**: `γ*(a, z)` is entire in `a` (for `z ∉ (−∞, 0]`). -/
theorem differentiable_incGammaStarCont {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ fun a => incGammaStarCont a z := by
  have hz0 := slitPlane_ne_zero hz
  intro a
  have h1 : DifferentiableAt ℂ (fun a : ℂ => z ^ (-a)) a :=
    ((hasStrictDerivAt_const_cpow (Or.inl hz0)).hasDerivAt.comp a (hasDerivAt_neg a))
      |>.differentiableAt
  have h2 : DifferentiableAt ℂ (fun a : ℂ => (Gamma a)⁻¹) a :=
    (differentiable_one_div_Gamma a).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
  exact h1.mul ((differentiableAt_const _).sub ((differentiable_incGammaUpper_param hz a).mul h2))

/-- **DLMF 8.4.12**: `γ*(−n, z) = zⁿ`. -/
theorem dlmf_8_4_12 (n : ℕ) (z : ℂ) : incGammaStarCont (-n) z = z ^ n := by
  rw [incGammaStarCont, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero, sub_zero, mul_one,
    neg_neg, cpow_natCast]

/-! ### 8.4.14 -/

/-- **DLMF 8.4.14**: `Q(n + ½, z²) = erfc z + (e^{−z²}/√π) ∑_{k=1}^{n} z^{2k−1}/(½)ₖ`
(`ℜz > 0`). -/
theorem dlmf_8_4_14 (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    incGammaQ ((n : ℂ) + 1 / 2) (z ^ 2) = erfc z + cexp (-z ^ 2) / √π *
      ∑ k ∈ Icc 1 n, z ^ (2 * k - 1) / (ascPochhammer ℂ k).eval (1 / 2) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hz2 : z ^ 2 ∈ slitPlane := by
    have hre2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq]
    have him2 : (z ^ 2).im = 2 * z.re * z.im := by simp [sq]; ring
    rcases eq_or_ne z.im 0 with him | him
    · refine mem_slitPlane_iff.2 (Or.inl ?_)
      rw [hre2, him]; nlinarith
    · refine mem_slitPlane_iff.2 (Or.inr ?_)
      rw [him2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') him
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hπ : Gamma (1 / 2) = √π := by
    rw [Complex.Gamma_one_half_eq, ofReal_cpow_one_half Real.pi_pos.le]
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    rw [incGammaQ, hπ, (dlmf_8_4_6 hz).2]
    simp
    field_simp
  | succ n ih =>
    have hre : 0 < ((n : ℂ) + 1 / 2).re := by simp; positivity
    have hrec := incGammaUpper_add_one ((n : ℂ) + 1 / 2) hz2
    have hG := Gamma_add_nat_eq (a := 1 / 2) (by norm_num) n
    have hG1 := Gamma_add_nat_eq (a := 1 / 2) (by norm_num) (n + 1)
    have hGne : Gamma ((n : ℂ) + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hre
    have hpow : (z ^ 2) ^ ((n : ℂ) + 1 / 2) = z ^ (2 * n + 1) := by
      rw [cpow_add _ _ (pow_ne_zero 2 hz0), cpow_natCast, cpow_half_eq_of_sq rfl hz]
      ring
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [incGammaQ] at ih ⊢
    push_cast at hG1 ⊢
    rw [show (n : ℂ) + 1 + 1 / 2 = (n : ℂ) + 1 / 2 + 1 by ring, hrec, hpow,
      Complex.Gamma_add_one _ (Gamma_ne_zero_of_re_pos hre |> fun h => by
        intro h0; rw [h0, zero_re] at hre; exact lt_irrefl _ hre)]
    have hGn : Gamma ((n : ℂ) + 1 / 2) = √π * (ascPochhammer ℂ n).eval (1 / 2) := by
      rw [show (n : ℂ) + 1 / 2 = 1 / 2 + n by ring, hG, hπ]
    have hP1 : (ascPochhammer ℂ (n + 1)).eval (1 / 2) =
        (ascPochhammer ℂ n).eval (1 / 2) * ((n : ℂ) + 1 / 2) := by
      rw [ascPochhammer_succ_eval]; ring
    have hn12 : ((n : ℂ) + 1 / 2) ≠ 0 := fun h0 => by rw [h0, zero_re] at hre; exact lt_irrefl _ hre
    have hPn : (ascPochhammer ℂ n).eval (1 / 2) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hGn; exact hGne hGn
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, hP1]
    have ih' := (div_eq_iff hGne).1 ih
    rw [ih', hGn]
    generalize (∑ k ∈ Icc 1 n, z ^ (2 * k - 1) / (ascPochhammer ℂ k).eval (1 / 2)) = T
    generalize (ascPochhammer ℂ n).eval (1 / 2) = P at hPn ⊢
    generalize ((n : ℂ) + 1 / 2) = c at hn12 ⊢
    field_simp
    ring

/-! ### 8.4.15 (first form) -/

/-- **DLMF 8.4.15** (first equality):
`Γ(−n, z) = ((−1)ⁿ/n!) (E₁(z) − e^{−z} ∑_{k=0}^{n−1} (−1)ᵏ k!/z^{k+1})`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_4_15 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper (-n) z = (-1) ^ n / n ! *
      (expIntE₁ z - cexp (-z) * ∑ k ∈ range n, (-1) ^ k * k ! / z ^ (k + 1)) := by
  have hz0 := slitPlane_ne_zero hz
  induction n with
  | zero => simp [dlmf_8_4_4]
  | succ n ih =>
    have hrec := incGammaUpper_add_one (-((n + 1 : ℕ) : ℂ)) hz
    rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring, ih] at hrec
    have hpow : z ^ (-((n + 1 : ℕ) : ℂ)) = (z ^ (n + 1))⁻¹ := by
      rw [cpow_neg, cpow_natCast]
    rw [hpow] at hrec
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hzn : z ^ (n + 1) ≠ 0 := pow_ne_zero _ hz0
    push_cast at hrec hn1 ⊢
    rw [sum_range_succ, Nat.factorial_succ]
    set S := ∑ k ∈ range n, (-1 : ℂ) ^ k * k ! / z ^ (k + 1) with hS
    have hG : incGammaUpper (-((n : ℂ) + 1)) z =
        ((z ^ (n + 1))⁻¹ * cexp (-z) - (-1) ^ n / n ! * (expIntE₁ z - cexp (-z) * S)) /
          ((n : ℂ) + 1) :=
      eq_div_of_mul_eq hn1 (by linear_combination hrec)
    rw [hG]
    have hσ : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination (-(cexp (-z) * (n ! : ℂ))) * hσ

end Azurite.DLMF
