/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section21Aux
public import Azurite.Texts.DLMF.Chapter8.Section21Lower
public import Azurite.Texts.DLMF.Chapter8.Section19Param

@[expose] public section

/-!
# DLMF §8.21(viii) for real variables: remainders with sign

For real `a` and `x > 0` the expansions 8.21.26, 8.21.27 are enveloping: the remainder after the
terms before index `s` (`s = 2m` for `f`, `s = 2m + 1` for `g`) is the term of index `s` times
a factor `θ ∈ (0, 1)`, provided `a < s + 1` (`dlmf_8_21_26_real`, `dlmf_8_21_27_real`).

* Stieltjes representations (`ℜa < 1`, `x > 0`; `genAuxF_stieltjes`, `genAuxG_stieltjes`):
  `f(a, x) = (x^{a+1}/Γ(1 − a)) ∫_0^∞ t^{−a}e^{−t}/(t² + x²) dt`,
  `g(a, x) = (x^a/Γ(1 − a)) ∫_0^∞ t^{1−a}e^{−t}/(t² + x²) dt`,
  from `g ∓ i f = x^a e^{±ix} E_{1−a}(±ix)` and the Stieltjes form of `E_p` (8.6.4).
* `trigT x b = x² ∫_0^∞ t^b e^{−t}/(t² + x²) dt / Γ(b + 1) ∈ (0, 1)`, with
  `T(b) = 1 − (b + 1)(b + 2) T(b + 2)/x²` (from `1/(t² + x²) = 1/x² − t²/(x²(t² + x²))`); so
  `f(a, x) = x^{a−1} T(−a)` for `a < 1`.
* Recurrences in `a` (`ℜz > 0`; `gensi_rec`, `genci_rec`, `genAuxF_rec`, `genAuxG_rec`):
  `si(a, z) = (a − 1) ci(a − 1, z) + z^{a−1} cos z`, `ci(a, z) = −(a − 1) si(a − 1, z) − z^{a−1} sin z`,
  `f(a, z) = z^{a−1} − (1 − a) g(a − 1, z)`, `g(a, z) = (1 − a) f(a − 1, z)`.
  They carry the bracket from `a < 1` to every real `a`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Recurrences in `a` -/

theorem cexp_half_pi_mul_succ (a : ℂ) :
    cexp (π / 2 * I * a) = I * cexp (π / 2 * I * (a - 1)) ∧
      cexp (-(π / 2 * I * a)) = -I * cexp (-(π / 2 * I * (a - 1))) := by
  have h1 : cexp (π / 2 * I) = I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  have h2 : cexp (-(π / 2 * I)) = -I := by
    rw [Complex.exp_neg, h1, Complex.inv_I]
  have s1 : cexp (π / 2 * I * a) = cexp (π / 2 * I) * cexp (π / 2 * I * (a - 1)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have s2 : cexp (-(π / 2 * I * a)) = cexp (-(π / 2 * I)) * cexp (-(π / 2 * I * (a - 1))) := by
    rw [← Complex.exp_add]; congr 1; ring
  exact ⟨by rw [s1, h1], by rw [s2, h2]⟩

theorem genTrig_pair_rec (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genci a z + I * gensi a z = I * (a - 1) * (genci (a - 1) z + I * gensi (a - 1) z) +
        I * z ^ (a - 1) * cexp (-(-I * z)) ∧
      genci a z - I * gensi a z = -I * (a - 1) * (genci (a - 1) z - I * gensi (a - 1) z) -
        I * z ^ (a - 1) * cexp (-(I * z)) := by
  obtain ⟨u, v⟩ := dlmf_8_21_1_principal a hz
  obtain ⟨u', v'⟩ := dlmf_8_21_1_principal (a - 1) hz
  have r1 := incGammaUpper_add_one (a - 1) (neg_I_mul_mem_slitPlane hz)
  have r2 := incGammaUpper_add_one (a - 1) (I_mul_mem_slitPlane hz)
  rw [sub_add_cancel] at r1 r2
  obtain ⟨p1, p2⟩ := cpow_I_mul hz (a - 1)
  obtain ⟨e1, e2⟩ := cexp_half_pi_mul_succ a
  have hEE : cexp (π / 2 * I * (a - 1)) * cexp (-(π / 2 * I * (a - 1))) = 1 := by
    rw [← Complex.exp_add]; simp
  constructor
  · rw [u, u', e1, r1, p1]
    linear_combination (I * z ^ (a - 1) * cexp (-(-I * z))) * hEE
  · rw [v, v', e2, r2, p2]
    linear_combination (-(I * z ^ (a - 1) * cexp (-(I * z)))) * hEE

theorem cexp_neg_I_mul_eq (z : ℂ) :
    cexp (-(-I * z)) = Complex.cos z + Complex.sin z * I ∧
      cexp (-(I * z)) = Complex.cos z - Complex.sin z * I := by
  constructor
  · rw [show -(-I * z) = z * I by ring, Complex.exp_mul_I]
  · rw [show -(I * z) = (-z) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring

/-- `si(a, z) = (a − 1) ci(a − 1, z) + z^{a−1} cos z`, `|ph z| < π/2`. -/
theorem gensi_rec (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    gensi a z = (a - 1) * genci (a - 1) z + z ^ (a - 1) * Complex.cos z := by
  obtain ⟨hU, hV⟩ := genTrig_pair_rec a hz
  rw [(cexp_neg_I_mul_eq z).1] at hU
  rw [(cexp_neg_I_mul_eq z).2] at hV
  linear_combination (-I / 2) * hU + (I / 2) * hV +
    (gensi a z - (a - 1) * genci (a - 1) z - z ^ (a - 1) * Complex.cos z) * I_sq

/-- `ci(a, z) = −(a − 1) si(a − 1, z) − z^{a−1} sin z`, `|ph z| < π/2`. -/
theorem genci_rec (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genci a z = -(a - 1) * gensi (a - 1) z - z ^ (a - 1) * Complex.sin z := by
  obtain ⟨hU, hV⟩ := genTrig_pair_rec a hz
  rw [(cexp_neg_I_mul_eq z).1] at hU
  rw [(cexp_neg_I_mul_eq z).2] at hV
  linear_combination (1 / 2 : ℂ) * hU + (1 / 2 : ℂ) * hV +
    ((a - 1) * gensi (a - 1) z + z ^ (a - 1) * Complex.sin z) * I_sq

/-- `f(a, z) = z^{a−1} − (1 − a) g(a − 1, z)`, `|ph z| < π/2`. -/
theorem genAuxF_rec (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genAuxF a z = z ^ (a - 1) - (1 - a) * genAuxG (a - 1) z := by
  rw [genAuxF, genAuxG, gensi_rec a hz, genci_rec a hz]
  linear_combination (z ^ (a - 1)) * Complex.sin_sq_add_cos_sq z

/-- `g(a, z) = (1 − a) f(a − 1, z)`, `|ph z| < π/2`. -/
theorem genAuxG_rec (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genAuxG a z = (1 - a) * genAuxF (a - 1) z := by
  rw [genAuxF, genAuxG, gensi_rec a hz, genci_rec a hz]
  ring

/-! ### Stieltjes representations -/

theorem integrableOn_trigKernel {a : ℂ} (ha : a.re < 1) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-a) * cexp (-(t : ℂ))) (Ioi 0) := by
  have h := integrableOn_cpow_sub_one_mul_cexp_neg (a := 1 - a) (z := 1) (by simp; linarith)
    (by simp)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [one_mul]
  rw [show (1 : ℂ) - a - 1 = -a by ring]

theorem norm_I_mul_add_ge {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (x t : ℝ) :
    |x| ≤ ‖σ * I * x + t‖ := by
  have h := Complex.abs_im_le_norm (σ * I * x + t)
  rcases hσ with rfl | rfl
  · simpa using h
  · simpa using h

theorem I_mul_add_ne_zero {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    σ * I * x + t ≠ 0 := fun h => by
  have h1 := norm_I_mul_add_ge hσ x t
  rw [h, norm_zero, abs_of_pos hx] at h1
  linarith

theorem integrableOn_trigKernel_div {a : ℂ} (ha : a.re < 1) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (σ * I * x + t)) (Ioi 0) := by
  have hk := integrableOn_trigKernel ha
  have hinv : Continuous fun t : ℝ => (σ * I * (x : ℂ) + t)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => I_mul_add_ne_zero hσ hx t
  have hm : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) * (σ * I * (x : ℂ) + t)⁻¹)
      (volume.restrict (Ioi 0)) := hk.aestronglyMeasurable.mul hinv.aestronglyMeasurable
  refine (hk.norm.div_const x).mono' (by simpa [div_eq_mul_inv] using hm) ?_
  refine Eventually.of_forall fun t => ?_
  have h := norm_I_mul_add_ge hσ x t
  rw [abs_of_pos hx] at h
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hx h

/-- `g(a, x) ± i f(a, x) = (x^a/Γ(1 − a)) ∫_0^∞ t^{−a}e^{−t}/(t ∓ ix) dt`, `ℜa < 1`, `x > 0`. -/
theorem genAux_pair_stieltjes {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) :
    genAuxG a x + I * genAuxF a x = (x : ℂ) ^ a / Gamma (1 - a) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (-1 * I * x + t) ∧
      genAuxG a x - I * genAuxF a x = (x : ℂ) ^ a / Gamma (1 - a) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (1 * I * x + t) := by
  have hre : 0 < (x : ℂ).re := by simpa using hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hp : 0 < (1 - a).re := by simp; linarith
  obtain ⟨g1, g2⟩ := genAux_eq_genTrig a (x : ℂ)
  have e : ∀ t : ℝ, (t : ℂ) ^ ((1 : ℂ) - a - 1) = (t : ℂ) ^ (-a) := fun t => by
    rw [show (1 : ℂ) - a - 1 = -a by ring]
  constructor
  · have hs := genExpIntE_stieltjes hp (neg_I_mul_mem_slitPlane hre)
    have hEE : cexp (-I * x) * cexp (-(-I * (x : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [← g1, genTrig_eq_genExpInt (-1) a hx0,
      show log (x : ℂ) + -1 * (π / 2 * I) = log (x : ℂ) - π / 2 * I by ring,
      ← (log_I_mul hre).2, genExpInt_log' _ (neg_I_mul_mem_slitPlane hre), hs]
    simp only [e, show (-1 : ℂ) * I * x = -I * x by ring]
    linear_combination ((x : ℂ) ^ a / Gamma (1 - a) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (-I * x + t)) * hEE
  · have hs := genExpIntE_stieltjes hp (I_mul_mem_slitPlane hre)
    have hEE : cexp (I * x) * cexp (-(I * (x : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [← g2, genTrig_eq_genExpInt 1 a hx0,
      show log (x : ℂ) + 1 * (π / 2 * I) = log (x : ℂ) + π / 2 * I by ring,
      ← (log_I_mul hre).1, genExpInt_log' _ (I_mul_mem_slitPlane hre), hs]
    simp only [e, show (1 : ℂ) * I * x = I * x by ring]
    linear_combination ((x : ℂ) ^ a / Gamma (1 - a) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (I * x + t)) * hEE

theorem ofReal_sq_add_sq_ne_zero {x : ℝ} (hx : 0 < x) (t : ℝ) : (t : ℂ) ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by
  have h : (0 : ℝ) < t ^ 2 + x ^ 2 := by positivity
  exact_mod_cast h.ne'

theorem div_pair_eq (K : ℂ) {d₁ d₂ D : ℂ} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) (h : d₁ * d₂ = D) :
    K / d₁ - K / d₂ = (d₂ - d₁) * (K / D) ∧ K / d₁ + K / d₂ = (d₁ + d₂) * (K / D) := by
  subst h
  constructor
  · field_simp
  · field_simp
    ring

/-- **Stieltjes representation of `f`**:
`f(a, x) = (x^{a+1}/Γ(1 − a)) ∫_0^∞ t^{−a}e^{−t}/(t² + x²) dt`, `ℜa < 1`, `x > 0`. -/
theorem genAuxF_stieltjes {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) :
    genAuxF a x = (x : ℂ) ^ (a + 1) / Gamma (1 - a) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) := by
  obtain ⟨h1, h2⟩ := genAux_pair_stieltjes ha hx
  have i1 := integrableOn_trigKernel_div ha (Or.inr rfl) hx
  have i2 := integrableOn_trigKernel_div ha (Or.inl rfl) hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hd := integral_sub i1 i2
  have hc : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (-1 * I * x + t) -
      (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (1 * I * x + t)) =
      2 * I * x * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have n1 := I_mul_add_ne_zero (Or.inr rfl) hx t
    have n2 := I_mul_add_ne_zero (Or.inl rfl) hx t
    have n3 := ofReal_sq_add_sq_ne_zero hx t
    have key : ((-1 : ℂ) * I * x + t) * (1 * I * x + t) = (t : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
      linear_combination (-(x : ℂ) ^ 2) * I_sq
    beta_reduce
    rw [(div_pair_eq _ n1 n2 key).1]
    ring
  rw [hc] at hd
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have e : (x : ℂ) ^ (a + 1) = (x : ℂ) ^ a * x := by rw [cpow_add _ _ hx0, cpow_one]
  rw [e]
  have h3 : 2 * I * genAuxF a x = (x : ℂ) ^ a / Gamma (1 - a) *
      (2 * I * x * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2)) := by
    rw [hd]
    linear_combination h1 - h2
  have h4 : (2 : ℂ) * I ≠ 0 := by simp
  apply mul_left_cancel₀ h4
  rw [h3]; ring

/-- **Stieltjes representation of `g`**:
`g(a, x) = (x^a/Γ(1 − a)) ∫_0^∞ t^{1−a}e^{−t}/(t² + x²) dt`, `ℜa < 1`, `x > 0`. -/
theorem genAuxG_stieltjes {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) :
    genAuxG a x = (x : ℂ) ^ a / Gamma (1 - a) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (1 - a) * cexp (-(t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) := by
  obtain ⟨h1, h2⟩ := genAux_pair_stieltjes ha hx
  have i1 := integrableOn_trigKernel_div ha (Or.inr rfl) hx
  have i2 := integrableOn_trigKernel_div ha (Or.inl rfl) hx
  have hd := integral_add i1 i2
  have hc : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (-1 * I * x + t) +
      (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (1 * I * x + t)) =
      2 * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (1 - a) * cexp (-(t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have n1 := I_mul_add_ne_zero (Or.inr rfl) hx t
    have n2 := I_mul_add_ne_zero (Or.inl rfl) hx t
    have key : ((-1 : ℂ) * I * x + t) * (1 * I * x + t) = (t : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
      linear_combination (-(x : ℂ) ^ 2) * I_sq
    have ep : (t : ℂ) ^ (1 - a) = (t : ℂ) ^ (-a) * t := by
      rw [show (1 : ℂ) - a = -a + 1 by ring, cpow_add _ _ ht0, cpow_one]
    rw [ep, (div_pair_eq _ n1 n2 key).2]
    ring
  rw [hc] at hd
  have h3 : 2 * genAuxG a x = (x : ℂ) ^ a / Gamma (1 - a) *
      (2 * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (1 - a) * cexp (-(t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2)) := by
    rw [hd]
    linear_combination h1 + h2
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [h3]; ring

/-! ### The real Stieltjes integral -/

/-- `J(b) = ∫_0^∞ t^b e^{−t}/(t² + x²) dt`. -/
noncomputable def trigJ (x b : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ b * Real.exp (-t) / (t ^ 2 + x ^ 2)

theorem integrableOn_trigJ {x b : ℝ} (hx : 0 < x) (hb : -1 < b) :
    IntegrableOn (fun t : ℝ => t ^ b * Real.exp (-t) / (t ^ 2 + x ^ 2)) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul hb one_pos).div_const (x ^ 2)
  refine h.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ContinuousOn.div (ContinuousOn.mul
      (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)) (by fun_prop)) (by fun_prop)
      fun t _ => by positivity
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have hn : 0 ≤ t ^ b * Real.exp (-t) := by positivity
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    exact div_le_div_of_nonneg_left hn (by positivity) (by nlinarith [sq_nonneg t])

theorem trigJ_pos {x b : ℝ} (hx : 0 < x) (hb : -1 < b) : 0 < trigJ x b := by
  refine setIntegral_Ioi_pos (integrableOn_trigJ hx hb) (fun t ht => ?_) le_rfl fun t ht => ?_
  · have ht0 : (0 : ℝ) < t := ht
    positivity
  · have ht0 : (0 : ℝ) < t := ht
    positivity

/-- `J(b) = (Γ(b + 1) − J(b + 2))/x²`, from `1/(t² + x²) = (1 − t²/(t² + x²))/x²`. -/
theorem trigJ_rec {x b : ℝ} (hx : 0 < x) (hb : -1 < b) :
    trigJ x b = (Real.Gamma (b + 1) - trigJ x (b + 2)) / x ^ 2 := by
  rw [trigJ, trigJ, Real.Gamma_eq_integral (by linarith),
    ← integral_sub (Real.GammaIntegral_convergent (by linarith))
      (integrableOn_trigJ hx (by linarith)), ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have hD : t ^ 2 + x ^ 2 ≠ 0 := by positivity
  rw [add_sub_cancel_right, Real.rpow_add ht0 b 2, Real.rpow_two]
  field_simp
  ring

/-- `T(b) = x² J(b)/Γ(b + 1)`: the Stieltjes integral relative to its leading term. -/
noncomputable def trigT (x b : ℝ) : ℝ := x ^ 2 * trigJ x b / Real.Gamma (b + 1)

theorem trigT_pos {x b : ℝ} (hx : 0 < x) (hb : -1 < b) : 0 < trigT x b := by
  have := trigJ_pos hx hb
  have := Real.Gamma_pos_of_pos (show 0 < b + 1 by linarith)
  unfold trigT
  positivity

/-- `T(b) = 1 − (b + 1)(b + 2) T(b + 2)/x²`. -/
theorem trigT_rec {x b : ℝ} (hx : 0 < x) (hb : -1 < b) :
    trigT x b = 1 - (b + 1) * (b + 2) / x ^ 2 * trigT x (b + 2) := by
  have hG := (Real.Gamma_pos_of_pos (show 0 < b + 1 by linarith)).ne'
  have h1 : Real.Gamma (b + 2 + 1) = (b + 2) * ((b + 1) * Real.Gamma (b + 1)) := by
    rw [Real.Gamma_add_one (by linarith), show b + 2 = b + 1 + 1 by ring,
      Real.Gamma_add_one (by linarith)]
  have hb1 : b + 1 ≠ 0 := by linarith
  have hb2 : b + 2 ≠ 0 := by linarith
  unfold trigT
  rw [h1, trigJ_rec hx hb]
  field_simp

theorem trigT_lt_one {x b : ℝ} (hx : 0 < x) (hb : -1 < b) : trigT x b < 1 := by
  have h := trigT_pos hx (show -1 < b + 2 by linarith)
  rw [trigT_rec hx hb]
  have : 0 < (b + 1) * (b + 2) / x ^ 2 * trigT x (b + 2) := by
    have h1 : 0 < b + 1 := by linarith
    have h2 : 0 < b + 2 := by linarith
    positivity
  linarith

/-- The enveloping expansion of `T`: for `y > 0`,
`T(y − 1) = ∑_{k<m} (−1)ᵏ (y)_{2k}/x^{2k} + (−1)ᵐ (y)_{2m}/x^{2m} · T(y − 1 + 2m)`. -/
theorem trigT_expansion {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    trigT x (y - 1) = ∑ k ∈ Finset.range m,
        (-1) ^ k * (ascPochhammer ℝ (2 * k)).eval y / x ^ (2 * k) +
      (-1) ^ m * (ascPochhammer ℝ (2 * m)).eval y / x ^ (2 * m) * trigT x (y - 1 + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : (ascPochhammer ℝ (2 * (m + 1))).eval y =
        (ascPochhammer ℝ (2 * m)).eval y * (y + 2 * m) * (y + 2 * m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval]
      push_cast
      ring
    have e2 := trigT_rec hx (b := y - 1 + 2 * m) (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
    have e3 : y - 1 + 2 * ((m + 1 : ℕ) : ℝ) = y - 1 + 2 * m + 2 := by push_cast; ring
    rw [Finset.sum_range_succ, e1, e3, ih]
    linear_combination ((-1) ^ m * (ascPochhammer ℝ (2 * m)).eval y / x ^ (2 * m)) * e2

/-! ### The brackets -/

/-- `f(a, x) = x^{a−1} T(−a)` for real `a < 1`, `x > 0`. -/
theorem genAuxF_of_lt_one {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    genAuxF (a : ℂ) (x : ℂ) = ((x ^ (a - 1) * trigT x (-a) : ℝ) : ℂ) := by
  have hJ : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(a : ℂ)) * cexp (-(t : ℂ)) /
      ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) = (trigJ x (-a) : ℂ) := by
    rw [trigJ, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [ofReal_div, ofReal_mul, ofReal_cpow ht0.le]
    push_cast
    rfl
  have hG := (Real.Gamma_pos_of_pos (show 0 < -a + 1 by linarith)).ne'
  rw [genAuxF_stieltjes (by simpa using ha) hx, hJ,
    show (1 : ℂ) - a = ((-a + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le, ← ofReal_div,
    ← ofReal_mul]
  congr 1
  rw [trigT, show a + 1 = a - 1 + 2 by ring, Real.rpow_add hx, Real.rpow_two]
  field_simp

/-- The terms before index `2m` of 8.21.26, without the factor `x^{a−1}`. -/
noncomputable def auxFSum (a x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1) ^ k * (ascPochhammer ℝ (2 * k)).eval (1 - a) / x ^ (2 * k)

/-- The term of index `2m` of 8.21.26. -/
noncomputable def auxFTerm (a x : ℝ) (m : ℕ) : ℝ :=
  (-1) ^ m * (ascPochhammer ℝ (2 * m)).eval (1 - a) / x ^ (2 * m)

/-- The terms before index `2m + 1` of 8.21.27, without the factor `x^{a−1}`. -/
noncomputable def auxGSum (a x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1) ^ k * (ascPochhammer ℝ (2 * k + 1)).eval (1 - a) / x ^ (2 * k + 1)

/-- The term of index `2m + 1` of 8.21.27. -/
noncomputable def auxGTerm (a x : ℝ) (m : ℕ) : ℝ :=
  (-1) ^ m * (ascPochhammer ℝ (2 * m + 1)).eval (1 - a) / x ^ (2 * m + 1)

/-- `f(a, x) = x^{a−1}(S + θ t)` with `θ ∈ (0, 1)`, `S` the terms before index `2m` and `t` the
term of index `2m`. -/
def AuxFBracket (a x : ℝ) (m : ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ genAuxF (a : ℂ) (x : ℂ) =
    ((x ^ (a - 1) * (auxFSum a x m + θ * auxFTerm a x m) : ℝ) : ℂ)

/-- `g(a, x) = x^{a−1}(S + θ t)` with `θ ∈ (0, 1)`, `S` the terms before index `2m + 1` and `t`
the term of index `2m + 1`. -/
def AuxGBracket (a x : ℝ) (m : ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ genAuxG (a : ℂ) (x : ℂ) =
    ((x ^ (a - 1) * (auxGSum a x m + θ * auxGTerm a x m) : ℝ) : ℂ)

theorem ascPochhammer_succ_eval_one_sub (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval (1 - a) = (1 - a) * (ascPochhammer ℝ n).eval (1 - (a - 1)) := by
  rw [ascPochhammer_succ_left, show 1 - (a - 1) = 1 - a + 1 by ring]
  simp

theorem auxG_eq (a x : ℝ) (m : ℕ) :
    auxGSum a x m = (1 - a) / x * auxFSum (a - 1) x m ∧
      auxGTerm a x m = (1 - a) / x * auxFTerm (a - 1) x m := by
  constructor
  · rw [auxGSum, auxFSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ascPochhammer_succ_eval_one_sub]
    ring
  · rw [auxGTerm, auxFTerm, ascPochhammer_succ_eval_one_sub]
    ring

theorem auxF_succ_eq (a x : ℝ) (m : ℕ) :
    auxFSum a x (m + 1) = 1 - (1 - a) / x * auxGSum (a - 1) x m ∧
      auxFTerm a x (m + 1) = -((1 - a) / x) * auxGTerm (a - 1) x m := by
  constructor
  · rw [auxFSum, auxGSum, Finset.sum_range_succ', Finset.mul_sum]
    simp only [mul_zero, pow_zero, ascPochhammer_zero, Polynomial.eval_one, div_one, mul_one]
    have hsum : ∑ k ∈ Finset.range m,
        (-1) ^ (k + 1) * (ascPochhammer ℝ (2 * (k + 1))).eval (1 - a) / x ^ (2 * (k + 1)) =
        -∑ i ∈ Finset.range m, (1 - a) / x *
          ((-1) ^ i * (ascPochhammer ℝ (2 * i + 1)).eval (1 - (a - 1)) / x ^ (2 * i + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, ascPochhammer_succ_eval_one_sub]
      ring
    rw [hsum]
    ring
  · rw [auxFTerm, auxGTerm, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      ascPochhammer_succ_eval_one_sub]
    ring

theorem auxFBracket_of_lt_one {a x : ℝ} (ha : a < 1) (hx : 0 < x) (m : ℕ) :
    AuxFBracket a x m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨trigT x (1 - a - 1 + 2 * m), trigT_pos hx (by linarith), trigT_lt_one hx (by linarith),
    ?_⟩
  rw [genAuxF_of_lt_one ha hx, show -a = 1 - a - 1 by ring,
    trigT_expansion hx (show 0 < 1 - a by linarith) m, auxFSum, auxFTerm]
  congr 2
  ring

theorem auxGBracket_of_auxFBracket {a x : ℝ} (hx : 0 < x) {m : ℕ}
    (h : AuxFBracket (a - 1) x m) : AuxGBracket a x m := by
  obtain ⟨θ, h0, h1, h⟩ := h
  refine ⟨θ, h0, h1, ?_⟩
  have hrec := genAuxG_rec (a : ℂ) (z := (x : ℂ)) (by simpa using hx)
  rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring, h,
    show (1 : ℂ) - a = ((1 - a : ℝ) : ℂ) by push_cast; ring, ← ofReal_mul] at hrec
  rw [hrec]
  congr 1
  rw [(auxG_eq a x m).1, (auxG_eq a x m).2, Real.rpow_sub_one hx.ne' (a - 1)]
  field_simp

theorem auxFBracket_succ_of_auxGBracket {a x : ℝ} (hx : 0 < x) {m : ℕ}
    (h : AuxGBracket (a - 1) x m) : AuxFBracket a x (m + 1) := by
  obtain ⟨θ, h0, h1, h⟩ := h
  refine ⟨θ, h0, h1, ?_⟩
  have hrec := genAuxF_rec (a : ℂ) (z := (x : ℂ)) (by simpa using hx)
  rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring, h, ← ofReal_cpow hx.le,
    show (1 : ℂ) - a = ((1 - a : ℝ) : ℂ) by push_cast; ring, ← ofReal_mul, ← ofReal_sub] at hrec
  rw [hrec]
  congr 1
  rw [(auxF_succ_eq a x m).1, (auxF_succ_eq a x m).2, Real.rpow_sub_one hx.ne' (a - 1)]
  field_simp
  ring

theorem auxFBracket_all {x : ℝ} (hx : 0 < x) :
    ∀ (m : ℕ) (a : ℝ), a < 2 * m + 1 → AuxFBracket a x m
  | 0, a, ha => auxFBracket_of_lt_one (by simpa using ha) hx 0
  | m + 1, a, ha => by
    rcases lt_or_ge a 1 with h | _
    · exact auxFBracket_of_lt_one h hx _
    · refine auxFBracket_succ_of_auxGBracket hx (auxGBracket_of_auxFBracket hx
        (auxFBracket_all hx m (a - 1 - 1) ?_))
      push_cast at ha
      linarith

/-- **DLMF 8.21.26 for real variables, with the sign of the remainder**: for real `a`, `x > 0`
and `a < 2m + 1`,
`f(a, x) = x^{a−1}(∑_{k<m} (−1)ᵏ (1 − a)_{2k}/x^{2k} + θ (−1)ᵐ (1 − a)_{2m}/x^{2m})`, `0 < θ < 1`. -/
theorem dlmf_8_21_26_real {a x : ℝ} (hx : 0 < x) {m : ℕ} (ha : a < 2 * m + 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ genAuxF (a : ℂ) (x : ℂ) =
      ((x ^ (a - 1) * (∑ k ∈ Finset.range m,
          (-1) ^ k * (ascPochhammer ℝ (2 * k)).eval (1 - a) / x ^ (2 * k) +
        θ * ((-1) ^ m * (ascPochhammer ℝ (2 * m)).eval (1 - a) / x ^ (2 * m))) : ℝ) : ℂ) :=
  auxFBracket_all hx m a ha

/-- **DLMF 8.21.27 for real variables, with the sign of the remainder**: for real `a`, `x > 0`
and `a < 2m + 2`,
`g(a, x) = x^{a−1}(∑_{k<m} (−1)ᵏ (1 − a)_{2k+1}/x^{2k+1} + θ (−1)ᵐ (1 − a)_{2m+1}/x^{2m+1})`,
`0 < θ < 1`. -/
theorem dlmf_8_21_27_real {a x : ℝ} (hx : 0 < x) {m : ℕ} (ha : a < 2 * m + 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ genAuxG (a : ℂ) (x : ℂ) =
      ((x ^ (a - 1) * (∑ k ∈ Finset.range m,
          (-1) ^ k * (ascPochhammer ℝ (2 * k + 1)).eval (1 - a) / x ^ (2 * k + 1) +
        θ * ((-1) ^ m * (ascPochhammer ℝ (2 * m + 1)).eval (1 - a) / x ^ (2 * m + 1))) : ℝ) : ℂ) :=
  auxGBracket_of_auxFBracket hx (auxFBracket_all hx m (a - 1) (by linarith))

end Azurite.DLMF
