/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section13Inhomogeneous
public import Azurite.Texts.DLMF.Chapter3.Section6Weber
public import Azurite.Texts.DLMF.Chapter10.Section2Y

@[expose] public section

/-!
# DLMF §11.10 Anger–Weber functions: definitions, differential equations, recurrence relations

Formalizations of <https://dlmf.nist.gov/11.10>. `𝐉_ν` is `angerJ`, `𝐄_ν` is `weberEc` (`weberE`, §3.6(vi), for real arguments; `weberEc_ofReal`).

* (i): 11.10.1, 11.10.2 (definitions), entire in `(ν, z) ∈ ℂ²` (`differentiable_angerJ`, `differentiable_weberEc`), 11.10.3.
* (ii): 11.10.5–11.10.7 (`dlmf_11_10_6`, `dlmf_11_10_7`), on `z ≠ 0`.
* (iv): from the graphs, for real `ν, x`: `𝐉_ν(x)² + 𝐄_ν(x)² ≤ 1` (`angerJ_sq_add_weberE_sq_le`).
* (v): 11.10.12–11.10.14. (vii): 11.10.25.
* (ix): 11.10.32–11.10.37.

`𝐀_ν` is in `Section10A.lean`; both functions are combinations of `∫₀^π e^{c(νθ − z sin θ)}dθ`, `c = ±i` (`angK`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 11.10.1**: the Anger function `𝐉_ν(z) = (1/π)∫₀^π cos(νθ − z sin θ)dθ`. -/
noncomputable def angerJ (ν z : ℂ) : ℂ := 1 / π * ∫ θ in (0 : ℝ)..π, cos (ν * θ - z * sin θ)

/-- **DLMF 11.10.2**: the Weber function `𝐄_ν(z) = (1/π)∫₀^π sin(νθ − z sin θ)dθ`. -/
noncomputable def weberEc (ν z : ℂ) : ℂ := 1 / π * ∫ θ in (0 : ℝ)..π, sin (ν * θ - z * sin θ)

theorem weberEc_ofReal (ν x : ℝ) : weberEc ν x = (weberE ν x : ℂ) := by
  rw [weberEc, weberE, ofReal_mul, ← intervalIntegral.integral_ofReal]; push_cast; rfl

/-- `∫₀^π e^{c(νθ − z sin θ)}dθ`. -/
noncomputable def angK (c : ℂ) (p : ℂ × ℂ) : ℂ := ∫ θ in (0 : ℝ)..π, cexp (c * (p.1 * θ - p.2 * sin θ))

theorem intervalIntegrable_angK (c ν z : ℂ) (a b : ℝ) : IntervalIntegrable (fun θ : ℝ => cexp (c * (ν * θ - z * sin θ))) volume a b :=
  (by fun_prop : Continuous fun θ : ℝ => cexp (c * (ν * θ - z * sin θ))).intervalIntegrable _ _

theorem angerJ_eq_angK (ν z : ℂ) : angerJ ν z = 1 / (2 * π) * (angK I (ν, z) + angK (-I) (ν, z)) := by
  have h : ∫ θ in (0 : ℝ)..π, cos (ν * θ - z * sin θ) = 1 / 2 * (angK I (ν, z) + angK (-I) (ν, z)) := by
    rw [angK, angK, ← intervalIntegral.integral_add (intervalIntegrable_angK I ν z 0 π) (intervalIntegrable_angK (-I) ν z 0 π), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    generalize ν * (θ : ℂ) - z * sin θ = u
    rw [Complex.cos, show -u * I = -I * u by ring, mul_comm u I]; ring
  rw [angerJ, h, ← mul_assoc, one_div_mul_one_div, mul_comm (π : ℂ)]

theorem weberEc_eq_angK (ν z : ℂ) : weberEc ν z = 1 / (2 * π * I) * (angK I (ν, z) - angK (-I) (ν, z)) := by
  have h : ∫ θ in (0 : ℝ)..π, sin (ν * θ - z * sin θ) = 1 / (2 * I) * (angK I (ν, z) - angK (-I) (ν, z)) := by
    rw [angK, angK, ← intervalIntegral.integral_sub (intervalIntegrable_angK I ν z 0 π) (intervalIntegrable_angK (-I) ν z 0 π), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    generalize ν * (θ : ℂ) - z * sin θ = u
    rw [Complex.sin, show -u * I = -I * u by ring, mul_comm u I]
    field_simp
    linear_combination (cexp (-(I * u)) - cexp (I * u)) * I_sq
  rw [weberEc, h, ← mul_assoc, one_div_mul_one_div]; congr 2; ring

/-! ### Differentiability -/

/-- The derivative of the integrand in `(ν, z)`. -/
noncomputable def angKD (c : ℂ) (p : ℂ × ℂ) (θ : ℝ) : ℂ × ℂ →L[ℂ] ℂ :=
  cexp (c * (p.1 * θ - p.2 * sin θ)) • (c • ((θ : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - (sin θ : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem hasFDerivAt_angK (c : ℂ) (p₀ : ℂ × ℂ) : HasFDerivAt (angK c) (∫ θ in (0 : ℝ)..π, angKD c p₀ θ) p₀ := by
  set R := ‖p₀‖ + 1
  have hcont : ∀ p, Continuous (angKD c p) := fun p => by unfold angKD; fun_prop
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun p (θ : ℝ) => cexp (c * (p.1 * θ - p.2 * sin θ))) (F' := angKD c)
    (s := Metric.ball p₀ 1) (bound := fun _ => Real.exp (‖c‖ * (R * π + R)) * (‖c‖ * (π * 1 + 1 * 1))) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun p => (by fun_prop : Continuous fun θ : ℝ => cexp (c * (p.1 * θ - p.2 * sin θ))).aestronglyMeasurable)
    (intervalIntegrable_angK _ _ _ _ _) (hcont p₀).aestronglyMeasurable (Eventually.of_forall fun θ hθ p hp => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ p _ => ?_)
  · rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hR : ‖p‖ ≤ R := by
      have h1 := norm_le_norm_add_norm_sub' p p₀
      rw [Metric.mem_ball, dist_eq_norm] at hp
      simp only [R]; linarith
    have h1 := (norm_fst_le p).trans hR
    have h2 := (norm_snd_le p).trans hR
    have h3 : ‖(θ : ℂ)‖ ≤ π := by rw [norm_real, Real.norm_of_nonneg hθ.1.le]; exact hθ.2
    have h4 : ‖sin (θ : ℂ)‖ ≤ 1 := by rw [← ofReal_sin, norm_real]; exact Real.abs_sin_le_one θ
    have h5 := ContinuousLinearMap.norm_fst_le (𝕜 := ℂ) (E := ℂ) (F := ℂ)
    have h6 := ContinuousLinearMap.norm_snd_le (𝕜 := ℂ) (E := ℂ) (F := ℂ)
    have hR0 : 0 ≤ R := (norm_nonneg p).trans hR
    rw [angKD, norm_smul, norm_smul]
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity) (Real.exp_pos _).le
    · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, norm_mul]
      calc _ ≤ R * π + R * 1 := by gcongr
        _ = _ := by ring
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      gcongr
  · have h1 : HasFDerivAt (fun p : ℂ × ℂ => c * (p.1 * θ - p.2 * sin θ))
        (c • ((θ : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - (sin θ : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) p :=
      ((hasFDerivAt_fst.mul_const (θ : ℂ)).sub (hasFDerivAt_snd.mul_const (sin θ : ℂ))).const_mul c
    exact h1.cexp

theorem differentiable_angK (c : ℂ) : Differentiable ℂ (angK c) := fun p => (hasFDerivAt_angK c p).differentiableAt

/-- **DLMF §11.10(i)**: `𝐉_ν(z)` is an entire function of `(ν, z)`. -/
theorem differentiable_angerJ : Differentiable ℂ fun p : ℂ × ℂ => angerJ p.1 p.2 := by
  simp_rw [angerJ_eq_angK]
  exact ((differentiable_angK I).add (differentiable_angK (-I))).const_mul _

/-- **DLMF §11.10(i)**: `𝐄_ν(z)` is an entire function of `(ν, z)`. -/
theorem differentiable_weberEc : Differentiable ℂ fun p : ℂ × ℂ => weberEc p.1 p.2 := by
  simp_rw [weberEc_eq_angK]
  exact ((differentiable_angK I).sub (differentiable_angK (-I))).const_mul _

theorem differentiable_angerJ_nu (z : ℂ) : Differentiable ℂ fun ν => angerJ ν z :=
  differentiable_angerJ.comp (f := fun ν : ℂ => (ν, z)) (by fun_prop)

theorem differentiable_angerJ_z (ν : ℂ) : Differentiable ℂ (angerJ ν) := differentiable_angerJ.comp (f := fun z : ℂ => (ν, z)) (by fun_prop)

theorem differentiable_weberEc_nu (z : ℂ) : Differentiable ℂ fun ν => weberEc ν z :=
  differentiable_weberEc.comp (f := fun ν : ℂ => (ν, z)) (by fun_prop)

theorem differentiable_weberEc_z (ν : ℂ) : Differentiable ℂ (weberEc ν) := differentiable_weberEc.comp (f := fun z : ℂ => (ν, z)) (by fun_prop)

/-! ### Derivatives and recurrence relations -/

/-- `2K′ = K_{ν−1} − K_{ν+1}`. -/
theorem hasDerivAt_angK {c : ℂ} (hc : c = I ∨ c = -I) (ν z : ℂ) :
    HasDerivAt (fun z => angK c (ν, z)) (1 / 2 * (angK c (ν - 1, z) - angK c (ν + 1, z))) z := by
  have h1 : HasDerivAt (fun z : ℂ => (ν, z)) ((0 : ℂ), (1 : ℂ)) z := (hasDerivAt_const z ν).prodMk (hasDerivAt_id z)
  have h2 := (hasFDerivAt_angK c (ν, z)).comp_hasDerivAt z h1
  refine h2.congr_deriv ?_
  have hi : IntervalIntegrable (angKD c (ν, z)) volume 0 π := (by unfold angKD; fun_prop : Continuous (angKD c (ν, z))).intervalIntegrable _ _
  rw [ContinuousLinearMap.intervalIntegral_apply hi, angK, angK, ← intervalIntegral.integral_sub (intervalIntegrable_angK _ _ _ _ _) (intervalIntegrable_angK _ _ _ _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [angKD, smul_apply, sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_sub]
  rw [show c * ((ν - 1) * θ - z * sin θ) = c * (ν * θ - z * sin θ) + -(c * θ) by ring, show c * ((ν + 1) * θ - z * sin θ) = c * (ν * θ - z * sin θ) + c * θ by ring,
    Complex.exp_add, Complex.exp_add]
  generalize cexp (c * (ν * θ - z * sin θ)) = E
  rw [Complex.sin]
  rcases hc with rfl | rfl
  · rw [show -(θ : ℂ) * I = -(I * θ) by ring, mul_comm (θ : ℂ) I]
    linear_combination (E * (cexp (-(I * θ)) - cexp (I * θ)) * (-1 / 2)) * I_sq
  · rw [show -(θ : ℂ) * I = -I * θ by ring, show -(-I * (θ : ℂ)) = θ * I by ring]
    linear_combination (E * (cexp (-I * θ) - cexp (θ * I)) * (1 / 2)) * I_sq

/-- `z(K_{ν−1} + K_{ν+1}) = 2νK_ν − 2(e^{cνπ} − 1)/c`. -/
theorem angK_rec {c : ℂ} (hc : c = I ∨ c = -I) (ν z : ℂ) :
    z * (angK c (ν - 1, z) + angK c (ν + 1, z)) = 2 * ν * angK c (ν, z) + 2 * c * (cexp (c * (ν * π)) - 1) := by
  have hc2 : c * c = -1 := by rcases hc with rfl | rfl <;> simp
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun θ : ℝ => cexp (c * (ν * θ - z * sin θ))) (cexp (c * (ν * θ - z * sin θ)) * (c * (ν - z * cos θ))) θ := fun θ _ => by
    have h1 : HasDerivAt (fun θ : ℂ => c * (ν * θ - z * sin θ)) (c * (ν - z * cos θ)) (θ : ℂ) := by
      have := (((hasDerivAt_id (θ : ℂ)).const_mul ν).sub ((Complex.hasDerivAt_sin (θ : ℂ)).const_mul z)).const_mul c
      simpa using this
    exact h1.cexp.comp_ofReal
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop :
    Continuous fun θ : ℝ => cexp (c * (ν * θ - z * sin θ)) * (c * (ν - z * cos θ))).intervalIntegrable _ _)
  rw [← ofReal_sin, ← ofReal_sin, Real.sin_pi, Real.sin_zero, ofReal_zero, mul_zero, mul_zero, sub_zero, sub_zero, mul_zero, Complex.exp_zero] at h2
  have h3 : ∫ θ in (0 : ℝ)..π, cexp (c * (ν * θ - z * sin θ)) * (c * (ν - z * cos θ)) =
      c * ν * angK c (ν, z) - c * z * (1 / 2 * (angK c (ν - 1, z) + angK c (ν + 1, z))) := by
    rw [angK, angK, angK, ← intervalIntegral.integral_add (intervalIntegrable_angK _ _ _ _ _) (intervalIntegrable_angK _ _ _ _ _), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((intervalIntegrable_angK _ _ _ _ _).const_mul _)
        ((((intervalIntegrable_angK _ _ _ _ _).add (intervalIntegrable_angK _ _ _ _ _)).const_mul _).const_mul _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show c * ((ν - 1) * θ - z * sin θ) = c * (ν * θ - z * sin θ) + -(c * θ) by ring, show c * ((ν + 1) * θ - z * sin θ) = c * (ν * θ - z * sin θ) + c * θ by ring,
      Complex.exp_add, Complex.exp_add]
    have e : cos (θ : ℂ) = 1 / 2 * (cexp (-(c * θ)) + cexp (c * θ)) := by
      rw [Complex.cos]
      rcases hc with rfl | rfl
      · rw [show -(θ : ℂ) * I = -(I * θ) by ring, mul_comm (θ : ℂ) I]; ring
      · rw [show -(-I * (θ : ℂ)) = θ * I by ring, show -(θ : ℂ) * I = -I * θ by ring]; ring
    rw [e]; ring
  rw [h3] at h2
  linear_combination (2 * c) * h2 + (z * (angK c (ν - 1, z) + angK c (ν + 1, z)) - 2 * ν * angK c (ν, z)) * hc2

theorem exp_I_mul_sub (a : ℂ) : cexp (I * (a * π)) - cexp (-I * (a * π)) = 2 * I * sin (π * a) := by
  rw [Complex.sin, show -(π * a) * I = -I * (a * π) by ring, show π * a * I = I * (a * π) by ring]
  linear_combination (cexp (I * (a * π)) - cexp (-I * (a * π))) * I_sq

theorem exp_I_mul_add (a : ℂ) : cexp (I * (a * π)) + cexp (-I * (a * π)) = 2 * cos (π * a) := by
  rw [Complex.cos, show -(π * a) * I = -I * (a * π) by ring, show π * a * I = I * (a * π) by ring]; ring

/-- `z(𝐉_{ν−1} + 𝐉_{ν+1}) = 2ν𝐉_ν − (2/π)sin(πν)`. -/
theorem angerJ_rec (ν z : ℂ) : z * (angerJ (ν - 1) z + angerJ (ν + 1) z) = 2 * ν * angerJ ν z - 2 / π * sin (π * ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := angK_rec (Or.inl rfl) ν z
  have h2 := angK_rec (Or.inr rfl) ν z
  have h3 := exp_I_mul_sub ν
  simp only [angerJ_eq_angK]
  field_simp
  linear_combination h1 + h2 + 2 * I * h3 + 4 * sin (π * ν) * I_sq

/-- `z(𝐄_{ν−1} + 𝐄_{ν+1}) = 2ν𝐄_ν − (2/π)(1 − cos(πν))`. -/
theorem weberEc_rec (ν z : ℂ) : z * (weberEc (ν - 1) z + weberEc (ν + 1) z) = 2 * ν * weberEc ν z - 2 / π * (1 - cos (π * ν)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := angK_rec (Or.inl rfl) ν z
  have h2 := angK_rec (Or.inr rfl) ν z
  have h3 := exp_I_mul_add ν
  simp only [weberEc_eq_angK]
  field_simp
  linear_combination h1 - h2 + 2 * I * h3

/-- **DLMF 11.10.32**, `z ≠ 0`. -/
theorem dlmf_11_10_32 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    angerJ (ν - 1) z + angerJ (ν + 1) z = 2 * ν / z * angerJ ν z - 2 / (π * z) * sin (π * ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := angerJ_rec ν z
  field_simp at h ⊢
  linear_combination h

/-- **DLMF 11.10.33**, `z ≠ 0`. -/
theorem dlmf_11_10_33 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    weberEc (ν - 1) z + weberEc (ν + 1) z = 2 * ν / z * weberEc ν z - 2 / (π * z) * (1 - cos (π * ν)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := weberEc_rec ν z
  field_simp at h ⊢
  linear_combination h

theorem hasDerivAt_angerJ (ν z : ℂ) : HasDerivAt (angerJ ν) (1 / 2 * (angerJ (ν - 1) z - angerJ (ν + 1) z)) z := by
  have h := ((hasDerivAt_angK (Or.inl rfl) ν z).add (hasDerivAt_angK (Or.inr rfl) ν z)).const_mul (1 / (2 * π : ℂ))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => angerJ_eq_angK ν z)).congr_deriv ?_
  rw [angerJ_eq_angK, angerJ_eq_angK]; ring

theorem hasDerivAt_weberEc (ν z : ℂ) : HasDerivAt (weberEc ν) (1 / 2 * (weberEc (ν - 1) z - weberEc (ν + 1) z)) z := by
  have h := ((hasDerivAt_angK (Or.inl rfl) ν z).sub (hasDerivAt_angK (Or.inr rfl) ν z)).const_mul (1 / (2 * π * I : ℂ))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => weberEc_eq_angK ν z)).congr_deriv ?_
  rw [weberEc_eq_angK, weberEc_eq_angK]; ring

/-- **DLMF 11.10.34**. -/
theorem dlmf_11_10_34 (ν z : ℂ) : 2 * deriv (angerJ ν) z = angerJ (ν - 1) z - angerJ (ν + 1) z := by rw [(hasDerivAt_angerJ ν z).deriv]; ring

/-- **DLMF 11.10.35**. -/
theorem dlmf_11_10_35 (ν z : ℂ) : 2 * deriv (weberEc ν) z = weberEc (ν - 1) z - weberEc (ν + 1) z := by rw [(hasDerivAt_weberEc ν z).deriv]; ring

/-- **DLMF 11.10.36**, both signs. -/
theorem dlmf_11_10_36 (ν z : ℂ) : z * deriv (angerJ ν) z + ν * angerJ ν z = z * angerJ (ν - 1) z + sin (π * ν) / π ∧
    z * deriv (angerJ ν) z - ν * angerJ ν z = -(z * angerJ (ν + 1) z) - sin (π * ν) / π := by
  have h := angerJ_rec ν z
  rw [(hasDerivAt_angerJ ν z).deriv]
  exact ⟨by linear_combination -(1 / 2) * h, by linear_combination (1 / 2) * h⟩

/-- **DLMF 11.10.37**, both signs. -/
theorem dlmf_11_10_37 (ν z : ℂ) : z * deriv (weberEc ν) z + ν * weberEc ν z = z * weberEc (ν - 1) z + (1 - cos (π * ν)) / π ∧
    z * deriv (weberEc ν) z - ν * weberEc ν z = -(z * weberEc (ν + 1) z) - (1 - cos (π * ν)) / π := by
  have h := weberEc_rec ν z
  rw [(hasDerivAt_weberEc ν z).deriv]
  exact ⟨by linear_combination -(1 / 2) * h, by linear_combination (1 / 2) * h⟩

/-! ### (ii) Differential equations -/

/-- **DLMF 11.10.5, 11.10.6**: `w = 𝐉_ν`, `f(ν, z) = (z − ν)sin(πν)/(πz²)`. -/
theorem dlmf_11_10_6 (ν : ℂ) : IsInhomSolution {0}ᶜ (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => (z - ν) / (π * z ^ 2) * sin (π * ν)) (angerJ ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine isInhomSolution_of_hasDerivAt isOpen_compl_singleton (w' := deriv (angerJ ν)) fun z hz => ?_
  have hz0 : z ≠ 0 := hz
  refine ⟨(hasDerivAt_angerJ ν z).differentiableAt.hasDerivAt, ?_⟩
  have h1 := ((hasDerivAt_angerJ (ν - 1) z).sub (hasDerivAt_angerJ (ν + 1) z)).const_mul (1 / 2)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => (hasDerivAt_angerJ ν z).deriv)).congr_deriv ?_
  have r1 := angerJ_rec (ν - 1) z
  have r2 := angerJ_rec (ν + 1) z
  have r3 := angerJ_rec ν z
  rw [(hasDerivAt_angerJ ν z).deriv, sub_add_cancel] at *
  rw [add_sub_cancel_right] at *
  have s1 : sin (π * (ν - 1)) = -sin (π * ν) := by rw [show (π : ℂ) * (ν - 1) = π * ν - π by ring, sin_sub_pi]
  have s2 : sin (π * (ν + 1)) = -sin (π * ν) := by rw [show (π : ℂ) * (ν + 1) = π * ν + π by ring, sin_add_pi]
  rw [s1] at r1
  rw [s2] at r2
  field_simp at r1 r2 r3 ⊢
  linear_combination z * r1 + z * r2 + 2 * ν * r3

/-- **DLMF 11.10.5, 11.10.7**: `w = 𝐄_ν`, `f(ν, z) = −(z + ν + (z − ν)cos(πν))/(πz²)`. -/
theorem dlmf_11_10_7 (ν : ℂ) : IsInhomSolution {0}ᶜ (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2)
    (fun z => -(1 / (π * z ^ 2)) * (z + ν + (z - ν) * cos (π * ν))) (weberEc ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine isInhomSolution_of_hasDerivAt isOpen_compl_singleton (w' := deriv (weberEc ν)) fun z hz => ?_
  have hz0 : z ≠ 0 := hz
  refine ⟨(hasDerivAt_weberEc ν z).differentiableAt.hasDerivAt, ?_⟩
  have h1 := ((hasDerivAt_weberEc (ν - 1) z).sub (hasDerivAt_weberEc (ν + 1) z)).const_mul (1 / 2)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => (hasDerivAt_weberEc ν z).deriv)).congr_deriv ?_
  have r1 := weberEc_rec (ν - 1) z
  have r2 := weberEc_rec (ν + 1) z
  have r3 := weberEc_rec ν z
  rw [(hasDerivAt_weberEc ν z).deriv, sub_add_cancel] at *
  rw [add_sub_cancel_right] at *
  have s1 : cos (π * (ν - 1)) = -cos (π * ν) := by rw [show (π : ℂ) * (ν - 1) = π * ν - π by ring, cos_sub_pi]
  have s2 : cos (π * (ν + 1)) = -cos (π * ν) := by rw [show (π : ℂ) * (ν + 1) = π * ν + π by ring, cos_add_pi]
  rw [s1] at r1
  rw [s2] at r2
  field_simp at r1 r2 r3 ⊢
  linear_combination z * r1 + z * r2 + 2 * ν * r3

/-! ### (v) Interrelations -/

/-- **DLMF 11.10.12**. -/
theorem dlmf_11_10_12 (ν z : ℂ) : angerJ ν (-z) = angerJ (-ν) z ∧ weberEc ν (-z) = -weberEc (-ν) z := by
  constructor
  · rw [angerJ, angerJ]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Complex.cos_neg]; congr 1; ring
  · rw [weberEc, weberEc, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Complex.sin_neg]; congr 1; ring

theorem intervalIntegrable_anger_cos (ν z : ℂ) (a b : ℝ) : IntervalIntegrable (fun θ : ℝ => cos (ν * θ - z * sin θ)) volume a b :=
  (by fun_prop : Continuous fun θ : ℝ => cos (ν * θ - z * sin θ)).intervalIntegrable _ _

theorem intervalIntegrable_anger_sin (ν z : ℂ) (a b : ℝ) : IntervalIntegrable (fun θ : ℝ => sin (ν * θ - z * sin θ)) volume a b :=
  (by fun_prop : Continuous fun θ : ℝ => sin (ν * θ - z * sin θ)).intervalIntegrable _ _

theorem integral_anger_linear (a b ν z : ℂ) : ∫ θ in (0 : ℝ)..π, (a * cos (ν * θ - z * sin θ) + b * sin (ν * θ - z * sin θ)) =
    a * (∫ θ in (0 : ℝ)..π, cos (ν * θ - z * sin θ)) + b * ∫ θ in (0 : ℝ)..π, sin (ν * θ - z * sin θ) := by
  rw [intervalIntegral.integral_add ((intervalIntegrable_anger_cos _ _ _ _).const_mul _) ((intervalIntegrable_anger_sin _ _ _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- `𝐉_{−ν} = cos(πν)𝐉_ν + sin(πν)𝐄_ν` and `𝐄_{−ν} = cos(πν)𝐄_ν − sin(πν)𝐉_ν`, by `θ → π − θ`. -/
theorem anger_reflect (ν z : ℂ) : angerJ (-ν) z = cos (π * ν) * angerJ ν z + sin (π * ν) * weberEc ν z ∧
    weberEc (-ν) z = cos (π * ν) * weberEc ν z - sin (π * ν) * angerJ ν z := by
  have hs : ∀ θ : ℝ, sin ((π - θ : ℝ) : ℂ) = sin θ := fun θ => by push_cast; exact Complex.sin_pi_sub _
  constructor
  · have h := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => cos (-ν * θ - z * sin θ)) π (a := 0) (b := π)
    rw [sub_self, sub_zero] at h
    have h2 : ∫ θ in (0 : ℝ)..π, cos (-ν * ((π - θ : ℝ) : ℂ) - z * sin ((π - θ : ℝ) : ℂ)) =
        ∫ θ in (0 : ℝ)..π, (cos (π * ν) * cos (ν * θ - z * sin θ) + sin (π * ν) * sin (ν * θ - z * sin θ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hs, ← Complex.cos_sub, ← Complex.cos_neg]; congr 1; push_cast; ring
    rw [angerJ, ← h, h2, integral_anger_linear, angerJ, weberEc]; ring
  · have h := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => sin (-ν * θ - z * sin θ)) π (a := 0) (b := π)
    rw [sub_self, sub_zero] at h
    have h2 : ∫ θ in (0 : ℝ)..π, sin (-ν * ((π - θ : ℝ) : ℂ) - z * sin ((π - θ : ℝ) : ℂ)) =
        ∫ θ in (0 : ℝ)..π, (-sin (π * ν) * cos (ν * θ - z * sin θ) + cos (π * ν) * sin (ν * θ - z * sin θ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hs, show -sin (π * ν) * cos (ν * θ - z * sin θ) + cos (π * ν) * sin (ν * θ - z * sin θ) = sin (ν * θ - z * sin θ - π * ν) by
        rw [Complex.sin_sub (ν * θ - z * sin θ) (π * ν)]; ring]
      congr 1; push_cast; ring
    rw [weberEc, ← h, h2, integral_anger_linear, angerJ, weberEc]; ring

/-- **DLMF 11.10.13**. -/
theorem dlmf_11_10_13 (ν z : ℂ) : sin (π * ν) * angerJ ν z = cos (π * ν) * weberEc ν z - weberEc (-ν) z := by rw [(anger_reflect ν z).2]; ring

/-- **DLMF 11.10.14**. -/
theorem dlmf_11_10_14 (ν z : ℂ) : sin (π * ν) * weberEc ν z = angerJ (-ν) z - cos (π * ν) * angerJ ν z := by rw [(anger_reflect ν z).1]; ring

/-- **DLMF 11.10.3**. -/
theorem dlmf_11_10_3 (ν z : ℂ) : 1 / π * ∫ θ in (0 : ℝ)..(2 * π), cos (ν * θ - z * sin θ) =
    (1 + cos (2 * π * ν)) * angerJ ν z + sin (2 * π * ν) * weberEc ν z := by
  have h := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => cos (ν * θ - z * sin θ)) (2 * π) (a := 0) (b := π)
  rw [show 2 * π - π = π by ring, sub_zero] at h
  have h2 : ∫ θ in (0 : ℝ)..π, cos (ν * ((2 * π - θ : ℝ) : ℂ) - z * sin ((2 * π - θ : ℝ) : ℂ)) =
      cos (2 * π * ν) * (∫ θ in (0 : ℝ)..π, cos (ν * θ - z * sin θ)) + sin (2 * π * ν) * ∫ θ in (0 : ℝ)..π, sin (ν * θ - z * sin θ) := by
    rw [← integral_anger_linear]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Complex.cos_sub]
    have : sin ((2 * π - θ : ℝ) : ℂ) = -sin θ := by push_cast; rw [Complex.sin_two_pi_sub]
    rw [this]; congr 1; push_cast; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_anger_cos ν z 0 π) (intervalIntegrable_anger_cos ν z π (2 * π)), ← h, h2, angerJ, weberEc]
  ring

/-! ### (vii) Values at `z = 0` -/

/-- **DLMF 11.10.25**, `ν ≠ 0`. -/
theorem dlmf_11_10_25 {ν : ℂ} (hν : ν ≠ 0) : angerJ ν 0 = sin (π * ν) / (π * ν) ∧ weberEc ν 0 = (1 - cos (π * ν)) / (π * ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := angerJ_rec ν 0
  have h2 := weberEc_rec ν 0
  rw [zero_mul] at h1 h2
  constructor
  · field_simp at h1 ⊢; linear_combination -(1 / 2) * h1
  · field_simp at h2 ⊢; linear_combination -(1 / 2) * h2

/-- `𝐉₀(0) = 1`, `𝐄₀(0) = 0`: the limits of 11.10.25. -/
theorem dlmf_11_10_25_zero : angerJ 0 0 = 1 ∧ weberEc 0 0 = 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · simp [angerJ, hπ]
  · simp [weberEc]

/-! ### (iv) Graphics -/

/-- **DLMF Figures 11.10.1–11.10.4**: for real `ν` and `x`, `𝐉_ν(x)` and `𝐄_ν(x)` are real and `𝐉_ν(x)² + 𝐄_ν(x)² ≤ 1`. -/
theorem angerJ_sq_add_weberE_sq_le (ν x : ℝ) : (angerJ ν x).im = 0 ∧ (weberEc ν x).im = 0 ∧ (angerJ ν x).re ^ 2 + (weberEc ν x).re ^ 2 ≤ 1 := by
  have hπ := Real.pi_pos
  have hJ : angerJ ν x = ((1 / π * ∫ θ in (0 : ℝ)..π, Real.cos (ν * θ - x * Real.sin θ) : ℝ) : ℂ) := by
    rw [angerJ, ofReal_mul, ← intervalIntegral.integral_ofReal]; push_cast; rfl
  refine ⟨by rw [hJ, ofReal_im], by rw [weberEc_ofReal, ofReal_im], ?_⟩
  have hc : (angerJ ν x).re + (weberEc ν x).re * I = 1 / π * ∫ θ in (0 : ℝ)..π, cexp (I * (ν * θ - x * sin θ)) := by
    have e1 : (((angerJ ν x).re : ℝ) : ℂ) = angerJ ν x := by rw [hJ, ofReal_re]
    have e2 : (((weberEc ν x).re : ℝ) : ℂ) = weberEc ν x := by rw [weberEc_ofReal, ofReal_re]
    rw [e1, e2, angerJ, weberEc, mul_assoc, ← mul_add, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (intervalIntegrable_anger_cos _ _ _ _) ((intervalIntegrable_anger_sin _ _ _ _).mul_const _)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [mul_comm I, Complex.exp_mul_I]
  have h1 : ‖∫ θ in (0 : ℝ)..π, cexp (I * (ν * θ - x * sin θ))‖ ≤ 1 * |π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => le_of_eq ?_
    rw [show I * ((ν : ℂ) * θ - x * sin θ) = ((ν * θ - x * Real.sin θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [sub_zero, abs_of_pos hπ, one_mul] at h1
  have h2 : ‖((angerJ ν x).re : ℂ) + (weberEc ν x).re * I‖ ≤ 1 := by
    rw [hc, norm_mul, norm_div, norm_one, norm_real, Real.norm_of_nonneg hπ.le, one_div, inv_mul_le_iff₀ hπ, mul_one]; exact h1
  have h3 := Complex.sq_norm (((angerJ ν x).re : ℂ) + (weberEc ν x).re * I)
  rw [Complex.normSq_add_mul_I] at h3
  rw [← h3]
  exact pow_le_one₀ (norm_nonneg _) h2

end Azurite.DLMF
