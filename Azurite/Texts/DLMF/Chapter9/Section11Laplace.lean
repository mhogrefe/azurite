/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Fourth

@[expose] public section

/-!
# The two-sided Laplace transform of `Ai²`

`∫_ℝ e^{px} Ai²(x) dx = e^{p³/12} (π/p)^{1/2}/(2π)`, `ℜp > 0` (`laplace_airyAi_sq`).

Method. `Ai²(x) = (c/π)∫_0^∞ Ai(c(x + t²)) dt` for all real `x` (`airyAi_sq_eq_sqInt`), Fubini,
the Laplace transform 9.10.13 of `Ai` after `y = c(x + t²)`, and the Gaussian integral; `c³ = 4`.
Used for 9.11.16 and 9.11.17.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `e^{pt} Ai(t)` is integrable on `ℝ` for `ℜp > 0`. -/
theorem integrable_laplace_airyAi_real {p : ℂ} (hp : 0 < p.re) :
    Integrable fun t : ℝ => cexp (p * t) * (Airy.Ai t : ℂ) := by
  have hIoi : IntegrableOn (fun t : ℝ => cexp (p * t) * (Airy.Ai t : ℂ)) (Ioi 0) :=
    (integrableOn_laplace_airyAi (-p) 0).congr_fun (fun t _ => by simp) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => cexp (-(p * t)) * (Airy.Ai (-t) : ℂ)) (Ioi 0) := by
    have := (integrableOn_negLap Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded hp 0).1
    simpa only [pow_zero, one_mul] using this
  have hIic : IntegrableOn (fun t : ℝ => cexp (p * t) * (Airy.Ai t : ℂ)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (hneg.congr_fun (fun t _ => by push_cast; ring_nf) measurableSet_Ioi)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- `Ai` is bounded on `ℝ`. -/
theorem exists_abs_airyAi_le : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, |Airy.Ai x| ≤ K := by
  obtain ⟨M, hM0, hM⟩ := expDecay_airyAi.bound 0
  refine ⟨max (airyM 0) M, le_max_of_le_right hM0, fun x => ?_⟩
  rcases le_total x 0 with hx | hx
  · exact (airyAi_neg_bounded x hx).trans (le_max_left _ _)
  · refine (hM x (by simpa using hx)).trans ?_
    calc M * Real.exp (-x / 2) ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) hM0
      _ ≤ _ := by rw [mul_one]; exact le_max_right _ _

theorem integrable_laplace_airyAi_sq {p : ℂ} (hp : 0 < p.re) :
    Integrable fun t : ℝ => cexp (p * t) * (Airy.Ai t : ℂ) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_airyAi_le
  refine ((integrable_laplace_airyAi_real hp).norm.const_mul K).mono'
    (Continuous.aestronglyMeasurable (by
      exact (by fun_prop : Continuous fun t : ℝ => cexp (p * t)).mul
        ((continuous_ofReal.comp continuous_airyAiReal).pow 2)))
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq]
  have := hK t
  calc ‖cexp (p * t)‖ * (|Airy.Ai t| * |Airy.Ai t|) ≤ ‖cexp (p * t)‖ * (K * |Airy.Ai t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (norm_nonneg _)
    _ = K * (‖cexp (p * t)‖ * |Airy.Ai t|) := by ring

/-- **`∫_ℝ e^{px} Ai²(x) dx = e^{p³/12} (π/p)^{1/2}/(2π)`**, `ℜp > 0`. -/
theorem laplace_airyAi_sq {p : ℂ} (hp : 0 < p.re) :
    ∫ t : ℝ, cexp (p * t) * (Airy.Ai t : ℂ) ^ 2 =
      cexp (p ^ 3 / 12) * (π / p) ^ (1 / 2 : ℂ) / (2 * π) := by
  set c := airySqC with hcdef
  have hc := airySqC_pos
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hc3 : (c : ℂ) ^ 3 = 4 := by exact_mod_cast airySqC_cube
  set q : ℂ := p / c
  have hq : 0 < q.re := by
    simp only [q, div_ofReal_re]; exact div_pos hp hc
  set g : ℝ → ℂ := fun y => cexp (q * y) * (Airy.Ai y : ℂ)
  have hg : Integrable g := integrable_laplace_airyAi_real hq
  set F : ℝ → ℝ → ℂ := fun x t => cexp (p * x) * (Airy.Ai (c * (x + t ^ 2)) : ℂ)
  have hF : ∀ x t : ℝ, F x t = cexp (-p * t ^ 2) * g (c * (x + t ^ 2)) := by
    intro x t
    simp only [F, g, q]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have hgx : ∀ t : ℝ, Integrable fun x : ℝ => g (c * (x + t ^ 2)) := fun t =>
    (hg.comp_mul_left' hc.ne').comp_add_right (t ^ 2)
  have hgint : ∀ t : ℝ, ∫ x : ℝ, g (c * (x + t ^ 2)) = c⁻¹ * ∫ y, g y := by
    intro t
    rw [integral_add_right_eq_self (fun x => g (c * x)) (t ^ 2), Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.2 hc), Complex.real_smul]
  have hgnorm : ∀ t : ℝ, ∫ x : ℝ, ‖g (c * (x + t ^ 2))‖ = c⁻¹ * ∫ y, ‖g y‖ := by
    intro t
    rw [integral_add_right_eq_self (fun x => ‖g (c * x)‖) (t ^ 2),
      Measure.integral_comp_mul_left (fun y => ‖g y‖), abs_of_pos (inv_pos.2 hc), smul_eq_mul]
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    Continuous.aestronglyMeasurable (by
      simp only [F]
      exact (by fun_prop : Continuous fun z : ℝ × ℝ => cexp (p * z.1)).mul
        (continuous_ofReal.comp (continuous_airyAiReal.comp (by fun_prop))))
  have hint : Integrable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine Eventually.of_forall fun t => ?_
      simp only [Function.uncurry_apply_pair]
      simp_rw [hF _ t]
      exact (hgx t).const_mul _
    · have hG := (((integrable_exp_neg_mul_sq hp).integrableOn (s := Ioi 0)).mul_const
        (c⁻¹ * ∫ y, ‖g y‖))
      refine hG.congr (Eventually.of_forall fun t => ?_)
      simp only [Function.uncurry_apply_pair]
      simp_rw [hF _ t, norm_mul]
      have hre : (-p * (t : ℂ) ^ 2).re = -p.re * t ^ 2 := by
        rw [← ofReal_pow, neg_mul, neg_re, re_mul_ofReal]; ring
      rw [integral_const_mul, hgnorm t, Complex.norm_exp, hre]
  -- the main computation
  have e1 : ∫ t : ℝ, cexp (p * t) * (Airy.Ai t : ℂ) ^ 2 =
      ((c / π : ℝ) : ℂ) * ∫ x : ℝ, ∫ t in Ioi (0 : ℝ), F x t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [F]
    rw [integral_const_mul, ← ofReal_pow, airyAi_sq_eq_sqInt x, sqInt, ← hcdef, ofReal_mul,
      ← integral_complex_ofReal]
    ring
  rw [e1, integral_integral_swap hint]
  have e2 : ∀ t : ℝ, ∫ x : ℝ, F x t = cexp (-p * t ^ 2) * (c⁻¹ * cexp (p ^ 3 / 12)) := by
    intro t
    simp_rw [hF _ t]
    rw [integral_const_mul, hgint t, dlmf_9_10_13 hq]
    congr 3
    simp only [q]
    field_simp
    rw [hc3]
    ring
  simp_rw [e2]
  rw [integral_mul_const, integral_gaussian_complex_Ioi hp]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  push_cast
  field_simp

end Azurite.DLMF
