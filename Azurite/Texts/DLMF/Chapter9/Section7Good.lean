/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Terminant

@[expose] public section

/-!
# Weights satisfying the terminant bound

`TermGood p ψ`: `ψ ≥ 0` on `(0, ∞)`, `y^{2p−1}ψ(y)` is integrable there, and for every `ζ` off
`(−∞, 0]`

  `|∫₀^∞ y^{2p−1} ψ(y) ζ/(ζ + y²) dy| ≤ (1 + χ(p)) ∫₀^∞ y^{2p−1} ψ(y) dy`.

Gaussians `e^{−cy²}` are good (`termGood_gauss`, the terminant bound `norm_terminant_le`), and the
class is closed under nonnegative multiples, sums and (σ-finite) mixtures (`TermGood.mix`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- Weights `ψ` for which the terminant bound of order `p` holds. -/
def TermGood (p : ℝ) (ψ : ℝ → ℝ) : Prop :=
  (∀ y, 0 < y → 0 ≤ ψ y) ∧ IntegrableOn (fun y => y ^ (2 * p - 1) * ψ y) (Ioi 0) ∧
    ∀ ζ ∈ slitPlane, ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * ψ y : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2))‖ ≤
      (1 + airyChi p) * ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * ψ y

theorem termGood_gauss {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    TermGood p (fun y => Real.exp (-c * y ^ 2)) := by
  refine ⟨fun y _ => (Real.exp_pos _).le, integrableOn_term_gauss hp hc, fun ζ hζ => ?_⟩
  rw [integral_term_gauss hp hc]
  exact norm_terminant_le hp hc hζ

theorem TermGood.const_mul {p : ℝ} {ψ : ℝ → ℝ} (h : TermGood p ψ) {a : ℝ} (ha : 0 ≤ a) :
    TermGood p (fun y => a * ψ y) := by
  obtain ⟨h0, hi, hb⟩ := h
  refine ⟨fun y hy => mul_nonneg ha (h0 y hy), ?_, fun ζ hζ => ?_⟩
  · exact (hi.integrable.const_mul a).congr (Eventually.of_forall fun y => by ring)
  · have e1 : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * (a * ψ y) : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2)) =
        (a : ℂ) * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * ψ y : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2)) := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext y; push_cast; ring
    have e2 : ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * (a * ψ y) =
        a * ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * ψ y := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext y; ring
    rw [e1, e2, norm_mul, norm_real, Real.norm_of_nonneg ha]
    calc a * _ ≤ a * ((1 + airyChi p) * ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * ψ y) := by
          gcongr; exact hb ζ hζ
      _ = _ := by ring

theorem integrableOn_mul_bdd_slit {p : ℝ} {ψ : ℝ → ℝ}
    (hi : IntegrableOn (fun y => y ^ (2 * p - 1) * ψ y) (Ioi 0)) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    IntegrableOn (fun y : ℝ => ((y ^ (2 * p - 1) * ψ y : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2))) (Ioi 0) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hζ
  refine (hi.integrable.norm.const_mul (‖ζ‖ / c₀)).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.integrable.aestronglyMeasurable).mul
      ((ContinuousOn.div continuousOn_const (by fun_prop) fun y _ =>
        add_sq_ne_zero_of_slit hζ y).aestronglyMeasurable measurableSet_Ioi)
  · rw [norm_mul, norm_real, norm_div, mul_comm]
    gcongr
    exact hlow y

theorem TermGood.add {p : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : TermGood p ψ₁) (h₂ : TermGood p ψ₂) :
    TermGood p (fun y => ψ₁ y + ψ₂ y) := by
  obtain ⟨a0, ai, ab⟩ := h₁
  obtain ⟨b0, bi, bb⟩ := h₂
  refine ⟨fun y hy => add_nonneg (a0 y hy) (b0 y hy), ?_, fun ζ hζ => ?_⟩
  · exact (ai.integrable.add bi.integrable).congr (Eventually.of_forall fun y => by simp; ring)
  · have e1 : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * (ψ₁ y + ψ₂ y) : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2)) =
        (∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * ψ₁ y : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2))) +
        ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * ψ₂ y : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2)) := by
      rw [← integral_add (integrableOn_mul_bdd_slit ai hζ).integrable
        (integrableOn_mul_bdd_slit bi hζ).integrable]
      congr 1; ext y; push_cast; ring
    have e2 : ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * (ψ₁ y + ψ₂ y) =
        (∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * ψ₁ y) + ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * ψ₂ y := by
      rw [← integral_add ai.integrable bi.integrable]; congr 1; ext y; ring
    rw [e1, e2]
    refine (norm_add_le _ _).trans ?_
    have := ab ζ hζ; have := bb ζ hζ
    linarith

theorem TermGood.congr {p : ℝ} {ψ φ : ℝ → ℝ} (h : TermGood p ψ) (he : EqOn ψ φ (Ioi 0)) :
    TermGood p φ := by
  obtain ⟨h0, hi, hb⟩ := h
  have e1 : EqOn (fun y => y ^ (2 * p - 1) * ψ y) (fun y => y ^ (2 * p - 1) * φ y) (Ioi 0) :=
    fun y hy => by simp only [he hy]
  refine ⟨fun y hy => he hy ▸ h0 y hy, hi.congr_fun e1 measurableSet_Ioi, fun ζ hζ => ?_⟩
  have e2 : EqOn (fun y : ℝ => ((y ^ (2 * p - 1) * ψ y : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2)))
      (fun y : ℝ => ((y ^ (2 * p - 1) * φ y : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2))) (Ioi 0) :=
    fun y hy => by simp only [he hy]
  rw [← setIntegral_congr_fun measurableSet_Ioi e1, ← setIntegral_congr_fun measurableSet_Ioi e2]
  exact hb ζ hζ

/-- **Mixtures of good weights are good.** -/
theorem TermGood.mix {p : ℝ} {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {κ : X → ℝ} {Ψ : X → ℝ → ℝ} (hκ : ∀ᵐ x ∂ν, 0 ≤ κ x) (hΨ : ∀ᵐ x ∂ν, TermGood p (Ψ x))
    (hint : Integrable (fun q : X × ℝ => κ q.1 * (q.2 ^ (2 * p - 1) * Ψ q.1 q.2))
      (ν.prod (volume.restrict (Ioi 0)))) :
    TermGood p (fun y => ∫ x, κ x * Ψ x y ∂ν) := by
  have hpt : ∀ y, y ^ (2 * p - 1) * ∫ x, κ x * Ψ x y ∂ν =
      ∫ x, κ x * (y ^ (2 * p - 1) * Ψ x y) ∂ν := fun y => by
    rw [← integral_const_mul]; congr 1; ext x; ring
  have hint1 : IntegrableOn (fun y => y ^ (2 * p - 1) * ∫ x, κ x * Ψ x y ∂ν) (Ioi 0) := by
    have := hint.integral_prod_right
    exact this.congr (Eventually.of_forall fun y => (hpt y).symm)
  refine ⟨fun y hy => integral_nonneg_of_ae (by
    filter_upwards [hκ, hΨ] with x h1 h2 using mul_nonneg h1 (h2.1 y hy)), hint1, fun ζ hζ => ?_⟩
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hζ
  set m : ℝ → ℂ := fun y => ζ / (ζ + (y : ℂ) ^ 2) with hm
  have hmc : Continuous m := by
    simp only [hm]
    exact Continuous.div continuous_const (by fun_prop) fun y => add_sq_ne_zero_of_slit hζ y
  have hmb : ∀ y, ‖m y‖ ≤ ‖ζ‖ / c₀ := fun y => by
    simp only [hm]; rw [norm_div]; gcongr; exact hlow y
  set F : X → ℝ → ℂ := fun x y => ((κ x * (y ^ (2 * p - 1) * Ψ x y) : ℝ) : ℂ) * m y with hF
  have hFint : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Ioi 0))) := by
    refine (hint.norm.const_mul (‖ζ‖ / c₀)).mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable).mul
        (hmc.measurable.comp measurable_snd).aestronglyMeasurable
    · simp only [Function.uncurry_def, hF, norm_mul, norm_real]
      rw [mul_comm]; gcongr; exact hmb q.2
  have hswap : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * ∫ x, κ x * Ψ x y ∂ν : ℝ) : ℂ) * m y =
      ∫ x, (κ x : ℂ) * (∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Ψ x y : ℝ) : ℂ) * m y) ∂ν := by
    have h1 : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * ∫ x, κ x * Ψ x y ∂ν : ℝ) : ℂ) * m y =
        ∫ y in Ioi (0 : ℝ), ∫ x, F x y ∂ν := by
      congr 1; ext y
      simp only [hF]
      rw [MeasureTheory.integral_mul_const, integral_complex_ofReal, hpt]
    rw [h1, ← integral_integral_swap hFint]
    congr 1; ext x
    simp only [hF]
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext y; push_cast; ring
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * ∫ x, κ x * Ψ x y ∂ν =
      ∫ x, κ x * (∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * Ψ x y) ∂ν := by
    have h1 : ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * ∫ x, κ x * Ψ x y ∂ν =
        ∫ y in Ioi (0 : ℝ), ∫ x, κ x * (y ^ (2 * p - 1) * Ψ x y) ∂ν := by
      congr 1; ext y; exact hpt y
    rw [h1, ← integral_integral_swap hint]
    congr 1; ext x
    rw [← MeasureTheory.integral_const_mul]
  have hbx : ∀ᵐ x ∂ν, ‖(κ x : ℂ) * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Ψ x y : ℝ) : ℂ) * m y‖ ≤
      (1 + airyChi p) * (κ x * ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * Ψ x y) := by
    filter_upwards [hκ, hΨ] with x h1 h2
    rw [norm_mul, norm_real, Real.norm_of_nonneg h1]
    calc κ x * _ ≤ κ x * ((1 + airyChi p) * ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * Ψ x y) := by
          gcongr; exact h2.2.2 ζ hζ
      _ = _ := by ring
  have hRint : Integrable (fun x => (1 + airyChi p) * (κ x * ∫ y in Ioi (0 : ℝ),
      y ^ (2 * p - 1) * Ψ x y)) ν := by
    have := hint.integral_prod_left
    refine (this.const_mul (1 + airyChi p)).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [MeasureTheory.integral_const_mul]
  rw [hswap, hval]
  refine (norm_integral_le_of_norm_le hRint hbx).trans (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul]

end Azurite.DLMF
