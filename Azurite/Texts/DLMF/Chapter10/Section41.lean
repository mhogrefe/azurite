/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19
public import Azurite.Texts.DLMF.Chapter10.Section38

@[expose] public section

/-!
# DLMF §10.41(i): asymptotic forms of `I_ν(z)`, `K_ν(z)` for large order

10.41.1, 10.41.2 combine 10.19.1, 10.19.2 with 10.27.6, 10.27.8 at `σz`, `σ = ±i` (`ModRot`, §10.38).
-/

open Complex Filter Topology Asymptotics
open scoped Real

namespace Azurite.DLMF

/-- `(c·σz)^s = e^{½σsπ}(cz)^s` for the rotation `σ = ±i` of `ModRot` and `c > 0`. -/
theorem exists_modRot_cpow {z : ℂ} (hz : z ≠ 0) : ∃ σ, ModRot σ z ∧ (σ = I ∨ σ = -I) ∧
    ∀ (c : ℝ) (s : ℂ), 0 < c → ((c : ℂ) * (σ * z)) ^ s = cexp (σ * s * π / 2) * ((c : ℂ) * z) ^ s := by
  have hlog : ∀ (σ L : ℂ), σ ≠ 0 → log (σ * z) = log z + L → ∀ (c : ℝ) (s : ℂ), 0 < c →
      ((c : ℂ) * (σ * z)) ^ s = cexp (L * s) * ((c : ℂ) * z) ^ s := fun σ L hσ h c s hc => by
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hc0 (mul_ne_zero hσ hz)), cpow_def_of_ne_zero (mul_ne_zero hc0 hz),
      Complex.log_ofReal_mul hc (mul_ne_zero hσ hz), Complex.log_ofReal_mul hc hz, h, ← Complex.exp_add]
    congr 1; ring
  rcases le_or_gt (arg z) (π / 2) with h | h
  · refine ⟨I, ⟨I_sq, ?_, fun μ => ?_, fun μ => ?_⟩, Or.inl rfl, fun c s hc => ?_⟩
    · rw [show I * π / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I]
    · rw [(dlmf_10_27_6 μ hz).1 h, show I * μ * π / 2 = μ * π * I / 2 by ring]
    · rw [(dlmf_10_27_8 μ hz).1 h, show I * μ * π / 2 = μ * π * I / 2 by ring, hankelH1]; ring
    · rw [hlog I _ I_ne_zero (log_I_mul_of_arg hz h) c s hc]; congr 2; ring
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    refine ⟨-I, ⟨by rw [neg_sq, I_sq], ?_, fun μ => ?_, fun μ => ?_⟩, Or.inr rfl, fun c s hc => ?_⟩
    · rw [show -I * π / 2 = -(π / 2 * I) by ring, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
    · rw [(dlmf_10_27_6 μ hz).2 h', show -(-I * μ * π / 2) = μ * π * I / 2 by ring]
    · rw [(dlmf_10_27_8 μ hz).2 h', show -I * μ * π / 2 = -(μ * π * I / 2) by ring, hankelH2]; ring
    · rw [hlog (-I) (-(π / 2 * I)) (neg_ne_zero.2 I_ne_zero) (by rw [log_neg_I_mul_of_arg hz h']; ring) c s hc]
      congr 2; ring

theorem order_arg_eq (z : ℂ) (ν : ℝ) :
    (Real.exp 1 : ℂ) * z / (2 * ν) = ((Real.exp 1 / (2 * ν) : ℝ) : ℂ) * z := by
  push_cast; field_simp

/-- **DLMF 10.41.1**: `I_ν(z) ∼ (2πν)^{−½}(ez/(2ν))^ν` as `ν → ∞` through positive reals, `z ≠ 0` fixed. -/
theorem dlmf_10_41_1 {z : ℂ} (hz : z ≠ 0) : (fun ν : ℝ => besselI ν z) ~[atTop]
    fun ν => (1 / Real.sqrt (2 * π * ν) : ℂ) * ((Real.exp 1 : ℂ) * z / (2 * ν)) ^ (ν : ℂ) := by
  obtain ⟨σ, h, _, hp⟩ := exists_modRot_cpow hz
  have h1 := (IsEquivalent.refl (u := fun ν : ℝ => cexp (-(σ * ν * π / 2))) (l := atTop)).mul
    (dlmf_10_19_1 (mul_ne_zero h.ne hz))
  refine (h1.congr_left (Eventually.of_forall fun ν => ?_)).congr_right ?_
  · simp only [Pi.mul_apply]; rw [← h.hI]
  · filter_upwards [eventually_gt_atTop 0] with ν hν
    have hc : 0 < Real.exp 1 / (2 * ν) := by positivity
    simp only [Pi.mul_apply]
    rw [order_arg_eq _ ν, order_arg_eq _ ν, hp _ _ hc]
    have e : cexp (-(σ * ν * π / 2)) * cexp (σ * ν * π / 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination ((1 / Real.sqrt (2 * π * ν) : ℂ) * (((Real.exp 1 / (2 * ν) : ℝ) : ℂ) * z) ^ (ν : ℂ)) * e

/-- **DLMF 10.41.2**: `K_ν(z) ∼ (π/(2ν))^{½}(ez/(2ν))^{−ν}` as `ν → ∞` through positive reals, `z ≠ 0` fixed. -/
theorem dlmf_10_41_2 {z : ℂ} (hz : z ≠ 0) : (fun ν : ℝ => besselK ν z) ~[atTop]
    fun ν => (Real.sqrt (π / (2 * ν)) : ℂ) * ((Real.exp 1 : ℂ) * z / (2 * ν)) ^ (-(ν : ℂ)) := by
  obtain ⟨σ, h, hσ, hp⟩ := exists_modRot_cpow hz
  have hπ := Real.pi_pos
  obtain ⟨_, e1, e2⟩ := dlmf_10_19_2 (mul_ne_zero h.ne hz)
  -- `−σ(J + σY) ∼ R_ν(σz)`
  have hH : (fun ν : ℝ => -σ * (besselJ ν (σ * z) + σ * besselY ν (σ * z))) ~[atTop] besselYLargeOrder (σ * z) := by
    rcases hσ with rfl | rfl
    · exact e1
    · refine e2.congr_left (Eventually.of_forall fun ν => ?_)
      simp only [hankelH2]; ring
  have h1 := (IsEquivalent.refl (u := fun ν : ℝ => -(π / 2 : ℂ) * cexp (σ * ν * π / 2)) (l := atTop)).mul hH
  refine (h1.congr_left (Eventually.of_forall fun ν => ?_)).congr_right ?_
  · simp only [Pi.mul_apply]; rw [h.hK]; ring
  · filter_upwards [eventually_gt_atTop 0] with ν hν
    have hc : 0 < Real.exp 1 / (2 * ν) := by positivity
    simp only [Pi.mul_apply]
    rw [besselYLargeOrder, order_arg_eq _ ν, order_arg_eq _ ν, hp _ _ hc]
    have e : cexp (σ * ν * π / 2) * cexp (σ * -(ν : ℂ) * π / 2) = 1 := by
      rw [← Complex.exp_add, show σ * ν * π / 2 + σ * -(ν : ℂ) * π / 2 = 0 by ring, Complex.exp_zero]
    have hs : (π / 2 : ℂ) * (Real.sqrt (2 / (π * ν)) : ℂ) = (Real.sqrt (π / (2 * ν)) : ℂ) := by
      have : π / 2 * Real.sqrt (2 / (π * ν)) = Real.sqrt (π / (2 * ν)) := by
        rw [show π / (2 * ν) = (π / 2) ^ 2 * (2 / (π * ν)) by field_simp, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
      exact_mod_cast this
    rw [← hs]
    linear_combination ((π / 2 : ℂ) * (Real.sqrt (2 / (π * ν)) : ℂ) *
      (((Real.exp 1 / (2 * ν) : ℝ) : ℂ) * z) ^ (-(ν : ℂ))) * e

end Azurite.DLMF
