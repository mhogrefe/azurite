/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section14
public import Azurite.Texts.DLMF.Chapter5.Section17Log
public import Azurite.Texts.DLMF.Chapter5.Section4

@[expose] public section

/-!
# DLMF §12.14(iv): the connection formula for `W(a, x)`

* `pcfφ₂` is `φ₂ = ph Γ(½ + ia)` (12.14.7), the continuous branch with `φ₂(0) = 0` (`dlmf_12_14_7`), and `pcfk` is `k` (12.14.5).
* `pcfZW a z = √2e^{¼πa}e^{iρ}U(ia, ze^{−πi/4})`, `ρ = ⅛π + ½φ₂` (12.14.6), equals `k^{−½}W(a, z) + ik^{½}W(a, −z)` (`pcfZW_eq`). This contains 12.14.4 and 12.14.4_5.
  The values at `0` have equal squares by the reflection and duplication formulas of `Γ`; the sign follows by continuity in `a`.
-/

open Complex Set Filter Topology
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `φ₂`, `k` -/

theorem half_add_mem (a : ℝ) : (1 / 2 + I * a : ℂ) ∈ slitPlane := Or.inl (by
  rw [show (1 / 2 + I * a : ℂ) = ((1 / 2 : ℝ) : ℂ) + (a : ℂ) * I by push_cast; ring]; simp)

/-- **DLMF 12.14.7**: `φ₂ = ph Γ(½ + ia)`. -/
noncomputable def pcfφ₂ (a : ℝ) : ℝ := (lnGamma (1 / 2 + I * a)).im

theorem continuous_pcfφ₂ : Continuous pcfφ₂ := by
  have h : Continuous fun a : ℝ => lnGamma (1 / 2 + I * a) := continuous_iff_continuousAt.2 fun a =>
    ContinuousAt.comp (f := fun a : ℝ => (1 / 2 + I * a : ℂ)) (g := lnGamma) (differentiableAt_lnGamma (half_add_mem a)).continuousAt (by fun_prop)
  exact continuous_im.comp h

theorem Gamma_half_polar (a : ℝ) : Gamma (1 / 2 + I * a) = (‖Gamma (1 / 2 + I * a)‖ : ℝ) * cexp (pcfφ₂ a * I) ∧ 0 < ‖Gamma (1 / 2 + I * a)‖ := by
  have h := exp_lnGamma (half_add_mem a)
  have h0 : Gamma (1 / 2 + I * a) ≠ 0 := by rw [← h]; exact exp_ne_zero _
  refine ⟨?_, norm_pos_iff.2 h0⟩
  rw [← h, Complex.norm_exp, ofReal_exp, ← Complex.exp_add]
  congr 1
  exact (re_add_im _).symm

/-- **DLMF 12.14.7**: "the branch of ph being zero when `a = 0` and defined by continuity elsewhere"; `φ₂` is the only such function. -/
theorem dlmf_12_14_7 : (Continuous pcfφ₂ ∧ pcfφ₂ 0 = 0 ∧ ∀ a : ℝ, Gamma (1 / 2 + I * a) = (‖Gamma (1 / 2 + I * a)‖ : ℝ) * cexp (pcfφ₂ a * I)) ∧
    ∀ φ : ℝ → ℝ, Continuous φ → φ 0 = 0 → (∀ a : ℝ, Gamma (1 / 2 + I * a) = (‖Gamma (1 / 2 + I * a)‖ : ℝ) * cexp (φ a * I)) → φ = pcfφ₂ := by
  have h0 : pcfφ₂ 0 = 0 := by
    have := lnGamma_ofReal (x := 1 / 2) (by norm_num)
    rw [pcfφ₂, show (1 / 2 + I * ((0 : ℝ) : ℂ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, this, ofReal_im]
  refine ⟨⟨continuous_pcfφ₂, h0, fun a => (Gamma_half_polar a).1⟩, fun φ hφ hφ0 h => funext fun a => ?_⟩
  -- the difference is a continuous function with values in `2πℤ`
  have hint (a : ℝ) : ∃ n : ℤ, φ a - pcfφ₂ a = n * (2 * π) := by
    obtain ⟨h1, h2⟩ := Gamma_half_polar a
    have h3 := mul_left_cancel₀ (ofReal_ne_zero.2 h2.ne') ((h a).symm.trans h1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨n, ?_⟩
    have h4 : ((φ a - pcfφ₂ a : ℝ) : ℂ) * I = ((n * (2 * π) : ℝ) : ℂ) * I := by push_cast; linear_combination hn
    exact_mod_cast mul_right_cancel₀ I_ne_zero h4
  set d : ℝ → ℝ := fun a => (φ a - pcfφ₂ a) / (2 * π) with hd
  have hdc : Continuous d := (hφ.sub continuous_pcfφ₂).div_const _
  have hdi (a : ℝ) : ∃ n : ℤ, d a = n := by
    obtain ⟨n, hn⟩ := hint a; exact ⟨n, by simp only [hd]; rw [hn]; field_simp⟩
  have hd0 : d 0 = 0 := by simp only [hd]; rw [hφ0, h0]; simp
  have hda : d a = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := hdi a
    have hn0 : n ≠ 0 := fun h => hne (by rw [hn, h]; simp)
    have hmem : ∃ y ∈ uIcc (d 0) (d a), ∀ m : ℤ, y ≠ m := by
      rw [hd0, hn]
      rcases lt_or_gt_of_ne hn0 with h | h
      · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        refine ⟨-(1 / 2), mem_uIcc.2 (Or.inr ⟨by linarith, by norm_num⟩), fun m hm => ?_⟩
        have : (2 * m : ℝ) = -1 := by linarith
        have : 2 * m = -1 := by exact_mod_cast this
        omega
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        refine ⟨1 / 2, mem_uIcc.2 (Or.inl ⟨by norm_num, by linarith⟩), fun m hm => ?_⟩
        have : (2 * m : ℝ) = 1 := by linarith
        have : 2 * m = 1 := by exact_mod_cast this
        omega
    obtain ⟨y, hy, hym⟩ := hmem
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := a) hdc.continuousOn hy
    obtain ⟨m, hm⟩ := hdi x
    exact hym m (by rw [← hx, hm])
  simp only [hd] at hda
  have := (div_eq_zero_iff.1 hda).resolve_right (by positivity)
  linarith

/-- **DLMF 12.14.5**: `k = (1 + e^{2πa})^{½} − e^{πa}`. -/
noncomputable def pcfk (a : ℝ) : ℝ := √(1 + Real.exp (2 * π * a)) - Real.exp (π * a)

theorem dlmf_12_14_5 (a : ℝ) : 0 < pcfk a ∧ 1 / pcfk a = √(1 + Real.exp (2 * π * a)) + Real.exp (π * a) := by
  have he : Real.exp (2 * π * a) = Real.exp (π * a) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hs := Real.sq_sqrt (show 0 ≤ 1 + Real.exp (2 * π * a) by positivity)
  have hlt : Real.exp (π * a) < √(1 + Real.exp (2 * π * a)) := Real.lt_sqrt_of_sq_lt (by rw [he]; linarith)
  have hk : 0 < pcfk a := by rw [pcfk]; linarith
  refine ⟨hk, ?_⟩
  rw [div_eq_iff hk.ne', pcfk]
  linear_combination -he - hs

theorem pcfk_facts (a : ℝ) : (pcfk a)⁻¹ - pcfk a = 2 * Real.exp (π * a) ∧ (pcfk a)⁻¹ + pcfk a = 2 * √(1 + Real.exp (2 * π * a)) ∧ √(pcfk a)⁻¹ * √(pcfk a) = 1 := by
  obtain ⟨h0, h1⟩ := dlmf_12_14_5 a
  rw [one_div] at h1
  refine ⟨by rw [h1, pcfk]; ring, by rw [h1, pcfk]; ring, ?_⟩
  rw [← Real.sqrt_mul (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne', Real.sqrt_one]

theorem continuous_pcfk : Continuous pcfk := by unfold pcfk; fun_prop

/-! ### The values at `0` -/

/-- `√2e^{¼πa}e^{i(⅛π+½φ₂)}`. -/
noncomputable def pcfZc (a : ℝ) : ℂ := √2 * (Real.exp (π * a / 4) : ℝ) * cexp ((π / 8 + 1 / 2 * pcfφ₂ a) * I)
/-- `√2e^{¼πa}e^{iρ}U(ia, ze^{−πi/4})`. -/
noncomputable def pcfZW (a : ℝ) (z : ℂ) : ℂ := pcfZc a * pcfU (I * a) (pcwω * z)
noncomputable def pcfZWD (a : ℝ) (z : ℂ) : ℂ := pcfZc a * (pcwω * pcfUD (I * a) (pcwω * z))

theorem isPCW_pcfZW (a : ℝ) : IsPCW a (pcfZW a) (pcfZWD a) := (isPCFOn_pcfU (I * a)).toW pcwω_pow_four (by rw [pcwω_facts.2.1]; linear_combination (-(a : ℂ)) * I_sq) _

/-- The `Γ`-function identities. -/
theorem quarter_gammas (a : ℝ) : Gamma (1 / 4 + 1 / 2 * I * a) * Gamma (3 / 4 + 1 / 2 * I * a) * 2 ^ (I * a : ℂ) = √2 * √π * Gamma (1 / 2 + I * a) ∧
    Gamma (1 / 4 + 1 / 2 * I * a) * conj (Gamma (3 / 4 + 1 / 2 * I * a)) * Complex.sin (π / 4 + π * a / 2 * I) = π ∧ ‖(2 : ℂ) ^ (I * a : ℂ)‖ = 1 ∧
    ‖Gamma (1 / 2 + I * a)‖ ^ 2 * Real.cosh (π * a) = π := by
  have h2 : (2 : ℂ) ^ (I * a : ℂ) ≠ 0 := fun h => two_ne_zero ((cpow_eq_zero_iff _ _).1 h).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Complex.Gamma_mul_Gamma_add_half (1 / 4 + 1 / 2 * I * a)
    rw [show (1 / 4 + 1 / 2 * I * a + 1 / 2 : ℂ) = 3 / 4 + 1 / 2 * I * a by ring, show (2 * (1 / 4 + 1 / 2 * I * a) : ℂ) = 1 / 2 + I * a by ring, show (1 - (1 / 2 + I * a) : ℂ) = 1 / 2 - I * a by ring,
      cpow_sub _ _ two_ne_zero, show (2 : ℂ) ^ (1 / 2 : ℂ) = (√2 : ℝ) by simpa using two_cpow_half_int 1] at h
    rw [h]; field_simp
  · have h := Complex.Gamma_mul_Gamma_one_sub (1 / 4 + 1 / 2 * I * a)
    have hc : conj (Gamma (3 / 4 + 1 / 2 * I * a)) = Gamma (1 - (1 / 4 + 1 / 2 * I * a)) := by
      rw [← Complex.Gamma_conj]; congr 1
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_I, conj_ofReal]; ring
    have hs : (π : ℂ) * (1 / 4 + 1 / 2 * I * a) = π / 4 + π * a / 2 * I := by ring
    rw [hc, h, hs]
    have hs0 : Complex.sin (π / 4 + π * a / 2 * I) ≠ 0 := fun h0 => by
      rw [hs, h0, div_zero] at h
      have h1 := (Gamma_quarter_ne a).1
      have h2 : Gamma (1 - (1 / 4 + 1 / 2 * I * a)) ≠ 0 := by rw [← hc]; exact (map_ne_zero _).2 (Gamma_quarter_ne a).2
      exact mul_ne_zero h1 h2 h
    exact div_mul_cancel₀ _ hs0
  · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos two_pos, show (I * a : ℂ).re = 0 by simp, Real.rpow_zero]
  · have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + I * a)
    have hc : Gamma (1 - (1 / 2 + I * a)) = conj (Gamma (1 / 2 + I * a)) := by
      rw [← Complex.Gamma_conj]; congr 1
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_I, conj_ofReal]; ring
    have hs : Complex.sin (π * (1 / 2 + I * a)) = (Real.cosh (π * a) : ℝ) := by
      rw [show (π : ℂ) * (1 / 2 + I * a) = π * a * I + π / 2 by ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I]; push_cast; rfl
    rw [hc, mul_conj, hs, normSq_eq_norm_sq] at h
    have hch := Real.cosh_pos (π * a)
    have h' : ‖Gamma (1 / 2 + I * a)‖ ^ 2 = π / Real.cosh (π * a) := by exact_mod_cast h
    rw [h']; field_simp

theorem pcfZc_sq (a : ℝ) : pcfZc a ^ 2 * (‖Gamma (1 / 2 + I * a)‖ : ℝ) = 2 * (Real.exp (π * a / 2) : ℝ) * (I * pcwω) * Gamma (1 / 2 + I * a) := by
  obtain ⟨h1, h2⟩ := Gamma_half_polar a
  have hs := sqrt_two_sq_c
  have e1 : ((Real.exp (π * a / 4) : ℝ) : ℂ) ^ 2 = (Real.exp (π * a / 2) : ℝ) := by rw [← ofReal_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have e2 : cexp ((π / 8 + 1 / 2 * pcfφ₂ a) * I) ^ 2 = I * pcwω * cexp (pcfφ₂ a * I) := by
    rw [← pcwω_facts.2.2.2.1, ← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  nth_rw 2 [h1]
  rw [pcfZc, mul_pow, mul_pow, e1, e2, hs]; ring

theorem pcfU_ia_zero (a : ℝ) : pcfU (I * a) 0 * ((2 : ℂ) ^ (1 / 2 * (I * a) : ℂ) * (2 : ℂ) ^ (1 / 4 : ℂ) * Gamma (3 / 4 + 1 / 2 * I * a)) = √π ∧
    pcfUD (I * a) 0 * ((2 : ℂ) ^ (1 / 2 * (I * a) : ℂ) * Gamma (1 / 4 + 1 / 2 * I * a)) = -(√π * (2 : ℂ) ^ (1 / 4 : ℂ)) := by
  obtain ⟨h1, h2⟩ := Gamma_quarter_ne a
  have hp (x : ℂ) : (2 : ℂ) ^ x ≠ 0 := fun h => two_ne_zero ((cpow_eq_zero_iff _ _).1 h).1
  obtain ⟨⟨v1, v2⟩, -⟩ := pcf_values (I * a)
  rw [v1, v2, pcfU0, pcfU1, show (3 / 4 + I * a / 2 : ℂ) = 3 / 4 + 1 / 2 * I * a by ring, show (1 / 4 + I * a / 2 : ℂ) = 1 / 4 + 1 / 2 * I * a by ring, show (I * a / 2 + 1 / 4 : ℂ) = 1 / 2 * (I * a) + 1 / 4 by ring,
    show (I * a / 2 - 1 / 4 : ℂ) = 1 / 2 * (I * a) - 1 / 4 by ring, cpow_add _ _ two_ne_zero, cpow_sub _ _ two_ne_zero]
  have p1 := hp (1 / 2 * (I * a))
  have p2 := hp (1 / 4)
  generalize Gamma (3 / 4 + 1 / 2 * I * a) = B at h2 ⊢
  generalize Gamma (1 / 4 + 1 / 2 * I * a) = A at h1 ⊢
  constructor <;> field_simp

/-- `(k^{−½} + ik^{½})W(a, 0)`. -/
noncomputable def pcfkp (a : ℝ) : ℂ := (√(pcfk a)⁻¹ : ℝ) + I * (√(pcfk a) : ℝ)

theorem pcfkp_sq (a : ℝ) : pcfkp a ^ 2 = 2 * (Real.exp (π * a) : ℝ) + 2 * I ∧ pcfkp a * ((√(pcfk a)⁻¹ : ℝ) - I * (√(pcfk a) : ℝ)) = 2 * (√(1 + Real.exp (2 * π * a)) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := pcfk_facts a
  have h0 := (dlmf_12_14_5 a).1
  have s1 : ((√(pcfk a)⁻¹ : ℝ) : ℂ) ^ 2 = ((pcfk a)⁻¹ : ℝ) := by rw [← ofReal_pow, Real.sq_sqrt (inv_nonneg.2 h0.le)]
  have s2 : ((√(pcfk a) : ℝ) : ℂ) ^ 2 = (pcfk a : ℝ) := by rw [← ofReal_pow, Real.sq_sqrt h0.le]
  have h1c : (((pcfk a)⁻¹ : ℝ) : ℂ) - (pcfk a : ℝ) = 2 * (Real.exp (π * a) : ℝ) := by exact_mod_cast h1
  have h2c : (((pcfk a)⁻¹ : ℝ) : ℂ) + (pcfk a : ℝ) = 2 * (√(1 + Real.exp (2 * π * a)) : ℝ) := by exact_mod_cast h2
  have h3c : ((√(pcfk a)⁻¹ : ℝ) : ℂ) * (√(pcfk a) : ℝ) = 1 := by exact_mod_cast h3
  rw [pcfkp]
  constructor
  · linear_combination s1 + I ^ 2 * s2 + (pcfk a : ℂ) * I_sq + h1c + 2 * I * h3c
  · linear_combination s1 - I ^ 2 * s2 - (pcfk a : ℂ) * I_sq + h2c

/-- `W(a, 0)²|Γ(¾ + ½ia)|² = ½√π|Γ(½ + ia)|`. -/
theorem pcfW0_sq (a : ℝ) : pcfW0 a ^ 2 * ‖Gamma (3 / 4 + 1 / 2 * I * a)‖ ^ 2 = 1 / 2 * √π * ‖Gamma (1 / 2 + I * a)‖ := by
  obtain ⟨g1, -, g3, -⟩ := quarter_gammas a
  have hB := norm_pos_iff.2 (Gamma_quarter_ne a).2
  have h := congrArg norm g1
  rw [norm_mul, norm_mul, g3, mul_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have h2 : ((2 : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * √2 = 1 / 2 := by
    rw [← Real.rpow_mul_natCast two_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; norm_num [Real.rpow_neg_one]
  have h3 : (‖Gamma (1 / 4 + 1 / 2 * I * a) / Gamma (3 / 4 + 1 / 2 * I * a)‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖Gamma (1 / 4 + 1 / 2 * I * a)‖ / ‖Gamma (3 / 4 + 1 / 2 * I * a)‖ := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _), norm_div]; norm_num
  rw [pcfW0, mul_pow, h3]
  generalize ‖Gamma (3 / 4 + 1 / 2 * I * a)‖ = B at *
  generalize ‖Gamma (1 / 4 + 1 / 2 * I * a)‖ = A at *
  generalize (2 : ℝ) ^ (-(3 / 4) : ℝ) = c at *
  have e : c ^ 2 * (A / B) * B ^ 2 = c ^ 2 * (A * B) := by field_simp
  rw [e, h]
  linear_combination (√π * ‖Gamma (1 / 2 + I * a)‖) * h2

/-- `e^{±½πa}` and the trigonometric values. -/
theorem quarter_exps (a : ℝ) : ∃ P N : ℝ, 0 < P ∧ P * N = 1 ∧ Real.exp (π * a / 2) = P ∧ Real.exp (π * a) = P ^ 2 ∧ Real.exp (2 * π * a) = P ^ 4 ∧ Real.cosh (π * a) = (P ^ 2 + N ^ 2) / 2 ∧
    Complex.sin (π / 4 + π * a / 2 * I) = pcwω * (N + I * P) / 2 := by
  refine ⟨Real.exp (π * a / 2), Real.exp (-(π * a / 2)), Real.exp_pos _, by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero], rfl, ?_, ?_, ?_, ?_⟩
  · rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · rw [Real.cosh_eq, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 3 <;> push_cast <;> ring
  · have e1 : cexp (-(π / 4 + π * a / 2 * I) * I) = pcwω * (Real.exp (π * a / 2) : ℝ) := by
      rw [pcwω, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; linear_combination (-(π * a / 2 : ℂ)) * I_sq
    have e2 : cexp ((π / 4 + π * a / 2 * I) * I) = I * pcwω * (Real.exp (-(π * a / 2)) : ℝ) := by
      rw [← pcwω_facts.2.2.2.1, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; linear_combination (π * a / 2 : ℂ) * I_sq
    rw [Complex.sin, e1, e2]
    linear_combination (-(pcwω * (Real.exp (-(π * a / 2)) : ℝ) / 2)) * I_sq

theorem pcfZW_zero_sq (a : ℝ) : pcfZW a 0 ^ 2 = (pcfkp a * pcfW0 a) ^ 2 := by
  obtain ⟨g1, g2, -, g4⟩ := quarter_gammas a
  obtain ⟨n1, n2⟩ := Gamma_quarter_ne a
  obtain ⟨-, hM⟩ := Gamma_half_polar a
  have hz := pcfZc_sq a
  have hU := (pcfU_ia_zero a).1
  have hk := (pcfkp_sq a).1
  have hW := pcfW0_sq a
  obtain ⟨P, N, hP, hPN, p1, p2, -, p4, p5⟩ := quarter_exps a
  have hω0 := pcwω_facts.1
  have hp (x : ℂ) : (2 : ℂ) ^ x ≠ 0 := fun h => two_ne_zero ((cpow_eq_zero_iff _ _).1 h).1
  have a1 : (2 : ℂ) ^ (I * a : ℂ) = ((2 : ℂ) ^ (1 / 2 * (I * a) : ℂ)) ^ 2 := by rw [← cpow_nat_mul]; congr 1; push_cast; ring
  have a2 : ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ 2 = (√2 : ℝ) := by rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 4) = 1 / 2 by push_cast; ring]; simpa using two_cpow_half_int 1
  have hα := hp (1 / 2 * (I * a))
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hpp : ((√π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hWc : (pcfW0 a : ℂ) ^ 2 * (Gamma (3 / 4 + 1 / 2 * I * a) * conj (Gamma (3 / 4 + 1 / 2 * I * a))) = 1 / 2 * (√π : ℝ) * (‖Gamma (1 / 2 + I * a)‖ : ℝ) := by
    have := congrArg Complex.ofReal hW
    rw [mul_conj, normSq_eq_norm_sq]; push_cast at this ⊢; exact this
  have g4c : ((‖Gamma (1 / 2 + I * a)‖ : ℝ) : ℂ) ^ 2 * ((P ^ 2 + N ^ 2) / 2) = π := by rw [p4] at g4; exact_mod_cast g4
  have hPNc : (P : ℂ) * N = 1 := by exact_mod_cast hPN
  have hB0 : conj (Gamma (3 / 4 + 1 / 2 * I * a)) ≠ 0 := (map_ne_zero _).2 n2
  have hMc : ((‖Gamma (1 / 2 + I * a)‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  rw [p1] at hz
  rw [p2] at hk
  rw [p5] at g2
  rw [a1] at g1
  rw [mul_pow, hk, pcfZW, mul_zero, mul_pow]
  push_cast at *
  generalize conj (Gamma (3 / 4 + 1 / 2 * I * a)) = B' at *
  generalize Gamma (3 / 4 + 1 / 2 * I * a) = B at *
  generalize Gamma (1 / 4 + 1 / 2 * I * a) = A at *
  generalize Gamma (1 / 2 + I * a) = G at *
  generalize ((‖G‖ : ℝ) : ℂ) = M at *
  generalize (2 : ℂ) ^ (1 / 2 * (I * a) : ℂ) = α at *
  generalize (2 : ℂ) ^ (1 / 4 : ℂ) = q at *
  generalize pcfU (I * a) 0 = U at *
  generalize pcfZc a = Z at *
  generalize (pcfW0 a : ℂ) = W at *
  generalize ((√π : ℝ) : ℂ) = p at *
  generalize ((√2 : ℝ) : ℂ) = s at *
  generalize pcwω = w at *
  have hN : (N : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one hPNc
  have hPc : (P : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hPNc
  -- `Z²U²MB = PIwAp`
  have s1 : Z ^ 2 * U ^ 2 * M * B = P * (I * w) * A * p := by
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hs0) n2) ?_
    have hU2 : U ^ 2 * (α ^ 2 * s * B ^ 2) = p ^ 2 := by rw [← a2, ← hU]; ring
    calc α ^ 2 * s * B * (Z ^ 2 * U ^ 2 * M * B) = (Z ^ 2 * M) * (U ^ 2 * (α ^ 2 * s * B ^ 2)) := by ring
      _ = 2 * P * (I * w) * p * (p * G) := by rw [hz, hU2]; ring
      _ = s * (P * (I * w) * p) * (s * p * G) := by rw [← hs]; ring
      _ = α ^ 2 * s * B * (P * (I * w) * A * p) := by rw [← g1]; ring
  have hden : w * (N + I * P) / 2 ≠ 0 := fun h => by
    rw [h, mul_zero] at g2; exact (ofReal_ne_zero.2 Real.pi_ne_zero) g2.symm
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hMc n2) hB0) ?_
  have s2 : (2 * (P : ℂ) ^ 2 + 2 * I) * W ^ 2 * (M * B * B') = (P ^ 2 + I) * p * M ^ 2 := by linear_combination (2 * (P : ℂ) ^ 2 + 2 * I) * M * hWc
  have s3 : Z ^ 2 * U ^ 2 * (M * B * B') = P * (I * w) * p * (A * B') := by linear_combination B' * s1
  rw [s2, s3]
  refine mul_right_cancel₀ (mul_ne_zero hden (show ((P : ℂ) ^ 2 + N ^ 2) / 2 ≠ 0 from fun h => by rw [h, mul_zero] at g4c; exact (ofReal_ne_zero.2 Real.pi_ne_zero) g4c.symm)) ?_
  calc P * (I * w) * p * (A * B') * (w * (N + I * P) / 2 * ((P ^ 2 + N ^ 2) / 2)) = P * (I * w) * p * ((P ^ 2 + N ^ 2) / 2) * (A * B' * (w * (N + I * P) / 2)) := by ring
    _ = P * (I * w) * p * ((P ^ 2 + N ^ 2) / 2) * π := by rw [g2]
    _ = (P ^ 2 + I) * (w * (N + I * P) / 2) * p * π := by
      linear_combination (p * π * w / 2) * ((-(P : ℂ) + I * N) * hPNc - (P : ℂ) * I_sq)
    _ = (P ^ 2 + I) * p * M ^ 2 * (w * (N + I * P) / 2 * ((P ^ 2 + N ^ 2) / 2)) := by rw [← g4c]; ring

theorem pcfUr_pos_zero : 0 < pcfUr 0 0 := by
  have h := congrArg re (dlmf_12_2_6 0)
  have e : (√π / ((2 : ℂ) ^ ((0 : ℂ) / 2 + 1 / 4) * Gamma (3 / 4 + 0 / 2)) : ℂ) = ((√π / (2 ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4)) : ℝ) : ℂ) := by
    push_cast; rw [← Complex.Gamma_ofReal, ofReal_cpow two_pos.le]; push_cast; norm_num
  rw [e, ofReal_re] at h
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  rw [pcfUr, ofReal_zero, h]; positivity

theorem pcfZW_zero (a : ℝ) : pcfZW a 0 = pcfkp a * pcfW0 a ∧ pcfZWD a 0 = ((√(pcfk a)⁻¹ : ℝ) - I * (√(pcfk a) : ℝ)) * pcfW1 a := by
  have hkp (a : ℝ) : 0 < (pcfkp a).re := by
    rw [pcfkp]; simp only [add_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, add_zero]
    exact Real.sqrt_pos.2 (inv_pos.2 (dlmf_12_14_5 a).1)
  have hkp0 (a : ℝ) : pcfkp a ≠ 0 := fun h => by have := hkp a; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hW0c (a : ℝ) : (pcfW0 a : ℂ) ≠ 0 := ofReal_ne_zero.2 (pcfW0_pos a).1.ne'
  have h1 : pcfZW a 0 = pcfkp a * pcfW0 a := by
    have hf : Continuous fun a : ℝ => pcfZW a 0 := by
      have c1 : Continuous pcfZc := by have := continuous_pcfφ₂; unfold pcfZc; fun_prop
      have c2 : Continuous fun a : ℝ => pcfU (I * a) 0 := (dlmf_12_2_i_entire 0 0 0).2.1.continuous.comp (by fun_prop : Continuous fun a : ℝ => (I * a : ℂ))
      exact (c1.mul c2).congr fun a => by rw [pcfZW, mul_zero]; rfl
    have hg : Continuous fun a : ℝ => pcfkp a * pcfW0 a := by
      have hk := continuous_pcfk
      have hki : Continuous fun a => (pcfk a)⁻¹ := hk.inv₀ fun a => (dlmf_12_14_5 a).1.ne'
      have c1 : Continuous pcfkp := by unfold pcfkp; fun_prop
      have cG (q : ℝ) (hq : 0 < q) : Continuous fun a : ℝ => Gamma (q + 1 / 2 * I * a) := continuous_iff_continuousAt.2 fun a =>
        ContinuousAt.comp (f := fun a : ℝ => (q + 1 / 2 * I * a : ℂ)) (g := Gamma) (differentiableAt_Gamma _ fun m h => by
          have h1 := congrArg re h
          rw [show (q + 1 / 2 * I * a : ℂ) = (q : ℂ) + ((1 / 2 * a : ℝ) : ℂ) * I by push_cast; ring] at h1
          simp at h1
          have : (0 : ℝ) ≤ m := m.cast_nonneg
          linarith).continuousAt (by fun_prop)
      have g1 := cG (1 / 4) (by norm_num)
      have g3 := cG (3 / 4) (by norm_num)
      have c2 : Continuous pcfW0 := by
        unfold pcfW0
        refine continuous_const.mul (Continuous.rpow_const (Continuous.norm (Continuous.div ?_ ?_ fun a => (Gamma_quarter_ne a).2)) fun a => Or.inr (by norm_num))
        · simpa using g1
        · simpa using g3
      fun_prop
    have h0 : pcfZW 0 0 = pcfkp 0 * pcfW0 0 := by
      have hsq := pcfZW_zero_sq 0
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact h
      · exfalso
        have r1 : 0 < (pcfkp 0 * pcfW0 0).re := by rw [re_mul_ofReal]; exact mul_pos (hkp 0) (pcfW0_pos 0).1
        have hφ := dlmf_12_14_7.1.2.1
        have hU := pcfUr_pos_zero
        have r2 : 0 < (pcfZW 0 0).re := by
          have e : pcfZW 0 0 = ((√2 * pcfUr 0 0 : ℝ) : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) := by
            have hu : pcfU (I * ((0 : ℝ) : ℂ)) (pcwω * 0) = pcfUr 0 0 := by
              have := (pcf_ofReal 0 0).1
              rw [ofReal_zero] at this ⊢; rw [mul_zero, mul_zero, this]
            rw [pcfZW, pcfZc, hφ, hu, mul_zero, zero_div, Real.exp_zero]; push_cast; rw [mul_zero, add_zero]; ring
          rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]
          exact mul_pos (mul_pos (by positivity) hU) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        rw [h, neg_re] at r2; linarith
    exact isPreconnected_univ.eq_of_sq_eq hf.continuousOn hg.continuousOn (fun a _ => pcfZW_zero_sq a) (fun {a} _ => mul_ne_zero (hkp0 a) (hW0c a)) (mem_univ 0) h0 (mem_univ a)
  refine ⟨h1, ?_⟩
  have hne : pcfZW a 0 ≠ 0 := by rw [h1]; exact mul_ne_zero (hkp0 a) (hW0c a)
  refine mul_left_cancel₀ hne ?_
  -- the product
  obtain ⟨g1, -, -, g4⟩ := quarter_gammas a
  obtain ⟨n1, n2⟩ := Gamma_quarter_ne a
  obtain ⟨-, hM⟩ := Gamma_half_polar a
  have hz := pcfZc_sq a
  obtain ⟨hU, hU'⟩ := pcfU_ia_zero a
  obtain ⟨P, N, hP, hPN, p1, p2, p3, p4, -⟩ := quarter_exps a
  have hS : √(1 + P ^ 4) * ‖Gamma (1 / 2 + I * a)‖ = √2 * √π * P := by
    have h3 : (√(1 + P ^ 4) * ‖Gamma (1 / 2 + I * a)‖) ^ 2 = (√2 * √π * P) ^ 2 := by
      rw [p4] at g4
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt two_pos.le, Real.sq_sqrt Real.pi_pos.le, ← g4]
      have : P ^ 2 * N ^ 2 = 1 := by rw [← mul_pow, hPN, one_pow]
      linear_combination (-(‖Gamma (1 / 2 + I * a)‖ ^ 2)) * this
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h3
  have hSc : ((√(1 + P ^ 4) : ℝ) : ℂ) * (‖Gamma (1 / 2 + I * a)‖ : ℝ) = (√2 : ℝ) * (√π : ℝ) * P := by exact_mod_cast hS
  have hkk := (pcfkp_sq a).2
  have h01 : (pcfW0 a : ℂ) * pcfW1 a = -(1 / 2) := by have := congrArg Complex.ofReal (pcfW0_pos a).2.2; push_cast at this; exact this
  have hp (x : ℂ) : (2 : ℂ) ^ x ≠ 0 := fun h => two_ne_zero ((cpow_eq_zero_iff _ _).1 h).1
  have a1 : (2 : ℂ) ^ (I * a : ℂ) = ((2 : ℂ) ^ (1 / 2 * (I * a) : ℂ)) ^ 2 := by rw [← cpow_nat_mul]; congr 1; push_cast; ring
  have hα := hp (1 / 2 * (I * a))
  have hq := hp (1 / 4)
  have hs0 := sqrt_two_ne_zero_c
  have hs := sqrt_two_sq_c
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hMc : ((‖Gamma (1 / 2 + I * a)‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hω2 := pcwω_facts.2.1
  have hG0 : Gamma (1 / 2 + I * a) ≠ 0 := norm_pos_iff.1 hM
  have rhs : pcfZW a 0 * (((√(pcfk a)⁻¹ : ℝ) - I * (√(pcfk a) : ℝ)) * pcfW1 a) = -((√(1 + P ^ 4) : ℝ) : ℂ) := by
    rw [h1]; rw [p3] at hkk; linear_combination (pcfW0 a * pcfW1 a : ℂ) * hkk + (2 * ((√(1 + P ^ 4) : ℝ) : ℂ)) * h01
  rw [rhs, pcfZW, pcfZWD, mul_zero]
  rw [p1] at hz
  rw [a1] at g1
  generalize Gamma (3 / 4 + 1 / 2 * I * a) = B at *
  generalize Gamma (1 / 4 + 1 / 2 * I * a) = A at *
  generalize Gamma (1 / 2 + I * a) = G at *
  generalize ((‖G‖ : ℝ) : ℂ) = M at *
  generalize (2 : ℂ) ^ (1 / 2 * (I * a) : ℂ) = α at *
  generalize (2 : ℂ) ^ (1 / 4 : ℂ) = q at *
  generalize pcfU (I * a) 0 = U at *
  generalize pcfUD (I * a) 0 = U' at *
  generalize pcfZc a = Z at *
  generalize ((√π : ℝ) : ℂ) = p at *
  generalize ((√2 : ℝ) : ℂ) = s at *
  generalize ((√(1 + P ^ 4) : ℝ) : ℂ) = T at *
  generalize pcwω = w at *
  have hUU : U * U' * (s * G) = -p := by
    refine mul_right_cancel₀ (mul_ne_zero hp0 hq) ?_
    have : (U * (α * q * B)) * (U' * (α * A)) = p * -(p * q) := by rw [hU, hU']
    linear_combination this - (U * U' * q) * g1
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hMc hs0) hG0) ?_
  have hII : I * w * w = 1 := by linear_combination I * hω2 - I_sq
  calc Z * U * (Z * (w * U')) * (M * s * G) = (Z ^ 2 * M) * w * (U * U' * (s * G)) := by ring
    _ = 2 * P * (I * w * w) * G * -p := by rw [hz, hUU]; ring
    _ = -(s * p * P) * (s * G) := by rw [hII, ← hs]; ring
    _ = -T * (M * s * G) := by rw [← hSc]; ring

/-- **`√2e^{¼πa}e^{iρ}U(ia, ze^{−πi/4}) = k^{−½}W(a, z) + ik^{½}W(a, −z)`**, every complex `z`. -/
theorem pcfZW_eq (a : ℝ) (z : ℂ) : pcfZW a z = (√(pcfk a)⁻¹ : ℝ) * pcfWz a z + I * (√(pcfk a) : ℝ) * pcfWz a (-z) ∧
    pcfZWD a z = (√(pcfk a)⁻¹ : ℝ) * pcfWD a z - I * (√(pcfk a) : ℝ) * pcfWD a (-z) := by
  obtain ⟨e1, e2⟩ := (isPCW_pcfZW a).eq_values z
  obtain ⟨z1, z2⟩ := pcfZW_zero a
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := pcw_parity a z
  rw [e1, e2, z1, z2, pcfWz, pcfWz, pcfWD, pcfWD, p1, p2, p3, p4, pcfkp]
  constructor <;> ring

/-- For real `x`. -/
theorem pcfZW_real (a x : ℝ) : pcfZW a x = ((√(pcfk a)⁻¹ * pcfWr a x : ℝ) : ℂ) + ((√(pcfk a) * pcfWr a (-x) : ℝ) : ℂ) * I ∧
    pcfZWD a x = ((√(pcfk a)⁻¹ * pcfWDr a x : ℝ) : ℂ) + ((-(√(pcfk a) * pcfWDr a (-x)) : ℝ) : ℂ) * I := by
  obtain ⟨h1, h2⟩ := pcfZW_eq a x
  rw [h1, h2, ← ofReal_neg, (pcfW_ofReal a x).1, (pcfW_ofReal a x).2, (pcfW_ofReal a (-x)).1, (pcfW_ofReal a (-x)).2]
  push_cast; constructor <;> ring

/-- **DLMF 12.14.4, 12.14.4_5** with `ρ = ⅛π + ½φ₂` (**12.14.6**):
`W(a, x) = √(k/2)e^{¼πa}(e^{iρ}U(ia, xe^{−πi/4}) + e^{−iρ}U(−ia, xe^{πi/4}))`, `W(a, −x) = (−i/√(2k))e^{¼πa}(e^{iρ}U(ia, xe^{−πi/4}) − e^{−iρ}U(−ia, xe^{πi/4}))`. -/
theorem dlmf_12_14_4 (a x : ℝ) : (pcfWr a x : ℂ) = (√(pcfk a / 2) * Real.exp (1 / 4 * π * a) : ℝ) * (cexp (I * (π / 8 + 1 / 2 * pcfφ₂ a)) * pcfU (I * a) (x * cexp (-(π * I / 4))) +
      cexp (-(I * (π / 8 + 1 / 2 * pcfφ₂ a))) * pcfU (-(I * a)) (x * cexp (π * I / 4))) ∧
    (pcfWr a (-x) : ℂ) = -I / (√(2 * pcfk a) : ℝ) * (Real.exp (1 / 4 * π * a) : ℝ) * (cexp (I * (π / 8 + 1 / 2 * pcfφ₂ a)) * pcfU (I * a) (x * cexp (-(π * I / 4))) -
      cexp (-(I * (π / 8 + 1 / 2 * pcfφ₂ a))) * pcfU (-(I * a)) (x * cexp (π * I / 4))) := by
  have hk := (dlmf_12_14_5 a).1
  have h := (pcfZW_real a x).1
  have hc := congrArg conj h
  have e1 : cexp (I * (π / 8 + 1 / 2 * pcfφ₂ a)) * pcfU (I * a) (x * cexp (-(π * I / 4))) * (√2 * (Real.exp (1 / 4 * π * a) : ℝ)) = pcfZW a x := by
    rw [pcfZW, pcfZc, pcwω, show (π * I / 4 : ℂ) = π / 4 * I by ring, show π * a / 4 = 1 / 4 * π * a by ring, mul_comm (x : ℂ), mul_comm I]; ring
  have e2 : cexp (-(I * (π / 8 + 1 / 2 * pcfφ₂ a))) * pcfU (-(I * a)) (x * cexp (π * I / 4)) * (√2 * (Real.exp (1 / 4 * π * a) : ℝ)) = conj (pcfZW a x) := by
    rw [← e1, map_mul, map_mul, map_mul, conj_ofReal, conj_ofReal, ← Complex.exp_conj, ← (pcf_conj _ _).1]
    simp only [map_mul, map_neg, map_add, map_div₀, map_one, map_ofNat, conj_I, conj_ofReal, ← Complex.exp_conj]
    have a1 : -(I * (π / 8 + 1 / 2 * (pcfφ₂ a : ℂ))) = -I * (π / 8 + 1 / 2 * pcfφ₂ a) := by ring
    have a2 : -(I * (a : ℂ)) = -I * a := by ring
    have a3 : (π : ℂ) * I / 4 = -(π * -I / 4) := by ring
    rw [a1, a2, a3]
  rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I] at hc
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq_c
  have hs20 := sqrt_two_ne_zero_c
  have hE : ((Real.exp (1 / 4 * π * a) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have k0 : ((√(pcfk a) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hk).ne'
  have k1 : ((√(pcfk a)⁻¹ : ℝ) : ℂ) * (√(pcfk a) : ℝ) = 1 := by exact_mod_cast (pcfk_facts a).2.2
  rw [h] at e1
  rw [hc] at e2
  rw [Real.sqrt_div hk.le, Real.sqrt_mul two_pos.le]
  generalize cexp (I * (π / 8 + 1 / 2 * pcfφ₂ a)) * pcfU (I * a) (x * cexp (-(π * I / 4))) = A at *
  generalize cexp (-(I * (π / 8 + 1 / 2 * pcfφ₂ a))) * pcfU (-(I * a)) (x * cexp (π * I / 4)) = B at *
  clear h hc
  simp only [ofReal_mul, ofReal_div] at *
  generalize ((Real.exp (1 / 4 * π * a) : ℝ) : ℂ) = E at *
  generalize ((√(pcfk a)⁻¹ : ℝ) : ℂ) = q at *
  generalize ((√(pcfk a) : ℝ) : ℂ) = s at *
  generalize ((√2 : ℝ) : ℂ) = r at *
  generalize (pcfWr a x : ℂ) = X at *
  generalize (pcfWr a (-x) : ℂ) = Y at *
  constructor
  · have e : s / r * E * (A + B) = s * ((A + B) * (r * E)) / r ^ 2 := by field_simp
    rw [e, hs2]
    linear_combination (-s / 2) * (e1 + e2) - X * k1
  · have e : -I / (r * s) * E * (A - B) = -I * ((A - B) * (r * E)) / (r ^ 2 * s) := by field_simp
    rw [e, hs2, eq_div_iff (mul_ne_zero two_ne_zero k0)]
    linear_combination I * (e1 - e2) + 2 * s * Y * I_sq

end Azurite.DLMF
