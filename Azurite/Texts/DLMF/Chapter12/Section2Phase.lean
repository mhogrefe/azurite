/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section2Connection
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# DLMF §12.2(vi): the solution `Ū(a, x)`, modulus and phase functions

For real `a`, `x`: `Ū(a, x) = Γ(½ − a)V(a, x)` (`pcfUbar`, 12.2.21), `F = |U + iŪ|`, `G = |U′ + iŪ′|` (`pcfF`, `pcfG`). DLMF does not say which multiple of `2π`
is meant in the phases. For `a < ½` the values at `x = 0` are `U + iŪ = Fe^{iπ(½a+¼)}`, `U′ + iŪ′ = −Ge^{iπ(½a−¼)}` (`pcfZ_zero`), and `θ`, `ψ` are defined here as
the continuous phases with `θ(a, 0) = π(½a + ¼)`, `ψ(a, 0) = π(½a − ¼)`:

`θ′ = √(2/π)Γ(½ − a)/F²`, `ψ′ = −(¼x² + a)√(2/π)Γ(½ − a)/G²`.

12.2.22 and 12.2.23 then hold for every real `x` (`dlmf_12_2_22`, `dlmf_12_2_23`). `θ` increases everywhere, `ψ` increases on the oscillatory interval
`−2√(−a) < x < 2√(−a)` (`pcfTheta_strictMono`, `pcfPsi_strictMonoOn`). The statement about large `|a|` is part of §12.10.
-/

open Complex Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Real values -/

theorem kmC_conj (a b : ℂ) (s : ℕ) : kmC (conj a) (conj b) s = conj (kmC a b s) := by
  have h (c : ℂ) : (ascPochhammer ℂ s).eval (conj c) = conj ((ascPochhammer ℂ s).eval c) := by
    induction s with
    | zero => simp
    | succ s ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, map_mul, map_add, conj_natCast]
  rw [kmC, kmC, h, h, map_div₀, map_div₀, conj_natCast]

theorem pcu_conj (a z : ℂ) : pcu1 (conj a) (conj z) = conj (pcu1 a z) ∧ pcu2 (conj a) (conj z) = conj (pcu2 a z) := by
  have hM (a b w : ℂ) : kummerM (conj a) (conj b) (conj w) = conj (kummerM a b w) := by
    rw [kummerM_eq_pseries, kummerM_eq_pseries, pseries, pseries, conj_tsum]
    exact tsum_congr fun s => by rw [kmC_conj, map_mul, map_pow]
  have e1 := hM (a / 2 + 1 / 4) (1 / 2) (1 / 2 * z ^ 2)
  have e2 := hM (a / 2 + 3 / 4) (3 / 2) (1 / 2 * z ^ 2)
  have c2 : conj (2 : ℂ) = 2 := conj_ofNat 2
  have c3 : conj (3 : ℂ) = 3 := conj_ofNat 3
  have c4 : conj (4 : ℂ) = 4 := conj_ofNat 4
  simp only [map_add, map_div₀, map_mul, map_pow, map_one, c2, c3, c4] at e1 e2
  have hE : cexp (-(1 / 4 * conj z ^ 2)) = conj (cexp (-(1 / 4 * z ^ 2))) := by
    rw [← Complex.exp_conj]; simp only [map_neg, map_mul, map_div₀, map_one, map_pow, c4]
  exact ⟨by rw [pcu1, pcu1, hE, e1, map_mul], by rw [pcu2, pcu2, hE, e2, map_mul, map_mul]⟩

theorem pcf_values_conj (a : ℂ) : (pcfU0 (conj a) = conj (pcfU0 a) ∧ pcfU1 (conj a) = conj (pcfU1 a)) ∧ pcfV0 (conj a) = conj (pcfV0 a) ∧
    pcfV1 (conj a) = conj (pcfV1 a) := by
  have c2 : conj (2 : ℂ) = 2 := conj_ofNat 2
  have c3 : conj (3 : ℂ) = 3 := conj_ofNat 3
  have c4 : conj (4 : ℂ) = 4 := conj_ofNat 4
  have hp (b : ℂ) : (2 : ℂ) ^ conj b = conj ((2 : ℂ) ^ b) := by
    have h := Complex.cpow_conj 2 b (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne)
    rw [h, c2]
  have g1 := Complex.Gamma_conj (3 / 4 + a / 2)
  have g2 := Complex.Gamma_conj (1 / 4 + a / 2)
  have g3 := Complex.Gamma_conj (3 / 4 - a / 2)
  have g4 := Complex.Gamma_conj (1 / 4 - a / 2)
  have p1 := hp (a / 2 + 1 / 4)
  have p2 := hp (a / 2 - 1 / 4)
  have p3 := hp (a / 2 + 3 / 4)
  simp only [map_add, map_sub, map_div₀, map_one, c2, c3, c4] at g1 g2 g3 g4 p1 p2 p3
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [pcfU0, pcfU0, g1, p1, map_div₀, map_mul, conj_ofReal]
  · rw [pcfU1, pcfU1, g2, p2, map_neg, map_div₀, map_mul, conj_ofReal]
  · rw [pcfV0, pcfV0, g3, g2, p1, map_div₀, map_mul, map_mul, map_pow, conj_ofReal]
  · rw [pcfV1, pcfV1, g4, g1, p3, map_div₀, map_mul, map_mul, map_pow, conj_ofReal]

/-- `U(ā, z̄) = \overline{U(a, z)}`, `V(ā, z̄) = \overline{V(a, z)}`. -/
theorem pcf_conj (a z : ℂ) : pcfU (conj a) (conj z) = conj (pcfU a z) ∧ pcfV (conj a) (conj z) = conj (pcfV a z) := by
  obtain ⟨h1, h2⟩ := pcu_conj a z
  obtain ⟨⟨u0, u1⟩, v0, v1⟩ := pcf_values_conj a
  constructor
  · rw [pcfU, pcfU, h1, h2, u0, u1, map_add, map_mul, map_mul]
  · rw [pcfV, pcfV, h1, h2, v0, v1, map_add, map_mul, map_mul]

/-- `U(a, x)`, real `a`, `x`. -/
noncomputable def pcfUr (a x : ℝ) : ℝ := (pcfU a x).re
/-- `V(a, x)`, real `a`, `x`. -/
noncomputable def pcfVr (a x : ℝ) : ℝ := (pcfV a x).re
/-- `U′(a, x)`, real `a`, `x`. -/
noncomputable def pcfUDr (a x : ℝ) : ℝ := (pcfUD a x).re
/-- `V′(a, x)`, real `a`, `x`. -/
noncomputable def pcfVDr (a x : ℝ) : ℝ := (pcfVD a x).re

theorem pcf_ofReal (a x : ℝ) : pcfU a x = pcfUr a x ∧ pcfV a x = pcfVr a x := by
  obtain ⟨h1, h2⟩ := pcf_conj a x
  rw [conj_ofReal, conj_ofReal] at h1 h2
  exact ⟨(conj_eq_iff_re.1 h1.symm).symm, (conj_eq_iff_re.1 h2.symm).symm⟩

theorem hasDerivAt_pcf_real (a x : ℝ) : (HasDerivAt (pcfUr a) (pcfUDr a x) x ∧ HasDerivAt (pcfUDr a) ((1 / 4 * x ^ 2 + a) * pcfUr a x) x) ∧
    HasDerivAt (pcfVr a) (pcfVDr a x) x ∧ HasDerivAt (pcfVDr a) ((1 / 4 * x ^ 2 + a) * pcfVr a x) x := by
  have hU := isPCFOn_pcfU a x (mem_univ _)
  have hV := isPCFOn_pcfV a x (mem_univ _)
  have e : (1 / 4 * (x : ℂ) ^ 2 + a) = ((1 / 4 * x ^ 2 + a : ℝ) : ℂ) := by push_cast; ring
  exact ⟨⟨hU.1.real_of_complex, hU.2.real_of_complex.congr_deriv (by rw [e, re_ofReal_mul]; rfl)⟩,
    hV.1.real_of_complex, hV.2.real_of_complex.congr_deriv (by rw [e, re_ofReal_mul]; rfl)⟩

theorem pcf_wronskian_real (a x : ℝ) : pcfUr a x * pcfVDr a x - pcfUDr a x * pcfVr a x = √(2 / π) := by
  have hd : ∀ x, HasDerivAt (fun x => pcfUr a x * pcfVDr a x - pcfUDr a x * pcfVr a x) 0 x := fun x => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hasDerivAt_pcf_real a x
    exact ((h1.mul h4).sub (h2.mul h3)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  have h0 := dlmf_12_2_10 a ((0 : ℝ) : ℂ)
  rw [deriv_pcfU, deriv_pcfV, (pcf_ofReal a 0).1, (pcf_ofReal a 0).2] at h0
  have h1 := congrArg re h0
  rw [sub_re, re_ofReal_mul, re_mul_ofReal, ofReal_re] at h1
  rw [hc]; exact h1

/-! ### `Ū`, the modulus functions -/

/-- **DLMF 12.2.21**: `Ū(a, x) = Γ(½ − a)V(a, x)`; undefined (here `0`) for `a = ½, 3/2, …`. -/
noncomputable def pcfUbar (a x : ℝ) : ℝ := Real.Gamma (1 / 2 - a) * pcfVr a x
/-- `Ū′(a, x)`. -/
noncomputable def pcfUbarD (a x : ℝ) : ℝ := Real.Gamma (1 / 2 - a) * pcfVDr a x
/-- `F(a, x) = √(U² + Ū²)`. -/
noncomputable def pcfF (a x : ℝ) : ℝ := √(pcfUr a x ^ 2 + pcfUbar a x ^ 2)
/-- `G(a, x) = √(U′² + Ū′²)`. -/
noncomputable def pcfG (a x : ℝ) : ℝ := √(pcfUDr a x ^ 2 + pcfUbarD a x ^ 2)

theorem hasDerivAt_pcfUbar (a x : ℝ) : HasDerivAt (pcfUbar a) (pcfUbarD a x) x ∧ HasDerivAt (pcfUbarD a) ((1 / 4 * x ^ 2 + a) * pcfUbar a x) x := by
  obtain ⟨-, h3, h4⟩ := hasDerivAt_pcf_real a x
  exact ⟨h3.const_mul _, (h4.const_mul _).congr_deriv (by rw [pcfUbar]; ring)⟩

/-- `𝒲{U, Ū} = √(2/π)Γ(½ − a)`. -/
theorem pcfUbar_wronskian (a x : ℝ) : pcfUr a x * pcfUbarD a x - pcfUDr a x * pcfUbar a x = √(2 / π) * Real.Gamma (1 / 2 - a) := by
  rw [← pcf_wronskian_real a x, pcfUbar, pcfUbarD]; ring

theorem pcfF_sq (a x : ℝ) : pcfF a x ^ 2 = pcfUr a x ^ 2 + pcfUbar a x ^ 2 ∧ pcfG a x ^ 2 = pcfUDr a x ^ 2 + pcfUbarD a x ^ 2 :=
  ⟨Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)⟩

/-- `F > 0`, `G > 0`, `a ≠ ½, 3/2, …`. -/
theorem pcfF_pos {a : ℝ} (ha : ∀ n : ℕ, 1 / 2 - a ≠ -n) (x : ℝ) : 0 < pcfF a x ∧ 0 < pcfG a x := by
  have hW := pcfUbar_wronskian a x
  have hne : √(2 / π) * Real.Gamma (1 / 2 - a) ≠ 0 := mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' (Real.Gamma_ne_zero ha)
  have key {u v : ℝ} (h : ¬(u = 0 ∧ v = 0)) : 0 < √(u ^ 2 + v ^ 2) := by
    refine Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h0 => h ?_)
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  refine ⟨key fun h => hne ?_, key fun h => hne ?_⟩
  · rw [← hW, h.1, h.2]; ring
  · rw [← hW, h.1, h.2]; ring

/-! ### Phases -/

/-- `Z = |Z|e^{iϑ}` with `ϑ(x) = θ₀ + ∫₀ˣℑ(Z′/Z)`. -/
theorem polar_integral {Z Z' : ℝ → ℂ} (hd : ∀ x, HasDerivAt Z (Z' x) x) (hc : Continuous Z') (h0 : ∀ x, Z x ≠ 0) {c θ₀ : ℝ} (hc0 : 0 < c)
    (hz : Z 0 = c * cexp (θ₀ * I)) (x : ℝ) : Z x = ‖Z x‖ * cexp (((θ₀ + ∫ t in (0 : ℝ)..x, (Z' t / Z t).im : ℝ) : ℂ) * I) := by
  have hq : Continuous fun t => Z' t / Z t := hc.div (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt) h0
  set L : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, Z' t / Z t with hL
  have hLd (x : ℝ) : HasDerivAt L (Z' x / Z x) x := intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
    (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have hE (x : ℝ) : HasDerivAt (fun x => Z x * cexp (-L x)) 0 x := by
    refine ((hd x).mul (hLd x).neg.cexp).congr_deriv ?_
    have := h0 x
    simp only [Pi.neg_apply]; field_simp; ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hE x).differentiableAt) (fun x => (hE x).deriv) x 0
  have hL0 : L 0 = 0 := by simp [hL]
  simp only [hL0, neg_zero, Complex.exp_zero, mul_one] at hconst
  have hZ : Z x = Z 0 * cexp (L x) := by rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have him : (L x).im = ∫ t in (0 : ℝ)..x, (Z' t / Z t).im := (imCLM.intervalIntegral_comp_comm (hq.intervalIntegrable 0 x)).symm
  have hn : ‖Z x‖ = c * Real.exp (L x).re := by
    rw [hZ, hz, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, norm_real, Real.norm_of_nonneg hc0.le]
  rw [hn, ← him, hZ, hz]
  conv_lhs => rw [← re_add_im (L x)]
  push_cast
  rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring

/-- The values of `U`, `Ū`, `U′`, `Ū′` at `x = 0` in polar form, `a < ½`. -/
theorem pcf_zero_polar {a : ℝ} (ha : a < 1 / 2) :
    (pcfUr a 0 = √π * Real.Gamma (1 / 4 - a / 2) / (π * 2 ^ (a / 2 + 1 / 4)) * Real.cos (π * (a / 2 + 1 / 4)) ∧
      pcfUbar a 0 = √π * Real.Gamma (1 / 4 - a / 2) / (π * 2 ^ (a / 2 + 1 / 4)) * Real.sin (π * (a / 2 + 1 / 4))) ∧
    pcfUDr a 0 = -(√π * Real.Gamma (3 / 4 - a / 2) / (π * 2 ^ (a / 2 - 1 / 4)) * Real.sin (π * (a / 2 + 1 / 4))) ∧
      pcfUbarD a 0 = √π * Real.Gamma (3 / 4 - a / 2) / (π * 2 ^ (a / 2 - 1 / 4)) * Real.cos (π * (a / 2 + 1 / 4)) := by
  have hq := Real.Gamma_pos_of_pos (show 0 < 1 / 4 - a / 2 by linarith)
  have hp := Real.Gamma_pos_of_pos (show 0 < 3 / 4 - a / 2 by linarith)
  have hπ := Real.pi_pos
  have hs : √π ^ 2 = π := Real.sq_sqrt hπ.le
  have hs0 : 0 < √π := Real.sqrt_pos.2 hπ
  -- the real constants
  set C := Real.cos (π * (a / 2 + 1 / 4)) with hC
  set S := Real.sin (π * (a / 2 + 1 / 4)) with hS
  have hrefl (z : ℝ) : (Real.Gamma (1 - z))⁻¹ * π = Real.sin (π * z) * Real.Gamma z ∨ Real.Gamma z = 0 := by
    by_cases hz : Real.Gamma z = 0
    · exact Or.inr hz
    left
    have h := congrArg (·⁻¹) (Real.Gamma_mul_Gamma_one_sub z)
    simp only [mul_inv, inv_div] at h
    have h2 : (Real.Gamma (1 - z))⁻¹ = Real.Gamma z * (Real.sin (π * z) / π) := by rw [← h]; field_simp
    rw [h2]; field_simp
  have r1 : (Real.Gamma (3 / 4 + a / 2))⁻¹ * π = C * Real.Gamma (1 / 4 - a / 2) := by
    have h := (hrefl (1 / 4 - a / 2)).resolve_right hq.ne'
    rw [show 1 - (1 / 4 - a / 2) = 3 / 4 + a / 2 by ring] at h
    rw [h, hC, ← Real.sin_pi_div_two_sub]; congr 2; ring
  have r2 : (Real.Gamma (1 / 4 + a / 2))⁻¹ * π = S * Real.Gamma (3 / 4 - a / 2) := by
    have h := (hrefl (3 / 4 - a / 2)).resolve_right hp.ne'
    rw [show 1 - (3 / 4 - a / 2) = 1 / 4 + a / 2 by ring] at h
    rw [h, hS, ← Real.sin_pi_sub]; congr 2; ring
  have hdup : Real.Gamma (1 / 2 - a) * 2 ^ (1 / 2 + a) * √π = Real.Gamma (1 / 4 - a / 2) * Real.Gamma (3 / 4 - a / 2) := by
    have h := Real.Gamma_mul_Gamma_add_half (1 / 4 - a / 2)
    rw [show 1 / 4 - a / 2 + 1 / 2 = 3 / 4 - a / 2 by ring, show 2 * (1 / 4 - a / 2) = 1 / 2 - a by ring, show 1 - (1 / 2 - a) = 1 / 2 + a by ring] at h
    exact h.symm
  -- the values at `0` as real numbers
  have gr (y : ℝ) (z : ℂ) (h : z = y) : Gamma z = Real.Gamma y := by rw [h, Complex.Gamma_ofReal]
  have pr (y : ℝ) (z : ℂ) (h : z = y) : (2 : ℂ) ^ z = ((2 ^ y : ℝ) : ℂ) := by rw [h, ofReal_cpow two_pos.le]; push_cast; rfl
  obtain ⟨⟨u0, u1⟩, v0, v1⟩ := pcf_values a
  have U0 : pcfUr a 0 = √π / (2 ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) := by
    rw [pcfUr, ofReal_zero, u0, pcfU0, gr (3 / 4 + a / 2) _ (by push_cast; ring), pr (a / 2 + 1 / 4) _ (by push_cast; ring), ← ofReal_mul, ← ofReal_div, ofReal_re]
  have U1 : pcfUDr a 0 = -(√π / (2 ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2))) := by
    rw [pcfUDr, ofReal_zero, u1, pcfU1, gr (1 / 4 + a / 2) _ (by push_cast; ring), pr (a / 2 - 1 / 4) _ (by push_cast; ring), ← ofReal_mul, ← ofReal_div, ← ofReal_neg, ofReal_re]
  have V0 : pcfVr a 0 = π * 2 ^ (a / 2 + 1 / 4) / (Real.Gamma (3 / 4 - a / 2) ^ 2 * Real.Gamma (1 / 4 + a / 2)) := by
    rw [pcfVr, ofReal_zero, v0, pcfV0, gr (3 / 4 - a / 2) _ (by push_cast; ring), gr (1 / 4 + a / 2) _ (by push_cast; ring), pr (a / 2 + 1 / 4) _ (by push_cast; ring),
      ← ofReal_mul, ← ofReal_pow, ← ofReal_mul, ← ofReal_div, ofReal_re]
  have V1 : pcfVDr a 0 = π * 2 ^ (a / 2 + 3 / 4) / (Real.Gamma (1 / 4 - a / 2) ^ 2 * Real.Gamma (3 / 4 + a / 2)) := by
    rw [pcfVDr, ofReal_zero, v1, pcfV1, gr (1 / 4 - a / 2) _ (by push_cast; ring), gr (3 / 4 + a / 2) _ (by push_cast; ring), pr (a / 2 + 3 / 4) _ (by push_cast; ring),
      ← ofReal_mul, ← ofReal_pow, ← ofReal_mul, ← ofReal_div, ofReal_re]
  have w1 : (2 : ℝ) ^ (1 / 2 + a) = 2 ^ (a / 2 + 1 / 4) * 2 ^ (a / 2 + 1 / 4) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have w2 : (2 : ℝ) ^ (1 / 2 + a) = 2 ^ (a / 2 - 1 / 4) * 2 ^ (a / 2 + 3 / 4) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have t1 : (0 : ℝ) < 2 ^ (a / 2 + 1 / 4) := by positivity
  have t2 : (0 : ℝ) < 2 ^ (a / 2 - 1 / 4) := by positivity
  have t3 : (0 : ℝ) < 2 ^ (a / 2 + 3 / 4) := by positivity
  have hG : Real.Gamma (1 / 2 - a) = Real.Gamma (1 / 4 - a / 2) * Real.Gamma (3 / 4 - a / 2) / (2 ^ (1 / 2 + a) * √π) := by rw [← hdup]; field_simp
  have f1 : pcfUr a 0 = √π * Real.Gamma (1 / 4 - a / 2) / (π * 2 ^ (a / 2 + 1 / 4)) * C := by
    rw [U0, div_eq_mul_inv, mul_inv, show (Real.Gamma (3 / 4 + a / 2))⁻¹ = C * Real.Gamma (1 / 4 - a / 2) / π by rw [← r1]; field_simp]; field_simp
  have f2 : pcfUbar a 0 = √π * Real.Gamma (1 / 4 - a / 2) / (π * 2 ^ (a / 2 + 1 / 4)) * S := by
    rw [pcfUbar, V0, div_eq_mul_inv _ (Real.Gamma (3 / 4 - a / 2) ^ 2 * Real.Gamma (1 / 4 + a / 2)), mul_inv, show (Real.Gamma (1 / 4 + a / 2))⁻¹ = S * Real.Gamma (3 / 4 - a / 2) / π by rw [← r2]; field_simp, hG, w1]
    generalize Real.Gamma (1 / 4 - a / 2) = x at hq ⊢
    generalize Real.Gamma (3 / 4 - a / 2) = y at hp ⊢
    field_simp; rw [hs]
  have f3 : pcfUDr a 0 = -(√π * Real.Gamma (3 / 4 - a / 2) / (π * 2 ^ (a / 2 - 1 / 4)) * S) := by
    rw [U1, div_eq_mul_inv, mul_inv, show (Real.Gamma (1 / 4 + a / 2))⁻¹ = S * Real.Gamma (3 / 4 - a / 2) / π by rw [← r2]; field_simp]; field_simp
  have f4 : pcfUbarD a 0 = √π * Real.Gamma (3 / 4 - a / 2) / (π * 2 ^ (a / 2 - 1 / 4)) * C := by
    rw [pcfUbarD, V1, div_eq_mul_inv _ (Real.Gamma (1 / 4 - a / 2) ^ 2 * Real.Gamma (3 / 4 + a / 2)), mul_inv, show (Real.Gamma (3 / 4 + a / 2))⁻¹ = C * Real.Gamma (1 / 4 - a / 2) / π by rw [← r1]; field_simp, hG, w2]
    generalize Real.Gamma (1 / 4 - a / 2) = x at hq ⊢
    generalize Real.Gamma (3 / 4 - a / 2) = y at hp ⊢
    field_simp; rw [hs]
  exact ⟨⟨f1, f2⟩, f3, f4⟩

/-- `U + iŪ` and `U′ + iŪ′` at `x = 0`, `a < ½`. -/
theorem pcfZ_zero {a : ℝ} (ha : a < 1 / 2) : (∃ c : ℝ, 0 < c ∧ (pcfUr a 0 : ℂ) + I * pcfUbar a 0 = c * cexp ((π * (a / 2 + 1 / 4) : ℝ) * I)) ∧
    ∃ c : ℝ, 0 < c ∧ (pcfUDr a 0 : ℂ) + I * pcfUbarD a 0 = -(c * cexp ((π * (a / 2 - 1 / 4) : ℝ) * I)) := by
  have hq := Real.Gamma_pos_of_pos (show 0 < 1 / 4 - a / 2 by linarith)
  have hp := Real.Gamma_pos_of_pos (show 0 < 3 / 4 - a / 2 by linarith)
  have hs0 : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := pcf_zero_polar ha
  refine ⟨⟨√π * Real.Gamma (1 / 4 - a / 2) / (π * 2 ^ (a / 2 + 1 / 4)), by positivity, ?_⟩,
    √π * Real.Gamma (3 / 4 - a / 2) / (π * 2 ^ (a / 2 - 1 / 4)), by positivity, ?_⟩
  · rw [f1, f2, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]; push_cast; ring
  · have e1 : Real.cos (π * (a / 2 - 1 / 4)) = Real.sin (π * (a / 2 + 1 / 4)) := by rw [show π * (a / 2 - 1 / 4) = π * (a / 2 + 1 / 4) - π / 2 by ring, Real.cos_sub_pi_div_two]
    have e2 : Real.sin (π * (a / 2 - 1 / 4)) = -Real.cos (π * (a / 2 + 1 / 4)) := by rw [show π * (a / 2 - 1 / 4) = π * (a / 2 + 1 / 4) - π / 2 by ring, Real.sin_sub_pi_div_two]
    rw [f3, f4, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, e1, e2]; push_cast; ring

/-- The phase `θ(a, x)`, continuous in `x`, `θ(a, 0) = π(½a + ¼)`. -/
noncomputable def pcfTheta (a x : ℝ) : ℝ := π * (a / 2 + 1 / 4) + ∫ t in (0 : ℝ)..x, √(2 / π) * Real.Gamma (1 / 2 - a) / pcfF a t ^ 2
/-- The phase `ψ(a, x)`, continuous in `x`, `ψ(a, 0) = π(½a − ¼)`. -/
noncomputable def pcfPsi (a x : ℝ) : ℝ := π * (a / 2 - 1 / 4) + ∫ t in (0 : ℝ)..x, -(1 / 4 * t ^ 2 + a) * (√(2 / π) * Real.Gamma (1 / 2 - a)) / pcfG a t ^ 2

theorem lt_half_ne {a : ℝ} (ha : a < 1 / 2) (n : ℕ) : 1 / 2 - a ≠ -n := fun h => by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem im_div_of_real (u v u' v' : ℝ) : (((u' : ℂ) + I * v') / ((u : ℂ) + I * v)).im = (u * v' - u' * v) / (u ^ 2 + v ^ 2) := by
  rw [Complex.div_im, normSq_apply]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

theorem norm_real_add_I (u v : ℝ) : ‖(u : ℂ) + I * v‖ = √(u ^ 2 + v ^ 2) := by rw [mul_comm I, Complex.norm_add_mul_I]

/-- **DLMF 12.2.22**: `U(a, x) + iŪ(a, x) = F(a, x)e^{iθ(a,x)}`, `a < ½`, all real `x`. -/
theorem dlmf_12_2_22 {a : ℝ} (ha : a < 1 / 2) (x : ℝ) : (pcfUr a x : ℂ) + I * pcfUbar a x = pcfF a x * cexp (pcfTheta a x * I) := by
  obtain ⟨⟨c, hc, hz⟩, -⟩ := pcfZ_zero ha
  have hpos := pcfF_pos (lt_half_ne ha)
  have h := polar_integral (Z := fun x => (pcfUr a x : ℂ) + I * pcfUbar a x) (Z' := fun x => (pcfUDr a x : ℂ) + I * pcfUbarD a x)
    (fun x => (hasDerivAt_pcf_real a x).1.1.ofReal_comp.add ((hasDerivAt_pcfUbar a x).1.ofReal_comp.const_mul I))
    (by
      have h1 : Continuous (pcfUDr a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcf_real a x).1.2.continuousAt
      have h2 : Continuous (pcfUbarD a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfUbar a x).2.continuousAt
      fun_prop)
    (fun x hx => by
      have := (hpos x).1
      rw [pcfF, ← norm_real_add_I, hx, norm_zero] at this; exact lt_irrefl _ this) hc hz x
  simp only [im_div_of_real, pcfUbar_wronskian, ← (pcfF_sq a _).1] at h
  rw [norm_real_add_I] at h
  exact h

/-- **DLMF 12.2.23**: `U′(a, x) + iŪ′(a, x) = −G(a, x)e^{iψ(a,x)}`, `a < ½`, all real `x`. -/
theorem dlmf_12_2_23 {a : ℝ} (ha : a < 1 / 2) (x : ℝ) : (pcfUDr a x : ℂ) + I * pcfUbarD a x = -pcfG a x * cexp (pcfPsi a x * I) := by
  obtain ⟨-, c, hc, hz⟩ := pcfZ_zero ha
  have hpos := pcfF_pos (lt_half_ne ha)
  have hd (x : ℝ) : HasDerivAt (fun x => ((-pcfUDr a x : ℝ) : ℂ) + I * ((-pcfUbarD a x : ℝ) : ℂ))
      (((-((1 / 4 * x ^ 2 + a) * pcfUr a x) : ℝ) : ℂ) + I * ((-((1 / 4 * x ^ 2 + a) * pcfUbar a x) : ℝ) : ℂ)) x :=
    (hasDerivAt_pcf_real a x).1.2.neg.ofReal_comp.add ((hasDerivAt_pcfUbar a x).2.neg.ofReal_comp.const_mul I)
  have h := polar_integral hd
    (by
      have h1 : Continuous (pcfUr a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcf_real a x).1.1.continuousAt
      have h2 : Continuous (pcfUbar a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfUbar a x).1.continuousAt
      fun_prop)
    (fun x hx => by
      have := (hpos x).2
      have e : pcfG a x = √((-pcfUDr a x) ^ 2 + (-pcfUbarD a x) ^ 2) := by rw [neg_sq, neg_sq]; rfl
      rw [e, ← norm_real_add_I, hx, norm_zero] at this; exact lt_irrefl _ this) hc (θ₀ := π * (a / 2 - 1 / 4))
    (by rw [ofReal_neg, ofReal_neg]; linear_combination -hz) x
  have e (t : ℝ) : (-pcfUDr a t * -((1 / 4 * t ^ 2 + a) * pcfUbar a t) - -((1 / 4 * t ^ 2 + a) * pcfUr a t) * -pcfUbarD a t) / ((-pcfUDr a t) ^ 2 + (-pcfUbarD a t) ^ 2) =
      -(1 / 4 * t ^ 2 + a) * (√(2 / π) * Real.Gamma (1 / 2 - a)) / pcfG a t ^ 2 := by
    rw [← pcfUbar_wronskian a t, (pcfF_sq a t).2, neg_sq, neg_sq]; congr 1; ring
  simp only [im_div_of_real, e] at h
  rw [norm_real_add_I, neg_sq, neg_sq] at h
  have h' : ((-pcfUDr a x : ℝ) : ℂ) + I * ((-pcfUbarD a x : ℝ) : ℂ) = pcfG a x * cexp (pcfPsi a x * I) := h
  push_cast at h'
  linear_combination -h'

theorem hasDerivAt_pcf_phases {a : ℝ} (ha : a < 1 / 2) (x : ℝ) : HasDerivAt (pcfTheta a) (√(2 / π) * Real.Gamma (1 / 2 - a) / pcfF a x ^ 2) x ∧
    HasDerivAt (pcfPsi a) (-(1 / 4 * x ^ 2 + a) * (√(2 / π) * Real.Gamma (1 / 2 - a)) / pcfG a x ^ 2) x := by
  have hpos := pcfF_pos (lt_half_ne ha)
  have cU : Continuous (pcfUr a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcf_real a x).1.1.continuousAt
  have cb : Continuous (pcfUbar a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfUbar a x).1.continuousAt
  have cU' : Continuous (pcfUDr a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcf_real a x).1.2.continuousAt
  have cb' : Continuous (pcfUbarD a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfUbar a x).2.continuousAt
  have cF : Continuous (pcfF a) := by unfold pcfF; fun_prop
  have cG : Continuous (pcfG a) := by unfold pcfG; fun_prop
  have c1 : Continuous fun t => √(2 / π) * Real.Gamma (1 / 2 - a) / pcfF a t ^ 2 := continuous_const.div (by fun_prop) fun t => (pow_pos (hpos t).1 2).ne'
  have c2 : Continuous fun t => -(1 / 4 * t ^ 2 + a) * (√(2 / π) * Real.Gamma (1 / 2 - a)) / pcfG a t ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun t => (pow_pos (hpos t).2 2).ne'
  exact ⟨(intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _) (c1.stronglyMeasurableAtFilter _ _) c1.continuousAt).const_add _,
    (intervalIntegral.integral_hasDerivAt_right (c2.intervalIntegrable _ _) (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt).const_add _⟩

/-- `θ(a, ·)` is strictly increasing, `a < ½`. -/
theorem pcfTheta_strictMono {a : ℝ} (ha : a < 1 / 2) : StrictMono (pcfTheta a) := by
  refine strictMono_of_deriv_pos fun x => ?_
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 / 2 - a by linarith)
  have := (pcfF_pos (lt_half_ne ha) x).1
  rw [(hasDerivAt_pcf_phases ha x).1.deriv]; positivity

/-- `ψ(a, ·)` is strictly increasing on the oscillatory interval `−2√(−a) < x < 2√(−a)`, `a < 0`. -/
theorem pcfPsi_strictMonoOn {a : ℝ} (ha : a < 0) : StrictMonoOn (pcfPsi a) (Ioo (-(2 * √(-a))) (2 * √(-a))) := by
  have ha' : a < 1 / 2 := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x _ => (hasDerivAt_pcf_phases ha' x).2.continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 / 2 - a by linarith)
  have h1 := (pcfF_pos (lt_half_ne ha') x).2
  have h2 : x ^ 2 < 4 * -a := by
    have := sq_lt_sq' hx.1 hx.2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at this; linarith
  have h3 : 0 < -(1 / 4 * x ^ 2 + a) := by linarith
  rw [(hasDerivAt_pcf_phases ha' x).2.deriv]; positivity

end Azurite.DLMF
