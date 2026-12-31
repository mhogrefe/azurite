/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14CosSin
public import Azurite.Texts.DLMF.Chapter10.Section22WSTail
public import Azurite.Texts.DLMF.Chapter11.Section7Mellin

@[expose] public section

/-!
# DLMF 11.7.12: the integral of a product of Struve functions

`∫₀^∞ t^{−μ−ν}𝐇_μ(t)𝐇_ν(t)dt = √πΓ(μ+ν)/(2^{μ+ν}Γ(μ+ν+½)Γ(μ+½)Γ(ν+½))`, `ℜ(μ+ν) > 0`, `ℜμ, ℜν > −½`; absolutely convergent (`dlmf_11_7_12`).

By 11.5.1, `t^{−ν}𝐇_ν(t)` is a constant times the sine transform of `(1 − s²)^{ν−½}` on `(0, 1)`. For `ℜμ, ℜν > 0` these functions are square integrable and
the formula is Parseval's (1.14.14). One of `ℜμ`, `ℜν` is positive; the other is continued analytically to `ℜν > max(−½, −ℜμ)`, with
`|∫₀¹(1 − s²)^{ν−½} sin(ts)ds| ≤ Ct^{−a−½}`, `a ≤ ℜν`, `−½ < a < ½`, locally uniformly in `ν` (`exists_poisson_decay`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### Decay of Poisson's integral -/

/-- `∫₀¹ (1 − s²)^{ν−½} sin(ts)ds`. -/
noncomputable def poissonS (ν : ℂ) (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..1, ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin ((t : ℂ) * s)

theorem exists_poisson_decay {a : ℝ} (ha : -1 / 2 < a) (ha2 : a < 1 / 2) (N : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, a ≤ ν.re → ‖ν‖ ≤ N → ∀ t : ℝ, 1 ≤ t →
    ‖poissonS ν t‖ ≤ C * t ^ (-a - 1 / 2) := by
  have h1a : 0 < a + 1 / 2 := by linarith
  have h2a : 0 < 1 / 2 - a := by linarith
  refine ⟨2 + 2 * (|N| + 1) / (1 / 2 - a) + 1 / (a + 1 / 2), by positivity, fun ν hν hN t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  set p := ν - 1 / 2 with hp
  have hpre : p.re = ν.re - 1 / 2 := by simp [hp]
  have hpn : ‖p‖ ≤ |N| + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add (hN.trans (le_abs_self N)) ?_)
    norm_num
  set c := 1 - 1 / t with hc
  have ht1 : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht
  have ht2 : 0 < 1 / t := by positivity
  have hc0 : 0 ≤ c := by simp only [hc]; linarith
  have hc1 : c < 1 := by simp only [hc]; linarith
  -- the size of the weight
  have hw : ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ q : ℂ, ∀ b : ℝ, b ≤ q.re → b ≤ 0 → ‖((1 - s ^ 2 : ℝ) : ℂ) ^ q‖ ≤ (1 - s) ^ b := fun s h0 h1 q b hb hb0 => by
    have h2 : 0 < 1 - s ^ 2 := by nlinarith
    rw [norm_cpow_eq_rpow_re_of_pos h2]
    calc (1 - s ^ 2) ^ q.re ≤ (1 - s ^ 2) ^ b := Real.rpow_le_rpow_of_exponent_ge h2 (by nlinarith) hb
      _ ≤ (1 - s) ^ b := Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) hb0
  set f : ℝ → ℂ := fun s => ((1 - s ^ 2 : ℝ) : ℂ) ^ p with hf
  have hfi : IntervalIntegrable (fun s : ℝ => f s * sin ((t : ℂ) * s)) volume 0 1 := intervalIntegrable_poisson_mul (by linarith) (by fun_prop)
  have i1 : IntervalIntegrable (fun s : ℝ => f s * sin ((t : ℂ) * s)) volume 0 c := hfi.mono_set (by
    rw [uIcc_of_le hc0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hc1.le)
  have i2 : IntervalIntegrable (fun s : ℝ => f s * sin ((t : ℂ) * s)) volume c 1 := hfi.mono_set (by
    rw [uIcc_of_le hc1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hc0)
  have hsinn : ∀ s : ℝ, ‖sin ((t : ℂ) * s)‖ ≤ 1 := fun s => by rw [← ofReal_mul, ← ofReal_sin, norm_real]; exact Real.abs_sin_le_one _
  have hcosn : ∀ s : ℝ, ‖cos ((t : ℂ) * s)‖ ≤ 1 := fun s => by rw [← ofReal_mul, ← ofReal_cos, norm_real]; exact Real.abs_cos_le_one _
  have hinvt : (1 / t) ^ (a - 1 / 2) * (1 / t) = t ^ (-a - 1 / 2) := by
    rw [one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]; congr 1; ring
  -- near `1`
  have b2 : ‖∫ s in c..1, f s * sin ((t : ℂ) * s)‖ ≤ 1 / (a + 1 / 2) * t ^ (-a - 1 / 2) := by
    have gi : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (a - 1 / 2)) volume c 1 := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - c) (b := 0) (r := a - 1 / 2) (by linarith)).comp_sub_left 1
      simpa using h
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by simp [ae_iff, measure_singleton]
    refine (intervalIntegral.norm_integral_le_of_norm_le hc1.le (g := fun s => (1 - s) ^ (a - 1 / 2)) ?_ gi).trans (le_of_eq ?_)
    · filter_upwards [hne] with s hs1 hs
      rw [norm_mul]
      calc _ ≤ (1 - s) ^ (a - 1 / 2) * 1 := by
            gcongr
            · exact Real.rpow_nonneg (by linarith [hs.2]) _
            · exact hw s (hc0.trans hs.1.le) (lt_of_le_of_ne hs.2 hs1) p _ (by rw [hpre]; linarith) (by linarith)
            · exact hsinn s
        _ = _ := mul_one _
    · have h := intervalIntegral.integral_comp_sub_left (a := c) (b := 1) (fun x : ℝ => x ^ (a - 1 / 2)) 1
      rw [h, sub_self, integral_rpow (Or.inl (by linarith)), show a - 1 / 2 + 1 = a + 1 / 2 by ring, Real.zero_rpow h1a.ne', sub_zero,
        show 1 - c = 1 / t by simp only [hc]; ring, one_div t, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, show -(a + 1 / 2) = -a - 1 / 2 by ring]
      ring
  -- away from `1`: by parts
  have hpos : ∀ s ∈ uIcc 0 c, 0 ≤ s ∧ s < 1 ∧ 0 < 1 - s ^ 2 := fun s hs => by
    rw [uIcc_of_le hc0] at hs
    have h1 := hs.2.trans_lt hc1
    exact ⟨hs.1, h1, by nlinarith [hs.1]⟩
  set f' : ℝ → ℂ := fun s => p * ((1 - s ^ 2 : ℝ) : ℂ) ^ (p - 1) * (-2 * s) with hf'
  have hfd : ∀ s ∈ uIcc 0 c, HasDerivAt f (f' s) s := fun s hs => by
    obtain ⟨-, -, h3⟩ := hpos s hs
    have ds : HasDerivAt (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ)) (-2 * s) s := by
      refine (((hasDerivAt_pow 2 s).const_sub 1).ofReal_comp).congr_deriv ?_
      push_cast; ring
    refine (((hasDerivAt_id ((1 - s ^ 2 : ℝ) : ℂ)).cpow_const (c := p) (ofReal_mem_slitPlane h3)).comp s ds).congr_deriv ?_
    simp only [id, hf']; ring
  have ht0c : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
  have hgd : ∀ s ∈ uIcc 0 c, HasDerivAt (fun s : ℝ => -(cos ((t : ℂ) * s) / t)) (sin ((t : ℂ) * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) * s) t s := by simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (t : ℂ)
    refine ((((Complex.hasDerivAt_cos _).comp s h1).div_const (t : ℂ)).neg).congr_deriv ?_
    field_simp
  have hf'c : ContinuousOn f' (uIcc 0 c) := by
    refine (continuousOn_const.mul ?_).mul (by fun_prop)
    exact ContinuousOn.cpow_const (by fun_prop) fun s hs => ofReal_mem_slitPlane (hpos s hs).2.2
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hfd hgd hf'c.intervalIntegrable ((by fun_prop : Continuous fun s : ℝ => sin ((t : ℂ) * s)).intervalIntegrable _ _)
  have b1 : ‖∫ s in (0 : ℝ)..c, f s * sin ((t : ℂ) * s)‖ ≤ (2 + 2 * (|N| + 1) / (1 / 2 - a)) * t ^ (-a - 1 / 2) := by
    rw [hparts]
    have hcm : c ∈ uIcc 0 c := right_mem_uIcc
    have e1 : ‖f c * -(cos ((t : ℂ) * c) / t)‖ ≤ t ^ (-a - 1 / 2) := by
      rw [norm_mul, norm_neg, norm_div, norm_real, Real.norm_of_nonneg ht0.le, ← hinvt]
      have h3 := hw c hc0 hc1 p (a - 1 / 2) (by rw [hpre]; linarith) (by linarith)
      rw [show 1 - c = 1 / t by simp only [hc]; ring] at h3
      gcongr
      exact hcosn c
    have e2 : ‖f 0 * -(cos ((t : ℂ) * ((0 : ℝ) : ℂ)) / t)‖ ≤ t ^ (-a - 1 / 2) := by
      have h3 : f 0 = 1 := by simp [hf]
      rw [h3, one_mul, norm_neg, norm_div, norm_real, Real.norm_of_nonneg ht0.le]
      calc _ ≤ 1 / t := by gcongr; exact hcosn 0
        _ = t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have gi : IntervalIntegrable (fun s : ℝ => 2 * (|N| + 1) / t * (1 - s) ^ (a - 3 / 2)) volume 0 c := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ?_)
      exact (by fun_prop : ContinuousOn (fun s : ℝ => 1 - s) _).rpow_const fun s hs => Or.inl (by have := (hpos s hs).2.1; linarith)
    have hd : ∀ s ∈ uIcc 0 c, HasDerivAt (fun s : ℝ => (1 - s) ^ (a - 1 / 2) / (1 / 2 - a)) ((1 - s) ^ (a - 3 / 2)) s := fun s hs => by
      have h3 : (1 : ℝ) - s ≠ 0 := by have := (hpos s hs).2.1; linarith
      refine ((((hasDerivAt_id s).const_sub 1).rpow_const (p := a - 1 / 2) (Or.inl h3)).div_const (1 / 2 - a)).congr_deriv ?_
      simp only [id]
      rw [show a - 1 / 2 - 1 = a - 3 / 2 by ring, div_eq_iff h2a.ne']; ring
    have hdi : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (a - 3 / 2)) volume 0 c :=
      ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun s : ℝ => 1 - s) _).rpow_const fun s hs => Or.inl (by have := (hpos s hs).2.1; linarith))
    have e3 : ‖∫ s in (0 : ℝ)..c, f' s * -(cos ((t : ℂ) * s) / t)‖ ≤ 2 * (|N| + 1) / (1 / 2 - a) * t ^ (-a - 1 / 2) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le hc0 (g := fun s => 2 * (|N| + 1) / t * (1 - s) ^ (a - 3 / 2)) (Eventually.of_forall fun s hs => ?_) gi).trans ?_
      · obtain ⟨h3, h4, -⟩ := hpos s (by rw [uIcc_of_le hc0]; exact ⟨hs.1.le, hs.2⟩)
        simp only [hf']
        rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_real, Real.norm_of_nonneg ht0.le]
        have h5 : ‖(-2 * s : ℂ)‖ ≤ 2 := by
          rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg h3]; linarith
        have h6 := hw s h3 h4 (p - 1) (a - 3 / 2) (by rw [sub_re, one_re, hpre]; linarith) (by linarith)
        calc _ ≤ (|N| + 1) * (1 - s) ^ (a - 3 / 2) * 2 * (1 / t) := by
              have : 0 ≤ (1 - s) ^ (a - 3 / 2) := Real.rpow_nonneg (by linarith) _
              gcongr; exact hcosn s
          _ = _ := by ring
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hdi, sub_zero, Real.one_rpow,
          show 1 - c = 1 / t by simp only [hc]; ring, ← hinvt]
        have h7 : 0 ≤ 2 * (|N| + 1) / t * (1 / (1 / 2 - a)) := by positivity
        calc _ = 2 * (|N| + 1) / (1 / 2 - a) * ((1 / t) ^ (a - 1 / 2) * (1 / t)) - 2 * (|N| + 1) / t * (1 / (1 / 2 - a)) := by ring
          _ ≤ _ := by linarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add e1 e2)) e3).trans (le_of_eq (by ring)))
  have hsplit : poissonS ν t = (∫ s in (0 : ℝ)..c, f s * sin ((t : ℂ) * s)) + ∫ s in c..1, f s * sin ((t : ℂ) * s) :=
    (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq (by ring)))

/-! ### `t^{−ν}𝐇_ν(t)` -/

/-- `t^{−ν}𝐇_ν(t) = t·g(t)`, `g` entire. -/
noncomputable def struveh (ν : ℂ) (t : ℝ) : ℂ := t * struveG0 ν t

theorem struveh_eq (ν : ℂ) {t : ℝ} (ht : 0 < t) : struveh ν t = (t : ℂ) ^ (-ν) * struveH ν t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [struveH_eq_G0 ν ht, ← mul_assoc, ← cpow_add _ _ ht0, show -ν + (ν + 1) = 1 by ring, cpow_one, struveh]

/-- The constant `2^{1−ν}/(√πΓ(ν+½))`. -/
noncomputable def struvehC (ν : ℂ) : ℂ := 2 * 2 ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))

theorem struveh_poisson {ν : ℂ} (hν : -1 / 2 < ν.re) {t : ℝ} (ht : 0 < t) : struveh ν t = struvehC ν * poissonS ν t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have e : (1 / 2 * (t : ℂ)) ^ ν = 2 ^ (-ν) * (t : ℂ) ^ ν := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_neg]
  have h1 : (t : ℂ) ^ (-ν) * (t : ℂ) ^ ν = 1 := by rw [← cpow_add _ _ ht0, neg_add_cancel, cpow_zero]
  rw [struveh_eq ν ht, dlmf_11_5_1 hν ht0, e, struvehC, poissonS]
  linear_combination (2 * 2 ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
    ∫ s in (0 : ℝ)..1, ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin ((t : ℂ) * s)) * h1

theorem continuous_struveh₂ : Continuous fun p : ℂ × ℝ => struveh p.1 p.2 := by
  have h1 : Continuous fun p : ℂ × ℝ => pseries (struveC p.1) (1 / 4 * (p.2 : ℂ) ^ 2) :=
    differentiable_pseries_struveC.continuous.comp (f := fun p : ℂ × ℝ => (p.1, 1 / 4 * (p.2 : ℂ) ^ 2)) (by fun_prop)
  have h2 : Continuous fun p : ℂ × ℝ => (1 / 2 : ℂ) ^ (p.1 + 1) := (by fun_prop : Continuous fun p : ℂ × ℝ => p.1 + 1).const_cpow (Or.inl (by norm_num))
  unfold struveh struveG0
  exact (by fun_prop : Continuous fun p : ℂ × ℝ => (p.2 : ℂ)).mul (h2.mul h1)

theorem differentiable_struveh (t : ℝ) : Differentiable ℂ fun ν => struveh ν t := by
  have h1 : Differentiable ℂ fun ν : ℂ => pseries (struveC ν) (1 / 4 * (t : ℂ) ^ 2) :=
    differentiable_pseries_struveC.comp (f := fun ν : ℂ => (ν, 1 / 4 * (t : ℂ) ^ 2)) (by fun_prop)
  have h2 : Differentiable ℂ fun ν : ℂ => (1 / 2 : ℂ) ^ (ν + 1) := fun ν => (differentiableAt_id.add_const 1).const_cpow (Or.inl (by norm_num))
  exact (h2.mul h1).const_mul _

theorem continuous_struvehC : Continuous struvehC := by
  have h1 : Continuous fun ν : ℂ => (Gamma (ν + 1 / 2))⁻¹ := Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop : Continuous fun ν : ℂ => ν + 1 / 2)
  have h2 : Continuous fun ν : ℂ => (2 : ℂ) ^ (-ν) := (by fun_prop : Continuous fun ν : ℂ => -ν).const_cpow (Or.inl two_ne_zero)
  have h3 : struvehC = fun ν => 2 * (2 : ℂ) ^ (-ν) * (((√π : ℝ) : ℂ))⁻¹ * (Gamma (ν + 1 / 2))⁻¹ := funext fun ν => by rw [struvehC, div_eq_mul_inv, mul_inv]; ring
  rw [h3]; exact ((continuous_const.mul h2).mul continuous_const).mul h1

/-- `|t^{−ν}𝐇_ν(t)| ≤ C` for `t ≤ 1`, `≤ Ct^{−a−½}` for `t ≥ 1`, uniformly for `ℜν ≥ a`, `|ν| ≤ N`. -/
theorem exists_struveh_bound {a : ℝ} (ha : -1 / 2 < a) (ha2 : a < 1 / 2) (N : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, a ≤ ν.re → ‖ν‖ ≤ N →
    (∀ t : ℝ, 0 < t → t ≤ 1 → ‖struveh ν t‖ ≤ C) ∧ ∀ t : ℝ, 1 ≤ t → ‖struveh ν t‖ ≤ C * t ^ (-a - 1 / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_poisson_decay ha ha2 N
  obtain ⟨C₂, h₂⟩ := (isCompact_closedBall (0 : ℂ) N).exists_bound_of_continuousOn continuous_struvehC.continuousOn
  obtain ⟨C₃, h₃⟩ := ((isCompact_closedBall (0 : ℂ) N).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn continuous_struveh₂.continuousOn
  refine ⟨max |C₃| (|C₂| * C₁), le_max_of_le_left (abs_nonneg _), fun ν hν hN => ⟨fun t h0 h1 => ?_, fun t ht => ?_⟩⟩
  · exact ((h₃ (ν, t) ⟨by simpa using hN, h0.le, h1⟩).trans (le_abs_self _)).trans (le_max_left _ _)
  · have ht0 : 0 < t := by linarith
    rw [struveh_poisson (by linarith) ht0, norm_mul]
    calc _ ≤ |C₂| * (C₁ * t ^ (-a - 1 / 2)) := by
          gcongr
          · exact (h₂ ν (by simpa using hN)).trans (le_abs_self _)
          · exact h₁ ν hν hN t ht
      _ = |C₂| * C₁ * t ^ (-a - 1 / 2) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The dominating function. -/
noncomputable def prodDom (C r t : ℝ) : ℝ := if t ≤ 1 then C else C * t ^ r

theorem integrableOn_prodDom (C : ℝ) {r : ℝ} (hr : r < -1) : IntegrableOn (prodDom C r) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_const (C := C) (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)).congr_fun (fun t ht => (ite_eq_left ht.2).symm) measurableSet_Ioc
  · have h : IntegrableOn (fun t : ℝ => C * t ^ r) (Ioi 1) := (integrableOn_Ioi_rpow_of_lt hr one_pos).const_mul C
    exact h.congr_fun (fun t ht => (ite_eq_right (not_le.2 ht)).symm) measurableSet_Ioi

/-- Exponents `a < min(ℜμ, ½)`, `b < min(ℜν, ½)`, above `−½`, with `a + b > 0`. -/
theorem exists_struve_exponents {x y : ℝ} (hx : 0 < x) (hy : -1 / 2 < y) (hxy : 0 < x + y) : ∃ a b : ℝ, -1 / 2 < a ∧ a < 1 / 2 ∧ a < x ∧ -1 / 2 < b ∧ b < 1 / 2 ∧ b < y ∧
    0 < a + b := by
  set X := min x (1 / 2)
  set Y := min y (1 / 2)
  have hX : 0 < X := by positivity
  have hY : -1 / 2 < Y := lt_min hy (by norm_num)
  have hXY : 0 < X + Y := by
    simp only [X, Y]
    rcases min_choice x (1 / 2) with h1 | h1 <;> rcases min_choice y (1 / 2) with h2 | h2 <;> rw [h1, h2] <;> linarith
  have hX2 : X ≤ x := min_le_left _ _
  have hX3 : X ≤ 1 / 2 := min_le_right _ _
  have hY2 : Y ≤ y := min_le_left _ _
  have hY3 : Y ≤ 1 / 2 := min_le_right _ _
  set ε := min ((X + Y) / 4) (min (X / 2) ((Y + 1 / 2) / 2))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have e1 : ε ≤ (X + Y) / 4 := min_le_left _ _
  have e2 : ε ≤ X / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ (Y + 1 / 2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨X - ε, Y - ε, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Domination of the product, locally uniform in `ν`. -/
theorem prod_dominated {μ : ℂ} (hμ : 0 < μ.re) {ν₀ : ℂ} (h1 : -1 / 2 < ν₀.re) (h2 : 0 < μ.re + ν₀.re) : ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ ν : ℂ, ‖ν - ν₀‖ ≤ δ → ∀ t ∈ Ioi (0 : ℝ), ‖struveh μ t * struveh ν t‖ ≤ g t := by
  obtain ⟨a, b, a1, a2, a3, b1, b2, b3, hab⟩ := exists_struve_exponents hμ h1 h2
  obtain ⟨C, hC, hc⟩ := exists_struveh_bound a1 a2 ‖μ‖
  obtain ⟨C', hC', hc'⟩ := exists_struveh_bound b1 b2 (‖ν₀‖ + (ν₀.re - b))
  refine ⟨ν₀.re - b, by linarith, prodDom (C * C') (-a - 1 / 2 + (-b - 1 / 2)), integrableOn_prodDom _ (by linarith), fun ν hν t ht => ?_⟩
  have ht0 : 0 < t := ht
  have hre : b ≤ ν.re := by
    have := (abs_re_le_norm (ν - ν₀)).trans hν
    rw [sub_re, abs_le] at this; linarith [this.1]
  have hn : ‖ν‖ ≤ ‖ν₀‖ + (ν₀.re - b) := by
    calc ‖ν‖ = ‖ν₀ + (ν - ν₀)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  obtain ⟨s1, s2⟩ := hc μ a3.le le_rfl
  obtain ⟨s3, s4⟩ := hc' ν hre hn
  rw [norm_mul, prodDom]
  split_ifs with h
  · exact mul_le_mul (s1 t ht0 h) (s3 t ht0 h) (norm_nonneg _) hC
  · push Not at h
    rw [Real.rpow_add ht0]
    calc _ ≤ C * t ^ (-a - 1 / 2) * (C' * t ^ (-b - 1 / 2)) := mul_le_mul (s2 t h.le) (s4 t h.le) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-! ### Parseval's formula -/

/-- `(1 − s²)^{ν−½}` on `(0, 1)`, `0` elsewhere. -/
noncomputable def poissonWt (ν : ℂ) : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator fun s => ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)

theorem measurable_poissonWt (ν : ℂ) : Measurable (poissonWt ν) := Measurable.indicator (by fun_prop) measurableSet_Ioo

theorem norm_poissonWt_sq (ν : ℂ) (s : ℝ) : ‖poissonWt ν s‖ ^ 2 = (Ioo (0 : ℝ) 1).indicator (fun s => (1 - s ^ 2) ^ (2 * ν.re - 1)) s := by
  rw [poissonWt]
  by_cases h : s ∈ Ioo (0 : ℝ) 1
  · have h2 : 0 < 1 - s ^ 2 := by nlinarith [h.1, h.2]
    rw [indicator_of_mem h, indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos h2, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    congr 1; simp; ring
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

theorem poissonWt_facts {ν : ℂ} (hν : 0 < ν.re) : IntegrableOn (poissonWt ν) (Ioi 0) ∧ MemLp (poissonWt ν) 2 (volume.restrict (Ioi 0)) := by
  have hsub : ∀ r : ℝ, -1 < r → IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ r) (Ioo 0 1) := fun r hr =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegrable_one_sub_sq_rpow hr)).mono_set Ioo_subset_Ioc_self
  constructor
  · refine Integrable.integrableOn ?_
    rw [poissonWt, integrable_indicator_iff measurableSet_Ioo]
    refine (hsub (ν.re - 1 / 2) (by linarith)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun s hs => ?_))
    rw [norm_cpow_eq_rpow_re_of_pos (by nlinarith [hs.1, hs.2])]; simp
  · refine MemLp.restrict _ ?_
    rw [memLp_two_iff_integrable_sq_norm (measurable_poissonWt ν).aestronglyMeasurable]
    simp_rw [norm_poissonWt_sq]
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hsub _ (by linarith)

theorem fourierSin_poissonWt (ν : ℂ) (t : ℝ) : dlmfFourierSin (poissonWt ν) t = ((√(2 / π) : ℝ) : ℂ) * poissonS ν t := by
  rw [dlmfFourierSin, poissonS, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 1
  have e : ∀ s : ℝ, poissonWt ν s * ((Real.sin (t * s) : ℝ) : ℂ) = (Ioo (0 : ℝ) 1).indicator (fun s => ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin ((t : ℂ) * s)) s := fun s => by
    rw [poissonWt]
    by_cases h : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h, indicator_of_mem h]; push_cast; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioo, show Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 from inter_eq_right.2 fun s hs => hs.1]

/-- The value. -/
noncomputable def struveProd (μ ν : ℂ) : ℂ := ((√π : ℝ) : ℂ) * Gamma (μ + ν) / (2 ^ (μ + ν) * Gamma (μ + ν + 1 / 2) * Gamma (μ + 1 / 2) * Gamma (ν + 1 / 2))

/-- `ℜμ, ℜν > 0`. -/
theorem integral_struveh_base {μ ν : ℂ} (hμ : 0 < μ.re) (hν : 0 < ν.re) : ∫ t in Ioi (0 : ℝ), struveh μ t * struveh ν t = struveProd μ ν := by
  have hπ := Real.pi_pos
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hπ)
  obtain ⟨f1, f2⟩ := poissonWt_facts hμ
  obtain ⟨g1, g2⟩ := poissonWt_facts hν
  have hP := dlmf_1_14_14 f1 f2 g1 g2
  simp_rw [fourierSin_poissonWt] at hP
  have h2 : ((√(2 / π) : ℝ) : ℂ) * √(2 / π) = 2 / π := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (Real.mul_self_sqrt (show 0 ≤ 2 / π by positivity))
    push_cast at h; exact h
  -- the right-hand side is a Beta integral
  have hR : ∫ t in Ioi (0 : ℝ), poissonWt μ t * poissonWt ν t = 1 / 2 * dlmfBeta (μ + ν) (1 / 2) := by
    have e : ∀ s : ℝ, poissonWt μ s * poissonWt ν s = (Ioo (0 : ℝ) 1).indicator (fun s => ((1 - s ^ 2 : ℝ) : ℂ) ^ ((μ + ν - 1 / 2) - 1 / 2) * 1) s := fun s => by
      rw [poissonWt, poissonWt]
      by_cases h : s ∈ Ioo (0 : ℝ) 1
      · have h3 : ((1 - s ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by nlinarith [h.1, h.2])
        rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h, ← cpow_add _ _ h3, mul_one]; congr 1; ring
      · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    simp_rw [e]
    rw [setIntegral_indicator measurableSet_Ioo, show Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 from inter_eq_right.2 fun s hs => hs.1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_poisson_cos_subst (μ + ν - 1 / 2) fun _ => 1,
      ← dlmf_5_12_2 (show 0 < (μ + ν).re by rw [add_re]; linarith) (by norm_num)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [one_mul]
    rw [show 2 * (μ + ν - 1 / 2) = 2 * (μ + ν) - 1 by ring, show (2 : ℂ) * (1 / 2) - 1 = 0 by norm_num, cpow_zero, mul_one]
  rw [hR] at hP
  have hL : ∫ t in Ioi (0 : ℝ), struveh μ t * struveh ν t = struvehC μ * struvehC ν * (π / 2) *
      ∫ t in Ioi (0 : ℝ), ((√(2 / π) : ℝ) : ℂ) * poissonS μ t * (((√(2 / π) : ℝ) : ℂ) * poissonS ν t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [struveh_poisson (by linarith) ht, struveh_poisson (by linarith) ht]
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have h3 : (π / 2 : ℂ) * (((√(2 / π) : ℝ) : ℂ) * √(2 / π)) = 1 := by rw [h2]; field_simp
    linear_combination (-(struvehC μ * struvehC ν * poissonS μ t * poissonS ν t)) * h3
  rw [hL, hP, struvehC, struvehC, dlmfBeta, struveProd, cpow_add _ _ two_ne_zero, cpow_neg, cpow_neg, show Gamma (1 / 2 : ℂ) = √π by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq] ]
  have hππ : ((√π : ℝ) : ℂ)⁻¹ * ((√π : ℝ) : ℂ)⁻¹ * π = 1 := by
    have h3 : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt hπ.le
    rw [← h3]; field_simp
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (Gamma (μ + ν) * ((√π : ℝ) : ℂ) * ((2 : ℂ) ^ μ)⁻¹ * ((2 : ℂ) ^ ν)⁻¹ * (Gamma (μ + 1 * 2⁻¹))⁻¹ * (Gamma (ν + 1 * 2⁻¹))⁻¹ *
    (Gamma (μ + ν + 1 * 2⁻¹))⁻¹) * hππ

/-! ### Continuation -/

theorem integral_struveh_of_pos {μ : ℂ} (hμ : 0 < μ.re) {ν : ℂ} (hν : -1 / 2 < ν.re) (h : 0 < μ.re + ν.re) :
    IntegrableOn (fun t => struveh μ t * struveh ν t) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), struveh μ t * struveh ν t = struveProd μ ν := by
  have hc : ∀ ν : ℂ, Continuous (struveh ν) := fun ν => continuous_struveh₂.comp (by fun_prop : Continuous fun t : ℝ => (ν, t))
  constructor
  · obtain ⟨δ, hδ, g, hg, hb⟩ := prod_dominated hμ hν h
    exact hg.mono' ((hc μ).mul (hc ν)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => hb ν (by simpa using hδ.le) t ht))
  · set m := max (-1 / 2) (-μ.re) with hm
    have hm0 : m < 0 := max_lt (by norm_num) (by linarith)
    have hmν : m < ν.re := max_lt hν (by linarith)
    have hmem : ∀ z : ℂ, m < z.re → -1 / 2 < z.re ∧ 0 < μ.re + z.re := fun z hz => ⟨(le_max_left _ _).trans_lt hz, by linarith [(le_max_right (-1 / 2) (-μ.re)).trans_lt hz]⟩
    have ho : IsOpen {z : ℂ | m < z.re} := isOpen_lt continuous_const continuous_re
    have hL : DifferentiableOn ℂ (fun ν => ∫ t in Ioi (0 : ℝ), struveh μ t * struveh ν t) {z : ℂ | m < z.re} :=
      differentiableOn_param_integral measurableSet_Ioi ho (fun ν => ((hc μ).mul (hc ν)).aestronglyMeasurable)
        (fun t _ => (differentiable_struveh t).const_mul _) fun ν₀ hν₀ => prod_dominated hμ (hmem ν₀ hν₀).1 (hmem ν₀ hν₀).2
    have hG1 : ∀ c : ℂ, Differentiable ℂ fun ν : ℂ => (Gamma (ν + c))⁻¹ := fun c => Complex.differentiable_one_div_Gamma.comp (by fun_prop)
    have hR : DifferentiableOn ℂ (struveProd μ) {z : ℂ | m < z.re} := fun z hz => by
      have e : struveProd μ = fun ν => ((√π : ℝ) : ℂ) * Gamma (μ + ν) * ((2 : ℂ) ^ (-(μ + ν)) * (Gamma (ν + (μ + 1 / 2)))⁻¹ * (Gamma (μ + 1 / 2))⁻¹ * (Gamma (ν + 1 / 2))⁻¹) :=
        funext fun ν => by
          rw [struveProd, cpow_neg, show ν + (μ + 1 / 2) = μ + ν + 1 / 2 by ring, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
      rw [e]
      have d1 : DifferentiableAt ℂ (fun ν : ℂ => Gamma (μ + ν)) z :=
        (Complex.differentiableAt_Gamma (μ + z) fun k hk => by
          have h1 := congrArg re hk
          have h2 := (hmem z hz).2
          simp only [add_re, neg_re, natCast_re] at h1
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]).comp z ((differentiableAt_const μ).add differentiableAt_id)
      have d2 : DifferentiableAt ℂ (fun ν : ℂ => (2 : ℂ) ^ (-(μ + ν))) z := (by fun_prop : DifferentiableAt ℂ (fun ν : ℂ => -(μ + ν)) z).const_cpow (Or.inl two_ne_zero)
      exact ((d1.const_mul _).mul (((d2.mul ((hG1 (μ + 1 / 2)) z)).mul_const _).mul ((hG1 (1 / 2)) z))).differentiableWithinAt
    have h1m : (1 : ℂ) ∈ {z : ℂ | m < z.re} := by simp only [mem_ofPred_eq, one_re]; linarith
    refine (hL.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hR.analyticOnNhd ho) (convex_halfSpace_re_gt m).isPreconnected h1m ?_ hmν
    filter_upwards [(isOpen_lt continuous_const continuous_re : IsOpen {z : ℂ | 0 < z.re}).mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with z hz
    exact integral_struveh_base hμ hz

/-- **DLMF 11.7.12**: `∫₀^∞ t^{−μ−ν}𝐇_μ(t)𝐇_ν(t)dt = √πΓ(μ+ν)/(2^{μ+ν}Γ(μ+ν+½)Γ(μ+½)Γ(ν+½))`, `ℜ(μ+ν) > 0`, `ℜμ > −½`, `ℜν > −½`; the integral
converges absolutely. -/
theorem dlmf_11_7_12 {μ ν : ℂ} (h : 0 < (μ + ν).re) (hμ : -1 / 2 < μ.re) (hν : -1 / 2 < ν.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-μ - ν) * struveH μ t * struveH ν t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-μ - ν) * struveH μ t * struveH ν t =
        ((√π : ℝ) : ℂ) * Gamma (μ + ν) / (2 ^ (μ + ν) * Gamma (μ + ν + 1 / 2) * Gamma (μ + 1 / 2) * Gamma (ν + 1 / 2)) := by
  rw [add_re] at h
  have e : ∀ t ∈ Ioi (0 : ℝ), struveh μ t * struveh ν t = (t : ℂ) ^ (-μ - ν) * struveH μ t * struveH ν t := fun t ht => by
    rw [struveh_eq μ ht, struveh_eq ν ht, show -μ - ν = -μ + -ν by ring, cpow_add _ _ (ofReal_ne_zero.2 (ne_of_gt ht))]; ring
  have key : IntegrableOn (fun t => struveh μ t * struveh ν t) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), struveh μ t * struveh ν t = struveProd μ ν := by
    by_cases h0 : 0 < μ.re
    · exact integral_struveh_of_pos h0 hν h
    · have h1 : 0 < ν.re := by push Not at h0; linarith
      obtain ⟨k1, k2⟩ := integral_struveh_of_pos h1 hμ (by linarith)
      simp_rw [mul_comm (struveh ν _)] at k1 k2
      refine ⟨k1, k2.trans ?_⟩
      rw [struveProd, struveProd, add_comm ν μ]; ring
  exact ⟨key.1.congr_fun e measurableSet_Ioi, by rw [← setIntegral_congr_fun measurableSet_Ioi e]; exact key.2⟩

end Azurite.DLMF
