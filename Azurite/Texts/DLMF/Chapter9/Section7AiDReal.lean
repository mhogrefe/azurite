/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7AiD

@[expose] public section

/-!
# DLMF §9.7(iii): the error of (9.7.6) on the positive axis

For real `a > 0` write `y = t³/3`, `D_n = cos y − ∑_{m<n} (−1)^m y^{2m}/(2m)!` and
`E_n = sin y − ∑_{m<n} (−1)^m y^{2m+1}/(2m+1)!`. Two integrations by parts
(`ibp_cos`, `ibp_sin`) give, for `n ≥ 1`,
`a ∫ e^{−at²} D_n + (1/(2a)) ∫ t² e^{−at²} D_{n−1} = −∫ e^{−at²} D_n (a + 1/t²)`,
so the normalized remainder of (9.7.6) at `x = a²` is
`−(2/(√π a^{1/2})) ∫_0^∞ e^{−at²} D_n(t³/3) (a + 1/t²) dt`. Since `(−1)ⁿ D_n ∈ [0, y^{2n}/(2n)!]`, the
`n`-th error is bounded by the first neglected term and has its sign (`dlmf_9_7_6_real`);
`n = 1` gives the second inequality of **9.7.15** (`dlmf_9_7_15_AiD`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

theorem tendsto_pow_mul_gauss_real (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_pow_mul_parisKernel k 0 (z := 2 * a) (by simp; linarith)
  rw [tendsto_zero_iff_norm_tendsto_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [gaussKernel_eq_paris, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp,
    re_neg_mul_sq, Complex.ofReal_re, norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem hasDerivAt_cube_div (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
  have h := (hasDerivAt_pow 3 t).div_const 3
  refine h.congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_gauss (a t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2)) (-2 * a * t * Real.exp (-a * t ^ 2)) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul (-a)).exp
  refine h.congr_deriv ?_
  push_cast; ring

/-- `|t · e^{−at²} E_m(y)| ≤ t^{2(3m+2)} e^{−at²}/(3^{2m+1} (2m+1)!)`. -/
theorem sin_integrand_le (m : ℕ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |t * Real.exp (-a * t ^ 2) * (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3))| ≤
      (1 / (3 ^ (2 * m + 1) * ((2 * m + 1)! : ℝ))) *
        (t ^ (2 * (3 * m + 2)) * Real.exp (-a * t ^ 2)) := by
  have hf : (0 : ℝ) < ((2 * m + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
  have hs := abs_sin_sub_sinPoly_le m (y := t ^ 3 / 3) (by positivity)
  calc t * Real.exp (-a * t ^ 2) * |Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)|
      ≤ t * Real.exp (-a * t ^ 2) * ((t ^ 3 / 3) ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
        rw [div_pow, ← pow_mul]
        field_simp
        ring

theorem integrableOn_cos_integrand (n j : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (2 * j) * Real.exp (-a * t ^ 2) *
      (Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3))) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_pow_mul_gauss_real (2 * (3 * n + j)) ha).const_mul
    (1 / (9 ^ n * ((2 * n)! : ℝ)))) (by unfold cosPoly; fun_prop : Continuous _).aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ (2 * j)),
    abs_of_pos (Real.exp_pos _)]
  exact saddle_integrand_le n j a ht0.le

theorem integrableOn_sin_integrand (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-a * t ^ 2) *
      (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3))) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_pow_mul_gauss_real (2 * (3 * m + 2)) ha).const_mul
    (1 / (3 ^ (2 * m + 1) * ((2 * m + 1)! : ℝ))))
    (by unfold sinPoly; fun_prop : Continuous _).aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact sin_integrand_le m a (le_of_lt ht)

/-- `|e^{−at²} D_{m+1}(y)/t²| ≤ t^{2(3m+2)} e^{−at²}/(9^{m+1} (2m+2)!)` for `t > 0`. -/
theorem cos_div_sq_integrand_le (m : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    |Real.exp (-a * t ^ 2) * (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) / t ^ 2| ≤
      (1 / (9 ^ (m + 1) * ((2 * (m + 1))! : ℝ))) *
        (t ^ (2 * (3 * m + 2)) * Real.exp (-a * t ^ 2)) := by
  have h := saddle_integrand_le (m + 1) 0 a ht.le
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < t ^ 2),
    div_le_iff₀ (by positivity)]
  calc Real.exp (-a * t ^ 2) * |Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)|
      = t ^ (2 * 0) * Real.exp (-a * t ^ 2) *
          |Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)| := by ring
    _ ≤ _ := h
    _ = _ := by ring

theorem integrableOn_cos_div_sq_integrand (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t ^ 2) *
      (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) / t ^ 2) (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ => Real.exp (-a * t ^ 2) *
      (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) / t ^ 2) (Ioi 0) :=
    ContinuousOn.div (by unfold cosPoly; fun_prop) (by fun_prop)
      (fun t ht => pow_ne_zero 2 (ne_of_gt ht))
  refine Integrable.mono' ((integrableOn_pow_mul_gauss_real (2 * (3 * m + 2)) ha).const_mul
    (1 / (9 ^ (m + 1) * ((2 * (m + 1))! : ℝ)))) (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact cos_div_sq_integrand_le m a ht

/-- **First integration by parts**: `∫ t² e^{−at²} D_m = 2a ∫ t e^{−at²} E_m`. -/
theorem ibp_cos (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * 1) * Real.exp (-a * t ^ 2) *
        (Real.cos (t ^ 3 / 3) - cosPoly m (t ^ 3 / 3)) =
      2 * a * ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t ^ 2) *
        (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)) := by
  set F : ℝ → ℝ := fun t => Real.exp (-a * t ^ 2) * (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3))
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (t ^ (2 * 1) * Real.exp (-a * t ^ 2) *
      (Real.cos (t ^ 3 / 3) - cosPoly m (t ^ 3 / 3)) - 2 * a * (t * Real.exp (-a * t ^ 2) *
        (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)))) t := by
    intro t _
    have hE := ((Real.hasDerivAt_sin (t ^ 3 / 3)).sub (hasDerivAt_sinPoly m (t ^ 3 / 3))).comp t
      (hasDerivAt_cube_div t)
    exact ((hasDerivAt_gauss a t).mul hE).congr_deriv
      (by simp only [Function.comp_apply, Pi.sub_apply]; ring)
  have hi := (integrableOn_cos_integrand m 1 ha).sub
    ((integrableOn_sin_integrand m ha).const_mul (2 * a))
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_gauss_real (2 * (3 * m + 2)) ha).const_mul
      (1 / (3 ^ (2 * m + 1) * ((2 * m + 1)! : ℝ)))
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h1 := sin_integrand_le m a (by linarith : (0 : ℝ) ≤ t)
    rw [Real.norm_eq_abs]
    refine le_trans ?_ h1
    have e1 : |F t| = Real.exp (-a * t ^ 2) * |Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)| := by
      simp only [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have e2 : |t * Real.exp (-a * t ^ 2) * (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3))| =
        t * (Real.exp (-a * t ^ 2) * |Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)|) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : (0 : ℝ) < t)]
      ring
    rw [e1, e2]
    have := mul_nonneg (Real.exp_pos (-a * t ^ 2)).le
      (abs_nonneg (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)))
    nlinarith
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (by fun_prop : Continuous F).continuousWithinAt hd hi hlim
  have hF0 : F 0 = 0 := by simp [F, sinPoly]
  rw [hF0, sub_zero, integral_sub (integrableOn_cos_integrand m 1 ha)
    ((integrableOn_sin_integrand m ha).const_mul (2 * a)), integral_const_mul] at h
  linarith

/-- **Second integration by parts**:
`∫ t e^{−at²} E_m = −(2a ∫ e^{−at²} D_{m+1} + ∫ e^{−at²} D_{m+1}/t²)`. -/
theorem ibp_sin (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t ^ 2) * (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)) =
      -(2 * a * (∫ t in Ioi (0 : ℝ), t ^ (2 * 0) * Real.exp (-a * t ^ 2) *
          (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3))) +
        ∫ t in Ioi (0 : ℝ), Real.exp (-a * t ^ 2) *
          (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) / t ^ 2) := by
  set C : ℝ := 9 ^ (m + 1) * ((2 * (m + 1))! : ℝ) with hC
  have hC0 : 0 < C := by have := Nat.factorial_pos (2 * (m + 1)); positivity
  have hA := integrableOn_cos_integrand (m + 1) 0 ha
  have hB := integrableOn_sin_integrand m ha
  have hQ := integrableOn_cos_div_sq_integrand m ha
  set A : ℝ → ℝ := fun t => t ^ (2 * 0) * Real.exp (-a * t ^ 2) *
    (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) with hAdef
  set B : ℝ → ℝ := fun t => t * Real.exp (-a * t ^ 2) *
    (Real.sin (t ^ 3 / 3) - sinPoly m (t ^ 3 / 3)) with hBdef
  set Q : ℝ → ℝ := fun t => Real.exp (-a * t ^ 2) *
    (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) / t ^ 2 with hQdef
  set G : ℝ → ℝ := fun t =>
    Real.exp (-a * t ^ 2) * (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) / t
  -- `e^{−at²} |D_{m+1}(y)| ≤ t^{6m+6}/C`
  have hD : ∀ t : ℝ, 0 ≤ t → Real.exp (-a * t ^ 2) *
      |Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)| ≤
        (1 / C) * (t ^ (2 * (3 * (m + 1) + 0)) * Real.exp (-a * t ^ 2)) := by
    intro t ht
    have h := saddle_integrand_le (m + 1) 0 a ht
    rw [mul_zero, pow_zero, one_mul] at h
    exact h
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (-(2 * a) * A t - B t - Q t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hE := ((Real.hasDerivAt_cos (t ^ 3 / 3)).sub (hasDerivAt_cosPoly m (t ^ 3 / 3))).comp t
      (hasDerivAt_cube_div t)
    have h := ((hasDerivAt_gauss a t).mul hE).div (hasDerivAt_id t) ht0
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, id_eq, A, B, Q]
    field_simp
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_gauss_real (2 * (3 * (m + 1) + 0)) ha).const_mul (1 / C)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (0 : ℝ) < t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht0,
      div_le_iff₀ ht0]
    refine (hD t ht0.le).trans ?_
    have : 0 ≤ (1 / C) * (t ^ (2 * (3 * (m + 1) + 0)) * Real.exp (-a * t ^ 2)) := by positivity
    nlinarith
  have hG0 : G 0 = 0 := by simp [G]
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    rw [ContinuousWithinAt, hG0]
    have hlim0 : Tendsto (fun t : ℝ => (1 / C) * t ^ (6 * m + 5)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := ((continuous_pow (6 * m + 5)).const_mul (1 / C)).tendsto (0 : ℝ)
      simp only [ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true,
        zero_pow, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rcases ht.eq_or_lt with h0 | h0
    · subst h0; simp [G]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos h0,
      div_le_iff₀ h0]
    refine (hD t h0.le).trans ?_
    have he : Real.exp (-a * t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hp : t ^ (2 * (3 * (m + 1) + 0)) = t ^ (6 * m + 5) * t := by ring
    rw [hp]
    have hX : 0 ≤ t ^ (6 * m + 5) * t := by positivity
    calc 1 / C * (t ^ (6 * m + 5) * t * Real.exp (-a * t ^ 2))
        ≤ 1 / C * (t ^ (6 * m + 5) * t * 1) := by gcongr
      _ = 1 / C * t ^ (6 * m + 5) * t := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd ((hA.const_mul _).sub hB |>.sub hQ) hlim
  have hAB : IntegrableOn (fun t => -(2 * a) * A t - B t) (Ioi 0) := (hA.const_mul _).sub hB
  rw [hG0, sub_zero, integral_sub (f := fun t => -(2 * a) * A t - B t) hAB hQ,
    integral_sub (f := fun t => -(2 * a) * A t) (hA.const_mul _) hB, integral_const_mul] at h
  have h' : ((-(2 * a) * ∫ t in Ioi (0 : ℝ), A t) - ∫ t in Ioi (0 : ℝ), B t) -
      ∫ t in Ioi (0 : ℝ), Q t = 0 := h
  show ∫ t in Ioi (0 : ℝ), B t = -(2 * a * (∫ t in Ioi (0 : ℝ), A t) + ∫ t in Ioi (0 : ℝ), Q t)
  linarith

/-! ### The remainder on the positive axis -/

theorem airySaddleJ_sub_real (n j : ℕ) {b : ℝ} (hb : 0 < b) :
    airySaddleJ j b - ∑ m ∈ Finset.range n, airySaddleTerm j m b =
      ((∫ t in Ioi (0 : ℝ), t ^ (2 * j) * Real.exp (-b * t ^ 2) *
        (Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3)) : ℝ) : ℂ) := by
  rw [airySaddleJ_sub_eq n j (by simpa using hb)]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_).trans
    (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun t : ℝ => t ^ (2 * j) * Real.exp (-b * t ^ 2) *
        (Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3))))
  rw [show (RCLike.ofReal (t ^ (2 * j) * Real.exp (-b * t ^ 2) *
      (Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3))) : ℂ) = ((t ^ (2 * j) * Real.exp (-b * t ^ 2) *
      (Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3)) : ℝ) : ℂ) from rfl]
  push_cast
  ring_nf

/-- The prefactor `x^{1/4} e^{−ξ}/(2√π)` of (9.7.6) on the positive axis. -/
noncomputable def airyAiDPref (x : ℝ) : ℝ := x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) / (2 * Real.sqrt π)

theorem airyAiDPref_pos {x : ℝ} (hx : 0 < x) : 0 < airyAiDPref x := by
  unfold airyAiDPref; have := Real.sqrt_pos.2 Real.pi_pos; positivity

theorem airyAiDRem_real {x : ℝ} (hx : 0 < x) (n : ℕ) :
    airyAiDRem n x = ((-Airy.AiD x / airyAiDPref x -
      ∑ k ∈ Finset.range n, (-1) ^ k * airyV k / airyXi x ^ k : ℝ) : ℂ) := by
  have hq : (x : ℂ) ^ (1 / 4 : ℂ) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow hx.le]; push_cast; ring
  have hq0 : 0 < x ^ (1 / 4 : ℝ) := by positivity
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  rw [airyAiDRem, airyZeta_ofReal hx, airyAiD_ofReal, hq, airyAiDPref, Real.exp_neg]
  push_cast
  have hq0' : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hsp' : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
  have hE : cexp (airyXi x : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- `2/(√π √a) · (a M_{3m+3} + M_{3m+2})/(9^{m+1} (2m+2)!) = −v_{m+1}/((2/3)a³)^{m+1}`, with
`M_k = Γ(k + 1/2)/(2 a^k √a)`. -/
theorem aiD_bound_eq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    2 / (Real.sqrt π * Real.sqrt a) * (a * ((1 / (9 ^ (m + 1) * ((2 * (m + 1))! : ℝ))) *
        (Real.Gamma (((3 * (m + 1) + 0 : ℕ) : ℝ) + 1 / 2) /
          (2 * a ^ (3 * (m + 1) + 0) * Real.sqrt a))) +
      (1 / (9 ^ (m + 1) * ((2 * (m + 1))! : ℝ))) *
        (Real.Gamma (((3 * m + 2 : ℕ) : ℝ) + 1 / 2) / (2 * a ^ (3 * m + 2) * Real.sqrt a))) =
      -airyV (m + 1) / (2 / 3 * a ^ 3) ^ (m + 1) := by
  set G := Real.Gamma (3 * m + 5 / 2) with hG
  have hG1 : Real.Gamma (((3 * (m + 1) + 0 : ℕ) : ℝ) + 1 / 2) = (3 * m + 5 / 2) * G := by
    rw [show (((3 * (m + 1) + 0 : ℕ) : ℝ) + 1 / 2) = (3 * m + 5 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hG2 : Real.Gamma (((3 * m + 2 : ℕ) : ℝ) + 1 / 2) = G := by
    rw [hG]; congr 1; push_cast; ring
  have hu : airyU (m + 1) = (3 * m + 5 / 2) * G /
      (Real.sqrt π * ((2 * (m + 1))! : ℝ) * (27 / 2) ^ (m + 1)) := by
    rw [airyU_eq_Gamma, ← hG1]; push_cast; ring_nf
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hf : (0 : ℝ) < ((2 * (m + 1))! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h6 : (1 : ℝ) - 6 * ((m + 1 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg; push_cast; intro h; linarith
  have hpow : (27 / 2 : ℝ) ^ (m + 1) * (2 * a ^ 3 / 3) ^ (m + 1) = 9 ^ (m + 1) * a ^ (3 * (m + 1)) := by
    rw [← mul_pow, show (27 / 2 : ℝ) * (2 * a ^ 3 / 3) = 9 * a ^ 3 by ring, mul_pow, ← pow_mul]
  rw [hG1, hG2, airyV, hu]
  field_simp
  rw [Real.sq_sqrt ha.le]
  push_cast
  linear_combination (G * (a * (2 * 3 * (m : ℝ) + 5) * a ^ (3 * m + 2) + 2 * a ^ (3 * (m + 1) + 0)) *
    (1 - 6 * ((m : ℝ) + 1))) * hpow

/-- **DLMF §9.7(iii)** for (9.7.6): for `x > 0` and `n ≥ 1`, writing
`Ai′(x) = −x^{1/4} e^{−ξ}/(2√π) (∑_{k<n} (−1)^k v_k/ξ^k + R_n)`, the error `R_n` is bounded in
magnitude by the first neglected term `(−1)ⁿ v_n/ξⁿ` and has its sign (`v_n < 0`):
`0 ≤ (−1)^{n+1} R_n ≤ −v_n/ξⁿ`. -/
theorem dlmf_9_7_6_real {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (-1) ^ (n + 1) * (-Airy.AiD x / airyAiDPref x -
        ∑ k ∈ Finset.range n, (-1) ^ k * airyV k / airyXi x ^ k) ∧
      (-1) ^ (n + 1) * (-Airy.AiD x / airyAiDPref x -
        ∑ k ∈ Finset.range n, (-1) ^ k * airyV k / airyXi x ^ k) ≤ -airyV n / airyXi x ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set a := Real.sqrt x with ha_def
  have ha : 0 < a := Real.sqrt_pos.2 hx
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  set R := -Airy.AiD x / airyAiDPref x -
    ∑ k ∈ Finset.range (m + 1), (-1) ^ k * airyV k / airyXi x ^ k with hRdef
  set C : ℝ := 9 ^ (m + 1) * ((2 * (m + 1))! : ℝ) with hC
  have hC0 : 0 < C := by have := Nat.factorial_pos (2 * (m + 1)); positivity
  -- the four integrals
  set I1 := ∫ t in Ioi (0 : ℝ), t ^ (2 * 0) * Real.exp (-a * t ^ 2) *
    (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) with hI1
  set I2 := ∫ t in Ioi (0 : ℝ), t ^ (2 * 1) * Real.exp (-a * t ^ 2) *
    (Real.cos (t ^ 3 / 3) - cosPoly m (t ^ 3 / 3)) with hI2
  set I4 := ∫ t in Ioi (0 : ℝ), Real.exp (-a * t ^ 2) *
    (Real.cos (t ^ 3 / 3) - cosPoly (m + 1) (t ^ 3 / 3)) / t ^ 2 with hI4
  have hRe : R = 2 / (Real.sqrt π * Real.sqrt a) * (a * I1 + I2 / (2 * a)) := by
    have hz : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
    have h := airyAiDRem_eq hz m
    rw [airyAiDRem_real hx, ofReal_cpow_half hx.le, ← ha_def, ofReal_cpow_half ha.le,
      airySaddleJ_sub_real (m + 1) 0 ha, airySaddleJ_sub_real m 1 ha, ← hRdef, ← hI1, ← hI2] at h
    exact_mod_cast h
  have hI2' : I2 = 2 * a * -(2 * a * I1 + I4) := by rw [hI2, ibp_cos m ha, ibp_sin m ha]
  have hR2 : R = -(2 / (Real.sqrt π * Real.sqrt a)) * (a * I1 + I4) := by
    rw [hRe, hI2']; field_simp; ring
  -- `I₁ = (−1)^{m+1} P₁`, `I₄ = (−1)^{m+1} P₄`
  set P1 := ∫ t in Ioi (0 : ℝ), t ^ (2 * 0) * Real.exp (-a * t ^ 2) * cosRem (m + 1) (t ^ 3 / 3)
  set P4 := ∫ t in Ioi (0 : ℝ), Real.exp (-a * t ^ 2) * cosRem (m + 1) (t ^ 3 / 3) / t ^ 2
  have hIP1 : I1 = (-1) ^ (m + 1) * P1 := by
    rw [hI1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [cos_sub_cosPoly_eq]; ring
  have hIP4 : I4 = (-1) ^ (m + 1) * P4 := by
    rw [hI4, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [cos_sub_cosPoly_eq]; ring
  have hsq : ((-1 : ℝ) ^ (m + 1)) * ((-1) ^ (m + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hfinal : (-1) ^ (m + 1 + 1) * R = 2 / (Real.sqrt π * Real.sqrt a) * (a * P1 + P4) := by
    rw [hR2, hIP1, hIP4, pow_succ]
    linear_combination (2 / (Real.sqrt π * Real.sqrt a) * (a * P1 + P4)) * hsq
  -- integrability and bounds of the `P` integrands
  have hrem : ∀ t : ℝ, 0 ≤ t → 0 ≤ cosRem (m + 1) (t ^ 3 / 3) ∧
      t ^ (2 * 0) * Real.exp (-a * t ^ 2) * cosRem (m + 1) (t ^ 3 / 3) ≤
        (1 / C) * (t ^ (2 * (3 * (m + 1) + 0)) * Real.exp (-a * t ^ 2)) := by
    intro t ht
    have hb := (taylor_bounds m (t ^ 3 / 3) (by positivity)).1
    refine ⟨hb.1, ?_⟩
    have h := saddle_integrand_le (m + 1) 0 a ht
    rw [cos_sub_cosPoly_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hb.1] at h
    exact h
  have hP1i : IntegrableOn (fun t : ℝ => t ^ (2 * 0) * Real.exp (-a * t ^ 2) *
      cosRem (m + 1) (t ^ 3 / 3)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_cos_integrand (m + 1) 0 ha).const_mul
      ((-1) ^ (m + 1))) (fun t _ => ?_) measurableSet_Ioi
    rw [cos_sub_cosPoly_eq]
    linear_combination (t ^ (2 * 0) * Real.exp (-a * t ^ 2) * cosRem (m + 1) (t ^ 3 / 3)) * hsq
  have hP4i : IntegrableOn (fun t : ℝ => Real.exp (-a * t ^ 2) *
      cosRem (m + 1) (t ^ 3 / 3) / t ^ 2) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_cos_div_sq_integrand m ha).const_mul
      ((-1) ^ (m + 1))) (fun t _ => ?_) measurableSet_Ioi
    rw [cos_sub_cosPoly_eq]
    linear_combination (Real.exp (-a * t ^ 2) * cosRem (m + 1) (t ^ 3 / 3) / t ^ 2) * hsq
  have hP1 : 0 ≤ P1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le) (hrem t (le_of_lt ht)).1
  have hP4 : 0 ≤ P4 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    div_nonneg (mul_nonneg (by positivity) (hrem t (le_of_lt ht)).1) (by positivity)
  have hP1le : P1 ≤ (1 / C) * (Real.Gamma (((3 * (m + 1) + 0 : ℕ) : ℝ) + 1 / 2) /
      (2 * a ^ (3 * (m + 1) + 0) * Real.sqrt a)) := by
    rw [← gaussMoment_real ha, ← integral_const_mul]
    exact setIntegral_mono_on hP1i ((integrableOn_pow_mul_gauss_real _ ha).const_mul _)
      measurableSet_Ioi fun t ht => (hrem t (le_of_lt ht)).2
  have hP4le : P4 ≤ (1 / C) * (Real.Gamma (((3 * m + 2 : ℕ) : ℝ) + 1 / 2) /
      (2 * a ^ (3 * m + 2) * Real.sqrt a)) := by
    rw [← gaussMoment_real ha, ← integral_const_mul]
    refine setIntegral_mono_on hP4i ((integrableOn_pow_mul_gauss_real _ ha).const_mul _)
      measurableSet_Ioi fun t ht => ?_
    have h := cos_div_sq_integrand_le m a ht
    rw [cos_sub_cosPoly_eq, mul_left_comm, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul] at h
    exact (le_abs_self _).trans h
  rw [hfinal, airyXi_eq_sqrt hx, ← ha_def, ← aiD_bound_eq ha m]
  refine ⟨by positivity, ?_⟩
  gcongr

/-- **DLMF 9.7.15** (second inequality): `|Ai′(x)| ≤ x^{1/4} e^{−ξ}/(2√π) (1 + 7/(72ξ))`, `x > 0`. -/
theorem dlmf_9_7_15_AiD {x : ℝ} (hx : 0 < x) :
    |Airy.AiD x| ≤ airyAiDPref x * (1 + 7 / (72 * airyXi x)) := by
  have h := dlmf_9_7_6_real hx (le_refl 1)
  have hv : airyV 1 = -7 / 72 := by norm_num [airyV, airyU]
  have hv0 : airyV 0 = 1 := airyV_zero
  have hQ := airyAiDPref_pos hx
  have hξ := airyXi_pos hx
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, hv0, one_mul, div_one,
    hv] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  have hle : -Airy.AiD x / airyAiDPref x ≤ 1 + 7 / (72 * airyXi x) := by
    have : 7 / 72 / airyXi x = 7 / (72 * airyXi x) := by field_simp
    linarith
  have hge : 1 ≤ -Airy.AiD x / airyAiDPref x := by linarith
  have hneg : Airy.AiD x ≤ 0 := by
    have := (le_div_iff₀ hQ).1 hge; linarith
  rw [abs_of_nonpos hneg]
  have := (div_le_iff₀ hQ).1 hle
  linarith

end Azurite.DLMF
