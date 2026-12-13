/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section13
public import Azurite.Texts.DLMF.Chapter5.Section5
public import Azurite.Texts.DLMF.Chapter7.Section7Aux

@[expose] public section

/-!
# DLMF 7.7.13–7.7.14: Mellin–Barnes integrals for `f` and `g`

As DLMF indicates, take Mellin transforms (§1.14(iv)) and use 7.7.10, 7.7.11, 5.12.1.

* With `t = s²`, `f(x) = (√2/π) ∫_0^∞ e^{−πx²u²/2}/(u⁴+1) du` and `g(x)` the same with `u²` in
  the numerator (`fresnelInt_real`). The Mellin transform in `x` is computed by Fubini, a Gamma
  integral in `x` (`integral_cpow_gauss`) and a Beta integral in `u` (`integral_cpow_div_pow_four`).
* In the variable `ζ = π²x⁴/16` (`mellin_comp_rpow`, `mellin_comp_mul_left`) and with Legendre's
  duplication formula this is `(2π)^{−3/2} Γ(s)Γ(s+½)Γ(s+¾)Γ(¼−s)`, resp.
  `(2π)^{−3/2} Γ(s)Γ(s+½)Γ(s+¼)Γ(¾−s)`.
* Mellin inversion (`dlmf_1_14_35`) gives 7.7.13–7.7.14 for `z > 0`; the Mellin–Barnes integral
  is holomorphic in `ζ` on the slit plane (as in 5.13.1), so the identities continue to
  `|ph z| < π/4`, where `ζ = π²z⁴/16` stays in the slit plane.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-! ### The Gamma and Beta integrals -/

theorem ofReal_mul_cpow_eq {x : ℝ} (hx : 0 < x) (c : ℂ) :
    (x : ℂ) * (x : ℂ) ^ c = (x : ℂ) ^ (c + 1) := by
  rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one, mul_comm]

theorem ofReal_pow_cpow_eq {x : ℝ} (hx : 0 < x) (n : ℕ) (c : ℂ) :
    ((x ^ n : ℝ) : ℂ) ^ c = (x : ℂ) ^ ((n : ℂ) * c) := by
  rw [ofReal_cpow_eq_exp (pow_pos hx n), ofReal_cpow_eq_exp hx, Real.log_pow]
  push_cast
  ring_nf

/-- `∫_0^∞ x^{w−1} e^{−bx²} dx = ½ (1/b)^{w/2} Γ(w/2)` for `b > 0`, `ℜw > 0`. -/
theorem integral_cpow_gauss {w : ℂ} (hw : 0 < w.re) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) * cexp (-(b * (x : ℂ) ^ 2)) =
      1 / 2 * (1 / (b : ℂ)) ^ (w / 2) * Gamma (w / 2) := by
  have hw2 : 0 < (w / 2).re := by simpa using half_pos hw
  have h := integral_comp_rpow_Ioi
    (fun y : ℝ => (1 / 2 : ℂ) * ((y : ℂ) ^ (w / 2 - 1) * cexp (-(b * y))))
    (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi hw2 hb] at h
  rw [← mul_assoc] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  simp only [abs_two, real_smul]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, ofReal_pow_cpow_eq hx' 2]
  push_cast
  rw [show (x : ℂ) ^ (w - 1) = (x : ℂ) * (x : ℂ) ^ ((2 : ℂ) * (w / 2 - 1)) by
    rw [ofReal_mul_cpow_eq hx']; congr 1; ring]
  ring

/-- `∫_0^∞ u^{k−w}/(u⁴+1) du = ¼ Γ((k+1−w)/4) Γ((3−k+w)/4)` (`u⁴ = v`, 5.12.3). -/
theorem integral_cpow_div_pow_four {k : ℕ} {w : ℂ} (h1 : 0 < ((k + 1 - w) / 4).re)
    (h2 : 0 < ((3 - k + w) / 4).re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((k : ℂ) - w) / ((u : ℂ) ^ 4 + 1) =
      1 / 4 * (Gamma ((k + 1 - w) / 4) * Gamma ((3 - k + w) / 4)) := by
  set a : ℂ := (k + 1 - w) / 4
  set b : ℂ := (3 - k + w) / 4
  have hab : a + b = 1 := by simp only [a, b]; ring
  have h := integral_comp_rpow_Ioi
    (fun v : ℝ => (1 / 4 : ℂ) * ((v : ℂ) ^ (a - 1) / (1 + (v : ℂ)) ^ (a + b)))
    (four_ne_zero : (4 : ℝ) ≠ 0)
  rw [integral_const_mul, dlmf_5_12_3 h1 h2, dlmfBeta, hab, Complex.Gamma_one, div_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  have h4 := pow_four_add_one_ne_zero u
  have h4' : (1 : ℂ) + (u : ℂ) ^ 4 ≠ 0 := by rw [add_comm]; exact h4
  simp only [real_smul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4), cpow_one, show (4 : ℝ) - 1 = 3 by norm_num,
    show (u : ℝ) ^ (3 : ℝ) = u ^ (3 : ℕ) by norm_cast,
    show (u : ℝ) ^ (4 : ℝ) = u ^ (4 : ℕ) by norm_cast, ofReal_pow_cpow_eq hu' 4]
  push_cast
  rw [show (u : ℂ) ^ ((k : ℂ) - w) = (u : ℂ) ^ 3 * (u : ℂ) ^ ((4 : ℂ) * (a - 1)) by
    rw [show (u : ℂ) ^ 3 = (u : ℂ) ^ (3 : ℂ) by norm_cast,
      ← cpow_add _ _ (ofReal_ne_zero.mpr hu'.ne')]
    congr 1; simp only [a]; ring]
  field_simp
  ring

/-- `u^{k−w}/(u⁴+1)` is integrable on `(0, ∞)` (`u⁴ = v`, the Beta integrand). -/
theorem integrableOn_cpow_div_pow_four {k : ℕ} {w : ℂ} (h1 : 0 < ((k + 1 - w) / 4).re)
    (h2 : 0 < ((3 - k + w) / 4).re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ ((k : ℂ) - w) / ((u : ℂ) ^ 4 + 1)) (Ioi 0) := by
  set a : ℂ := (k + 1 - w) / 4
  set b : ℂ := (3 - k + w) / 4
  have hab : a + b = 1 := by simp only [a, b]; ring
  have h := (integrableOn_Ioi_comp_rpow_iff'
    (fun v : ℝ => (v : ℂ) ^ (a - 1) / (1 + (v : ℂ)) ^ (a + b)) (four_ne_zero : (4 : ℝ) ≠ 0)).2
    (integrableOn_beta_Ioi h1 h2)
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) < u := hu
  have h4' : (1 : ℂ) + (u : ℂ) ^ 4 ≠ 0 := by rw [add_comm]; exact pow_four_add_one_ne_zero u
  simp only [real_smul]
  rw [hab, cpow_one, show (4 : ℝ) - 1 = 3 by norm_num,
    show (u : ℝ) ^ (3 : ℝ) = u ^ (3 : ℕ) by norm_cast,
    show (u : ℝ) ^ (4 : ℝ) = u ^ (4 : ℕ) by norm_cast, ofReal_pow_cpow_eq hu' 4]
  push_cast
  rw [show (u : ℂ) ^ ((k : ℂ) - w) = (u : ℂ) ^ 3 * (u : ℂ) ^ ((4 : ℂ) * (a - 1)) by
    rw [show (u : ℂ) ^ 3 = (u : ℂ) ^ (3 : ℂ) by norm_cast,
      ← cpow_add _ _ (ofReal_ne_zero.mpr hu'.ne')]
    congr 1; simp only [a]; ring]
  rw [add_comm (1 : ℂ)]
  ring

/-- `∫_0^∞ u^k e^{−πx²u²/2}/(u⁴+1) du`: `fresnelIntA` for `k = 0`, `fresnelIntB` for `k = 2`. -/
noncomputable def fresnelIntK (k : ℕ) (x : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ k * cexp (-(π / 2 * (x : ℂ) ^ 2) * u ^ 2) / ((u : ℂ) ^ 4 + 1)

theorem fresnelIntK_zero (x : ℝ) : fresnelIntK 0 x = fresnelIntA x := by
  simp [fresnelIntK, fresnelIntA]

theorem fresnelIntK_two (x : ℝ) : fresnelIntK 2 x = fresnelIntB x := rfl

/-- **The Mellin transform** of `fresnelIntK k` (`k ≤ 2`) for `0 < ℜw < k + 1`:
`½ (2/π)^{w/2} Γ(w/2) · ¼ Γ((k+1−w)/4) Γ((3−k+w)/4)`. -/
theorem mellin_fresnelIntK {k : ℕ} (hk : k ≤ 2) {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < k + 1) :
    MellinConvergent (fresnelIntK k) w ∧ mellin (fresnelIntK k) w =
      1 / 2 * (2 / (π : ℂ)) ^ (w / 2) * Gamma (w / 2) *
        (1 / 4 * (Gamma ((k + 1 - w) / 4) * Gamma ((3 - k + w) / 4))) := by
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have h1 : 0 < ((k + 1 - w) / 4).re := by
    simp only [div_re, sub_re, add_re, natCast_re, one_re]; norm_num; linarith
  have h2 : 0 < ((3 - k + w) / 4).re := by
    simp only [div_re, add_re, sub_re, natCast_re]; norm_num; linarith
  set σ := w.re
  set μ := volume.restrict (Ioi (0 : ℝ))
  set F : ℝ → ℝ → ℂ := fun x u => (x : ℂ) ^ (w - 1) *
    ((u : ℂ) ^ k * cexp (-(π / 2 * (x : ℂ) ^ 2) * u ^ 2) / ((u : ℂ) ^ 4 + 1)) with hF
  -- the inner (Gaussian) integral
  have hinner : ∀ u : ℝ, 0 < u → ∫ x in Ioi (0 : ℝ), F x u =
      1 / 2 * (2 / (π : ℂ)) ^ (w / 2) * Gamma (w / 2) *
        ((u : ℂ) ^ ((k : ℂ) - w) / ((u : ℂ) ^ 4 + 1)) := by
    intro u hu
    have hb : 0 < π / 2 * u ^ 2 := by positivity
    have hpt : ∀ x : ℝ, F x u = (u : ℂ) ^ k / ((u : ℂ) ^ 4 + 1) *
        ((x : ℂ) ^ (w - 1) * cexp (-(((π / 2 * u ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2))) := by
      intro x
      simp only [hF]
      rw [show -(π / 2 * (x : ℂ) ^ 2) * (u : ℂ) ^ 2 = -(((π / 2 * u ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) by
        push_cast; ring]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_cpow_gauss hw0 hb]
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    have hpow : (1 / ((π / 2 * u ^ 2 : ℝ) : ℂ)) ^ (w / 2) =
        (2 / (π : ℂ)) ^ (w / 2) * (u : ℂ) ^ (-w) := by
      rw [show (1 / ((π / 2 * u ^ 2 : ℝ) : ℂ)) = ((2 / π : ℝ) : ℂ) * (((u ^ 2)⁻¹ : ℝ) : ℂ) by
        push_cast; field_simp, mul_cpow_ofReal_nonneg (by positivity) (by positivity),
        ofReal_cpow_eq_exp (by positivity : (0 : ℝ) < (u ^ 2)⁻¹), ofReal_cpow_eq_exp hu,
        Real.log_inv, Real.log_pow]
      push_cast
      congr 2
      ring
    have hsplit : (u : ℂ) ^ ((k : ℂ) - w) = (u : ℂ) ^ k * (u : ℂ) ^ (-w) := by
      rw [sub_eq_add_neg, cpow_add _ _ hu0, cpow_natCast]
    rw [hpow, hsplit]
    ring
  -- integrability on the product
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    (by simp only [hF, Function.uncurry_def]; fun_prop :
      Measurable (Function.uncurry F)).aestronglyMeasurable
  have hnorm : ∀ x u : ℝ, 0 < x → 0 < u → ‖F x u‖ =
      u ^ k / (u ^ 4 + 1) * (x ^ (σ - 1) * Real.exp (-(π / 2 * u ^ 2) * x ^ (2 : ℝ))) := by
    intro x u hx hu
    simp only [hF]
    rw [norm_mul, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_pow_four_add_one,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, Complex.norm_exp,
      show -(π / 2 * (x : ℂ) ^ 2) * (u : ℂ) ^ 2 = ((-(π / 2 * u ^ 2) * x ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ofReal_re, Real.rpow_two]
    simp only [sub_re, one_re, σ]
    ring
  have hint : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_), ?_⟩
    · have hu' : (0 : ℝ) < u := hu
      have hb : 0 < π / 2 * u ^ 2 := by positivity
      refine (((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < σ - 1) two_pos
        hb).const_mul (u ^ k / (u ^ 4 + 1)))).mono'
        (by simp only [hF, Function.uncurry_apply_pair]; fun_prop :
          Measurable fun x : ℝ => Function.uncurry F (x, u)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
      rw [Function.uncurry_apply_pair, hnorm x u hx hu']
    · have hC : ∀ u : ℝ, 0 < u → ∫ x in Ioi (0 : ℝ), ‖Function.uncurry F (x, u)‖ =
          1 / 2 * Real.Gamma (σ / 2) * (π / 2) ^ (-σ / 2) * ‖(u : ℂ) ^ ((k : ℂ) - σ) /
            ((u : ℂ) ^ 4 + 1)‖ := by
        intro u hu
        have hb : 0 < π / 2 * u ^ 2 := by positivity
        rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
          rw [Function.uncurry_apply_pair, hnorm x u hx hu]), integral_const_mul,
          _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hb, norm_div,
          norm_cpow_eq_rpow_re_of_pos hu, norm_pow_four_add_one]
        simp only [sub_re, natCast_re, ofReal_re]
        have hu2 : (u ^ 2) ^ (-σ / 2) = u ^ (-σ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; congr 1; push_cast; ring
        rw [show (σ - 1 + 1) / 2 = σ / 2 by ring, show -(σ - 1 + 1) / 2 = -σ / 2 by ring,
          Real.mul_rpow (by positivity) (by positivity), hu2, Real.rpow_sub hu,
          Real.rpow_natCast]
        rw [Real.rpow_neg hu.le]
        field_simp
      have hI := (integrableOn_cpow_div_pow_four (k := k) (w := (σ : ℂ)) (by simpa using h1)
        (by simpa using h2)).norm.const_mul (1 / 2 * Real.Gamma (σ / 2) * (π / 2) ^ (-σ / 2))
      refine hI.congr ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_))
      exact (hC u hu).symm
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (f := F) hint
  have hmel : ∀ x : ℝ, x ∈ Ioi (0 : ℝ) →
      (x : ℂ) ^ (w - 1) • fresnelIntK k x = ∫ u in Ioi (0 : ℝ), F x u := by
    intro x _
    rw [smul_eq_mul, fresnelIntK, ← integral_const_mul]
  constructor
  · refine hint.integral_prod_left.congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
    simp only [Function.uncurry_apply_pair]
    exact (hmel x hx).symm
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi hmel, hswap,
      setIntegral_congr_fun measurableSet_Ioi (fun u hu => hinner u hu), integral_const_mul,
      integral_cpow_div_pow_four h1 h2]

/-! ### The Mellin–Barnes kernels -/

/-- The kernel `Γ(s)Γ(s+½)Γ((3−k)/4+s)Γ((k+1)/4−s)` at `s = c + it` (`k = 0`: 7.7.13, `k = 2`:
7.7.14). -/
noncomputable def fresnelMB (k : ℕ) (c t : ℝ) : ℂ :=
  Gamma ((c : ℂ) + t * I) * Gamma ((c : ℂ) + t * I + 1 / 2) *
    Gamma ((3 - k) / 4 + ((c : ℂ) + t * I)) * Gamma ((k + 1) / 4 - ((c : ℂ) + t * I))

theorem continuous_fresnelMB {k : ℕ} (hk : k ≤ 2) {c : ℝ} (hc0 : 0 < c) (hc1 : c < (k + 1) / 4) :
    Continuous (fresnelMB k c) := by
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have e1 : 0 < ((c : ℂ)).re := by simpa using hc0
  have e2 : 0 < ((c : ℂ) + 1 / 2).re := by simp; linarith
  have e3 : 0 < ((3 - k) / 4 + (c : ℂ)).re := by simp; linarith
  have e4 : 0 < ((k + 1) / 4 - (c : ℂ)).re := by simp; linarith
  refine (((continuous_Gamma_line e1).mul ((continuous_Gamma_line e2).congr fun t => by
    ring_nf)).mul ((continuous_Gamma_line e3).congr fun t => by ring_nf)).mul
    (((continuous_Gamma_line e4).comp continuous_neg).congr fun t => ?_)
  simp only [Function.comp, ofReal_neg]; ring_nf

/-- `|Γ(s)Γ(s+½)Γ((3−k)/4+s)Γ((k+1)/4−s)| ≤ C e^{−(3π/2)|t|}` on `ℜs = c`. -/
theorem exists_bound_fresnelMB {k : ℕ} (hk : k ≤ 2) {c : ℝ} (hc0 : 0 < c) (hc1 : c < (k + 1) / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖fresnelMB k c t‖ ≤ C * Real.exp (-(3 * π / 2 * |t|)) := by
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have e1 : 0 < ((c : ℂ)).re := by simpa using hc0
  have e2 : 0 < ((c : ℂ) + 1 / 2).re := by simp; linarith
  have e3 : 0 < ((3 - k) / 4 + (c : ℂ)).re := by simp; linarith
  have e4 : 0 < ((k + 1) / 4 - (c : ℂ)).re := by simp; linarith
  have hε : (0 : ℝ) < π / 8 := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_Gamma_line e1 hε
  obtain ⟨C₂, hC₂, h₂⟩ := exists_bound_Gamma_line e2 hε
  obtain ⟨C₃, hC₃, h₃⟩ := exists_bound_Gamma_line e3 hε
  obtain ⟨C₄, hC₄, h₄⟩ := exists_bound_Gamma_line e4 hε
  refine ⟨C₁ * C₂ * C₃ * C₄, by positivity, fun t => ?_⟩
  have b2 := h₂ t
  rw [show (c : ℂ) + 1 / 2 + t * I = (c : ℂ) + t * I + 1 / 2 by ring] at b2
  have b3 := h₃ t
  rw [show (3 - (k : ℂ)) / 4 + c + t * I = (3 - k) / 4 + ((c : ℂ) + t * I) by ring] at b3
  have b4 := h₄ (-t)
  rw [show ((k : ℂ) + 1) / 4 - c + ((-t : ℝ) : ℂ) * I = (k + 1) / 4 - ((c : ℂ) + t * I) by
    push_cast; ring, abs_neg] at b4
  set E := Real.exp (-((π / 2 - π / 8) * |t|))
  have hE : E ^ 4 = Real.exp (-(3 * π / 2 * |t|)) := by
    simp only [E]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [fresnelMB, norm_mul, norm_mul, norm_mul, ← hE]
  calc ‖Gamma ((c : ℂ) + t * I)‖ * ‖Gamma ((c : ℂ) + t * I + 1 / 2)‖ *
        ‖Gamma ((3 - k) / 4 + ((c : ℂ) + t * I))‖ * ‖Gamma ((k + 1) / 4 - ((c : ℂ) + t * I))‖
      ≤ (C₁ * E) * (C₂ * E) * (C₃ * E) * (C₄ * E) := by
        gcongr
        · exact h₁ t
    _ = C₁ * C₂ * C₃ * C₄ * E ^ 4 := by ring

theorem integrable_fresnelMB {k : ℕ} (hk : k ≤ 2) {c : ℝ} (hc0 : 0 < c) (hc1 : c < (k + 1) / 4) :
    Integrable (fresnelMB k c) := by
  obtain ⟨C, -, hC⟩ := exists_bound_fresnelMB hk hc0 hc1
  exact ((integrable_exp_neg_mul_abs (c := 3 * π / 2) (by positivity)).const_mul C).mono'
    (continuous_fresnelMB hk hc0 hc1).aestronglyMeasurable (ae_of_all _ hC)

/-! ### The Mellin transform in `ζ = π²x⁴/16` -/

/-- The constant: `4 (2/√π)^{−4s} (√2/π) · ½ (2/π)^{2s} · ¼ · π^{−½} 2^{2s−1} = (2π)^{−3/2}`. -/
theorem mb_const (s : ℂ) :
    (4 : ℂ) * (((2 / √π : ℝ) : ℂ) ^ (-(4 * s)) * (((√2 / π : ℝ) : ℂ) *
      (1 / 2 * (2 / (π : ℂ)) ^ (4 * s / 2) * (1 / 4 * ((π : ℂ) ^ (-(1 / 2) : ℂ) *
        (2 : ℂ) ^ (2 * s - 1)))))) = (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hsp : 0 < √π := Real.sqrt_pos.2 hpi
  have e1 : ((2 / √π : ℝ) : ℂ) ^ (-(4 * s)) =
      cexp ((Real.log 2 - Real.log π / 2) * (-(4 * s))) := by
    rw [ofReal_cpow_eq_exp (by positivity), Real.log_div (by norm_num) hsp.ne',
      Real.log_sqrt hpi.le]
    congr 1; push_cast; ring
  have e2 : (2 / (π : ℂ)) ^ (4 * s / 2) = cexp ((Real.log 2 - Real.log π) * (4 * s / 2)) := by
    rw [show (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) by push_cast; rfl,
      ofReal_cpow_eq_exp (by positivity),
      Real.log_div (by norm_num) hpi.ne']
    congr 1; push_cast; ring
  have e3 : (π : ℂ) ^ (-(1 / 2) : ℂ) = cexp (Real.log π * (-(1 / 2))) :=
    ofReal_cpow_eq_exp hpi _
  have e4 : (2 : ℂ) ^ (2 * s - 1) = cexp (Real.log 2 * (2 * s - 1)) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, ofReal_cpow_eq_exp (by norm_num)]
  rw [e1, e2, e3, e4]
  have hexp : cexp ((Real.log 2 - Real.log π / 2) * (-(4 * s))) *
      cexp ((Real.log 2 - Real.log π) * (4 * s / 2)) * cexp (Real.log π * (-(1 / 2))) *
        cexp (Real.log 2 * (2 * s - 1)) = (((1 / (2 * √π)) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hpos : 0 < 1 / (2 * √π) := by positivity
    rw [← Real.exp_log hpos, ofReal_exp]
    congr 1
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hsp.ne',
      Real.log_sqrt hpi.le, Real.log_one]
    push_cast
    ring
  have hrpow : (2 * π) ^ (-(3 / 2) : ℝ) = √2 / (4 * π * √π) := by
    rw [Real.rpow_neg (by positivity), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul
        (by norm_num)]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linear_combination (-2 : ℝ) * h2
  rw [hrpow]
  calc (4 : ℂ) * (cexp ((Real.log 2 - Real.log π / 2) * (-(4 * s))) * (((√2 / π : ℝ) : ℂ) *
        (1 / 2 * cexp ((Real.log 2 - Real.log π) * (4 * s / 2)) * (1 / 4 *
          (cexp (Real.log π * (-(1 / 2))) * cexp (Real.log 2 * (2 * s - 1)))))))
      = (4 : ℂ) * ((√2 / π : ℝ) : ℂ) * (1 / 2) * (1 / 4) *
          (cexp ((Real.log 2 - Real.log π / 2) * (-(4 * s))) *
            cexp ((Real.log 2 - Real.log π) * (4 * s / 2)) * cexp (Real.log π * (-(1 / 2))) *
              cexp (Real.log 2 * (2 * s - 1))) := by ring
    _ = _ := by
        rw [hexp]
        have hsp0 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsp.ne'
        have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpi.ne'
        push_cast
        field_simp
        ring

/-- `h(2ζ^{1/4}/√π)` as a function of `ζ > 0`. -/
noncomputable def zetaComp (h : ℂ → ℂ) (ζ : ℝ) : ℂ := h ((2 / √π * ζ ^ (1 / 4 : ℝ) : ℝ) : ℂ)

/-- **The Mellin transform of `h(2ζ^{1/4}/√π)`** when `h(x) = (√2/π) fresnelIntK k x` for `x > 0`:
`(2π)^{−3/2} Γ(s)Γ(s+½)Γ((3−k)/4+s)Γ((k+1)/4−s)`, `0 < ℜs < (k+1)/4`. -/
theorem mellin_zetaComp {h : ℂ → ℂ} {k : ℕ} (hk : k ≤ 2)
    (hh : ∀ x : ℝ, 0 < x → h x = ((√2 / π : ℝ) : ℂ) * fresnelIntK k x) {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s.re < (k + 1) / 4) :
    MellinConvergent (zetaComp h) s ∧ mellin (zetaComp h) s =
      (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * (Gamma s * Gamma (s + 1 / 2) *
        Gamma ((3 - k) / 4 + s) * Gamma ((k + 1) / 4 - s)) := by
  set c : ℝ := 2 / √π with hcdef
  have hc : 0 < c := by positivity
  set hR : ℝ → ℂ := fun x => h x with hhR
  have h4s0 : 0 < (4 * s).re := by simp; linarith
  have h4s1 : (4 * s).re < k + 1 := by simp; linarith
  obtain ⟨hK1, hK2⟩ := mellin_fresnelIntK hk h4s0 h4s1
  have hconv : MellinConvergent hR (4 * s) := by
    have := hK1.const_smul ((√2 / π : ℝ) : ℂ)
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, hhR, hh x hx]
  have hmel : mellin hR (4 * s) = ((√2 / π : ℝ) : ℂ) * mellin (fresnelIntK k) (4 * s) := by
    rw [mellin, mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [smul_eq_mul, hhR, hh x hx]
    ring
  set g : ℝ → ℂ := fun y => hR (c * y) with hg
  have hcomp : zetaComp h = fun ζ : ℝ => g (ζ ^ (1 / 4 : ℝ)) := rfl
  have hdiv : s / ((1 / 4 : ℝ) : ℂ) = 4 * s := by push_cast; field_simp
  constructor
  · rw [hcomp, MellinConvergent.comp_rpow (f := g) (by norm_num : (1 / 4 : ℝ) ≠ 0), hdiv, hg,
      MellinConvergent.comp_mul_left (f := hR) hc]
    exact hconv
  · rw [hcomp, mellin_comp_rpow g, hdiv, hg, mellin_comp_mul_left hR _ hc, hmel, hK2,
      show (k + 1 - 4 * s) / 4 = (k + 1) / 4 - s by ring,
      show (3 - k + 4 * s) / 4 = (3 - k) / 4 + s by ring,
      show Gamma (4 * s / 2) = Gamma (2 * s) by congr 1; ring, dlmf_5_5_5 s,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), real_smul, smul_eq_mul, hcdef]
    have hk := mb_const s
    push_cast at hk ⊢
    linear_combination (Gamma s * Gamma (s + 1 / 2) * Gamma ((3 - k) / 4 + s) *
      Gamma ((k + 1) / 4 - s)) * hk

/-! ### Inversion for `x > 0` -/

theorem quartic_rpow {x : ℝ} (hx : 0 < x) :
    2 / √π * (π ^ 2 * x ^ 4 / 16) ^ (1 / 4 : ℝ) = x := by
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h4 : π ^ 2 * x ^ 4 / 16 = (√π * x / 2) ^ 4 := by
    have : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    rw [div_pow, mul_pow, show √π ^ 4 = (√π ^ 2) ^ 2 by ring, this]
    ring
  rw [h4, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  field_simp

/-- 7.7.13–7.7.14 in the generic form, for `x > 0` (Mellin inversion in `ζ = π²x⁴/16`). -/
theorem zetaComp_inversion {h : ℂ → ℂ} {k : ℕ} (hk : k ≤ 2)
    (hh : ∀ x : ℝ, 0 < x → h x = ((√2 / π : ℝ) : ℂ) * fresnelIntK k x) (hent : Differentiable ℂ h)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < (k + 1) / 4) {x : ℝ} (hx : 0 < x) :
    h x = (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ *
      ∫ t : ℝ, fresnelMB k c t * (((π ^ 2 * x ^ 4 / 16 : ℝ) : ℂ)) ^ (-((c : ℂ) + t * I))) := by
  set ζ : ℝ := π ^ 2 * x ^ 4 / 16 with hζdef
  have hζ : 0 < ζ := by positivity
  have hmel : ∀ t : ℝ, mellin (zetaComp h) ((c : ℂ) + t * I) =
      (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * fresnelMB k c t := by
    intro t
    rw [(mellin_zetaComp hk hh (s := (c : ℂ) + t * I) (by simpa using hc0)
      (by simpa using hc1)).2, fresnelMB]
  have hconv : MellinConvergent (zetaComp h) c :=
    (mellin_zetaComp hk hh (s := (c : ℂ)) (by simpa using hc0) (by simpa using hc1)).1
  have hvert : VerticalIntegrable (mellin (zetaComp h)) c := by
    refine ((integrable_fresnelMB hk hc0 hc1).const_mul
      (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)).congr (ae_of_all _ fun t => ?_)
    exact (hmel t).symm
  have hcont : ContinuousAt (zetaComp h) ζ :=
    (hent.continuous.continuousAt).comp (continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hζ.ne'))))
  have hinv := dlmf_1_14_35 hconv hvert hζ hcont
  have hx' : zetaComp h ζ = h x := by
    simp only [zetaComp, hζdef]
    rw [quartic_rpow hx]
  rw [← hx', hinv]
  simp_rw [hmel]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext t
  ring

/-! ### Holomorphy in `ζ` and continuation in `z` -/

/-- A Mellin–Barnes integral `∫ G(t) ζ^{−(c+it)} dt` with `|G(t)| ≤ C e^{−(3π/2)|t|}` is
holomorphic on the slit plane. -/
theorem differentiableOn_mb_of_bound {G : ℝ → ℂ} (hG : Continuous G) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t, ‖G t‖ ≤ C * Real.exp (-(3 * π / 2 * |t|))) (c : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t : ℝ, G t * z ^ (-((c : ℂ) + t * I))) slitPlane := by
  refine differentiableOn_integral_of_holo
    (F := fun z (t : ℝ) => G t * z ^ (-((c : ℂ) + t * I)))
    (F' := fun z (t : ℝ) => G t * ((-((c : ℂ) + t * I)) * z ^ (-((c : ℂ) + t * I) - 1)))
    (fun z hz => (hG.mul ((by fun_prop : Continuous fun t : ℝ => -((c : ℂ) + t * I)).const_cpow
      (Or.inl (slitPlane_ne_zero hz)))).aestronglyMeasurable)
    (fun z hz => (hG.mul ((by fun_prop : Continuous fun t : ℝ => -((c : ℂ) + t * I)).mul
      ((by fun_prop : Continuous fun t : ℝ => -((c : ℂ) + t * I) - 1).const_cpow
        (Or.inl (slitPlane_ne_zero hz))))).aestronglyMeasurable)
    fun z₀ hz₀ => ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_slitPlane z₀ hz₀
  set r := ρ / 4
  have hr : 0 < r := by positivity
  set K := Metric.closedBall z₀ (2 * r)
  have hKs : K ⊆ slitPlane := fun z hz => hball (by
    have := Metric.mem_closedBall.mp hz; rw [Metric.mem_ball]; simp only [r] at this; linarith)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨z₀, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨zm, hzm, hm⟩ := hKc.exists_isMinOn hKne (f := fun z => ‖z‖) continuous_norm.continuousOn
  set m := ‖zm‖
  have hm0 : 0 < m := norm_pos_iff.mpr (slitPlane_ne_zero (hKs hzm))
  set M := ‖z₀‖ + 2 * r
  refine ⟨r, hr, fun z hz => hKs (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith)) hz),
    fun t => C * (m ^ (-c) + M ^ (-c)) * Real.exp (-(π / 2 * |t|)),
    (integrable_exp_neg_mul_abs (by positivity)).const_mul _, ae_of_all _ fun t z hz => ?_,
    ae_of_all _ fun t z hz => ?_⟩
  · have hs := hKs hz
    have := ((hasDerivAt_id z).cpow_const (c := -((c : ℂ) + t * I)) hs).const_mul (G t)
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  · have hs := hKs hz
    have hz0 := slitPlane_ne_zero hs
    rw [norm_mul, norm_cpow_neg_line hz0]
    have hzn : m ≤ ‖z‖ := hm hz
    have hzM : ‖z‖ ≤ M := by
      have := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at this
      have := norm_le_insert' z z₀
      simp only [M]; linarith
    have hpow : ‖z‖ ^ (-c) ≤ m ^ (-c) + M ^ (-c) := by
      rcases le_total 0 (-c) with h | h
      · have := Real.rpow_le_rpow (norm_nonneg _) hzM h
        linarith [Real.rpow_nonneg hm0.le (-c)]
      · have := Real.rpow_le_rpow_of_nonpos hm0 hzn h
        linarith [Real.rpow_nonneg (hm0.le.trans (hzn.trans hzM)) (-c)]
    have harg : Real.exp (arg z * t) ≤ Real.exp (π * |t|) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)
    calc ‖G t‖ * (‖z‖ ^ (-c) * Real.exp (arg z * t))
        ≤ (C * Real.exp (-(3 * π / 2 * |t|))) * ((m ^ (-c) + M ^ (-c)) *
          Real.exp (π * |t|)) := by gcongr; exact hC t
      _ = C * (m ^ (-c) + M ^ (-c)) * Real.exp (-(π / 2 * |t|)) := by
          rw [show C * Real.exp (-(3 * π / 2 * |t|)) * ((m ^ (-c) + M ^ (-c)) *
              Real.exp (π * |t|)) = C * (m ^ (-c) + M ^ (-c)) *
              (Real.exp (-(3 * π / 2 * |t|)) * Real.exp (π * |t|)) by ring, ← Real.exp_add]
          congr 2
          ring

/-- `ζ = π²z⁴/16` lies in the slit plane for `|ℑz| < ℜz`. -/
theorem quartic_mem_slitPlane {z : ℂ} (hz : |z.im| < z.re) :
    (π : ℂ) ^ 2 * z ^ 4 / 16 ∈ slitPlane := by
  have hw := re_sq_of_abs_im_lt hz
  set w := z ^ 2
  have hw2 : w ^ 2 ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hb : w.im = 0
    · left
      rw [sq, Complex.mul_re, hb]
      nlinarith
    · right
      rw [sq, Complex.mul_im]
      intro h
      have : 2 * w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact hb h1
  have he : (π : ℂ) ^ 2 * z ^ 4 / 16 = ((π ^ 2 / 16 : ℝ) : ℂ) * w ^ 2 := by
    simp only [w]; push_cast; ring
  rw [he, Complex.mem_slitPlane_iff]
  rw [Complex.mem_slitPlane_iff] at hw2
  have hp : 0 < π ^ 2 / 16 := by positivity
  rcases hw2 with h | h
  · left; rw [re_ofReal_mul]; positivity
  · right; rw [im_ofReal_mul]; exact mul_ne_zero hp.ne' h

/-- 7.7.13–7.7.14 in the generic form, for `|ℑz| < ℜz` (identity theorem). -/
theorem barnes_continuation {h : ℂ → ℂ} {k : ℕ} (hk : k ≤ 2)
    (hh : ∀ x : ℝ, 0 < x → h x = ((√2 / π : ℝ) : ℂ) * fresnelIntK k x) (hent : Differentiable ℂ h)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < (k + 1) / 4) {z : ℂ} (hz : |z.im| < z.re) :
    h z = (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ *
      ∫ t : ℝ, fresnelMB k c t * ((π : ℂ) ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + t * I))) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fresnelMB hk hc0 hc1
  have hd := differentiableOn_mb_of_bound (continuous_fresnelMB hk hc0 hc1) hC0 hC c
  have hq : DifferentiableOn ℂ (fun z : ℂ => (π : ℂ) ^ 2 * z ^ 4 / 16) {z | |z.im| < z.re} :=
    (by fun_prop : Differentiable ℂ fun z : ℂ => (π : ℂ) ^ 2 * z ^ 4 / 16).differentiableOn
  have hcomp := hd.comp hq (fun z hz => quartic_mem_slitPlane hz)
  refine eqOn_of_seq isOpen_sector isPreconnected_sector hent.differentiableOn
    ((hcomp.const_mul _).const_mul _) (z₀ := 1) (by simp)
    (u := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) tendsto_one_add_inv_succ
    one_add_inv_succ_ne_one (fun n => ?_) hz
  have hx := one_add_inv_succ_pos n
  simp only [Function.comp_apply]
  rw [zetaComp_inversion hk hh hent hc0 hc1 hx]
  push_cast
  ring

theorem fresnelAuxF_eq_fresnelIntK {x : ℝ} (hx : 0 < x) :
    fresnelAuxF x = ((√2 / π : ℝ) : ℂ) * fresnelIntK 0 x := by
  rw [fresnelIntK_zero, (fresnelInt_real hx).1]
  have hs2 := sqrt_two_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

theorem fresnelAuxG_eq_fresnelIntK {x : ℝ} (hx : 0 < x) :
    fresnelAuxG x = ((√2 / π : ℝ) : ℂ) * fresnelIntK 2 x := by
  rw [fresnelIntK_two, (fresnelInt_real hx).2]
  have hs2 := sqrt_two_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **7.7.13**: `f(z) = ((2π)^{−3/2}/(2πi)) ∫_{c−i∞}^{c+i∞} ζ^{−s} Γ(s)Γ(s+½)Γ(s+¾)Γ(¼−s) ds`,
`ζ = π²z⁴/16`, `0 < c < ¼`, the path `s = c + it`, `ds = i dt`. DLMF states no condition on `z`;
the principal branch of `ζ^{−s}` requires `|ph z| < π/4` (and `z ≠ 0`). -/
theorem dlmf_7_7_13 {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π / 4) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / 4) :
    fresnelAuxF z = (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) / (2 * π * I) *
      ∫ t : ℝ, ((π : ℂ) ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + t * I)) *
        (Gamma ((c : ℂ) + t * I) * Gamma ((c : ℂ) + t * I + 1 / 2) *
          Gamma ((c : ℂ) + t * I + 3 / 4) * Gamma (1 / 4 - ((c : ℂ) + t * I))) * I := by
  have h := barnes_continuation (h := fresnelAuxF) (k := 0) (by norm_num)
    (fun x hx => fresnelAuxF_eq_fresnelIntK hx) differentiable_fresnelAuxF hc0 (by simpa using hc1)
    (abs_im_lt_re_of_abs_arg_lt hz0 hz)
  rw [h, integral_mul_const]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpt : ∀ t : ℝ, fresnelMB 0 c t * ((π : ℂ) ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + t * I)) =
      ((π : ℂ) ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + t * I)) *
        (Gamma ((c : ℂ) + t * I) * Gamma ((c : ℂ) + t * I + 1 / 2) *
          Gamma ((c : ℂ) + t * I + 3 / 4) * Gamma (1 / 4 - ((c : ℂ) + t * I))) := by
    intro t
    simp only [fresnelMB, Nat.cast_zero, sub_zero, zero_add]
    rw [show (3 : ℂ) / 4 + ((c : ℂ) + t * I) = (c : ℂ) + t * I + 3 / 4 by ring,
      show (1 : ℂ) / 4 = 1 / 4 from rfl]
    ring
  simp_rw [hpt]
  have key : ∀ K J : ℂ, K * ((2 * (π : ℂ))⁻¹ * J) = K / (2 * π * I) * (J * I) := by
    intro K J; field_simp
  exact key _ _

/-- **7.7.14**: `g(z) = ((2π)^{−3/2}/(2πi)) ∫_{c−i∞}^{c+i∞} ζ^{−s} Γ(s)Γ(s+½)Γ(s+¼)Γ(¾−s) ds`,
`ζ = π²z⁴/16`, `0 < c < ¾`, `|ph z| < π/4`. -/
theorem dlmf_7_7_14 {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π / 4) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 3 / 4) :
    fresnelAuxG z = (((2 * π) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) / (2 * π * I) *
      ∫ t : ℝ, ((π : ℂ) ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + t * I)) *
        (Gamma ((c : ℂ) + t * I) * Gamma ((c : ℂ) + t * I + 1 / 2) *
          Gamma ((c : ℂ) + t * I + 1 / 4) * Gamma (3 / 4 - ((c : ℂ) + t * I))) * I := by
  have h := barnes_continuation (h := fresnelAuxG) (k := 2) le_rfl
    (fun x hx => fresnelAuxG_eq_fresnelIntK hx) differentiable_fresnelAuxG hc0
    (by norm_num; linarith) (abs_im_lt_re_of_abs_arg_lt hz0 hz)
  rw [h, integral_mul_const]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpt : ∀ t : ℝ, fresnelMB 2 c t * ((π : ℂ) ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + t * I)) =
      ((π : ℂ) ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + t * I)) *
        (Gamma ((c : ℂ) + t * I) * Gamma ((c : ℂ) + t * I + 1 / 2) *
          Gamma ((c : ℂ) + t * I + 1 / 4) * Gamma (3 / 4 - ((c : ℂ) + t * I))) := by
    intro t
    simp only [fresnelMB, Nat.cast_ofNat]
    rw [show (3 - 2 : ℂ) / 4 + ((c : ℂ) + t * I) = (c : ℂ) + t * I + 1 / 4 by ring,
      show ((2 : ℂ) + 1) / 4 = 3 / 4 by ring]
    ring
  simp_rw [hpt]
  have key : ∀ K J : ℂ, K * ((2 * (π : ℂ))⁻¹ * J) = K / (2 * π * I) * (J * I) := by
    intro K J; field_simp
  exact key _ _

end Azurite.DLMF
