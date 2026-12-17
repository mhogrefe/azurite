/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Square
public import Azurite.Texts.DLMF.Chapter5.Section12

@[expose] public section

/-!
# DLMF 9.11.15

`∫_0^∞ t^{α−1} Ai²(t) dt = 2Γ(α)/(π^{1/2} 12^{(2α+5)/6} Γ(α/3 + 5/6))`, `ℜα > 0`.

Method. By `airyAi_sq_eq_sqInt` and `t² = xr`,
`Ai²(x) = (c/π)(√x/2) ∫_0^∞ r^{−1/2} Ai(c(1 + r)x) dr` (`c = 4^{1/3}`, `x > 0`). Fubini (the
integrand is nonnegative up to `|x^{α−1}| = x^{ℜα−1}`), the scaled Mellin transform 9.10.17
`∫_0^∞ x^{β−1}Ai(λx) dx = λ^{−β}Γ(β)/(3^{(β+2)/3}Γ(β/3 + 2/3))`, `β = α + 1/2`, and the beta
integral 5.12.3 `∫_0^∞ r^{−1/2}(1 + r)^{−β} dr = B(1/2, α)` give
`c^{1−β} Γ(α)/(2√π 3^{(2α+5)/6} Γ(α/3 + 5/6))`, which is the stated value since `c³ = 4`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- The Mellin transform of `Ai` (9.10.17), `A(β) = Γ(β)/(3^{(β+2)/3} Γ(β/3 + 2/3))`. -/
noncomputable def airyMellinA (β : ℂ) : ℂ :=
  Gamma β / ((3 : ℂ) ^ ((β + 2) / 3) * Gamma (β / 3 + 2 / 3))

theorem integrableOn_cpow_mul_airyAi_scale {β : ℂ} (hβ : 0 < β.re) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (β - 1) * (Airy.Ai (l * x) : ℂ)) (Ioi 0) := by
  obtain ⟨M, -, hM⟩ := expDecay_airyAi.bound 0
  have hI := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := β.re - 1) (by linarith)
    (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < l / 2)).const_mul M
  refine hI.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    have hx : (0 : ℝ) < x := hx
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_ofReal_cpow_const x (β - 1) (Or.inr hx.ne')).mul
      (continuous_ofReal.comp (continuous_airyAiReal.comp
        (continuous_const.mul continuous_id))).continuousAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx : (0 : ℝ) < x := hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_real, Real.norm_eq_abs, sub_re, one_re,
      Real.rpow_one]
    calc x ^ (β.re - 1) * |Airy.Ai (l * x)| ≤ x ^ (β.re - 1) * (M * Real.exp (-(l * x) / 2)) :=
          mul_le_mul_of_nonneg_left (hM _ (by simp; positivity)) (Real.rpow_pos_of_pos hx _).le
      _ = M * (x ^ (β.re - 1) * Real.exp (-(l / 2) * x)) := by ring_nf

/-- The scaled Mellin transform: `∫_0^∞ x^{β−1}Ai(lx) dx = l^{−β} A(β)`. -/
theorem mellin_airyAi_scale {β : ℂ} (hβ : 0 < β.re) {l : ℝ} (hl : 0 < l) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * (Airy.Ai (l * x) : ℂ) =
      (l : ℂ) ^ (-β) * airyMellinA β := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => ((u / l : ℝ) : ℂ) ^ (β - 1) * (Airy.Ai u : ℂ))
    0 hl
  simp only [mul_div_cancel_left₀ _ hl.ne', mul_zero] at h
  rw [h, airyMellinA, ← dlmf_9_10_17 hβ]
  have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have e : ∀ x ∈ Ioi (0 : ℝ), ((x / l : ℝ) : ℂ) ^ (β - 1) * (Airy.Ai x : ℂ) =
      ((l : ℂ) ^ (β - 1))⁻¹ * ((x : ℂ) ^ (β - 1) * (Airy.Ai x : ℂ)) := by
    intro x hx
    rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg (le_of_lt hx) (inv_nonneg.2 hl.le),
      ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hl.le]; exact Real.pi_pos.ne)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, Complex.real_smul]
  have hpow : (l : ℂ) ^ β = (l : ℂ) ^ (β - 1) * l := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring]
    rw [cpow_add _ _ hl0, cpow_one]
  rw [cpow_neg, hpow, mul_inv]
  push_cast
  ring

/-- Real scaling: `∫_0^∞ x^{s−1}φ(lx) dx = l^{−s} ∫_0^∞ u^{s−1}φ(u) du`. -/
theorem integral_rpow_mul_comp_mul {s l : ℝ} (hl : 0 < l) (φ : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * φ (l * x) =
      l ^ (-s) * ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * φ u := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => (u / l) ^ (s - 1) * φ u) 0 hl
  simp only [mul_div_cancel_left₀ _ hl.ne', mul_zero] at h
  rw [h, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : (0 : ℝ) < u := hu
  rw [Real.div_rpow hu.le hl.le, Real.rpow_neg hl.le, Real.rpow_sub hl, Real.rpow_one]
  have := (Real.rpow_pos_of_pos hl s).ne'
  field_simp

/-- For `x > 0`: `G(x) = (√x/2) ∫_0^∞ r^{−1/2} Ai(c(1 + r)x) dr` (`t² = xr`). -/
theorem sqInt_airyAi_eq {c x : ℝ} (hx : 0 < x) :
    sqInt c Airy.Ai x = Real.sqrt x / 2 *
      ∫ r in Ioi (0 : ℝ), r ^ (-(1 / 2) : ℝ) * Airy.Ai ((c * (1 + r)) * x) := by
  have h := integral_comp_mul_sq (c := 1 / x) (by positivity)
    (fun r => Airy.Ai ((c * (1 + r)) * x))
  have e : sqInt c Airy.Ai x = ∫ t in Ioi (0 : ℝ), Airy.Ai ((c * (1 + 1 / x * t ^ 2)) * x) := by
    unfold sqInt
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 1
    field_simp
  rw [e, h, Real.sqrt_div' 1 hx.le, Real.sqrt_one]
  have := Real.sqrt_pos.2 hx
  congr 1
  field_simp

/-! ### Fubini -/

/-- The integrand `r^{−1/2} x^{β−1} Ai(c(1 + r)x)` of the double integral. -/
noncomputable def airySqF (β : ℂ) (x r : ℝ) : ℂ :=
  ((r ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (β - 1) * (Airy.Ai ((airySqC * (1 + r)) * x) : ℂ))

theorem continuousOn_airySqF (β : ℂ) :
    ContinuousOn (Function.uncurry (airySqF β)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := hp
  have hp1 : (0 : ℝ) < p.1 := hp1
  have hp2 : (0 : ℝ) < p.2 := hp2
  refine ContinuousAt.continuousWithinAt ?_
  unfold Function.uncurry airySqF
  refine ((continuous_ofReal.continuousAt.comp ((Real.continuousAt_rpow_const _ _
    (Or.inl hp2.ne')).comp continuousAt_snd))).mul
    (((continuousAt_ofReal_cpow_const p.1 (β - 1) (Or.inr hp1.ne')).comp continuousAt_fst).mul ?_)
  exact (continuous_ofReal.comp (continuous_airyAiReal.comp (by fun_prop))).continuousAt

theorem integrable_airySqF {α : ℂ} (hα : 0 < α.re) :
    Integrable (Function.uncurry (airySqF (α + 1 / 2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set β := α + 1 / 2 with hβdef
  have hβ : 0 < β.re := by simp [β]; linarith
  have hc := airySqC_pos
  have hmeas : AEStronglyMeasurable (Function.uncurry (airySqF β))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact (continuousOn_airySqF β).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [integrable_prod_iff' hmeas]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr : (0 : ℝ) < r := hr
    simp only [Function.uncurry_apply_pair, airySqF]
    exact (integrableOn_cpow_mul_airyAi_scale hβ
      (by positivity : 0 < airySqC * (1 + r))).const_mul _
  · set σ := β.re
    set K0 := ∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Airy.Ai u
    have hb := ((integrableOn_beta_Ioi (a := 1 / 2) (b := α) (by norm_num) hα).norm).const_mul
      (airySqC ^ (-σ) * K0)
    refine hb.congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_))
    have hr : (0 : ℝ) < r := hr
    have hl : 0 < airySqC * (1 + r) := by positivity
    have e1 : ∫ x in Ioi (0 : ℝ), ‖airySqF β x r‖ = r ^ (-(1 / 2) : ℝ) *
        ∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * Airy.Ai ((airySqC * (1 + r)) * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : (0 : ℝ) < x := hx
      simp only [airySqF]
      rw [norm_mul, norm_mul, norm_real, norm_real, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _),
        abs_of_nonneg (airyAi_nonneg' (by positivity))]
    beta_reduce
    simp only [Function.uncurry_apply_pair]
    rw [e1, integral_rpow_mul_comp_mul hl, Real.mul_rpow hc.le (by positivity)]
    have e2 : ‖(r : ℂ) ^ ((1 / 2 : ℂ) - 1) / (1 + (r : ℂ)) ^ ((1 / 2 : ℂ) + α)‖ =
        r ^ (-(1 / 2) : ℝ) / (1 + r) ^ σ := by
      rw [norm_div, norm_cpow_eq_rpow_re_of_pos hr, show (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) by
        push_cast; ring, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2
      · norm_num
      · simp [σ, β]; ring
    rw [e2, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + r)]
    ring

/-! ### 9.11.15 -/

theorem dlmf_9_11_15_const {α : ℂ} (hα : 0 < α.re) :
    ((airySqC / (2 * π) : ℝ) : ℂ) * ((airySqC : ℂ) ^ (-(α + 1 / 2)) * airyMellinA (α + 1 / 2) *
      dlmfBeta (1 / 2) α) =
      2 * Gamma α / ((Real.sqrt π : ℂ) * (12 : ℂ) ^ ((2 * α + 5) / 6) * Gamma (α / 3 + 5 / 6)) := by
  set β := α + 1 / 2 with hβdef
  set w := (2 * α + 5) / 6
  set c := airySqC
  have hc := airySqC_pos
  have hc3 := airySqC_cube
  set L := Real.log c
  have hcL : Real.exp L = c := Real.exp_log hc
  have h4 : Real.log 4 = 3 * L := by rw [← hc3, Real.log_pow]; push_cast; ring
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  -- `4^w = c² (c^{−β})⁻¹`
  have hw : ((4 : ℝ) : ℂ) ^ w = (c : ℂ) ^ 2 * ((c : ℂ) ^ (-β))⁻¹ := by
    rw [cpow_def_of_ne_zero (by norm_num), cpow_def_of_ne_zero hc0, ← ofReal_log (by norm_num),
      ← ofReal_log hc.le, h4, ← Complex.exp_neg, show (c : ℂ) = cexp L by
        rw [← ofReal_exp, hcL], ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [w, β]
    push_cast
    ring
  have h12 : (12 : ℂ) ^ w = ((4 : ℝ) : ℂ) ^ w * (3 : ℂ) ^ w := by
    rw [show (12 : ℂ) = ((4 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) by push_cast; norm_num,
      mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
    push_cast
    ring
  have hG12 : Gamma (1 / 2) = ((Real.sqrt π : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast
    ring_nf
  have hβG : Gamma β ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [β]; linarith)
  have hG3 : Gamma (α / 3 + 5 / 6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp; linarith)
  have hsp : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hsp2 : ((Real.sqrt π : ℝ) : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hcb : (c : ℂ) ^ (-β) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hc0)
  have h3w : (3 : ℂ) ^ w ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (by norm_num))
  have hc3' : (c : ℂ) ^ 3 = 4 := by exact_mod_cast hc3
  simp only [airyMellinA, dlmfBeta]
  rw [hG12, show (1 / 2 : ℂ) + α = β by simp [β]; ring, show β / 3 + 2 / 3 = α / 3 + 5 / 6 by
    simp [β]; ring, show (β + 2) / 3 = w by simp [w, β]; ring, h12, hw]
  set G3 := Gamma (α / 3 + 5 / 6)
  field_simp
  push_cast
  rw [hsp2]
  field_simp
  linear_combination Gamma α * hc3'

/-- **DLMF 9.11.15**: `∫_0^∞ t^{α−1} Ai²(t) dt = 2Γ(α)/(π^{1/2} 12^{(2α+5)/6} Γ(α/3 + 5/6))`,
`ℜα > 0`. -/
theorem dlmf_9_11_15 {α : ℂ} (hα : 0 < α.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * (Airy.Ai t : ℂ) ^ 2 =
      2 * Gamma α / ((Real.sqrt π : ℂ) * (12 : ℂ) ^ ((2 * α + 5) / 6) * Gamma (α / 3 + 5 / 6)) := by
  set β := α + 1 / 2 with hβdef
  have hβ : 0 < β.re := by simp [β]; linarith
  have hc := airySqC_pos
  have hA : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ (α - 1) * (Airy.Ai x : ℂ) ^ 2 =
      ((airySqC / (2 * π) : ℝ) : ℂ) * ∫ r in Ioi (0 : ℝ), airySqF β x r := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have h1 := airyAi_sq_eq_sqInt x
    rw [sqInt_airyAi_eq hx] at h1
    have e : ∫ r in Ioi (0 : ℝ), airySqF β x r = (x : ℂ) ^ (β - 1) *
        ((∫ r in Ioi (0 : ℝ), r ^ (-(1 / 2) : ℝ) * Airy.Ai ((airySqC * (1 + r)) * x) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [airySqF]
      push_cast
      ring
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hsq : (x : ℂ) ^ (β - 1) = (x : ℂ) ^ (α - 1) * ((Real.sqrt x : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le, show β - 1 = (α - 1) + ((1 / 2 : ℝ) : ℂ) by
        simp [β]; ring, cpow_add _ _ hx0]
    rw [e, hsq, ← ofReal_pow, h1]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hA, integral_const_mul,
    integral_integral_swap (integrable_airySqF hα)]
  have hC : ∀ r ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), airySqF β x r =
      ((airySqC : ℂ) ^ (-β) * airyMellinA β) * ((r : ℂ) ^ ((1 / 2 : ℂ) - 1) /
        (1 + (r : ℂ)) ^ ((1 / 2 : ℂ) + α)) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    simp only [airySqF]
    rw [integral_const_mul, mellin_airyAi_scale hβ (by positivity : 0 < airySqC * (1 + r))]
    rw [show ((r ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = (r : ℂ) ^ ((1 / 2 : ℂ) - 1) by
        rw [ofReal_cpow hr.le]; norm_num,
      ofReal_mul, mul_cpow_ofReal_nonneg hc.le (by positivity),
      show ((1 + r : ℝ) : ℂ) = 1 + (r : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) + α = β by simp [β]; ring, cpow_neg, cpow_neg]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hC, integral_const_mul,
    dlmf_5_12_3 (by norm_num) hα]
  exact dlmf_9_11_15_const hα

end Azurite.DLMF
