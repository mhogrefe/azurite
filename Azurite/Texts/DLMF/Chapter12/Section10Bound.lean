/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10LG
public import Azurite.Texts.DLMF.Chapter12.Section9Growth

@[expose] public section

/-!
# DLMF §12.10: `U(−½cμ², μt√2)` with an error bound along horizontal lines

`pcfLG c μ t = U(−½cμ², μt√2)`, `c = ±1`, solves 12.10.2, and by 12.9.1 the normalized solution `lgY` tends to a constant `lgH c μ` as `t → ∞` on a horizontal line
(`tendsto_lgY`); `lgH 1 μ = h(μ)` of 12.10.15. The comparison lemma then gives, on every horizontal half-line on which `|t² − c| ≥ m(1 + (ℜt)²)` (`LGLine`),
`lgY/lgH = ∑_{s<n}cˢTₛ(p)μ^{−2s} + O(μ^{−2n})` with a constant that depends on `m`, `n` only (`exists_lg_bound`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-- `U(−½cμ², μt√2)`. -/
noncomputable def pcfLG (c : ℂ) (μ : ℝ) (t : ℂ) : ℂ := pcfU (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)
/-- `d/dt U(−½cμ², μt√2)`. -/
noncomputable def pcfLGD (c : ℂ) (μ : ℝ) (t : ℂ) : ℂ := μ * (√2 : ℝ) * pcfUD (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)

theorem hasDerivAt_pcfLG (c : ℂ) (μ : ℝ) (t : ℂ) : HasDerivAt (pcfLG c μ) (pcfLGD c μ t) t ∧
    HasDerivAt (pcfLGD c μ) (((μ ^ 2 : ℝ) : ℂ) ^ 2 * lgq c t * pcfLG c μ t) t := by
  have hs := sqrt_two_sq_c
  obtain ⟨h1, h2⟩ := isPCFOn_pcfU (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t) (mem_univ _)
  have hm : HasDerivAt (fun t : ℂ => μ * (√2 : ℝ) * t) (μ * (√2 : ℝ)) t := by simpa using (hasDerivAt_id t).const_mul (μ * (√2 : ℝ) : ℂ)
  refine ⟨(h1.comp t hm).congr_deriv (by rw [pcfLGD]; ring), ((h2.comp t hm).const_mul _).congr_deriv ?_⟩
  rw [pcfLG, lgq]; push_cast
  linear_combination ((μ : ℂ) ^ 4 * pcfU (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t) * (1 / 4 * t ^ 2 * ((√2 : ℝ) ^ 2 + 2) - c / 2)) * hs

/-! ### Limits at infinity on a horizontal line -/

/-- The limit of `lgY c μ² (pcfLG c μ)`. -/
noncomputable def lgH (c : ℂ) (μ : ℝ) : ℂ := cexp ((c * μ ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) - μ ^ 2 * (c / 4 + c / 2 * Real.log 2))

theorem lgH_ne_zero (c : ℂ) (μ : ℝ) : lgH c μ ≠ 0 := Complex.exp_ne_zero _

section Line
variable (c : ℂ) (y : ℝ)

theorem tendsto_line_cobounded : Tendsto (fun x : ℝ => (x : ℂ) + y * I) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun x => ?_) tendsto_id
  have := (le_abs_self _).trans (abs_re_le_norm ((x : ℂ) + y * I))
  simpa using this

theorem tendsto_inv_line : Tendsto (fun x : ℝ => (((x : ℝ) : ℂ))⁻¹) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h := (continuous_ofReal.tendsto (0 : ℝ)).comp this
  simpa [Function.comp_def] using h

/-- `t/x → 1`, `(t² − c)/x² → 1`. -/
theorem tendsto_line_ratio : Tendsto (fun x : ℝ => 1 + y * I * ((x : ℂ))⁻¹) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => (1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) atTop (𝓝 1) := by
  have h := tendsto_inv_line
  have h1 : Tendsto (fun x : ℝ => 1 + y * I * ((x : ℂ))⁻¹) atTop (𝓝 1) := by simpa using (h.const_mul (y * I)).const_add 1
  refine ⟨h1, ?_⟩
  simpa using (h1.pow 2).sub ((h.pow 2).const_mul c)

theorem line_logs : ∀ᶠ x : ℝ in atTop, 0 < x ∧ (x : ℂ) + y * I ≠ 0 ∧ lgq c (x + y * I) ≠ 0 ∧
    log (x + y * I) = Real.log x + log (1 + y * I * ((x : ℂ))⁻¹) ∧
    log (lgq c (x + y * I)) = 2 * Real.log x + log ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ∧
    lgr c (x + y * I) = x * ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ) := by
  obtain ⟨h1, h2⟩ := tendsto_line_ratio c y
  filter_upwards [eventually_gt_atTop 0, h1.eventually_ne one_ne_zero, h2.eventually_ne one_ne_zero] with x hx n1 n2
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have e1 : (x : ℂ) + y * I = (x : ℝ) * (1 + y * I * ((x : ℂ))⁻¹) := by field_simp
  have e2 : lgq c (x + y * I) = ((x ^ 2 : ℝ) : ℂ) * ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) := by
    rw [lgq]; push_cast; field_simp
  have hx2 : (0 : ℝ) < x ^ 2 := by positivity
  refine ⟨hx, by rw [e1]; exact mul_ne_zero hxc n1, by rw [e2]; exact mul_ne_zero (ofReal_ne_zero.2 hx2.ne') n2, ?_, ?_, ?_⟩
  · conv_lhs => rw [e1]
    rw [log_ofReal_mul hx n1]
  · rw [e2, log_ofReal_mul hx2 n2, Real.log_pow]; push_cast; ring
  · rw [lgr, e2, ofReal_mul_cpow hx2.le, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hx2.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]

/-- `lgξ − ½t² + ½c ln t → −¼c − ½c ln 2`, `t/(t² − c)^{½} → 1`, and so on. -/
theorem tendsto_line_lg : Tendsto (fun x : ℝ => lgξ c (x + y * I) - 1 / 2 * ((x : ℂ) + y * I) ^ 2 + c / 2 * log (x + y * I)) atTop (𝓝 (-(c / 4 + c / 2 * Real.log 2))) ∧
    Tendsto (fun x : ℝ => 1 / 4 * log (lgq c (x + y * I)) - 1 / 2 * log (x + y * I)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => lgp c (x + y * I)) atTop (𝓝 1) ∧ Tendsto (fun x : ℝ => (lgr c (x + y * I))⁻¹) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tendsto_line_ratio c y
  have h1s : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
  have l1 : Tendsto (fun x : ℝ => log (1 + y * I * ((x : ℂ))⁻¹)) atTop (𝓝 0) := by simpa [Function.comp_def] using (continuousAt_clog h1s).tendsto.comp h1
  have l2 : Tendsto (fun x : ℝ => log ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2)) atTop (𝓝 0) := by simpa [Function.comp_def] using (continuousAt_clog h1s).tendsto.comp h2
  have r2 : Tendsto (fun x : ℝ => ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ)) atTop (𝓝 1) := by
    have := h2.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) h1s
    simpa using this
  have hsum : Tendsto (fun x : ℝ => 1 + y * I * ((x : ℂ))⁻¹ + ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ)) atTop (𝓝 2) := by
    have := h1.add r2; rwa [show (1 : ℂ) + 1 = 2 by norm_num] at this
  have l3 : Tendsto (fun x : ℝ => log (1 + y * I * ((x : ℂ))⁻¹ + ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ))) atTop (𝓝 (Real.log 2)) := by
    have := (continuousAt_clog (x := 2) (Or.inl (by norm_num))).tendsto.comp hsum
    rwa [show log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) by rw [ofReal_log two_pos.le]; norm_num] at this
  have hev := line_logs c y
  have hp : Tendsto (fun x : ℝ => lgp c (x + y * I)) atTop (𝓝 1) := by
    have := h1.div r2 one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [hev] with x ⟨hx, _, _, _, _, e⟩
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    simp only [Pi.div_apply]
    rw [lgp, e, show (x : ℂ) + y * I = x * (1 + y * I * ((x : ℂ))⁻¹) by field_simp, mul_div_mul_left _ _ hxc]
  refine ⟨?_, ?_, hp, ?_⟩
  · have hA : Tendsto (fun x : ℝ => -(c / 2) * ((1 + y * I * ((x : ℂ))⁻¹) / (1 + y * I * ((x : ℂ))⁻¹ + ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ))) -
        c / 2 * (log (1 + y * I * ((x : ℂ))⁻¹ + ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ)) - log (1 + y * I * ((x : ℂ))⁻¹))) atTop
        (𝓝 (-(c / 2) * (1 / 2) - c / 2 * (Real.log 2 - 0))) := ((h1.div hsum two_ne_zero).const_mul _).sub ((l3.sub l1).const_mul _)
    rw [show -(c / 2) * (1 / 2) - c / 2 * ((Real.log 2 : ℂ) - 0) = -(c / 4 + c / 2 * Real.log 2) by ring] at hA
    refine hA.congr' ?_
    filter_upwards [hev, hsum.eventually_ne two_ne_zero] with x ⟨hx, _, _, e1, _, e⟩ hs0
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hr2 := lgr_sq c (x + y * I)
    have et : (x : ℂ) + y * I = x * (1 + y * I * ((x : ℂ))⁻¹) := by field_simp
    have ets : (x : ℂ) + y * I + lgr c (x + y * I) = (x : ℝ) * (1 + y * I * ((x : ℂ))⁻¹ + ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ)) := by
      rw [e, mul_add, ← et]
    have hs1 : (x : ℂ) + y * I + lgr c (x + y * I) ≠ 0 := by rw [ets]; exact mul_ne_zero hxc hs0
    have hfrac : (1 + y * I * ((x : ℂ))⁻¹) / (1 + y * I * ((x : ℂ))⁻¹ + ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ)) =
        ((x : ℂ) + y * I) / (x + y * I + lgr c (x + y * I)) := by rw [ets]; nth_rw 1 [et]; rw [mul_div_mul_left _ _ hxc]
    have el : log ((x : ℂ) + y * I + lgr c (x + y * I)) = Real.log x + log (1 + y * I * ((x : ℂ))⁻¹ + ((1 + y * I * ((x : ℂ))⁻¹) ^ 2 - c * ((x : ℂ))⁻¹ ^ 2) ^ (1 / 2 : ℂ)) := by
      rw [ets, log_ofReal_mul hx hs0]
    rw [hfrac, lgξ, el, e1]
    rw [lgq] at hr2
    have key : 1 / 2 * ((x : ℂ) + y * I) * lgr c (x + y * I) - 1 / 2 * ((x : ℂ) + y * I) ^ 2 = -(c / 2) * (((x : ℂ) + y * I) / (x + y * I + lgr c (x + y * I))) := by
      field_simp
      linear_combination hr2
    linear_combination -key
  · have := (l2.const_mul (1 / 4)).sub (l1.const_mul (1 / 2))
    rw [mul_zero, mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with x ⟨_, _, _, e1, e2, _⟩
    rw [e1, e2]; ring
  · have h3 := tendsto_inv_line.mul (r2.inv₀ one_ne_zero)
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [hev] with x ⟨_, _, _, _, _, e⟩
    rw [e, mul_inv]

end Line

/-- The part of `lgY` without `pcfUN`. -/
noncomputable def lgY0 (c : ℂ) (μ : ℝ) (t : ℂ) : ℂ := lgρ c t * cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ c t) *
  (cexp (-(1 / 4 * (μ * (√2 : ℝ) * t) ^ 2)) * cexp (-((-(c * μ ^ 2 / 2) + 1 / 2) * (Real.log (μ * √2) + log t))))

theorem pcfLG_eq {μ : ℝ} (hμ : 0 < μ) {t : ℂ} (ht : t ≠ 0) (a : ℂ) : pcfU a (μ * (√2 : ℝ) * t) =
    cexp (-(1 / 4 * (μ * (√2 : ℝ) * t) ^ 2)) * cexp (-((a + 1 / 2) * (Real.log (μ * √2) + log t))) * pcfUN a (Real.log (μ * √2) + log t) := by
  have hm : 0 < μ * √2 := by positivity
  have e : cexp (Real.log (μ * √2) + log t) = μ * (√2 : ℝ) * t := by rw [Complex.exp_add, Complex.exp_log ht, ← ofReal_exp, Real.exp_log hm]; push_cast; ring
  rw [← e]; exact pcfU_eq_pcfUN a _

section
variable {c : ℂ} {μ : ℝ} (hμ : 0 < μ) (y : ℝ)
include hμ

omit hμ in
theorem tendsto_lgY0 : Tendsto (fun x : ℝ => lgY0 c μ (x + y * I)) atTop (𝓝 (lgH c μ)) := by
  have hs := sqrt_two_sq_c
  obtain ⟨t1, t2, -, -⟩ := tendsto_line_lg c y
  have h := (((t1.const_mul (((μ ^ 2 : ℝ) : ℂ))).add t2).const_add ((c * μ ^ 2 / 2 - 1 / 2) * Real.log (μ * √2))).cexp
  have e0 : cexp ((c * μ ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) + (((μ ^ 2 : ℝ) : ℂ) * -(c / 4 + c / 2 * Real.log 2) + 0)) = lgH c μ := by
    rw [lgH]; congr 1; push_cast; ring
  rw [e0] at h
  refine h.congr' ?_
  filter_upwards [line_logs c y] with x ⟨_, _, hq, _, _, _⟩
  rw [lgY0, lgρ, cpow_def_of_ne_zero hq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (1 / 4 * (μ : ℂ) ^ 2 * (x + y * I) ^ 2) * hs

omit hμ in
theorem tendsto_line_pcfUN (a : ℂ) : Tendsto (fun x : ℝ => pcfUN a (Real.log (μ * √2) + log (x + y * I))) atTop (𝓝 1) := by
  have hπ := Real.pi_pos
  refine (tendsto_pcfUN a (δ := π / 4) (by positivity)).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩)
  · have h1 : Tendsto (fun x : ℝ => Real.log ‖(x : ℂ) + y * I‖) atTop atTop := Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp (tendsto_line_cobounded y))
    refine (tendsto_atTop_add_const_left _ (Real.log (μ * √2)) h1).congr fun x => ?_
    simp [log_re]
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have h1 := abs_arg_le_pi_div_two_iff.2 (show 0 ≤ ((x : ℂ) + y * I).re by simpa using hx)
    have h2 : ((Real.log (μ * √2) : ℂ) + log (x + y * I)).im = arg (x + y * I) := by rw [add_im, ofReal_im, zero_add, log_im]
    rw [h2]
    obtain ⟨l, u⟩ := abs_le.1 h1
    exact ⟨by linarith, by linarith⟩

theorem lgY_eq {t : ℂ} (ht : t ≠ 0) : lgY c (μ ^ 2) (pcfLG c μ) t = lgY0 c μ t * pcfUN (-(c * μ ^ 2 / 2)) (Real.log (μ * √2) + log t) := by
  rw [lgY, pcfLG, pcfLG_eq hμ ht, lgY0]; ring

/-- `lgY → lgH`, `lgZ → 0`. -/
theorem tendsto_lgY : Tendsto (fun x : ℝ => lgY c (μ ^ 2) (pcfLG c μ) (x + y * I)) atTop (𝓝 (lgH c μ)) ∧
    Tendsto (fun x : ℝ => lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I)) atTop (𝓝 0) := by
  have hs := sqrt_two_sq_c
  have h0 := tendsto_lgY0 (c := c) (μ := μ) y
  have hN (a : ℂ) := tendsto_line_pcfUN (μ := μ) y a
  obtain ⟨-, -, t3, t4⟩ := tendsto_line_lg c y
  have hY : Tendsto (fun x : ℝ => lgY c (μ ^ 2) (pcfLG c μ) (x + y * I)) atTop (𝓝 (lgH c μ)) := by
    have := h0.mul (hN (-(c * μ ^ 2 / 2)))
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [line_logs c y] with x ⟨_, hx, _⟩
    rw [lgY_eq hμ hx]
  refine ⟨hY, ?_⟩
  -- the bracket
  have hb : Tendsto (fun x : ℝ => ((μ ^ 2 : ℝ) : ℂ) * (1 - lgp c (x + y * I)) + 1 / 2 * lgp c (x + y * I) * (lgr c (x + y * I))⁻¹ ^ 2) atTop (𝓝 0) := by
    have := ((t3.const_sub 1).const_mul (((μ ^ 2 : ℝ) : ℂ))).add ((t3.const_mul (1 / 2)).mul (t4.pow 2))
    simpa using this
  have h1 := (hY.mul hb).sub (((h0.mul (hN (-(c * μ ^ 2 / 2) + 1))).mul (t4.pow 2)).const_mul (-(c * μ ^ 2 / 2) + 1 / 2) |>.mul (t3.inv₀ one_ne_zero))
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [line_logs c y] with x ⟨hx0, hx, hq, _⟩
  set t : ℂ := x + y * I with ht
  have hρq : lgρ c t ^ 4 = lgq c t := by rw [← lgr_sq, ← lgρ_sq]; ring
  have hρ0 : lgρ c t ≠ 0 := fun h => hq (by rw [← hρq, h]; ring)
  have hr0 : lgr c t ≠ 0 := by rw [← lgρ_sq]; exact pow_ne_zero 2 hρ0
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hs0 := sqrt_two_ne_zero_c
  -- `U′` by 12.8.2
  have hraise := pcfU_raise (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)
  have hUp : lgρ c t * cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ c t) * (μ * (√2 : ℝ) * t * pcfU (-(c * μ ^ 2 / 2) + 1) (μ * (√2 : ℝ) * t)) =
      lgY0 c μ t * pcfUN (-(c * μ ^ 2 / 2) + 1) (Real.log (μ * √2) + log t) := by
    rw [pcfLG_eq hμ hx, lgY0]
    have e : cexp (-((-(c * μ ^ 2 / 2) + 1 / 2) * (Real.log (μ * √2) + log t))) = cexp (-((-(c * μ ^ 2 / 2) + 1 + 1 / 2) * (Real.log (μ * √2) + log t))) * (μ * (√2 : ℝ) * t) := by
      have e1 : cexp (Real.log (μ * √2) + log t) = μ * (√2 : ℝ) * t := by
        rw [Complex.exp_add, Complex.exp_log hx, ← ofReal_exp, Real.exp_log (by positivity)]; push_cast; ring
      rw [← e1, ← Complex.exp_add]; congr 1; ring
    rw [e]; ring
  have hD : pcfUD (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t) = -(μ * (√2 : ℝ) * t / 2 * pcfU (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)) - (-(c * μ ^ 2 / 2) + 1 / 2) * pcfU (-(c * μ ^ 2 / 2) + 1) (μ * (√2 : ℝ) * t) := by
    linear_combination hraise
  rw [← hUp, lgZ, lgY, pcfLG, pcfLGD, hD, ← hρq, lgp, ← lgρ_sq]
  generalize pcfU (-(c * μ ^ 2 / 2) + 1) (μ * (√2 : ℝ) * t) = W₁
  generalize pcfU (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * t) = W
  generalize cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ c t) = e
  generalize lgρ c t = ρ at hρ0
  generalize ((√2 : ℝ) : ℂ) = s at hs hs0
  push_cast
  field_simp
  linear_combination (e * t * W * μ ^ 2 * ρ ^ 4) * hs

end

/-! ### The bound -/

/-- The half-line `t = x + iy`, `x ≥ x₁`, keeps away from the turning points, `|t² − c| ≥ m(1 + x²)`, and from the cuts. -/
def LGLine (c : ℂ) (m y x₁ : ℝ) : Prop := ∀ x : ℝ, x₁ ≤ x → lgq c (x + y * I) ∈ slitPlane ∧ 0 < ((x : ℂ) + y * I + lgr c (x + y * I)).re ∧ m * (1 + x ^ 2) ≤ ‖lgq c (x + y * I)‖

/-- `LGLine` with the weaker condition `t + (t² − c)^{½} ∈ slitPlane`. -/
def LGLineSlit (c : ℂ) (m y x₁ : ℝ) : Prop := ∀ x : ℝ, x₁ ≤ x → lgq c (x + y * I) ∈ slitPlane ∧ (x : ℂ) + y * I + lgr c (x + y * I) ∈ slitPlane ∧ m * (1 + x ^ 2) ≤ ‖lgq c (x + y * I)‖

theorem LGLine.slit {c : ℂ} {m y x₁ : ℝ} (h : LGLine c m y x₁) : LGLineSlit c m y x₁ := fun x hx => ⟨(h x hx).1, Or.inl (h x hx).2.1, (h x hx).2.2⟩

/-- The comparison lemma for `U(−½cμ², μt√2)`, `bc = 1`, with a majorant `M` for the residual. -/
theorem lg_bound_core {b c : ℂ} (hbc : b * c = 1) {μ y x₁ : ℝ} (hμ : 0 < μ) {m : ℝ} (hL : LGLineSlit c m y x₁) {n : ℕ} (hn : n ≠ 0) {K k M mm : ℝ → ℝ}
    (hK : ∀ x, x₁ ≤ x → HasDerivAt K (-k x) x) (hM : ∀ x, x₁ ≤ x → HasDerivAt M (-mm x) x) (hK0 : ∀ x, x₁ ≤ x → 0 ≤ K x) (hM0 : ∀ x, x₁ ≤ x → 0 ≤ M x)
    (hk : ∀ x : ℝ, x₁ ≤ x → ‖lgr c (x + y * I) * (b ^ 2 * lgκ (lgp c (x + y * I)))‖ ≤ k x)
    (hm : ∀ x : ℝ, x₁ ≤ x → ‖lgr c (x + y * I) * (2 * (b ^ n * (-b * (lgp c (x + y * I) ^ 2 - 1) ^ 2 * aeval (lgp c (x + y * I)) (derivative (lgT n)))) * ((μ ^ 2 : ℝ) : ℂ) /
      ((μ ^ 2 : ℝ) : ℂ) ^ n)‖ ≤ mm x) (hKu : K x₁ ≤ μ ^ 2 / 2) {x : ℝ} (hx : x₁ ≤ x) :
    ‖lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / lgH c μ - lgS lgT b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ 2 / μ ^ 2 * M x ∧
    ‖lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I) / lgH c μ - lgSD lgT b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ 2 * M x := by
  have hu : 0 < μ ^ 2 := by positivity
  have hH := lgH_ne_zero c μ
  have hline (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I) 1 x := ((hasDerivAt_id (x : ℂ)).add_const (y * I : ℂ)).comp_ofReal
  have hcomp {f : ℂ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' (x + y * I)) : HasDerivAt (fun x : ℝ => f (x + y * I)) f' x := by
    exact (HasDerivAt.comp (h₂ := f) x h (hline x)).congr_deriv (mul_one _)
  obtain ⟨tY, tZ⟩ := tendsto_lgY (c := c) hμ y
  obtain ⟨-, -, tp, -⟩ := tendsto_line_lg c y
  have hP0 : derivative (lgT 0) = 0 := by rw [lgT_zero, derivative_one]
  have tS : Tendsto (fun x : ℝ => lgS lgT b n (μ ^ 2) (lgp c (x + y * I))) atTop (𝓝 1) := by
    have hcont : Continuous (lgS lgT b n (μ ^ 2)) := by
      unfold lgS; exact continuous_finsetSum _ fun s _ => (continuous_const.mul (Polynomial.continuous_aeval _)).div_const _
    have h1 : lgS lgT b n (μ ^ 2) 1 = 1 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [lgS, Finset.sum_range_succ', Finset.sum_eq_zero fun s _ => ?_]
      · simp [lgT_zero]
      · have : aeval (1 : ℂ) (lgT (s + 1)) = 0 := by
          rw [show (1 : ℂ) = algebraMap ℚ ℂ 1 by simp, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, lgT_eval_one, map_zero]
        rw [this, mul_zero, zero_div]
    simpa [h1, Function.comp_def] using (hcont.tendsto 1).comp tp
  have tSD : Tendsto (fun x : ℝ => lgSD lgT b n (μ ^ 2) (lgp c (x + y * I))) atTop (𝓝 0) := by
    have hcont : Continuous (lgSD lgT b n (μ ^ 2)) := by
      unfold lgSD
      exact continuous_finsetSum _ fun s _ => (continuous_const.mul ((continuous_const.mul (by fun_prop)).mul (Polynomial.continuous_aeval _))).div_const _
    have h1 : lgSD lgT b n (μ ^ 2) 1 = 0 := by simp [lgSD]
    simpa [h1, Function.comp_def] using (hcont.tendsto 1).comp tp
  refine lg_compare (u := μ ^ 2) hu (r := fun x => lgr c (x + y * I)) (ξ := fun x => lgξ c (x + y * I)) (κ := fun x => b ^ 2 * lgκ (lgp c (x + y * I))) (K := K) (k := k) (M := M) (m := mm)
    (Res := fun x => 2 * (b ^ n * (-b * (lgp c (x + y * I) ^ 2 - 1) ^ 2 * aeval (lgp c (x + y * I)) (derivative (lgT n)))) * ((μ ^ 2 : ℝ) : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ n)
    (E := fun x => lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / lgH c μ - lgS lgT b n (μ ^ 2) (lgp c (x + y * I)))
    (F := fun x => lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I) / lgH c μ - lgSD lgT b n (μ ^ 2) (lgp c (x + y * I)))
    (fun x hx => hcomp (hasDerivAt_lgξ_slit (hL x hx).1 (hL x hx).2.1)) (fun x hx => (lgr_re_pos (hL x hx).1).le) (fun x hx => ?_) (fun x hx => ?_) hK hM hk hm hK0 hM0 hKu ?_ ?_ hx
  · have h1 := hasDerivAt_lgY_slit (hL x hx).1 (hL x hx).2.1 (μ ^ 2) (hasDerivAt_pcfLG c μ (x + y * I)).1
    exact hcomp (((h1.div_const _).sub (hasDerivAt_lgS_mul lgT (hL x hx).1 hbc n (μ ^ 2))).congr_deriv (by ring))
  · obtain ⟨w1, w2⟩ := hasDerivAt_pcfLG c μ (x + y * I)
    have h1 := hasDerivAt_lgZ_mul (hL x hx).1 (hL x hx).2.1 hbc (μ ^ 2) w1 w2
    exact hcomp (((h1.div_const _).sub (lgS_ode_mul isLGFamily_lgT hP0 (hL x hx).1 hbc n hu.ne')).congr_deriv (by ring))
  · have := (tY.div_const (lgH c μ)).sub tS
    rwa [div_self hH, sub_self] at this
  · have := (tZ.div_const (lgH c μ)).sub tSD
    rwa [zero_div, sub_self] at this

end Azurite.DLMF
