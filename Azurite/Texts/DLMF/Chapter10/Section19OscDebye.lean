/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19OscCoord

@[expose] public section

/-!
# Debye's expansion of `H⁽¹⁾_ν(ν sec β)`

With `t = cot β`, `c = (2/(πν))^{1/2} e^{−iπ/4}` and `ξ = tan β − β`, the function
`Y = e^{−iνξ} (tan β)^{1/2} H⁽¹⁾_ν(ν sec β)/c` (`oscY`) satisfies
`Y_ξξ + 2iνY_ξ = ψ̃Y` (`hasDerivAt_oscY`, `hasDerivAt_oscYξ`), and Hankel's expansion for fixed `ν`
gives `Y → 1`, `Y_ξ → 0` as `t → 0⁺` (`β → ½π`, `tendsto_oscY`, `tendsto_oscYξ`): no constant has
to be identified. Subtracting `T = ∑_{k<n} C_k(t)/(iν)ᵏ` and applying `osc_bound` gives
`Y = T + O(ν^{−n})`, `Y_ξ = T_ξ + O(ν^{1−n})` (`osc_hankel_expansion`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `c = (2/(πν))^{1/2} e^{−iπ/4}`. -/
noncomputable def oscC (ν : ℝ) : ℂ := ((√(2 / (π * ν)) : ℝ) : ℂ) * cexp (-((π / 4 : ℝ) : ℂ) * I)

/-- `e^{−iνξ}`. -/
noncomputable def oscE (ν t : ℝ) : ℂ := cexp (-((ν * oscXi t : ℝ) : ℂ) * I)

/-- `Y = e^{−iνξ} W/c`, `W = (tan β)^{1/2} H⁽¹⁾_ν(ν sec β)`. -/
noncomputable def oscY (ν t : ℝ) : ℂ := oscE ν t * oscW (hankelH1 ν) ν t / oscC ν

/-- `Y_ξ = e^{−iνξ}(G − iνW)/c`. -/
noncomputable def oscYξ (ν t : ℝ) : ℂ :=
  oscE ν t * (oscG (hankelH1 ν) ν t - I * ν * oscW (hankelH1 ν) ν t) / oscC ν

/-- The phase defect `θ = ν((ρ − 1)/t − arctan t)`. -/
noncomputable def oscTheta (ν t : ℝ) : ℝ := ν * ((oscRho t - 1) / t - Real.arctan t)

section deriv

variable {ν : ℝ}

theorem hasDerivAt_oscE {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscE ν) (oscE ν t * (-((ν : ℂ)) * I) * (((oscH t)⁻¹ : ℝ) : ℂ)) t := by
  have h := ((((hasDerivAt_oscXi ht).const_mul ν).ofReal_comp).neg.mul_const I).cexp
  convert h using 1
  · funext y; simp only [oscE, Pi.neg_apply]
  · simp only [oscE, Pi.neg_apply]; push_cast; ring

theorem hasDerivAt_oscY (hν : 0 < ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscY ν) (oscYξ ν t * (((oscH t)⁻¹ : ℝ) : ℂ)) t := by
  have h := ((hasDerivAt_oscE (ν := ν) ht).mul
    (hasDerivAt_oscW (isODESolution_hankelH1 ν) hν ht)).div_const (oscC ν)
  convert h using 1
  · rfl
  · simp only [oscYξ]
    ring

theorem hasDerivAt_oscYξ (hν : 0 < ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscYξ ν)
      ((-(2 * I * ν) * oscYξ ν t + (oscPsi t : ℂ) * oscY ν t) * (((oscH t)⁻¹ : ℝ) : ℂ)) t := by
  have hW := hasDerivAt_oscW (isODESolution_hankelH1 ν) hν ht
  have hG := hasDerivAt_oscG (isODESolution_hankelH1 ν) hν ht
  have h := ((hasDerivAt_oscE (ν := ν) ht).mul (hG.sub (hW.const_mul (I * ν)))).div_const (oscC ν)
  convert h using 1
  · rfl
  simp only [oscYξ, oscY, Pi.sub_apply]
  push_cast
  linear_combination ((oscE ν t) * (ν : ℂ) ^ 2 * oscW (hankelH1 ν) ν t * ((oscH t : ℂ))⁻¹ /
    oscC ν) * I_sq

end deriv

/-! ### The limits at `t → 0⁺` (`β → ½π`) -/

section limits

variable {ν : ℝ}

theorem one_le_oscRho (t : ℝ) : 1 ≤ oscRho t := Real.one_le_sqrt.2 (by nlinarith)

theorem continuous_oscRho : Continuous oscRho := by unfold oscRho; fun_prop

theorem tendsto_oscRho : Tendsto oscRho (𝓝[>] 0) (𝓝 1) := by
  have h := (continuous_oscRho.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [oscRho] using h

theorem tendsto_oscX (hν : 0 < ν) : Tendsto (oscX ν) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop hν)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have := one_le_oscRho t
  rw [oscX, div_eq_mul_inv]
  have : 0 < ν * t⁻¹ := mul_pos hν (inv_pos.2 ht')
  show ν * t⁻¹ ≤ ν * oscRho t * t⁻¹
  nlinarith

theorem tendsto_oscTheta : Tendsto (oscTheta ν) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun t => ν * (t / (oscRho t + 1) - Real.arctan t) := by
    have : ∀ t, oscRho t + 1 ≠ 0 := fun t => by linarith [one_le_oscRho t]
    exact continuous_const.mul ((continuous_id.div (continuous_oscRho.add continuous_const) this).sub
      Real.continuous_arctan)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_div, Real.arctan_zero, sub_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have h1 : oscRho t + 1 ≠ 0 := by linarith [one_le_oscRho t]
  simp only [oscTheta]
  congr 2
  field_simp
  linear_combination (-1 : ℝ) * oscRho_sq t

/-- `√(πx/2) e^{−iω} H⁽¹⁾_ν(x) = Y ρ^{1/2} e^{−iθ}`. -/
theorem hankNorm1_oscX (hν : 0 < ν) {t : ℝ} (ht : 0 < t) :
    hankNorm1 ν (oscX ν t) =
      oscY ν t * ((√(oscRho t) : ℝ) : ℂ) * cexp (-((oscTheta ν t : ℝ) : ℂ) * I) := by
  have hr := oscRho_pos t
  set x := oscX ν t with hxdef
  have hx : 0 < x := div_pos (mul_pos hν hr) ht
  have hcp : ((x : ℂ)) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; norm_num
  have hreal : √(π / 2) * √x * √(2 / (π * ν)) = (√t)⁻¹ * √(oscRho t) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hxdef, oscX]
    field_simp
  have hr' := congrArg (fun r : ℝ => (r : ℂ)) hreal
  push_cast at hr'
  have hexp : cexp (-(I * hankelOmega ν x)) * cexp (-((π / 4 : ℝ) : ℂ) * I) =
      oscE ν t * cexp (-((oscTheta ν t : ℝ) : ℂ) * I) := by
    simp only [oscE, hankelOmega, ← Complex.exp_add]
    congr 1
    rw [hxdef, oscX, oscTheta, oscXi]
    push_cast
    field_simp
    ring
  have hc : oscC ν ≠ 0 := by
    simp only [oscC]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [hankNorm1, oscY, oscW, oscC] at hc ⊢
  rw [hcp, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hc]
  push_cast at hexp ⊢
  linear_combination (hankelH1 ν x * (cexp (-(I * hankelOmega ν x)) *
      cexp (-((π : ℂ) / 4) * I))) * hr' +
    (hankelH1 ν x * (((√t : ℝ) : ℂ))⁻¹ * ((√(oscRho t) : ℝ) : ℂ)) * hexp

theorem tendsto_hankNorm1_oscX (hν : 0 < ν) :
    Tendsto (fun t => hankNorm1 ν (oscX ν t)) (𝓝[>] 0) (𝓝 1) :=
  (tendsto_hankNorm1 ν).comp (tendsto_oscX hν)

theorem tendsto_oscY (hν : 0 < ν) : Tendsto (oscY ν) (𝓝[>] 0) (𝓝 1) := by
  have hρ : Tendsto (fun t => ((√(oscRho t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto 1).comp tendsto_oscRho)
    rw [Real.sqrt_one, ofReal_one] at this
    exact this
  have hθ : Tendsto (fun t => cexp (((oscTheta ν t : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 1) := by
    have := (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (tendsto_oscTheta (ν := ν))).mul_const I)
    rw [ofReal_zero, zero_mul, Complex.exp_zero] at this
    exact this
  have h := ((tendsto_hankNorm1_oscX hν).mul hθ).div hρ one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  show hankNorm1 ν (oscX ν t) * cexp ((oscTheta ν t : ℂ) * I) / ((√(oscRho t) : ℝ) : ℂ) = oscY ν t
  have hs : ((√(oscRho t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (oscRho_pos t)).ne'
  rw [hankNorm1_oscX hν ht', mul_assoc, ← Complex.exp_add]
  field_simp
  rw [show (-1 + 1 : ℂ) = 0 by ring, mul_zero, Complex.exp_zero, mul_one]

theorem tendsto_oscYξ (hν : 0 < ν) : Tendsto (oscYξ ν) (𝓝[>] 0) (𝓝 0) := by
  have hq : Tendsto (fun t => deriv (hankelH1 ν) (oscX ν t) / hankelH1 ν (oscX ν t)) (𝓝[>] 0)
      (𝓝 I) := (tendsto_deriv_div_hankelH1 ν).comp (tendsto_oscX hν)
  have hA : Tendsto (fun t => ((ν * oscRho t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (ν : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp (tendsto_oscRho.const_mul ν)
    rw [mul_one] at this
    exact this
  have hB : Tendsto (fun t => ((t * oscRho t ^ 2 / 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * oscRho t ^ 2 / 2) (𝓝[>] 0) (𝓝 (0 * 1 ^ 2 / 2)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_oscRho.pow 2)).div_const 2
    have := (Complex.continuous_ofReal.tendsto _).comp h1
    rw [zero_mul, zero_div, ofReal_zero] at this
    exact this
  have h := (tendsto_oscY hν).mul (((hA.mul hq).add hB).sub
    (tendsto_const_nhds (x := I * (ν : ℂ))))
  rw [show (1 : ℂ) * ((ν : ℂ) * I + 0 - I * ν) = 0 by ring] at h
  refine h.congr' ?_
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), hankNorm1 ν (oscX ν t) ≠ 0 :=
    (tendsto_hankNorm1_oscX hν).eventually_ne one_ne_zero
  filter_upwards [hne] with t hN
  have hH : hankelH1 ν (oscX ν t) ≠ 0 := by
    intro h0; apply hN; simp [hankNorm1, h0]
  simp only [oscYξ, oscY, oscW, oscG]
  field_simp

end limits

/-! ### The expansion -/

/-- `T = ∑_{k<n} C_k(t)/(iν)ᵏ`. -/
noncomputable def oscT (n : ℕ) (ν t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, (debyeUo k t : ℂ) / (I * ν) ^ k

/-- `T_ξ = ∑_{k<n} A_k′(t)/(iν)ᵏ`. -/
noncomputable def oscTξ (n : ℕ) (ν t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, (oscA' k t : ℂ) / (I * ν) ^ k

/-- `T_ξξ = ∑_{k<n} A_k″(t)/(iν)ᵏ`. -/
noncomputable def oscTξξ (n : ℕ) (ν t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, (oscA'' k t : ℂ) / (I * ν) ^ k

section expansion

variable {ν : ℝ} {n : ℕ}

theorem oscH_ne_zero {t : ℝ} (ht : 0 < t) : oscH t ≠ 0 := by
  unfold oscH; have : 0 < t ^ 2 * (1 + t ^ 2) := by positivity
  linarith

theorem hasDerivAt_oscT {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscT n ν) (oscTξ n ν t * (((oscH t)⁻¹ : ℝ) : ℂ)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.range n) (x := t)
    (A := fun k y => (debyeUo k y : ℂ) / (I * ν) ^ k)
    (A' := fun k => ((deriv (debyeUo k) t : ℝ) : ℂ) / (I * ν) ^ k)
    (fun k _ => ((hasDerivAt_debyeUo k t).ofReal_comp).div_const _)
  convert h using 1
  · funext y; simp [oscT]
  · simp only [oscTξ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hh : (oscH t : ℂ) ≠ 0 := by exact_mod_cast oscH_ne_zero ht
    simp only [oscA']
    push_cast
    field_simp

theorem hasDerivAt_oscTξ {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscTξ n ν) (oscTξξ n ν t * (((oscH t)⁻¹ : ℝ) : ℂ)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.range n) (x := t)
    (A := fun k y => (oscA' k y : ℂ) / (I * ν) ^ k)
    (A' := fun k => ((deriv (fun q => deriv (debyeUo k) q * oscH q) t : ℝ) : ℂ) / (I * ν) ^ k)
    (fun k _ => ((hasDerivAt_oscA' k t).ofReal_comp).div_const _)
  convert h using 1
  · funext y; simp [oscTξ]
  · simp only [oscTξξ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hh : (oscH t : ℂ) ≠ 0 := by exact_mod_cast oscH_ne_zero ht
    simp only [oscA'']
    push_cast
    field_simp

/-- The residual: `T_ξξ + 2uT_ξ − ψ̃T = −(2u/uⁿ)A_n′`, `u = iν`. -/
theorem oscT_residual (hν : 0 < ν) (t : ℝ) :
    oscTξξ n ν t + 2 * (I * ν) * oscTξ n ν t - (oscPsi t : ℂ) * oscT n ν t =
      -(2 * (I * ν) / (I * ν) ^ n) * oscA' n t := by
  have hu : I * (ν : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hν.ne')
  rw [← osc_sum_identity hu t n]
  simp only [oscTξξ, oscTξ, oscT, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem continuous_oscT (n : ℕ) (ν : ℝ) : Continuous (oscT n ν) :=
  continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp (contDiff_debyeUo k).continuous).div_const _

theorem continuous_oscTξ (n : ℕ) (ν : ℝ) : Continuous (oscTξ n ν) :=
  continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp (((contDiff_deriv_debyeUo k).continuous).mul
      contDiff_oscH.continuous)).div_const _

theorem oscT_zero (hn : 1 ≤ n) (ν : ℝ) : oscT n ν 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [oscT]
  rw [Finset.sum_range_succ']
  simp [debyeUo]

theorem oscTξ_zero (ν : ℝ) : oscTξ n ν 0 = 0 := by
  simp [oscTξ, oscA', oscH]

theorem tendsto_oscT (hn : 1 ≤ n) : Tendsto (oscT n ν) (𝓝[>] 0) (𝓝 1) := by
  have h := ((continuous_oscT n ν).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [oscT_zero hn] at h

theorem tendsto_oscTξ : Tendsto (oscTξ n ν) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuous_oscTξ n ν).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [oscTξ_zero] at h

/-- `∫_0^{t₀} ¼(1 + 5t²) dt ≤ ¼ t₀ (1 + 5t₀²)`. -/
theorem integral_oscK_le {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∫ t in Ioc 0 t₀, |1 / 4 * (1 + 5 * t ^ 2)| ≤ t₀ * (1 / 4 * (1 + 5 * t₀ ^ 2)) := by
  have hc : Continuous fun t : ℝ => |1 / 4 * (1 + 5 * t ^ 2)| := by fun_prop
  calc ∫ t in Ioc 0 t₀, |1 / 4 * (1 + 5 * t ^ 2)|
      ≤ ∫ t in Ioc 0 t₀, (1 / 4 * (1 + 5 * t₀ ^ 2)) := by
        refine setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
          fun t ht => ?_
        rw [abs_of_pos (by positivity)]
        have : t ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
        linarith
    _ = t₀ * (1 / 4 * (1 + 5 * t₀ ^ 2)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht₀.le, smul_eq_mul]

/-- **The oscillatory expansion of `H⁽¹⁾`**: at a fixed `t₀ = cot β > 0`,
`Y = ∑_{k<n} C_k(t₀)/(iν)ᵏ + O(ν^{−n})` and `Y_ξ = ∑_{k<n} A_k′(t₀)/(iν)ᵏ + O(ν^{1−n})`. -/
theorem osc_hankel_expansion {t₀ : ℝ} (ht₀ : 0 < t₀) (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      ‖oscY ν t₀ - oscT n ν t₀‖ ≤ K / ν ^ n ∧ ‖oscYξ ν t₀ - oscTξ n ν t₀‖ ≤ K / ν ^ (n - 1) := by
  set M := ∫ t in Ioc 0 t₀, |deriv (debyeUo n) t|
  refine ⟨4 * M, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (2 * (t₀ * (1 / 4 * (1 + 5 * t₀ ^ 2))))] with ν hν hνK
  have hu : I * (ν : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hν.ne')
  set c : ℂ := 2 * (I * ν) / (I * ν) ^ n
  have hcn : ‖c‖ = 2 / ν ^ (n - 1) := by
    simp only [c, norm_div, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hν, one_mul]
    have : ν ^ n = ν * ν ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; field_simp; norm_num
  have hd : Continuous (deriv (debyeUo n)) := (contDiff_deriv_debyeUo n).continuous
  have hFi : IntegrableOn (fun t => c * ((deriv (debyeUo n) t : ℝ) : ℂ)) (Ioc 0 t₀) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp hd)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have h𝔉 : ∫ t in Ioc 0 t₀, ‖c * ((deriv (debyeUo n) t : ℝ) : ℂ)‖ = 2 / ν ^ (n - 1) * M := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcn]
    exact integral_const_mul _ _
  have hb := osc_bound (k := fun t => 1 / 4 * (1 + 5 * t ^ 2)) (φ := oscXi)
    (φ' := fun t => (oscH t)⁻¹)
    (R := fun t => oscY ν t - oscT n ν t) (P := fun t => oscYξ ν t - oscTξ n ν t)
    (F := fun t => c * ((deriv (debyeUo n) t : ℝ) : ℂ)) hν ht₀
    (fun t ht => hasDerivAt_oscXi ht.1)
    (fun t ht => by
      convert (hasDerivAt_oscY hν ht.1).sub (hasDerivAt_oscT (n := n) ht.1) using 1
      ring)
    (fun t ht => by
      have hh : (oscH t : ℂ) ≠ 0 := by exact_mod_cast oscH_ne_zero ht.1
      have hinv : (oscH t : ℂ) * (oscH t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hh
      have hres := oscT_residual (n := n) hν t
      convert (hasDerivAt_oscYξ hν ht.1).sub (hasDerivAt_oscTξ (n := n) ht.1) using 1
      simp only [oscPsi, oscA'] at hres ⊢
      push_cast at hres ⊢
      linear_combination (oscH t : ℂ)⁻¹ * hres +
        (1 / 4 * (1 + 5 * (t : ℂ) ^ 2) * oscT n ν t - c * ((deriv (debyeUo n) t : ℝ) : ℂ) -
          1 / 4 * (1 + 5 * (t : ℂ) ^ 2) * oscY ν t) * hinv)
    (by simpa using (tendsto_oscY hν).sub (tendsto_oscT (ν := ν) hn))
    (by simpa using (tendsto_oscYξ hν).sub (tendsto_oscTξ (ν := ν) (n := n)))
    (by fun_prop) hFi ((integral_oscK_le ht₀).trans (by linarith))
  rw [h𝔉] at hb
  have hpow : ν ^ n = ν * ν ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  refine ⟨hb.1.trans (le_of_eq ?_), hb.2.trans (le_of_eq ?_)⟩
  · rw [hpow]; field_simp; ring
  · field_simp; ring

end expansion

end Azurite.DLMF
