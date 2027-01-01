/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section41Bound

@[expose] public section

/-!
# DLMF §10.41(ii), (iii): 10.41.3–10.41.8

The expansions of `I_ν(νz)`, `K_ν(νz)` and their derivatives as `ν → ∞` through positive reals, uniformly for
`|ph z| ≤ ½π − δ`; `0 < z < ∞` is the case `ph z = 0`. See `Section41Bound` for the method.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 10.41.7**: `η = (1 + z²)^{½} + ln(z/(1 + (1 + z²)^{½}))`. -/
noncomputable def besselEta (z : ℂ) : ℂ := (1 + z ^ 2) ^ (1 / 2 : ℂ) + log (z / (1 + (1 + z ^ 2) ^ (1 / 2 : ℂ)))

/-! ### The solutions in the variable `w = ln z` -/

theorem isDebyeSol_of_mod {ν : ℝ} (hν : 0 < ν) {F : ℂ → ℂ} (hF : IsModBesselSol ν slitPlane F) :
    IsDebyeSol ν (fun w => F (ν * cexp w)) (fun w => ν * cexp w * deriv F (ν * cexp w)) := fun w hw => by
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hz : (ν : ℂ) * cexp w ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left
    rw [re_ofReal_mul, exp_re]
    obtain ⟨l, u⟩ := abs_lt.1 hw
    exact mul_pos hν (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, u⟩))
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨h1, h2⟩ := IsODESolution.hasDerivAt isOpen_slitPlane hF hz
  have hd : HasDerivAt (fun w => (ν : ℂ) * cexp w) (ν * cexp w) w := (Complex.hasDerivAt_exp w).const_mul _
  have h4 := hd.mul (h2.comp w hd)
  refine ⟨(h1.comp w hd).congr_deriv (by ring), HasDerivAt.congr_deriv
    (show HasDerivAt (fun w => (ν : ℂ) * cexp w * deriv F (ν * cexp w)) _ w from h4) ?_⟩
  rw [show (deriv F ∘ fun w => (ν : ℂ) * cexp w) w = deriv F (ν * cexp w) from rfl]
  rw [(debyeQC_sq hw).1, show cexp (2 * w) = cexp w ^ 2 by rw [← Complex.exp_natCast_mul]; norm_num]
  have he := Complex.exp_ne_zero w
  field_simp
  ring

section Links

variable {ν : ℝ} {w : ℂ}

/-- `v = w + ln ν`, `eᵛ = νz`. -/
theorem exp_add_log (hν : 0 < ν) (w : ℂ) : cexp (w + Real.log ν) = ν * cexp w := by
  rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hν, mul_comm]

theorem log_mul_exp (hν : 0 < ν) (hw : |w.im| < π / 2) : log (ν * cexp w) = w + Real.log ν := by
  obtain ⟨l, u⟩ := abs_lt.1 hw
  have e : (w + Real.log ν).im = w.im := by simp
  rw [← exp_add_log hν, Complex.log_exp (by rw [e]; linarith [Real.pi_pos]) (by rw [e]; linarith [Real.pi_pos])]

theorem exp_neg_half_add_log (hν : 0 < ν) (w : ℂ) :
    cexp (-((w + Real.log ν) / 2)) = ((1 / √ν : ℝ) : ℂ) * cexp (-(w / 2)) := by
  have e : 1 / √ν = Real.exp (-(Real.log ν / 2)) := by
    rw [Real.exp_neg, Real.exp_half, Real.exp_log hν, one_div]
  rw [e, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

theorem exp_eta_split (s ν : ℂ) (w : ℂ) : cexp (s * ν * debyeEtaC w) = cexp (s * ν * (debyeEtaC w - cexp w)) *
    cexp (s * (ν * cexp w)) := by rw [← Complex.exp_add]; congr 1; ring

theorem debyeYK_eq (hν : 0 < ν) (hw : |w.im| < π / 2) :
    debyeYC ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w)) w =
      debyeMC w * cexp (-(w / 2)) * cexp (ν * (debyeEtaC w - cexp w)) * besselKN ν (w + Real.log ν) ∧
    debyeY1C ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselK ν) (ν * cexp w)) w =
      debyeMC w * cexp (-(w / 2)) * cexp (ν * (debyeEtaC w - cexp w)) *
        (-(ν * (debyeQC w * cexp (-w))⁻¹ * hankDNorm1L ν (w + Real.log ν + π / 2 * I)) +
          ((debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2) / 2 + ν) * besselKN ν (w + Real.log ν)) := by
  have hπ := Real.pi_pos
  obtain ⟨n1, n2, _⟩ := debyeQC_ne hw
  obtain ⟨_, s2⟩ := debyeQC_sq hw
  have hz0 : (ν : ℂ) * cexp w ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hν.ne') (Complex.exp_ne_zero w)
  have hz : (ν : ℂ) * cexp w ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left
    rw [re_ofReal_mul, exp_re]
    obtain ⟨l, u⟩ := abs_lt.1 hw
    exact mul_pos hν (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, u⟩))
  have hp : besselKPre (w + Real.log ν) = ((√(π / 2) : ℝ) : ℂ) * (((1 / √ν : ℝ) : ℂ) * cexp (-(w / 2))) *
      cexp (-(ν * cexp w)) := by rw [besselKPre, exp_neg_half_add_log hν, exp_add_log hν]
  have hK : besselK ν (ν * cexp w) = besselKPre (w + Real.log ν) * besselKN ν (w + Real.log ν) := by
    rw [← besselKL_log _ hz0, log_mul_exp hν hw, besselKL_eq_KN]
  have hK' : deriv (besselK ν) (ν * cexp w) =
      -(besselKPre (w + Real.log ν) * hankDNorm1L ν (w + Real.log ν + π / 2 * I)) := by
    rw [deriv_besselK_eq_KDL _ hz, log_mul_exp hν hw, besselKDL_eq]
  have hc : ((√(2 * ν / π) : ℝ) : ℂ) * (((√(π / 2) : ℝ) : ℂ) * ((1 / √ν : ℝ) : ℂ)) = 1 := by
    have : √(2 * ν / π) * (√(π / 2) * (1 / √ν)) = 1 := by
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity), show 2 * ν / π * (π / 2) = ν by field_simp]
      have := Real.sqrt_pos.2 hν
      field_simp
    exact_mod_cast this
  have he : cexp (((1 : ℝ) : ℂ) * ν * debyeEtaC w) * cexp (-(ν * cexp w)) = cexp (ν * (debyeEtaC w - cexp w)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · rw [debyeYC, hK, hp]
    linear_combination (debyeMC w * cexp (-(w / 2)) * besselKN ν (w + Real.log ν) *
      (cexp (((1 : ℝ) : ℂ) * ν * debyeEtaC w) * cexp (-(ν * cexp w)))) * hc +
      (debyeMC w * cexp (-(w / 2)) * besselKN ν (w + Real.log ν)) * he
  · have hE := Complex.exp_ne_zero w
    have e1 : debyeY1C ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselK ν) (ν * cexp w)) w =
        ((√(2 * ν / π) : ℝ) : ℂ) * cexp (((1 : ℝ) : ℂ) * ν * debyeEtaC w) * debyeMC w * besselKPre (w + Real.log ν) *
        (-(ν * (debyeQC w * cexp (-w))⁻¹ * hankDNorm1L ν (w + Real.log ν + π / 2 * I)) +
          ((debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2) / 2 + ν) * besselKN ν (w + Real.log ν)) := by
      rw [debyeY1C, hK, hK', Complex.exp_neg w]
      push_cast
      rw [← s2] at n1 ⊢
      field_simp
      ring
    rw [e1, hp]
    set X := -(ν * (debyeQC w * cexp (-w))⁻¹ * hankDNorm1L ν (w + Real.log ν + π / 2 * I)) +
          ((debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2) / 2 + ν) * besselKN ν (w + Real.log ν)
    linear_combination (debyeMC w * cexp (-(w / 2)) * X *
      (cexp (((1 : ℝ) : ℂ) * ν * debyeEtaC w) * cexp (-(ν * cexp w)))) * hc +
      (debyeMC w * cexp (-(w / 2)) * X) * he

theorem debyeYI_eq_top (hν : 0 < ν) (hw : |w.im| < π / 2) :
    debyeYC ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w)) w =
      debyeMC w * cexp (-(w / 2)) * cexp (-(ν * (debyeEtaC w - cexp w))) * besselIN ν (w + Real.log ν) := by
  have hπ := Real.pi_pos
  have hz0 : (ν : ℂ) * cexp w ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hν.ne') (Complex.exp_ne_zero w)
  have hp : besselIPre (w + Real.log ν) = ((1 / √(2 * π) : ℝ) : ℂ) * (((1 / √ν : ℝ) : ℂ) * cexp (-(w / 2))) *
      cexp (ν * cexp w) := by rw [besselIPre, exp_neg_half_add_log hν, exp_add_log hν]
  have hI : besselI ν (ν * cexp w) = besselIPre (w + Real.log ν) * besselIN ν (w + Real.log ν) := by
    rw [← besselIL_log _ hz0, log_mul_exp hν hw, besselIL_eq_IN]
  have hc : ((√(2 * π * ν) : ℝ) : ℂ) * (((1 / √(2 * π) : ℝ) : ℂ) * ((1 / √ν : ℝ) : ℂ)) = 1 := by
    have : √(2 * π * ν) * (1 / √(2 * π) * (1 / √ν)) = 1 := by
      rw [Real.sqrt_mul (by positivity)]
      have := Real.sqrt_pos.2 hν
      have : 0 < √(2 * π) := by positivity
      field_simp
    exact_mod_cast this
  have he : cexp (((-1 : ℝ) : ℂ) * ν * debyeEtaC w) * cexp (ν * cexp w) = cexp (-(ν * (debyeEtaC w - cexp w))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [debyeYC, hI, hp]
  linear_combination (debyeMC w * cexp (-(w / 2)) * besselIN ν (w + Real.log ν) *
    (cexp (((-1 : ℝ) : ℂ) * ν * debyeEtaC w) * cexp (ν * cexp w))) * hc +
    (debyeMC w * cexp (-(w / 2)) * besselIN ν (w + Real.log ν)) * he

/-- `I_μ(νz) = (½ν)^μ z^μ E_μ(iνz)`. -/
theorem besselI_mul_exp (hν : 0 < ν) (hw : |w.im| < π / 2) (μ : ℂ) :
    besselI μ (ν * cexp w) = cexp (μ * Real.log (ν / 2)) * cexp (μ * w) * besselE μ (I * (ν * cexp w)) := by
  have hν2 : 0 < ν / 2 := by positivity
  have h := log_mul_exp hν2 hw
  rw [besselI_eq_mul_besselE, show 1 / 2 * ((ν : ℂ) * cexp w) = ((ν / 2 : ℝ) : ℂ) * cexp w by push_cast; ring,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hν2.ne') (Complex.exp_ne_zero w)), h, ← Complex.exp_add]
  congr 2; ring

/-- The common factor near `z = 0`. -/
noncomputable def debyeBot (ν : ℝ) (w : ℂ) : ℂ :=
  debyeMC w * cexp (-(ν * debyeQC w)) * cexp (ν * log (1 + debyeQC w))

theorem debyeYI_eq_bot (hν : 0 < ν) (hw : |w.im| < π / 2) :
    debyeYC ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w)) w =
      (√(2 * π * ν) : ℝ) * cexp (ν * Real.log (ν / 2)) * (debyeBot ν w * besselE ν (I * (ν * cexp w))) ∧
    debyeY1C ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselI ν) (ν * cexp w)) w =
      (√(2 * π * ν) : ℝ) * cexp (ν * Real.log (ν / 2)) * (debyeBot ν w * besselE ν (I * (ν * cexp w))) *
          (ν * (debyeQC w)⁻¹ + (debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2) / 2 - ν) +
        (√(2 * π * ν) : ℝ) * cexp ((ν + 1) * Real.log (ν / 2)) * ν * (debyeBot ν w * (debyeQC w)⁻¹ *
          (cexp w * cexp w) * besselE (ν + 1) (I * (ν * cexp w))) := by
  have hπ := Real.pi_pos
  obtain ⟨n1, n2, _⟩ := debyeQC_ne hw
  obtain ⟨_, s2⟩ := debyeQC_sq hw
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hE := Complex.exp_ne_zero w
  have hz : (ν : ℂ) * cexp w ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left
    rw [re_ofReal_mul, exp_re]
    obtain ⟨l, u⟩ := abs_lt.1 hw
    exact mul_pos hν (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, u⟩))
  have he : cexp (((-1 : ℝ) : ℂ) * ν * debyeEtaC w) * cexp (ν * w) = cexp (-(ν * debyeQC w)) *
      cexp (ν * log (1 + debyeQC w)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, debyeEtaC]; congr 1; push_cast; ring
  constructor
  · rw [debyeYC, besselI_mul_exp hν hw, debyeBot]
    linear_combination (((√(2 * π * ν) : ℝ) : ℂ) * cexp (ν * Real.log (ν / 2)) * debyeMC w *
      besselE ν (I * (ν * cexp w))) * he
  · have e1 : cexp (((ν : ℂ) + 1) * w) = cexp (ν * w) * cexp w := by rw [← Complex.exp_add]; congr 1; ring
    have e2 : debyeY1C ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselI ν) (ν * cexp w)) w =
        ((√(2 * π * ν) : ℝ) : ℂ) * cexp (((-1 : ℝ) : ℂ) * ν * debyeEtaC w) * debyeMC w * (besselI ν (ν * cexp w) *
          (ν * (debyeQC w)⁻¹ + (debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2) / 2 - ν) +
          ν * cexp w * (debyeQC w)⁻¹ * besselI (ν + 1) (ν * cexp w)) := by
      rw [debyeY1C, besselI_deriv_add _ hz]
      push_cast
      rw [← s2] at n1 ⊢
      field_simp
      ring
    rw [e2, besselI_mul_exp hν hw, besselI_mul_exp hν hw, e1, debyeBot]
    set P := (ν : ℂ) * (debyeQC w)⁻¹ + (debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2) / 2 - ν
    linear_combination (((√(2 * π * ν) : ℝ) : ℂ) * debyeMC w * (cexp (ν * Real.log (ν / 2)) *
      besselE ν (I * (ν * cexp w)) * P + ν * cexp w * (debyeQC w)⁻¹ * (cexp ((ν + 1) * Real.log (ν / 2)) * cexp w *
        besselE (ν + 1) (I * (ν * cexp w))))) * he

end Links

/-! ### Boundary values -/

theorem debyeRay_facts {δ : ℝ} {w₀ : ℂ} (hw : |w₀.im| ≤ π / 2 - δ) (σ : ℝ) :
    (∀ t : ℝ, |(w₀ + σ * t).im| ≤ π / 2 - δ) ∧ ∀ t : ℝ, (w₀ + σ * t).re = w₀.re + σ * t :=
  ⟨fun t => by have : (w₀ + σ * t).im = w₀.im := by simp
               rwa [this], fun t => by simp⟩

theorem tendsto_besselKN_top (ν : ℂ) {ω : ℝ → ℂ} (h : ∀ t, |(ω t).im| ≤ π) (hre : Tendsto (fun t => (ω t).re) atTop atTop) :
    Tendsto (fun t => besselKN ν (ω t)) atTop (𝓝 1) ∧
    Tendsto (fun t => hankDNorm1L ν (ω t + π / 2 * I)) atTop (𝓝 1) := by
  have hπ := Real.pi_pos
  have hlim : ∀ C : ℝ, Tendsto (fun t => C * Real.exp (-(ω t).re)) atTop (𝓝 0) := fun C => by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hre).const_mul C
  constructor
  · obtain ⟨C, R, hC⟩ := besselKN_expansion ν (show 0 < π / 2 by positivity) le_rfl 1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ (hlim C)
    filter_upwards [hre.eventually_ge_atTop R] with t ht
    simpa [hankelA_zero] using hC (ω t) (by linarith [h t]) ht
  · obtain ⟨C, R, hC⟩ := hankelH1_deriv_expansion ν (show 0 < π / 2 by positivity) le_rfl 0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ (hlim C)
    filter_upwards [hre.eventually_ge_atTop R] with t ht
    obtain ⟨e1, e2⟩ := add_half_re_im (ω t)
    obtain ⟨l, u⟩ := abs_le.1 (h t)
    simpa [hankelB_zero, e1] using hC (ω t + π / 2 * I) (by rw [e2]; linarith) (by rw [e2]; linarith) (by rwa [e1])

theorem tendsto_besselIN_top (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ω : ℝ → ℂ} (h : ∀ t, |(ω t).im| ≤ π / 2 - δ)
    (hre : Tendsto (fun t => (ω t).re) atTop atTop) : Tendsto (fun t => besselIN ν (ω t)) atTop (𝓝 1) := by
  obtain ⟨C, R, hC⟩ := besselIN_expansion ν hδ hδ' 1
  have hlim : Tendsto (fun t => C * Real.exp (-(ω t).re)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hre).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [hre.eventually_ge_atTop R] with t ht
  simpa [hankelA_zero] using hC (ω t) (h t) ht

/-! ### The core estimates -/

/-- `K_ν(νz)`: `Y − T` and `Y₁ − T₁` tend to `0` along every ray, for every fixed `ν > 0`. -/
theorem debyeK_boundary {ν : ℝ} (hν0 : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) {w₀ : ℂ} (hw : |w₀.im| ≤ π / 2 - δ) :
    Tendsto (fun t : ℝ => debyeYC ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w)) (w₀ + ((1 : ℝ) : ℂ) * t) -
      1 * debyeTC ((1 : ℝ) : ℂ) (N + 1) ν (debyeQC (w₀ + ((1 : ℝ) : ℂ) * t))⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => debyeY1C ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselK ν) (ν * cexp w)) (w₀ + ((1 : ℝ) : ℂ) * t) -
      1 * debyeT1C ((1 : ℝ) : ℂ) (N + 1) ν (debyeQC (w₀ + ((1 : ℝ) : ℂ) * t))⁻¹) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  obtain ⟨r1, r2⟩ := debyeRay_facts hw 1
  set ω : ℝ → ℂ := fun t => w₀ + ((1 : ℝ) : ℂ) * t with hω
  have hst : ∀ t, |(ω t).im| < π / 2 := fun t => by linarith [r1 t]
  have hre : Tendsto (fun t => (ω t).re) atTop atTop := by
    simp only [hω, r2, one_mul]; exact tendsto_atTop_add_const_left _ _ tendsto_id
  obtain ⟨l1, l2, l3, l4⟩ := debye_limits_top hδ r1 hre
  have him : ∀ t, (ω t + Real.log ν).im = (ω t).im := fun t => by simp
  obtain ⟨k1, k2⟩ := tendsto_besselKN_top ν (ω := fun t => ω t + Real.log ν)
    (fun t => by rw [him]; linarith [hst t]) (by
      have : ∀ t, (ω t + Real.log ν).re = (ω t).re + Real.log ν := fun t => by simp
      simp only [this]; exact tendsto_atTop_add_const_right _ _ hre)
  have l5 : Tendsto (fun t => cexp (ν * (debyeEtaC (ω t) - cexp (ω t)))) atTop (𝓝 1) := by
    have := (Complex.continuous_exp.tendsto 0).comp ((l3.const_mul (ν : ℂ)).trans (by rw [mul_zero]))
    rwa [Complex.exp_zero] at this
  obtain ⟨c0, c1⟩ := continuous_debyeTC ((1 : ℝ) : ℂ) (N + 1) (ν : ℂ)
  obtain ⟨z0, z1, _⟩ := debyeTC_zero ((1 : ℝ) : ℂ) N (ν : ℂ)
  have t0 := (c0.tendsto 0).comp l4
  have t1 := (c1.tendsto 0).comp l4
  rw [z0] at t0
  rw [z1] at t1
  constructor
  · have := ((l2.mul l5).mul k1).sub t0
    rw [mul_one, mul_one, sub_self] at this
    refine this.congr fun t => ?_
    rw [one_mul, (debyeYK_eq hν0 (hst t)).1]; rfl
  · have a1 := ((l1.inv₀ one_ne_zero).const_mul (ν : ℂ)).mul k2
    have a2 := (((l4.mul ((l4.pow 2).const_sub 1)).div_const 2).add_const (ν : ℂ)).mul k1
    have := ((l2.mul l5).mul (a1.neg.add a2)).sub t1
    rw [show (1 : ℂ) * 1 * (-(ν * 1⁻¹ * 1) + (0 * (1 - 0 ^ 2) / 2 + ν) * 1) - 0 = 0 by simp] at this
    refine this.congr fun t => ?_
    rw [one_mul, (debyeYK_eq hν0 (hst t)).2]; rfl

/-- `K_ν(νz)`: `|Y − T| ≤ K/ν^{N+1}`, `|Y₁ − T₁| ≤ K/ν^N`, all `ν ≥ 1`. -/
theorem debyeK_core {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : ℝ) (w : ℂ), 1 ≤ ν → |w.im| ≤ π / 2 - δ →
    ‖debyeYC ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w)) w -
      debyeTC ((1 : ℝ) : ℂ) (N + 1) ν (debyeQC w)⁻¹‖ ≤ K / ν ^ (N + 1) ∧
    ‖debyeY1C ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselK ν) (ν * cexp w)) w -
      debyeT1C ((1 : ℝ) : ℂ) (N + 1) ν (debyeQC w)⁻¹‖ ≤ K / ν ^ N := by
  obtain ⟨K, hK0, hK⟩ := debye_compare hδ N
  refine ⟨K, hK0, fun ν w₀ hν hw => ?_⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨b0, b1⟩ := debyeK_boundary hν0 hδ N hw
  have h := hK ν 1 _ _ (√(2 * ν / π) : ℝ) 1 w₀ hν (Or.inl rfl) (isDebyeSol_of_mod hν0 (isModBesselSol_besselK ν)) hw b0 b1
  simpa only [one_mul, norm_one] using h

/-- `I_ν(νz)`: `|Y − T| ≤ K/ν^{N+1}`, `|Y₁ − T₁| ≤ K/ν^N`, `ν ≥ ν₀`. -/
theorem debyeI_core {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) : ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧
    ∀ (ν : ℝ) (w : ℂ), ν₀ ≤ ν → |w.im| ≤ π / 2 - δ →
    ‖debyeYC ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w)) w -
      debyeTC ((-1 : ℝ) : ℂ) (N + 1) ν (debyeQC w)⁻¹‖ ≤ K / ν ^ (N + 1) ∧
    ‖debyeY1C ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselI ν) (ν * cexp w)) w -
      debyeT1C ((-1 : ℝ) : ℂ) (N + 1) ν (debyeQC w)⁻¹‖ ≤ K / ν ^ N := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK0, hK⟩ := debye_compare hδ N
  obtain ⟨M, hM0, hM⟩ := exists_debyeTC_bound (N + 1) (1 / √(Real.sin δ))
  set S₁ := ∑ k ∈ Finset.range N, ‖debyeUC (k + 1) 1‖ with hS₁
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨2 * K + 2 * K * M, 1 + 2 * S₁ + 2 * K, by positivity, by linarith [hS₁0, hK0], fun ν w hν hw => ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hσn : ‖((-1 : ℝ) : ℂ)‖ = 1 := by simp
  -- `S = T(p = 1) ≠ 0`
  set S := debyeTC ((-1 : ℝ) : ℂ) (N + 1) ν 1 with hS
  have hS1 : ‖S - 1‖ ≤ 1 / 2 := by
    have e : S - 1 = ∑ k ∈ Finset.range N, (-((-1 : ℝ) : ℂ)) ^ (k + 1) * debyeUC (k + 1) 1 / (ν : ℂ) ^ (k + 1) := by
      rw [hS, debyeTC, Finset.sum_range_succ', debyeUC_zero]; simp
    rw [e]
    have : ∀ k ∈ Finset.range N, ‖(-((-1 : ℝ) : ℂ)) ^ (k + 1) * debyeUC (k + 1) 1 / (ν : ℂ) ^ (k + 1)‖ ≤
        ‖debyeUC (k + 1) 1‖ / ν := fun k _ => by
      rw [norm_div, norm_mul, norm_pow, norm_neg, hσn, one_pow, one_mul, norm_pow, norm_real, Real.norm_of_nonneg hν0.le]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hν0 (le_self_pow₀ hν1 k.succ_ne_zero)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum this).trans ?_)
    rw [← Finset.sum_div, ← hS₁, div_le_iff₀ hν0]; linarith
  have hS0 : S ≠ 0 := fun h => by rw [h, zero_sub, norm_neg, norm_one] at hS1; norm_num at hS1
  -- the limit of `Y` at `z = 0`
  set g : ℂ := ((√(2 * π * ν) : ℝ) : ℂ) * cexp (ν * Real.log (ν / 2)) *
    (1 * cexp (-(ν * 1)) * cexp (ν * log (1 + 1)) * besselE ν (I * (ν * 0))) with hg
  set κ := g / S with hκ
  have hcomp : ∀ w₀ : ℂ, |w₀.im| ≤ π / 2 - δ →
      ‖debyeYC ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w)) w₀ -
        κ * debyeTC ((-1 : ℝ) : ℂ) (N + 1) ν (debyeQC w₀)⁻¹‖ ≤ ‖κ‖ * K / ν ^ (N + 1) ∧
      ‖debyeY1C ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w))
          (fun w => ν * cexp w * deriv (besselI ν) (ν * cexp w)) w₀ -
        κ * debyeT1C ((-1 : ℝ) : ℂ) (N + 1) ν (debyeQC w₀)⁻¹‖ ≤ ‖κ‖ * K / ν ^ N := fun w₀ hw₀ => by
    obtain ⟨r1, r2⟩ := debyeRay_facts hw₀ (-1)
    set ω : ℝ → ℂ := fun t => w₀ + ((-1 : ℝ) : ℂ) * t with hω
    have hst : ∀ t, |(ω t).im| < π / 2 := fun t => by linarith [r1 t]
    have hre : Tendsto (fun t => (ω t).re) atTop atBot := by
      simp only [hω, r2, neg_one_mul]
      exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
    obtain ⟨q1, m1, e0⟩ := debye_limits_bot hre
    have hEc : ∀ μ : ℂ, Tendsto (fun t => besselE μ (I * (ν * cexp (ω t)))) atTop (𝓝 (besselE μ (I * (ν * 0)))) := fun μ =>
      ((differentiable_besselE_z μ).continuous.tendsto _).comp ((e0.const_mul (ν : ℂ)).const_mul I)
    have hlog : Tendsto (fun t => log (1 + debyeQC (ω t))) atTop (𝓝 (log (1 + 1))) :=
      ((continuousAt_clog (x := 1 + 1) (by rw [mem_slitPlane_iff]; left; norm_num)).tendsto).comp (q1.const_add 1)
    have hB : Tendsto (fun t => debyeBot ν (ω t)) atTop (𝓝 (1 * cexp (-(ν * 1)) * cexp (ν * log (1 + 1)))) :=
      (m1.mul ((Complex.continuous_exp.tendsto _).comp (q1.const_mul (ν : ℂ)).neg)).mul
        ((Complex.continuous_exp.tendsto _).comp (hlog.const_mul (ν : ℂ)))
    have hp : Tendsto (fun t => (debyeQC (ω t))⁻¹) atTop (𝓝 1) := by simpa using q1.inv₀ one_ne_zero
    obtain ⟨c0, c1⟩ := continuous_debyeTC ((-1 : ℝ) : ℂ) (N + 1) (ν : ℂ)
    have t0 := (c0.tendsto 1).comp hp
    have t1 := (c1.tendsto 1).comp hp
    rw [(debyeTC_zero ((-1 : ℝ) : ℂ) N (ν : ℂ)).2.2] at t1
    have hY := (hB.mul (hEc ν)).const_mul (((√(2 * π * ν) : ℝ) : ℂ) * cexp (ν * Real.log (ν / 2)))
    refine hK ν (-1) _ _ (√(2 * π * ν) : ℝ) κ w₀ hν1 (Or.inr rfl) (isDebyeSol_of_mod hν0 (isModBesselSol_besselI ν)) hw₀
      ?_ ?_
    · have := hY.sub (t0.const_mul κ)
      rw [← hg, ← hS, hκ, div_mul_cancel₀ _ hS0, sub_self] at this
      refine this.congr fun t => ?_
      rw [(debyeYI_eq_bot hν0 (hst t)).1]; rfl
    · have a1 := hY.mul (((hp.const_mul (ν : ℂ)).add ((hp.mul ((hp.pow 2).const_sub 1)).div_const 2)).sub_const (ν : ℂ))
      have a2 := (((hB.mul hp).mul (e0.mul e0)).mul (hEc (ν + 1))).const_mul
        (((√(2 * π * ν) : ℝ) : ℂ) * cexp ((ν + 1) * Real.log (ν / 2)) * ν)
      have := (a1.add a2).sub (t1.const_mul κ)
      rw [show ((ν : ℂ) * 1 + 1 * (1 - 1 ^ 2) / 2 - ν) = 0 by ring] at this
      simp only [mul_zero, zero_mul, add_zero, sub_zero] at this
      refine this.congr fun t => ?_
      rw [(debyeYI_eq_bot hν0 (hst t)).2]; rfl
  -- `κ` from `z → +∞`
  have hκ1 : ‖1 - κ‖ ≤ ‖κ‖ * K / ν ^ (N + 1) := by
    have hw0 : |(0 : ℂ).im| ≤ π / 2 - δ := by simpa using hδ'
    obtain ⟨r1, r2⟩ := debyeRay_facts hw0 1
    set ω : ℝ → ℂ := fun t => 0 + ((1 : ℝ) : ℂ) * t with hω
    have hst : ∀ t, |(ω t).im| < π / 2 := fun t => by linarith [r1 t]
    have hre : Tendsto (fun t => (ω t).re) atTop atTop := by
      simp only [hω, r2, one_mul]; exact tendsto_atTop_add_const_left _ _ tendsto_id
    obtain ⟨_, l2, l3, l4⟩ := debye_limits_top hδ r1 hre
    have him : ∀ t, (ω t + Real.log ν).im = (ω t).im := fun t => by simp
    have k1 := tendsto_besselIN_top ν hδ hδ' (ω := fun t => ω t + Real.log ν)
      (fun t => by rw [him]; exact r1 t) (by
        have : ∀ t, (ω t + Real.log ν).re = (ω t).re + Real.log ν := fun t => by simp
        simp only [this]; exact tendsto_atTop_add_const_right _ _ hre)
    have l5 : Tendsto (fun t => cexp (-(ν * (debyeEtaC (ω t) - cexp (ω t))))) atTop (𝓝 1) := by
      have := (Complex.continuous_exp.tendsto 0).comp (((l3.const_mul (ν : ℂ)).neg).trans (by rw [mul_zero, neg_zero]))
      rwa [Complex.exp_zero] at this
    have t0 := ((continuous_debyeTC ((-1 : ℝ) : ℂ) (N + 1) (ν : ℂ)).1.tendsto 0).comp l4
    rw [(debyeTC_zero ((-1 : ℝ) : ℂ) N (ν : ℂ)).1] at t0
    have hlim := (((l2.mul l5).mul k1).sub (t0.const_mul κ)).norm
    rw [mul_one, mul_one, mul_one] at hlim
    refine le_of_tendsto hlim (Eventually.of_forall fun t => ?_)
    have := (hcomp (ω t) (r1 t)).1
    rw [debyeYI_eq_top hν0 (hst t)] at this
    exact this
  have hKν : K / ν ^ (N + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : ν ≤ ν ^ (N + 1) := le_self_pow₀ hν1 N.succ_ne_zero
    linarith
  have hκ2 : ‖κ‖ ≤ 2 := by
    have h1 : ‖κ‖ ≤ 1 + ‖1 - κ‖ := by
      calc ‖κ‖ = ‖1 - (1 - κ)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_one])
    have h2 : ‖κ‖ * K / ν ^ (N + 1) ≤ ‖κ‖ * (1 / 2) := by rw [mul_div_assoc]; gcongr
    linarith
  obtain ⟨h1, h2⟩ := hcomp w hw
  obtain ⟨m0, m1⟩ := hM ((-1 : ℝ) : ℂ) ν (debyeQC w)⁻¹ hσn hν1 (norm_debyeP_facts hδ hw).1
  have hpow : ν ^ N ≤ ν ^ (N + 1) := pow_le_pow_right₀ hν1 N.le_succ
  have hκ3 : ‖1 - κ‖ ≤ 2 * K / ν ^ (N + 1) := hκ1.trans (by gcongr)
  constructor
  · set Y := debyeYC ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w)) w
    set T := debyeTC ((-1 : ℝ) : ℂ) (N + 1) ν (debyeQC w)⁻¹
    calc ‖Y - T‖ = ‖(Y - κ * T) - (1 - κ) * T‖ := by congr 1; ring
      _ ≤ 2 * K / ν ^ (N + 1) + 2 * K / ν ^ (N + 1) * M := by
          refine (norm_sub_le _ _).trans (add_le_add (h1.trans (by gcongr)) ?_)
          rw [norm_mul]; gcongr
      _ = _ := by ring
  · set Y := debyeY1C ((-1 : ℝ) : ℂ) (√(2 * π * ν) : ℝ) ν (fun w => besselI ν (ν * cexp w))
      (fun w => ν * cexp w * deriv (besselI ν) (ν * cexp w)) w
    set T := debyeT1C ((-1 : ℝ) : ℂ) (N + 1) ν (debyeQC w)⁻¹
    calc ‖Y - T‖ = ‖(Y - κ * T) - (1 - κ) * T‖ := by congr 1; ring
      _ ≤ 2 * K / ν ^ N + 2 * K / ν ^ N * M := by
          refine (norm_sub_le _ _).trans (add_le_add (h2.trans (by gcongr)) ?_)
          rw [norm_mul]
          have : ‖1 - κ‖ ≤ 2 * K / ν ^ N := hκ3.trans (by gcongr)
          gcongr
      _ = _ := by ring

/-! ### Derivatives: the `V_k` -/

theorem debyeVC_succ (k : ℕ) (p : ℂ) : debyeVC (k + 1) p = debyeUC (k + 1) p +
    (debyeUCD k p * debyeHC p - 1 / 2 * (p * (1 - p ^ 2)) * debyeUC k p) := by
  have c1 : (algebraMap ℝ ℂ) (1 / 2) = 1 / 2 := by simp
  rw [debyeVC, debyeVPoly]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C]
  rw [c1, debyeUC, debyeUC, debyeUCD, debyeHC]; ring

theorem debyeVC_zero (p : ℂ) : debyeVC 0 p = 1 := by simp [debyeVC, debyeVPoly]

/-- `T − σ(T₁ − ½p(1 − p²)T)/ν = ∑_{k≤N}(−σ)^kV_k/ν^k + O(ν^{−N−1})`, exactly. -/
theorem debyeVT_identityC (σ c p : ℂ) (N : ℕ) :
    debyeTC σ (N + 1) c p - σ * (debyeT1C σ (N + 1) c p - 1 / 2 * (p * (1 - p ^ 2)) * debyeTC σ (N + 1) c p) / c =
      ∑ k ∈ Finset.range (N + 1), (-σ) ^ k * debyeVC k p / c ^ k +
        (-σ) ^ (N + 1) * (debyeUCD N p * debyeHC p - 1 / 2 * (p * (1 - p ^ 2)) * debyeUC N p) / c ^ (N + 1) := by
  induction N with
  | zero =>
    simp only [debyeTC, debyeT1C, zero_add, Finset.sum_range_one, pow_zero, debyeUC_zero, debyeUCD_zero, debyeVC_zero, pow_one]
    ring
  | succ N ih =>
    have h1 : debyeT1C σ (N + 1 + 1) c p = debyeT1C σ (N + 1) c p +
        (-σ) ^ (N + 1) * (debyeUCD (N + 1) p * debyeHC p) / c ^ (N + 1) := Finset.sum_range_succ _ _
    have h0 : debyeTC σ (N + 1 + 1) c p = debyeTC σ (N + 1) c p + (-σ) ^ (N + 1) * debyeUC (N + 1) p / c ^ (N + 1) :=
      Finset.sum_range_succ _ _
    have h3 : c ^ (N + 1 + 1) = c ^ (N + 1) * c := pow_succ _ _
    rw [Finset.sum_range_succ _ (N + 1), debyeVC_succ, h1, h0, h3, pow_succ (-σ) (N + 1)]
    have e : ∀ x y : ℂ, x / (c ^ (N + 1) * y) = x / c ^ (N + 1) / y := fun x y => by rw [div_div]
    simp only [e]
    linear_combination ih

/-- From `Y`, `Y₁` to the derivative. -/
theorem debye_deriv_core {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (K : ℝ) : ∃ K' : ℝ, ∀ (ν σ : ℝ) (w Y Y₁ : ℂ), 1 ≤ ν →
    (σ = 1 ∨ σ = -1) → |w.im| ≤ π / 2 - δ → ‖Y - debyeTC σ (N + 1) ν (debyeQC w)⁻¹‖ ≤ K / ν ^ (N + 1) →
    ‖Y₁ - debyeT1C σ (N + 1) ν (debyeQC w)⁻¹‖ ≤ K / ν ^ N →
    ‖(Y - σ * (Y₁ - 1 / 2 * ((debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2)) * Y) / ν) -
      ∑ k ∈ Finset.range (N + 1), (-(σ : ℂ)) ^ k * debyeVC k (debyeQC w)⁻¹ / (ν : ℂ) ^ k‖ ≤ K' / ν ^ (N + 1) := by
  set B := 1 / √(Real.sin δ)
  obtain ⟨M, hM0, hM⟩ := exists_bound_ball (f := fun p => debyeUCD N p * debyeHC p - 1 / 2 * (p * (1 - p ^ 2)) * debyeUC N p)
    (((continuous_debyeUCD N).mul continuous_debyeHC).sub ((by fun_prop : Continuous fun p : ℂ => 1 / 2 * (p * (1 - p ^ 2))).mul
      (continuous_debyeUC N))) B
  obtain ⟨M', hM0', hM'⟩ := exists_bound_ball (f := fun p : ℂ => 1 / 2 * (p * (1 - p ^ 2))) (by fun_prop) B
  refine ⟨|K| + (|K| + M' * |K|) + M, fun ν σ w Y Y₁ hν hσ hw h0 h1 => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hp := (norm_debyeP_facts hδ hw).1
  set p := (debyeQC w)⁻¹
  have hid := debyeVT_identityC (σ : ℂ) (ν : ℂ) p N
  have a0 : ‖Y - debyeTC σ (N + 1) ν p‖ ≤ |K| / ν ^ (N + 1) := h0.trans (by gcongr; exact le_abs_self K)
  have a1 : ‖Y₁ - debyeT1C σ (N + 1) ν p‖ ≤ |K| / ν ^ N := h1.trans (by gcongr; exact le_abs_self K)
  have hνn : ‖(ν : ℂ)‖ = ν := by rw [norm_real, Real.norm_of_nonneg hν0.le]
  have e : (Y - σ * (Y₁ - 1 / 2 * (p * (1 - p ^ 2)) * Y) / ν) -
      ∑ k ∈ Finset.range (N + 1), (-(σ : ℂ)) ^ k * debyeVC k p / (ν : ℂ) ^ k =
      (Y - debyeTC σ (N + 1) ν p) - σ * ((Y₁ - debyeT1C σ (N + 1) ν p) - 1 / 2 * (p * (1 - p ^ 2)) *
        (Y - debyeTC σ (N + 1) ν p)) / ν +
      (-(σ : ℂ)) ^ (N + 1) * (debyeUCD N p * debyeHC p - 1 / 2 * (p * (1 - p ^ 2)) * debyeUC N p) / (ν : ℂ) ^ (N + 1) := by
    linear_combination hid
  rw [e]
  have b2 : ‖(σ : ℂ) * ((Y₁ - debyeT1C σ (N + 1) ν p) - 1 / 2 * (p * (1 - p ^ 2)) * (Y - debyeTC σ (N + 1) ν p)) / ν‖ ≤
      (|K| + M' * |K|) / ν ^ (N + 1) := by
    rw [norm_div, norm_mul, hσn, one_mul, hνn, pow_succ ν N, ← div_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) hν0.le
    rw [add_div, norm_mul]
    refine add_le_add a1 ?_
    have : |K| / ν ^ (N + 1) ≤ |K| / ν ^ N :=
      div_le_div_of_nonneg_left (abs_nonneg K) (by positivity) (pow_le_pow_right₀ hν N.le_succ)
    calc _ ≤ M' * (|K| / ν ^ N) := mul_le_mul (hM' p hp) (a0.trans this) (norm_nonneg _) hM0'
      _ = _ := by ring
  have b3 : ‖(-(σ : ℂ)) ^ (N + 1) * (debyeUCD N p * debyeHC p - 1 / 2 * (p * (1 - p ^ 2)) * debyeUC N p) /
      (ν : ℂ) ^ (N + 1)‖ ≤ M / ν ^ (N + 1) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, hσn, one_pow, one_mul, norm_pow, hνn]
    gcongr
    exact hM p hp
  calc _ ≤ |K| / ν ^ (N + 1) + (|K| + M' * |K|) / ν ^ (N + 1) + M / ν ^ (N + 1) :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add a0 b2)) b3)
    _ = _ := by ring

/-- `F′(νz)` by `Y`, `Y₁`. -/
theorem debye_deriv_eq {ν σ : ℝ} (hν : 0 < ν) (hσ : σ = 1 ∨ σ = -1) (c : ℂ) (F : ℂ → ℂ) {w : ℂ} (hw : |w.im| < π / 2) :
    c * cexp (σ * ν * debyeEtaC w) * (cexp w * deriv F (ν * cexp w)) / debyeMC w =
      -σ * (debyeYC σ c ν (fun w => F (ν * cexp w)) w - σ * (debyeY1C σ c ν (fun w => F (ν * cexp w))
        (fun w => ν * cexp w * deriv F (ν * cexp w)) w - 1 / 2 * ((debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2)) *
          debyeYC σ c ν (fun w => F (ν * cexp w)) w) / ν) := by
  obtain ⟨n1, n2, _⟩ := debyeQC_ne hw
  obtain ⟨_, s2⟩ := debyeQC_sq hw
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  rw [debyeYC, debyeY1C]
  generalize cexp (σ * ν * debyeEtaC w) = E
  generalize deriv F (ν * cexp w) = F1
  generalize F (ν * cexp w) = F0
  rw [← s2] at n1 ⊢
  rcases hσ with rfl | rfl <;> push_cast <;> field_simp <;> ring

/-! ### 10.41.3–10.41.6 -/

theorem debye_at_log {z : ℂ} (hz : z ≠ 0) (ha : |arg z| < π / 2) :
    debyeQC (log z) = (1 + z ^ 2) ^ (1 / 2 : ℂ) ∧ debyeMC (log z) = (1 + z ^ 2) ^ (1 / 4 : ℂ) ∧
    (debyeQC (log z))⁻¹ = (1 + z ^ 2) ^ (-1 / 2 : ℂ) ∧ debyeEtaC (log z) = besselEta z := by
  have hπ := Real.pi_pos
  have e : cexp (2 * log z) = z ^ 2 := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_natCast_mul, Complex.exp_log hz]
  have hw : |(log z).im| < π / 2 := by rwa [Complex.log_im]
  have q : debyeQC (log z) = (1 + z ^ 2) ^ (1 / 2 : ℂ) := by rw [debyeQC, e]
  refine ⟨q, by rw [debyeMC, e], by rw [q, ← cpow_neg]; norm_num, ?_⟩
  have hre := debyeQC_re_pos hw
  have h1 : 0 < (1 + debyeQC (log z)).re := by rw [add_re, one_re]; linarith
  have h10 : 1 + debyeQC (log z) ≠ 0 := (debyeQC_ne hw).2.2
  have hb := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have ha' := abs_lt.1 ha
  have hl : log z - log (1 + debyeQC (log z)) = log (z / (1 + debyeQC (log z))) := by
    have hi : (log z - log (1 + debyeQC (log z))).im = arg z - arg (1 + debyeQC (log z)) := by
      rw [sub_im, log_im, log_im]
    rw [← Complex.log_exp (x := log z - log (1 + debyeQC (log z))) (by rw [hi]; linarith) (by rw [hi]; linarith),
      Complex.exp_sub, Complex.exp_log hz, Complex.exp_log h10]
  rw [debyeEtaC, besselEta, ← q, ← hl]; ring

/-- **DLMF 10.41.3**: `I_ν(νz) = e^{νη}/((2πν)^{½}(1+z²)^{¼}) (∑_{k≤N}U_k(p)/ν^k + O(ν^{−N−1}))` as `ν → ∞` through
positive reals, uniformly for `|ph z| ≤ ½π − δ` (§10.41(iii)), in particular for `0 < z < ∞` (§10.41(ii));
`p = (1 + z²)^{−½}` (10.41.8). -/
theorem dlmf_10_41_3 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) : ∃ K ν₀ : ℝ, ∀ (ν : ℝ) (z : ℂ), ν₀ ≤ ν → z ≠ 0 →
    |arg z| ≤ π / 2 - δ → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
      besselI ν (ν * z) = cexp (ν * besselEta z) / ((√(2 * π * ν) : ℝ) * (1 + z ^ 2) ^ (1 / 4 : ℂ)) *
        (∑ k ∈ Finset.range (N + 1), debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ) := by
  obtain ⟨K, ν₀, _, h1, h⟩ := debyeI_core hδ hδ' N
  refine ⟨K, ν₀, fun ν z hν hz ha => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hw : |(log z).im| ≤ π / 2 - δ := by rwa [Complex.log_im]
  have hw' : |(log z).im| < π / 2 := by linarith
  obtain ⟨_, m, p, η⟩ := debye_at_log hz (by linarith : |arg z| < π / 2)
  have hb := (h ν (log z) hν hw).1
  refine ⟨_, hb, ?_⟩
  have hs : (((√(2 * π * ν) : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)).ne'
  have hm := (debyeQC_ne hw').2.1
  have hT : debyeTC ((-1 : ℝ) : ℂ) (N + 1) ν (debyeQC (log z))⁻¹ =
      ∑ k ∈ Finset.range (N + 1), debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k := by
    rw [debyeTC, p]; exact Finset.sum_congr rfl fun k _ => by simp
  have hE := Complex.exp_ne_zero (ν * besselEta z)
  rw [← hT, add_sub_cancel, debyeYC, Complex.exp_log hz, ← m, η,
    show ((-1 : ℝ) : ℂ) * ν * besselEta z = -(ν * besselEta z) by push_cast; ring, Complex.exp_neg]
  field_simp

/-- **DLMF 10.41.4**: `K_ν(νz) = (π/(2ν))^{½}e^{−νη}/(1+z²)^{¼} (∑_{k≤N}(−1)^kU_k(p)/ν^k + O(ν^{−N−1}))`, uniformly for
`|ph z| ≤ ½π − δ`; here for all `ν ≥ 1`. -/
theorem dlmf_10_41_4 {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ K : ℝ, ∀ (ν : ℝ) (z : ℂ), 1 ≤ ν → z ≠ 0 →
    |arg z| ≤ π / 2 - δ → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
      besselK ν (ν * z) = (√(π / (2 * ν)) : ℝ) * cexp (-(ν * besselEta z)) / (1 + z ^ 2) ^ (1 / 4 : ℂ) *
        (∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ) := by
  have hπ := Real.pi_pos
  obtain ⟨K, _, h⟩ := debyeK_core hδ N
  refine ⟨K, fun ν z hν hz ha => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hw : |(log z).im| ≤ π / 2 - δ := by rwa [Complex.log_im]
  have hw' : |(log z).im| < π / 2 := by linarith
  obtain ⟨_, m, p, η⟩ := debye_at_log hz (by linarith : |arg z| < π / 2)
  refine ⟨_, (h ν (log z) hν hw).1, ?_⟩
  have hs : (((√(π / (2 * ν)) : ℝ)) : ℂ) * ((√(2 * ν / π) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show π / (2 * ν) * (2 * ν / π) = 1 by field_simp, Real.sqrt_one,
      ofReal_one]
  have hm := (debyeQC_ne hw').2.1
  have hT : debyeTC ((1 : ℝ) : ℂ) (N + 1) ν (debyeQC (log z))⁻¹ =
      ∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k := by
    rw [debyeTC, p]; exact Finset.sum_congr rfl fun k _ => by simp
  have hE : cexp (-(ν * besselEta z)) * cexp (ν * besselEta z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [← hT, add_sub_cancel, debyeYC, Complex.exp_log hz, ← m, η,
    show ((1 : ℝ) : ℂ) * ν * besselEta z = ν * besselEta z by push_cast; ring]
  rw [show ∀ a b c d e f : ℂ, a * b / c * (d * e * (c * f)) = (a * d) * (b * e) * (c / c * f) from fun a b c d e f => by ring,
    hs, hE, div_self hm]
  ring

/-- **DLMF 10.41.5**: `I_ν′(νz) = (1+z²)^{¼}e^{νη}/((2πν)^{½}z) (∑_{k≤N}V_k(p)/ν^k + O(ν^{−N−1}))`, uniformly for
`|ph z| ≤ ½π − δ`. -/
theorem dlmf_10_41_5 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) : ∃ K ν₀ : ℝ, ∀ (ν : ℝ) (z : ℂ), ν₀ ≤ ν → z ≠ 0 →
    |arg z| ≤ π / 2 - δ → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
      deriv (besselI ν) (ν * z) = (1 + z ^ 2) ^ (1 / 4 : ℂ) * cexp (ν * besselEta z) / ((√(2 * π * ν) : ℝ) * z) *
        (∑ k ∈ Finset.range (N + 1), debyeVC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ) := by
  obtain ⟨K, ν₀, _, h1, h⟩ := debyeI_core hδ hδ' N
  obtain ⟨K', h'⟩ := debye_deriv_core hδ N K
  refine ⟨K', ν₀, fun ν z hν hz ha => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hw : |(log z).im| ≤ π / 2 - δ := by rwa [Complex.log_im]
  have hw' : |(log z).im| < π / 2 := by linarith
  obtain ⟨_, m, p, η⟩ := debye_at_log hz (by linarith : |arg z| < π / 2)
  obtain ⟨b0, b1⟩ := h ν (log z) hν hw
  have hd := debye_deriv_eq hν0 (Or.inr rfl) (√(2 * π * ν) : ℝ) (besselI ν) hw'
  refine ⟨_, h' ν (-1) (log z) _ _ (by linarith) (Or.inr rfl) hw b0 b1, ?_⟩
  have hs : (((√(2 * π * ν) : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)).ne'
  have hm := (debyeQC_ne hw').2.1
  have hT : ∑ k ∈ Finset.range (N + 1), (-((-1 : ℝ) : ℂ)) ^ k * debyeVC k (debyeQC (log z))⁻¹ / (ν : ℂ) ^ k =
      ∑ k ∈ Finset.range (N + 1), debyeVC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k := by
    rw [p]; exact Finset.sum_congr rfl fun k _ => by simp
  rw [← hT, add_sub_cancel]
  rw [show -((-1 : ℝ) : ℂ) = 1 by push_cast; ring, one_mul] at hd
  rw [← hd, Complex.exp_log hz, ← m, η, show ((-1 : ℝ) : ℂ) * ν * besselEta z = -(ν * besselEta z) by push_cast; ring,
    Complex.exp_neg]
  have hE := Complex.exp_ne_zero (ν * besselEta z)
  field_simp

/-- **DLMF 10.41.6**: `K_ν′(νz) = −(π/(2ν))^{½}(1+z²)^{¼}e^{−νη}/z (∑_{k≤N}(−1)^kV_k(p)/ν^k + O(ν^{−N−1}))`, uniformly for
`|ph z| ≤ ½π − δ`; here for all `ν ≥ 1`. -/
theorem dlmf_10_41_6 {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ K : ℝ, ∀ (ν : ℝ) (z : ℂ), 1 ≤ ν → z ≠ 0 →
    |arg z| ≤ π / 2 - δ → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
      deriv (besselK ν) (ν * z) = -((√(π / (2 * ν)) : ℝ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) * cexp (-(ν * besselEta z)) / z *
        (∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeVC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ)) := by
  have hπ := Real.pi_pos
  obtain ⟨K, _, h⟩ := debyeK_core hδ N
  obtain ⟨K', h'⟩ := debye_deriv_core hδ N K
  refine ⟨K', fun ν z hν hz ha => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hw : |(log z).im| ≤ π / 2 - δ := by rwa [Complex.log_im]
  have hw' : |(log z).im| < π / 2 := by linarith
  obtain ⟨_, m, p, η⟩ := debye_at_log hz (by linarith : |arg z| < π / 2)
  obtain ⟨b0, b1⟩ := h ν (log z) hν hw
  have hd := debye_deriv_eq hν0 (Or.inl rfl) (√(2 * ν / π) : ℝ) (besselK ν) hw'
  refine ⟨_, h' ν 1 (log z) _ _ hν (Or.inl rfl) hw b0 b1, ?_⟩
  have hs : (((√(π / (2 * ν)) : ℝ)) : ℂ) * ((√(2 * ν / π) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show π / (2 * ν) * (2 * ν / π) = 1 by field_simp, Real.sqrt_one,
      ofReal_one]
  have hm := (debyeQC_ne hw').2.1
  have hT : ∑ k ∈ Finset.range (N + 1), (-((1 : ℝ) : ℂ)) ^ k * debyeVC k (debyeQC (log z))⁻¹ / (ν : ℂ) ^ k =
      ∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeVC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k := by
    rw [p]; exact Finset.sum_congr rfl fun k _ => by simp
  have hE : cexp (-(ν * besselEta z)) * cexp (ν * besselEta z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [← hT, add_sub_cancel]
  rw [show -((1 : ℝ) : ℂ) = -1 by push_cast; ring, neg_one_mul] at hd
  rw [← neg_eq_iff_eq_neg.2 hd, Complex.exp_log hz, ← m, η,
    show ((1 : ℝ) : ℂ) * ν * besselEta z = ν * besselEta z by push_cast; ring]
  rw [show ∀ a b c d e f g : ℂ, -(a * b * c / d * -(e * f * (d * g) / b)) = (a * e) * (c * f) * (b / b) * (d / d * g) from
    fun a b c d e f g => by ring, hs, hE, div_self hm, div_self hz]
  ring

end Azurite.DLMF
