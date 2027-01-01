/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxEnv

@[expose] public section

/-!
# DLMF 10.20.4 for complex `z`

In the open upper sector `0 < ph z ≤ π − δ`, `η = δ_ΛW_n + (1 + δ_Λ)E_n` with
`|δ_Λ| = O(ν^{−2n−1})`, `|W_n| ≤ K envP` (`apprW_sector_bound`) and `|E_n| = O(envP/ν^{2n−1})`
(`errE_sector_bound_sharp` along `radArc |z| r₁ (ph z)`, `r₁ = min(|z|, ν^{−1/2}/2)`), so
`|η| ≤ K envP/ν^{2n−1}` (`etaJ_upper`). Both sides are continuous on the cut plane (`kapF` is
continuous on `ℂ`), so the bound extends to `z > 0` (`etaJ_real`), and by reflection to the lower
half-plane: **`dlmf_10_20_4_complex`** for `|ph z| ≤ π − δ`.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- **Airy factors against the envelope.** -/
theorem airy_envP_bound : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z, UpPt z →
    ‖airyAi (cN ν * zetaCut z)‖ ≤ C₁ * envP ν z ∧
    ‖airyAiD (cN ν * zetaCut z)‖ ≤
      C₂ * envP ν z * (Real.sqrt (ν ^ (2 / 3 : ℝ)) * (1 + Real.sqrt ‖zetaCut z‖)) := by
  obtain ⟨C₁, hC₁, hAi⟩ := airyAi_weighted
  obtain ⟨C₂, hC₂, hAiD⟩ := airyAiD_weighted
  refine ⟨C₁, C₂, hC₁, hC₂, fun ν hν z hz => ?_⟩
  have hνp : 0 < ν := by linarith
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : 1 ≤ c₀ := Real.one_le_rpow hν (by norm_num)
  set u := cN ν * zetaCut z
  have hu : ‖u‖ = c₀ * ‖zetaCut z‖ := by
    simp only [u, cN, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg hc₀.le]
  have he : Real.exp (-(airyZeta u).re) = kapF z ^ ν := exp_neg_re_airyZeta_scaled hνp hz
  have hq : (1 + ‖u‖) ^ (1 / 4 : ℝ) =
      (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.sqrt (1 + ‖u‖) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
  have hsq : Real.sqrt (1 + ‖u‖) ≤ Real.sqrt c₀ * (1 + Real.sqrt ‖zetaCut z‖) := by
    refine (sqrt_one_add_le (norm_nonneg _)).trans ?_
    rw [hu, Real.sqrt_mul hc₀.le]
    have : 1 ≤ Real.sqrt c₀ := by rw [Real.one_le_sqrt]; exact hc₀1
    nlinarith [Real.sqrt_nonneg ‖zetaCut z‖]
  have hP : envP ν z = (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * kapF z ^ ν := rfl
  have hP0 := envP_nonneg ν z
  constructor
  · have := hAi u; rw [he] at this
    calc _ ≤ _ := this
      _ = C₁ * envP ν z := by rw [hP]; ring
  · have := hAiD u; rw [he, hq] at this
    calc _ ≤ _ := this
      _ = C₂ * envP ν z * Real.sqrt (1 + ‖u‖) := by rw [hP]; ring
      _ ≤ _ := by gcongr

/-- **`|W_n| ≤ K envP`** on closed sectors. -/
theorem apprW_sector_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℝ, 1 ≤ ν →
    ∀ z, UpPt z → arg z ≤ π - δ → ‖apprW ν n z‖ ≤ K * envP ν z := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hA⟩ := airy_envP_bound
  choose KA hKA0 hKA using fun s => ucAh_sector_bound s hδ
  choose KB hKB0 hKB using fun s => ucBh_sector_bound0 s hδ
  choose KB' hKB'0 hKB' using fun s => ucBh_sector_bound s hδ
  set SA := ∑ s ∈ Finset.range n, KA s
  set SB := ∑ s ∈ Finset.range (n - 1), (KB s + KB' s)
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun s _ => hKA0 s
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun s _ => add_nonneg (hKB0 s) (hKB'0 s)
  refine ⟨C₁ * SA + C₂ * SB, by positivity, fun ν hν z hz ha => ?_⟩
  have hνp : 0 < ν := by linarith
  obtain ⟨h1, h2⟩ := hA ν hν z hz
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : 1 ≤ c₀ := Real.one_le_rpow hν (by norm_num)
  have hcube : c₀ ^ 3 = ν ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hνp.le]; norm_num
  have hc3 : ‖cN ν ^ 3‖ = ν ^ 2 := by
    rw [norm_pow, cN, Complex.norm_real, Real.norm_of_nonneg hc₀.le, hcube]
  have hc2 : ‖cN ν ^ 2‖ = c₀ ^ 2 := by
    rw [norm_pow, cN, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
  have hsc : Real.sqrt c₀ ≤ c₀ ^ 2 := by
    calc Real.sqrt c₀ ≤ c₀ := by
          rw [Real.sqrt_le_left hc₀.le]; nlinarith
      _ ≤ c₀ ^ 2 := by nlinarith
  set sζ := Real.sqrt ‖zetaCut z‖
  have hP0 := envP_nonneg ν z
  have hsA : ‖sumAc ucAh (cN ν) n z‖ ≤ SA := by
    unfold sumAc
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_div, norm_pow, hc3]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_pow₀ hν))).trans (hKA s z hz ha)
  have hsB : Real.sqrt c₀ * (1 + sζ) * ‖sumBc ucBh (cN ν) n z‖ ≤ SB := by
    unfold sumBc
    calc _ ≤ Real.sqrt c₀ * (1 + sζ) * ∑ s ∈ Finset.range (n - 1),
          ‖ucBh s z / ((cN ν ^ 3) ^ s * cN ν ^ 2)‖ := by gcongr; exact norm_sum_le _ _
      _ = ∑ s ∈ Finset.range (n - 1), Real.sqrt c₀ * (1 + sζ) *
          ‖ucBh s z / ((cN ν ^ 3) ^ s * cN ν ^ 2)‖ := Finset.mul_sum _ _ _
      _ ≤ SB := Finset.sum_le_sum fun s _ => by
          rw [norm_div, norm_mul, norm_pow, hc3, hc2]
          have hb := hKB s z hz ha
          have hb' := hKB' s z hz ha
          have hd : 1 ≤ (ν ^ 2) ^ s * c₀ ^ 2 :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hν)) (one_le_pow₀ hc₀1)
          have hd' : Real.sqrt c₀ ≤ (ν ^ 2) ^ s * c₀ ^ 2 :=
            hsc.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ hν)))
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          calc Real.sqrt c₀ * (1 + sζ) * ‖ucBh s z‖
              = Real.sqrt c₀ * (‖ucBh s z‖ + ‖ucBh s z‖ * sζ) := by ring
            _ ≤ ((ν ^ 2) ^ s * c₀ ^ 2) * (KB s + KB' s) := by
                have := add_le_add hb hb'
                gcongr
            _ = _ := by ring
  unfold apprW
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ C₁ * envP ν z * SA + C₂ * envP ν z * (Real.sqrt c₀ * (1 + sζ)) *
        ‖sumBc ucBh (cN ν) n z‖ := by gcongr
    _ = C₁ * envP ν z * SA + C₂ * envP ν z * (Real.sqrt c₀ * (1 + sζ) *
        ‖sumBc ucBh (cN ν) n z‖) := by ring
    _ ≤ C₁ * envP ν z * SA + C₂ * envP ν z * SB := by gcongr
    _ = _ := by ring

/-- `η = δ_Λ W_n + (1 + δ_Λ)E_n`. -/
theorem etaJ_eq_errE {ν : ℝ} (hν : 0 < ν) (n : ℕ) {δΛ : ℝ} (hδ : |δΛ| ≤ 1 / 2) (z : ℂ) :
    etaJ ν n z = δΛ * apprW ν n z +
      (1 + δΛ) * errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) z := by
  have h1 : (1 + δΛ : ℂ) ≠ 0 := by
    have : 0 < 1 + δΛ := by linarith [neg_abs_le δΛ]
    exact_mod_cast this.ne'
  have h2 : ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  simp only [etaJ, errE, besselYc, besselJsc]
  push_cast at h2 ⊢
  field_simp
  ring

/-- **The open upper sector.** -/
theorem etaJ_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) : ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧
    ∀ ν ≥ ν₀, ∀ z : ℂ, 0 < z.im → arg z ≤ π - δ →
      ‖etaJ ν n z‖ ≤ K * envP ν z / ν ^ (2 * n - 1) := by
  obtain ⟨K₁, Cδ, ν₀, hK₁, hν₀, hE⟩ := errE_sector_bound_sharp hn hδ
  obtain ⟨KW, hKW, hW⟩ := apprW_sector_bound n hδ
  have hCδ : 0 ≤ Cδ := by
    obtain ⟨δΛ, h1, -⟩ := hE ν₀ le_rfl
    have := (abs_nonneg δΛ).trans h1
    exact (div_nonneg_iff.1 this).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.2 (by positivity)))
  refine ⟨Cδ * KW + 3 / 2 * K₁, ν₀, by positivity, hν₀, fun ν hν z hz ha => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₀ hν
  have hνp : 0 < ν := by linarith
  obtain ⟨δΛ, hδ1, hδ2, hb⟩ := hE ν hν
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  set r₀ := ‖z‖
  have hr₀ : 0 < r₀ := norm_pos_iff.2 hz0
  set r₁ := min r₀ (1 / (2 * Real.sqrt ν))
  have hsν : 1 ≤ Real.sqrt ν := by rw [Real.one_le_sqrt]; exact hν1
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁h : r₁ ≤ 1 / (2 * Real.sqrt ν) := min_le_right _ _
  have hr₁1 : r₁ < 1 := hr₁h.trans_lt (by
    rw [div_lt_one (by positivity)]; linarith)
  have hνr : ν * r₁ ^ 2 ≤ 1 := by
    have h2 : r₁ ^ 2 ≤ (1 / (2 * Real.sqrt ν)) ^ 2 := pow_le_pow_left₀ hr₁.le hr₁h 2
    rw [div_pow, mul_pow, Real.sq_sqrt hνp.le] at h2
    calc ν * r₁ ^ 2 ≤ ν * (1 ^ 2 / (2 ^ 2 * ν)) := by gcongr
      _ = 1 / 4 := by field_simp; norm_num
      _ ≤ 1 := by norm_num
  have hθ0 : 0 < arg z := by
    rcases (Complex.arg_nonneg_iff.2 hz.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 hz.ne'
  have hzr : radArc r₀ r₁ (arg z) 0 = z := by
    rw [radArc_zero]; exact Complex.norm_mul_exp_arg_mul_I z
  have hb' := hb hr₁ hr₁₀ hr₁1 hνr hθ0 ha
  rw [hzr] at hb'
  have hP : pathP ν (radArc r₀ r₁ (arg z)) 0 = envP ν z := by
    simp only [pathP, envP, hzr]
  rw [hP] at hb'
  have hup : UpPt z := Or.inl hz
  have hWz := hW ν hν1 z hup ha
  have hP0 := envP_nonneg ν z
  have hδ' : |δΛ| ≤ Cδ / ν ^ (2 * n - 1) := by
    refine hδ1.trans (div_le_div_of_nonneg_left hCδ (by positivity)
      (pow_le_pow_right₀ hν1 (by omega)))
  rw [etaJ_eq_errE hνp n hδ2 z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1d : ‖((1 + δΛ : ℝ) : ℂ)‖ ≤ 3 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := abs_add_le 1 δΛ; rw [abs_one] at this; linarith
  have h1d' : ‖(1 + (δΛ : ℂ))‖ ≤ 3 / 2 := by exact_mod_cast h1d
  calc |δΛ| * ‖apprW ν n z‖ + ‖1 + (δΛ : ℂ)‖ *
        ‖errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) z‖
      ≤ Cδ / ν ^ (2 * n - 1) * (KW * envP ν z) + 3 / 2 * (K₁ * envP ν z / ν ^ (2 * n - 1)) := by
        gcongr
    _ = _ := by ring

/-- **The positive real axis**, by continuity from above. -/
theorem etaJ_real {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ∈ slitPlane → 0 ≤ z.im →
      arg z ≤ π - δ → ‖etaJ ν n z‖ ≤ K * envP ν z / ν ^ (2 * n - 1) := by
  obtain ⟨K, ν₀, hK, hν₀, hU⟩ := etaJ_upper hn hδ
  refine ⟨K, ν₀, hK, hν₀, fun ν hν z hz him ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  rcases him.lt_or_eq with him | him
  · exact hU ν hν z him ha
  -- `z = x > 0`
  have hx : 0 < z.re := by
    rcases mem_slitPlane_iff.1 hz with h | h
    · exact h
    · exact absurd him.symm h
  set x := z.re
  have hzx : z = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  set g : ℂ → ℝ := fun w => K * envP ν w / ν ^ (2 * n - 1) - ‖etaJ ν n w‖
  have hg : ContinuousAt g z := by
    have h1 := (continuousOn_envP ν).continuousAt (isOpen_slitPlane.mem_nhds hz)
    have h2 := (continuousOn_etaJ hνp n).continuousAt (isOpen_slitPlane.mem_nhds hz)
    exact ((continuousAt_const.mul h1).div_const _).sub h2.norm
  set f : ℝ → ℂ := fun θ => (x : ℂ) * cexp ((θ : ℂ) * I)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    have : Continuous f := by fun_prop
    have h0 : f 0 = z := by simp [f, hzx]
    rw [← h0]
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ g (f θ) := by
    have hpos : (0 : ℝ) < π - δ := by linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with θ hθ
    have harg : arg (f θ) = θ := by
      simp only [f]
      rw [Complex.arg_ofReal_mul hx _, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩]
    have him' : 0 < (f θ).im := by
      simp only [f, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_pos hx (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]))
    have := hU ν hν (f θ) him' (by rw [harg]; exact hθ.2.le)
    simp only [g]; linarith
  have := ge_of_tendsto (hg.tendsto.comp hf) hev
  simp only [g] at this; linarith

/-- `√2 r(z)⁻¹ = (4ζ/(1 − z²))^{1/4}` in the sense `(√2 r⁻¹)⁴ = 4ζ/(1 − z²)`; `r⁻¹` is the branch
of `q^{1/2}` positive on `(0, ∞)` (`rC_ofReal`). -/
theorem prefC_pow_four {z : ℂ} (hz : z ∈ slitPlane) (hz1 : 1 - z ^ 2 ≠ 0) :
    (((√2 : ℝ) : ℂ) * (rC z)⁻¹) ^ 4 = 4 * zetaCut z / (1 - z ^ 2) := by
  have hr := rC_ne_zero hz
  have hq := rC_sq hz
  have hs := qCut_sq hz
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [eq_div_iff hz1, mul_pow, inv_pow, show ((√2 : ℝ) : ℂ) ^ 4 = (((√2 : ℝ) : ℂ) ^ 2) ^ 2 by ring,
    h2, ← hs]
  have : (rC z ^ 4)⁻¹ = qCut z ^ 2 := by
    rw [show rC z ^ 4 = (rC z ^ 2) ^ 2 by ring, eq_comm, ← mul_eq_one_iff_eq_inv₀ (by
      exact pow_ne_zero _ (pow_ne_zero _ hr))]
    linear_combination (qCut z * rC z ^ 2 + 1) * hq
  rw [this]; ring

/-- **DLMF 10.20.4** for complex `z`, `|ph z| ≤ π − δ`:
`J_ν(νz) = (4ζ/(1 − z²))^{1/4}ν^{−1/3}(Ai(ν^{2/3}ζ) ∑_{k<n} A_k(ζ)/ν^{2k} +
Ai′(ν^{2/3}ζ) ∑_{k<n−1} B_k(ζ)/ν^{2k+4/3} + η)` with
`|η| ≤ C(1 + ν^{2/3}|ζ|)^{−1/4}F(z)^ν/ν^{2n−1}` (Olver's error bound in envelope form;
`F(z)^ν = e^{−ℜ(2/3)νζ^{3/2}}` is the size of `Ai(ν^{2/3}ζ)`; `(c³)^k = ν^{2k}`, `c = ν^{2/3}`;
the prefactor is `√2 r(z)⁻¹`, see `prefC_pow_four`). -/
theorem dlmf_10_20_4_complex {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      besselJ ν (ν * z) = ((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        (airyAi (cN ν * zetaCut z) * sumAc ucAh (cN ν) n z +
          airyAiD (cN ν * zetaCut z) * sumBc ucBh (cN ν) n z + η) ∧
      ‖η‖ ≤ C * ((1 + ‖cN ν * zetaCut z‖) ^ (-(1 / 4 : ℝ)) * kapF z ^ ν) / ν ^ (2 * n - 1) := by
  obtain ⟨K, ν₀, hK, hν₀, hR⟩ := etaJ_real hn hδ hδπ
  refine ⟨K, ν₀, hK, hν₀, fun ν hν z hz0 ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  refine ⟨etaJ ν n z, besselJ_eq_etaJ hνp n hz, ?_⟩
  change ‖etaJ ν n z‖ ≤ K * envP ν z / ν ^ (2 * n - 1)
  rcases le_or_gt 0 z.im with him | him
  · exact hR ν hν z hz him (le_of_abs_le ha)
  · -- reflect
    have hcz : conj z ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hz ⊢; simpa using hz
    have hcim : 0 ≤ (conj z).im := by simp; linarith
    have hcarg : arg (conj z) ≤ π - δ := by
      rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte]; linarith [neg_abs_le (arg z)]
    have h := hR ν hν (conj z) hcz hcim hcarg
    rwa [etaJ_conj hνp n hz, Complex.norm_conj, envP_conj ν hz] at h

end Azurite.DLMF
