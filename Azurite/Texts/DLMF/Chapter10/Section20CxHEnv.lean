/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHPath

@[expose] public section

/-!
# The recessive envelope for `H^{(1)}`

`envPH ν z = (1 + |ν^{2/3}ζ|)^{−1/4}F(z)^{−ν}` (`= (1 + |u|)^{−1/4}e^{ℜξ(u)}`, the size of
`Ai(uω)` for `ph u ≤ 0`). In the upper half-plane `|𝒜(u)| ≤ C envPH`,
`|𝒜′(u)| ≤ C envPH·ν^{1/3}(1 + |ζ|^{1/2})` (`aiW_envPH_bound`), hence `|W^H_n| ≤ K envPH` on closed
sectors, uniformly in `ν ≥ 1` (`apprWH_sector_bound`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- The recessive envelope `(1 + |ν^{2/3}ζ|)^{−1/4}F(z)^{−ν}`. -/
noncomputable def envPH (ν : ℝ) (z : ℂ) : ℝ :=
  (1 + ‖cN ν * zetaCut z‖) ^ (-(1 / 4 : ℝ)) * (kapF z ^ ν)⁻¹

theorem envPH_nonneg (ν : ℝ) (z : ℂ) : 0 ≤ envPH ν z := by
  unfold envPH
  have := kapF_nonneg z
  positivity

/-- **The rotated Airy factors against the recessive envelope.** -/
theorem aiW_envPH_bound : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z, UpPt z →
    ‖aiW (cN ν * zetaCut z)‖ ≤ C₁ * envPH ν z ∧
    ‖aiWD (cN ν * zetaCut z)‖ ≤
      C₂ * envPH ν z * (Real.sqrt (ν ^ (2 / 3 : ℝ)) * (1 + Real.sqrt ‖zetaCut z‖)) := by
  obtain ⟨C, hC, hP⟩ := airy_partner_weighted
  refine ⟨C, C, hC, hC, fun ν hν z hz => ?_⟩
  have hνp : 0 < ν := by linarith
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : 1 ≤ c₀ := Real.one_le_rpow hν (by norm_num)
  set u := cN ν * zetaCut z
  have hu : ‖u‖ = c₀ * ‖zetaCut z‖ := by
    simp only [u, cN, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg hc₀.le]
  have harg : arg u ≤ 0 := arg_scaled_zeta_nonpos hνp hz
  have he : Real.exp (airyZeta u).re = (kapF z ^ ν)⁻¹ := by
    rw [← exp_neg_re_airyZeta_scaled hνp hz, ← Real.exp_neg, neg_neg]; rfl
  obtain ⟨h1, h2⟩ := (hP u).1 harg
  have hq : (1 + ‖u‖) ^ (1 / 4 : ℝ) =
      (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.sqrt (1 + ‖u‖) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
  have hsq : Real.sqrt (1 + ‖u‖) ≤ Real.sqrt c₀ * (1 + Real.sqrt ‖zetaCut z‖) := by
    refine (sqrt_one_add_le (norm_nonneg _)).trans ?_
    rw [hu, Real.sqrt_mul hc₀.le]
    have : 1 ≤ Real.sqrt c₀ := by rw [Real.one_le_sqrt]; exact hc₀1
    nlinarith [Real.sqrt_nonneg ‖zetaCut z‖]
  have hP' : envPH ν z = (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * (kapF z ^ ν)⁻¹ := rfl
  have hP0 := envPH_nonneg ν z
  have hω : cexp (2 * π * I / 3) = omegaA := rfl
  rw [hω, he] at h1 h2
  constructor
  · calc ‖aiW u‖ = ‖airyAi (u * omegaA)‖ := rfl
      _ ≤ _ := h1
      _ = C * envPH ν z := by rw [hP']; ring
  · have hωn : ‖omegaA‖ = 1 := by
      rw [omegaA, show (2 * π * I / 3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc ‖aiWD u‖ = ‖airyAiD (u * omegaA)‖ := by rw [aiWD, norm_mul, hωn, one_mul]
      _ ≤ _ := h2
      _ = C * envPH ν z * Real.sqrt (1 + ‖u‖) := by rw [hq, hP']; ring
      _ ≤ _ := by gcongr

/-- **`|W^H_n| ≤ K envPH`** on closed sectors. -/
theorem apprWH_sector_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℝ, 1 ≤ ν →
    ∀ z, UpPt z → arg z ≤ π - δ → ‖apprWH ν n z‖ ≤ K * envPH ν z := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hA⟩ := aiW_envPH_bound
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
  have hP0 := envPH_nonneg ν z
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
          have hd' : Real.sqrt c₀ ≤ (ν ^ 2) ^ s * c₀ ^ 2 :=
            hsc.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ hν)))
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          calc Real.sqrt c₀ * (1 + sζ) * ‖ucBh s z‖
              = Real.sqrt c₀ * (‖ucBh s z‖ + ‖ucBh s z‖ * sζ) := by ring
            _ ≤ ((ν ^ 2) ^ s * c₀ ^ 2) * (KB s + KB' s) := by
                have := add_le_add hb hb'
                gcongr
            _ = _ := by ring
  unfold apprWH
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ C₁ * envPH ν z * SA + C₂ * envPH ν z * (Real.sqrt c₀ * (1 + sζ)) *
        ‖sumBc ucBh (cN ν) n z‖ := by gcongr
    _ = C₁ * envPH ν z * SA + C₂ * envPH ν z * (Real.sqrt c₀ * (1 + sζ) *
        ‖sumBc ucBh (cN ν) n z‖) := by ring
    _ ≤ C₁ * envPH ν z * SA + C₂ * envPH ν z * SB := by gcongr
    _ = _ := by ring

end Azurite.DLMF
