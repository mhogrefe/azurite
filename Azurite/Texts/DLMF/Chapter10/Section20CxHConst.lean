/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHBd
public import Azurite.Texts.DLMF.Chapter10.Section20H

@[expose] public section

/-!
# The recessive coefficient `bH` is small

With `Λ₀ = 2e^{−πi/3}√2ν^{−1/3}`, the real 10.20.6 (`dlmf_10_20_6_H1_q`) says
`E_H(x) = 𝒜(u)θ₁ + 𝒜′(u)θ₂` on `(0, ∞)`, `|θ_i| ≤ Cν^{1−2n}` (`errEH_real`). For `0 < x < 1`,
`|Ai(uω)| = |Ai(u) − iBi(u)|/2 ≥ Bi(u)/2 ≥ c envPH(x)` (`aiW_lower`). Comparing with
`errEH_arcUp_bound` at `x₀ = 1/2` (continuity from `x₀e^{iθ}`, `θ → 0+`) gives
`|bH| ≤ C ν^{1/3}/ν^{2n−1}` (`bH_small`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `Λ₀ = 2e^{−πi/3}√2ν^{−1/3}`. -/
noncomputable def lamH (ν : ℝ) : ℂ := 2 * cexp (-(π * I / 3)) * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)

theorem lamH_ne_zero {ν : ℝ} (hν : 0 < ν) : lamH ν ≠ 0 := by
  unfold lamH
  refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) (ofReal_ne_zero.2 ?_)
  positivity

theorem hω_eq_omegaA : hω = omegaA := rfl

/-- **`E_H` on the positive real axis**, from the real 10.20.6. -/
theorem errEH_real {n : ℕ} (hn : 1 ≤ n) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ x : ℝ, 0 < x →
    ∃ θ₁ θ₂ : ℂ, errEH ν n (lamH ν) x = aiW (cN ν * zetaCut x) * θ₁ +
      aiWD (cN ν * zetaCut x) * θ₂ ∧ ‖θ₁‖ ≤ C / ν ^ (2 * n - 1) ∧ ‖θ₂‖ ≤ C / ν ^ (2 * n - 1) := by
  obtain ⟨C, ν₀, hν₀, h⟩ := dlmf_10_20_6_H1_q hn
  refine ⟨C, ν₀, hν₀, fun ν hν x hx => ?_⟩
  have hνp : 0 < ν := by linarith
  obtain ⟨θ₁, θ₂, eH, h₁, h₂⟩ := h ν hν x hx
  refine ⟨θ₁, θ₂, ?_, h₁, h₂⟩
  have hq : 0 < unifQ (unifZeta x) := unifQ_pos _
  have hqq : unifQ (unifZeta x) ^ (-(1 / 2 : ℝ)) * unifQ (unifZeta x) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hq]; norm_num
  have hu : cN ν * zetaCut x = ((ν ^ (2 / 3 : ℝ) * unifZeta x : ℝ) : ℂ) := by
    rw [cN, zetaCut_ofReal hx]; push_cast; ring
  have hA : sumAc ucAh (cN ν) n x = (sumA unifAc ν n (unifZeta x) : ℂ) :=
    sumAc_ofReal hνp n fun s => ucAh_ofReal s hx
  have hB : sumBc ucBh (cN ν) n x = (sumB unifBc ν n (unifZeta x) : ℂ) :=
    sumBc_ofReal hνp n fun s => ucBh_ofReal s hx
  have hΛ := lamH_ne_zero hνp
  simp only [errEH, besselYHc, besselHsc, apprWH, hA, hB, hu, aiW, aiWD]
  rw [show (ν : ℂ) * (x : ℂ) = ((ν * x : ℝ) : ℂ) by push_cast; ring, eH, rC_ofReal hx]
  simp only [lamH, hω_eq_omegaA, mul_comm omegaA (((ν ^ (2 / 3 : ℝ) * unifZeta x : ℝ) : ℂ))]
  have hc : cexp (-(π * I / 3)) ≠ 0 := Complex.exp_ne_zero _
  have h2 : ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [sub_eq_iff_eq_add, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hc) h2)]
  have hqq' : ((unifQ (unifZeta x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((unifQ (unifZeta x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, hqq, ofReal_one]
  set y : ℂ := ((ν ^ (2 / 3 : ℝ) * unifZeta x : ℝ) : ℂ)
  set Q1 : ℂ := ((unifQ (unifZeta x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  set Q2 : ℂ := ((unifQ (unifZeta x) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have e3 : ((√2 * unifQ (unifZeta x) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) =
      ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * Q2 := by simp only [Q2]; push_cast; ring
  rw [e3]
  linear_combination ((2 * cexp (-(π * I / 3)) * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
    (airyAi (y * omegaA) * ((sumA unifAc ν n (unifZeta x) : ℂ) + θ₁) + omegaA *
      airyAiD (y * omegaA) * ((sumB unifBc ν n (unifZeta x) : ℂ) + θ₂)))) * hqq'

theorem unifZeta_pos_of_lt_one {x : ℝ} (hx : 0 < x) (h1 : x < 1) : 0 < unifZeta x := by
  have := strictAntiOn_unifZeta (mem_Ioi.2 hx) (mem_Ioi.2 one_pos) h1
  rwa [unifZeta_one] at this

theorem upPt_ofReal {x : ℝ} (hx : 0 < x) (h1 : x < 1) : UpPt (x : ℂ) :=
  Or.inr ⟨by simp, by simpa using hx, by simpa using h1⟩

/-- **`|Ai(uω)| ≥ c envPH`** on `(0, 1)`. -/
theorem aiW_lower : ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ x : ℝ, 0 < x → x < 1 →
    c * envPH ν x ≤ ‖aiW (cN ν * zetaCut x)‖ := by
  obtain ⟨c, hc, hB⟩ := airyBi_lower
  refine ⟨c / 2, by positivity, fun ν hν x hx h1 => ?_⟩
  set u : ℝ := ν ^ (2 / 3 : ℝ) * unifZeta x
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) (unifZeta_pos_of_lt_one hx h1).le
  have hu : cN ν * zetaCut x = (u : ℂ) := by
    rw [cN, zetaCut_ofReal hx]; simp only [u]; push_cast; ring
  have hup := upPt_ofReal hx h1
  have he : Real.exp (airyZeta (u : ℂ)).re = (kapF x ^ ν)⁻¹ := by
    rw [← hu, ← exp_neg_re_airyZeta_scaled hν hup, ← Real.exp_neg, neg_neg]; rfl
  have hP : envPH ν x = (1 + u) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta (u : ℂ)).re := by
    rw [envPH, hu, he, Complex.norm_real, Real.norm_of_nonneg hu0]
  have hBi := hB u hu0
  have h2 := dlmf_9_2_11_lower (u : ℂ)
  have hnorm : ‖aiW (u : ℂ)‖ = ‖(airyAi (u : ℂ) - I * airyBi (u : ℂ))‖ / 2 := by
    have hω1 : ‖cexp (π * I / 3)‖ = 1 := by
      rw [show (π * I / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have := congrArg norm h2
    rw [norm_mul, norm_mul, hω1, one_mul, Complex.norm_two] at this
    rw [aiW, ← hω_eq_omegaA, show cexp (2 * π * I / 3) = hω from rfl] at *
    simp only [hω] at this ⊢
    linarith
  rw [hu, hnorm, airyAi_ofReal, airyBi_ofReal, norm_ofReal_sub_I_mul, hP]
  have hsq : Airy.Bi u ≤ √(Airy.Ai u ^ 2 + Airy.Bi u ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Airy.Ai u)])
  calc c / 2 * ((1 + u) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta (u : ℂ)).re)
      = (c * (1 + u) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta (u : ℂ)).re) / 2 := by ring
    _ ≤ Airy.Bi u / 2 := by gcongr
    _ ≤ _ := by gcongr

theorem continuousOn_envPH (ν : ℝ) : ContinuousOn (envPH ν) slitPlane := by
  intro z hz
  have hk : 0 < kapF z := kapF_pos (by rintro rfl; exact slitPlane_ne_zero hz rfl)
  have h1 : ContinuousWithinAt (fun w => (1 + ‖cN ν * zetaCut w‖) ^ (-(1 / 4 : ℝ))) slitPlane z :=
    ((continuousWithinAt_const.add ((continuousWithinAt_const.mul
      (differentiableOn_zetaCut.continuousOn z hz)).norm)).rpow_const
      (Or.inl (by have := norm_nonneg (cN ν * zetaCut z); linarith :
        (0 : ℝ) < 1 + ‖cN ν * zetaCut z‖).ne'))
  exact h1.mul ((continuous_kapF.continuousWithinAt.rpow_const (Or.inl hk.ne')).inv₀
    (Real.rpow_pos_of_pos hk _).ne')

/-- **`|bH| ≤ Cν^{1/3}/ν^{2n−1}`.** -/
theorem bH_small {n : ℕ} (hn : 1 ≤ n) : ∃ Cb ν₁ : ℝ, 0 ≤ Cb ∧ 1 ≤ ν₁ ∧ ∀ ν ≥ ν₁,
    ‖bH ν n (lamH ν)‖ ≤ Cb * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by
  obtain ⟨K₀, Ca, Kψ, KG, hK₀, hCa, hKψ, hKG, hbd⟩ :=
    errEH_arcUp_bound hn (δ := π / 2) (by positivity) le_rfl
  obtain ⟨C, ν₀, hν₀, hR⟩ := errEH_real hn
  obtain ⟨cl, hcl, hlow⟩ := aiW_lower
  obtain ⟨C₁, C₂, hC₁, hC₂, hA⟩ := aiW_envPH_bound
  set x₀ : ℝ := 1 / 2
  have hx₀ : 0 < x₀ := by norm_num
  have hx₁ : x₀ < 1 := by norm_num
  set s₀ := ‖zetaCut (x₀ : ℂ)‖
  set E₀ := Real.exp (4 * π * K₀ * (Kψ * (3 + π)))
  have hE₀ : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  set N := 8 * π * K₀ * E₀ * (3 + π) * Ca * Kψ / cl
  set M := max N 1
  have hM1 : 1 ≤ M := le_max_right _ _
  set C' := max C 0 * (C₁ + C₂ * (1 + Real.sqrt s₀))
  set Cb := 2 / cl * (C' + 4 * π * K₀ * E₀ * (3 + π) * Ca * KG)
  refine ⟨Cb, max ν₀ (M ^ 2), by positivity, le_trans hν₀ (le_max_left _ _), fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₀ ((le_max_left _ _).trans hν)
  have hνp : 0 < ν := by linarith
  have hΛ := lamH_ne_zero hνp
  set b := bH ν n (lamH ν)
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀M : N ≤ c₀ := by
    have h1 : M ^ 2 ≤ ν := (le_max_right _ _).trans hν
    have h2 : M ≤ c₀ := by
      calc M = (M ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ ν ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ ≤ c₀ := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
    exact (le_max_left _ _).trans h2
  have hWn : ‖cxW ν‖ = c₀ / (2 * π) := norm_cxW hνp
  set κ := 2 * K₀ / ‖cxW ν‖
  have hκ : κ = 4 * π * K₀ / c₀ := by simp only [κ]; rw [hWn]; field_simp; norm_num
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 4 * π * K₀ := by
    rw [hκ]; exact div_le_self (by positivity) (Real.one_le_rpow hν1 (by norm_num))
  set X := ‖b‖ * Ca * Kψ + Ca * KG / ν ^ (2 * (n - 1))
  have hX : 0 ≤ X := by positivity
  set R := κ * (X * (3 + π)) * Real.exp (κ * (Kψ * (3 + π)))
  -- the bound at `x₀` by continuity from above
  have hx₀s : (x₀ : ℂ) ∈ slitPlane := (upPt_ofReal hx₀ hx₁).mem_slitPlane
  have hcont : ContinuousAt (fun w => envPH ν w * R -
      ‖errEH ν n (lamH ν) w - b * aiW (cN ν * zetaCut w)‖) (x₀ : ℂ) := by
    have h1 := (continuousOn_envPH ν).continuousAt (isOpen_slitPlane.mem_nhds hx₀s)
    have h2 := (differentiableOn_errEH hνp hn (lamH ν)).continuousOn.continuousAt
      (isOpen_slitPlane.mem_nhds hx₀s)
    have h3 : ContinuousAt (fun w => aiW (cN ν * zetaCut w)) (x₀ : ℂ) :=
      (differentiable_airyAi.continuous.comp (continuous_id.mul continuous_const)).continuousAt.comp
        (continuousAt_const.mul (differentiableOn_zetaCut.continuousOn.continuousAt
          (isOpen_slitPlane.mem_nhds hx₀s)))
    exact (h1.mul continuousAt_const).sub (h2.sub (continuousAt_const.mul h3)).norm
  set f : ℝ → ℂ := fun θ => arcUp x₀ θ 0
  have hf0 : ∀ θ, f θ = (x₀ : ℂ) * cexp (θ * I) := fun θ => arcUp_zero x₀ θ
  have hft : Tendsto f (𝓝[>] 0) (𝓝 (x₀ : ℂ)) := by
    have : Continuous fun θ : ℝ => (x₀ : ℂ) * cexp (θ * I) := by fun_prop
    have h := this.continuousAt (x := 0) |>.tendsto
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr fun θ => (hf0 θ).symm
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ envPH ν (f θ) * R -
      ‖errEH ν n (lamH ν) (f θ) - b * aiW (cN ν * zetaCut (f θ))‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by positivity)] with θ hθ
    have := hbd ν hν1 (lamH ν) hΛ x₀ θ hx₀ hθ.1 (by linarith [hθ.2])
    have hPeq : pathQ ν (arcUp x₀ θ) 0 = envPH ν (f θ) := rfl
    rw [hPeq] at this
    have key : envPH ν (f θ) * R = envPH ν (f θ) * (2 * K₀ / ‖cxW ν‖ *
        ((‖bH ν n (lamH ν)‖ * Ca * Kψ + Ca * KG / ν ^ (2 * (n - 1))) * (3 + π))) *
        Real.exp (2 * K₀ / ‖cxW ν‖ * (Kψ * (3 + π))) := by
      simp only [R, X, κ, b]; ring
    linarith
  have hx := ge_of_tendsto (hcont.tendsto.comp hft) hev
  have hdec : ‖errEH ν n (lamH ν) x₀ - b * aiW (cN ν * zetaCut x₀)‖ ≤ envPH ν x₀ * R := by
    linarith
  -- the real data
  obtain ⟨θ₁, θ₂, eR, hθ₁, hθ₂⟩ := hR ν ((le_max_left _ _).trans hν) x₀ hx₀
  have hup := upPt_ofReal hx₀ hx₁
  obtain ⟨hA1, hA2⟩ := hA ν hν1 x₀ hup
  set P := envPH ν x₀
  have hP0 : 0 < P := by
    have hk := kapF_pos (show (x₀ : ℂ) ≠ 0 by exact_mod_cast hx₀.ne')
    simp only [P, envPH]; exact mul_pos (by positivity) (inv_pos.2 (Real.rpow_pos_of_pos hk _))
  have hsc : Real.sqrt c₀ = ν ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hνp.le]; norm_num
  have h13 : 1 ≤ ν ^ (1 / 3 : ℝ) := Real.one_le_rpow hν1 (by norm_num)
  have hE : ‖errEH ν n (lamH ν) x₀‖ ≤ P * (C' * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1)) := by
    rw [eR]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hpow : 0 < ν ^ (2 * n - 1) := by positivity
    have hθ₁' : ‖θ₁‖ ≤ max C 0 / ν ^ (2 * n - 1) :=
      hθ₁.trans (div_le_div_of_nonneg_right (le_max_left _ _) hpow.le)
    have hθ₂' : ‖θ₂‖ ≤ max C 0 / ν ^ (2 * n - 1) :=
      hθ₂.trans (div_le_div_of_nonneg_right (le_max_left _ _) hpow.le)
    have hθ0 : 0 ≤ max C 0 / ν ^ (2 * n - 1) := by positivity
    calc _ ≤ C₁ * P * (max C 0 / ν ^ (2 * n - 1)) +
          C₂ * P * (Real.sqrt c₀ * (1 + Real.sqrt s₀)) * (max C 0 / ν ^ (2 * n - 1)) := by gcongr
      _ ≤ C₁ * P * (max C 0 / ν ^ (2 * n - 1)) * ν ^ (1 / 3 : ℝ) +
          C₂ * P * (ν ^ (1 / 3 : ℝ) * (1 + Real.sqrt s₀)) * (max C 0 / ν ^ (2 * n - 1)) :=
          add_le_add (le_mul_of_one_le_right (by positivity) h13) (le_of_eq (by rw [hsc]))
      _ = _ := by simp only [C']; ring
  -- solve for `|b|`
  have hlo := hlow ν hνp x₀ hx₀ hx₁
  have hb1 : ‖b‖ * (cl * P) ≤ P * (C' * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1)) + P * R := by
    calc ‖b‖ * (cl * P) ≤ ‖b‖ * ‖aiW (cN ν * zetaCut x₀)‖ := by gcongr
      _ = ‖b * aiW (cN ν * zetaCut x₀)‖ := (norm_mul _ _).symm
      _ ≤ ‖errEH ν n (lamH ν) x₀‖ + ‖errEH ν n (lamH ν) x₀ - b * aiW (cN ν * zetaCut x₀)‖ := by
          have := norm_sub_le (errEH ν n (lamH ν) x₀)
            (errEH ν n (lamH ν) x₀ - b * aiW (cN ν * zetaCut x₀))
          rwa [sub_sub_cancel] at this
      _ ≤ _ := add_le_add hE hdec
  have hb2 : ‖b‖ * cl ≤ C' * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) + R := by
    have : P * (‖b‖ * cl) ≤ P * (C' * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) + R) := by
      rw [mul_add]
      calc P * (‖b‖ * cl) = ‖b‖ * (cl * P) := by ring
        _ ≤ _ := hb1
    exact le_of_mul_le_mul_left this hP0
  have hexp : Real.exp (κ * (Kψ * (3 + π))) ≤ E₀ := Real.exp_le_exp.2 (by gcongr)
  have hκN : κ * E₀ * (3 + π) * Ca * Kψ ≤ cl / 2 := by
    rw [hκ]
    have h := hc₀M
    simp only [N] at h
    rw [div_le_iff₀ hcl] at h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_iff₀ hc₀]
    nlinarith
  have hRb : R ≤ ‖b‖ * (cl / 2) + κ * E₀ * (3 + π) * (Ca * KG / ν ^ (2 * (n - 1))) := by
    have hX' : X * (3 + π) * E₀ = ‖b‖ * (E₀ * (3 + π) * Ca * Kψ) +
        E₀ * (3 + π) * (Ca * KG / ν ^ (2 * (n - 1))) := by simp only [X]; ring
    calc R ≤ κ * (X * (3 + π)) * E₀ := by simp only [R]; gcongr
      _ = ‖b‖ * (κ * E₀ * (3 + π) * Ca * Kψ) +
          κ * E₀ * (3 + π) * (Ca * KG / ν ^ (2 * (n - 1))) := by rw [mul_assoc, hX']; ring
      _ ≤ ‖b‖ * (cl / 2) + κ * E₀ * (3 + π) * (Ca * KG / ν ^ (2 * (n - 1))) := by gcongr
  -- `κ/ν^{2n−2} = 4πK₀ν^{1/3}/ν^{2n−1}`
  have hκn : κ / ν ^ (2 * (n - 1)) = 4 * π * K₀ * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by
    have e1 : ν ^ (2 * n - 1) = ν ^ (2 * (n - 1)) * ν := by
      rw [← pow_succ]; congr 1; omega
    have e2 : ν = c₀ * ν ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hνp]; norm_num
    have e3 : c₀ * ν ^ (1 / 3 : ℝ) = ν := e2.symm
    rw [hκ, e1, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(4 * π * K₀ * ν ^ (2 * (n - 1)))) * e3
  have hfin : ‖b‖ * (cl / 2) ≤ (C' + 4 * π * K₀ * E₀ * (3 + π) * Ca * KG) *
      ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by
    have h3 : κ * E₀ * (3 + π) * (Ca * KG / ν ^ (2 * (n - 1))) =
        4 * π * K₀ * E₀ * (3 + π) * Ca * KG * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by
      rw [show κ * E₀ * (3 + π) * (Ca * KG / ν ^ (2 * (n - 1))) =
        κ / ν ^ (2 * (n - 1)) * (E₀ * (3 + π) * Ca * KG) by ring, hκn]; ring
    have := hb2.trans (add_le_add le_rfl hRb)
    rw [h3] at this
    have e : (C' + 4 * π * K₀ * E₀ * (3 + π) * Ca * KG) * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) =
        C' * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) +
          4 * π * K₀ * E₀ * (3 + π) * Ca * KG * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by ring
    rw [e]; linarith
  have := (le_div_iff₀ (by positivity : (0 : ℝ) < cl / 2)).2 hfin
  calc ‖b‖ ≤ _ := this
    _ = Cb * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by simp only [Cb]; field_simp

end Azurite.DLMF
