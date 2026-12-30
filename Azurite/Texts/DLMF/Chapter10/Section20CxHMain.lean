/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHConst

@[expose] public section

/-!
# `H^{(1)}_ν(νz)` in the closed upper sector

`|E_H| ≤ |bH||Ai(uω)| + |E_H − bH Ai(uω)| ≤ K envPH ν^{1/3}/ν^{2n−1}` on `0 < ph z ≤ π − δ`
(`errEH_upper`); one more term (`apprWH_succ_sub_bound`) sharpens this to `K envPH/ν^{2n−1}`
(`errEH_upper_sharp`), and continuity extends it to `z > 0` (`errEH_upper_closed`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `κ = 2K₀/|𝒲| = 4πK₀/ν^{2/3} ≤ 4πK₀` and `κ/ν^{2n−2} = 4πK₀ν^{1/3}/ν^{2n−1}`. -/
theorem kappa_facts {ν : ℝ} (hν : 1 ≤ ν) (K₀ : ℝ) (hK₀ : 0 ≤ K₀) {n : ℕ} (hn : 1 ≤ n) :
    2 * K₀ / ‖cxW ν‖ ≤ 4 * π * K₀ ∧
    2 * K₀ / ‖cxW ν‖ / ν ^ (2 * (n - 1)) = 4 * π * K₀ * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by
  have hνp : 0 < ν := by linarith
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hκ : 2 * K₀ / ‖cxW ν‖ = 4 * π * K₀ / c₀ := by
    rw [norm_cxW hνp]; field_simp; simp only [c₀]; ring
  rw [hκ]
  constructor
  · exact div_le_self (by positivity) (Real.one_le_rpow hν (by norm_num))
  · have e1 : ν ^ (2 * n - 1) = ν ^ (2 * (n - 1)) * ν := by rw [← pow_succ]; congr 1; omega
    have e3 : c₀ * ν ^ (1 / 3 : ℝ) = ν := by rw [← Real.rpow_add hνp]; norm_num
    rw [e1, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(4 * π * K₀ * ν ^ (2 * (n - 1)))) * e3

theorem arcUp_zero_eq (z : ℂ) : arcUp ‖z‖ (arg z) 0 = z := by
  rw [arcUp_zero]; exact Complex.norm_mul_exp_arg_mul_I z

theorem arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < arg z := by
  rcases (Complex.arg_nonneg_iff.2 hz.le).lt_or_eq with h | h
  · exact h
  · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 hz.ne'

/-- **The open upper sector**, `n` terms. -/
theorem errEH_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) :
    ∃ K ν₁ : ℝ, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν ≥ ν₁, ∀ z : ℂ, 0 < z.im → arg z ≤ π - δ →
      ‖errEH ν n (lamH ν) z‖ ≤ K * envPH ν z * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by
  obtain ⟨K₀, Ca, Kψ, KG, hK₀, hCa, hKψ, hKG, hbd⟩ := errEH_arcUp_bound hn hδ hδ2
  obtain ⟨Cb, ν₁, hCb, hν₁, hb⟩ := bH_small hn
  obtain ⟨C₁, C₂, hC₁, hC₂, hA⟩ := aiW_envPH_bound
  set E₀ := Real.exp (4 * π * K₀ * (Kψ * (3 + π)))
  set K := 4 * π * K₀ * E₀ * (3 + π) * (Cb * Ca * Kψ + Ca * KG) + C₁ * Cb
  refine ⟨K, ν₁, by positivity, hν₁, fun ν hν z hz ha => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₁ hν
  have hνp : 0 < ν := by linarith
  obtain ⟨hκ1, hκn⟩ := kappa_facts hν1 K₀ hK₀.le hn
  set κ := 2 * K₀ / ‖cxW ν‖
  have hκ0 : 0 ≤ κ := by positivity
  have hθ0 := arg_pos_of_im_pos hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hz)
  have h := hbd ν hν1 (lamH ν) (lamH_ne_zero hνp) ‖z‖ (arg z) hr hθ0 ha
  rw [arcUp_zero_eq] at h
  have hP : pathQ ν (arcUp ‖z‖ (arg z)) 0 = envPH ν z := by
    simp only [pathQ, envPH, arcUp_zero_eq]
  rw [hP] at h
  set b := bH ν n (lamH ν)
  set P := envPH ν z
  have hP0 : 0 ≤ P := envPH_nonneg ν z
  have hbb := hb ν hν
  set q := ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1)
  have hq0 : 0 ≤ q := by positivity
  have hbq : ‖b‖ ≤ Cb * q := by simp only [q]; rw [mul_div_assoc] at hbb; exact hbb
  have hexp : Real.exp (κ * (Kψ * (3 + π))) ≤ E₀ := Real.exp_le_exp.2 (by gcongr)
  have hκq : κ / ν ^ (2 * (n - 1)) = 4 * π * K₀ * q := by rw [hκn]; simp only [q]; ring
  have hAW := (hA ν hν1 z (Or.inl hz)).1
  have hX : κ * ((‖b‖ * Ca * Kψ + Ca * KG / ν ^ (2 * (n - 1))) * (3 + π)) ≤
      4 * π * K₀ * (3 + π) * (Cb * Ca * Kψ + Ca * KG) * q := by
    have e : κ * ((‖b‖ * Ca * Kψ + Ca * KG / ν ^ (2 * (n - 1))) * (3 + π)) =
        (3 + π) * (κ * ‖b‖ * Ca * Kψ + κ / ν ^ (2 * (n - 1)) * (Ca * KG)) := by ring
    rw [e, hκq]
    have : κ * ‖b‖ ≤ 4 * π * K₀ * (Cb * q) := mul_le_mul hκ1 hbq (norm_nonneg _) (by positivity)
    have h3 : (0 : ℝ) ≤ 3 + π := by positivity
    calc (3 + π) * (κ * ‖b‖ * Ca * Kψ + 4 * π * K₀ * q * (Ca * KG))
        ≤ (3 + π) * (4 * π * K₀ * (Cb * q) * Ca * Kψ + 4 * π * K₀ * q * (Ca * KG)) := by gcongr
      _ = _ := by ring
  calc ‖errEH ν n (lamH ν) z‖
      ≤ ‖errEH ν n (lamH ν) z - b * aiW (cN ν * zetaCut z)‖ + ‖b * aiW (cN ν * zetaCut z)‖ := by
        have := norm_add_le (errEH ν n (lamH ν) z - b * aiW (cN ν * zetaCut z))
          (b * aiW (cN ν * zetaCut z))
        rwa [sub_add_cancel] at this
    _ ≤ P * (4 * π * K₀ * (3 + π) * (Cb * Ca * Kψ + Ca * KG) * q) * E₀ + Cb * q * (C₁ * P) := by
        rw [norm_mul]
        refine add_le_add (h.trans ?_) (by gcongr)
        gcongr
    _ = K * P * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by simp only [K, q]; ring

/-- **`W^H_{n+1} − W^H_n`.** -/
theorem apprWH_succ_sub (ν : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    apprWH ν (n + 1) z - apprWH ν n z =
      aiW (cN ν * zetaCut z) * (ucAh n z / (cN ν ^ 3) ^ n) +
        aiWD (cN ν * zetaCut z) * (ucBh (n - 1) z / ((cN ν ^ 3) ^ (n - 1) * cN ν ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [apprWH, sumAc, sumBc, Nat.add_sub_cancel, Finset.sum_range_succ]
  ring

/-- **`|W^H_{n+1} − W^H_n| ≤ K envPH/ν^{2n−1}`.** -/
theorem apprWH_succ_sub_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z, UpPt z → arg z ≤ π - δ →
      ‖apprWH ν (n + 1) z - apprWH ν n z‖ ≤ K * envPH ν z / ν ^ (2 * n - 1) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hA⟩ := aiW_envPH_bound
  obtain ⟨KA, hKA, hAn⟩ := ucAh_sector_bound n hδ
  obtain ⟨KB, hKB, hBn⟩ := ucBh_sector_bound0 (n - 1) hδ
  obtain ⟨KB', hKB', hBn'⟩ := ucBh_sector_bound (n - 1) hδ
  refine ⟨C₁ * KA + C₂ * (KB + KB'), by positivity, fun ν hν z hz ha => ?_⟩
  have hνp : 0 < ν := by linarith
  obtain ⟨h1, h2⟩ := hA ν hν z hz
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hcube : c₀ ^ 3 = ν ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hνp.le]; norm_num
  have hsc : Real.sqrt c₀ * c₀ = ν := by
    have h1 : (Real.sqrt c₀ * c₀) ^ 2 = ν ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₀.le, ← hcube]; ring
    exact (pow_left_inj₀ (by positivity) hνp.le two_ne_zero).1 h1
  have hc3 : ‖cN ν ^ 3‖ = ν ^ 2 := by
    rw [norm_pow, cN, Complex.norm_real, Real.norm_of_nonneg hc₀.le, hcube]
  have hc2 : ‖cN ν ^ 2‖ = c₀ ^ 2 := by
    rw [norm_pow, cN, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
  have hpA : ‖(cN ν ^ 3) ^ n‖ = ν ^ (2 * n) := by rw [norm_pow, hc3, ← pow_mul]
  have hpB : ‖(cN ν ^ 3) ^ (n - 1)‖ = ν ^ (2 * (n - 1)) := by rw [norm_pow, hc3, ← pow_mul]
  have hNm : ν ^ (2 * (n - 1)) * ν = ν ^ (2 * n - 1) := by rw [← pow_succ]; congr 1; omega
  have hν1 : ν ^ (2 * n - 1) ≤ ν ^ (2 * n) := pow_le_pow_right₀ hν (by omega)
  have hpos : 0 < ν ^ (2 * n - 1) := by positivity
  set P := envPH ν z
  have hP0 : 0 ≤ P := envPH_nonneg ν z
  set sζ := Real.sqrt ‖zetaCut z‖
  have hAz := hAn z hz ha
  have hBz : ‖ucBh (n - 1) z‖ * (1 + sζ) ≤ KB + KB' := by
    have := hBn z hz ha; have := hBn' z hz ha; simp only [sζ]; nlinarith
  rw [apprWH_succ_sub ν hn]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_div, hpA, hpB, hc2]
  have tA : ‖aiW (cN ν * zetaCut z)‖ * (‖ucAh n z‖ / ν ^ (2 * n)) ≤
      C₁ * KA * P / ν ^ (2 * n - 1) := by
    calc _ ≤ C₁ * P * (KA / ν ^ (2 * n)) := by gcongr
      _ ≤ C₁ * P * (KA / ν ^ (2 * n - 1)) := by gcongr
      _ = _ := by ring
  have tB : ‖aiWD (cN ν * zetaCut z)‖ * (‖ucBh (n - 1) z‖ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) ≤
      C₂ * (KB + KB') * P / ν ^ (2 * n - 1) := by
    calc _ ≤ C₂ * P * (Real.sqrt c₀ * (1 + sζ)) *
          (‖ucBh (n - 1) z‖ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) := by gcongr
      _ = C₂ * P * (‖ucBh (n - 1) z‖ * (1 + sζ)) *
          (Real.sqrt c₀ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) := by ring
      _ ≤ C₂ * P * (KB + KB') * (Real.sqrt c₀ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) := by gcongr
      _ = C₂ * (KB + KB') * P / ν ^ (2 * n - 1) := by
          rw [← hNm, ← hsc]; field_simp; rw [Real.sq_sqrt hc₀.le]
  calc _ ≤ C₁ * KA * P / ν ^ (2 * n - 1) + C₂ * (KB + KB') * P / ν ^ (2 * n - 1) :=
        add_le_add tA tB
    _ = _ := by ring

/-- **The open upper sector, sharp.** -/
theorem errEH_upper_sharp {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) :
    ∃ K ν₁ : ℝ, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν ≥ ν₁, ∀ z : ℂ, 0 < z.im → arg z ≤ π - δ →
      ‖errEH ν n (lamH ν) z‖ ≤ K * envPH ν z / ν ^ (2 * n - 1) := by
  obtain ⟨K₁, ν₁, hK₁, hν₁, hE⟩ := errEH_upper (n := n + 1) (by omega) hδ hδ2
  obtain ⟨K₂, hK₂, hD⟩ := apprWH_succ_sub_bound hn hδ
  refine ⟨K₁ + K₂, ν₁, by positivity, hν₁, fun ν hν z hz ha => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₁ hν
  have hνp : 0 < ν := by linarith
  have h1 := hE ν hν z hz ha
  rw [show 2 * (n + 1) - 1 = 2 * n - 1 + 2 by omega] at h1
  have h2 := hD ν hν1 z (Or.inl hz) ha
  have hP0 := envPH_nonneg ν z
  have hpos : 0 < ν ^ (2 * n - 1) := by positivity
  -- `ν^{1/3}/ν² ≤ 1`
  have hq : ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1 + 2) ≤ 1 / ν ^ (2 * n - 1) := by
    rw [pow_add, div_le_div_iff₀ (by positivity) hpos]
    have h13 : ν ^ (1 / 3 : ℝ) ≤ ν ^ 2 := by
      calc ν ^ (1 / 3 : ℝ) ≤ ν ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
        _ = ν ^ 2 := by norm_cast
    nlinarith
  have hsplit : errEH ν n (lamH ν) z =
      errEH ν (n + 1) (lamH ν) z + (apprWH ν (n + 1) z - apprWH ν n z) := by
    simp only [errEH]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ K₁ * envPH ν z * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1 + 2) +
        K₂ * envPH ν z / ν ^ (2 * n - 1) := add_le_add h1 h2
    _ ≤ K₁ * envPH ν z * (1 / ν ^ (2 * n - 1)) + K₂ * envPH ν z / ν ^ (2 * n - 1) := by
        rw [mul_div_assoc]; gcongr
    _ = _ := by ring

/-- **The closed upper sector** (real points by continuity). -/
theorem errEH_upper_closed {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) :
    ∃ K ν₁ : ℝ, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν ≥ ν₁, ∀ z : ℂ, z ∈ slitPlane → 0 ≤ z.im →
      arg z ≤ π - δ → ‖errEH ν n (lamH ν) z‖ ≤ K * envPH ν z / ν ^ (2 * n - 1) := by
  obtain ⟨K, ν₁, hK, hν₁, hU⟩ := errEH_upper_sharp hn hδ hδ2
  refine ⟨K, ν₁, hK, hν₁, fun ν hν z hz him ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₁ hν]
  rcases him.lt_or_eq with him | him
  · exact hU ν hν z him ha
  have hx : 0 < z.re := by
    rcases mem_slitPlane_iff.1 hz with h | h
    · exact h
    · exact absurd him.symm h
  set x := z.re
  have hzx : z = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  set g : ℂ → ℝ := fun w => K * envPH ν w / ν ^ (2 * n - 1) - ‖errEH ν n (lamH ν) w‖
  have hg : ContinuousAt g z := by
    have h1 := (continuousOn_envPH ν).continuousAt (isOpen_slitPlane.mem_nhds hz)
    have h2 := (differentiableOn_errEH hνp hn (lamH ν)).continuousOn.continuousAt
      (isOpen_slitPlane.mem_nhds hz)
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

end Azurite.DLMF
