/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11Stokes
public import Azurite.Texts.DLMF.Chapter2.Section11TerminantStirling
public import Azurite.Texts.DLMF.Chapter2.Section11Resurgence
public import Azurite.Texts.DLMF.Chapter7.Section12

@[expose] public section

/-!
# DLMF 2.11.15–2.11.18 away from the Stokes line

Olver (1991a, §5.1–5.2). With `z = ρe^{iθ}`, `q = n + p = ρ + α`, the re-expansion 2.11.15 reads
`F_q(z) ∼ i e^{−πiq} (½ erfc(√(ρ/2) c(θ)) − i E/√(2πρ) ∑ h_{2s}(θ, α)/ρˢ)`, `E = e^{iρ(π−θ)}e^{−ρ−z}`
(`(−1)ⁿ e^{−pπi} = e^{−πiq}`). Away from `θ = π` this is a rearrangement of 2.11.13 and the erfc
expansion 7.12.1: the coefficients 2.11.17 are defined so that the two expansions match
termwise (`stokes_alg`). On `|θ| ≤ π − δ` (`stokesRem_left`) directly; on `|θ − 2π| ≤ π − δ`
(`stokesRem_right`) through the connection formula of the terminant.

§2.11(iv): from 7.12.1 with no terms, `erfc(√(ρ/2) c(θ)) = O(E/√ρ)` for `|θ| ≤ π − δ`
(`dlmf_2_11_iv_erfc_small`) and `= 2 + O(E/√ρ)` for `π + δ ≤ θ ≤ 3π − δ`
(`dlmf_2_11_iv_erfc_two`), with `|E| ≤ e^{−ρ(1−cos δ)}`.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- `E = e^{iρ(π−θ)} e^{−ρ−z}`, `z = ρe^{iθ}`, the Gaussian factor `e^{−ρc(θ)²/2}` of 2.11.15. -/
noncomputable def stokesE (ρ θ : ℝ) : ℂ :=
  cexp (I * ρ * (π - θ)) * cexp (-(ρ : ℂ) - ρ * cexp (θ * I))

theorem stokesE_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    stokesE ρ θ = cexp (-((Real.sqrt (ρ / 2) : ℂ) * stokesC θ) ^ 2) := by
  rw [stokesE, ← Complex.exp_add, mul_pow, stokesC_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  simp only [stokesQ]; push_cast; ring

theorem norm_stokesE (ρ θ : ℝ) : ‖stokesE ρ θ‖ = ‖cexp (-(ρ : ℂ) - ρ * cexp (θ * I))‖ := by
  rw [stokesE, norm_mul, Complex.norm_exp]
  simp

theorem stokesE_ne_zero (ρ θ : ℝ) : stokesE ρ θ ≠ 0 := by
  simp [stokesE, Complex.exp_ne_zero]

/-- The coefficients 2.11.17 for `θ ≠ π`:
`h_{2s}(θ, α) = e^{iα(π−θ)}/(1 + e^{−iθ}) a_{2s}(θ, α) + (−1)^{s−1} i (2s − 1)!!/c(θ)^{2s+1}`. -/
noncomputable def hFormula (θ : ℝ) (α : ℂ) (s : ℕ) : ℂ :=
  cexp (I * α * (π - θ)) / (1 + cexp (-(θ * I))) * terminantA θ α s -
    (-1) ^ s * I * ((2 * s - 1)‼ : ℂ) / stokesC θ ^ (2 * s + 1)

theorem ascPochhammer_half_mul_two_pow (s : ℕ) :
    (ascPochhammer ℂ s).eval (1 / 2) * 2 ^ s = ((2 * s - 1)‼ : ℂ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · norm_num
    · have e : 2 * (s + 1) - 1 = (2 * s - 1) + 2 := by omega
      rw [e, Nat.doubleFactorial_add_two]
      push_cast
      rw [show ((2 * s - 1 : ℕ) : ℂ) = 2 * s - 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring]
      linear_combination (2 * (1 / 2 + (s : ℂ))) * ih

theorem erfcAsymp_neg (n : ℕ) (z : ℂ) : erfcAsymp n (-z) = -erfcAsymp n z := by
  simp only [erfcAsymp, neg_sq, Odd.neg_pow (by exact ⟨_, rfl⟩ : Odd (2 * _ + 1)), div_neg,
    Finset.sum_neg_distrib, mul_neg]

/-- `½ erfcAsymp_K(√(ρ/2) c) = E/√(2πρ) ∑_{s<K} (−1)ˢ (2s−1)!!/(c^{2s+1} ρˢ)`. -/
theorem erfcAsymp_stokes {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ} (hc : stokesC θ ≠ 0) (K : ℕ) :
    erfcAsymp K ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ) / 2 =
      stokesE ρ θ / (Real.sqrt (2 * π * ρ) : ℂ) * ∑ s ∈ Finset.range K,
        (-1) ^ s * ((2 * s - 1)‼ : ℂ) / (stokesC θ ^ (2 * s + 1) * (ρ : ℂ) ^ s) := by
  rw [erfcAsymp, stokesE_eq hρ.le, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  set t : ℂ := (Real.sqrt (ρ / 2) : ℂ)
  have ht : t ^ 2 = ρ / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have ht0 : t ≠ 0 := by
    simp only [t, ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : (Real.sqrt (2 * π * ρ) : ℂ) = 2 * (Real.sqrt π : ℂ) * t := by
    simp only [t]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [show 2 * π * ρ = 2 ^ 2 * (π * (ρ / 2)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), Real.sqrt_mul Real.pi_pos.le]
    ring
  have hp : (ascPochhammer ℂ s).eval (1 / 2) = ((2 * s - 1)‼ : ℂ) / 2 ^ s := by
    rw [← ascPochhammer_half_mul_two_pow]; field_simp
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have htp : t ^ (2 * s + 1) = ((ρ : ℂ) / 2) ^ s * t := by rw [pow_succ, pow_mul, ht]
  rw [hsq, hp, mul_pow t (stokesC θ) (2 * s + 1), htp, div_pow]
  field_simp

/-- **The termwise match** (Olver 1991a, (5.6)): for `c(θ) ≠ 0`,
`Pref · ∑ a_{2s}/ρˢ = i e^{−πiq} (½ erfcAsymp_K(√(ρ/2) c) − i E/√(2πρ) ∑ h_{2s}/ρˢ)`. -/
theorem stokes_alg {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ} (hc : stokesC θ ≠ 0) (α : ℂ) (K : ℕ) :
    terminantPrefDLMF ρ θ α * ∑ s ∈ Finset.range K, terminantA θ α s / (ρ : ℂ) ^ s =
      I * cexp (-(π * I * ((ρ : ℂ) + α))) *
        (erfcAsymp K ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ) / 2 -
          I * stokesE ρ θ / (Real.sqrt (2 * π * ρ) : ℂ) *
            ∑ s ∈ Finset.range K, hFormula θ α s / (ρ : ℂ) ^ s) := by
  rw [erfcAsymp_stokes hρ hc K]
  have hpref : terminantPrefDLMF ρ θ α = cexp (-(π * I * ((ρ : ℂ) + α))) * stokesE ρ θ *
      (cexp (I * α * (π - θ)) / (1 + cexp (-(θ * I)))) / (Real.sqrt (2 * π * ρ) : ℂ) := by
    simp only [terminantPrefDLMF, stokesE]
    rw [show cexp (-(((ρ : ℂ) + α) * (θ * I))) = cexp (-(π * I * ((ρ : ℂ) + α))) *
      cexp (I * ρ * (π - θ)) * cexp (I * α * (π - θ)) by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring]
    ring
  set Sa := ∑ s ∈ Finset.range K, terminantA θ α s / (ρ : ℂ) ^ s
  set Sc := ∑ s ∈ Finset.range K,
    (-1) ^ s * ((2 * s - 1)‼ : ℂ) / (stokesC θ ^ (2 * s + 1) * (ρ : ℂ) ^ s)
  have hsum : ∑ s ∈ Finset.range K, hFormula θ α s / (ρ : ℂ) ^ s =
      cexp (I * α * (π - θ)) / (1 + cexp (-(θ * I))) * Sa - I * Sc := by
    simp only [Sa, Sc, hFormula, sub_div, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun s _ => by ring
    · exact Finset.sum_congr rfl fun s _ => by ring
  rw [hpref, hsum]
  linear_combination (-(I * cexp (-(π * I * ((ρ : ℂ) + α))) * stokesE ρ θ /
    (Real.sqrt (2 * π * ρ) : ℂ) * Sc) + cexp (-(π * I * ((ρ : ℂ) + α))) * stokesE ρ θ *
      (cexp (I * α * (π - θ)) / (1 + cexp (-(θ * I)))) / (Real.sqrt (2 * π * ρ) : ℂ) * Sa) * I_sq

/-- The right-hand side of 2.11.15 truncated after `K` terms, with coefficients `h`:
`i e^{−πi(ρ+α)} (½ erfc(√(ρ/2) c(θ)) − i E/√(2πρ) ∑_{s<K} h_s/ρˢ)`. -/
noncomputable def stokesApprox (K : ℕ) (ρ θ : ℝ) (α : ℂ) (h : ℕ → ℂ) : ℂ :=
  I * cexp (-(π * I * ((ρ : ℂ) + α))) *
    (erfc ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ) / 2 -
      I * stokesE ρ θ / (Real.sqrt (2 * π * ρ) : ℂ) * ∑ s ∈ Finset.range K, h s / (ρ : ℂ) ^ s)

theorem norm_cexp_neg_pi_I_mul (ρ : ℝ) (α : ℂ) :
    ‖cexp (-(π * I * ((ρ : ℂ) + α)))‖ = Real.exp (π * α.im) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem norm_cexp_neg_pi_I_mul_le (ρ : ℝ) {α : ℂ} {A : ℝ} (hα : ‖α‖ ≤ A) :
    ‖cexp (-(π * I * ((ρ : ℂ) + α)))‖ ≤ Real.exp (π * A) := by
  rw [norm_cexp_neg_pi_I_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((Complex.abs_im_le_norm α).trans hα)) Real.pi_pos.le)

/-- `|c(θ)|` is bounded below on a compact interval avoiding `π`. -/
theorem exists_stokesC_lower {a b : ℝ} (ha : -π < a) (hb : b < 3 * π)
    (hne : ∀ θ ∈ Icc a b, stokesC θ ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ θ ∈ Icc a b, m ≤ ‖stokesC θ‖ := by
  by_cases hab : (Icc a b).Nonempty
  · have hc : ContinuousOn (fun θ => ‖stokesC θ‖) (Icc a b) :=
      (continuousOn_stokesC.mono fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).norm
    obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hab hc
    exact ⟨‖stokesC θ₀‖, norm_pos_iff.mpr (hne θ₀ hθ₀), fun θ hθ => hmin hθ⟩
  · exact ⟨1, one_pos, fun θ hθ => absurd ⟨θ, hθ⟩ hab⟩

theorem norm_terminantPrefDLMF_le {ρ : ℝ} (hρ : 0 < ρ) {δ θ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2)
    (hθ : |θ| ≤ π - δ) {α : ℂ} {A : ℝ} (hα : ‖α‖ ≤ A) :
    ‖terminantPrefDLMF ρ θ α‖ ≤ Real.exp (π * A) / Real.sin δ * ‖stokesE ρ θ‖ / Real.sqrt ρ := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have h1 : ‖cexp (-(((ρ : ℂ) + α) * (θ * I)))‖ ≤ Real.exp (π * A) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-(((ρ : ℂ) + α) * (θ * I))).re = θ * α.im := by simp; ring
    rw [this]
    calc θ * α.im ≤ |θ * α.im| := le_abs_self _
      _ = |θ| * |α.im| := abs_mul _ _
      _ ≤ π * A := mul_le_mul (by linarith [abs_nonneg θ]) ((Complex.abs_im_le_norm α).trans hα)
          (abs_nonneg _) Real.pi_pos.le
  have h2 : Real.sin δ ≤ ‖1 + cexp (-(θ * I))‖ := by
    have e : ‖1 + cexp (-(θ * I))‖ = ‖cexp (θ * I) + 1‖ := by
      rw [← Complex.norm_conj, add_comm]; congr 1
      rw [map_add, map_one, ← Complex.exp_conj]; congr 2; simp
    have := norm_cexp_add_ge hδ hδ' hθ zero_le_one
    push_cast at this
    rw [e]; exact this
  have h3 : Real.sqrt ρ ≤ ‖(Real.sqrt (2 * π * ρ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hE : ‖cexp (-(ρ : ℂ) - ρ * cexp (θ * I))‖ = ‖stokesE ρ θ‖ := (norm_stokesE ρ θ).symm
  have hsq : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  rw [terminantPrefDLMF, norm_div, norm_mul, norm_div, hE]
  calc ‖cexp (-(((ρ : ℂ) + α) * (θ * I)))‖ / ‖1 + cexp (-(θ * I))‖ * ‖stokesE ρ θ‖ /
        ‖(Real.sqrt (2 * π * ρ) : ℂ)‖ ≤ Real.exp (π * A) / Real.sin δ * ‖stokesE ρ θ‖ /
          Real.sqrt ρ := by
        gcongr
    _ = _ := rfl

/-- `‖x‖^{2K+1} ≥ ρ^K √ρ m^{2K+1}/2^{K+1}` for `x = √(ρ/2) c`, `|c| ≥ m`. -/
theorem norm_pow_stokes_ge {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) {c : ℂ} (hc : m ≤ ‖c‖) (K : ℕ) :
    ρ ^ K * Real.sqrt ρ * m ^ (2 * K + 1) / 2 ^ (K + 1) ≤
      ‖(Real.sqrt (ρ / 2) : ℂ) * c‖ ^ (2 * K + 1) := by
  have hsp : Real.sqrt (ρ / 2) ^ (2 * K + 1) = (ρ / 2) ^ K * Real.sqrt (ρ / 2) := by
    rw [pow_succ, pow_mul, Real.sq_sqrt (by positivity)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hsp]
  have h2 : Real.sqrt ρ / 2 ≤ Real.sqrt (ρ / 2) := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmK : m ^ (2 * K + 1) ≤ ‖c‖ ^ (2 * K + 1) := pow_le_pow_left₀ hm.le hc _
  calc ρ ^ K * Real.sqrt ρ * m ^ (2 * K + 1) / 2 ^ (K + 1) =
        (ρ / 2) ^ K * (Real.sqrt ρ / 2) * m ^ (2 * K + 1) := by
        rw [div_pow, pow_succ]; field_simp; ring
    _ ≤ (ρ / 2) ^ K * Real.sqrt (ρ / 2) * ‖c‖ ^ (2 * K + 1) := by gcongr
    _ = _ := by ring

/-- **2.11.15 for `|θ| ≤ π − δ`**, from 2.11.13 and 7.12.1. -/
theorem stokesRem_left (K : ℕ) {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (hA : 0 ≤ A) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ θ : ℝ, |θ| ≤ π - δ → ∀ α : ℂ, ‖α‖ ≤ A →
      ‖terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (hFormula θ α)‖ ≤
        C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
  obtain ⟨C2, ρ2, h2⟩ := dlmf_2_11_13_dlmf K hδ hδ' hA
  obtain ⟨m, hm0, hm⟩ := exists_stokesC_lower (a := -π + δ) (b := π - δ) (by linarith)
    (by linarith [Real.pi_pos]) fun θ hθ h0 => by
      have := stokesC_re_pos (θ := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [h0] at this; simp at this
  obtain ⟨C1, h1⟩ := dlmf_7_12_1 K (δ := π / 4) (by positivity) (by linarith [Real.pi_pos])
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  set C := max C2 0 * (Real.exp (π * A) / Real.sin δ) +
    Real.exp (π * A) / 2 * (max C1 0 * (2 ^ (K + 1) / m ^ (2 * K + 1)))
  refine ⟨C, max ρ2 1, by positivity, fun ρ hρ θ hθ α hα => ?_⟩
  have hρ0 : 0 < ρ := by linarith [le_max_right ρ2 1]
  have hθ' : θ ∈ Icc (-π + δ) (π - δ) := ⟨by linarith [(abs_le.mp hθ).1], (abs_le.mp hθ).2⟩
  have hc : stokesC θ ≠ 0 := fun h0 => by
    have := stokesC_re_pos (θ := θ) (by linarith [hθ'.1]) (by linarith [hθ'.2])
    rw [h0] at this; simp at this
  set x := (Real.sqrt (ρ / 2) : ℂ) * stokesC θ
  have hx0 : x ≠ 0 := mul_ne_zero (by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr (by positivity)).ne') hc
  have hxarg : |arg x| ≤ 3 * π / 4 - π / 4 := by
    have hre : 0 < x.re := by
      simp only [x, Complex.re_ofReal_mul]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity))
        (stokesC_re_pos (by linarith [hθ'.1]) (by linarith [hθ'.2]))
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    linarith
  have herfc := (h1 x hx0 hxarg).1
  have h13 := h2 ρ (le_trans (le_max_left _ _) hρ) θ hθ α hα
  have hid : terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (hFormula θ α) =
      (terminant (ρ + α) (polarW ρ θ) - terminantPrefDLMF ρ θ α *
        ∑ s ∈ Finset.range K, terminantA θ α s / (ρ : ℂ) ^ s) -
      I * cexp (-(π * I * ((ρ : ℂ) + α))) * ((erfc x - erfcAsymp K x) / 2) := by
    rw [stokes_alg hρ0 hc α K, stokesApprox]; ring
  rw [hid]
  have hE : ‖cexp (-x ^ 2)‖ = ‖stokesE ρ θ‖ := by rw [stokesE_eq hρ0.le]
  have hxlow := norm_pow_stokes_ge hρ0 hm0 (hm θ hθ') K
  have hpref := norm_terminantPrefDLMF_le hρ0 hδ hδ' hθ hα
  have hsq : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hρK : 0 < ρ ^ K := pow_pos hρ0 K
  have hEn : 0 ≤ ‖stokesE ρ θ‖ := norm_nonneg _
  have hbE : ‖cexp (-x ^ 2)‖ / ‖x‖ ^ (2 * K + 1) ≤
      2 ^ (K + 1) / m ^ (2 * K + 1) * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
    rw [hE, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx0) _)]
    calc ‖stokesE ρ θ‖ = 2 ^ (K + 1) / m ^ (2 * K + 1) * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) *
          (ρ ^ K * Real.sqrt ρ * m ^ (2 * K + 1) / 2 ^ (K + 1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hxlow (by positivity)
  calc _ ≤ ‖terminant (ρ + α) (polarW ρ θ) - terminantPrefDLMF ρ θ α *
        ∑ s ∈ Finset.range K, terminantA θ α s / (ρ : ℂ) ^ s‖ +
        ‖I * cexp (-(π * I * ((ρ : ℂ) + α))) * ((erfc x - erfcAsymp K x) / 2)‖ := norm_sub_le _ _
    _ ≤ max C2 0 * (Real.exp (π * A) / Real.sin δ * ‖stokesE ρ θ‖ / Real.sqrt ρ) / ρ ^ K +
        Real.exp (π * A) * ((max C1 0 * (‖cexp (-x ^ 2)‖ / ‖x‖ ^ (2 * K + 1))) / 2) := by
        gcongr
        · refine h13.trans ?_
          gcongr
          · exact le_max_left _ _
        · rw [norm_mul, norm_mul, norm_I, one_mul, norm_div, Complex.norm_two]
          gcongr
          · exact norm_cexp_neg_pi_I_mul_le ρ hα
          · exact herfc.trans (by gcongr; exact le_max_left _ _)
    _ ≤ max C2 0 * (Real.exp (π * A) / Real.sin δ * ‖stokesE ρ θ‖ / Real.sqrt ρ) / ρ ^ K +
        Real.exp (π * A) * ((max C1 0 * (2 ^ (K + 1) / m ^ (2 * K + 1) * ‖stokesE ρ θ‖ /
          (Real.sqrt ρ * ρ ^ K))) / 2) := by gcongr
    _ = C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by simp only [C]; field_simp

theorem cexp_sub_two_pi_mul_I (θ : ℝ) : cexp (((θ - 2 * π : ℝ) : ℂ) * I) = cexp (θ * I) := by
  rw [show (((θ - 2 * π : ℝ) : ℂ) * I) = θ * I - 2 * π * I by push_cast; ring, Complex.exp_sub,
    Complex.exp_two_pi_mul_I, div_one]

theorem terminantA_sub_two_pi (θ : ℝ) (α : ℂ) (s : ℕ) :
    terminantA (θ - 2 * π) α s = terminantA θ α s := by
  simp only [terminantA, ahat, rTheta, cexp_sub_two_pi_mul_I]

theorem terminantPrefDLMF_sub_two_pi (ρ θ : ℝ) (α : ℂ) :
    terminantPrefDLMF ρ (θ - 2 * π) α =
      cexp (2 * π * I * ((ρ : ℂ) + α)) * terminantPrefDLMF ρ θ α := by
  simp only [terminantPrefDLMF, cexp_sub_two_pi_mul_I]
  have e1 : cexp (-(((ρ : ℂ) + α) * (((θ - 2 * π : ℝ) : ℂ) * I))) =
      cexp (2 * π * I * ((ρ : ℂ) + α)) * cexp (-(((ρ : ℂ) + α) * (θ * I))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (-((((θ - 2 * π : ℝ) : ℂ)) * I)) = cexp (-(θ * I)) := by
    rw [show -((((θ - 2 * π : ℝ) : ℂ)) * I) = -(θ * I) + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [e1, e2]; ring

theorem norm_stokesE_sub_two_pi (ρ θ : ℝ) : ‖stokesE ρ (θ - 2 * π)‖ = ‖stokesE ρ θ‖ := by
  rw [norm_stokesE, norm_stokesE, cexp_sub_two_pi_mul_I]

theorem polarW_sub_two_pi (ρ θ : ℝ) : polarW ρ θ = polarW ρ (θ - 2 * π) + 2 * π * I := by
  simp only [polarW]; push_cast; ring

/-- **2.11.15 for `|θ − 2π| ≤ π − δ`**, from 2.11.13 at `θ − 2π`, the connection formula of the
terminant, and 7.12.1 for `erfc(−ζ)`. -/
theorem stokesRem_right (K : ℕ) {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (hA : 0 ≤ A) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ θ : ℝ, |θ - 2 * π| ≤ π - δ → ∀ α : ℂ, ‖α‖ ≤ A →
      ‖terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (hFormula θ α)‖ ≤
        C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
  obtain ⟨C2, ρ2, h2⟩ := dlmf_2_11_13_dlmf K hδ hδ' hA
  obtain ⟨m, hm0, hm⟩ := exists_stokesC_lower (a := π + δ) (b := 3 * π - δ)
    (by linarith [Real.pi_pos]) (by linarith) fun θ hθ h0 => by
      have := stokesC_re_neg (θ := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [h0] at this; simp at this
  obtain ⟨C1, h1⟩ := dlmf_7_12_1 K (δ := π / 4) (by positivity) (by linarith [Real.pi_pos])
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  set C := Real.exp (2 * π * A) * (max C2 0 * (Real.exp (π * A) / Real.sin δ)) +
    Real.exp (π * A) / 2 * (max C1 0 * (2 ^ (K + 1) / m ^ (2 * K + 1)))
  refine ⟨C, max ρ2 (A + 1), by positivity, fun ρ hρ θ hθ α hα => ?_⟩
  have hρ0 : 0 < ρ := by linarith [le_max_right ρ2 (A + 1), (norm_nonneg α).trans hα]
  have hθ' : θ ∈ Icc (π + δ) (3 * π - δ) :=
    ⟨by linarith [(abs_le.mp hθ).1], by linarith [(abs_le.mp hθ).2]⟩
  have hc : stokesC θ ≠ 0 := fun h0 => by
    have := stokesC_re_neg (θ := θ) (by linarith [hθ'.1]) (by linarith [hθ'.2])
    rw [h0] at this; simp at this
  set x := (Real.sqrt (ρ / 2) : ℂ) * stokesC θ
  set q : ℂ := (ρ : ℂ) + α with hqdef
  have hy0 : -x ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr (by positivity)).ne') hc)
  have hyarg : |arg (-x)| ≤ 3 * π / 4 - π / 4 := by
    have hre : 0 < (-x).re := by
      simp only [x, neg_re, Complex.re_ofReal_mul]
      have := stokesC_re_neg (θ := θ) (by linarith [hθ'.1]) (by linarith [hθ'.2])
      nlinarith [Real.sqrt_pos.mpr (show 0 < ρ / 2 by positivity)]
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    linarith
  have herfc := (h1 (-x) hy0 hyarg).2
  rw [neg_neg, erfcAsymp_neg, sub_neg_eq_add] at herfc
  have hθm : |θ - 2 * π| ≤ π - δ := hθ
  have h13 := h2 ρ (le_trans (le_max_left _ _) hρ) (θ - 2 * π) hθm α hα
  have hΓ : Complex.Gamma q ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [q, add_re, ofReal_re]
    linarith [le_max_right ρ2 (A + 1), Complex.abs_re_le_norm α, neg_abs_le α.re]
  have hconn : terminant q (polarW ρ θ) = cexp (-(2 * π * I * q)) * terminant q (polarW ρ (θ - 2 * π)) +
      I * cexp (-(π * I * q)) := by
    rw [polarW_sub_two_pi ρ θ, terminant_add_two_pi_I hΓ, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm (cexp _) I, mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hsumA : ∑ s ∈ Finset.range K, terminantA (θ - 2 * π) α s / (ρ : ℂ) ^ s =
      ∑ s ∈ Finset.range K, terminantA θ α s / (ρ : ℂ) ^ s := by
    simp only [terminantA_sub_two_pi]
  have hid : terminant q (polarW ρ θ) - stokesApprox K ρ θ α (hFormula θ α) =
      cexp (-(2 * π * I * q)) * (terminant q (polarW ρ (θ - 2 * π)) -
        terminantPrefDLMF ρ (θ - 2 * π) α *
          ∑ s ∈ Finset.range K, terminantA (θ - 2 * π) α s / (ρ : ℂ) ^ s) -
      I * cexp (-(π * I * q)) * ((erfc x - (2 + erfcAsymp K x)) / 2) := by
    rw [hconn, hsumA, terminantPrefDLMF_sub_two_pi, ← hqdef]
    have hal := stokes_alg hρ0 hc α K
    rw [← hqdef] at hal
    have he : cexp (-(2 * π * I * q)) * cexp (2 * π * I * q) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [stokesApprox]
    linear_combination hal +
      (terminantPrefDLMF ρ θ α * ∑ s ∈ Finset.range K, terminantA θ α s / (ρ : ℂ) ^ s) * he
  rw [hid]
  have hE : ‖cexp (-(-x) ^ 2)‖ = ‖stokesE ρ θ‖ := by rw [neg_sq, stokesE_eq hρ0.le]
  have hxlow := norm_pow_stokes_ge hρ0 hm0 (hm θ hθ') K
  rw [← norm_neg] at hxlow
  have hpref := norm_terminantPrefDLMF_le hρ0 hδ hδ' hθm hα
  rw [norm_stokesE_sub_two_pi] at hpref
  have hsq : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hρK : 0 < ρ ^ K := pow_pos hρ0 K
  have hbE : ‖cexp (-(-x) ^ 2)‖ / ‖-x‖ ^ (2 * K + 1) ≤
      2 ^ (K + 1) / m ^ (2 * K + 1) * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
    rw [hE, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hy0) _)]
    calc ‖stokesE ρ θ‖ = 2 ^ (K + 1) / m ^ (2 * K + 1) * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) *
          (ρ ^ K * Real.sqrt ρ * m ^ (2 * K + 1) / 2 ^ (K + 1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hxlow (by positivity)
  have hq2 : ‖cexp (-(2 * π * I * q))‖ ≤ Real.exp (2 * π * A) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-(2 * π * I * q)).re = 2 * π * α.im := by simp [q]
    rw [this]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((Complex.abs_im_le_norm α).trans hα))
      (by positivity)
  calc _ ≤ ‖cexp (-(2 * π * I * q)) * (terminant q (polarW ρ (θ - 2 * π)) -
        terminantPrefDLMF ρ (θ - 2 * π) α *
          ∑ s ∈ Finset.range K, terminantA (θ - 2 * π) α s / (ρ : ℂ) ^ s)‖ +
        ‖I * cexp (-(π * I * q)) * ((erfc x - (2 + erfcAsymp K x)) / 2)‖ := norm_sub_le _ _
    _ ≤ Real.exp (2 * π * A) * (max C2 0 * (Real.exp (π * A) / Real.sin δ * ‖stokesE ρ θ‖ /
          Real.sqrt ρ) / ρ ^ K) +
        Real.exp (π * A) * ((max C1 0 * (‖cexp (-(-x) ^ 2)‖ / ‖-x‖ ^ (2 * K + 1))) / 2) := by
        gcongr
        · rw [norm_mul]
          refine mul_le_mul hq2 (h13.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
          exact le_max_left _ _
        · rw [norm_mul, norm_mul, norm_I, one_mul, norm_div, Complex.norm_two]
          gcongr
          · exact norm_cexp_neg_pi_I_mul_le ρ hα
          · exact herfc.trans (by gcongr; exact le_max_left _ _)
    _ ≤ Real.exp (2 * π * A) * (max C2 0 * (Real.exp (π * A) / Real.sin δ * ‖stokesE ρ θ‖ /
          Real.sqrt ρ) / ρ ^ K) +
        Real.exp (π * A) * ((max C1 0 * (2 ^ (K + 1) / m ^ (2 * K + 1) * ‖stokesE ρ θ‖ /
          (Real.sqrt ρ * ρ ^ K))) / 2) := by gcongr
    _ = C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by simp only [C]; field_simp

/-! ### §2.11(iv): the size of the erfc term off the Stokes line -/

theorem erfcAsymp_zero (z : ℂ) : erfcAsymp 0 z = 0 := by simp [erfcAsymp]

/-- `e^{−x²}/|x| ≤ (√2/m) e^{−x²}/√ρ` for `x = √(ρ/2) c`, `|c| ≥ m`. -/
theorem norm_stokes_gauss_div_le {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) {c : ℂ} (hc : m ≤ ‖c‖)
    {C : ℝ} {u : ℂ}
    (hu : ‖u‖ ≤ C * (‖cexp (-((Real.sqrt (ρ / 2) : ℂ) * c) ^ 2)‖ /
      ‖(Real.sqrt (ρ / 2) : ℂ) * c‖ ^ (2 * 0 + 1))) :
    ‖u‖ ≤ max C 0 * (Real.sqrt 2 / m) * ‖cexp (-((Real.sqrt (ρ / 2) : ℂ) * c) ^ 2)‖ /
      Real.sqrt ρ := by
  set G := ‖cexp (-((Real.sqrt (ρ / 2) : ℂ) * c) ^ 2)‖
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hx : ‖(Real.sqrt (ρ / 2) : ℂ) * c‖ = Real.sqrt ρ / Real.sqrt 2 * ‖c‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_div hρ.le]
  have hxlow : Real.sqrt ρ / Real.sqrt 2 * m ≤ ‖(Real.sqrt (ρ / 2) : ℂ) * c‖ := by
    rw [hx]; gcongr
  have hG : 0 ≤ G := norm_nonneg _
  rw [mul_zero, zero_add, pow_one] at hu
  calc ‖u‖ ≤ max C 0 * (G / ‖(Real.sqrt (ρ / 2) : ℂ) * c‖) :=
        hu.trans (by gcongr; exact le_max_left _ _)
    _ ≤ max C 0 * (G / (Real.sqrt ρ / Real.sqrt 2 * m)) := by gcongr
    _ = _ := by field_simp

theorem neg_cos_le_cos_of_abs_le {δ t : ℝ} (hδ : 0 ≤ δ) (ht : |t| ≤ π - δ) :
    -Real.cos δ ≤ Real.cos t := by
  rw [← Real.cos_abs t, ← Real.cos_pi_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) ht

/-- **§2.11(iv), `|θ| ≤ π − δ`** (DLMF: `0 ≤ θ ≤ π − δ`): `c(θ)` is in the right half-plane and
`erfc(√(ρ/2) c(θ)) = O(E/√ρ)`, `E = e^{iρ(π−θ)}e^{−ρ−z}`, the same exponentially-small order as
the `h_{2s}` terms of 2.11.15; `|E| = e^{−ρ(1+cos θ)} ≤ e^{−ρ(1−cos δ)}`. -/
theorem dlmf_2_11_iv_erfc_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ θ : ℝ, |θ| ≤ π - δ →
      ‖erfc ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ)‖ ≤ C * ‖stokesE ρ θ‖ / Real.sqrt ρ ∧
        ‖stokesE ρ θ‖ ≤ Real.exp (-(ρ * (1 - Real.cos δ))) := by
  obtain ⟨m, hm0, hm⟩ := exists_stokesC_lower (a := -π + δ) (b := π - δ) (by linarith)
    (by linarith [Real.pi_pos]) fun θ hθ h0 => by
      have := stokesC_re_pos (θ := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [h0] at this; simp at this
  obtain ⟨C1, h1⟩ := dlmf_7_12_1 0 (δ := π / 4) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨max C1 0 * (Real.sqrt 2 / m), fun ρ hρ θ hθ => ?_⟩
  have hθ' : θ ∈ Icc (-π + δ) (π - δ) := ⟨by linarith [(abs_le.mp hθ).1], (abs_le.mp hθ).2⟩
  have hre : 0 < (stokesC θ).re := stokesC_re_pos (by linarith [hθ'.1]) (by linarith [hθ'.2])
  set x := (Real.sqrt (ρ / 2) : ℂ) * stokesC θ
  have hxre : 0 < x.re := by
    simp only [x, Complex.re_ofReal_mul]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hre
  have hx0 : x ≠ 0 := fun h => by rw [h] at hxre; simp at hxre
  have hxarg : |arg x| ≤ 3 * π / 4 - π / 4 := by
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hxre)
    linarith
  have herfc := (h1 x hx0 hxarg).1
  rw [erfcAsymp_zero, sub_zero] at herfc
  have hE : stokesE ρ θ = cexp (-x ^ 2) := stokesE_eq hρ.le θ
  refine ⟨?_, ?_⟩
  · rw [hE]; exact norm_stokes_gauss_div_le hρ hm0 (hm θ hθ') herfc
  · rw [hE, norm_exp_neg_stokes_le hρ.le]
    refine Real.exp_le_exp.mpr ?_
    have := neg_cos_le_cos_of_abs_le hδ.le hθ
    nlinarith

/-- **§2.11(iv), `π + δ ≤ θ ≤ 3π − δ`**: `c(θ)` is in the left half-plane and
`erfc(√(ρ/2) c(θ))` differs from `2` by `O(E/√ρ)`, an exponentially-small quantity
(`|E| ≤ e^{−ρ(1−cos δ)}`). -/
theorem dlmf_2_11_iv_erfc_two {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ θ : ℝ, π + δ ≤ θ → θ ≤ 3 * π - δ →
      ‖erfc ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ) - 2‖ ≤ C * ‖stokesE ρ θ‖ / Real.sqrt ρ ∧
        ‖stokesE ρ θ‖ ≤ Real.exp (-(ρ * (1 - Real.cos δ))) := by
  obtain ⟨m, hm0, hm⟩ := exists_stokesC_lower (a := π + δ) (b := 3 * π - δ)
    (by linarith [Real.pi_pos]) (by linarith) fun θ hθ h0 => by
      have := stokesC_re_neg (θ := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [h0] at this; simp at this
  obtain ⟨C1, h1⟩ := dlmf_7_12_1 0 (δ := π / 4) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨max C1 0 * (Real.sqrt 2 / m), fun ρ hρ θ hθ1 hθ2 => ?_⟩
  have hθ' : θ ∈ Icc (π + δ) (3 * π - δ) := ⟨hθ1, hθ2⟩
  have hre : (stokesC θ).re < 0 := stokesC_re_neg (by linarith) (by linarith)
  set y := (Real.sqrt (ρ / 2) : ℂ) * (-stokesC θ)
  have hyre : 0 < y.re := by
    simp only [y, Complex.re_ofReal_mul, neg_re]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)
  have hy0 : y ≠ 0 := fun h => by rw [h] at hyre; simp at hyre
  have hyarg : |arg y| ≤ 3 * π / 4 - π / 4 := by
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hyre)
    linarith
  have herfc := (h1 y hy0 hyarg).2
  rw [erfcAsymp_zero, sub_zero, show -y = (Real.sqrt (ρ / 2) : ℂ) * stokesC θ by
    simp only [y]; ring] at herfc
  have hE : stokesE ρ θ = cexp (-y ^ 2) := by
    rw [stokesE_eq hρ.le θ]; simp only [y]; ring_nf
  refine ⟨?_, ?_⟩
  · rw [hE]
    exact norm_stokes_gauss_div_le hρ hm0 (by rw [norm_neg]; exact hm θ hθ') herfc
  · rw [stokesE_eq hρ.le, norm_exp_neg_stokes_le hρ.le]
    refine Real.exp_le_exp.mpr ?_
    have h2 : Real.cos θ = Real.cos (θ - 2 * π) := (Real.cos_sub_two_pi θ).symm
    have := neg_cos_le_cos_of_abs_le hδ.le (t := θ - 2 * π)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [← h2] at this
    nlinarith

end Azurite.DLMF
