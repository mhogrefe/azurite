/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WTZone

@[expose] public section

/-!
# DLMF 8.12.8 for `a` near the positive real axis and complex `λ`

**`dlmf_8_12_8_near_real`**: for `δ ∈ (0, π/2]` and `K` there are `C`, `A₀` such that for
`|a| ≥ A₀`, `|ph a| ≤ ¼ sin δ` and every `w = ln λ` with `|ℑw| ≤ 2π − δ`,

`|T(a, η) − e^{aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k(η) (−a)^{−k}| ≤ C|a|^{−K} |e^{aη²/2}/(2πa)^{1/2}|`.

So for `a` near the positive real axis — in particular for real `a` — the expansion of `T` does
hold uniformly in DLMF's sector `|ph λ| ≤ 2π − δ`.

The proof for `ℑa ≤ 0` is `TGeom.zoneT` for the parameter `−a` (`tGeom`); `ℑa > 0` follows by
conjugation (`etaTc_conj`, which uses that the two signs of 8.12.5 define the same `T`).
`etaTc_ofReal`: for real `a > 0`, `λ > 0` this `T` is the `etaT` of `Section12T.lean`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### The geometric hypotheses hold near the positive real axis -/

theorem tGeom {δ₁ b : ℝ} {a : ℂ} {K : ℕ} (hδ₁ : δ₁ ≤ π / 2)
    (h : RemSys (-a) (etaRT a K) (tB a K) δ₁ b) (him : a.im ≤ 0)
    (harg : |arg a| ≤ Real.sin δ₁ / 4) :
    TGeom (-a) (etaRT a K) (tB a K) δ₁ b (remC (-a) * b * 4) := by
  have hδ0 := h.hδ₁
  have hpi := Real.pi_pos
  have hsδ0 : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hsδ1 : Real.sin δ₁ ≤ 1 := Real.sin_le_one _
  have hsδ : Real.sin δ₁ ≤ δ₁ := Real.sin_le hδ0.le
  have ha0 : a ≠ 0 := by have := h.ha; simpa using this
  have hre : 0 < a.re := by
    have h1 : |arg a| < π / 2 := by linarith
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 ha0
  have hargle : arg a ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := Complex.arg_nonneg_iff.mp hpos.le
    have h0 : a.im = 0 := le_antisymm him this
    have := Complex.arg_eq_zero_iff.mpr ⟨hre.le, h0⟩
    linarith
  have hargge : -(Real.sin δ₁ / 4) ≤ arg a := (abs_le.mp harg).1
  have hθ : arg (-a) = arg a + π := arg_neg_of_im_nonpos hre him
  have hcos : 3 / 4 ≤ Real.cos (arg a) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := arg a)
    have h2 : (arg a) ^ 2 ≤ (1 / 4) ^ 2 := by
      have : |arg a| ≤ 1 / 4 := by linarith
      exact sq_le_sq' (by linarith [(abs_le.mp this).1]) (abs_le.mp this).2
    nlinarith
  have hsin0 : Real.sin (arg a) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hargle (by linarith [neg_pi_lt_arg a])
  have hsinle : -Real.sin (arg a) ≤ Real.sin δ₁ / 4 := by
    have h1 : Real.sin (-arg a) ≤ -arg a := Real.sin_le (by linarith)
    rw [Real.sin_neg] at h1
    linarith
  refine ⟨h, hδ₁, by have := remC_nonneg (-a); have := h.hb; positivity, ?_, ?_, ?_, ?_,
    fun u ψ h1 h2 h3 h4 => anchorT_zero h hre him h1 h2 h3 h4,
    fun u ψ₀ h1 h2 h3 h4 => anchorT_one h hre him h1 h2 h3 h4⟩
  · rw [hθ]; linarith
  · rw [hθ, Real.cos_add_pi]; linarith
  · rw [hθ, Real.sin_add_pi]; linarith
  · rw [hθ, Real.sin_add_pi]
    refine le_min ?_ ?_ <;> linarith

/-! ### The bound for `ℑa ≤ 0` -/

theorem remainderT_bound_nonpos {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a w : ℂ, A₀ ≤ ‖a‖ → a.im ≤ 0 →
      |arg a| ≤ Real.sin δ / 4 → |w.im| ≤ 2 * π - δ →
      ‖etaRT a K w‖ ≤ C * ‖a‖⁻¹ ^ K *
        ‖gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ := by
  obtain ⟨C₀, Rr, hC₀0, hsys⟩ := exists_remSys_T (δ := π / 2) (δ₁ := δ) (by positivity)
    (by linarith [Real.pi_pos]) hδ (K + 1)
  obtain ⟨M₀, hM₀0, hM₀⟩ := etaCW_bound_strip K hδ
  have hpi := Real.pi_pos
  have hsδ1 : Real.sin δ ≤ 1 := Real.sin_le_one _
  have hJ : 0 ≤ JT := by unfold JT; positivity
  refine ⟨C₀ * (4 + JT) + M₀, max 1 Rr, by positivity, le_max_left _ _,
    fun a w hA him harg hw => ?_⟩
  have hA1 : 1 ≤ ‖a‖ := le_trans (le_max_left _ _) hA
  have hAR : Rr ≤ ‖a‖ := le_trans (le_max_right _ _) hA
  have ha : a ≠ 0 := fun h => by rw [h] at hA1; simp at hA1; linarith
  have hc0 : -a ≠ 0 := neg_ne_zero.mpr ha
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h := hsys a (by linarith [Real.pi_gt_three]) hA1 hAR
  have G := tGeom hδ' h him harg
  have hz := G.zoneT (u := w.re) (ψ := arg (-a) + w.im) (by simpa using hw)
  have hwOf : wOf (arg (-a)) w.re (arg (-a) + w.im) = w := by
    apply Complex.ext <;> simp [wOf]
  unfold BdG at hz
  rw [hwOf, ← norm_gaussEW_wOf hc0, hwOf] at hz
  set g := ‖gaussEW (-a) w‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  have hpis : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  set qn := ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ with hqn
  have hqn0 : 0 < qn := by
    rw [hqn]
    exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (by exact_mod_cast hpis.ne')) (halfSqrt_ne_zero ha))
  have hqc : ‖2 * (Real.sqrt π : ℂ) * halfSqrt (-a)‖ = qn := by
    rw [hqn]; simp only [norm_mul, norm_halfSqrt, norm_neg]
  set P := ‖a‖⁻¹ ^ K with hP
  have hP0 : 0 ≤ P := by positivity
  have hkey := remC_mul_inv hc0
  rw [hqc, norm_neg] at hkey
  have h1 : remC (-a) * (C₀ * ‖a‖⁻¹ ^ (K + 1)) * 4 + remC (-a) * (C₀ * ‖a‖⁻¹ ^ (K + 1)) * JT =
      C₀ * (4 + JT) * P / qn := by
    rw [pow_succ, ← hP]
    have : remC (-a) * (C₀ * (P * ‖a‖⁻¹)) * 4 + remC (-a) * (C₀ * (P * ‖a‖⁻¹)) * JT =
        C₀ * (4 + JT) * P * (remC (-a) * ‖a‖⁻¹) := by ring
    rw [this, hkey]; ring
  have h3 : ‖gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
      (etaCW K w * (-a)⁻¹ ^ K)‖ ≤ M₀ * P * g / qn := by
    rw [norm_mul, norm_div, ← hqn, ← hg, norm_mul, norm_pow, norm_inv, norm_neg, ← hP]
    have := (hM₀ w hw).1
    calc g / qn * (‖etaCW K w‖ * P) ≤ g / qn * (M₀ * P) := by gcongr
      _ = _ := by ring
  have hsplit : etaRT a K w = etaRT a (K + 1) w +
      gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * (-a)⁻¹ ^ K) := by
    rw [etaRT, etaRT, Finset.sum_range_succ]; ring
  rw [hsplit, norm_div, ← hqn, ← hg]
  refine (norm_add_le _ _).trans ?_
  rw [h1] at hz
  calc ‖etaRT a (K + 1) w‖ +
        ‖gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * (-a)⁻¹ ^ K)‖
      ≤ C₀ * (4 + JT) * P / qn * g + M₀ * P * g / qn := add_le_add hz h3
    _ = _ := by ring

/-! ### Conjugation -/

/-- `T(ā, w̄) = \overline{T(a, w)}`. -/
theorem etaTc_conj {a : ℂ} (ha : a ≠ 0) (harg : arg a ≠ π) (hG : Gamma (a + 1) ≠ 0) {w : ℂ}
    (hw : w ∈ etaOm) : etaTc (conj a) (conj w) = conj (etaTc a w) := by
  have hG' : Gamma (conj a + 1) ≠ 0 := by
    have : conj a + 1 = conj (a + 1) := by simp
    rw [this, Complex.Gamma_conj]
    simpa using hG
  have hsub := etaTWc_sub hG' (conj w)
  have hTW : conj (etaTWc 1 a w) = -etaTWc (-1) (conj a) (conj w) := by
    rw [etaTWc, etaTWc, map_mul, map_div₀, map_mul, ← Complex.Gamma_conj, ← incGammaUpperW_conj,
      ← Complex.exp_conj]
    simp only [map_add, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I,
      Complex.log_conj a harg, conj_two]
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e1 : ((1 : ℝ) : ℂ) * π * -I * conj a = ((-1 : ℝ) : ℂ) * π * I * conj a := by
      push_cast; ring
    have e2 : conj (Complex.log a) + conj w + ((1 : ℝ) : ℂ) * π * -I =
        conj (Complex.log a) + conj w + ((-1 : ℝ) : ℂ) * π * I := by push_cast; ring
    rw [e1, e2, ← Complex.log_conj a harg]
    field_simp
  have hζ : conj (I * (etaW w * halfSqrt a)) = -(I * (etaW (conj w) * halfSqrt (conj a))) := by
    rw [map_mul, map_mul, Complex.conj_I, etaW_conj hw, halfSqrt_conj ha harg]; ring
  rw [etaTc, etaTc, map_mul, map_neg, Complex.conj_I, map_add, map_div₀, ← erfc_conj, hζ, hTW,
    dlmf_7_4_2, conj_two]
  linear_combination (-I) * hsub

theorem etaRT_conj {a : ℂ} (ha : a ≠ 0) (harg : arg a ≠ π) (hG : Gamma (a + 1) ≠ 0) (K : ℕ)
    {w : ℂ} (hw : w ∈ etaOm) : etaRT (conj a) K (conj w) = conj (etaRT a K w) := by
  have hg : gaussEW (-conj a) (conj w) = conj (gaussEW (-a) w) := by
    rw [← gaussEW_conj, map_neg]
  rw [etaRT, etaRT, etaTc_conj ha harg hG hw, hg, halfSqrt_conj ha harg]
  simp only [map_sub, map_mul, map_div₀, map_sum, map_pow, map_inv₀, map_neg, Complex.conj_ofReal,
    conj_two]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [etaCW_conj k hw]

/-! ### The theorem -/

/-- **DLMF 8.12.8 near the positive real axis**: for `|ph a| ≤ ¼ sin δ` and `|ℑ ln λ| ≤ 2π − δ`,
`T(a, η) = e^{aη²/2}/(2πa)^{1/2} (∑_{k<K} c_k(η) (−a)^{−k} + O(a^{−K}))`. -/
theorem dlmf_8_12_8_near_real {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a w : ℂ, A₀ ≤ ‖a‖ → |arg a| ≤ Real.sin δ / 4 →
      |w.im| ≤ 2 * π - δ →
      ‖etaTc a w - gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
          ∑ k ∈ Finset.range K, etaCW k w * (-a)⁻¹ ^ k‖ ≤
        C * ‖a‖⁻¹ ^ K * ‖gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ := by
  obtain ⟨C, A₀, hC0, hA₀, hmain⟩ := remainderT_bound_nonpos hδ hδ' K
  refine ⟨C, A₀, hC0, hA₀, fun a w hA harg hw => ?_⟩
  have hA1 : 1 ≤ ‖a‖ := hA₀.trans hA
  have ha : a ≠ 0 := fun h => by rw [h] at hA1; simp at hA1; linarith
  have hpi := Real.pi_pos
  have hsδ1 : Real.sin δ ≤ 1 := Real.sin_le_one _
  have hπ3 := Real.pi_gt_three
  have hπ : arg a ≠ π := fun h => by
    rw [h, abs_of_pos Real.pi_pos] at harg; linarith
  show ‖etaRT a K w‖ ≤ _
  rcases le_or_gt a.im 0 with him | him
  · exact hmain a w hA him harg hw
  · have hre : 0 < a.re := by
      have h1 : |arg a| < π / 2 := by linarith
      rcases Complex.abs_arg_lt_pi_div_two_iff.mp h1 with h2 | h2
      · exact h2
      · exact absurd h2 ha
    have hG : Gamma (a + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hwΩ : w ∈ etaOm := Or.inl (by linarith)
    have hargc : arg (conj a) = -arg a := by simp [Complex.arg_conj, hπ]
    have := hmain (conj a) (conj w) (by rwa [Complex.norm_conj]) (by simp; linarith)
      (by rw [hargc, abs_neg]; exact harg) (by simpa using hw)
    have hg : gaussEW (-conj a) (conj w) = conj (gaussEW (-a) w) := by
      rw [← gaussEW_conj, map_neg]
    rwa [etaRT_conj ha hπ hG K hwΩ, hg, halfSqrt_conj ha hπ, Complex.norm_conj,
      Complex.norm_conj, ← Complex.conj_ofReal, ← conj_two, ← map_mul, ← map_mul, ← map_div₀,
      Complex.norm_conj] at this

/-! ### Real `a` and `λ` -/

theorem halfSqrt_ofReal {a : ℝ} (ha : 0 < a) : halfSqrt (a : ℂ) = (Real.sqrt (a / 2) : ℂ) := by
  rw [halfSqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast; rfl

/-- For real `a > 0` and `λ > 0`, `etaTc` is the `T(a, η)` of `Section12T.lean`. -/
theorem etaTc_ofReal {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    etaTc (a : ℂ) ((Real.log t : ℝ) : ℂ) = etaT a t := by
  have hw : ((1 : ℝ) : ℂ) * π * I = (1 : ℂ) * π * I := by push_cast; ring
  have harg : Complex.log (a : ℂ) + ((Real.log t : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * π * I =
      negArg 1 a t := by
    rw [negArg, Real.log_mul ha.ne' ht.ne', ← Complex.ofReal_log ha.le]
    push_cast; ring
  have hU : I * (etaW ((Real.log t : ℝ) : ℂ) * halfSqrt (a : ℂ)) = I * etaU a t := by
    rw [etaW_ofReal_eq, Real.exp_log ht, halfSqrt_ofReal ha, etaU]
    push_cast; ring
  rw [etaTc, etaT, etaTWc, etaTW, harg, hU]

end Azurite.DLMF
