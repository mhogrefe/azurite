/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WCounter

@[expose] public section

/-!
# DLMF 8.12.8 for complex `a` off the real axis

`T(a, η)` for complex `a` and `w = ln λ` on the Riemann surface (`etaTc`), defined by the upper
sign of 8.12.5 in its original form,
`Γ(a+1) e^{πia}/(2πi) Γ(−a, ze^{πi}) = −½ erfc(iη(a/2)^{1/2}) + iT`.

For `ℑa ≠ 0` it is expressed by the functions of 8.12.3–8.12.4 at the parameter `−a`
(`etaTc_eq_of_im_neg`, `etaTc_eq_of_im_pos`): with `σ = −sgn ℑa`,

`T(a, η) = σi (S(−a, η) + (c − 1) Q(−a, −z))`, `c = 1/(1 − e^{−2σπia})`, `|c − 1| ≈ e^{−2π|ℑa|}`.

Hence, from 8.12.7 at `−a` (`dlmf_8_12_7_surface`): **`dlmf_8_12_8_complex`** — for
`δ ≤ |ph a| ≤ π − δ` and `−z` principal,

`|T − e^{aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k (−a)^{−k}| ≤ C|a|^{−K} |e^{aη²/2}/(2πa)^{1/2}|
  + C e^{−2π|ℑa|} (1 + |e^{aη²/2}|)`.

The second term cannot be dropped: for `ℜa < 0`, `ℑa < 0` and `λ → 0⁺`, `T → i(c − 1) ≠ 0` while
`e^{aη²/2} → 0` (**`dlmf_8_12_8_fails`**). So 8.12.8 is not uniform in `λ` in the relative sense
either.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-- `Γ(a+1) e^{σπia}/(2πi) Γ(−a, ze^{σπi})`, `z = a e^w`, on the Riemann surface. -/
noncomputable def etaTWc (σ : ℝ) (a w : ℂ) : ℂ :=
  Gamma (a + 1) * cexp (σ * π * I * a) / (2 * π * I) *
    incGammaUpperW (-a) (Complex.log a + w + σ * π * I)

/-- **`T(a, η)`** for complex `a`, as a function of `w = ln λ` (upper sign of 8.12.5, original
form). -/
noncomputable def etaTc (a w : ℂ) : ℂ :=
  -I * (etaTWc 1 a w + erfc (I * (etaW w * halfSqrt a)) / 2)

/-! ### `−a` -/

theorem exp_pi_I_half : cexp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem halfSqrt_neg_of_im_neg {a : ℂ} (him : a.im < 0) : halfSqrt (-a) = I * halfSqrt a := by
  have ha : a ≠ 0 := fun h => by rw [h] at him; simp at him
  rw [halfSqrt_eq_exp (neg_ne_zero.mpr ha), halfSqrt_eq_exp ha, log_neg_of_im_neg him,
    show (Complex.log a + π * I) / 2 = π * I / 2 + Complex.log a / 2 by ring, Complex.exp_add,
    exp_pi_I_half]
  ring

theorem halfSqrt_neg_of_im_pos {a : ℂ} (him : 0 < a.im) : halfSqrt (-a) = -I * halfSqrt a := by
  have ha : a ≠ 0 := fun h => by rw [h] at him; simp at him
  have hinv : cexp (-(π * I / 2)) = -I := by
    rw [Complex.exp_neg, exp_pi_I_half, Complex.inv_I]
  rw [halfSqrt_eq_exp (neg_ne_zero.mpr ha), halfSqrt_eq_exp ha, log_neg_of_im_pos him,
    show (Complex.log a - π * I) / 2 = -(π * I / 2) + Complex.log a / 2 by ring, Complex.exp_add,
    hinv]
  ring

theorem sin_pi_mul_ne_zero_of_im {a : ℂ} (him : a.im ≠ 0) : Complex.sin (π * a) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : a = k := by
    have : (π : ℂ) * a = π * k := by rw [hk]; ring
    exact mul_left_cancel₀ hpi this
  rw [this] at him
  simp at him

theorem gamma_neg_ne_zero {a : ℂ} (him : a.im ≠ 0) : Gamma (-a) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm => him ?_
  have : a = m := by linear_combination -hm
  rw [this]; simp

/-- `Γ(a+1) Γ(−a) e^{πia}/(2πi) = −1/(1 − e^{−2πia})`. -/
theorem gamma_prefactor {a : ℂ} (him : a.im ≠ 0) :
    Gamma (a + 1) * cexp (1 * π * I * a) / (2 * π * I) * Gamma (-a) =
      -(1 - cexp (-(2 * π * I * a)))⁻¹ ∧ 1 - cexp (-(2 * π * I * a)) ≠ 0 := by
  have hs := sin_pi_mul_ne_zero_of_im him
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (-a)
  rw [show (1 : ℂ) - -a = a + 1 by ring, show (π : ℂ) * -a = -(π * a) by ring, Complex.sin_neg]
    at hrefl
  have hsin : Complex.sin (π * a) = (cexp (-(π * a) * I) - cexp (π * a * I)) * I / 2 := rfl
  set X := cexp (π * a * I) with hX
  have hXinv : cexp (-(π * a) * I) = X⁻¹ := by
    rw [hX, ← Complex.exp_neg]; congr 1; ring
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hE : cexp (-(2 * π * I * a)) = X⁻¹ ^ 2 := by
    rw [← hXinv, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hX1 : cexp (1 * π * I * a) = X := by rw [hX]; congr 1; ring
  rw [hXinv] at hsin
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hne : 1 - X⁻¹ ^ 2 ≠ 0 := by
    intro h0
    apply hs
    rw [hsin]
    have : X⁻¹ - X = 0 := by
      have h1 : X * (1 - X⁻¹ ^ 2) = 0 := by rw [h0, mul_zero]
      field_simp at h1
      field_simp
      linear_combination -h1
    rw [this]; ring
  rw [hE, hX1]
  refine ⟨?_, hne⟩
  have hprod : Gamma (a + 1) * Gamma (-a) = -(π / Complex.sin (π * a)) := by
    rw [mul_comm, hrefl, div_neg]
  have : Gamma (a + 1) * X / (2 * π * I) * Gamma (-a) =
      Gamma (a + 1) * Gamma (-a) * (X / (2 * π * I)) := by ring
  rw [this, hprod, hsin]
  have hden : (X⁻¹ - X) * I / 2 ≠ 0 := by rw [← hsin]; exact hs
  have hXX : X⁻¹ - X ≠ 0 := fun h => hden (by rw [h]; ring)
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hXX' : X ^ 2 - 1 ≠ 0 := by
    intro h; apply hXX; field_simp; linear_combination -h
  field_simp
  have h1X : 1 - X ^ 2 ≠ 0 := fun h => hXX' (by linear_combination -h)
  linear_combination hI2 + mul_inv_cancel₀ h1X

/-! ### `T` through `S(−a, η)` and `Q(−a, −z)` -/

/-- For `ℑa < 0`: `T = i (S(−a) + (c − 1) Q(−a))`, `c = 1/(1 − e^{−2πia})`. -/
theorem etaTc_eq_of_im_neg {a : ℂ} (him : a.im < 0) (w : ℂ) :
    etaTc a w = I * (etaSW (-a) w +
      ((1 - cexp (-(2 * π * I * a)))⁻¹ - 1) * etaQU (-a) w) := by
  obtain ⟨hP, -⟩ := gamma_prefactor him.ne
  have hΓ := gamma_neg_ne_zero him.ne
  have hG : incGammaUpperW (-a) (Complex.log a + w + (1 : ℝ) * π * I) =
      Gamma (-a) * etaQU (-a) w := by
    rw [etaQU, mul_div_cancel₀ _ hΓ, log_neg_of_im_neg him]
    congr 1; push_cast; ring
  have hT : etaTWc 1 a w = -(1 - cexp (-(2 * π * I * a)))⁻¹ * etaQU (-a) w := by
    rw [etaTWc, hG, ← hP]; push_cast; ring
  have he : I * (etaW w * halfSqrt a) = etaW w * halfSqrt (-a) := by
    rw [halfSqrt_neg_of_im_neg him]; ring
  rw [etaTc, hT, he, etaSW]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  ring

/-- For `ℑa > 0`: `T = −i (S(−a) + (c − 1) Q(−a))`, `c = 1/(1 − e^{2πia})`. -/
theorem etaTc_eq_of_im_pos {a : ℂ} (him : 0 < a.im) (w : ℂ) :
    etaTc a w = -I * (etaSW (-a) w +
      ((1 - cexp (2 * π * I * a))⁻¹ - 1) * etaQU (-a) w) := by
  obtain ⟨hP, hE1⟩ := gamma_prefactor him.ne'
  have hΓ := gamma_neg_ne_zero him.ne'
  set E := cexp (-(2 * π * I * a)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hE' : cexp (2 * π * I * a) = E⁻¹ := by rw [hE, ← Complex.exp_neg, neg_neg]
  have hc := one_sub_incGammaUpperW_add_two_pi_I (-a) (Complex.log (-a) + w)
  rw [show 2 * (π : ℂ) * I * -a = -(2 * π * I * a) by ring, ← hE] at hc
  have hG : incGammaUpperW (-a) (Complex.log a + w + (1 : ℝ) * π * I) =
      Gamma (-a) * (1 - E * (1 - etaQU (-a) w)) := by
    have e1 : Complex.log a + w + (1 : ℝ) * π * I = Complex.log (-a) + w + 2 * π * I := by
      rw [log_neg_of_im_pos him]; push_cast; ring
    rw [e1, etaQU, div_eq_mul_inv]
    field_simp at hc ⊢
    linear_combination -hc
  have hT : etaTWc 1 a w = -(1 - E)⁻¹ * (1 - E * (1 - etaQU (-a) w)) := by
    rw [etaTWc, hG, ← hP]; push_cast; ring
  have he : I * (etaW w * halfSqrt a) = -(etaW w * halfSqrt (-a)) := by
    rw [halfSqrt_neg_of_im_pos him]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination (etaW w * halfSqrt a) * hI2 * 0
  have hkey : (1 - E⁻¹)⁻¹ - 1 = -(1 - E)⁻¹ := by
    have h1 : E - 1 ≠ 0 := fun h => hE1 (by linear_combination -h)
    field_simp
    ring
  rw [etaTc, hT, he, dlmf_7_4_2, etaSW, hE', hkey]
  have hcancel : (1 - E)⁻¹ * (1 - E) = 1 := inv_mul_cancel₀ hE1
  linear_combination (I * (1 - etaQU (-a) w)) * hcancel

/-! ### The expansion -/

theorem one_le_norm_q {b : ℂ} (hb : 1 ≤ ‖b‖) : 1 ≤ ‖2 * (Real.sqrt π : ℂ) * halfSqrt b‖ := by
  have hsp : 1 ≤ Real.sqrt π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hs2 : 1 / 2 ≤ Real.sqrt (‖b‖ / 2) := by
    rw [Real.le_sqrt' (by norm_num)]; linarith
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), norm_halfSqrt]
  nlinarith

/-- `T − e^{aη²/2}/(2πa)^{1/2} ∑ c_k (−a)^{−k}` in terms of the remainder of 8.12.7 at `−a`. -/
theorem etaTc_sub_eq {a : ℂ} (him : a.im ≠ 0) (K : ℕ) (w : ℂ) :
    ∃ (ε u : ℂ), ‖u‖ = 1 ∧ ‖ε‖ = Real.exp (-(2 * π * |a.im|)) ∧
      etaTc a w - gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
          ∑ k ∈ Finset.range K, etaCW k w * (-a)⁻¹ ^ k =
        u * (etaRW (-a) K w + ((1 - ε)⁻¹ - 1) * etaQU (-a) w) := by
  rcases lt_or_gt_of_ne him with h | h
  · refine ⟨cexp (-(2 * π * I * a)), I, Complex.norm_I, ?_, ?_⟩
    · rw [Complex.norm_exp, abs_of_neg h]; congr 1; simp
    · rw [etaTc_eq_of_im_neg h, etaRW, halfSqrt_neg_of_im_neg h]
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      have ha : a ≠ 0 := fun h0 => by rw [h0] at h; simp at h
      have hh := halfSqrt_ne_zero ha
      have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
      have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      field_simp
      ring
  · refine ⟨cexp (2 * π * I * a), -I, by simp, ?_, ?_⟩
    · rw [Complex.norm_exp, abs_of_pos h]; congr 1; simp
    · rw [etaTc_eq_of_im_pos h, etaRW, halfSqrt_neg_of_im_pos h]
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      have ha : a ≠ 0 := fun h0 => by rw [h0] at h; simp at h
      have hh := halfSqrt_ne_zero ha
      have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
      have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      field_simp
      ring

theorem abs_arg_neg_le {δ : ℝ} (hδ : 0 < δ) {a : ℂ} (h1 : δ ≤ |arg a|) (h2 : |arg a| ≤ π - δ) :
    a.im ≠ 0 ∧ |arg (-a)| ≤ π - δ := by
  rcases le_or_gt 0 (arg a) with h0 | h0
  · rw [abs_of_nonneg h0] at h1 h2
    by_cases him : 0 < a.im
    · refine ⟨him.ne', ?_⟩
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, abs_of_nonpos (by linarith [arg_le_pi a])]
      linarith
    · exfalso
      -- `0 ≤ ph a` and `ℑa ≤ 0` force `ℑa = 0`, so `ph a ∈ {0, π}`
      have hge : 0 ≤ a.im := Complex.arg_nonneg_iff.mp h0
      have hz : a.im = 0 := le_antisymm (not_lt.mp him) hge
      rcases le_or_gt 0 a.re with hr | hr
      · have : arg a = 0 := Complex.arg_eq_zero_iff.mpr ⟨hr, hz⟩
        linarith
      · have : arg a = π := Complex.arg_eq_pi_iff.mpr ⟨hr, hz⟩
        linarith
  · rw [abs_of_neg h0] at h1 h2
    have him : a.im < 0 := Complex.arg_neg_iff.mp h0
    refine ⟨him.ne, ?_⟩
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him, abs_of_nonneg (by linarith [neg_pi_lt_arg a])]
    linarith

/-- **DLMF 8.12.8 for complex `a` off the real axis**: for `δ ≤ |ph a| ≤ π − δ` and
`|ph(−a) + ℑw| ≤ π` (`−z` principal),
`|T − e^{aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k (−a)^{−k}| ≤ C|a|^{−K} |e^{aη²/2}/(2πa)^{1/2}|
  + C e^{−2π|ℑa|} (1 + |e^{aη²/2}|)`. -/
theorem dlmf_8_12_8_complex {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a w : ℂ, A₀ ≤ ‖a‖ → δ ≤ |arg a| → |arg a| ≤ π - δ →
      |arg (-a) + w.im| ≤ π →
      ‖etaTc a w - gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
          ∑ k ∈ Finset.range K, etaCW k w * (-a)⁻¹ ^ k‖ ≤
        C * ‖a‖⁻¹ ^ K * ‖gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ +
          C * Real.exp (-(2 * π * |a.im|)) * (1 + ‖gaussEW (-a) w‖) := by
  obtain ⟨C₁, A₁, hC₁0, hA₁, h₁⟩ := dlmf_8_12_7_surface hδ hδ' K
  obtain ⟨C₀, A₂, hC₀0, hA₂, h₀⟩ := dlmf_8_12_7_surface hδ hδ' 0
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  refine ⟨max C₁ (2 * (C₀ + 1)), max (max A₁ A₂) (1 / Real.sin δ), by positivity,
    le_trans hA₁ (le_trans (le_max_left _ _) (le_max_left _ _)), fun a w hA harg1 harg2 hw => ?_⟩
  have hA1 : A₁ ≤ ‖a‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have hA2 : A₂ ≤ ‖a‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have hAs : 1 / Real.sin δ ≤ ‖a‖ := le_trans (le_max_right _ _) hA
  have hone : 1 ≤ ‖a‖ := hA₁.trans hA1
  obtain ⟨him, hargb⟩ := abs_arg_neg_le hδ harg1 harg2
  have ha : a ≠ 0 := fun h0 => him (by rw [h0]; rfl)
  -- `|ℑa| ≥ 1`
  have him1 : 1 ≤ |a.im| := by
    have hs : Real.sin δ ≤ |Real.sin (arg a)| := by
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
      rcases le_total |arg a| (π / 2) with h | h
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h harg1
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := δ) (y := π - |arg a|)
          (by linarith [Real.pi_pos]) (by linarith) (by linarith)
        rwa [Real.sin_pi_sub] at this
    rw [im_eq_norm_mul_sin a, abs_mul, abs_of_nonneg (norm_nonneg a)]
    rw [div_le_iff₀ hsδ] at hAs
    nlinarith [norm_nonneg a]
  set e := Real.exp (-(2 * π * |a.im|)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he2 : e ≤ 1 / 2 := by
    have h1 : e ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this ⊢
      linarith
    linarith
  obtain ⟨ε, u, hu, hε, heq⟩ := etaTc_sub_eq him K w
  rw [← he] at hε
  set b := -a with hb
  have hbn : ‖b‖ = ‖a‖ := norm_neg a
  have hbA1 : A₁ ≤ ‖b‖ := by rw [hbn]; exact hA1
  have hbA2 : A₂ ≤ ‖b‖ := by rw [hbn]; exact hA2
  have hR := h₁ b w hbA1 hargb hw
  have hS := h₀ b w hbA2 hargb hw
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, pow_zero, mul_one] at hS
  have hqb : ‖2 * (Real.sqrt π : ℂ) * halfSqrt b‖ = ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ := by
    simp only [norm_mul, norm_halfSqrt, hbn]
  have hq1 : 1 ≤ ‖2 * (Real.sqrt π : ℂ) * halfSqrt b‖ := one_le_norm_q (by rw [hbn]; exact hone)
  set g := ‖gaussEW b w‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  have hwΩ : w ∈ etaOm := by
    left
    have h1 : |w.im| ≤ |arg b + w.im| + |arg b| := by
      have := abs_sub (arg b + w.im) (arg b)
      simpa using this
    linarith
  -- `Q(−a)`
  have hQ : ‖etaQU b w‖ ≤ (C₀ + 1) * (1 + g) := by
    have h1 : etaQU b w = etaSW b w + erfc (etaW w * halfSqrt b) / 2 := by rw [etaSW]; ring
    have h2 : ‖erfc (etaW w * halfSqrt b)‖ ≤ 2 + g := by
      rw [hg, norm_gaussEW_eq_exp_sq hwΩ]; exact norm_erfc_le_two_add _
    have h3 : ‖etaSW b w‖ ≤ C₀ * g := by
      refine hS.trans (mul_le_mul_of_nonneg_left ?_ hC₀0)
      rw [norm_div]
      exact div_le_self hg0 hq1
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    nlinarith
  -- `c − 1`
  have hc : ‖(1 - ε)⁻¹ - 1‖ ≤ 2 * e := by
    have h1 : 1 - e ≤ ‖1 - ε‖ := by
      have := norm_sub_norm_le (1 : ℂ) ε
      rwa [norm_one, hε] at this
    have hne : 1 - ε ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
    have h2 : (1 - ε)⁻¹ - 1 = ε * (1 - ε)⁻¹ := by field_simp; ring
    rw [h2, norm_mul, norm_inv, hε, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  rw [heq, norm_mul, hu, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hR' : ‖etaRW b K w‖ ≤ C₁ * ‖b‖⁻¹ ^ K *
        ‖gaussEW b w / (2 * (Real.sqrt π : ℂ) * halfSqrt b)‖ := hR
    rw [norm_div, hqb, hbn, ← norm_div] at hR'
    refine hR'.trans ?_
    have : 0 ≤ ‖a‖⁻¹ ^ K * ‖gaussEW b w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ := by positivity
    nlinarith [le_max_left C₁ (2 * (C₀ + 1))]
  · rw [norm_mul]
    have h1 : ‖(1 - ε)⁻¹ - 1‖ * ‖etaQU b w‖ ≤ 2 * e * ((C₀ + 1) * (1 + g)) :=
      mul_le_mul hc hQ (norm_nonneg _) (by positivity)
    refine h1.trans ?_
    have : 0 ≤ e * (1 + g) := by positivity
    nlinarith [le_max_right C₁ (2 * (C₀ + 1))]

/-- **8.12.8 is not uniform in `λ` in the relative sense**: for `ℜa < 0`, `ℑa < 0` and
`λ = e^{−t} → 0⁺`, `T → i e^{−2πia}/(1 − e^{−2πia}) ≠ 0` while `e^{aη²/2} → 0`. -/
theorem dlmf_8_12_8_fails {a : ℂ} (hre : a.re < 0) (him : a.im < 0) (hA : 1 ≤ ‖a‖) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖etaTc a (-(t : ℂ))‖ ≤
        C * ‖gaussEW (-a) (-(t : ℂ)) / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ := by
  rintro ⟨C, hC⟩
  set b := -a with hb
  have hbre : 0 < b.re := by simp [hb]; exact hre
  have hbn : 1 ≤ ‖b‖ := by rw [hb, norm_neg]; exact hA
  have hb0 : b ≠ 0 := fun h => by rw [h] at hbre; simp at hbre
  set E := cexp (-(2 * π * I * a)) with hE
  have hEn : ‖E‖ < 1 := by
    rw [hE, Complex.norm_exp]
    have : (-(2 * (π : ℂ) * I * a)).re = 2 * π * a.im := by simp
    rw [this]
    have : 2 * π * a.im < 0 := by nlinarith [Real.pi_pos]
    simpa using Real.exp_lt_exp.mpr this
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hE1 : 1 - E ≠ 0 := fun h => by
    have : E = 1 := by linear_combination -h
    rw [this, norm_one] at hEn; exact lt_irrefl _ hEn
  have hw : ∀ t : ℝ, wOf (arg b) (0 - t) (arg b) = -(t : ℂ) := fun t => by
    apply Complex.ext <;> simp [wOf]
  -- the limits along `w = −t`
  have hS : Tendsto (fun t : ℝ => etaSW b (-(t : ℂ))) atTop (𝓝 0) := by
    have := lim_left (a := b) hbre hbn 0 (δ₁ := π) Real.pi_pos (u := 0) (ψ := arg b)
      (by simp; linarith [Real.pi_pos])
    refine this.congr fun t => ?_
    rw [hw t, etaRW]; simp
  have hQ : Tendsto (fun t : ℝ => etaQU b (-(t : ℂ))) atTop (𝓝 1) := by
    refine (tendsto_etaQU_left hbre 0).congr fun t => ?_
    rw [zero_sub]
  have hT : Tendsto (fun t : ℝ => etaTc a (-(t : ℂ))) atTop
      (𝓝 (I * (0 + ((1 - E)⁻¹ - 1) * 1))) := by
    have := ((hS.add ((hQ.const_mul ((1 - E)⁻¹ - 1)))).const_mul I)
    refine this.congr fun t => ?_
    rw [etaTc_eq_of_im_neg him]
  -- the Gaussian factor tends to `0`
  have hg : Tendsto (fun t : ℝ => C *
      ‖gaussEW b (-(t : ℂ)) / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖) atTop (𝓝 0) := by
    have hF : ∀ t : ℝ, 0 ≤ t → Real.cos (arg b) * t -
        (1 + Real.cos (arg b)) ≤ Fr (arg b) (0 - t) (arg b) := by
      intro t ht
      unfold Fr
      have h1 : -1 ≤ Real.exp (0 - t) * Real.cos (arg b) := by
        have h2 : Real.exp (0 - t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h3 := Real.neg_one_le_cos (arg b)
        nlinarith [Real.exp_pos (0 - t)]
      nlinarith
    have h0 := tendsto_gaussEW_zero hb0 hbn (u := fun t => 0 - t) (ψ := fun _ => arg b)
      (cos_arg_pos hbre) hF
    have := (h0.div_const ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖).const_mul C
    simp only [zero_div, mul_zero] at this
    refine this.congr fun t => ?_
    rw [hw t, norm_div]
  have hzero : Tendsto (fun t : ℝ => etaTc a (-(t : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 0] with t ht using hC t ht
  have := tendsto_nhds_unique hT hzero
  have hne : (1 - E)⁻¹ - 1 ≠ 0 := by
    have h2 : (1 - E)⁻¹ - 1 = E * (1 - E)⁻¹ := by field_simp; ring
    rw [h2]; exact mul_ne_zero hE0 (inv_ne_zero hE1)
  simp only [zero_add, mul_one, mul_eq_zero, Complex.I_ne_zero, false_or] at this
  exact hne this

end Azurite.DLMF
