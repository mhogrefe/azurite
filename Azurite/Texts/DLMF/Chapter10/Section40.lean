/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Exp
public import Azurite.Texts.DLMF.Chapter10.Section34

@[expose] public section

/-!
# DLMF §10.40: Asymptotic expansions of `I_ν`, `K_ν` for large argument (10.40.1–10.40.5, 10.40.10–10.40.14)

On the Riemann surface of `ln z` (`z = eʷ`, `ph z = ℑw`), `besselKN ν w = (2z/π)^{½}e^z K_ν(z)` is the normalized
`H^{(1)}_ν` of §10.17 at `iz` (`besselKL_norm_eq`), so the expansion of `K_ν` with its error bounds is that of `H^{(1)}_ν`
with `ph z` shifted by `½π`: the full sector `|ph z| ≤ 3π/2 − δ`. `I_ν` follows by 10.34.3 with `m = 0`
(`besselIL_eq_KN`).

* 10.40.11: the paths are `HankelPath (w + ½πi)`, i.e. `t` with `ℜt` nondecreasing. DLMF requires that "`|ℜt|` changes
  monotonically"; this must read `ℜt` (`docs/dlmf_errata.md`).
* 10.40.14 in the open sector `|ph z| < π`, as 10.17.18 (`G_p` has a cut at `ph z = ±π`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `(2z/π)^{½} e^z K_ν(z)`, `z = eʷ`. -/
noncomputable def besselKN (ν w : ℂ) : ℂ := hankNorm1L ν (w + π / 2 * I)

/-- `(π/(2z))^{½}e^{−z}`, `z = eʷ`. -/
noncomputable def besselKPre (w : ℂ) : ℂ := ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w)

/-- `(2πz)^{−½}e^{z}`, `z = eʷ`. -/
noncomputable def besselIPre (w : ℂ) : ℂ := ((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (cexp w)

theorem sqrt_mul_sqrt_pi : ((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = 1 := by
  have hπ := Real.pi_pos
  rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by field_simp, Real.sqrt_one, ofReal_one]

theorem sqrt_pi_div_two_div_pi : ((√(π / 2) : ℝ) : ℂ) / π = ((1 / √(2 * π) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h : √(π / 2) / π = 1 / √(2 * π) := by
    rw [div_eq_div_iff hπ.ne' (by positivity), ← Real.sqrt_mul (by positivity), show π / 2 * (2 * π) = π ^ 2 by ring,
      Real.sqrt_sq hπ.le, one_mul]
  exact_mod_cast h

theorem besselKL_eq_KN (ν w : ℂ) : besselKL ν w = besselKPre w * besselKN ν w := by
  rw [besselKN, ← besselKL_norm_eq, besselKPre]
  have e1 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have e2 : cexp (-cexp w) * cexp (cexp w) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-(besselKL ν w)) * sqrt_mul_sqrt_pi -
    (((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) * besselKL ν w) * e1 -
    (((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) * besselKL ν w * (cexp (-(w / 2)) * cexp (w / 2))) * e2

theorem cexp_add_half_shift (k : ℕ) (w : ℂ) : I ^ k * cexp (-(k : ℂ) * (w + π / 2 * I)) = cexp (-(k : ℂ) * w) := by
  rw [show -(k : ℂ) * (w + π / 2 * I) = -(k : ℂ) * w + k * (-(π / 2 * I)) by ring, Complex.exp_add,
    Complex.exp_natCast_mul, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I, mul_left_comm, ← mul_pow, mul_neg, I_mul_I,
    neg_neg, one_pow, mul_one]

theorem sum_shift_half (c : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    ∑ k ∈ Finset.range n, I ^ k * c k * cexp (-(k : ℂ) * (w + π / 2 * I)) =
      ∑ k ∈ Finset.range n, c k * cexp (-(k : ℂ) * w) :=
  Finset.sum_congr rfl fun k _ => by rw [← cexp_add_half_shift k w]; ring

theorem add_half_re_im (w : ℂ) : (w + π / 2 * I).re = w.re ∧ (w + π / 2 * I).im = w.im + π / 2 := by
  constructor <;> simp

/-! ### 10.40.2, 10.40.4 -/

/-- **DLMF 10.40.2**, normalized. -/
theorem besselKN_expansion (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re →
      ‖besselKN ν w - ∑ k ∈ Finset.range n, hankelA ν k * cexp (-(k : ℂ) * w)‖ ≤ C * Real.exp (-(n * w.re)) := by
  obtain ⟨C, R, h⟩ := hankelH1_expansion ν hδ hδ' n
  refine ⟨C, R, fun w hw hR => ?_⟩
  obtain ⟨e1, e2⟩ := add_half_re_im w
  obtain ⟨l, u⟩ := abs_le.1 hw
  have := h (w + π / 2 * I) (by rw [e2]; linarith) (by rw [e2]; linarith) (by rwa [e1])
  rwa [sum_shift_half, e1] at this

/-- **DLMF 10.40.2**: as `z → ∞` in `|ph z| ≤ 3π/2 − δ`, `K_ν(z) = (π/(2z))^{½}e^{−z}(∑_{k<n} a_k(ν)z^{−k} + O(z^{−n}))`. -/
theorem dlmf_10_40_2 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(n * w.re)) ∧
      besselKL ν w = besselKPre w * (∑ k ∈ Finset.range n, hankelA ν k * cexp (-(k : ℂ) * w) + ρ) := by
  obtain ⟨C, R, h⟩ := besselKN_expansion ν hδ hδ' n
  exact ⟨C, R, fun w hw hR => ⟨_, h w hw hR, by rw [besselKL_eq_KN, add_sub_cancel]⟩⟩

/-- `K_ν′(z)` on the surface: `e^{−w}∂_wK_ν(eʷ)`. -/
noncomputable def besselKDL (ν w : ℂ) : ℂ := cexp (-w) * deriv (besselKL ν) w

theorem besselKDL_eq (ν w : ℂ) : besselKDL ν w = -(besselKPre w * hankDNorm1L ν (w + π / 2 * I)) := by
  have hd : deriv (besselKL ν) w =
      π * I / 2 * cexp (ν * π * I / 2) * deriv (hankelH1L ν) (w + π / 2 * I) := by
    have e : besselKL ν = fun w => π * I / 2 * cexp (ν * π * I / 2) * hankelH1L ν (w + π / 2 * I) :=
      funext (besselKL_eq_hankel ν)
    rw [e, deriv_const_mul_field, deriv_comp_add_const]
  have h1 := hankD1L_eq_norm ν (w + π / 2 * I)
  rw [hankD1L] at h1
  have h2 : deriv (hankelH1L ν) (w + π / 2 * I) = cexp (w + π / 2 * I) * (cexp (-(w + π / 2 * I)) *
      deriv (hankelH1L ν) (w + π / 2 * I)) := by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have a1 : cexp (w + π / 2 * I) = I * cexp w := exp_add_half_pi_I w
  have a2 : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have a3 : cexp (ν * π * I / 2) * (cexp (-((w + π / 2 * I) / 2)) * cexp (I * hankelOmega ν (I * cexp w))) =
      -I * (cexp (-(w / 2)) * cexp (-cexp w)) := by
    have hmi : -I = cexp (-(π / 2 * I)) := by rw [Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
    rw [hmi, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hankelOmega]
    linear_combination (cexp w) * I_sq
  rw [besselKDL, hd, h2, h1, a1, besselKPre, ← sqrt_two_div_pi_mul]
  generalize hankDNorm1L ν (w + π / 2 * I) = X
  linear_combination (π * I / 2 * I * I * ((√(2 / π) : ℝ) : ℂ) * X * cexp (ν * π * I / 2) *
      (cexp (-((w + π / 2 * I) / 2)) * cexp (I * hankelOmega ν (I * cexp w)))) * a2 +
    (π * I / 2 * I * I * ((√(2 / π) : ℝ) : ℂ) * X) * a3 +
    (-(π / 2) * ((√(2 / π) : ℝ) : ℂ) * X * (cexp (-(w / 2)) * cexp (-cexp w)) * (I ^ 2 - 1)) * I_sq

/-- **DLMF 10.40.4**: as `z → ∞` in `|ph z| ≤ 3π/2 − δ`,
`K_ν′(z) = −(π/(2z))^{½}e^{−z}(∑_{k≤n} b_k(ν)z^{−k} + O(z^{−n−1}))`. -/
theorem dlmf_10_40_4 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-((n + 1 : ℕ) * w.re)) ∧
      besselKDL ν w = -(besselKPre w * (∑ k ∈ Finset.range (n + 1), hankelB ν k * cexp (-(k : ℂ) * w) + ρ)) := by
  obtain ⟨C, R, h⟩ := hankelH1_deriv_expansion ν hδ hδ' n
  refine ⟨C, R, fun w hw hR => ?_⟩
  obtain ⟨e1, e2⟩ := add_half_re_im w
  obtain ⟨l, u⟩ := abs_le.1 hw
  have := h (w + π / 2 * I) (by rw [e2]; linarith) (by rw [e2]; linarith) (by rwa [e1])
  rw [sum_shift_half, e1] at this
  exact ⟨_, this, by rw [besselKDL_eq, add_sub_cancel]⟩

/-! ### 10.40.5 -/

/-- 10.34.3 with `m = 0`: `I_ν` by the normalized `K_ν` on the neighbouring half sheets. -/
theorem besselIL_eq_KN (ν w : ℂ) :
    besselIL ν w = besselIPre w * besselKN ν (w - π * I) + I * cexp (ν * π * I) *
      (((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w)) * besselKN ν w ∧
    besselIL ν w = besselIPre w * besselKN ν (w + π * I) - I * cexp (-(ν * π * I)) *
      (((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w)) * besselKN ν w := by
  obtain ⟨h1, h2⟩ := dlmf_10_34_3 ν w 0
  have p1 : besselKPre (w - π * I) = ((√(π / 2) : ℝ) : ℂ) * (I * cexp (-(w / 2))) * cexp (cexp w) := by
    rw [besselKPre, Complex.exp_sub, exp_pi_mul_I, div_neg, div_one, neg_neg,
      show -((w - π * I) / 2) = π / 2 * I + -(w / 2) by ring, Complex.exp_add, exp_pi_div_two_mul_I]
  have p2 : besselKPre (w + π * I) = ((√(π / 2) : ℝ) : ℂ) * (-I * cexp (-(w / 2))) * cexp (cexp w) := by
    rw [besselKPre, Complex.exp_add, exp_pi_mul_I, mul_neg_one, neg_neg,
      show -((w + π * I) / 2) = -(π / 2 * I) + -(w / 2) by ring, Complex.exp_add, Complex.exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  have hI := I_sq
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.exp_zero, one_mul, zero_sub, zero_add] at h1 h2
  rw [show -1 * ν * π * I = -(ν * π * I) by ring] at h1
  rw [besselKL_eq_KN ν (w + π * I), besselKL_eq_KN ν w, p2] at h1
  rw [besselKL_eq_KN ν (w - π * I), besselKL_eq_KN ν w, p1] at h2
  rw [besselIPre, ← sqrt_pi_div_two_div_pi]
  constructor
  · rw [h2]; rw [besselKPre]; linear_combination (-(((√(π / 2) : ℝ) : ℂ) / π * cexp (-(w / 2)) * cexp (cexp w) *
      besselKN ν (w - π * I))) * hI
  · rw [h1]; rw [besselKPre]; linear_combination (-(((√(π / 2) : ℝ) : ℂ) / π * cexp (-(w / 2)) * cexp (cexp w) *
      besselKN ν (w + π * I))) * hI

theorem sum_shift_pi (c : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    ∑ k ∈ Finset.range n, c k * cexp (-(k : ℂ) * (w + π * I)) =
      ∑ k ∈ Finset.range n, (-1) ^ k * c k * cexp (-(k : ℂ) * w) ∧
    ∑ k ∈ Finset.range n, c k * cexp (-(k : ℂ) * (w - π * I)) =
      ∑ k ∈ Finset.range n, (-1) ^ k * c k * cexp (-(k : ℂ) * w) := by
  constructor <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [show -(k : ℂ) * (w + π * I) = -(k : ℂ) * w + k * (-(π * I)) by ring, Complex.exp_add, Complex.exp_natCast_mul,
      Complex.exp_neg, exp_pi_mul_I, inv_neg, inv_one]; ring
  · rw [show -(k : ℂ) * (w - π * I) = -(k : ℂ) * w + k * (π * I) by ring, Complex.exp_add, Complex.exp_natCast_mul,
      exp_pi_mul_I]; ring

/-- **DLMF 10.40.5**: as `z → ∞` in `−½π + δ ≤ ±ph z ≤ 3π/2 − δ`,
`I_ν(z) = e^z/(2πz)^{½} (∑(−1)^k a_k z^{−k} + O(z^{−n})) ± i e^{±νπi} e^{−z}/(2πz)^{½} (∑ a_k z^{−k} + O(z^{−n}))`
(upper signs, then lower). -/
theorem dlmf_10_40_5 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, R ≤ w.re →
      (-(π / 2) + δ ≤ w.im → w.im ≤ 3 * π / 2 - δ → ∃ ρ₁ ρ₂ : ℂ,
        ‖ρ₁‖ ≤ C * Real.exp (-(n * w.re)) ∧ ‖ρ₂‖ ≤ C * Real.exp (-(n * w.re)) ∧
        besselIL ν w =
          besselIPre w * (∑ k ∈ Finset.range n, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w) + ρ₁) +
          I * cexp (ν * π * I) * (((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w)) *
            (∑ k ∈ Finset.range n, hankelA ν k * cexp (-(k : ℂ) * w) + ρ₂)) ∧
      (-(π / 2) + δ ≤ -w.im → -w.im ≤ 3 * π / 2 - δ → ∃ ρ₁ ρ₂ : ℂ,
        ‖ρ₁‖ ≤ C * Real.exp (-(n * w.re)) ∧ ‖ρ₂‖ ≤ C * Real.exp (-(n * w.re)) ∧
        besselIL ν w =
          besselIPre w * (∑ k ∈ Finset.range n, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w) + ρ₁) -
          I * cexp (-(ν * π * I)) * (((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w)) *
            (∑ k ∈ Finset.range n, hankelA ν k * cexp (-(k : ℂ) * w) + ρ₂)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := besselKN_expansion ν hδ hδ' n
  refine ⟨C, R, fun w hR => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · have e1 : (w - π * I).re = w.re := by simp
    have e2 : (w - π * I).im = w.im - π := by simp
    have a := h (w - π * I) (by rw [e2, abs_le]; constructor <;> linarith) (by rwa [e1])
    have b := h w (by rw [abs_le]; constructor <;> linarith) hR
    rw [(sum_shift_pi _ _ _).2, e1] at a
    exact ⟨_, _, a, b, by rw [add_sub_cancel, add_sub_cancel]; exact (besselIL_eq_KN ν w).1⟩
  · have e1 : (w + π * I).re = w.re := by simp
    have e2 : (w + π * I).im = w.im + π := by simp
    have a := h (w + π * I) (by rw [e2, abs_le]; constructor <;> linarith) (by rwa [e1])
    have b := h w (by rw [abs_le]; constructor <;> linarith) hR
    rw [(sum_shift_pi _ _ _).1, e1] at a
    exact ⟨_, _, a, b, by rw [add_sub_cancel, add_sub_cancel]; exact (besselIL_eq_KN ν w).2⟩

/-! ### 10.40.1, 10.40.3 -/

/-- `(2πz)^{½}e^{−z}I_ν(z)`, `z = eʷ`. -/
noncomputable def besselIN (ν w : ℂ) : ℂ :=
  besselKN ν (w - π * I) + I * cexp (ν * π * I) * cexp (-(2 * cexp w)) * besselKN ν w

theorem besselIL_eq_IN (ν w : ℂ) : besselIL ν w = besselIPre w * besselIN ν w := by
  rw [(besselIL_eq_KN ν w).1, besselIN, besselIPre]
  have e : cexp (cexp w) * cexp (-(2 * cexp w)) = cexp (-cexp w) := by rw [← Complex.exp_add]; congr 1; ring
  linear_combination (-(I * cexp (ν * π * I) * (((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2))) * besselKN ν w)) * e

/-- **DLMF 10.40.1**, normalized. -/
theorem besselIN_expansion (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ π / 2 - δ → R ≤ w.re →
      ‖besselIN ν w - ∑ k ∈ Finset.range n, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w)‖ ≤
        C * Real.exp (-(n * w.re)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := besselKN_expansion ν hδ hδ' n
  obtain ⟨C₀, R₀, h₀⟩ := besselKN_expansion ν hδ hδ' 0
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  -- `e^{−2 sin δ x} ≤ x^{−n}` for large `x`
  have hev : ∀ᶠ x : ℝ in atTop, x ^ n * Real.exp (-(2 * Real.sin δ) * x) ≤ 1 := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.const_mul_atTop (show 0 < 2 * Real.sin δ by positivity))
    have h2 := this.const_mul (((2 * Real.sin δ) ^ n)⁻¹)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually (ge_mem_nhds one_pos)] with x hx
    refine le_trans (le_of_eq ?_) hx
    simp only [Function.comp, id]
    rw [mul_pow, neg_mul]
    field_simp
    ring
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨C + ‖cexp (ν * π * I)‖ * |C₀|, max (max R R₀) (max X 1), fun w hw hR => ?_⟩
  have hR1 : R ≤ w.re := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR2 : R₀ ≤ w.re := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR3 : X ≤ w.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  obtain ⟨l, u⟩ := abs_le.1 hw
  have e1 : (w - π * I).re = w.re := by simp
  have e2 : (w - π * I).im = w.im - π := by simp
  have a := h (w - π * I) (by rw [e2, abs_le]; constructor <;> linarith) (by rwa [e1])
  have b := h₀ w (by rw [abs_le]; constructor <;> linarith) hR2
  rw [(sum_shift_pi _ _ _).2, e1] at a
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at b
  have hx : X ≤ Real.exp w.re := hR3.trans (by linarith [Real.add_one_le_exp w.re])
  have hexp : ‖cexp (-(2 * cexp w))‖ ≤ Real.exp (-(n * w.re)) := by
    rw [norm_exp]
    have hre : (-(2 * cexp w)).re = -(2 * (Real.exp w.re * Real.cos w.im)) := by
      rw [neg_re, show (2 : ℂ) * cexp w = ((2 : ℝ) : ℂ) * cexp w by push_cast; rfl, re_ofReal_mul, exp_re]
    have h1 := hX _ hx
    have h2 : Real.exp (-(2 * (Real.exp w.re * Real.cos w.im))) ≤ Real.exp (-(2 * Real.sin δ) * Real.exp w.re) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (cos_ge_sin_of_abs_le hδ.le hw) (Real.exp_pos w.re).le
      linarith
    rw [hre]
    refine h2.trans ?_
    rw [← Real.exp_natCast_mul] at h1
    rw [Real.exp_neg (n * w.re)]
    rwa [← one_div, le_div_iff₀' (Real.exp_pos _)]
  calc ‖besselIN ν w - ∑ k ∈ Finset.range n, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w)‖
      = ‖(besselKN ν (w - π * I) - ∑ k ∈ Finset.range n, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w)) +
          I * cexp (ν * π * I) * cexp (-(2 * cexp w)) * besselKN ν w‖ := by rw [besselIN]; congr 1; ring
    _ ≤ C * Real.exp (-(n * w.re)) + ‖cexp (ν * π * I)‖ * Real.exp (-(n * w.re)) * |C₀| := by
        refine (norm_add_le _ _).trans (add_le_add a ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul]
        gcongr
        exact b.trans (le_abs_self _)
    _ = _ := by ring

/-- `|w.im| ≤ ½π`: principal values. -/
theorem besselIPre_eq {w : ℂ} (hw : |w.im| < π) : besselIPre w = cexp (cexp w) / (2 * π * cexp w) ^ (1 / 2 : ℂ) := by
  have hπ := Real.pi_pos
  obtain ⟨l, u⟩ := abs_lt.1 hw
  have e : (2 * π * cexp w : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * π) : ℝ) : ℂ) * cexp (w / 2) := by
    rw [show (2 * π * cexp w : ℂ) = ((2 * π : ℝ) : ℂ) * cexp w by push_cast; ring, ofReal_pos_mul_cpow (by positivity),
      Real.sqrt_eq_rpow, ofReal_cpow (by positivity), cpow_def_of_ne_zero (Complex.exp_ne_zero w),
      Complex.log_exp l u.le]
    push_cast; congr 2; ring
  rw [e, besselIPre, Complex.exp_neg]
  have := Complex.exp_ne_zero (w / 2)
  push_cast; field_simp

theorem besselKPre_eq {w : ℂ} (hw : |w.im| < π) :
    besselKPre w = (π / (2 * cexp w)) ^ (1 / 2 : ℂ) * cexp (-cexp w) := by
  have hπ := Real.pi_pos
  obtain ⟨l, u⟩ := abs_lt.1 hw
  rw [besselKPre, show (π / (2 * cexp w) : ℂ) = ((π / 2 : ℝ) : ℂ) * cexp (-w) by
      rw [Complex.exp_neg]; push_cast; field_simp, ofReal_pos_mul_cpow (by positivity), Real.sqrt_eq_rpow,
    ofReal_cpow (by positivity), cpow_def_of_ne_zero (Complex.exp_ne_zero (-w)),
    Complex.log_exp (by rw [neg_im]; linarith) (by rw [neg_im]; linarith)]
  push_cast; congr 3; ring

theorem log_facts {z : ℂ} (hz : z ≠ 0) (k : ℕ) : cexp (-(k : ℂ) * log z) = (z ^ k)⁻¹ ∧
    ∀ n : ℕ, Real.exp (-(n * (log z).re)) = (‖z‖ ^ n)⁻¹ := by
  constructor
  · rw [neg_mul, Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_log hz]
  · intro n
    rw [Real.exp_neg, Real.exp_natCast_mul, Complex.log_re, Real.exp_log (norm_pos_iff.2 hz)]

theorem sum_log {z : ℂ} (hz : z ≠ 0) (c : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n, c k * cexp (-(k : ℂ) * log z) = ∑ k ∈ Finset.range n, c k / z ^ k :=
  Finset.sum_congr rfl fun k _ => by rw [(log_facts hz k).1, div_eq_mul_inv]

/-- Transfer from the surface to the principal sheet: `|z| ≥ e^R`. -/
theorem log_re_ge {R : ℝ} {z : ℂ} (h : Real.exp R ≤ ‖z‖) : z ≠ 0 ∧ R ≤ (log z).re := by
  have h0 : 0 < ‖z‖ := (Real.exp_pos R).trans_le h
  exact ⟨norm_pos_iff.1 h0, by rw [Complex.log_re]; exact (Real.le_log_iff_exp_le h0).2 h⟩

/-- **DLMF 10.40.1**: as `z → ∞` in `|ph z| ≤ ½π − δ`, `I_ν(z) = e^z/(2πz)^{½} (∑_{k<n}(−1)^k a_k(ν)z^{−k} + O(z^{−n}))`. -/
theorem dlmf_10_40_1 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ n ∧
      besselI ν z = cexp z / (2 * π * z) ^ (1 / 2 : ℂ) *
        (∑ k ∈ Finset.range n, (-1) ^ k * hankelA ν k / z ^ k + ρ) := by
  obtain ⟨C, R, h⟩ := besselIN_expansion ν hδ hδ' n
  refine ⟨C, Real.exp R, fun z hz hR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge hR
  have a := h (log z) (by rwa [Complex.log_im]) hRe
  rw [sum_log hz0, (log_facts hz0 0).2 n, ← div_eq_mul_inv] at a
  refine ⟨_, a, ?_⟩
  rw [add_sub_cancel, ← besselIL_log ν hz0, besselIL_eq_IN,
    besselIPre_eq (by rw [Complex.log_im]; linarith [Real.pi_pos]), Complex.exp_log hz0]

/-- 10.40.2 on the principal sheet, `ph z ≠ π`. -/
theorem dlmf_10_40_2_principal (ν : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, arg z ≠ π → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ n ∧
      besselK ν z = (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z) * (∑ k ∈ Finset.range n, hankelA ν k / z ^ k + ρ) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := besselKN_expansion ν (show 0 < π / 2 by positivity) le_rfl n
  refine ⟨C, Real.exp R, fun z hz hR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge hR
  have a := h (log z) (by rw [Complex.log_im]; linarith [abs_arg_le_pi z]) hRe
  rw [sum_log hz0, (log_facts hz0 0).2 n, ← div_eq_mul_inv] at a
  refine ⟨_, a, ?_⟩
  rw [add_sub_cancel, ← besselKL_log ν hz0, besselKL_eq_KN, besselKPre_eq (by
    rw [Complex.log_im]; exact abs_lt.2 ⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) hz⟩), Complex.exp_log hz0]

/-- `(2πz)^{½}e^{−z}I_ν′(z) = N_{ν+1} + (ν/z)N_ν`. -/
theorem deriv_besselI_eq_IN (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = cexp z / (2 * π * z) ^ (1 / 2 : ℂ) *
      (ν * cexp (-log z) * besselIN ν (log z) + besselIN (ν + 1) (log z)) := by
  have hz0 := slitPlane_ne_zero hz
  have ha : |(log z).im| < π := by
    rw [Complex.log_im]
    exact abs_lt.2 ⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) (slitPlane_arg_ne_pi hz)⟩
  have h : ∀ μ, besselI μ z = cexp z / (2 * π * z) ^ (1 / 2 : ℂ) * besselIN μ (log z) := fun μ => by
    rw [← besselIL_log μ hz0, besselIL_eq_IN, besselIPre_eq ha, Complex.exp_log hz0]
  rw [besselI_deriv_add ν hz, h, h, Complex.exp_neg, Complex.exp_log hz0]
  ring

/-- `I_ν′` normalized. -/
theorem besselIN_deriv_expansion (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ π / 2 - δ → R ≤ w.re →
      ‖(ν * cexp (-w) * besselIN ν w + besselIN (ν + 1) w) -
        ∑ k ∈ Finset.range (n + 1), (-1) ^ k * hankelB ν k * cexp (-(k : ℂ) * w)‖ ≤
        C * Real.exp (-((n + 1 : ℕ) * w.re)) := by
  obtain ⟨C, R, h⟩ := besselIN_expansion ν hδ hδ' n
  obtain ⟨C', R', h'⟩ := besselIN_expansion (ν + 1) hδ hδ' (n + 1)
  refine ⟨‖ν‖ * C + C', max R R', fun w hw hR => ?_⟩
  have e : ∀ k : ℕ, cexp (-(k : ℂ) * w) = cexp (-w) ^ k := fun k => by rw [← Complex.exp_natCast_mul]; congr 1; ring
  have a := h w hw ((le_max_left _ _).trans hR)
  have b := h' w hw ((le_max_right _ _).trans hR)
  simp only [e] at a b ⊢
  have hII : (-1 : ℂ) = I * I := I_mul_I.symm
  rw [hII] at a b ⊢
  have hc := deriv_expansion_comb I ν (cexp (-w)) _ _ n a b
  have e2 : -(I * I) * ν * cexp (-w) * besselIN ν w = ν * cexp (-w) * besselIN ν w := by rw [I_mul_I]; ring
  rw [e2] at hc
  refine hc.trans (le_of_eq ?_)
  have hn : ‖cexp (-w)‖ = Real.exp (-w.re) := by rw [norm_exp, neg_re]
  have h3 : Real.exp (-w.re) * Real.exp (-(n * w.re)) = Real.exp (-((n + 1 : ℕ) * w.re)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [norm_I, one_mul, hn, ← h3]; ring

/-- **DLMF 10.40.3**: as `z → ∞` in `|ph z| ≤ ½π − δ`,
`I_ν′(z) = e^z/(2πz)^{½} (∑_{k≤n}(−1)^k b_k(ν)z^{−k} + O(z^{−n−1}))`. -/
theorem dlmf_10_40_3 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ (n + 1) ∧
      deriv (besselI ν) z = cexp z / (2 * π * z) ^ (1 / 2 : ℂ) *
        (∑ k ∈ Finset.range (n + 1), (-1) ^ k * hankelB ν k / z ^ k + ρ) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := besselIN_deriv_expansion ν hδ hδ' n
  refine ⟨C, Real.exp R, fun z hz hR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge hR
  have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨fun h => by
    rw [h, abs_of_pos hπ] at hz; linarith, hz0⟩
  have a := h (log z) (by rwa [Complex.log_im]) hRe
  rw [sum_log hz0, (log_facts hz0 0).2 (n + 1), ← div_eq_mul_inv] at a
  exact ⟨_, a, by rw [add_sub_cancel, deriv_besselI_eq_IN ν hs]⟩

/-! ### 10.40.10–10.40.12: error bounds -/

/-- **10.40.10**: `R_ℓ(ν, z)`. -/
noncomputable def besselKRem (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ :=
  besselKN ν w - ∑ k ∈ Finset.range ℓ, hankelA ν k * cexp (-(k : ℂ) * w)

theorem besselKRem_eq (ν : ℂ) (ℓ : ℕ) (w : ℂ) : besselKRem ν ℓ w = hankRem1 ν ℓ (w + π / 2 * I) := by
  rw [besselKRem, hankRem1, besselKN, hankS, sum_shift_half]

/-- **DLMF 10.40.10**: `K_ν(z) = (π/(2z))^{½}e^{−z}(∑_{k<ℓ} a_k(ν)z^{−k} + R_ℓ(ν, z))`. -/
theorem dlmf_10_40_10 (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    besselKL ν w = besselKPre w * (∑ k ∈ Finset.range ℓ, hankelA ν k * cexp (-(k : ℂ) * w) + besselKRem ν ℓ w) := by
  rw [besselKRem, add_sub_cancel, besselKL_eq_KN]

/-- **DLMF 10.40.11**: `|R_ℓ(ν, z)| ≤ 2|a_ℓ(ν)|𝒱_{z,∞}(t^{−ℓ}) exp(|ν² − ¼|𝒱_{z,∞}(t^{−1}))`, `ℓ ≥ 1`, along every admissible
path: `it = e^{γ(s)}`, `ℜt` nondecreasing, `t → ∞` inside `|ph t| < 3π/2`. -/
theorem dlmf_10_40_11 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ} (P : HankelPath (w + π / 2 * I)) :
    ‖besselKRem ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * olverVar P.γ ℓ * Real.exp (‖ν ^ 2 - 1 / 4‖ * olverVar P.γ 1) := by
  rw [besselKRem_eq]; exact dlmf_10_17_14 ν hℓ P

theorem norm_im_shift (w : ℂ) : ‖cexp (w + π / 2 * I)‖ = ‖cexp w‖ ∧ (cexp (w + π / 2 * I)).im = (cexp w).re := by
  rw [exp_add_half_pi_I]; exact ⟨by rw [norm_mul, norm_I, one_mul], I_mul_im _⟩

/-- **DLMF 10.40.12**: `𝒱_{z,∞}(t^{−m}) ≤ |z|^{−m}` for `|ph z| ≤ ½π`; `≤ χ(m)|z|^{−m}` for `½π ≤ |ph z| ≤ π`;
`≤ 2χ(m)|ℜz|^{−m}` for `π ≤ |ph z| < 3π/2`; in each case along one path for all `m ≥ 1`. -/
theorem dlmf_10_40_12 (w : ℂ) :
    (|w.im| ≤ π / 2 → ∃ P : HankelPath (w + π / 2 * I), ∀ m : ℕ, 1 ≤ m → olverVar P.γ m ≤ ‖cexp w‖ ^ (-(m : ℝ))) ∧
    (π / 2 ≤ |w.im| → |w.im| ≤ π → ∃ P : HankelPath (w + π / 2 * I), ∀ m : ℕ, 1 ≤ m →
      olverVar P.γ m ≤ olverChi m * ‖cexp w‖ ^ (-(m : ℝ))) ∧
    (π ≤ |w.im| → |w.im| < 3 * π / 2 → ∃ P : HankelPath (w + π / 2 * I), ∀ m : ℕ, 1 ≤ m →
      olverVar P.γ m ≤ 2 * olverChi m * |(cexp w).re| ^ (-(m : ℝ))) := by
  have hπ := Real.pi_pos
  obtain ⟨_, e⟩ := add_half_re_im w
  obtain ⟨n1, n2⟩ := norm_im_shift w
  rw [← n1, ← n2]
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨l, u⟩ := abs_le.1 h
    exact dlmf_10_17_15_row1 (by rw [e]; linarith) (by rw [e]; linarith)
  · refine dlmf_10_17_15_row2 ?_
    rw [e]
    rcases abs_cases w.im with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 h2
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  · refine dlmf_10_17_15_row3 ?_
    rw [e]
    rcases abs_cases w.im with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 h2
    · right; constructor <;> linarith
    · left; constructor <;> linarith

/-- §10.40(iii), last sentence: `I_ν(z)` with the exact remainders of 10.40.10 (10.34.3 with `m = 0`), upper signs, then
lower; the remainders are bounded by 10.40.11, 10.40.12. -/
theorem dlmf_10_40_iii_I (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    besselIL ν w =
      besselIPre w * (∑ k ∈ Finset.range ℓ, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w) + besselKRem ν ℓ (w - π * I)) +
      I * cexp (ν * π * I) * (((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w)) *
        (∑ k ∈ Finset.range ℓ, hankelA ν k * cexp (-(k : ℂ) * w) + besselKRem ν ℓ w) ∧
    besselIL ν w =
      besselIPre w * (∑ k ∈ Finset.range ℓ, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w) + besselKRem ν ℓ (w + π * I)) -
      I * cexp (-(ν * π * I)) * (((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w)) *
        (∑ k ∈ Finset.range ℓ, hankelA ν k * cexp (-(k : ℂ) * w) + besselKRem ν ℓ w) := by
  simp only [besselKRem]
  rw [(sum_shift_pi _ _ _).1, (sum_shift_pi _ _ _).2, add_sub_cancel, add_sub_cancel, add_sub_cancel]
  exact besselIL_eq_KN ν w

/-! ### 10.40.13, 10.40.14: exponentially improved expansions -/

/-- `R_{m,ℓ}(ν, z)`. -/
noncomputable def besselKRemRe (ν : ℂ) (m ℓ : ℕ) (w : ℂ) : ℂ := hankRemRe1 ν m ℓ (w + π / 2 * I)

/-- **DLMF 10.40.13**: `R_ℓ(ν, z) = (−1)^ℓ 2cos(νπ)(∑_{k<m} a_k(ν)z^{−k}G_{ℓ−k}(2z) + R_{m,ℓ}(ν, z))` (`ℓ` large). -/
theorem dlmf_10_40_13 (ν : ℂ) : ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → ∀ (m : ℕ) (w : ℂ),
    besselKRem ν ℓ w = (-1) ^ ℓ * (2 * cos (ν * π)) * (∑ k ∈ Finset.range m,
      hankelA ν k * cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (2 * cexp w) + besselKRemRe ν m ℓ w) := by
  obtain ⟨ℓ0, h⟩ := dlmf_10_17_17 ν
  refine ⟨ℓ0, fun ℓ hℓ m w => ?_⟩
  rw [besselKRem_eq, h ℓ hℓ m, besselKRemRe]
  have e : ∀ k : ℕ, I ^ k * hankelA ν k * cexp (-(k : ℂ) * (w + π / 2 * I)) *
      airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp (w + π / 2 * I)) =
      hankelA ν k * cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (2 * cexp w) := fun k => by
    rw [exp_add_half_pi_I, show -2 * I * (I * cexp w) = 2 * cexp w by linear_combination (-2 * cexp w) * I_sq,
      ← cexp_add_half_shift k w]
    ring
  simp only [e]

/-- **DLMF 10.40.14**: if `z → ∞` with `|ℓ − 2|z||` bounded and `m` fixed, `R_{m,ℓ}(ν, z) = O(e^{−2|z|}z^{−m})`,
`|ph z| < π`. -/
theorem dlmf_10_40_14 (ν : ℂ) (m : ℕ) (A : ℝ) : ∃ C R : ℝ, ∀ w : ℂ, |w.im| < π → R ≤ ‖cexp w‖ →
    ∀ ℓ : ℕ, |(ℓ : ℝ) - 2 * ‖cexp w‖| ≤ A →
      ‖besselKRemRe ν m ℓ w‖ ≤ C * Real.exp (-(2 * ‖cexp w‖)) / ‖cexp w‖ ^ m := by
  obtain ⟨C, R, h⟩ := dlmf_10_17_18 ν m A
  refine ⟨C, R, fun w hw hR ℓ hℓ => ?_⟩
  obtain ⟨_, e⟩ := add_half_re_im w
  obtain ⟨n1, _⟩ := norm_im_shift w
  obtain ⟨l, u⟩ := abs_lt.1 hw
  have := h (w + π / 2 * I) (by rw [e]; linarith) (by rw [e]; linarith) (by rwa [n1]) ℓ (by rwa [n1])
  rwa [n1] at this

end Azurite.DLMF
