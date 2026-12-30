/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransHom
public import Azurite.Texts.DLMF.Chapter10.Section19TransDerivMain

@[expose] public section

/-!
# 10.19.9 on the log surface: the sector `½π + δ ≤ ph ν ≤ 3π/2 − δ`

`ν = e^L` on the log surface, `ν^{1/3} = e^{L/3}`, and `ν + aν^{1/3} = e^{w}` with
`w = L + log(1 + ae^{−2L/3})` (`transW`). For `|ℑL| ≤ ½π` and `|ν|` large this is the principal
picture (`transW_principal`). For `ℑL ∈ [½π + δ, 3π/2 − δ]` put `L = L′ + πi`, `μ = e^{L′}`:
`w(L, a) = w(L′, ωa) + πi` (`ω = e^{−2πi/3}`), and 10.11.5 with 10.4.6 give
`H⁽¹⁾_ν(ν + aν^{1/3}) = −H⁽²⁾_μ(μ + ωaμ^{1/3})`; the `H⁽²⁾` expansion at `ωa` turns into the
`H⁽¹⁾` expansion at `a` by the rotation homogeneity of `P_k`, `Q_k` (`transH1L_upper`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- The log-surface argument of `ν + aν^{1/3}`, `ν = e^L`. -/
noncomputable def transW (L a : ℂ) : ℂ := L + log (1 + a * cexp (-(2 * L / 3)))

/-- The right side of 10.19.9 for `H⁽¹⁾` on the log surface (`ν = e^L`, `ν^{1/3} = e^{L/3}`). -/
noncomputable def transT1 (L a : ℂ) (n : ℕ) : ℂ :=
  ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / cexp (L / 3) *
      airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
      ∑ k ∈ Finset.range n, tlEval (transPq k) a / cexp (2 * k * L / 3) +
    ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / cexp L *
      airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
      ∑ k ∈ Finset.range n, tlEval (transQq k) a / cexp (2 * k * L / 3)

/-! ### The principal picture -/

theorem norm_cexp_div_three (L : ℂ) : ‖cexp (L / 3)‖ ^ 3 = ‖cexp L‖ := by
  rw [← norm_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring

theorem norm_cexp_neg_two_thirds (L : ℂ) : ‖cexp (-(2 * L / 3))‖ = ‖cexp (L / 3)‖⁻¹ ^ 2 := by
  rw [← norm_inv, ← norm_pow, ← Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring

theorem cexp_transW {L a : ℂ} (h : 1 + a * cexp (-(2 * L / 3)) ≠ 0) :
    cexp (transW L a) = cexp L + a * cexp (L / 3) := by
  rw [transW, Complex.exp_add, Complex.exp_log h, mul_add, mul_one, mul_left_comm,
    ← Complex.exp_add]
  congr 3; ring

/-- On `|ℑL| ≤ ½π` with `|ae^{−2L/3}| ≤ ½`: `e^{L/3} = ν^{1/3}` and `w = log(ν + aν^{1/3})`
(principal branches). -/
theorem transW_principal {L a : ℂ} (hL : |L.im| ≤ π / 2) (ha : ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 2) :
    cexp (L / 3) = (cexp L) ^ (1 / 3 : ℂ) ∧ transW L a = log (transX (cexp L) a) := by
  have hL1 : -π < L.im := by linarith [neg_abs_le L.im, Real.pi_pos]
  have hL2 : L.im ≤ π := by linarith [le_abs_self L.im, Real.pi_pos]
  have hcbrt : (cexp L) ^ (1 / 3 : ℂ) = cexp (L / 3) := by
    rw [cpow_def_of_ne_zero (Complex.exp_ne_zero L), Complex.log_exp hL1 hL2]; congr 1; ring
  refine ⟨hcbrt.symm, ?_⟩
  set u := a * cexp (-(2 * L / 3))
  have hre : 0 < (1 + u).re := by
    have := Complex.abs_re_le_norm u
    rw [add_re, one_re]; linarith [neg_abs_le u.re]
  have h1u : 1 + u ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have harg : |arg (1 + u)| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [transX, hcbrt, ← cexp_transW h1u, Complex.log_exp]
  · rw [transW, add_im, log_im]
    have h := neg_abs_le (arg (1 + u)); have h' := neg_abs_le L.im
    simp only [u] at h harg; linarith
  · rw [transW, add_im, log_im]
    have h := le_abs_self (arg (1 + u)); have h' := le_abs_self L.im
    simp only [u] at h harg; linarith

/-! ### Across `ph ν = π` -/

theorem transW_add_pi (L a : ℂ) :
    transW (L + π * I) a = transW L (cexp (-(2 * π * I / 3)) * a) + π * I := by
  rw [transW, transW, show cexp (-(2 * (L + π * I) / 3)) = cexp (-(2 * π * I / 3)) *
    cexp (-(2 * L / 3)) by rw [← Complex.exp_add]; congr 1; ring]
  ring_nf

/-- `H⁽¹⁾_ν(e^{w + πi}) = −H⁽²⁾_μ(e^w)` for `ν = −μ` (10.11.5, 10.4.6). -/
theorem hankelH1L_neg_shift (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1L (-μ) (log z + π * I) = -hankelH2 μ z := by
  rw [(dlmf_10_11_5 (-μ) (log z)).1, hankelH2L_log _ hz, dlmf_10_4_6_H2 μ z, ← mul_assoc,
    ← Complex.exp_add]
  ring_nf
  simp

theorem cexp_pi_div_three_cube : cexp (π * I / 3) ^ 3 = -1 := by
  rw [← Complex.exp_natCast_mul]; push_cast; rw [show 3 * (π * I / 3) = π * I by ring, exp_pi_mul_I]

theorem cexp_neg_two_pi_div_three : cexp (-(2 * π * I / 3)) = -cexp (π * I / 3) := by
  rw [show -(2 * π * I / 3) = π * I / 3 - π * I by ring, Complex.exp_sub, exp_pi_mul_I]; ring

theorem cexp_neg_pi_div_three : cexp (-(π * I / 3)) = -cexp (π * I / 3) ^ 2 := by
  rw [show -(π * I / 3) = ((2 : ℕ) : ℂ) * (π * I / 3) - π * I by push_cast; ring, Complex.exp_sub,
    Complex.exp_natCast_mul, exp_pi_mul_I]; ring

/-- **10.19.9 (`H⁽¹⁾`) for `½π + δ ≤ ph ν ≤ 3π/2 − δ`** on the log surface. -/
theorem transH1L_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, π / 2 + δ ≤ L.im → L.im ≤ 3 * π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankelH1L (cexp L) (transW L a) - transT1 L a n‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  set u := cexp (π * I / 3)
  set ω := cexp (-(2 * π * I / 3))
  have hu3 : u ^ 3 = -1 := cexp_pi_div_three_cube
  have hωu : ω = -u := cexp_neg_two_pi_div_three
  have hω3 : ω ^ 3 = 1 := by rw [hωu]; linear_combination -hu3
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hωn : ‖ω‖ = 1 := by
    show ‖cexp _‖ = 1
    rw [show -(2 * π * I / 3) = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨C, R₀, h⟩ := dlmf_10_19_9_H2_sector hδ0 hδ (ω * a) n
  set m0 := max 1 (2 * ‖a‖)
  refine ⟨C, max R₀ (m0 ^ 3), fun L h1 h2 hR => ?_⟩
  set L' := L - π * I
  have hIm : L'.im = L.im - π := by simp [L']
  set μ := cexp L'
  have hν : cexp L = -μ := by
    rw [show L = L' + π * I by simp [L'], Complex.exp_add, exp_pi_mul_I]; ring
  have hlog : log μ = L' := Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have harg : |arg μ| ≤ π / 2 - δ := by
    rw [← log_im, hlog, hIm, abs_le]; constructor <;> linarith
  have hnorm : ‖μ‖ = ‖cexp L‖ := by rw [hν, norm_neg]
  have e := h μ harg (by rw [hnorm]; exact (le_max_left _ _).trans hR)
  change ‖hankelH2 μ (transX μ (ω * a)) - _‖ ≤ _ at e
  -- size of `ωa e^{−2L′/3}`
  set m := ‖cexp (L' / 3)‖
  have hm3 : m ^ 3 = ‖μ‖ := norm_cexp_div_three L'
  have hm0 : 0 < m := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hmm : m0 ≤ m := by
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc hm0.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [hm3, hnorm] at this; linarith [(le_max_right _ _).trans hR]
  have hsize : ‖ω * a * cexp (-(2 * L' / 3))‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_mul, hωn, one_mul, norm_cexp_neg_two_thirds]
    have hm1 : 1 ≤ m := (le_max_left _ _).trans hmm
    have hma : 2 * ‖a‖ ≤ m := (le_max_right _ _).trans hmm
    have hi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    have hi2 : m⁻¹ ^ 2 ≤ m⁻¹ := pow_le_of_le_one (inv_nonneg.2 hm0.le) hi two_ne_zero
    have : ‖a‖ * m⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hm0]; linarith
    nlinarith [norm_nonneg a]
  obtain ⟨hcb, hw⟩ := transW_principal (L := L') (a := ω * a)
    (by rw [hIm, abs_le]; constructor <;> linarith) hsize
  have hz : transX μ (ω * a) ≠ 0 := by
    have h1u : 1 + ω * a * cexp (-(2 * L' / 3)) ≠ 0 := fun h0 => by
      have : ‖ω * a * cexp (-(2 * L' / 3))‖ = 1 := by
        rw [show ω * a * cexp (-(2 * L' / 3)) = -1 by linear_combination h0, norm_neg, norm_one]
      linarith
    rw [transX, ← hcb, ← cexp_transW h1u]; exact Complex.exp_ne_zero _
  have hW : transW L a = transW L' (ω * a) + π * I := by
    rw [← transW_add_pi, show L' + π * I = L by simp [L']]
  have hbr : hankelH1L (cexp L) (transW L a) = -hankelH2 μ (transX μ (ω * a)) := by
    rw [hW, hw, hν, hankelH1L_neg_shift μ hz]
  -- the expansion
  have hpow : ∀ k : ℕ, μ ^ (2 * k / 3 : ℂ) = cexp (2 * k * L / 3) * ω ^ k := fun k => by
    rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog, ← Complex.exp_natCast_mul,
      ← Complex.exp_add]
    congr 1; simp only [L']; ring
  have hcb' : μ ^ (1 / 3 : ℂ) = cexp (L / 3) * -u ^ 2 := by
    rw [← hcb, ← cexp_neg_pi_div_three, ← Complex.exp_add]; congr 1; simp only [L']; ring
  have hSP : ∑ k ∈ Finset.range n, tlEval (transPq k) (ω * a) / μ ^ (2 * k / 3 : ℂ) =
      ∑ k ∈ Finset.range n, tlEval (transPq k) a / cexp (2 * k * L / 3) :=
    Finset.sum_congr rfl fun k _ => by
      rw [hpow, tlEval_transPq_rot hω3]; field_simp
  have hSQ : ∑ k ∈ Finset.range n, tlEval (transQq k) (ω * a) / μ ^ (2 * k / 3 : ℂ) =
      ω ^ 2 * ∑ k ∈ Finset.range n, tlEval (transQq k) a / cexp (2 * k * L / 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hpow, tlEval_transQq_rot hω3]; field_simp; ring
  have hX : cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * (ω * a) =
      cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a := by
    rw [cexp_neg_pi_div_three, hωu]; ring
  rw [hSP, hSQ, hX, hcb'] at e
  rw [hbr, ← hnorm]
  refine le_of_eq_of_le ?_ e
  rw [← norm_neg]
  congr 1
  unfold transT1
  set A := airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  set D := airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  set SP := ∑ k ∈ Finset.range n, tlEval (transPq k) a / cexp (2 * k * L / 3)
  set SQ := ∑ k ∈ Finset.range n, tlEval (transQq k) a / cexp (2 * k * L / 3)
  set E3 := cexp (L / 3)
  rw [cexp_neg_pi_div_three, hωu, hν]
  have hE : μ ≠ 0 := Complex.exp_ne_zero _
  have hE3 : E3 ≠ 0 := Complex.exp_ne_zero _
  field_simp
  linear_combination (-(u * (μ * ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * A * SP)) -
    u ^ 3 * (E3 * ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * D * SQ)) * hu3

/-- **10.19.9 (`H⁽¹⁾`) for `|ph ν| ≤ ½π − δ`** on the log surface. -/
theorem transH1L_principal {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, |L.im| ≤ π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankelH1L (cexp L) (transW L a) - transT1 L a n‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  obtain ⟨C, R₀, h⟩ := dlmf_10_19_9_H1_sector hδ0 hδ a n
  set m0 := max 1 (2 * ‖a‖)
  refine ⟨C, max R₀ (m0 ^ 3), fun L hL hR => ?_⟩
  set ν := cexp L
  have hL1 : -π < L.im := by linarith [neg_abs_le L.im, Real.pi_pos]
  have hL2 : L.im ≤ π := by linarith [le_abs_self L.im, Real.pi_pos]
  have hlog : log ν = L := Complex.log_exp hL1 hL2
  have harg : |arg ν| ≤ π / 2 - δ := by rw [← log_im, hlog]; exact hL
  have e := h ν harg ((le_max_left _ _).trans hR)
  change ‖hankelH1 ν (transX ν a) - _‖ ≤ _ at e
  set m := ‖cexp (L / 3)‖
  have hm3 : m ^ 3 = ‖ν‖ := norm_cexp_div_three L
  have hm0 : 0 < m := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hmm : m0 ≤ m := by
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc hm0.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [hm3] at this; linarith [(le_max_right _ _).trans hR]
  have hsize : ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_cexp_neg_two_thirds]
    have hm1 : 1 ≤ m := (le_max_left _ _).trans hmm
    have hma : 2 * ‖a‖ ≤ m := (le_max_right _ _).trans hmm
    have hi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    have hi2 : m⁻¹ ^ 2 ≤ m⁻¹ := pow_le_of_le_one (inv_nonneg.2 hm0.le) hi two_ne_zero
    have : ‖a‖ * m⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hm0]; linarith
    nlinarith [norm_nonneg a]
  obtain ⟨hcb, hw⟩ := transW_principal (by linarith [abs_nonneg L.im]) hsize
  have hz : transX ν a ≠ 0 := by
    have h1u : 1 + a * cexp (-(2 * L / 3)) ≠ 0 := fun h0 => by
      have : ‖a * cexp (-(2 * L / 3))‖ = 1 := by
        rw [show a * cexp (-(2 * L / 3)) = -1 by linear_combination h0, norm_neg, norm_one]
      linarith
    rw [transX, ← hcb, ← cexp_transW h1u]; exact Complex.exp_ne_zero _
  have hpow : ∀ k : ℕ, ν ^ (2 * k / 3 : ℂ) = cexp (2 * k * L / 3) := fun k => by
    rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog]; congr 1; ring
  rw [hw, hankelH1L_log _ hz]
  refine le_of_eq_of_le ?_ e
  congr 2
  unfold transT1
  simp_rw [hpow]
  rw [show ν ^ (1 / 3 : ℂ) = cexp (L / 3) from hcb.symm]

end Azurite.DLMF
