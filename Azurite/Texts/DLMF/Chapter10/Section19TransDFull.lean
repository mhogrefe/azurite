/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransFull
public import Azurite.Texts.DLMF.Chapter10.Section17Derivs

@[expose] public section

/-!
# 10.19.13 on the log surface

The derivative on the log surface is `hankD1L ν w = e^{−w} ∂_w H⁽¹⁾_ν(e^w)`
(`= νe^{−w}H⁽¹⁾_ν − H⁽¹⁾_{ν+1}`, `hankD1L_eq`). As for 10.19.9: the principal sector from
`dlmf_10_19_13_H1_sector` (`transD1L_principal`), the upper sector from `dlmf_10_19_13_H2_sector`
by `H⁽¹⁾′_{−μ}(e^{w + πi}) = H⁽²⁾′_μ(e^w)` (`hankD1L_shift`) and the homogeneity of `R_k`, `S_k`
(`transD1L_upper`).
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- The right side of 10.19.13 for `H⁽¹⁾′` on the log surface. -/
noncomputable def transTD1 (L a : ℂ) (n : ℕ) : ℂ :=
  -(((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / cexp (2 * L / 3) *
      airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
      ∑ k ∈ Finset.range n, tlEval (transRq k) a / cexp (2 * k * L / 3)) +
    ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / cexp (4 * L / 3) *
      airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
      ∑ k ∈ Finset.range n, tlEval (transSq k) a / cexp (2 * k * L / 3)

/-! ### Identities on the log surface -/

theorem hankD1L_eq (ν w : ℂ) :
    hankD1L ν w = ν * cexp (-w) * hankelH1L ν w - hankelH1L (ν + 1) w := by
  have h : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add]; simp
  rw [hankD1L, hankelH1L_deriv]
  linear_combination (-hankelH1L (ν + 1) w) * h

theorem hankD2L_eq (ν w : ℂ) :
    hankD2L ν w = ν * cexp (-w) * hankelH2L ν w - hankelH2L (ν + 1) w := by
  have h : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add]; simp
  rw [hankD2L, hankelH2L_deriv]
  linear_combination (-hankelH2L (ν + 1) w) * h

/-- `H⁽¹⁾′_{−μ}(e^{log z + πi}) = H⁽²⁾′_μ(z)`. -/
theorem hankD1L_shift (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankD1L (-μ) (log z + π * I) = deriv (hankelH2 μ) z := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := hankelH1L_neg_shift μ hz0
  have h2 := hankelH1L_neg_shift (μ - 1) hz0
  rw [neg_sub] at h2
  have hd := (dlmf_10_6_2 1 (-I) μ hz).1
  simp only [← hankelH2_eq_cyl] at hd
  have he : cexp (-(log z + π * I)) = -z⁻¹ := by
    rw [neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_log hz0, Complex.exp_neg,
      exp_pi_mul_I]; ring
  rw [hankD1L_eq, he, h1, show -μ + 1 = 1 - μ by ring, h2, hd]
  field_simp
  ring

/-- `H⁽¹⁾′_ν` at `log z` is the principal derivative. -/
theorem hankD1L_log (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankD1L ν (log z) = deriv (hankelH1 ν) z := (deriv_hankelH1_eq hz).symm

theorem trans_exp_mem_slitPlane {w : ℂ} (h1 : -π < w.im) (h2 : w.im < π) : cexp w ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg]
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [← log_im, Complex.log_exp h1 h2.le]; exact h2.ne

/-- `|ℑ w(L)| < π` in the principal picture. -/
theorem transW_im_lt {L a : ℂ} (hL : |L.im| ≤ π / 2) (ha : ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 2) :
    -π < (transW L a).im ∧ (transW L a).im < π := by
  set u := a * cexp (-(2 * L / 3))
  have hre : 0 < (1 + u).re := by
    have := Complex.abs_re_le_norm u
    rw [add_re, one_re]; linarith [neg_abs_le u.re]
  have harg : |arg (1 + u)| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [transW, add_im, log_im]
  have h := abs_le.1 harg.le; have h' := abs_le.1 hL
  simp only [u] at h harg
  constructor <;> linarith [abs_lt.1 harg]

/-! ### The principal sector -/

theorem size_of_norm_large {a L : ℂ} {m0 : ℝ} (hm0 : m0 = max 1 (2 * ‖a‖))
    (hR : m0 ^ 3 ≤ ‖cexp L‖) : ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 2 := by
  set m := ‖cexp (L / 3)‖
  have hm3 : m ^ 3 = ‖cexp L‖ := norm_cexp_div_three L
  have hpos : 0 < m := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hmm : m0 ≤ m := by
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc hpos.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  rw [norm_mul, norm_cexp_neg_two_thirds]
  have hm1 : 1 ≤ m := by rw [hm0] at hmm; exact (le_max_left _ _).trans hmm
  have hma : 2 * ‖a‖ ≤ m := by rw [hm0] at hmm; exact (le_max_right _ _).trans hmm
  have hi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hi2 : m⁻¹ ^ 2 ≤ m⁻¹ := pow_le_of_le_one (inv_nonneg.2 hpos.le) hi two_ne_zero
  have : ‖a‖ * m⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  nlinarith [norm_nonneg a]

theorem cpow_eq_cexp_mul {L : ℂ} (hL1 : -π < L.im) (hL2 : L.im ≤ π) (s : ℂ) :
    (cexp L) ^ s = cexp (L * s) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero L), Complex.log_exp hL1 hL2]

/-- **10.19.13 (`H⁽¹⁾′`) for `|ph ν| ≤ ½π − δ`** on the log surface. -/
theorem transD1L_principal {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, |L.im| ≤ π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankD1L (cexp L) (transW L a) - transTD1 L a n‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  obtain ⟨C, R₀, h⟩ := dlmf_10_19_13_H1_sector hδ0 hδ a n
  set m0 := max 1 (2 * ‖a‖)
  refine ⟨C, max R₀ (m0 ^ 3), fun L hL hR => ?_⟩
  set ν := cexp L
  have hL1 : -π < L.im := by linarith [neg_abs_le L.im, Real.pi_pos]
  have hL2 : L.im ≤ π := by linarith [le_abs_self L.im, Real.pi_pos]
  have hlog : log ν = L := Complex.log_exp hL1 hL2
  have harg : |arg ν| ≤ π / 2 - δ := by rw [← log_im, hlog]; exact hL
  have e := h ν harg ((le_max_left _ _).trans hR)
  have hsize := size_of_norm_large rfl ((le_max_right _ _).trans hR)
  have hL' : |L.im| ≤ π / 2 := by linarith
  obtain ⟨hcb, hw⟩ := transW_principal hL' hsize
  obtain ⟨hi1, hi2⟩ := transW_im_lt hL' hsize
  have h1u : 1 + a * cexp (-(2 * L / 3)) ≠ 0 := fun h0 => by
    have : ‖a * cexp (-(2 * L / 3))‖ = 1 := by
      rw [show a * cexp (-(2 * L / 3)) = -1 by linear_combination h0, norm_neg, norm_one]
    linarith
  have hzeq : cexp (transW L a) = transX ν a := by rw [cexp_transW h1u, transX, ← hcb]
  have hzs : transX ν a ∈ slitPlane := hzeq ▸ trans_exp_mem_slitPlane hi1 hi2
  rw [hw, hankD1L_log _ hzs]
  refine le_of_eq_of_le ?_ e
  congr 2
  unfold transTD1
  simp only [ν, cpow_eq_cexp_mul hL1 hL2]
  ring_nf

/-! ### The upper sector -/

/-- **10.19.13 (`H⁽¹⁾′`) for `½π + δ ≤ ph ν ≤ 3π/2 − δ`** on the log surface. -/
theorem transD1L_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, π / 2 + δ ≤ L.im → L.im ≤ 3 * π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankD1L (cexp L) (transW L a) - transTD1 L a n‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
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
  obtain ⟨C, R₀, h⟩ := dlmf_10_19_13_H2_sector hδ0 hδ (ω * a) n
  set m0 := max 1 (2 * ‖a‖)
  refine ⟨C, max R₀ (m0 ^ 3), fun L h1 h2 hR => ?_⟩
  set L' := L - π * I
  have hIm : L'.im = L.im - π := by simp [L']
  set μ := cexp L'
  have hν : cexp L = -μ := by
    rw [show L = L' + π * I by simp [L'], Complex.exp_add, exp_pi_mul_I]; ring
  have hL1 : -π < L'.im := by rw [hIm]; linarith [Real.pi_pos]
  have hL2 : L'.im ≤ π := by rw [hIm]; linarith [Real.pi_pos]
  have hlog : log μ = L' := Complex.log_exp hL1 hL2
  have harg : |arg μ| ≤ π / 2 - δ := by
    rw [← log_im, hlog, hIm, abs_le]; constructor <;> linarith
  have hnorm : ‖μ‖ = ‖cexp L‖ := by rw [hν, norm_neg]
  have e := h μ harg (by rw [hnorm]; exact (le_max_left _ _).trans hR)
  change ‖deriv (hankelH2 μ) (transX μ (ω * a)) - _‖ ≤ _ at e
  have hsize0 := size_of_norm_large (a := a) rfl (L := L') (by rw [hnorm]; exact (le_max_right _ _).trans hR)
  have hsize : ‖ω * a * cexp (-(2 * L' / 3))‖ ≤ 1 / 2 := by
    rw [mul_assoc, norm_mul, hωn, one_mul]; exact hsize0
  have hL'h : |L'.im| ≤ π / 2 := by rw [hIm, abs_le]; constructor <;> linarith
  obtain ⟨hcb, hw⟩ := transW_principal hL'h hsize
  obtain ⟨hi1, hi2⟩ := transW_im_lt hL'h hsize
  have h1u : 1 + ω * a * cexp (-(2 * L' / 3)) ≠ 0 := fun h0 => by
    have : ‖ω * a * cexp (-(2 * L' / 3))‖ = 1 := by
      rw [show ω * a * cexp (-(2 * L' / 3)) = -1 by linear_combination h0, norm_neg, norm_one]
    linarith
  have hzeq : cexp (transW L' (ω * a)) = transX μ (ω * a) := by
    rw [cexp_transW h1u, transX, ← hcb]
  have hzs : transX μ (ω * a) ∈ slitPlane := hzeq ▸ trans_exp_mem_slitPlane hi1 hi2
  have hW : transW L a = transW L' (ω * a) + π * I := by
    rw [← transW_add_pi, show L' + π * I = L by simp [L']]
  have hbr : hankD1L (cexp L) (transW L a) = deriv (hankelH2 μ) (transX μ (ω * a)) := by
    rw [hW, hw, hν, hankD1L_shift μ hzs]
  -- powers of `μ`
  have hshift : ∀ s : ℂ, μ ^ s = cexp (L * s) * cexp (-(π * I * s)) := fun s => by
    rw [cpow_eq_cexp_mul hL1 hL2, ← Complex.exp_add]; congr 1; simp only [L']; ring
  have hpow : ∀ k : ℕ, μ ^ (2 * k / 3 : ℂ) = cexp (2 * k * L / 3) * ω ^ k := fun k => by
    rw [hshift, ← Complex.exp_natCast_mul]; congr 2 <;> ring
  have hp2 : μ ^ (2 / 3 : ℂ) = cexp (2 * L / 3) * ω := by
    rw [hshift]; congr 2 <;> ring
  have hp4 : μ ^ (4 / 3 : ℂ) = cexp (4 * L / 3) * ω ^ 2 := by
    rw [hshift, ← Complex.exp_natCast_mul]; congr 2 <;> push_cast <;> ring
  have hSR : ∑ k ∈ Finset.range n, tlEval (transRq k) (ω * a) / μ ^ (2 * k / 3 : ℂ) =
      ∑ k ∈ Finset.range n, tlEval (transRq k) a / cexp (2 * k * L / 3) :=
    Finset.sum_congr rfl fun k _ => by rw [hpow, tlEval_transRq_rot hω3]; field_simp
  have hSS : ∑ k ∈ Finset.range n, tlEval (transSq k) (ω * a) / μ ^ (2 * k / 3 : ℂ) =
      ∑ k ∈ Finset.range n, tlEval (transSq k) a / cexp (2 * k * L / 3) :=
    Finset.sum_congr rfl fun k _ => by rw [hpow, tlEval_transSq_rot hω3]; field_simp
  have hX : cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * (ω * a) =
      cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a := by
    rw [cexp_neg_pi_div_three, hωu]; ring
  rw [hSR, hSS, hX, hp2, hp4] at e
  rw [hbr, ← hnorm]
  refine le_of_eq_of_le ?_ e
  congr 2
  unfold transTD1
  set A := airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  set D := airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  set SR := ∑ k ∈ Finset.range n, tlEval (transRq k) a / cexp (2 * k * L / 3)
  set SS := ∑ k ∈ Finset.range n, tlEval (transSq k) a / cexp (2 * k * L / 3)
  set E2 := cexp (2 * L / 3)
  set E4 := cexp (4 * L / 3)
  rw [cexp_neg_pi_div_three, hωu]
  have hE2 : E2 ≠ 0 := Complex.exp_ne_zero _
  have hE4 : E4 ≠ 0 := Complex.exp_ne_zero _
  field_simp
  linear_combination (-(E2 * ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * A * SS)) * cexp_pi_div_three_cube

/-! ### The band -/

theorem abs_sub_quarter_sinh_le (t : ℝ) : |t| - Real.sinh |t| / 4 ≤ 2 := by
  have h := sinh_ge_cubic (abs_nonneg t)
  nlinarith [abs_nonneg t, sq_nonneg (|t| - 2), mul_nonneg (abs_nonneg t) (sq_nonneg (|t| - 2))]

/-- `|H⁽¹⁾_ν(z)| ≤ I₁/π · e^{(π/2 + 2)|ν|}` when `|ν| ≥ 1` and `ℑz ≥ |ν|/4`. -/
theorem norm_hankelH1_band_le' {ν z : ℂ} (hr : 1 ≤ ‖ν‖) (hz : ‖ν‖ / 4 ≤ z.im) :
    ‖hankelH1 ν z‖ ≤ (∫ t : ℝ, Real.exp (1 * |t| - 1 / 4 * Real.sinh |t|)) / π *
      Real.exp ((π / 2 + 2) * ‖ν‖) := by
  set r := ‖ν‖
  have hzim : 0 < z.im := by linarith
  have hI0 := integrable_exp_abs_sub_sinh_abs 1 (by norm_num : (0 : ℝ) < 1 / 4)
  rw [dlmf_10_9_10 ν hzim, norm_mul, norm_div, Complex.norm_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
  have hpt : ∀ t : ℝ, ‖cexp (I * z * Real.cosh t - ν * t)‖ ≤
      Real.exp (2 * r) * Real.exp (1 * |t| - 1 / 4 * Real.sinh |t|) := fun t => by
    refine (norm_cexp_hankel_le z ν hz (by positivity) t).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : |ν.re| ≤ r := Complex.abs_re_le_norm ν
    have h2 := abs_sub_quarter_sinh_le t
    have h3 : 0 ≤ Real.sinh |t| := Real.sinh_nonneg_iff.2 (abs_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg t), abs_nonneg t,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ r - 1 by linarith)]
  have hint := norm_integral_le_of_norm_le (hI0.const_mul (Real.exp (2 * r)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at hint
  have hre : (-(ν * π * I / 2)).re ≤ π / 2 * r := by
    have : (-(ν * π * I / 2)).re = π / 2 * ν.im := by simp; ring
    rw [this]; gcongr; exact (le_abs_self _).trans (Complex.abs_im_le_norm ν)
  calc Real.exp (-(ν * π * I / 2)).re / π * ‖∫ t : ℝ, cexp (I * z * Real.cosh t - ν * t)‖
      ≤ Real.exp (π / 2 * r) / π * (Real.exp (2 * r) *
          ∫ t : ℝ, Real.exp (1 * |t| - 1 / 4 * Real.sinh |t|)) := by
        gcongr
    _ = _ := by rw [show (π / 2 + 2) * r = π / 2 * r + 2 * r by ring, Real.exp_add]; ring

/-- `T′(L)` is bounded on `ℜL ≥ 0`. -/
theorem norm_transTD1_le (a : ℂ) (n : ℕ) :
    ∃ T₀ : ℝ, ∀ L : ℂ, 0 ≤ L.re → ‖transTD1 L a n‖ ≤ T₀ := by
  set c₁ := ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3)
  set c₂ := ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3))
  set A := airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  set D := airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  refine ⟨‖c₁‖ * ‖D‖ * ∑ k ∈ Finset.range n, ‖tlEval (transRq k) a‖ +
    ‖c₂‖ * ‖A‖ * ∑ k ∈ Finset.range n, ‖tlEval (transSq k) a‖, fun L hL => ?_⟩
  have hS : ∀ q : ℕ → QPoly, ‖∑ k ∈ Finset.range n, tlEval (q k) a / cexp (2 * k * L / 3)‖ ≤
      ∑ k ∈ Finset.range n, ‖tlEval (q k) a‖ := fun q =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_div_cexp_le _ _ (by
      rw [show (2 * (k : ℂ) * L / 3) = ((2 * k / 3 : ℝ) : ℂ) * L by push_cast; ring,
        re_ofReal_mul]; positivity))
  have hre : ∀ c : ℝ, 0 ≤ c → 0 ≤ ((c : ℂ) * L / 3).re := fun c hc => by
    rw [show (c : ℂ) * L / 3 = ((c / 3 : ℝ) : ℂ) * L by push_cast; ring, re_ofReal_mul]
    positivity
  unfold transTD1
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_mul, norm_mul]
    gcongr
    · exact norm_div_cexp_le _ _ (by exact_mod_cast hre 2 (by norm_num))
    · exact hS _
  · rw [norm_mul, norm_mul]
    gcongr
    · exact norm_div_cexp_le _ _ (by exact_mod_cast hre 4 (by norm_num))
    · exact hS _

/-- **10.19.13 (`H⁽¹⁾′`) in the band `3π/8 ≤ ph ν ≤ 5π/8`** (Phragmén–Lindelöf). -/
theorem transD1L_band (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 → R ≤ ‖cexp L‖ →
      ‖hankD1L (cexp L) (transW L a) - transTD1 L a n‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, R₁, h₁⟩ := transD1L_principal (δ := π / 8) (by positivity) (by linarith) a n
  obtain ⟨C₂, R₂, h₂⟩ := transD1L_upper (δ := π / 8) (by positivity) (by linarith) a n
  obtain ⟨T₀, hT₀⟩ := norm_transTD1_le a n
  set m0 := max 1 (5 * ‖a‖)
  set R := max (max R₁ R₂) (max (m0 ^ 3) 2)
  have hR2 : 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  set ℓ := Real.log R
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  set s : ℝ := (2 * n + 2) / 3
  have hs0 : 0 ≤ s := by positivity
  set X : ℂ → ℂ := fun L => cexp L + a * cexp (L / 3)
  set g : ℂ → ℂ := fun L =>
    cexp L * (X L)⁻¹ * hankelH1 (cexp L) (X L) - hankelH1 (cexp L + 1) (X L)
  set f : ℂ → ℂ := fun L => (g L - transTD1 L a n) * cexp (s * L)
  have hRL : ∀ L : ℂ, ℓ ≤ L.re → R ≤ ‖cexp L‖ := fun L hL => by
    rw [Complex.norm_exp]
    calc R = Real.exp ℓ := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp L.re := Real.exp_le_exp.2 hL
  have hfacts : ∀ L : ℂ, ℓ ≤ L.re → π / 4 ≤ L.im → L.im ≤ 3 * π / 4 →
      ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 4 ∧ ‖cexp L‖ / 2 ≤ (X L).im ∧ 2 ≤ ‖cexp L‖ := by
    intro L hL h1 h2
    have hm : m0 ≤ ‖cexp (L / 3)‖ := by
      by_contra hc; push Not at hc
      have := pow_lt_pow_left₀ hc (norm_nonneg _) (by norm_num : (3 : ℕ) ≠ 0)
      rw [norm_cexp_div_three] at this
      linarith [(le_max_left _ _).trans (le_max_right (max R₁ R₂) (max (m0 ^ 3) 2)), hRL L hL]
    obtain ⟨a1, a2, -⟩ := band_facts a h1 h2 hm
    exact ⟨a1, a2, hR2.trans (hRL L hL)⟩
  have hbridge : ∀ L : ℂ, ℓ ≤ L.re → 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 →
      hankD1L (cexp L) (transW L a) = g L := by
    intro L hL h1 h2
    obtain ⟨hsz, -, -⟩ := hfacts L hL (by linarith) (by linarith)
    obtain ⟨hw, hz⟩ := transW_band (abs_le.2 ⟨by linarith, by linarith⟩) hsz
    rw [hw, hankD1L_eq, hankelH1L_log _ hz, hankelH1L_log _ hz, Complex.exp_neg,
      Complex.exp_log hz]
  have hwt : ∀ L : ℂ, ‖cexp (s * L)‖ * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) = 1 := fun L => by
    rw [Complex.norm_exp, Complex.norm_exp, re_ofReal_mul, ← Real.exp_mul, ← Real.exp_add,
      show s * L.re + L.re * (-(2 * n + 2 : ℝ) / 3) = 0 by simp only [s]; ring, Real.exp_zero]
  -- holomorphy
  have hXd : ∀ L, HasDerivAt X (cexp L + a * (cexp (L / 3) * (1 / 3))) L := fun L =>
    (Complex.hasDerivAt_exp L).add ((((hasDerivAt_id L).div_const 3).cexp).const_mul a)
  have hXc : Continuous X := by fun_prop
  have hH : ∀ (c : ℂ) (L : ℂ), 0 < (X L).im →
      DifferentiableAt ℂ (fun L' => hankelH1 (cexp L' + c) (X L')) L := by
    intro c L hXpos
    have hG := differentiableAt_hankelL hXd (fun L => (Complex.hasDerivAt_exp L).add_const c)
      (by fun_prop) Complex.continuous_exp hXpos
    have hev : (fun L' => hankelH1 (cexp L' + c) (X L')) =ᶠ[𝓝 L] fun L' =>
        cexp (-((cexp L' + c) * π * I / 2)) / (π * I) *
          ∫ t : ℝ, cexp (I * X L' * Real.cosh t - (cexp L' + c) * t) := by
      filter_upwards [(continuous_im.comp hXc).continuousAt.eventually (lt_mem_nhds hXpos)]
        with L' hL'
      exact dlmf_10_9_10 (cexp L' + c) hL'
    exact (((by fun_prop : DifferentiableAt ℂ
      (fun L' => cexp (-((cexp L' + c) * π * I / 2))) L).div_const (π * I)).mul hG).congr_of_eventuallyEq hev
  have hdiff : ∀ L : ℂ, ℓ ≤ L.re → π / 4 ≤ L.im → L.im ≤ 3 * π / 4 → DifferentiableAt ℂ f L := by
    intro L hL h1 h2
    obtain ⟨-, hXL, hr1⟩ := hfacts L hL h1 h2
    have hXpos : 0 < (X L).im := by linarith
    have hX0 : X L ≠ 0 := fun h0 => by rw [h0, zero_im] at hXpos; exact lt_irrefl 0 hXpos
    have h0 := hH 0 L hXpos
    simp only [add_zero] at h0
    have hT : DifferentiableAt ℂ (fun L => transTD1 L a n) L := by
      unfold transTD1
      fun_prop (disch := exact Complex.exp_ne_zero _)
    have hXi : DifferentiableAt ℂ (fun L => (X L)⁻¹) L :=
      (hXd L).differentiableAt.inv hX0
    exact ((((Complex.differentiableAt_exp).mul hXi).mul h0).sub (hH 1 L hXpos) |>.sub hT).mul
      (by fun_prop)
  have hab : (3 * π / 8 : ℝ) ≠ 5 * π / 8 := by intro h; linarith
  have hdcc : DiffContOnCl ℂ f (Ioi ℓ ×ℂ Ioo (3 * π / 8) (5 * π / 8)) := by
    refine DifferentiableOn.diffContOnCl fun L hL => ?_
    rw [closure_reProdIm, closure_Ioi, closure_Ioo hab] at hL
    exact (hdiff L hL.1 (by linarith [hL.2.1]) (by linarith [hL.2.2])).differentiableWithinAt
  -- growth
  set I₀ := ∫ t : ℝ, Real.exp (1 * |t| - 1 / 2 * Real.sinh |t|)
  set I₁ := ∫ t : ℝ, Real.exp (1 * |t| - 1 / 4 * Real.sinh |t|)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun t => (Real.exp_pos _).le
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun t => (Real.exp_pos _).le
  set κ := π / 2 + 2
  set A₀ := 2 * (I₀ / π) + I₁ / π * Real.exp κ + |T₀|
  have hgrowth : ∀ L : ℂ, ℓ < L.re → 3 * π / 8 < L.im → L.im < 5 * π / 8 →
      ‖f L‖ ≤ A₀ * Real.exp ((κ + s) * Real.exp L.re) := by
    intro L hL h1 h2
    obtain ⟨-, hXL, hr2⟩ := hfacts L hL.le (by linarith) (by linarith)
    set r := ‖cexp L‖
    have hrr : r = Real.exp L.re := Complex.norm_exp L
    have hH0 := norm_hankelH1_band_le (by linarith) hXL
    have hn1 : ‖cexp L + 1‖ ≤ r + 1 := (norm_add_le _ _).trans (by rw [norm_one])
    have hn1' : 1 ≤ ‖cexp L + 1‖ := by
      have := norm_sub_norm_le (cexp L) (-1)
      rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith
    have hH1 := norm_hankelH1_band_le' (z := X L) hn1' (by linarith)
    have hX : r / 2 ≤ ‖X L‖ := hXL.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hXpos : 0 < ‖X L‖ := by linarith
    have hratio : ‖cexp L * (X L)⁻¹‖ ≤ 2 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hXpos]; linarith
    have hT := (hT₀ L (by linarith)).trans (le_abs_self T₀)
    have he1 : 1 ≤ Real.exp (κ * r) := Real.one_le_exp (by positivity)
    have hH1' : ‖hankelH1 (cexp L + 1) (X L)‖ ≤ I₁ / π * Real.exp κ * Real.exp (κ * r) := by
      refine hH1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      have := mul_le_mul_of_nonneg_left hn1 (show (0 : ℝ) ≤ π / 2 + 2 by positivity)
      simp only [κ]; linarith
    have hg : ‖g L‖ ≤ (2 * (I₀ / π) + I₁ / π * Real.exp κ) * Real.exp (κ * r) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have : ‖cexp L * (X L)⁻¹‖ * ‖hankelH1 (cexp L) (X L)‖ ≤ 2 * (I₀ / π * Real.exp (κ * r)) :=
        mul_le_mul hratio hH0 (norm_nonneg _) (by norm_num)
      nlinarith
    have hw : ‖cexp (s * L)‖ ≤ Real.exp (s * Real.exp L.re) := by
      rw [Complex.norm_exp, re_ofReal_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp L.re]) hs0)
    simp only [f]
    rw [norm_mul, ← hrr] at *
    calc ‖g L - transTD1 L a n‖ * ‖cexp (s * L)‖
        ≤ (A₀ * Real.exp (κ * r)) * Real.exp (s * r) := by
          refine mul_le_mul ((norm_sub_le _ _).trans ?_) hw (norm_nonneg _) (by positivity)
          simp only [A₀]
          nlinarith [abs_nonneg T₀, Real.exp_pos κ, Real.exp_pos (κ * r)]
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  -- the edges
  have hfH : ∀ L : ℂ, ℓ ≤ L.re → 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 →
      ‖f L‖ = ‖hankD1L (cexp L) (transW L a) - transTD1 L a n‖ * ‖cexp (s * L)‖ := by
    intro L hL h1 h2; simp only [f]; rw [norm_mul, hbridge L hL h1 h2]
  set K := (fun y : ℝ => (ℓ : ℂ) + y * I) '' Icc (3 * π / 8) (5 * π / 8)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hfK : ContinuousOn f K := fun L hL => by
    obtain ⟨y, hy, rfl⟩ := hL
    exact (hdiff _ (by simp) (by simp; linarith [hy.1]) (by simp; linarith [hy.2])).continuousAt
      |>.continuousWithinAt
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn hfK
  set C := max C₁ (max C₂ C₃)
  have hbd : ∀ L : ℂ, ℓ ≤ L.re → 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 →
      (L.re = ℓ ∨ L.im = 3 * π / 8 ∨ L.im = 5 * π / 8) → ‖f L‖ ≤ C := by
    intro L hL h1 h2 hcase
    rcases hcase with he | he | he
    · refine (hC₃ L ⟨L.im, ⟨h1, h2⟩, ?_⟩).trans (le_trans (le_max_right _ _) (le_max_right _ _))
      apply Complex.ext <;> simp [he]
    · have e := h₁ L (by rw [he, abs_of_pos (by positivity)]; linarith)
        ((le_max_left _ _).trans ((le_max_left _ _).trans (hRL L hL)))
      rw [hfH L hL h1 h2]
      calc _ ≤ C₁ * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) * ‖cexp (s * L)‖ :=
            mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = C₁ := by rw [mul_assoc, mul_comm (‖cexp L‖ ^ _), hwt, mul_one]
        _ ≤ C := le_max_left _ _
    · have e := h₂ L (by rw [he]; linarith) (by rw [he]; linarith)
        ((le_max_right _ _).trans ((le_max_left _ _).trans (hRL L hL)))
      rw [hfH L hL h1 h2]
      calc _ ≤ C₂ * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) * ‖cexp (s * L)‖ :=
            mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = C₂ := by rw [mul_assoc, mul_comm (‖cexp L‖ ^ _), hwt, mul_one]
        _ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C, R, fun L h1 h2 hR => ?_⟩
  have hL : ℓ ≤ L.re := by
    rw [Real.log_le_iff_le_exp (by linarith)]; rwa [Complex.norm_exp] at hR
  have hPL := halfStrip_phragmenLindelof (f := f) (by linarith) (by linarith) hdcc hgrowth hbd
    hL h1 h2
  rw [hfH L hL h1 h2] at hPL
  have hpos : 0 < ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) _
  calc _ = ‖hankD1L (cexp L) (transW L a) - transTD1 L a n‖ * ‖cexp (s * L)‖ *
        ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := by rw [mul_assoc, hwt, mul_one]
    _ ≤ C * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := mul_le_mul_of_nonneg_right hPL hpos.le

/-! ### The full sectors -/

/-- **DLMF 10.19.13 (`H⁽¹⁾′`), `−½π + δ ≤ ph ν ≤ 3π/2 − δ`**, on the log surface (`ν = e^L`,
`ν^{1/3} = e^{L/3}`, `H⁽¹⁾′` = `hankD1L`, argument `w = L + log(1 + ae^{−2L/3})`):
`H⁽¹⁾′_ν(ν + aν^{1/3}) = −(2^{5/3}e^{πi/3}/ν^{2/3}) Ai′(e^{−πi/3}2^{1/3}a) ∑_{k<n} R_k(a)/ν^{2k/3}
  + (2^{4/3}e^{−πi/3}/ν^{4/3}) Ai(e^{−πi/3}2^{1/3}a) ∑_{k<n} S_k(a)/ν^{2k/3} + O(|ν|^{−(2n+2)/3})`. -/
theorem dlmf_10_19_13_H1 {δ : ℝ} (hδ0 : 0 < δ) (_hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, -(π / 2) + δ ≤ L.im → L.im ≤ 3 * π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankD1L (cexp L) (transW L a) -
          (-(((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / cexp (2 * L / 3) *
              airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a / cexp (2 * k * L / 3)) +
            ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / cexp (4 * L / 3) *
              airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a / cexp (2 * k * L / 3))‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  have hπ := Real.pi_pos
  set δ' := min δ (π / 8)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by positivity)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ π / 8 := min_le_right _ _
  obtain ⟨C₁, R₁, h₁⟩ := transD1L_principal hδ'0 (by linarith) a n
  obtain ⟨C₂, R₂, h₂⟩ := transD1L_band a n
  obtain ⟨C₃, R₃, h₃⟩ := transD1L_upper hδ'0 (by linarith) a n
  refine ⟨max C₁ (max C₂ C₃), max R₁ (max R₂ R₃), fun L h1 h2 hR => ?_⟩
  have hp : 0 ≤ ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := by positivity
  show ‖hankD1L (cexp L) (transW L a) - transTD1 L a n‖ ≤ _
  by_cases hA : L.im ≤ 3 * π / 8
  · refine (h₁ L (abs_le.2 ⟨by linarith, by linarith⟩) ((le_max_left _ _).trans hR)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  by_cases hB : L.im ≤ 5 * π / 8
  · refine (h₂ L (by linarith) hB ((le_max_left _ _).trans ((le_max_right _ _).trans hR))).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hp
  · refine (h₃ L (by linarith) (by linarith)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR))).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hp

theorem hankD2L_conj (ν w : ℂ) : hankD2L ν (conj w) = conj (hankD1L (conj ν) w) := by
  rw [hankD2L_eq, hankD1L_eq, hankelH2L_conj, hankelH2L_conj]
  simp only [map_sub, map_mul, map_add, map_one, conj_conj, ← Complex.exp_conj, map_neg]

/-- **DLMF 10.19.13 (`H⁽²⁾′`), `−3π/2 + δ ≤ ph ν ≤ ½π − δ`**, on the log surface:
`H⁽²⁾′_ν(ν + aν^{1/3}) = −(2^{5/3}e^{−πi/3}/ν^{2/3}) Ai′(e^{πi/3}2^{1/3}a) ∑_{k<n} R_k(a)/ν^{2k/3}
  + (2^{4/3}e^{πi/3}/ν^{4/3}) Ai(e^{πi/3}2^{1/3}a) ∑_{k<n} S_k(a)/ν^{2k/3} + O(|ν|^{−(2n+2)/3})`. -/
theorem dlmf_10_19_13_H2 {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, -(3 * π / 2) + δ ≤ L.im → L.im ≤ π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankD2L (cexp L) (transW L a) -
          (-(((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / cexp (2 * L / 3) *
              airyAiD (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a / cexp (2 * k * L / 3)) +
            ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / cexp (4 * L / 3) *
              airyAi (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a / cexp (2 * k * L / 3))‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  obtain ⟨C, R₀, h⟩ := dlmf_10_19_13_H1 hδ0 hδ (conj a) n
  set m0 := max 1 (2 * ‖a‖)
  refine ⟨C, max R₀ (m0 ^ 3), fun L h1 h2 hR => ?_⟩
  have hnorm : ‖cexp (conj L)‖ = ‖cexp L‖ := by rw [Complex.exp_conj, Complex.norm_conj]
  have e := h (conj L) (by rw [conj_im]; linarith) (by rw [conj_im]; linarith)
    (by rw [hnorm]; exact (le_max_left _ _).trans hR)
  rw [hnorm] at e
  have hsize := size_of_norm_large (a := a) rfl ((le_max_right _ _).trans hR)
  have hH : hankD2L (cexp L) (transW L a) =
      conj (hankD1L (cexp (conj L)) (transW (conj L) (conj a))) := by
    rw [← conj_transW (by linarith), hankD2L_conj, Complex.exp_conj]
  rw [hH]
  refine le_of_eq_of_le ?_ e
  rw [← Complex.norm_conj]
  congr 1
  simp only [map_sub, map_add, map_mul, map_div₀, map_sum, conj_conj, conj_ofReal,
    ← Complex.exp_conj, map_neg, conj_I, ← airyAi_conj, ← airyAiD_conj, ← tlEval_conj,
    map_natCast, map_ofNat]
  ring_nf

end Azurite.DLMF
