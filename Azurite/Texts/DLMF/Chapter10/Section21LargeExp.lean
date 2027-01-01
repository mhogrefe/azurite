/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeAiry
public import Azurite.Texts.DLMF.Chapter10.Section21Sigma
public import Azurite.Texts.DLMF.Chapter10.Section19TransH2

@[expose] public section

/-!
# The transition expansions on the real axis (large-order zeros)

For real `ν → ∞` and `|a| ≤ A`, with `w = ν^{1/3}` and `ε = w^{−2}`:
`𝒞_ν(ν + aw) = 2^{1/3}w⁻¹ Φ_N(a) + O(w^{−(2N+3)})` (`cyl_expansion`), where
`Φ_N = B_t ∑_{k ≤ N} P_k εᵏ − ε B′_t ∑_{k < N} Q_k εᵏ` is the chain of `Section21LargeRes`; and
the phases match, `|θ_ν(ν + aw) − θ(−2^{1/3}a) + π/2| < π/3` (`bessel_airy_phase`): the first
terms give `J ≈ 2^{1/3}w⁻¹ Ai`, `Y ≈ −2^{1/3}w⁻¹ Bi`, hence `cos(θ_ν − θ + π/2) > ½`
(`cos_phase_gt`), and the branch is fixed at `a = −A`, where `ν + aw < ν < j_{ν,1}` gives
`|θ_ν| < π/2` (`phase_branch`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-! ### `ν^{1/3}` -/

theorem rpow_third_pos {ν : ℝ} (hν : 0 < ν) : 0 < ν ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hν _

theorem rpow_third_cube {ν : ℝ} (hν : 0 ≤ ν) : (ν ^ (1 / 3 : ℝ)) ^ 3 = ν := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hν]; norm_num

theorem le_rpow_third {ν T : ℝ} (hT : 0 ≤ T) (h : T ^ 3 ≤ ν) : T ≤ ν ^ (1 / 3 : ℝ) := by
  have hν : 0 ≤ ν := (pow_nonneg hT 3).trans h
  by_contra hc
  push Not at hc
  have := pow_lt_pow_left₀ hc (rpow_third_pos' hν) (by norm_num : (3 : ℕ) ≠ 0)
  rw [rpow_third_cube hν] at this
  linarith
where rpow_third_pos' {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ ν ^ (1 / 3 : ℝ) := Real.rpow_nonneg hν _

theorem cpow_third_ofReal {ν : ℝ} (hν : 0 ≤ ν) :
    (ν : ℂ) ^ (1 / 3 : ℂ) = ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [ofReal_cpow hν]; norm_num

theorem transX_ofReal {ν : ℝ} (hν : 0 ≤ ν) (a : ℝ) :
    transX ν a = ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [transX, cpow_third_ofReal hν]; push_cast; ring

/-! ### Two real lemmas on phases -/

/-- If `M cos θ ≈ R sin θ'`, `M sin θ ≈ −R cos θ'` to within `E < R/6`, then
`cos(θ − θ′ + π/2) > ½`. -/
theorem cos_phase_gt {M θ R θ' E : ℝ} (hR : 0 < R) (hM : 0 < M)
    (h1 : |M * Real.cos θ - R * Real.sin θ'| ≤ E) (h2 : |M * Real.sin θ + R * Real.cos θ'| ≤ E)
    (hE : 6 * E < R) : 1 / 2 < Real.cos (θ - θ' + π / 2) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
  rw [Real.cos_add_pi_div_two, Real.sin_sub]
  set p := M * Real.cos θ
  set q := M * Real.sin θ
  set r := R * Real.sin θ'
  set s := -(R * Real.cos θ')
  have hpq : p ^ 2 + q ^ 2 = M ^ 2 := by
    simp only [p, q]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hrs : r ^ 2 + s ^ 2 = R ^ 2 := by
    simp only [r, s]; nlinarith [Real.sin_sq_add_cos_sq θ']
  have hd1 := abs_le.1 h1
  have hd2 : |q - s| ≤ E := by simpa [s] using h2
  have hd2' := abs_le.1 hd2
  have hr : |r| ≤ R := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s, sq_abs r]
  have hs : |s| ≤ R := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg r, sq_abs s]
  -- `pr + qs ≥ R² − 2ER`
  have hdot : R ^ 2 - 2 * E * R ≤ p * r + q * s := by
    have e : p * r + q * s = (r ^ 2 + s ^ 2) + (p - r) * r + (q - s) * s := by ring
    have h3 : |(p - r) * r| ≤ E * R := by
      rw [abs_mul]; exact mul_le_mul h1 hr (abs_nonneg _) hE0
    have h4 : |(q - s) * s| ≤ E * R := by
      rw [abs_mul]; exact mul_le_mul hd2 hs (abs_nonneg _) hE0
    rw [e, hrs]
    linarith [neg_abs_le ((p - r) * r), neg_abs_le ((q - s) * s)]
  -- `M ≤ R + 2E`
  have hMle : M ≤ R + 2 * E := by
    have h5 : M ^ 2 ≤ (R + 2 * E) ^ 2 := by
      rw [← hpq]
      have e : p ^ 2 + q ^ 2 = (r ^ 2 + s ^ 2) + 2 * ((p - r) * r + (q - s) * s) +
        ((p - r) ^ 2 + (q - s) ^ 2) := by ring
      have h3 : (p - r) * r ≤ E * R := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul h1 hr (abs_nonneg _) hE0)
      have h4 : (q - s) * s ≤ E * R := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul hd2 hs (abs_nonneg _) hE0)
      have h6 : (p - r) ^ 2 ≤ E ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h7 : (q - s) ^ 2 ≤ E ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
      rw [e, hrs]; nlinarith
    exact (pow_le_pow_iff_left₀ hM.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h5
  have key : p * r + q * s = M * R * (Real.sin θ' * Real.cos θ - Real.cos θ' * Real.sin θ) := by
    simp only [p, q, r, s]; ring
  have hden : 0 < M * R := mul_pos hM hR
  have hval : -(Real.sin θ * Real.cos θ' - Real.cos θ * Real.sin θ') =
      (p * r + q * s) / (M * R) := by
    rw [key]; field_simp; ring
  rw [hval, lt_div_iff₀ hden]
  nlinarith

/-- **Fixing the branch**: `h` continuous on `[a₀, a₁]` with `cos h > ½` everywhere and
`|h(a₀)| < π` stays in `(−π/3, π/3)`. -/
theorem phase_branch {h : ℝ → ℝ} {a₀ a₁ : ℝ} (hc : ContinuousOn h (Icc a₀ a₁))
    (hcos : ∀ a ∈ Icc a₀ a₁, 1 / 2 < Real.cos (h a)) (h0 : |h a₀| < π) (h01 : a₀ ≤ a₁) :
    ∀ a ∈ Icc a₀ a₁, |h a| < π / 3 := by
  have hcos_le : ∀ y : ℝ, π / 3 ≤ |y| → |y| ≤ π → Real.cos y ≤ 1 / 2 := by
    intro y h1 h2
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  have hstart : |h a₀| < π / 3 := by
    by_contra hc'
    push Not at hc'
    exact absurd (hcos a₀ ⟨le_rfl, h01⟩) (not_lt.2 (hcos_le _ hc' h0.le))
  intro a ha
  by_contra hc'
  push Not at hc'
  have hsub : Icc a₀ a ⊆ Icc a₀ a₁ := Icc_subset_Icc le_rfl ha.2
  have hca : ContinuousOn h (Icc a₀ a) := hc.mono hsub
  rcases le_abs'.1 hc' with hneg | hpos
  · obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' ha.1 hca
      ⟨hneg, (neg_lt_of_abs_lt hstart).le⟩
    have := hcos c (hsub hc1)
    rw [hc2, Real.cos_neg, Real.cos_pi_div_three] at this
    exact lt_irrefl _ this
  · obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc ha.1 hca ⟨(lt_of_abs_lt hstart).le, hpos⟩
    have := hcos c (hsub hc1)
    rw [hc2, Real.cos_pi_div_three] at this
    exact lt_irrefl _ this

/-! ### The transition expansions for real `ν`, `a` -/

theorem transJY_real {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, |a| ≤ A → ∀ ν : ℝ, R ≤ ν →
      ‖besselJ ν ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
          ((cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ * airyAi (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * (ν : ℂ)⁻¹ * airyAiD (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ (2 * n + 1) ∧
      ‖besselY ν ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
          ((cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ * airyBi (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * (ν : ℂ)⁻¹ * airyBiD (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ (2 * n + 1) := by
  obtain ⟨C, R, h⟩ := transJY_unif (δ := π / 2) (by positivity) le_rfl hA n
  refine ⟨C, max R 1, by positivity, fun a ha ν hν => ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hν)
  have := h a (by rwa [Complex.norm_real, Real.norm_eq_abs]) ν
    (by rw [arg_ofReal_of_nonneg hν0.le]; simp)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact (le_max_left _ _).trans hν)
  rwa [cpow_third_ofReal hν0.le, transX_ofReal hν0.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rpow_third_pos hν0)] at this

/-- **`𝒞_ν(ν + aν^{1/3}) = 2^{1/3}ν^{−1/3} Φ_N(a) + O(ν^{−(2N+3)/3})`**, uniformly in `|a| ≤ A`. -/
theorem cyl_expansion (t : ℝ) (N : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, |a| ≤ A → ∀ ν : ℝ, R ≤ ν →
      ‖cylinderCt ν t ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
          (cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) *
            zChain (zB t) (zBD t) zIn N ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) 0 a‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ (2 * N + 3) := by
  obtain ⟨C, R, hR, h⟩ := transJY_real hA (N + 1)
  obtain ⟨L, hL⟩ := zB_bound A
  refine ⟨2 * |C| + cbrt2 * |L| * tlAbs (transQq N) A, R, hR, fun a ha ν hν => ?_⟩
  have hν0 : 0 < ν := hR.trans_le hν
  obtain ⟨hJ, hY⟩ := h a ha ν hν
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  have hw3 : w ^ 3 = ν := rpow_third_cube hν0.le
  set W : ℂ := ((w : ℝ) : ℂ)⁻¹ with hW
  have hνW : (ν : ℂ)⁻¹ = W ^ 3 := by rw [hW, ← hw3]; push_cast; rw [inv_pow]
  rw [hνW] at hJ hY
  rw [zChain_zIn, dlmf_10_21_4]
  set Ai := airyAi (-(cbrt2 * (a : ℂ)))
  set Bi := airyBi (-(cbrt2 * (a : ℂ)))
  set AiD := airyAiD (-(cbrt2 * (a : ℂ)))
  set BiD := airyBiD (-(cbrt2 * (a : ℂ)))
  set SP := ∑ k ∈ Finset.range (N + 1), tlEval (transPq k) a * (W ^ 2) ^ k
  set SQ := ∑ k ∈ Finset.range N, tlEval (transQq k) a * (W ^ 2) ^ k
  set co : ℂ := ((Real.cos (π * t) : ℝ) : ℂ)
  set si : ℂ := ((Real.sin (π * t) : ℝ) : ℂ)
  have hSQ : ∑ k ∈ Finset.range (N + 1), tlEval (transQq k) a * (W ^ 2) ^ k =
      SQ + tlEval (transQq N) a * (W ^ 2) ^ N := Finset.sum_range_succ _ _
  rw [hSQ] at hJ hY
  set J := besselJ ν ((ν + a * w : ℝ) : ℂ)
  set Y := besselY ν ((ν + a * w : ℝ) : ℂ)
  have hε : ((((w⁻¹ ^ 2 : ℝ)) : ℂ)) = W ^ 2 := by rw [hW]; push_cast; ring
  have hcast : (((w⁻¹ : ℝ)) : ℂ) = W := by rw [hW]; push_cast; ring
  simp only [hε, hcast]
  have key : J * co + Y * si - (cbrt2 : ℂ) * W *
        (zB t a * ∑ k ∈ Finset.range (N + 1), tlEval (transPq k) a * (W ^ 2) ^ k -
          W ^ 2 * zBD t a * ∑ k ∈ Finset.range N, tlEval (transQq k) a * (W ^ 2) ^ k) =
      (J - ((cbrt2 : ℂ) * W * Ai * SP + (cbrt2 : ℂ) ^ 2 * W ^ 3 * AiD *
          (SQ + tlEval (transQq N) a * (W ^ 2) ^ N))) * co +
        (Y + ((cbrt2 : ℂ) * W * Bi * SP + (cbrt2 : ℂ) ^ 2 * W ^ 3 * BiD *
          (SQ + tlEval (transQq N) a * (W ^ 2) ^ N))) * si -
        (cbrt2 : ℂ) * W ^ 3 * zBD t a * (tlEval (transQq N) a * (W ^ 2) ^ N) := by
    simp only [zB, zBD]
    ring
  rw [key]
  have hco : ‖co‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsi : ‖si‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hWn : ‖W‖ = w⁻¹ := by rw [hW, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
  have hw1 : 0 < w⁻¹ := inv_pos.2 hw
  have hQ : ‖tlEval (transQq N) (a : ℂ)‖ ≤ tlAbs (transQq N) A :=
    norm_tlEval_le _ (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hBD : ‖zBD t a‖ ≤ |L| := (hL t a ha).2.trans (le_abs_self _)
  have h3 : ‖(cbrt2 : ℂ) * W ^ 3 * zBD t a * (tlEval (transQq N) a * (W ^ 2) ^ N)‖ ≤
      cbrt2 * |L| * tlAbs (transQq N) A * w⁻¹ ^ (2 * N + 3) := by
    simp only [norm_mul, norm_pow, hWn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos cbrt2_pos]
    have : w⁻¹ ^ (2 * N + 3) = w⁻¹ ^ 3 * (w⁻¹ ^ 2) ^ N := by rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    have hq0 := tlAbs_nonneg (transQq N) (le_trans (abs_nonneg a) ha)
    have hX : 0 ≤ (w⁻¹ ^ 2) ^ N := by positivity
    have hm := mul_le_mul hBD (mul_le_mul_of_nonneg_right hQ hX) (mul_nonneg (norm_nonneg _) hX)
      (abs_nonneg _)
    have hc3 : 0 ≤ cbrt2 * w⁻¹ ^ 3 := mul_nonneg cbrt2_pos.le (by positivity)
    calc cbrt2 * w⁻¹ ^ 3 * ‖zBD t a‖ * (‖tlEval (transQq N) (a : ℂ)‖ * (w⁻¹ ^ 2) ^ N)
        = cbrt2 * w⁻¹ ^ 3 * (‖zBD t a‖ * (‖tlEval (transQq N) (a : ℂ)‖ * (w⁻¹ ^ 2) ^ N)) := by ring
      _ ≤ cbrt2 * w⁻¹ ^ 3 * (|L| * (tlAbs (transQq N) A * (w⁻¹ ^ 2) ^ N)) :=
        mul_le_mul_of_nonneg_left hm hc3
      _ = _ := by ring
  have h1 : ‖(J - ((cbrt2 : ℂ) * W * Ai * SP + (cbrt2 : ℂ) ^ 2 * W ^ 3 * AiD *
          (SQ + tlEval (transQq N) a * (W ^ 2) ^ N))) * co‖ ≤ |C| * w⁻¹ ^ (2 * N + 3) := by
    rw [norm_mul]
    calc _ ≤ (C * w⁻¹ ^ (2 * (N + 1) + 1)) * 1 := mul_le_mul hJ hco (norm_nonneg _)
          ((norm_nonneg _).trans hJ)
      _ ≤ _ := by rw [mul_one, show 2 * (N + 1) + 1 = 2 * N + 3 by ring]; gcongr; exact le_abs_self _
  have h2 : ‖(Y + ((cbrt2 : ℂ) * W * Bi * SP + (cbrt2 : ℂ) ^ 2 * W ^ 3 * BiD *
          (SQ + tlEval (transQq N) a * (W ^ 2) ^ N))) * si‖ ≤ |C| * w⁻¹ ^ (2 * N + 3) := by
    rw [norm_mul]
    calc _ ≤ (C * w⁻¹ ^ (2 * (N + 1) + 1)) * 1 := mul_le_mul hY hsi (norm_nonneg _)
          ((norm_nonneg _).trans hY)
      _ ≤ _ := by rw [mul_one, show 2 * (N + 1) + 1 = 2 * N + 3 by ring]; gcongr; exact le_abs_self _
  calc _ ≤ |C| * w⁻¹ ^ (2 * N + 3) + |C| * w⁻¹ ^ (2 * N + 3) +
        cbrt2 * |L| * tlAbs (transQq N) A * w⁻¹ ^ (2 * N + 3) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = _ := by ring

/-! ### Matching the phases -/

theorem airyD_bound (A : ℝ) : ∃ K : ℝ, ∀ a : ℝ, |a| ≤ A →
    ‖airyAiD (-(cbrt2 * (a : ℂ)))‖ ≤ K ∧ ‖airyBiD (-(cbrt2 * (a : ℂ)))‖ ≤ K := by
  obtain ⟨L, hL⟩ := zB_bound A
  refine ⟨L / cbrt2, fun a ha => ⟨?_, ?_⟩⟩
  · have h := (hL 0 a ha).2
    rw [zBD] at h
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, ofReal_one, ofReal_zero, mul_one,
      sub_zero, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos cbrt2_pos] at h
    rw [le_div_iff₀ cbrt2_pos]; linarith
  · have h := (hL (1 / 2) a ha).2
    rw [zBD, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    simp only [ofReal_one, ofReal_zero, mul_zero, mul_one, zero_sub, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos cbrt2_pos] at h
    rw [le_div_iff₀ cbrt2_pos]; linarith

/-- `J_ν(ν + aw) = 2^{1/3}w⁻¹ Ai + O(w⁻³)`, `Y_ν(ν + aw) = −2^{1/3}w⁻¹ Bi + O(w⁻³)`. -/
theorem first_order_JY {A : ℝ} (hA : 0 ≤ A) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, |a| ≤ A → ∀ ν : ℝ, R ≤ ν →
      ‖besselJ ν ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
          (cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * airyAi (-(cbrt2 * (a : ℂ)))‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ 3 ∧
      ‖besselY ν ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
          (cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * airyBi (-(cbrt2 * (a : ℂ)))‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ 3 := by
  obtain ⟨C, R, hR, h⟩ := transJY_real hA 1
  obtain ⟨K, hK⟩ := airyD_bound A
  refine ⟨|C| + cbrt2 ^ 2 * |K| * tlAbs (transQq 0) A, R, hR, fun a ha ν hν => ?_⟩
  have hν0 : 0 < ν := hR.trans_le hν
  obtain ⟨hJ, hY⟩ := h a ha ν hν
  set w := ν ^ (1 / 3 : ℝ)
  have hw : 0 < w := rpow_third_pos hν0
  have hw3 : w ^ 3 = ν := rpow_third_cube hν0.le
  have hνW : (ν : ℂ)⁻¹ = (((w⁻¹ : ℝ)) : ℂ) ^ 3 := by rw [← hw3]; push_cast; rw [inv_pow]
  have hP0 : tlEval (transPq 0) (a : ℂ) = 1 := by rw [transPq_vals.1]; simp
  simp only [Finset.range_one, Finset.sum_singleton, hP0, pow_zero, mul_one, hνW] at hJ hY
  have hcw : ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹) = (((w⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
  rw [hcw] at hJ hY
  have hQ : ‖tlEval (transQq 0) (a : ℂ)‖ ≤ tlAbs (transQq 0) A :=
    norm_tlEval_le _ (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hq0 := tlAbs_nonneg (transQq 0) (le_trans (abs_nonneg a) ha)
  have hextra : ∀ D : ℂ, ‖D‖ ≤ K → ‖(cbrt2 : ℂ) ^ 2 * (((w⁻¹ : ℝ)) : ℂ) ^ 3 * D *
      tlEval (transQq 0) (a : ℂ)‖ ≤ cbrt2 ^ 2 * |K| * tlAbs (transQq 0) A * w⁻¹ ^ 3 := by
    intro D hD
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos cbrt2_pos,
      abs_of_pos (inv_pos.2 hw)]
    have hD' : ‖D‖ ≤ |K| := hD.trans (le_abs_self _)
    have := mul_le_mul hD' hQ (norm_nonneg _) (abs_nonneg _)
    have hc : 0 ≤ cbrt2 ^ 2 * w⁻¹ ^ 3 := mul_nonneg (by positivity) (by positivity)
    calc cbrt2 ^ 2 * w⁻¹ ^ 3 * ‖D‖ * ‖tlEval (transQq 0) (a : ℂ)‖
        = cbrt2 ^ 2 * w⁻¹ ^ 3 * (‖D‖ * ‖tlEval (transQq 0) (a : ℂ)‖) := by ring
      _ ≤ cbrt2 ^ 2 * w⁻¹ ^ 3 * (|K| * tlAbs (transQq 0) A) := mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  have hC : C * w⁻¹ ^ (2 * 1 + 1) ≤ |C| * w⁻¹ ^ 3 := by
    norm_num; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  constructor
  · have e : besselJ ν ((ν + a * w : ℝ) : ℂ) - (cbrt2 : ℂ) * (((w⁻¹ : ℝ)) : ℂ) *
        airyAi (-(cbrt2 * (a : ℂ))) =
        (besselJ ν ((ν + a * w : ℝ) : ℂ) - ((cbrt2 : ℂ) * (((w⁻¹ : ℝ)) : ℂ) *
          airyAi (-(cbrt2 * (a : ℂ))) + (cbrt2 : ℂ) ^ 2 * (((w⁻¹ : ℝ)) : ℂ) ^ 3 *
          airyAiD (-(cbrt2 * (a : ℂ))) * tlEval (transQq 0) (a : ℂ))) +
        (cbrt2 : ℂ) ^ 2 * (((w⁻¹ : ℝ)) : ℂ) ^ 3 * airyAiD (-(cbrt2 * (a : ℂ))) *
          tlEval (transQq 0) (a : ℂ) := by ring
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ |C| * w⁻¹ ^ 3 + cbrt2 ^ 2 * |K| * tlAbs (transQq 0) A * w⁻¹ ^ 3 :=
        add_le_add (hJ.trans hC) (hextra _ (hK a ha).1)
      _ = _ := by ring
  · have e : besselY ν ((ν + a * w : ℝ) : ℂ) + (cbrt2 : ℂ) * (((w⁻¹ : ℝ)) : ℂ) *
        airyBi (-(cbrt2 * (a : ℂ))) =
        (besselY ν ((ν + a * w : ℝ) : ℂ) + ((cbrt2 : ℂ) * (((w⁻¹ : ℝ)) : ℂ) *
          airyBi (-(cbrt2 * (a : ℂ))) + (cbrt2 : ℂ) ^ 2 * (((w⁻¹ : ℝ)) : ℂ) ^ 3 *
          airyBiD (-(cbrt2 * (a : ℂ))) * tlEval (transQq 0) (a : ℂ))) -
        (cbrt2 : ℂ) ^ 2 * (((w⁻¹ : ℝ)) : ℂ) ^ 3 * airyBiD (-(cbrt2 * (a : ℂ))) *
          tlEval (transQq 0) (a : ℂ) := by ring
    rw [e]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ |C| * w⁻¹ ^ 3 + cbrt2 ^ 2 * |K| * tlAbs (transQq 0) A * w⁻¹ ^ 3 :=
        add_le_add (hY.trans hC) (hextra _ (hK a ha).2)
      _ = _ := by ring

/-- **The phases match**: `|θ_ν(ν + aν^{1/3}) − θ(−2^{1/3}a) + π/2| < π/3` for `|a| ≤ A`, `ν` large. -/
theorem bessel_airy_phase {A : ℝ} (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν → ∀ a ∈ Icc (-A) A,
      0 < ν + a * ν ^ (1 / 3 : ℝ) ∧
      |besselTheta ν (ν + a * ν ^ (1 / 3 : ℝ)) - airyTheta (-(cbrt2 * a)) + π / 2| < π / 3 := by
  obtain ⟨C, R₁, hR₁, h⟩ := first_order_JY hA.le
  have hcont : Continuous fun a : ℝ => airyM (-(cbrt2 * a)) :=
    continuous_airyM.comp (by fun_prop)
  obtain ⟨a₀, -, ha₀⟩ := (isCompact_Icc (a := -A) (b := A)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hcont.continuousOn
  set m₀ := airyM (-(cbrt2 * a₀))
  have hm₀ : 0 < m₀ := airyM_pos _
  set T := max (A + 1) (6 * |C| / (cbrt2 * m₀) + 1)
  have hT1 : 1 ≤ T := le_max_of_le_left (by linarith)
  refine ⟨max R₁ (T ^ 3), lt_of_lt_of_le hR₁ (le_max_left _ _), fun ν hν => ?_⟩
  have hνR₁ : R₁ ≤ ν := (le_max_left _ _).trans hν
  have hν0 : 0 < ν := hR₁.trans_le hνR₁
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  have hwT : T ≤ w := le_rpow_third (by linarith) ((le_max_right _ _).trans hν)
  have hw1 : 1 ≤ w := hT1.trans hwT
  have hwA : A + 1 ≤ w := (le_max_left _ _).trans hwT
  have hw3 : w ^ 3 = ν := rpow_third_cube hν0.le
  have hww : w ≤ w ^ 2 := by nlinarith
  have hpos : ∀ a ∈ Icc (-A) A, 0 < ν + a * w := by
    intro a ha
    rw [← hw3]
    nlinarith [ha.1, mul_le_mul_of_nonneg_left ha.1 hw.le]
  have hcos : ∀ a ∈ Icc (-A) A,
      1 / 2 < Real.cos (besselTheta ν (ν + a * w) - airyTheta (-(cbrt2 * a)) + π / 2) := by
    intro a ha
    have ha' : |a| ≤ A := abs_le.2 ha
    obtain ⟨hJ, hY⟩ := h a ha' ν hνR₁
    have hx := hpos a ha
    obtain ⟨eJ, eY⟩ := dlmf_10_18_4 hν0.le hx
    have hz := neg_cbrt2_mul_ofReal a
    rw [eJ, hz, airyAi_ofReal, dlmf_9_8_1] at hJ
    rw [eY, hz, airyBi_ofReal, dlmf_9_8_2] at hY
    set MA := airyM (-(cbrt2 * a))
    have hMA : m₀ ≤ MA := ha₀ ha
    have e1 : ((besselM ν (ν + a * w) * Real.cos (besselTheta ν (ν + a * w)) : ℝ) : ℂ) -
        (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * ((MA * Real.sin (airyTheta (-(cbrt2 * a))) : ℝ) : ℂ) =
        ((besselM ν (ν + a * w) * Real.cos (besselTheta ν (ν + a * w)) -
          cbrt2 * w⁻¹ * MA * Real.sin (airyTheta (-(cbrt2 * a))) : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((besselM ν (ν + a * w) * Real.sin (besselTheta ν (ν + a * w)) : ℝ) : ℂ) +
        (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * ((MA * Real.cos (airyTheta (-(cbrt2 * a))) : ℝ) : ℂ) =
        ((besselM ν (ν + a * w) * Real.sin (besselTheta ν (ν + a * w)) +
          cbrt2 * w⁻¹ * MA * Real.cos (airyTheta (-(cbrt2 * a))) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs] at hJ
    rw [e2, Complex.norm_real, Real.norm_eq_abs] at hY
    have hRpos : 0 < cbrt2 * w⁻¹ * MA := mul_pos (mul_pos cbrt2_pos (inv_pos.2 hw)) (airyM_pos _)
    refine cos_phase_gt hRpos (besselM_pos ν hx) hJ hY ?_
    have hw2 : 6 * |C| < cbrt2 * m₀ * w ^ 2 := by
      have h1 : 6 * |C| / (cbrt2 * m₀) < w := by
        have := le_max_right (A + 1) (6 * |C| / (cbrt2 * m₀) + 1); linarith
      rw [div_lt_iff₀ (mul_pos cbrt2_pos hm₀)] at h1
      nlinarith [mul_pos cbrt2_pos hm₀]
    have key : 6 * |C| * (w ^ 2)⁻¹ < cbrt2 * MA := by
      rw [mul_inv_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hMA cbrt2_pos.le, sq_nonneg w]
    have e3 : 6 * (|C| * w⁻¹ ^ 3) = w⁻¹ * (6 * |C| * (w ^ 2)⁻¹) := by ring
    have e4 : cbrt2 * w⁻¹ * MA = w⁻¹ * (cbrt2 * MA) := by ring
    calc 6 * (C * w⁻¹ ^ 3) ≤ 6 * (|C| * w⁻¹ ^ 3) := by
          gcongr; exact le_abs_self _
      _ < cbrt2 * w⁻¹ * MA := by rw [e3, e4]; exact mul_lt_mul_of_pos_left key (inv_pos.2 hw)
  have hcontθ : ContinuousOn (fun a => besselTheta ν (ν + a * w) - airyTheta (-(cbrt2 * a)) + π / 2)
      (Icc (-A) A) := by
    refine ((continuousOn_besselTheta ν hν0.le).comp (by fun_prop : Continuous
      fun a : ℝ => ν + a * w).continuousOn fun a ha => mem_Ioi.2 (hpos a ha)).sub
      (continuous_airyTheta.comp (by fun_prop : Continuous fun a : ℝ => -(cbrt2 * a))).continuousOn
      |>.add continuousOn_const
  have hstart : |besselTheta ν (ν + -A * w) - airyTheta (-(cbrt2 * -A)) + π / 2| < π := by
    have hx0 := hpos (-A) ⟨le_rfl, by linarith⟩
    have hlo := neg_pi_div_two_lt_besselTheta hν0.le hx0
    obtain ⟨hj, -⟩ := besselJrD_pos hν0
    have hj1 : besselJZero ν 1 = besselRho ν 1 := by simp [besselJZero]
    have hρ := besselRho_spec hν0.le one_pos
    have hlt : ν + -A * w < besselJZero ν 1 := by nlinarith
    have hhi : besselTheta ν (ν + -A * w) < π / 2 := by
      have := strictMonoOn_besselTheta hν0.le (mem_Ioi.2 hx0)
        (mem_Ioi.2 (hx0.trans hlt)) hlt
      rw [hj1, hρ.2] at this
      linarith
    have hθA0 := airyTheta_pos (-(cbrt2 * -A))
    have hθA1 : airyTheta (-(cbrt2 * -A)) ≤ π / 6 := by
      have := airyTheta_strictAnti.antitone (show (0 : ℝ) ≤ -(cbrt2 * -A) by
        have := cbrt2_pos; nlinarith)
      rwa [airyTheta_zero] at this
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  intro a ha
  exact ⟨hpos a ha, phase_branch hcontθ hcos hstart (by linarith) a ha⟩

end Azurite.DLMF
