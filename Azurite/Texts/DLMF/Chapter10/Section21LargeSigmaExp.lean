/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeSigmaRes

@[expose] public section

/-!
# Matching the derivative phases (large-order `σ_ν`)

`J′_ν(ν + aw) = −2^{2/3}ε Ai′ + O(ε²)`, `Y′_ν(ν + aw) = 2^{2/3}ε Bi′ + O(ε²)` (`first_order_JYD`),
so with `J′ + iY′ = N_ν e^{iφ_ν}` and `Ai′ = N sin ϕ`, `Bi′ = N cos ϕ`:
`|φ_ν(ν + aw) − ϕ(−2^{1/3}a) − π/2| < π/3` on `[0, A]` (`bessel_airy_phaseD`); the branch is fixed
at `a = 0`, where `φ_ν(ν) ∈ (−π/2, π/2)` and `ϕ(0) = −π/6`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

theorem airy_bound (A : ℝ) : ∃ K : ℝ, ∀ a : ℝ, |a| ≤ A →
    ‖airyAi (-(cbrt2 * (a : ℂ)))‖ ≤ K ∧ ‖airyBi (-(cbrt2 * (a : ℂ)))‖ ≤ K := by
  obtain ⟨L, hL⟩ := zB_bound A
  refine ⟨L, fun a ha => ⟨?_, ?_⟩⟩
  · have h := (hL 0 a ha).1
    rwa [zB, mul_zero, Real.cos_zero, Real.sin_zero, ofReal_one, ofReal_zero, mul_one, mul_zero,
      sub_zero] at h
  · have h := (hL (1 / 2) a ha).1
    rwa [zB, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ofReal_one, ofReal_zero, mul_zero, mul_one, zero_sub, norm_neg] at h

/-- `J′_ν(ν + aw) = −2^{2/3}w⁻² Ai′ + O(w⁻⁴)`, `Y′_ν(ν + aw) = 2^{2/3}w⁻² Bi′ + O(w⁻⁴)`. -/
theorem first_order_JYD {A : ℝ} (hA : 0 ≤ A) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, |a| ≤ A → ∀ ν : ℝ, R ≤ ν →
      ‖deriv (besselJ ν) ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
          (cbrt2 : ℂ) ^ 2 * (((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2 : ℝ) : ℂ) * airyAiD (-(cbrt2 * (a : ℂ)))‖ ≤
        C * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ 2 ∧
      ‖deriv (besselY ν) ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
          (cbrt2 : ℂ) ^ 2 * (((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2 : ℝ) : ℂ) * airyBiD (-(cbrt2 * (a : ℂ)))‖ ≤
        C * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ 2 := by
  obtain ⟨C, R, hR, h⟩ := transJYD_real hA 1
  obtain ⟨K, hK⟩ := airy_bound A
  refine ⟨|C| + cbrt2 * |K| * tlAbs (transSq 0) A, R, hR, fun a ha ν hν => ?_⟩
  have hν0 : 0 < ν := hR.trans_le hν
  obtain ⟨hJ, hY⟩ := h a ha ν hν
  set w := ν ^ (1 / 3 : ℝ)
  have hw : 0 < w := rpow_third_pos hν0
  have hR0 : tlEval (transRq 0) (a : ℂ) = 1 := by rw [transRq_vals.1]; simp
  simp only [Finset.range_one, Finset.sum_singleton, hR0, pow_zero, mul_one] at hJ hY
  have hcw : ((((w : ℝ) : ℂ))⁻¹ ^ 2) = (((w⁻¹ ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
  rw [hcw] at hJ hY
  set ε := w⁻¹ ^ 2
  have hε0 : 0 ≤ ε := by positivity
  have hS : ‖tlEval (transSq 0) (a : ℂ)‖ ≤ tlAbs (transSq 0) A :=
    norm_tlEval_le _ (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hextra : ∀ D : ℂ, ‖D‖ ≤ K → ‖(cbrt2 : ℂ) * ((ε : ℝ) : ℂ) ^ 2 * D *
      tlEval (transSq 0) (a : ℂ)‖ ≤ cbrt2 * |K| * tlAbs (transSq 0) A * ε ^ 2 := by
    intro D hD
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos cbrt2_pos,
      abs_of_nonneg hε0]
    have hD' : ‖D‖ ≤ |K| := hD.trans (le_abs_self _)
    have := mul_le_mul hD' hS (norm_nonneg _) (abs_nonneg _)
    have hc : 0 ≤ cbrt2 * ε ^ 2 := mul_nonneg cbrt2_pos.le (by positivity)
    calc cbrt2 * ε ^ 2 * ‖D‖ * ‖tlEval (transSq 0) (a : ℂ)‖
        = cbrt2 * ε ^ 2 * (‖D‖ * ‖tlEval (transSq 0) (a : ℂ)‖) := by ring
      _ ≤ cbrt2 * ε ^ 2 * (|K| * tlAbs (transSq 0) A) := mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  have hC : C * w⁻¹ ^ (2 * 1 + 2) ≤ |C| * ε ^ 2 := by
    rw [show w⁻¹ ^ (2 * 1 + 2) = ε ^ 2 by simp only [ε]; ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  constructor
  · have e : deriv (besselJ ν) ((ν + a * w : ℝ) : ℂ) + (cbrt2 : ℂ) ^ 2 * ((ε : ℝ) : ℂ) *
        airyAiD (-(cbrt2 * (a : ℂ))) =
        (deriv (besselJ ν) ((ν + a * w : ℝ) : ℂ) - (-((cbrt2 : ℂ) ^ 2 * ((ε : ℝ) : ℂ) *
          airyAiD (-(cbrt2 * (a : ℂ)))) + (cbrt2 : ℂ) * ((ε : ℝ) : ℂ) ^ 2 *
          airyAi (-(cbrt2 * (a : ℂ))) * tlEval (transSq 0) (a : ℂ))) +
        (cbrt2 : ℂ) * ((ε : ℝ) : ℂ) ^ 2 * airyAi (-(cbrt2 * (a : ℂ))) * tlEval (transSq 0) (a : ℂ) := by
      ring
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ |C| * ε ^ 2 + cbrt2 * |K| * tlAbs (transSq 0) A * ε ^ 2 :=
        add_le_add (hJ.trans hC) (hextra _ (hK a ha).1)
      _ = _ := by ring
  · have e : deriv (besselY ν) ((ν + a * w : ℝ) : ℂ) - (cbrt2 : ℂ) ^ 2 * ((ε : ℝ) : ℂ) *
        airyBiD (-(cbrt2 * (a : ℂ))) =
        (deriv (besselY ν) ((ν + a * w : ℝ) : ℂ) - ((cbrt2 : ℂ) ^ 2 * ((ε : ℝ) : ℂ) *
          airyBiD (-(cbrt2 * (a : ℂ))) - (cbrt2 : ℂ) * ((ε : ℝ) : ℂ) ^ 2 *
          airyBi (-(cbrt2 * (a : ℂ))) * tlEval (transSq 0) (a : ℂ))) -
        (cbrt2 : ℂ) * ((ε : ℝ) : ℂ) ^ 2 * airyBi (-(cbrt2 * (a : ℂ))) * tlEval (transSq 0) (a : ℂ) := by
      ring
    rw [e]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ |C| * ε ^ 2 + cbrt2 * |K| * tlAbs (transSq 0) A * ε ^ 2 :=
        add_le_add (hY.trans hC) (hextra _ (hK a ha).2)
      _ = _ := by ring

/-- **The derivative phases match**: `|φ_ν(ν + aν^{1/3}) − ϕ(−2^{1/3}a) − π/2| < π/3` on `[0, A]`. -/
theorem bessel_airy_phaseD {A : ℝ} (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν → ∀ a ∈ Icc 0 A,
      |besselPhiD ν (ν + a * ν ^ (1 / 3 : ℝ)) - airyPhi (-(cbrt2 * a)) - π / 2| < π / 3 := by
  obtain ⟨C, R₁, hR₁, h⟩ := first_order_JYD hA.le
  have hcont : Continuous fun a : ℝ => airyN (-(cbrt2 * a)) := continuous_airyN.comp (by fun_prop)
  obtain ⟨a₀, -, ha₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_isMinOn
    (nonempty_Icc.2 hA.le) hcont.continuousOn
  set n₀ := airyN (-(cbrt2 * a₀))
  have hn₀ : 0 < n₀ := airyN_pos _
  have hc2 : 0 < cbrt2 ^ 2 := pow_pos cbrt2_pos 2
  set T := max 1 (Real.sqrt (6 * |C| / (cbrt2 ^ 2 * n₀) + 1))
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨max R₁ (T ^ 3), lt_of_lt_of_le hR₁ (le_max_left _ _), fun ν hν => ?_⟩
  have hνR₁ : R₁ ≤ ν := (le_max_left _ _).trans hν
  have hν0 : 0 < ν := hR₁.trans_le hνR₁
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  have hwT : T ≤ w := le_rpow_third (by linarith) ((le_max_right _ _).trans hν)
  have hpos : ∀ a ∈ Icc 0 A, 0 < ν + a * w := fun a ha => by nlinarith [ha.1]
  have hcos : ∀ a ∈ Icc 0 A,
      1 / 2 < Real.cos (besselPhiD ν (ν + a * w) - airyPhi (-(cbrt2 * a)) - π / 2) := by
    intro a ha
    have ha' : |a| ≤ A := abs_le.2 ⟨by linarith [ha.1], ha.2⟩
    obtain ⟨hJ, hY⟩ := h a ha' ν hνR₁
    have hx := hpos a ha
    obtain ⟨eJ, eY⟩ := dlmf_10_18_5 hν0.le hx
    have hz := neg_cbrt2_mul_ofReal a
    rw [eJ, hz, airyAiD_ofReal, dlmf_9_8_5] at hJ
    rw [eY, hz, airyBiD_ofReal, dlmf_9_8_6] at hY
    set NA := airyN (-(cbrt2 * a))
    set ε := w⁻¹ ^ 2
    have hε : 0 < ε := by positivity
    have hNA : n₀ ≤ NA := ha₀ ha
    set ϕ := airyPhi (-(cbrt2 * a))
    have e1 : ((besselN ν (ν + a * w) * Real.cos (besselPhiD ν (ν + a * w)) : ℝ) : ℂ) +
        (cbrt2 : ℂ) ^ 2 * ((ε : ℝ) : ℂ) * ((NA * Real.sin ϕ : ℝ) : ℂ) =
        ((besselN ν (ν + a * w) * Real.cos (besselPhiD ν (ν + a * w)) -
          cbrt2 ^ 2 * ε * NA * Real.sin (ϕ + π) : ℝ) : ℂ) := by
      rw [Real.sin_add_pi]; push_cast; ring
    have e2 : ((besselN ν (ν + a * w) * Real.sin (besselPhiD ν (ν + a * w)) : ℝ) : ℂ) -
        (cbrt2 : ℂ) ^ 2 * ((ε : ℝ) : ℂ) * ((NA * Real.cos ϕ : ℝ) : ℂ) =
        ((besselN ν (ν + a * w) * Real.sin (besselPhiD ν (ν + a * w)) +
          cbrt2 ^ 2 * ε * NA * Real.cos (ϕ + π) : ℝ) : ℂ) := by
      rw [Real.cos_add_pi]; push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs] at hJ
    rw [e2, Complex.norm_real, Real.norm_eq_abs] at hY
    have hRpos : 0 < cbrt2 ^ 2 * ε * NA := mul_pos (mul_pos hc2 hε) (airyN_pos _)
    have key := cos_phase_gt hRpos (besselN_pos (ν := ν) hx) hJ hY ?_
    · have : besselPhiD ν (ν + a * w) - (ϕ + π) + π / 2 =
          besselPhiD ν (ν + a * w) - ϕ - π / 2 := by ring
      rwa [this] at key
    -- `6 C ε² < 2^{2/3} ε N`
    have hT2 : 6 * |C| / (cbrt2 ^ 2 * n₀) < w ^ 2 := by
      have h1 : Real.sqrt (6 * |C| / (cbrt2 ^ 2 * n₀) + 1) ≤ w := (le_max_right _ _).trans hwT
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 * |C| / (cbrt2 ^ 2 * n₀) + 1 by positivity)
      nlinarith [Real.sqrt_nonneg (6 * |C| / (cbrt2 ^ 2 * n₀) + 1)]
    rw [div_lt_iff₀ (mul_pos hc2 hn₀)] at hT2
    have hεw : ε * w ^ 2 = 1 := by simp only [ε]; field_simp
    calc 6 * (C * ε ^ 2) ≤ 6 * (|C| * ε ^ 2) := by gcongr; exact le_abs_self _
      _ = ε * (6 * |C| * ε) := by ring
      _ < ε * (cbrt2 ^ 2 * NA) := by
        refine mul_lt_mul_of_pos_left ?_ hε
        have : 6 * |C| * ε < w ^ 2 * (cbrt2 ^ 2 * n₀) * ε := mul_lt_mul_of_pos_right hT2 hε
        have h3 : w ^ 2 * (cbrt2 ^ 2 * n₀) * ε = cbrt2 ^ 2 * n₀ := by
          rw [mul_comm (w ^ 2), mul_assoc, mul_comm (w ^ 2), hεw, mul_one]
        have h4 : cbrt2 ^ 2 * n₀ ≤ cbrt2 ^ 2 * NA := mul_le_mul_of_nonneg_left hNA hc2.le
        linarith
      _ = cbrt2 ^ 2 * ε * NA := by ring
  have hcontθ : ContinuousOn (fun a => besselPhiD ν (ν + a * w) - airyPhi (-(cbrt2 * a)) - π / 2)
      (Icc 0 A) := by
    refine (((continuousOn_besselPhiD' hν0.le).comp (by fun_prop : Continuous
      fun a : ℝ => ν + a * w).continuousOn fun a ha => mem_Ioi.2 (hpos a ha)).sub
      (continuous_airyPhi.comp (by fun_prop : Continuous fun a : ℝ => -(cbrt2 * a))).continuousOn)
      |>.sub continuousOn_const
  have hstart : |besselPhiD ν (ν + 0 * w) - airyPhi (-(cbrt2 * 0)) - π / 2| < π := by
    simp only [zero_mul, add_zero, mul_zero, neg_zero, airyPhi_zero]
    have h1 := besselPhiD_lt_pi_div_two hν0.le hν0 le_rfl
    have h2 := neg_pi_div_two_lt_besselPhiD hν0 hν0 le_rfl
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  intro a ha
  exact phase_branch hcontθ hcos hstart hA.le a ha

end Azurite.DLMF
