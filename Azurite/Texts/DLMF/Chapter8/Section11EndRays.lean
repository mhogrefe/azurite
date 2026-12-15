/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11SaddleExt

@[expose] public section

/-!
# §8.11(iii): `Γ(a, λa)`, `λ > 1`, for `|ph a| ≤ π`

`lamK l w = Γ(a, z) z^{−a} e^{z}` at `a = e^w`, `z = λa` on the Riemann surface of the logarithm.
For `|ℑw + ω| < π/2` it is `∫ e^{−a p_λ(t)} dt/(1 + t)` along the ray `ph t = ω`
(`lamK_eq_laplaceContour`), `p_λ(t) = λt − ln(1 + t)`, `p_λ′(0) = λ − 1 > 0`: Laplace's method at
an endpoint (`μ = 1`).

Along the ray, `d/dr ℜ(e^{iθ} p_λ) = (A r² + B r + C)/(1 + 2r cos ω + r²)` with
`A = λ cos β`, `C = (λ − 1) cos β`, `B = 2λ cos β cos ω − cos θ`, `β = θ + ω`. For the ray
`ω = −(θ₀/2 + π/4)` and `θ = θ₀ ∈ [0, π]`, `4AC − B² = 4(λ − 1) cos²β (λ − (λ − 1) sin²β) > 0`
(`endD_at`), so the derivative is bounded below for `θ` near `θ₀` (`end_local`); the compactness
of `[0, π]` gives the expansion uniformly on `0 ≤ ℑw ≤ π` (`lamK_bound_pos`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

theorem endSetup {l : ℝ} (hl : 1 < l) : UnifSetup 0 0 1 1 (endP l) where
  μ_pos := one_pos
  ρ_pos := one_pos
  differentiableOn := differentiableOn_endP l
  P_a := by
    rw [endP_zero, show (l : ℂ) - 1 = ((l - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    simp
  P_ne := by
    rw [endP_zero, show (l : ℂ) - 1 = ((l - 1 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by linarith)

theorem brPow_one (ω : ℝ) {t : ℂ} (ht : t ≠ 0) : brPow ω ((1 : ℝ) : ℂ) t = t := by
  rw [brPow, Complex.ofReal_one, one_mul, exp_logBr ht]

/-- A positive definite quadratic is bounded below by a multiple of `1 + r²`. -/
theorem quad_lower {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) (hD : B ^ 2 < 4 * A * C) (r : ℝ) :
    (A * C - B ^ 2 / 4) / (A + C) * (1 + r ^ 2) ≤ A * r ^ 2 + B * r + C := by
  set k := (A * C - B ^ 2 / 4) / (A + C) with hk
  have hAC : 0 < A + C := by linarith
  have hkm : k * (A + C) = A * C - B ^ 2 / 4 := by rw [hk]; field_simp
  have hk0 : 0 < k := div_pos (by linarith) hAC
  have hkA : k < A := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg B, mul_pos hA hA]
  have key : (A - k) * ((A - k) * r ^ 2 + B * r + (C - k)) = ((A - k) * r + B / 2) ^ 2 + k ^ 2 := by
    linear_combination (-1 : ℝ) * hkm
  have hQ : 0 ≤ (A - k) * r ^ 2 + B * r + (C - k) := by
    have h1 : 0 ≤ (A - k) * ((A - k) * r ^ 2 + B * r + (C - k)) := by rw [key]; positivity
    exact nonneg_of_mul_nonneg_right h1 (by linarith)
  linarith

/-- The derivative of `ℜ(e^{iθ} p_λ(r e^{iω}))` in `r`. -/
noncomputable def endDeriv (l θ ω r : ℝ) : ℝ :=
  l * Real.cos (θ + ω) - (Real.cos (θ + ω) + r * Real.cos θ) / (1 + 2 * r * Real.cos ω + r ^ 2)

/-- `AC − B²/4`. -/
noncomputable def endD (l ω θ : ℝ) : ℝ :=
  l * (l - 1) * Real.cos (θ + ω) ^ 2 -
    (2 * l * Real.cos (θ + ω) * Real.cos ω - Real.cos θ) ^ 2 / 4

theorem endDeriv_ge {l θ ω : ℝ} (hl : 1 < l) (hω : |ω| < π) (hc : 0 < Real.cos (θ + ω))
    (hD : 0 < endD l ω θ) {r : ℝ} (hr : 0 ≤ r) :
    endD l ω θ / (2 * l) / 2 ≤ endDeriv l θ ω r := by
  set c := Real.cos (θ + ω) with hcdef
  set A := l * c with hA
  set C := (l - 1) * c with hC
  set B := 2 * l * c * Real.cos ω - Real.cos θ with hB
  have hA0 : 0 < A := by positivity
  have hC0 : 0 < C := mul_pos (by linarith) hc
  have hDeq : endD l ω θ = A * C - B ^ 2 / 4 := by rw [endD, hA, hC, hB]; ring
  have hD' : B ^ 2 < 4 * A * C := by rw [hDeq] at hD; linarith
  have hq := quad_lower hA0 hC0 hD' r
  have hN : 0 < 1 + 2 * r * Real.cos ω + r ^ 2 := by
    rw [← norm_one_add_polar_sq]
    exact pow_pos (norm_pos_iff.2 (slitPlane_ne_zero (one_add_polar_mem_slitPlane hω hr))) 2
  have hNle : 1 + 2 * r * Real.cos ω + r ^ 2 ≤ 2 * (1 + r ^ 2) := by
    nlinarith [Real.cos_le_one ω, sq_nonneg (1 - r)]
  have hval : endDeriv l θ ω r = (A * r ^ 2 + B * r + C) / (1 + 2 * r * Real.cos ω + r ^ 2) := by
    rw [endDeriv, hA, hC, hB, eq_div_iff hN.ne', sub_mul, div_mul_cancel₀ _ hN.ne']
    ring
  have hACle : A + C ≤ 2 * l := by
    have : c ≤ 1 := Real.cos_le_one _
    rw [hA, hC]; nlinarith
  have hAC0 : 0 < A + C := by linarith
  have hk : endD l ω θ / (2 * l) ≤ (A * C - B ^ 2 / 4) / (A + C) := by
    rw [hDeq]
    exact div_le_div_of_nonneg_left (by linarith) hAC0 hACle
  have hk0 : 0 ≤ endD l ω θ / (2 * l) := by positivity
  rw [hval, le_div_iff₀ hN]
  calc endD l ω θ / (2 * l) / 2 * (1 + 2 * r * Real.cos ω + r ^ 2) ≤
      endD l ω θ / (2 * l) / 2 * (2 * (1 + r ^ 2)) :=
        mul_le_mul_of_nonneg_left hNle (by positivity)
    _ = endD l ω θ / (2 * l) * (1 + r ^ 2) := by ring
    _ ≤ (A * C - B ^ 2 / 4) / (A + C) * (1 + r ^ 2) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ _ := hq

/-- **The hypotheses of §2.4(iii) for `p_λ`, `λ > 1`, on the ray `ph t = ω`.** -/
theorem endRayContour {l ω θ₁ θ₂ m : ℝ} (hl : 1 < l) (hω : |ω| < π) (θ_lt : θ₂ - θ₁ < π)
    (θ₁_gt : -π < θ₁) (θ₂_le : θ₂ ≤ π) (θ_le : θ₁ ≤ θ₂) (hm : 0 < m)
    (hder : ∀ θ ∈ Icc θ₁ θ₂, ∀ r : ℝ, 0 ≤ r → m ≤ endDeriv l θ ω r)
    (branch₁ : |θ₁ + ω| < π / 2) (branch₂ : |θ₂ + ω| < π / 2) :
    LaplaceContour (rayPhase l) (fun t => (1 + t)⁻¹) (rayPath ω) (rayPath' ω) 1 0 ω raySlit
      (endP l) (fun t => (1 + t)⁻¹) 1 1 0 1 (π / 2) θ₁ θ₂ (3 / m) := by
  have hcω : 0 < Real.cos (ω / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hω).1], by linarith [(abs_lt.1 hω).2]⟩
  have hG : ∀ θ ∈ Icc θ₁ θ₂, ∀ r : ℝ, 0 ≤ r →
      m * r ≤ (cexp (θ * I) * rayPhase l (r * cexp (ω * I))).re := by
    intro θ hθ r hr
    exact ray_growth_lin (G := fun r : ℝ => (cexp (θ * I) * rayPhase l (r * cexp (ω * I))).re)
      (by simp [rayPhase_zero]) (fun x hx => hasDerivAt_rayPhase_re l θ hω hx)
      (fun x hx => hder θ hθ x hx) hr
  have hqd : DifferentiableOn ℂ (fun t : ℂ => (1 + t)⁻¹) raySlit := fun t ht =>
    ((differentiableAt_id.const_add 1).inv (slitPlane_ne_zero ht)).differentiableWithinAt
  refine rayLaplaceContour (κ := m) (κ' := 0) (Cq := (Real.cos (ω / 2))⁻¹) hω
    (differentiableOn_rayPhase l) hqd (endSetup hl) (hqd.mono (ball_subset_raySlit le_rfl))
    (by positivity) le_rfl (rayPhase_zero l) (fun t ht _ => ?_) (fun _ _ _ => rfl) θ_lt θ₁_gt
    θ₂_le θ_le hm (fun θ hθ r hr => ?_) (fun θ hθ r hr => ?_) (fun r hr => ?_)
    (by simpa using branch₁) (by simpa using branch₂)
  · rw [brPow_one ω ht.1]; exact endP_of_ne l ht.1
  · exact lt_of_lt_of_le (mul_pos hm hr) (hG θ hθ r hr.le)
  · refine le_trans ?_ (hG θ hθ r hr.le)
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) hm.le
  · rw [norm_inv]
    have h1 := norm_one_add_polar_ge hω.le hr.le
    have h2 : Real.cos (ω / 2) ≤ ‖1 + (r : ℂ) * cexp (ω * I)‖ := by nlinarith
    exact inv_anti₀ hcω h2

/-- `Γ(a, λa) (λa)^{−a} e^{λa}` at `a = e^w`. -/
noncomputable def lamK (l : ℝ) (w : ℂ) : ℂ :=
  incGammaUpperW (cexp w) (w + Real.log l) * cexp (-(cexp w * (w + Real.log l))) *
    cexp (l * cexp w)

theorem lamK_eq_laplaceContour {l : ℝ} (hl : 0 < l) {ω : ℝ} (hω : |ω| < π) {w : ℂ}
    (hw : |w.im + ω| < π / 2) :
    lamK l w = laplaceContour (rayPhase l) (fun t => (1 + t)⁻¹) (rayPath ω) (rayPath' ω) 1
      (cexp w) := by
  have hexp : cexp (w + (Real.log l : ℝ)) = l * cexp w := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hl, mul_comm]
  rw [laplaceContour_rayPath, lamK, incGammaUpperW_eq_rayInt hω _ (by simpa using hw), hexp]
  have h1 : cexp (cexp w * (w + Real.log l)) * cexp (-(cexp w * (w + Real.log l))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : cexp (-(l * cexp w)) * cexp (l * cexp w) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcongr : rayInt ω (cexp w) (l * cexp w) =
      ∫ r in Ioi (0 : ℝ), rotRay (fun t => cexp (-(cexp w * rayPhase l t)) * (1 + t)⁻¹) ω r := by
    unfold rayInt
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hne : 1 + (r : ℂ) * cexp (ω * I) ≠ 0 :=
      slitPlane_ne_zero (one_add_polar_mem_slitPlane hω (le_of_lt hr))
    have hinv : (1 + (r : ℂ) * cexp (ω * I))⁻¹ = cexp (-Complex.log (1 + (r : ℂ) * cexp (ω * I))) := by
      rw [Complex.exp_neg, Complex.exp_log hne]
    have hin : rayF (cexp w) (l * cexp w) ((r : ℂ) * cexp (ω * I)) =
        cexp (-(cexp w * rayPhase l ((r : ℂ) * cexp (ω * I)))) * (1 + (r : ℂ) * cexp (ω * I))⁻¹ := by
      simp only [rayF, rayPhase]
      rw [cpow_def_of_ne_zero hne, hinv, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    simp only [rotRay]
    rw [hin]
  rw [← hcongr]
  linear_combination (rayInt ω (cexp w) (l * cexp w)) *
    (cexp (-(l * cexp w)) * cexp (l * cexp w) * h1 + h2)

/-! ### The local expansions and compactness -/

theorem endD_at (l θ₀ : ℝ) :
    endD l (-(θ₀ / 2 + π / 4)) θ₀ = (l - 1) * Real.cos (θ₀ / 2 - π / 4) ^ 2 *
      (l - (l - 1) * Real.sin (θ₀ / 2 - π / 4) ^ 2) := by
  set β := θ₀ / 2 - π / 4 with hβ
  have h1 : θ₀ + -(θ₀ / 2 + π / 4) = β := by rw [hβ]; ring
  have h2 : Real.cos (-(θ₀ / 2 + π / 4)) = -Real.sin β := by
    rw [Real.cos_neg, show θ₀ / 2 + π / 4 = β + π / 2 by rw [hβ]; ring, Real.cos_add_pi_div_two]
  have h3 : Real.cos θ₀ = -(2 * Real.sin β * Real.cos β) := by
    rw [show θ₀ = 2 * β + π / 2 by rw [hβ]; ring, Real.cos_add_pi_div_two, Real.sin_two_mul]
  rw [endD, h1, h2, h3]
  ring

theorem endD_at_ge {l θ₀ : ℝ} (hl : 1 < l) (h0 : 0 ≤ θ₀) (hπ : θ₀ ≤ π) :
    (l - 1) / 2 ≤ endD l (-(θ₀ / 2 + π / 4)) θ₀ ∧
      Real.sqrt 2 / 2 ≤ Real.cos (θ₀ + -(θ₀ / 2 + π / 4)) := by
  have hc : Real.sqrt 2 / 2 ≤ Real.cos (θ₀ / 2 - π / 4) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs (θ₀ / 2 - π / 4)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_le]; constructor <;> linarith
  refine ⟨?_, by rw [show θ₀ + -(θ₀ / 2 + π / 4) = θ₀ / 2 - π / 4 by ring]; exact hc⟩
  rw [endD_at]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hc2 : 1 / 2 ≤ Real.cos (θ₀ / 2 - π / 4) ^ 2 := by nlinarith
  have hs2 : Real.sin (θ₀ / 2 - π / 4) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ₀ / 2 - π / 4), sq_nonneg (Real.cos (θ₀ / 2 - π / 4))]
  have h1 : 1 ≤ l - (l - 1) * Real.sin (θ₀ / 2 - π / 4) ^ 2 := by nlinarith
  have hl1 : 0 < l - 1 := by linarith
  calc (l - 1) / 2 = (l - 1) * (1 / 2) * 1 := by ring
    _ ≤ (l - 1) * Real.cos (θ₀ / 2 - π / 4) ^ 2 * (l - (l - 1) * Real.sin (θ₀ / 2 - π / 4) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc2 hl1.le) h1 zero_le_one (by positivity)

/-- The coefficients of the expansion of `lamK`. -/
noncomputable def endCoeff {l : ℝ} (hl : 1 < l) (s : ℕ) : ℂ :=
  Complex.Gamma (watsonExpC 1 1 s) * laplaceCoeff (endSetup hl) 1 (fun t => (1 + t)⁻¹) s

theorem watsonExpC_one_one (s : ℕ) : watsonExpC 1 1 s = ((s + 1 : ℕ) : ℂ) := by
  rw [watsonExpC]; push_cast; ring

/-- The partial sums `∑_{s<N} c_s a^{−(s+1)}`, `a = e^w`. -/
noncomputable def endSum {l : ℝ} (hl : 1 < l) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ s ∈ Finset.range N, endCoeff hl s * cexp (-(((s + 1 : ℕ) : ℂ) * w))

/-- **The local expansion** near `ph a = θ₀ ∈ [0, π]`, from the ray `ph t = −(θ₀/2 + π/4)`. -/
theorem end_local {l : ℝ} (hl : 1 < l) {θ₀ : ℝ} (h0 : 0 ≤ θ₀) (hθπ : θ₀ ≤ π) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C R : ℝ, ∀ w : ℂ, |w.im - θ₀| ≤ ε → w.im ≤ π → R ≤ w.re →
      ‖lamK l w - endSum hl N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
  have hπ := Real.pi_pos
  set ω₀ := -(θ₀ / 2 + π / 4) with hω₀
  have hω : |ω₀| < π := by rw [hω₀, abs_neg, abs_of_nonneg (by positivity)]; linarith
  obtain ⟨hD0, hc0⟩ := endD_at_ge hl h0 hθπ
  have hs2 : (1 : ℝ) / 2 < Real.sqrt 2 / 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hfc : ContinuousAt (fun θ : ℝ => endD l ω₀ θ) θ₀ := by unfold endD; fun_prop
  have hgc : ContinuousAt (fun θ : ℝ => Real.cos (θ + ω₀)) θ₀ := by fun_prop
  have hev : ∀ᶠ θ in 𝓝 θ₀, (l - 1) / 4 < endD l ω₀ θ ∧ 1 / 2 < Real.cos (θ + ω₀) :=
    (hfc.eventually (lt_mem_nhds (by linarith))).and (hgc.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := min (ε₁ / 2) (π / 8) with hε
  have hε0 : 0 < ε := by positivity
  have hεle1 : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεle2 : ε ≤ π / 8 := min_le_right _ _
  set m := (l - 1) / (16 * l) with hm
  have hm0 : 0 < m := by have : 0 < l - 1 := by linarith
                         positivity
  have hnear : ∀ θ : ℝ, |θ - θ₀| ≤ ε → (l - 1) / 4 < endD l ω₀ θ ∧ 1 / 2 < Real.cos (θ + ω₀) :=
    fun θ hθ => hball (by rw [Real.dist_eq]; exact lt_of_le_of_lt hθ hεle1)
  have hbr : ∀ θ : ℝ, |θ - θ₀| ≤ ε → |θ + ω₀| < π / 2 := by
    intro θ hθ
    rw [hω₀, abs_lt]
    have := abs_le.1 hθ
    constructor <;> linarith
  have hθ₂ : θ₀ - ε ≤ min (θ₀ + ε) π := le_min (by linarith) (by linarith)
  have hbr1 : |θ₀ - ε + ω₀| < π / 2 := hbr _ (by rw [abs_le]; constructor <;> linarith)
  have hbr2 : |min (θ₀ + ε) π + ω₀| < π / 2 :=
    hbr _ (abs_le.2 ⟨by linarith, by linarith [min_le_left (θ₀ + ε) π]⟩)
  have hder : ∀ θ ∈ Icc (θ₀ - ε) (min (θ₀ + ε) π), ∀ r : ℝ, 0 ≤ r → m ≤ endDeriv l θ ω₀ r := by
    intro θ hθ r hr
    have hθ' : |θ - θ₀| ≤ ε :=
      abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2, min_le_left (θ₀ + ε) π]⟩
    obtain ⟨hD, hc⟩ := hnear θ hθ'
    refine le_trans ?_ (endDeriv_ge hl hω (by linarith) (by linarith) hr)
    have hl0 : 0 < l := by linarith
    calc m = (l - 1) / 4 / (2 * l) / 2 := by rw [hm]; field_simp; ring
      _ ≤ endD l ω₀ θ / (2 * l) / 2 := by gcongr
  have hLC := endRayContour (l := l) (ω := ω₀) (θ₁ := θ₀ - ε) (θ₂ := min (θ₀ + ε) π) (m := m) hl hω
    (by linarith [min_le_left (θ₀ + ε) π]) (by linarith) (min_le_right _ _) hθ₂ hm0 hder hbr1 hbr2
  obtain ⟨K, hK⟩ := (LaplaceContour.dlmf_2_4_12 hLC).2 N
  rw [eventually_map, Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hK
  obtain ⟨R₀, -, hR₀⟩ := hK
  refine ⟨ε, hε0, K, Real.log (max R₀ 0 + 1), fun w hwε hwπ hR => ?_⟩
  have hwb := abs_le.1 hwε
  have him1 : -π < w.im := by linarith
  have harg : arg (cexp w) = w.im := by
    rw [← Complex.log_im, Complex.log_exp him1 hwπ]
  have hnorm : ‖cexp w‖ = Real.exp w.re := Complex.norm_exp w
  have hbig : cexp w ∈ (Metric.closedBall (0 : ℂ) R₀)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
    have : max R₀ 0 + 1 ≤ Real.exp w.re := by
      rw [← Real.exp_log (show 0 < max R₀ 0 + 1 by positivity)]
      exact Real.exp_le_exp.2 hR
    linarith [le_max_left R₀ 0]
  have h := hR₀ hbig (show θ₀ - ε ≤ arg (cexp w) ∧ arg (cexp w) ≤ min (θ₀ + ε) π by
    rw [harg]; exact ⟨by linarith, le_min (by linarith) hwπ⟩)
  have hrep := lamK_eq_laplaceContour (by linarith : 0 < l) hω (w := w) (hbr _ hwε)
  simp only [rayPhase_zero, mul_zero, Complex.exp_zero, one_mul] at h
  rw [← hrep] at h
  have hpow : ∀ s : ℕ, cexp w ^ (-watsonExpC 1 1 s) = cexp (-(((s + 1 : ℕ) : ℂ) * w)) := by
    intro s
    rw [cpow_def_of_ne_zero (Complex.exp_ne_zero w), Complex.log_exp him1 hwπ, watsonExpC_one_one]
    congr 1; ring
  have hsum : ∑ s ∈ Finset.range N, Complex.Gamma (watsonExpC 1 1 s) *
      laplaceCoeff hLC.uset 1 (fun t => (1 + t)⁻¹) s * cexp w ^ (-watsonExpC 1 1 s) =
      endSum hl N w :=
    Finset.sum_congr rfl fun s _ => by rw [hpow, endCoeff]
  rw [hsum, hpow, norm_div, Complex.norm_exp] at h
  have hre : (-(((N + 1 : ℕ) : ℂ) * w)).re = -(((N + 1 : ℕ) : ℝ) * w.re) := by
    rw [neg_re, ← Complex.ofReal_natCast, re_ofReal_mul]
  rw [hre, div_le_iff₀ (Real.exp_pos _)] at h
  exact h

/-- **`Γ(a, λa)` for `0 ≤ ph a ≤ π`**: the expansion holds uniformly on `0 ≤ ℑw ≤ π`. -/
theorem lamK_bound_pos {l : ℝ} (hl : 1 < l) (N : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, 0 ≤ w.im → w.im ≤ π → R ≤ w.re →
      ‖lamK l w - endSum hl N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
  have hloc : ∀ θ₀ ∈ Icc (0 : ℝ) π, ∃ ε : ℝ, 0 < ε ∧ ∃ C R : ℝ, ∀ w : ℂ, |w.im - θ₀| ≤ ε →
      w.im ≤ π → R ≤ w.re →
      ‖lamK l w - endSum hl N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) :=
    fun θ₀ hθ₀ => end_local hl hθ₀.1 hθ₀.2 N
  choose! ε hε C R hCR using hloc
  obtain ⟨b, hbsub, hbfin, hcover⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := Icc (0 : ℝ) π) (c := fun θ₀ => Ioo (θ₀ - ε θ₀) (θ₀ + ε θ₀)) (fun _ _ => isOpen_Ioo)
    (fun θ hθ => mem_iUnion₂.2 ⟨θ, hθ, by constructor <;> linarith [hε θ hθ]⟩)
  refine ⟨∑ θ ∈ hbfin.toFinset, |C θ|, ∑ θ ∈ hbfin.toFinset, |R θ|, fun w hw0 hwπ hwR => ?_⟩
  obtain ⟨θ₀, hθ₀b, hθ₀⟩ := mem_iUnion₂.1 (hcover ⟨hw0, hwπ⟩)
  have hmem : θ₀ ∈ hbfin.toFinset := hbfin.mem_toFinset.2 hθ₀b
  have hC1 : C θ₀ ≤ ∑ θ ∈ hbfin.toFinset, |C θ| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun θ => |C θ|) (fun _ _ => abs_nonneg _) hmem)
  have hR1 : R θ₀ ≤ ∑ θ ∈ hbfin.toFinset, |R θ| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun θ => |R θ|) (fun _ _ => abs_nonneg _) hmem)
  refine (hCR θ₀ (hbsub hθ₀b) w (abs_le.2 ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩) hwπ
    (hR1.trans hwR)).trans ?_
  exact mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le

/-! ### The coefficients are `c_k(λ)` -/

theorem lamK_ofReal_log {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    lamK l (Real.log a : ℝ) = incGammaRayIntegral a (l * a) := by
  have hla : 0 < l * a := mul_pos hl ha
  have hexp : cexp ((Real.log a : ℝ) : ℂ) = a := by rw [← Complex.ofReal_exp, Real.exp_log ha]
  have hz : ((l * a : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hla
  have hlog : Complex.log ((l * a : ℝ) : ℂ) = ((Real.log a : ℝ) : ℂ) + (Real.log l : ℝ) := by
    rw [← Complex.ofReal_log hla.le, Real.log_mul hl.ne' ha.ne']; push_cast; ring
  have h1 := incGammaUpperW_log (a : ℂ) hz
  rw [hlog] at h1
  have hre : 0 < (((l * a : ℝ) : ℂ)).re := by simpa using hla
  rw [lamK, hexp, h1, incGammaUpper_eq_ray _ hre, cpow_def_of_ne_zero (slitPlane_ne_zero hz), hlog,
    show ((l * a : ℝ) : ℂ) = (l : ℂ) * a by push_cast; ring]
  have e1 : cexp ((((Real.log a : ℝ) : ℂ) + (Real.log l : ℝ)) * a) *
      cexp (-((a : ℂ) * (((Real.log a : ℝ) : ℂ) + (Real.log l : ℝ)))) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have e2 : cexp (-((l : ℂ) * a)) * cexp ((l : ℂ) * a) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (incGammaRayIntegral a ((l : ℂ) * a)) *
    (cexp (-((l : ℂ) * a)) * cexp ((l : ℂ) * a) * e1 + e2)

theorem exp_neg_nat_mul_log_sqrt {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-((k : ℝ) * Real.log (Real.sqrt x))) = (Real.sqrt x)⁻¹ ^ k := by
  have hs0 := Real.sqrt_pos.2 hx
  rw [← Real.rpow_natCast, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, Real.rpow_def_of_pos hs0]
  congr 1; ring

/-- The coefficients of the expansion of `Γ(a, λa)` are the `c_k(λ)` of 8.11.7–8.11.9. -/
theorem endCoeff_eq {l : ℝ} (hl : 1 < l) (s : ℕ) : endCoeff hl s = (temmeC s l : ℂ) := by
  have hl0 : 0 < l := by linarith
  have hmain : endCoeff hl = fun s => ((temmeC s l : ℝ) : ℂ) := by
    refine coeff_unique_sqrt (f := fun x => lamK l (Real.log (Real.sqrt x) : ℝ))
      (fun N => ?_) (fun N => ?_)
    · obtain ⟨C, R, hC⟩ := lamK_bound_pos hl N
      refine ⟨C, (max (Real.exp R) 1) ^ 2, fun x hx => ?_⟩
      have hsx : max (Real.exp R) 1 ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ max (Real.exp R) 1)]
        exact Real.sqrt_le_sqrt hx
      have hs0 : 0 < Real.sqrt x := lt_of_lt_of_le (by positivity) hsx
      have hx0 : 0 < x := Real.sqrt_pos.1 hs0
      have hRt : R ≤ Real.log (Real.sqrt x) := by
        rw [← Real.log_exp R]
        exact Real.log_le_log (Real.exp_pos R) ((le_max_left _ _).trans hsx)
      have h := hC (Real.log (Real.sqrt x) : ℝ) (by simp) (by simp; exact Real.pi_pos.le)
        (by simpa using hRt)
      rw [Complex.ofReal_re, exp_neg_nat_mul_log_sqrt hx0, endSum] at h
      refine le_of_eq_of_le ?_ h
      congr 2
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show -(((s + 1 : ℕ) : ℂ) * ((Real.log (Real.sqrt x) : ℝ) : ℂ)) =
        ((-(((s + 1 : ℕ) : ℝ) * Real.log (Real.sqrt x)) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, exp_neg_nat_mul_log_sqrt hx0]
    · obtain ⟨C, hC⟩ := temmeF_bound_right hl N (δ := π / 4) (by positivity)
        (by linarith [Real.pi_pos])
      refine ⟨|C| + |temmeC N l|, 1, fun x hx => ?_⟩
      have hx0 : 0 < x := by linarith
      have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
      have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx
      have hsc : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
      have h := hC (Real.sqrt x : ℝ) hsc (by
        rw [Complex.arg_ofReal_of_nonneg hs0.le, abs_zero]; linarith [Real.pi_pos])
      rw [Complex.norm_real, Real.norm_of_nonneg hs0.le] at h
      have hK := lamK_ofReal_log hl0 hs0
      rw [incGammaRayIntegral_eq_temmeH (by simpa using hs0) hl0] at hK
      have hsumeq : ∑ s ∈ Finset.range N, ((temmeC s l : ℝ) : ℂ) *
          (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) =
          ∑ k ∈ Finset.range N, (temmeC k l : ℂ) / ((Real.sqrt x : ℝ) : ℂ) ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ => by
          rw [Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, div_eq_mul_inv]
      have hsplit : lamK l (Real.log (Real.sqrt x) : ℝ) -
          ∑ s ∈ Finset.range N, ((temmeC s l : ℝ) : ℂ) * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) =
          (temmeH (Real.sqrt x : ℝ) l - temmeE (Real.sqrt x : ℝ) (N + 1) l) +
            (temmeC N l : ℂ) / ((Real.sqrt x : ℝ) : ℂ) ^ (N + 1) := by
        rw [hK, hsumeq, temmeE_succ, temmeE]; ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0.le,
        Real.norm_eq_abs, add_mul, inv_pow]
      have hp : 0 < Real.sqrt x ^ (N + 1) := by positivity
      refine add_le_add ?_ (le_of_eq (by rw [div_eq_mul_inv]))
      refine h.trans ?_
      have h1 : C / Real.sqrt x ^ (N + 2) ≤ |C| / Real.sqrt x ^ (N + 2) :=
        div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
      refine h1.trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact inv_anti₀ hp (pow_le_pow_right₀ hs1 (by omega))
  exact congrFun hmain s

/-! ### `|ph a| ≤ π` -/

theorem lamK_conj (l : ℝ) (w : ℂ) : lamK l (starRingEnd ℂ w) = starRingEnd ℂ (lamK l w) := by
  simp only [lamK, map_mul, ← Complex.exp_conj, map_neg, map_add, Complex.conj_ofReal,
    ← incGammaUpperW_conj]

theorem endSum_conj {l : ℝ} (hl : 1 < l) (N : ℕ) (w : ℂ) :
    endSum hl N (starRingEnd ℂ w) = starRingEnd ℂ (endSum hl N w) := by
  simp only [endSum, endCoeff_eq, map_sum, map_mul, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal, map_natCast]

/-- **`Γ(a, λa)` for `|ph a| ≤ π`.** -/
theorem lamK_bound {l : ℝ} (hl : 1 < l) (N : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ π → R ≤ w.re →
      ‖lamK l w - endSum hl N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
  obtain ⟨C, R, hC⟩ := lamK_bound_pos hl N
  refine ⟨C, R, fun w hw hwR => ?_⟩
  rcases le_total 0 w.im with h0 | h0
  · exact hC w h0 (abs_le.1 hw).2 hwR
  · have h := hC (starRingEnd ℂ w) (by simp; linarith) (by simp; linarith [(abs_le.1 hw).1])
      (by simpa using hwR)
    rw [lamK_conj, endSum_conj, ← map_sub, Complex.norm_conj, Complex.conj_re] at h
    exact h

end Azurite.DLMF
