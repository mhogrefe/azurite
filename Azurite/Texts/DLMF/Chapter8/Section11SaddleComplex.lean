/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11RayPhase

@[expose] public section

/-!
# §8.11(v): `Γ(z + 1, z)` for complex `z`, `|ph z| ≤ π`

`saddleG w = Γ(z + 1, z) z^{−z−1} e^{z}` at `z = e^w` on the Riemann surface of the logarithm.
For `|ℑw + ω| < π/2` it is `∫ e^{−z p₁(t)} dt` along the ray `ph t = ω`
(`saddleG_eq_laplaceContour`), `p₁(t) = t − ln(1 + t)`, with a saddle point at `t = 0`.
Laplace's method on the ray `ph t = −φ` (`dlmf_2_4_12`, `saddleRayContour`) needs
`cos(θ − 2φ) > 0` and `cos(θ − φ) ≥ 0`, `θ = ph z`; the rays `φ = 0, 3π/8, 9π/16, 5π/8` cover
`0 ≤ ph z ≤ π` (`saddleG_bound_ray`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

theorem saddleSetup : UnifSetup 0 0 2 1 saddleP where
  μ_pos := two_pos
  ρ_pos := one_pos
  differentiableOn := differentiableOn_saddleP
  P_a := by rw [saddleP_zero]; simp
  P_ne := by rw [saddleP_zero]; norm_num

theorem brPow_two (ω : ℝ) {t : ℂ} (ht : t ≠ 0) : brPow ω ((2 : ℝ) : ℂ) t = t ^ 2 := by
  rw [brPow, show ((2 : ℝ) : ℂ) * logBr ω t = logBr ω t + logBr ω t by push_cast; ring,
    Complex.exp_add, exp_logBr ht]
  ring

/-- **The hypotheses of §2.4(iii) for `p₁` on the ray `ph t = ω`**, `θ₁ ≤ ph z ≤ θ₂`, when
`cos(θ + 2ω) ≥ κ₀ > 0` and `cos(θ + ω) ≥ 0` there. -/
theorem saddleRayContour {ω θ₁ θ₂ κ₀ : ℝ} (hω : |ω| < π) (θ_lt : θ₂ - θ₁ < π)
    (θ₁_gt : -π < θ₁) (θ₂_le : θ₂ ≤ π) (θ_le : θ₁ ≤ θ₂) (hκ : 0 < κ₀)
    (hc2 : ∀ θ ∈ Icc θ₁ θ₂, κ₀ ≤ Real.cos (θ + 2 * ω))
    (hc1 : ∀ θ ∈ Icc θ₁ θ₂, 0 ≤ Real.cos (θ + ω))
    (branch₁ : |θ₁ + 2 * ω| < π / 2) (branch₂ : |θ₂ + 2 * ω| < π / 2) :
    LaplaceContour (rayPhase 1) (fun _ => 1) (rayPath ω) (rayPath' ω) 1 0 ω raySlit saddleP
      (fun _ => 1) 1 2 0 1 (π / 2) θ₁ θ₂ (3 / κ₀) := by
  have hG : ∀ θ ∈ Icc θ₁ θ₂, ∀ r : ℝ, 0 ≤ r →
      κ₀ * (Real.log (1 + r) - r / (1 + r)) ≤ (cexp (θ * I) * rayPhase 1 (r * cexp (ω * I))).re := by
    intro θ hθ r hr
    refine ray_growth_log (G := fun r : ℝ => (cexp (θ * I) * rayPhase 1 (r * cexp (ω * I))).re)
      (by simp [rayPhase_zero]) (fun x hx => hasDerivAt_rayPhase_re 1 θ hω hx) (fun x hx => ?_) hr
    have hN : 0 < 1 + 2 * x * Real.cos ω + x ^ 2 := by
      rw [← norm_one_add_polar_sq]
      exact pow_pos (norm_pos_iff.2 (slitPlane_ne_zero (one_add_polar_mem_slitPlane hω hx))) 2
    have hNle : 1 + 2 * x * Real.cos ω + x ^ 2 ≤ (1 + x) ^ 2 := by
      nlinarith [Real.cos_le_one ω]
    have hid : Real.cos (θ + 2 * ω) + Real.cos θ = 2 * Real.cos (θ + ω) * Real.cos ω := by
      rw [Real.cos_add θ (2 * ω), Real.cos_add θ ω, Real.cos_two_mul, Real.sin_two_mul]
      ring
    have hval : (1 : ℝ) * Real.cos (θ + ω) -
        (Real.cos (θ + ω) + x * Real.cos θ) / (1 + 2 * x * Real.cos ω + x ^ 2) =
        x * (Real.cos (θ + 2 * ω) + x * Real.cos (θ + ω)) / (1 + 2 * x * Real.cos ω + x ^ 2) := by
      rw [one_mul, eq_div_iff hN.ne', sub_mul, div_mul_cancel₀ _ hN.ne']
      linear_combination (-x) * hid
    rw [hval]
    have h2 := hc2 θ hθ
    have h1 := hc1 θ hθ
    calc κ₀ * x / (1 + x) ^ 2 ≤ κ₀ * x / (1 + 2 * x * Real.cos ω + x ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hN hNle
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hN.le
          nlinarith [mul_nonneg hx h1, mul_nonneg hx (mul_nonneg hx h1)]
  refine rayLaplaceContour (κ := κ₀) (κ' := κ₀) (Cq := 1) hω (differentiableOn_rayPhase 1)
    (differentiableOn_const _) saddleSetup (differentiableOn_const _) (by positivity) le_rfl
    (rayPhase_zero 1) (fun t ht _ => ?_) (fun _ _ _ => rfl) θ_lt θ₁_gt θ₂_le θ_le hκ
    (fun θ hθ r hr => ?_) (fun θ hθ r hr => ?_) (fun r _ => by simp) (by simpa using branch₁)
    (by simpa using branch₂)
  · rw [brPow_two ω ht.1]; exact saddleP_of_ne ht.1
  · exact lt_of_lt_of_le (mul_pos hκ (log_one_add_sub_pos hr)) (hG θ hθ r hr.le)
  · refine le_trans ?_ (hG θ hθ r hr.le)
    have : r / (1 + r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith

/-- `Γ(z + 1, z) z^{−z−1} e^z` at `z = e^w`. -/
noncomputable def saddleG (w : ℂ) : ℂ :=
  incGammaUpperW (cexp w + 1) w * cexp (-((cexp w + 1) * w)) * cexp (cexp w)

/-- `saddleG` as the integral along the ray `ph t = ω`. -/
theorem saddleG_eq_laplaceContour {ω : ℝ} (hω : |ω| < π) {w : ℂ} (hw : |w.im + ω| < π / 2) :
    saddleG w = laplaceContour (rayPhase 1) (fun _ => 1) (rayPath ω) (rayPath' ω) 1 (cexp w) := by
  rw [laplaceContour_rayPath, saddleG, incGammaUpperW_eq_rayInt hω _ hw]
  have h1 : cexp ((cexp w + 1) * w) * cexp (-((cexp w + 1) * w)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : cexp (-cexp w) * cexp (cexp w) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcongr : rayInt ω (cexp w + 1) (cexp w) =
      ∫ r in Ioi (0 : ℝ), rotRay (fun t => cexp (-(cexp w * rayPhase 1 t)) * 1) ω r := by
    unfold rayInt
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hne : 1 + (r : ℂ) * cexp (ω * I) ≠ 0 :=
      slitPlane_ne_zero (one_add_polar_mem_slitPlane hω (le_of_lt hr))
    simp only [rotRay, rayF, rayPhase, mul_one, ofReal_one, one_mul]
    rw [add_sub_cancel_right, cpow_def_of_ne_zero hne, ← Complex.exp_add]
    congr 2
    ring
  rw [← hcongr]
  linear_combination (rayInt ω (cexp w + 1) (cexp w)) * (cexp (-cexp w) * cexp (cexp w) * h1 + h2)

/-- The coefficients `Γ((s+1)/2) bₛ` of the expansion of `saddleG`. -/
noncomputable def saddleGCoeff (s : ℕ) : ℂ :=
  Complex.Gamma (watsonExpC 1 2 s) * laplaceCoeff saddleSetup 1 (fun _ => 1) s

theorem cpow_exp_neg_watson {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) (s : ℕ) :
    cexp w ^ (-watsonExpC 1 2 s) = cexp (-(watsonExpC 1 2 s * w)) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero w), Complex.log_exp h1 h2]
  congr 1; ring

theorem watsonExpC_one_two (s : ℕ) : watsonExpC 1 2 s = (((s + 1 : ℕ) : ℝ) / 2 : ℝ) := by
  rw [watsonExpC]; push_cast; ring

/-- **The expansion of `saddleG` from the ray `ph t = −φ`**, for
`2φ − 3π/8 ≤ ℑw ≤ φ + 3π/8`, `0 ≤ φ ≤ 5π/8`. -/
theorem saddleG_bound_ray {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ ≤ 5 * π / 8) (N : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, 2 * φ - 3 * π / 8 ≤ w.im → w.im ≤ φ + 3 * π / 8 → R ≤ w.re →
      ‖saddleG w - ∑ s ∈ Finset.range N, saddleGCoeff s * cexp (-(watsonExpC 1 2 s * w))‖ ≤
        C * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) := by
  have hπ := Real.pi_pos
  have hκ : 0 < Real.cos (3 * π / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : ∀ x : ℝ, |x| ≤ 3 * π / 8 → Real.cos (3 * π / 8) ≤ Real.cos x := fun x hx => by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hx
  have hω : |(-φ)| < π := by rw [abs_neg, abs_of_nonneg hφ0]; linarith
  have hLC := saddleRayContour (ω := -φ) (θ₁ := 2 * φ - 3 * π / 8) (θ₂ := φ + 3 * π / 8)
    (κ₀ := Real.cos (3 * π / 8)) hω (by linarith) (by linarith) (by linarith) (by linarith) hκ
    (fun θ hθ => hcos _ (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩))
    (fun θ hθ => hκ.le.trans (hcos _ (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)))
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨K, hK⟩ := (LaplaceContour.dlmf_2_4_12 hLC).2 N
  rw [eventually_map, Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hK
  obtain ⟨R₀, -, hR₀⟩ := hK
  refine ⟨K, Real.log (max R₀ 0 + 1), fun w h1 h2 hR => ?_⟩
  have him1 : -π < w.im := by linarith
  have him2 : w.im ≤ π := by linarith
  have harg : arg (cexp w) = w.im := by
    rw [← Complex.log_im, Complex.log_exp him1 him2]
  have hnorm : ‖cexp w‖ = Real.exp w.re := Complex.norm_exp w
  have hbig : cexp w ∈ (Metric.closedBall (0 : ℂ) R₀)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
    have : max R₀ 0 + 1 ≤ Real.exp w.re := by
      rw [← Real.exp_log (show 0 < max R₀ 0 + 1 by positivity)]
      exact Real.exp_le_exp.2 hR
    linarith [le_max_left R₀ 0]
  have h := hR₀ hbig (show 2 * φ - 3 * π / 8 ≤ arg (cexp w) ∧ arg (cexp w) ≤ φ + 3 * π / 8 by
    rw [harg]; exact ⟨h1, h2⟩)
  have hrep := saddleG_eq_laplaceContour hω (w := w) (abs_lt.2 ⟨by linarith, by linarith⟩)
  simp only [rayPhase_zero, mul_zero, Complex.exp_zero, one_mul] at h
  rw [← hrep] at h
  have hsum : ∑ s ∈ Finset.range N, Complex.Gamma (watsonExpC 1 2 s) *
      laplaceCoeff hLC.uset 1 (fun _ => 1) s * cexp w ^ (-watsonExpC 1 2 s) =
      ∑ s ∈ Finset.range N, saddleGCoeff s * cexp (-(watsonExpC 1 2 s * w)) :=
    Finset.sum_congr rfl fun s _ => by rw [cpow_exp_neg_watson him1 him2, saddleGCoeff]
  rw [hsum, cpow_exp_neg_watson him1 him2, norm_div, Complex.norm_exp] at h
  have hre : (-(watsonExpC 1 2 N * w)).re = -(((N + 1 : ℕ) : ℝ) / 2 * w.re) := by
    rw [watsonExpC_one_two, neg_re, re_ofReal_mul]
  rw [hre, div_le_iff₀ (Real.exp_pos _)] at h
  exact h

/-! ### Conjugation symmetry -/

theorem eiF_conj (p v : ℂ) : eiF (starRingEnd ℂ p) (starRingEnd ℂ v) = starRingEnd ℂ (eiF p v) := by
  simp only [eiF, map_mul, ← Complex.exp_conj, map_neg, map_sub, map_one]

/-- `eiP (p̄) (w̄) = conj (eiP p w)`. -/
theorem eiP_conj (p w : ℂ) : eiP (starRingEnd ℂ p) (starRingEnd ℂ w) = starRingEnd ℂ (eiP p w) := by
  set g : ℂ → ℂ := fun w => starRingEnd ℂ (eiP (starRingEnd ℂ p) (starRingEnd ℂ w)) - eiP p w
    with hg
  have hd : ∀ w, HasDerivAt g 0 w := by
    intro w
    have h1 := (hasDerivAt_eiP (starRingEnd ℂ p) (starRingEnd ℂ w)).conj_conj
    rw [Complex.conj_conj] at h1
    have h2 := h1.sub (hasDerivAt_eiP p w)
    refine h2.congr_deriv ?_
    rw [map_neg, eiF_conj, Complex.conj_conj]; ring
  have hconst : ∀ w, g w = g 0 := fun w =>
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) w 0
  have hlim : Tendsto (fun x : ℝ => g x) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_conj.tendsto 0).comp (tendsto_eiP_atTop (starRingEnd ℂ p))
    have h2 := h1.sub (tendsto_eiP_atTop p)
    simp only [map_zero, sub_zero] at h2
    refine h2.congr fun x => ?_
    simp [hg, Function.comp_apply, Complex.conj_ofReal]
  have h0 : g 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x : ℝ => (hconst x).symm) hlim
  have hw := hconst w
  rw [h0, hg] at hw
  simp only [sub_eq_zero] at hw
  rw [← hw, Complex.conj_conj]

theorem incGammaUpperW_conj (a w : ℂ) :
    incGammaUpperW (starRingEnd ℂ a) (starRingEnd ℂ w) = starRingEnd ℂ (incGammaUpperW a w) := by
  rw [incGammaUpperW, incGammaUpperW, ← eiP_conj, map_sub, map_one]

theorem saddleG_conj (w : ℂ) : saddleG (starRingEnd ℂ w) = starRingEnd ℂ (saddleG w) := by
  simp only [saddleG, map_mul, ← Complex.exp_conj, map_neg, map_add, map_one,
    ← incGammaUpperW_conj]

/-! ### Uniqueness of the coefficients -/

/-- Two expansions in powers of `x^{−1/2}` of the same function have the same coefficients. -/
theorem coeff_unique_sqrt {f : ℝ → ℂ} {c c' : ℕ → ℂ}
    (h : ∀ N : ℕ, ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖f x - ∑ s ∈ Finset.range N, c s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ)‖ ≤
        C * (Real.sqrt x)⁻¹ ^ (N + 1))
    (h' : ∀ N : ℕ, ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖f x - ∑ s ∈ Finset.range N, c' s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ)‖ ≤
        C * (Real.sqrt x)⁻¹ ^ (N + 1)) : c = c' := by
  funext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    obtain ⟨C, X, hC⟩ := h (N + 1)
    obtain ⟨C', X', hC'⟩ := h' (N + 1)
    have hy : Tendsto (fun x : ℝ => (C + C') * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (C + C')
    have hle : ∀ᶠ x : ℝ in atTop, ‖c N - c' N‖ ≤ (C + C') * (Real.sqrt x)⁻¹ := by
      filter_upwards [eventually_ge_atTop X, eventually_ge_atTop X', eventually_gt_atTop 0]
        with x hx hx' hx0
      have h1 := hC x hx
      have h2 := hC' x hx'
      have hy0 : 0 < (Real.sqrt x)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hx0)
      rw [Finset.sum_range_succ] at h1 h2
      have hsum : ∑ s ∈ Finset.range N, c s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) =
          ∑ s ∈ Finset.range N, c' s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun s hs => by rw [ih s (Finset.mem_range.1 hs)]
      rw [hsum] at h1
      have h3 : ‖(c N - c' N) * (((Real.sqrt x)⁻¹ ^ (N + 1) : ℝ) : ℂ)‖ ≤
          (C + C') * (Real.sqrt x)⁻¹ ^ (N + 1 + 1) := by
        have := norm_sub_le_norm_sub_add_norm_sub
          (∑ s ∈ Finset.range N, c' s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) +
            c' N * (((Real.sqrt x)⁻¹ ^ (N + 1) : ℝ) : ℂ)) (f x)
          (∑ s ∈ Finset.range N, c' s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) +
            c N * (((Real.sqrt x)⁻¹ ^ (N + 1) : ℝ) : ℂ))
        rw [norm_sub_rev _ (f x)] at this
        calc _ = ‖(∑ s ∈ Finset.range N, c' s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) +
              c' N * (((Real.sqrt x)⁻¹ ^ (N + 1) : ℝ) : ℂ)) -
              (∑ s ∈ Finset.range N, c' s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) +
              c N * (((Real.sqrt x)⁻¹ ^ (N + 1) : ℝ) : ℂ))‖ := by
              rw [← norm_neg]; congr 1; ring
          _ ≤ _ := this.trans (by linarith)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_succ _ (N + 1),
        ← mul_assoc] at h3
      have hp : 0 < (Real.sqrt x)⁻¹ ^ (N + 1) := by positivity
      rw [show (C + C') * (Real.sqrt x)⁻¹ ^ (N + 1) * (Real.sqrt x)⁻¹ =
        (C + C') * (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ ^ (N + 1) by ring] at h3
      exact le_of_mul_le_mul_right h3 hp
    have := ge_of_tendsto hy hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-! ### The coefficients are Stirling's `aₛ` -/

theorem saddleG_ofReal_log {x : ℝ} (hx : 0 < x) :
    saddleG (Real.log x : ℝ) = (laplaceRight x : ℂ) := by
  have hxs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have hexp : cexp ((Real.log x : ℝ) : ℂ) = x := by
    rw [← Complex.ofReal_exp, Real.exp_log hx]
  have h1 := incGammaUpperW_log ((x : ℂ) + 1) hxs
  rw [← Complex.ofReal_log hx.le] at h1
  rw [saddleG, hexp, h1, show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
    incGammaUpper_ofReal _ hx.le, incGammaUpperR_self_add_one hx, ← laplaceRight,
    ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.rpow_def_of_pos hx]
  congr 1
  have e1 : Real.exp (Real.log x * (x + 1)) * Real.exp (-((x + 1) * Real.log x)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have e2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  linear_combination laplaceRight x * (Real.exp (-x) * Real.exp x * e1 + e2)

theorem exp_neg_half_mul_log {x : ℝ} (hx : 0 < x) (s : ℕ) :
    Real.exp (-(((s + 1 : ℕ) : ℝ) / 2 * Real.log x)) = (Real.sqrt x)⁻¹ ^ (s + 1) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    Real.rpow_def_of_pos hx]
  congr 1
  push_cast
  ring

/-- `Γ((s+1)/2) aₛ`, `aₛ` the coefficients of 5.11.6. -/
noncomputable def saddleA (s : ℕ) : ℝ := Real.Gamma (((s + 1 : ℕ) : ℝ) / 2) * stirlingA s

theorem saddleGCoeff_eq (s : ℕ) : saddleGCoeff s = (saddleA s : ℂ) := by
  have hmain : saddleGCoeff = fun s => ((saddleA s : ℝ) : ℂ) := by
    refine coeff_unique_sqrt (f := fun x => (laplaceRight x : ℂ)) (fun N => ?_) (fun N => ?_)
    · obtain ⟨C, R, hC⟩ := saddleG_bound_ray (φ := 0) le_rfl (by positivity) N
      refine ⟨C, max (Real.exp R) 1, fun x hx => ?_⟩
      have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_of_max_le_right hx)
      have hR : R ≤ Real.log x := by
        rw [← Real.log_exp R]; exact Real.log_le_log (Real.exp_pos R) (le_of_max_le_left hx)
      have h := hC (Real.log x : ℝ) (by simp; linarith [Real.pi_pos])
        (by simp; linarith [Real.pi_pos]) (by simpa using hR)
      rw [saddleG_ofReal_log hx0, Complex.ofReal_re, exp_neg_half_mul_log hx0] at h
      refine le_of_eq_of_le ?_ h
      congr 2
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [watsonExpC_one_two, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        exp_neg_half_mul_log hx0]
    · obtain ⟨C, X, hX, hC⟩ := laplace_bound laplace_right N
      refine ⟨C, X, fun x hx => ?_⟩
      have hx0 : 0 < x := lt_of_lt_of_le hX hx
      have h := hC x hx
      rw [laplace_right_ofReal, rpow_neg_half_succ hx0, ← inv_pow] at h
      refine le_of_eq_of_le ?_ h
      congr 2
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [rpow_neg_half_succ hx0, ← inv_pow, laplaceCoeff_neg_one, saddleA, watsonExp]
      push_cast
      ring_nf
  exact congrFun hmain s

/-- The partial sum `∑_{s<N} Γ((s+1)/2) aₛ z^{−(s+1)/2}` at `z = e^w`. -/
noncomputable def saddleSum (N : ℕ) (w : ℂ) : ℂ :=
  ∑ s ∈ Finset.range N, (saddleA s : ℂ) * cexp (-((((s + 1 : ℕ) : ℝ) / 2 : ℝ) * w))

theorem saddleSum_conj (N : ℕ) (w : ℂ) :
    saddleSum N (starRingEnd ℂ w) = starRingEnd ℂ (saddleSum N w) := by
  simp only [saddleSum, map_sum, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]

/-- **`Γ(z + 1, z)` for `|ph z| ≤ π`**:
`Γ(z + 1, z) z^{−z−1} e^z = ∑_{s<N} Γ((s+1)/2) aₛ z^{−(s+1)/2} + O(z^{−(N+1)/2})` uniformly on
`|ℑw| ≤ π`, `z = e^w`. -/
theorem saddleG_bound (N : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ π → R ≤ w.re →
      ‖saddleG w - saddleSum N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) := by
  have hπ := Real.pi_pos
  obtain ⟨C1, R1, h1⟩ := saddleG_bound_ray (φ := 0) le_rfl (by positivity) N
  obtain ⟨C2, R2, h2⟩ := saddleG_bound_ray (φ := 3 * π / 8) (by positivity) (by linarith) N
  obtain ⟨C3, R3, h3⟩ := saddleG_bound_ray (φ := 9 * π / 16) (by positivity) (by linarith) N
  obtain ⟨C4, R4, h4⟩ := saddleG_bound_ray (φ := 5 * π / 8) (by positivity) le_rfl N
  have hsum : ∀ w : ℂ, ∑ s ∈ Finset.range N, saddleGCoeff s * cexp (-(watsonExpC 1 2 s * w)) =
      saddleSum N w := fun w =>
    Finset.sum_congr rfl fun s _ => by rw [saddleGCoeff_eq, watsonExpC_one_two]
  simp only [hsum] at h1 h2 h3 h4
  set C := max (max C1 C2) (max C3 C4) with hC
  set R := max (max R1 R2) (max R3 R4) with hR
  have hpos : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ π → R ≤ w.re →
      ‖saddleG w - saddleSum N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) := by
    intro w hw0 hwπ hwR
    have hE := Real.exp_pos (-(((N + 1 : ℕ) : ℝ) / 2 * w.re))
    have hR1 : R1 ≤ w.re := ((le_max_left _ _).trans (le_max_left _ _)).trans hwR
    have hR2 : R2 ≤ w.re := ((le_max_right _ _).trans (le_max_left _ _)).trans hwR
    have hR3 : R3 ≤ w.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hwR
    have hR4 : R4 ≤ w.re := ((le_max_right _ _).trans (le_max_right _ _)).trans hwR
    have hC1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hC3 : C3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC4 : C4 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    rcases le_total w.im (3 * π / 8) with ha | ha
    · exact (h1 w (by linarith) (by linarith) hR1).trans (mul_le_mul_of_nonneg_right hC1 hE.le)
    rcases le_total w.im (3 * π / 4) with hb | hb
    · exact (h2 w (by linarith) (by linarith) hR2).trans (mul_le_mul_of_nonneg_right hC2 hE.le)
    rcases le_total w.im (15 * π / 16) with hc | hc
    · exact (h3 w (by linarith) (by linarith) hR3).trans (mul_le_mul_of_nonneg_right hC3 hE.le)
    · exact (h4 w (by linarith) (by linarith) hR4).trans (mul_le_mul_of_nonneg_right hC4 hE.le)
  refine ⟨C, R, fun w hw hwR => ?_⟩
  rcases le_total 0 w.im with h0 | h0
  · exact hpos w h0 (abs_le.1 hw).2 hwR
  · have h := hpos (starRingEnd ℂ w) (by simp; linarith) (by simp; linarith [(abs_le.1 hw).1])
      (by simpa using hwR)
    rw [saddleG_conj, saddleSum_conj, ← map_sub, Complex.norm_conj, Complex.conj_re] at h
    exact h

end Azurite.DLMF
