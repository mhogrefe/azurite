/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxWt

@[expose] public section

/-!
# A majorant for the variation integrands

If `H` is continuous on the cut plane and equals `f(ptC z)` with `f` of weight `−4` in both
gradings (as `ψ` and `ψA_k − A_k″` are), then on the closed sector `0 ≤ ph z ≤ π − δ`
(upper half-plane, real points in `(0, 1)`)
`|H(z)||ζ′(z)| ≤ K(1 + |log|z||)^{−5/3}/|z|` (`integrand_majorant`): `|ζ′|² = |1 − z²|/(|ζ||z|²)`,
`|H| ≤ C|ζ|^{−2}` and `|ζ|^{3/2} ≍ |z|` (far), `≍ log(1/|z|)` (near), compactness in between.
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real

namespace Azurite.DLMF

/-- `(1 + |log r|)^{−5/3}/r`. -/
noncomputable def majF (r : ℝ) : ℝ := (1 + |Real.log r|) ^ (-(5 / 3 : ℝ)) / r

theorem majF_pos {r : ℝ} (hr : 0 < r) : 0 < majF r := by unfold majF; positivity

theorem norm_deriv_zetaCut_sq {z : ℂ} (hz : z ∈ slitPlane) :
    ‖deriv zetaCut z‖ ^ 2 * ‖zetaCut z‖ * ‖z‖ ^ 2 = ‖1 - z ^ 2‖ := by
  have := congrArg norm (zetaCut_deriv_sq hz)
  simpa [norm_mul, norm_pow] using this

/-- `x^{−5/2} = (x^{3/2})^{−5/3}`. -/
theorem rpow_neg_five_halves {x : ℝ} (hx : 0 < x) :
    (x ^ 2)⁻¹ * Real.sqrt (1 / x) = (x ^ (3 / 2 : ℝ)) ^ (-(5 / 3 : ℝ)) := by
  have e1 : Real.sqrt (1 / x) = x ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have e2 : (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by rw [Real.rpow_neg hx.le, Real.rpow_two]
  rw [e1, e2, ← Real.rpow_add hx, ← Real.rpow_mul hx.le]; norm_num

/-- `r^{−5/3} ≤ (7/2)^{5/3} majF(r)` for `r ≥ 1`. -/
theorem far_rpow_le {r : ℝ} (hr : 1 ≤ r) :
    r ^ (-(5 / 3 : ℝ)) ≤ (7 / 2 : ℝ) ^ (5 / 3 : ℝ) * majF r := by
  have hr0 : 0 < r := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have h25 : 1 ≤ r ^ (2 / 5 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have hl := Real.log_le_rpow_div hr0.le (by norm_num : (0 : ℝ) < 2 / 5)
  have h1 : 1 + Real.log r ≤ 7 / 2 * r ^ (2 / 5 : ℝ) := by
    have : r ^ (2 / 5 : ℝ) / (2 / 5) = 5 / 2 * r ^ (2 / 5 : ℝ) := by ring
    linarith
  set A := (1 + Real.log r) ^ (5 / 3 : ℝ)
  have hA0 : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hA : A ≤ (7 / 2 : ℝ) ^ (5 / 3 : ℝ) * r ^ (2 / 3 : ℝ) := by
    calc A ≤ (7 / 2 * r ^ (2 / 5 : ℝ)) ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h1 (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le]; norm_num
  have hc : 0 < (7 / 2 : ℝ) ^ (5 / 3 : ℝ) := by positivity
  have hr23 : 0 < r ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have e1 : r ^ (-(5 / 3 : ℝ)) = (r ^ (2 / 3 : ℝ) * r)⁻¹ := by
    rw [Real.rpow_neg hr0.le, show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.rpow_add hr0,
      Real.rpow_one]
  rw [majF, abs_of_nonneg hlog, e1, Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + Real.log r)]
  rw [show (7 / 2 : ℝ) ^ (5 / 3 : ℝ) * (A⁻¹ / r) = (7 / 2 : ℝ) ^ (5 / 3 : ℝ) / (A * r) by
    field_simp]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hA hr0.le]

/-- `L^{−5/3} ≤ 2^{5/3}(1 + L)^{−5/3}` for `L ≥ 1`. -/
theorem near_rpow_le {L : ℝ} (hL : 1 ≤ L) :
    L ^ (-(5 / 3 : ℝ)) ≤ (2 : ℝ) ^ (5 / 3 : ℝ) * (1 + L) ^ (-(5 / 3 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  calc L ^ (-(5 / 3 : ℝ)) ≤ ((1 + L) / 2) ^ (-(5 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    _ = _ := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]

/-- **The majorant.** -/
theorem integrand_majorant {H : ℂ → ℂ} (hH : ContinuousOn H slitPlane) {f : UfPoly}
    (hf1 : UfWt (-3) (-4) f) (hf2 : UfWt 0 (-4) (ufPi f))
    (hHf : ∀ z, UpPt z → H z = aeval (R := ℝ) (ptC z) f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z → arg z ≤ π - δ →
      ‖H z‖ * ‖deriv zetaCut z‖ ≤ K * majF ‖z‖ := by
  obtain ⟨Cf, hCf, hfar⟩ := norm_aeval_ptC_far hf1
  obtain ⟨Cn, hCn, hnear⟩ := norm_aeval_ptC_near hf2
  -- the compact middle
  set Ks := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * cexp ((p.2 : ℂ) * I)) ''
    (Icc (Real.exp (-16)) 10000 ×ˢ Icc 0 (π - δ))
  have hKc : IsCompact Ks := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKs : Ks ⊆ slitPlane := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hr.1
    rw [mem_slitPlane_iff]
    rcases hθ.1.eq_or_lt with h0 | h0
    · left; show 0 < ((r : ℂ) * cexp ((θ : ℂ) * I)).re
      have hθ0 : θ = 0 := h0.symm
      rw [hθ0]; simp [hr0]
    · right
      simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      exact (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hθ.2]))).ne'
  have hcont : ContinuousOn (fun z => ‖H z‖ * ‖deriv zetaCut z‖) Ks :=
    ((hH.norm.mul (differentiableOn_zetaCut.deriv isOpen_slitPlane).continuousOn.norm)).mono hKs
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  set m₀ : ℝ := (27 : ℝ) ^ (-(5 / 3 : ℝ)) / 10000
  have hm₀ : 0 < m₀ := by positivity
  set c43 : ℝ := (4 / 3 : ℝ) ^ (5 / 3 : ℝ)
  set Kf := Cf * √2 * c43 * (7 / 2 : ℝ) ^ (5 / 3 : ℝ)
  set Kn := Cn * √2 * c43 * (2 : ℝ) ^ (5 / 3 : ℝ)
  have hKf : 0 ≤ Kf := by positivity
  have hKn : 0 ≤ Kn := by positivity
  refine ⟨Kf + Kn + |M| / m₀, by positivity, fun z hz harg => ?_⟩
  have hz0 := hz.ne_zero
  have hs := hz.mem_slitPlane
  set r := ‖z‖
  have hr0 : 0 < r := norm_pos_iff.2 hz0
  have hmaj := majF_pos hr0
  have hζ0 : 0 < ‖zetaCut z‖ := norm_pos_iff.2 hz.zetaCut_ne_zero
  set X := ‖zetaCut z‖ ^ (3 / 2 : ℝ)
  have hX : X = 3 / 2 * ‖phiC z‖ := norm_zetaCut_rpow hz
  have hX0 : 0 < X := Real.rpow_pos_of_pos hζ0 _
  have hkey := rpow_neg_five_halves hζ0
  have hd2 := norm_deriv_zetaCut_sq hs
  have hd : ‖deriv zetaCut z‖ = Real.sqrt (‖1 - z ^ 2‖ / (‖zetaCut z‖ * r ^ 2)) := by
    rw [← Real.sqrt_sq (norm_nonneg (deriv zetaCut z))]
    congr 1; field_simp; linarith
  have hHz : ‖H z‖ = ‖aeval (R := ℝ) (ptC z) f‖ := by rw [hHf z hz]
  have h43 : ∀ y : ℝ, 0 < y → (3 / 4 * y) ^ (-(5 / 3 : ℝ)) = c43 * y ^ (-(5 / 3 : ℝ)) := by
    intro y hy
    rw [Real.mul_rpow (by norm_num) hy.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ← Real.inv_rpow (by norm_num)]
    norm_num; left; rfl
  rcases le_or_gt 10000 r with hfr | hfr
  · -- far
    obtain ⟨hφ1, _⟩ := norm_phiC_far hfr
    have hH := hfar z hz hfr
    have h1z : ‖1 - z ^ 2‖ ≤ 2 * r ^ 2 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_one, norm_pow]; nlinarith
    have hdz : ‖deriv zetaCut z‖ ≤ √2 * Real.sqrt (1 / ‖zetaCut z‖) := by
      rw [hd, ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      field_simp; nlinarith
    have hXr : 3 / 4 * r ≤ X := by rw [hX]; linarith
    have hXp : X ^ (-(5 / 3 : ℝ)) ≤ c43 * r ^ (-(5 / 3 : ℝ)) := by
      rw [← h43 r hr0]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hXr (by norm_num)
    have hr1 := far_rpow_le (show 1 ≤ r by linarith)
    calc ‖H z‖ * ‖deriv zetaCut z‖ ≤ Cf * (‖zetaCut z‖ ^ 2)⁻¹ * (√2 * Real.sqrt (1 / ‖zetaCut z‖)) := by
          rw [hHz]; gcongr
      _ = Cf * √2 * X ^ (-(5 / 3 : ℝ)) := by rw [← hkey]; ring
      _ ≤ Cf * √2 * (c43 * ((7 / 2 : ℝ) ^ (5 / 3 : ℝ) * majF r)) := by
          gcongr; exact hXp.trans (by gcongr)
      _ = Kf * majF r := by ring
      _ ≤ (Kf + Kn + |M| / m₀) * majF r := by gcongr; linarith [show 0 ≤ |M| / m₀ by positivity]
  rcases le_or_gt r (Real.exp (-16)) with hnr | hnr
  · -- near
    obtain ⟨hφ1, _⟩ := norm_phiC_near hz0 hnr
    have hH := hnear z hz hnr
    set L := -Real.log r
    have hL : 16 ≤ L := by
      have := Real.log_le_log hr0 hnr; rw [Real.log_exp] at this; simp only [L]; linarith
    have hr1 : r ≤ 1 := hnr.trans (by rw [Real.exp_le_one_iff]; norm_num)
    have h1z : ‖1 - z ^ 2‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_one, norm_pow]; nlinarith
    have e : Real.sqrt (2 / (‖zetaCut z‖ * r ^ 2)) = √2 * Real.sqrt (1 / ‖zetaCut z‖) / r := by
      rw [show 2 / (‖zetaCut z‖ * r ^ 2) = 2 * (1 / ‖zetaCut z‖) / r ^ 2 by field_simp,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr0.le, Real.sqrt_mul (by norm_num)]
    have hdz : ‖deriv zetaCut z‖ ≤ √2 * Real.sqrt (1 / ‖zetaCut z‖) / r := by
      rw [hd, ← e]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h1z (by positivity))
    have hXr : 3 / 4 * L ≤ X := by rw [hX]; linarith
    have hXp : X ^ (-(5 / 3 : ℝ)) ≤ c43 * ((2 : ℝ) ^ (5 / 3 : ℝ) * (1 + L) ^ (-(5 / 3 : ℝ))) := by
      calc X ^ (-(5 / 3 : ℝ)) ≤ (3 / 4 * L) ^ (-(5 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hXr (by norm_num)
        _ = c43 * L ^ (-(5 / 3 : ℝ)) := h43 L (by linarith)
        _ ≤ _ := by gcongr; exact near_rpow_le (by linarith)
    have hmajr : majF r = (1 + L) ^ (-(5 / 3 : ℝ)) / r := by
      simp only [majF, L]; rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
    calc ‖H z‖ * ‖deriv zetaCut z‖ ≤ Cn * (‖zetaCut z‖ ^ 2)⁻¹ *
          (√2 * Real.sqrt (1 / ‖zetaCut z‖) / r) := by rw [hHz]; gcongr
      _ = Cn * √2 * X ^ (-(5 / 3 : ℝ)) / r := by rw [← hkey]; ring
      _ ≤ Cn * √2 * (c43 * ((2 : ℝ) ^ (5 / 3 : ℝ) * (1 + L) ^ (-(5 / 3 : ℝ)))) / r := by gcongr
      _ = Kn * majF r := by rw [hmajr]; ring
      _ ≤ (Kf + Kn + |M| / m₀) * majF r := by gcongr; linarith [show 0 ≤ |M| / m₀ by positivity]
  · -- middle
    have hzK : z ∈ Ks := by
      refine ⟨⟨r, arg z⟩, ⟨⟨hnr.le, hfr.le⟩, ⟨?_, harg⟩⟩, ?_⟩
      · rcases hz with h | ⟨h0, _, _⟩
        · exact Complex.arg_nonneg_iff.2 h.le
        · exact Complex.arg_nonneg_iff.2 h0.ge
      · exact Complex.norm_mul_exp_arg_mul_I z
    have hb : ‖H z‖ * ‖deriv zetaCut z‖ ≤ |M| := by
      have := hM z hzK
      rw [Real.norm_of_nonneg (by positivity)] at this
      exact this.trans (le_abs_self M)
    have hm : m₀ ≤ majF r := by
      have hlog1 : -16 ≤ Real.log r := by
        have := Real.log_le_log (Real.exp_pos _) hnr.le; rwa [Real.log_exp] at this
      have hlog2 : Real.log r ≤ 16 := by
        have : r ≤ Real.exp 16 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have : (10000 : ℝ) ≤ Real.exp 16 := by
            rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
            calc (10000 : ℝ) ≤ 2 ^ 16 := by norm_num
              _ ≤ Real.exp 1 ^ 16 := by gcongr
          linarith
        have := Real.log_le_log hr0 this; rwa [Real.log_exp] at this
      have habs : 1 + |Real.log r| ≤ 27 := by have := abs_le.2 ⟨hlog1, hlog2⟩; linarith
      exact div_le_div₀ (by positivity)
        (Real.rpow_le_rpow_of_nonpos (by positivity) habs (by norm_num)) hr0 hfr.le
    calc ‖H z‖ * ‖deriv zetaCut z‖ ≤ |M| := hb
      _ = |M| / m₀ * m₀ := by field_simp
      _ ≤ |M| / m₀ * majF r := by gcongr
      _ ≤ (Kf + Kn + |M| / m₀) * majF r := by gcongr; linarith

end Azurite.DLMF
