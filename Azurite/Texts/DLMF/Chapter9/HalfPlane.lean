/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# A representation on the right half-plane

The tool behind Nemes's error bounds for the Airy (Bessel) expansions and the phase functions
(G. Nemes, *Error bounds for the large-argument asymptotic expansions of the Hankel and Bessel
functions*, Acta Appl. Math. 150 (2017); *Proofs of two conjectures on the real zeros of the
cylinder and Airy functions*, SIAM J. Math. Anal. 53 (2021), proof of Theorem 2.1).

If `φ` is continuous on `ℜz ≥ 0`, holomorphic on `ℜz > 0` and `O(1/|z|)` there, then for
`ℜu > 0`

  `φ(u) = (u/π) ∫_{−∞}^{∞} φ(iy)/(u² + y²) dy`   (`halfPlane_repr`),

and, when `φ(z̄) = conj φ(z)`, `φ(u) = (2u/π) ∫_0^∞ ℜφ(iy)/(u² + y²) dy`
(`halfPlane_repr_re`).

Proof: Cauchy's theorem on the rectangles `[0, R] × [−R, R]`
(`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`) shows
`∫_ℝ g(iy) dy = 0` for `g` continuous on `ℜz ≥ 0`, holomorphic inside and `O(|z|⁻²)`
(`integral_imagAxis_eq_zero`). Apply it to the removable quotient
`(φ(t) − φ(u)·2u/(t + u))/(t − u)` and to `φ(t)/(t + u)`, and use
`∫_ℝ dy/(y² + u²) = π/u` (`integral_inv_csq_add_sq`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval ComplexConjugate

namespace Azurite.DLMF

/-- The closed right half-plane. -/
def closedRHP : Set ℂ := {z | 0 ≤ z.re}

/-- The open right half-plane. -/
def openRHP : Set ℂ := {z | 0 < z.re}

theorem isOpen_openRHP : IsOpen openRHP := isOpen_lt continuous_const continuous_re

theorem rhp_norm_ofReal_mul_I (y : ℝ) : ‖(y : ℂ) * I‖ = |y| := by
  rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- A function bounded by `K/|z|²` for `|z| ≥ R₀` on the imaginary axis, continuous there, is
integrable along it. -/
theorem integrable_imagAxis {g : ℂ → ℂ} {K R0 : ℝ} (hR0 : 0 < R0)
    (hc : Continuous fun y : ℝ => g (y * I))
    (hb : ∀ y : ℝ, R0 ≤ |y| → ‖g (y * I)‖ ≤ K / |y| ^ 2) :
    Integrable fun y : ℝ => g (y * I) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R0) (b := R0)).exists_bound_of_continuousOn
    hc.continuousOn
  set C := max (K * (1 + 1 / R0 ^ 2)) (M * (1 + R0 ^ 2)) with hC
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hy1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  rcases le_or_gt R0 |y| with h | h
  · have hK := hb y h
    have hy0 : 0 < |y| := lt_of_lt_of_le hR0 h
    have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hKn : 0 ≤ K := by
      have := (norm_nonneg _).trans hK
      have h2 : 0 < |y| ^ 2 := by positivity
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr h2)
    calc ‖g (y * I)‖ ≤ K / |y| ^ 2 := hK
      _ ≤ K * (1 + 1 / R0 ^ 2) * (1 + y ^ 2)⁻¹ := by
          rw [hy2, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have : R0 ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ hR0.le h 2
          have h1 : 1 + |y| ^ 2 ≤ (1 + 1 / R0 ^ 2) * |y| ^ 2 := by
            have h3 : 1 ≤ |y| ^ 2 / R0 ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
            have e : (1 + 1 / R0 ^ 2) * |y| ^ 2 = |y| ^ 2 + |y| ^ 2 / R0 ^ 2 := by ring
            linarith
          nlinarith
      _ ≤ C * (1 + y ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
  · have hM' := hM y ⟨by linarith [neg_abs_le y], le_of_lt (lt_of_le_of_lt (le_abs_self y) h)⟩
    have hMn : 0 ≤ M := (norm_nonneg _).trans hM'
    calc ‖g (y * I)‖ ≤ M := hM'
      _ ≤ M * (1 + R0 ^ 2) * (1 + y ^ 2)⁻¹ := by
          rw [mul_assoc, ← div_eq_mul_inv]
          have : y ^ 2 ≤ R0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
          have : 1 ≤ (1 + R0 ^ 2) / (1 + y ^ 2) := by rw [le_div_iff₀ hy1]; linarith
          nlinarith
      _ ≤ C * (1 + y ^ 2)⁻¹ := by gcongr; exact le_max_right _ _

/-- Integrability along the imaginary axis from the bounds of `integral_imagAxis_eq_zero`. -/
theorem integrable_imagAxis_of_rhp {g : ℂ → ℂ} {K R0 : ℝ} (hR0 : 0 < R0)
    (hc : ContinuousOn g closedRHP)
    (hb : ∀ z : ℂ, 0 ≤ z.re → R0 ≤ ‖z‖ → ‖g z‖ ≤ K / ‖z‖ ^ 2) :
    Integrable fun y : ℝ => g (y * I) :=
  integrable_imagAxis hR0 (hc.comp_continuous (by fun_prop) fun y => by simp [closedRHP])
    fun y hy => by
      have := hb (y * I) (by simp) (by rw [rhp_norm_ofReal_mul_I]; exact hy)
      rwa [rhp_norm_ofReal_mul_I] at this

/-- **Cauchy on the half-plane**: `∫_ℝ g(iy) dy = 0` for `g` continuous on `ℜz ≥ 0`, holomorphic
on `ℜz > 0` and bounded by `K/|z|²` for `|z| ≥ R₀`. -/
theorem integral_imagAxis_eq_zero {g : ℂ → ℂ} {K R0 : ℝ} (hR0 : 0 < R0)
    (hc : ContinuousOn g closedRHP) (hd : DifferentiableOn ℂ g openRHP)
    (hb : ∀ z : ℂ, 0 ≤ z.re → R0 ≤ ‖z‖ → ‖g z‖ ≤ K / ‖z‖ ^ 2) :
    ∫ y : ℝ, g (y * I) = 0 := by
  have hcI : Continuous fun y : ℝ => g (y * I) :=
    hc.comp_continuous (by fun_prop) fun y => by simp [closedRHP]
  have hint : Integrable fun y : ℝ => g (y * I) :=
    integrable_imagAxis hR0 hcI fun y hy => by
      have := hb (y * I) (by simp) (by rw [rhp_norm_ofReal_mul_I]; exact hy)
      rwa [rhp_norm_ofReal_mul_I] at this
  -- the rectangles
  have hrect : ∀ R : ℝ, R0 ≤ R → ‖I • ∫ y in (-R)..R, g (y * I)‖ ≤ 4 * |K| / R := by
    intro R hR
    have hRp : 0 < R := lt_of_lt_of_le hR0 hR
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
      (-(R : ℂ) * I) ((R : ℂ) + R * I)
      (hc.mono fun z hz => by
        rw [mem_reProdIm] at hz
        have h1 := hz.1
        have e1 : (-(R : ℂ) * I).re = 0 := by simp
        have e2 : ((R : ℂ) + R * I).re = R := by simp
        rw [e1, e2, uIcc_of_le hRp.le] at h1
        exact h1.1)
      (hd.mono fun z hz => by
        rw [mem_reProdIm] at hz
        have h1 := hz.1
        have e1 : (-(R : ℂ) * I).re = 0 := by simp
        have e2 : ((R : ℂ) + R * I).re = R := by simp
        rw [e1, e2, min_eq_left hRp.le] at h1
        exact h1.1)
    simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      neg_zero, add_re, add_zero, neg_im, mul_im, zero_add, add_im, ofReal_zero] at h
    have hside : ∀ t : ℂ, R ≤ ‖t‖ → 0 ≤ t.re → ‖g t‖ ≤ |K| / R ^ 2 := fun t ht hre => by
      have h1 := hb t hre (hR.trans ht)
      calc ‖g t‖ ≤ K / ‖t‖ ^ 2 := h1
        _ ≤ |K| / ‖t‖ ^ 2 := by gcongr; exact le_abs_self K
        _ ≤ |K| / R ^ 2 := by gcongr
    have hbot : ‖∫ x in (0 : ℝ)..R, g (x + -R * I)‖ ≤ |K| / R ^ 2 * |R - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hRp.le] at hx
        refine hside _ ?_ (by simpa using hx.1.le)
        calc R = |(x + -R * I : ℂ).im| := by simp [abs_of_pos hRp]
          _ ≤ ‖(x + -R * I : ℂ)‖ := abs_im_le_norm _
    have htop : ‖∫ x in (0 : ℝ)..R, g (x + R * I)‖ ≤ |K| / R ^ 2 * |R - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hRp.le] at hx
        refine hside _ ?_ (by simpa using hx.1.le)
        calc R = |(x + R * I : ℂ).im| := by simp [abs_of_pos hRp]
          _ ≤ ‖(x + R * I : ℂ)‖ := abs_im_le_norm _
    have hright : ‖∫ y in (-R)..R, g (R + y * I)‖ ≤ |K| / R ^ 2 * |R - -R| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => by
        refine hside _ ?_ (by simp [hRp.le])
        calc R = |(R + y * I : ℂ).re| := by simp [abs_of_pos hRp]
          _ ≤ ‖(R + y * I : ℂ)‖ := abs_re_le_norm _
    have hleft : I • ∫ y in (-R)..R, g (y * I) = (∫ x in (0 : ℝ)..R, g (x + -R * I)) -
        (∫ x in (0 : ℝ)..R, g (x + R * I)) + I • ∫ y in (-R)..R, g (R + y * I) := by
      push_cast at h
      simp only [smul_eq_mul] at h ⊢
      linear_combination (-1 : ℂ) * h
    rw [hleft]
    have hs := norm_sub_le (∫ x in (0 : ℝ)..R, g (x + -R * I)) (∫ x in (0 : ℝ)..R, g (x + R * I))
    have ha := norm_add_le ((∫ x in (0 : ℝ)..R, g (x + -R * I)) -
      (∫ x in (0 : ℝ)..R, g (x + R * I))) (I • ∫ y in (-R)..R, g (R + y * I))
    rw [norm_smul, norm_I, one_mul] at ha
    rw [sub_zero, abs_of_pos hRp] at hbot htop
    rw [show R - -R = 2 * R by ring, abs_of_pos (show (0 : ℝ) < 2 * R by linarith)] at hright
    have : |K| / R ^ 2 * R = |K| / R := by field_simp
    have : |K| / R ^ 2 * (2 * R) = 2 * (|K| / R) := by field_simp
    have : 4 * |K| / R = 4 * (|K| / R) := by ring
    linarith
  -- the limit
  have hlim : Tendsto (fun R : ℝ => I • ∫ y in (-R)..R, g (y * I)) atTop
      (𝓝 (I • ∫ y : ℝ, g (y * I))) :=
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have hzero : Tendsto (fun R : ℝ => I • ∫ y in (-R)..R, g (y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => 4 * |K| / R) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop R0] with R hR using hrect R hR
  have := tendsto_nhds_unique hlim hzero
  rw [smul_eq_mul, mul_eq_zero] at this
  exact this.resolve_left I_ne_zero

/-! ### `∫_ℝ dy/(u² + y²) = π/u` -/

theorem add_mul_I_mem_slitPlane {u : ℂ} (hu : 0 < u.re) (y : ℝ) : u + y * I ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; simpa using hu

theorem sub_mul_I_mem_slitPlane {u : ℂ} (hu : 0 < u.re) (y : ℝ) : u - y * I ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; simpa using hu

theorem csq_add_sq_ne_zero {u : ℂ} (hu : 0 < u.re) (y : ℝ) : u ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
  have e : u ^ 2 + (y : ℂ) ^ 2 = (u + y * I) * (u - y * I) := by ring_nf; rw [I_sq]; ring
  rw [e]
  exact mul_ne_zero (slitPlane_ne_zero (add_mul_I_mem_slitPlane hu y))
    (slitPlane_ne_zero (sub_mul_I_mem_slitPlane hu y))

/-- `log(u/y + i) − log(u/y − i) → iπ`. -/
theorem tendsto_log_diff {u : ℂ} :
    Tendsto (fun y : ℝ => log (u / y + I) - log (u / y - I)) atTop (𝓝 (π * I)) := by
  have h0 : Tendsto (fun y : ℝ => u / (y : ℂ)) atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul u
    simp only [Complex.ofReal_zero, mul_zero] at this
    refine this.congr fun y => ?_
    simp [Function.comp, div_eq_mul_inv]
  have hI : ContinuousAt log I := continuousAt_clog (by simp [mem_slitPlane_iff])
  have hmI : ContinuousAt log (-I) := continuousAt_clog (by simp [mem_slitPlane_iff])
  have h1 := hI.tendsto.comp (by simpa using h0.add_const I)
  have h2 := hmI.tendsto.comp (by simpa [sub_eq_add_neg] using h0.add_const (-I))
  have := h1.sub h2
  rw [log_I, log_neg_I, show (π : ℂ) / 2 * I - -(π / 2) * I = π * I by ring] at this
  refine this.congr fun x => ?_
  simp [Function.comp, sub_eq_add_neg]

theorem integrable_inv_csq_add_sq {u : ℂ} (hu : 0 < u.re) :
    Integrable fun y : ℝ => 1 / (u ^ 2 + (y : ℂ) ^ 2) := by
  have := integrable_imagAxis (g := fun t => 1 / (u ^ 2 - t ^ 2)) (K := 4 / 3)
    (R0 := 2 * ‖u‖ + 1) (by positivity)
    (by
      refine continuous_iff_continuousAt.2 fun y => ?_
      have e : (fun y : ℝ => 1 / (u ^ 2 - ((y : ℂ) * I) ^ 2)) =
          fun y : ℝ => 1 / (u ^ 2 + (y : ℂ) ^ 2) := by
        funext y; ring_nf; rw [I_sq]; ring_nf
      show ContinuousAt (fun y : ℝ => 1 / (u ^ 2 - ((y : ℂ) * I) ^ 2)) y
      rw [e]
      exact (continuousAt_const.div (by fun_prop) (csq_add_sq_ne_zero hu y)))
    (fun y hy => by
      rw [show u ^ 2 - ((y : ℂ) * I) ^ 2 = u ^ 2 + (y : ℂ) ^ 2 by ring_nf; rw [I_sq]; ring,
        norm_div, norm_one]
      have hy0 : 0 < |y| := lt_of_lt_of_le (by positivity) hy
      have hb : 3 / 4 * |y| ^ 2 ≤ ‖u ^ 2 + (y : ℂ) ^ 2‖ := by
        have h1 : ‖(y : ℂ) ^ 2‖ - ‖u ^ 2‖ ≤ ‖u ^ 2 + (y : ℂ) ^ 2‖ := by
          have := norm_sub_norm_le ((y : ℂ) ^ 2) (-(u ^ 2))
          rwa [norm_neg, sub_neg_eq_add, add_comm] at this
        rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1
        have : 2 * ‖u‖ ≤ |y| := by linarith
        nlinarith [norm_nonneg u]
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hb) (by positivity)]
      linarith)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only
  ring_nf; rw [I_sq]; ring_nf

/-- `∫_ℝ dy/(u² + y²) = π/u` for `ℜu > 0`. -/
theorem integral_inv_csq_add_sq {u : ℂ} (hu : 0 < u.re) :
    ∫ y : ℝ, 1 / (u ^ 2 + (y : ℂ) ^ 2) = π / u := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  set F : ℝ → ℂ := fun y => 1 / (2 * I * u) * (log (u + y * I) - log (u - y * I)) with hF
  have hd : ∀ y : ℝ, HasDerivAt F (1 / (u ^ 2 + (y : ℂ) ^ 2)) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => u + (y : ℂ) * I) I y := by
      simpa using ((hasDerivAt_id (y : ℝ)).ofReal_comp.mul_const I).const_add u
    have h2 : HasDerivAt (fun y : ℝ => u - (y : ℂ) * I) (-I) y := by
      simpa using ((hasDerivAt_id (y : ℝ)).ofReal_comp.mul_const I).const_sub u
    have hl1 := HasDerivAt.clog_real (f := fun y : ℝ => u + (y : ℂ) * I) h1
      (add_mul_I_mem_slitPlane hu y)
    have hl2 := HasDerivAt.clog_real (f := fun y : ℝ => u - (y : ℂ) * I) h2
      (sub_mul_I_mem_slitPlane hu y)
    refine ((hl1.sub hl2).const_mul (1 / (2 * I * u))).congr_deriv ?_
    have hn1 := slitPlane_ne_zero (add_mul_I_mem_slitPlane hu y)
    have hn2 := slitPlane_ne_zero (sub_mul_I_mem_slitPlane hu y)
    have hab : (u + y * I) * (u - y * I) = u ^ 2 + (y : ℂ) ^ 2 := by ring_nf; rw [I_sq]; ring
    rw [div_sub_div _ _ hn1 hn2, ← hab]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp
    ring
  have hint := integrable_inv_csq_add_sq hu
  have htop : Tendsto F atTop (𝓝 (1 / (2 * I * u) * (π * I))) := by
    refine (tendsto_log_diff (u := u)).const_mul (1 / (2 * I * u)) |>.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    show _ = 1 / (2 * I * u) * (log (u + y * I) - log (u - y * I))
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hre : 0 < (u / y).re := by
      rw [show u / (y : ℂ) = ((1 / y : ℝ) : ℂ) * u by push_cast; field_simp, re_ofReal_mul]
      positivity
    have hne1 : u / y + I ≠ 0 := fun h => by
      have := congrArg re h; simp at this
      rcases this with h' | h'
      · linarith
      · exact hy.ne' h'
    have hne2 : u / y - I ≠ 0 := fun h => by
      have := congrArg re h; simp at this
      rcases this with h' | h'
      · linarith
      · exact hy.ne' h'
    have e1 : u + y * I = (y : ℂ) * (u / y + I) := by field_simp
    have e2 : u - y * I = (y : ℂ) * (u / y - I) := by field_simp
    rw [e1, e2, log_ofReal_mul hy hne1, log_ofReal_mul hy hne2]
    ring
  have hodd : ∀ y : ℝ, F (-y) = -F y := fun y => by
    show 1 / (2 * I * u) * (log (u + ((-y : ℝ) : ℂ) * I) - log (u - ((-y : ℝ) : ℂ) * I)) =
      -(1 / (2 * I * u) * (log (u + y * I) - log (u - y * I)))
    push_cast; ring_nf
  have hbot : Tendsto F atBot (𝓝 (-(1 / (2 * I * u) * (π * I)))) := by
    have := (htop.comp tendsto_neg_atBot_atTop).neg
    refine this.congr fun y => ?_
    simp only [Function.comp, hodd, neg_neg]
  rw [integral_of_hasDerivAt_of_tendsto hd hint hbot htop]
  field_simp
  ring

/-! ### The representation -/

theorem norm_add_ge_half {t u : ℂ} (h : 2 * ‖u‖ ≤ ‖t‖) : ‖t‖ / 2 ≤ ‖t + u‖ := by
  have := norm_sub_norm_le t (-u)
  rw [norm_neg, sub_neg_eq_add] at this
  linarith

theorem norm_sub_ge_half {t u : ℂ} (h : 2 * ‖u‖ ≤ ‖t‖) : ‖t‖ / 2 ≤ ‖t - u‖ := by
  have := norm_sub_norm_le t u
  linarith

theorem add_ne_zero_of_re {t u : ℂ} (ht : 0 ≤ t.re) (hu : 0 < u.re) : t + u ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith

/-- **The half-plane representation.** If `φ` is continuous on `ℜz ≥ 0`, holomorphic on
`ℜz > 0` and `|φ(z)| ≤ C/|z|` for `|z| ≥ 1` there, then for `ℜu > 0`,
`φ(u) = (u/π) ∫_ℝ φ(iy)/(u² + y²) dy`. -/
theorem halfPlane_repr {φ : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn φ closedRHP)
    (hd : DifferentiableOn ℂ φ openRHP)
    (hb : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖φ z‖ ≤ C / ‖z‖) {u : ℂ} (hu : 0 < u.re) :
    φ u = u / π * ∫ y : ℝ, φ (y * I) / (u ^ 2 + (y : ℂ) ^ 2) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have huo : u ∈ openRHP := hu
  set R0 := 2 * ‖u‖ + 1 with hR0
  have hR0p : 0 < R0 := by positivity
  have hbig : ∀ z : ℂ, R0 ≤ ‖z‖ → 1 ≤ ‖z‖ ∧ 2 * ‖u‖ ≤ ‖z‖ := fun z hz =>
    ⟨by have := norm_nonneg u; linarith, by linarith⟩
  have hbC : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖φ z‖ ≤ |C| / ‖z‖ := fun z hz h1 =>
    (hb z hz h1).trans (by gcongr; exact le_abs_self C)
  -- `w(t) = 2u/(t + u)` and the removable quotient
  set f : ℂ → ℂ := fun t => φ t - φ u * (2 * u / (t + u)) with hf
  have hfu : f u = 0 := by simp only [hf]; field_simp; ring
  have hfc : ContinuousOn f closedRHP :=
    hc.sub (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun t ht => add_ne_zero_of_re ht hu))
  have hfd : DifferentiableOn ℂ f openRHP :=
    hd.sub (differentiableOn_const _ |>.mul ((differentiableOn_const _).div
      (differentiableOn_id.add (differentiableOn_const _))
      fun t ht => add_ne_zero_of_re (le_of_lt ht) hu))
  set G1 := dslope f u with hG1
  have hG1_eq : ∀ t, t ≠ u → G1 t = (φ t - φ u * (2 * u / (t + u))) / (t - u) := fun t ht => by
    rw [hG1, dslope_of_ne _ ht, slope_def_field, hfu, sub_zero]
  have hG1c : ContinuousOn G1 closedRHP := by
    intro t ht
    by_cases htu : t = u
    · subst htu
      exact (continuousAt_dslope_same.2
        (hfd.differentiableAt (isOpen_openRHP.mem_nhds huo))).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne htu).2 (hfc t ht)
  have hG1d : DifferentiableOn ℂ G1 openRHP :=
    (differentiableOn_dslope (isOpen_openRHP.mem_nhds huo)).2 hfd
  have hG1b : ∀ z : ℂ, 0 ≤ z.re → R0 ≤ ‖z‖ →
      ‖G1 z‖ ≤ (2 * (|C| + ‖φ u‖ * (4 * ‖u‖))) / ‖z‖ ^ 2 := by
    intro z hz hR
    obtain ⟨h1, h2⟩ := hbig z hR
    have hz0 : 0 < ‖z‖ := by linarith
    have hzu : z ≠ u := fun h => by subst h; linarith [norm_nonneg z]
    rw [hG1_eq z hzu, norm_div]
    have hden := norm_sub_ge_half h2
    have hadd := norm_add_ge_half h2
    have hnum : ‖φ z - φ u * (2 * u / (z + u))‖ ≤ (|C| + ‖φ u‖ * (4 * ‖u‖)) / ‖z‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_div, norm_mul, Complex.norm_two]
      have e1 := hbC z hz h1
      have e3 : 2 * ‖u‖ / ‖z + u‖ ≤ 4 * ‖u‖ / ‖z‖ := by
        rw [div_le_div_iff₀ (by linarith) hz0]
        nlinarith [norm_nonneg u]
      have e2 : ‖φ u‖ * (2 * ‖u‖ / ‖z + u‖) ≤ ‖φ u‖ * (4 * ‖u‖) / ‖z‖ := by
        calc ‖φ u‖ * (2 * ‖u‖ / ‖z + u‖) ≤ ‖φ u‖ * (4 * ‖u‖ / ‖z‖) :=
              mul_le_mul_of_nonneg_left e3 (norm_nonneg _)
          _ = _ := by ring
      rw [add_div]
      linarith
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have hz2 : ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := sq _
    have hK : 0 ≤ |C| + ‖φ u‖ * (4 * ‖u‖) := by positivity
    calc ‖φ z - φ u * (2 * u / (z + u))‖ * ‖z‖ ^ 2
        ≤ (|C| + ‖φ u‖ * (4 * ‖u‖)) / ‖z‖ * ‖z‖ ^ 2 := by gcongr
      _ = (|C| + ‖φ u‖ * (4 * ‖u‖)) * ‖z‖ := by field_simp
      _ ≤ (|C| + ‖φ u‖ * (4 * ‖u‖)) * (2 * ‖z - u‖) := by gcongr; linarith
      _ = 2 * (|C| + ‖φ u‖ * (4 * ‖u‖)) * ‖z - u‖ := by ring
  have hI1 := integral_imagAxis_eq_zero hR0p hG1c hG1d hG1b
  -- `φ(t)/(t + u)`
  set G2 : ℂ → ℂ := fun t => φ t / (t + u) with hG2
  have hG2c : ContinuousOn G2 closedRHP :=
    hc.div (continuousOn_id.add continuousOn_const) fun t ht => add_ne_zero_of_re ht hu
  have hG2d : DifferentiableOn ℂ G2 openRHP :=
    hd.div (differentiableOn_id.add (differentiableOn_const _))
      fun t ht => add_ne_zero_of_re (le_of_lt ht) hu
  have hG2b : ∀ z : ℂ, 0 ≤ z.re → R0 ≤ ‖z‖ → ‖G2 z‖ ≤ (2 * |C|) / ‖z‖ ^ 2 := by
    intro z hz hR
    obtain ⟨h1, h2⟩ := hbig z hR
    have hz0 : 0 < ‖z‖ := by linarith
    simp only [hG2]
    rw [norm_div]
    have hadd := norm_add_ge_half h2
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have e1 := hbC z hz h1
    rw [le_div_iff₀ hz0] at e1
    nlinarith [norm_nonneg (φ z), abs_nonneg C]
  have hI2 := integral_imagAxis_eq_zero hR0p hG2c hG2d hG2b
  have hi1 := integrable_imagAxis_of_rhp hR0p hG1c hG1b
  have hi2 := integrable_imagAxis_of_rhp hR0p hG2c hG2b
  have hi3 := integrable_inv_csq_add_sq hu
  have hpt : ∀ y : ℝ, φ (y * I) / (u ^ 2 + (y : ℂ) ^ 2) =
      1 / (2 * u) * (G2 (y * I) - G1 (y * I)) + φ u * (1 / (u ^ 2 + (y : ℂ) ^ 2)) := by
    intro y
    have hyu : (y : ℂ) * I ≠ u := fun h => by
      have := congrArg re h; simp at this; linarith
    have hyu' : (y : ℂ) * I - u ≠ 0 := sub_ne_zero.2 hyu
    have hyp : (y : ℂ) * I + u ≠ 0 := add_ne_zero_of_re (by simp) hu
    have hs := csq_add_sq_ne_zero hu y
    rw [hG1_eq _ hyu]
    simp only [hG2]
    have e : (u ^ 2 + (y : ℂ) ^ 2) = -(((y : ℂ) * I + u) * ((y : ℂ) * I - u)) := by
      ring_nf; rw [I_sq]; ring
    rw [e]
    field_simp
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (f := fun y : ℝ => 1 / (2 * u) * (G2 (y * I) - G1 (y * I)))
      (g := fun y : ℝ => φ u * (1 / (u ^ 2 + (y : ℂ) ^ 2))) ((hi2.sub hi1).const_mul _)
      (hi3.const_mul _),
    integral_const_mul, integral_sub (f := fun y : ℝ => G2 (y * I)) (g := fun y : ℝ => G1 (y * I))
      hi2 hi1, hI1, hI2, integral_const_mul, integral_inv_csq_add_sq hu]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- `∫_ℝ f = ∫_0^∞ (f(y) + f(−y))` for integrable `f`. -/
theorem integral_eq_integral_Ioi_add_neg {f : ℝ → ℂ} (hf : Integrable f) :
    ∫ y : ℝ, f y = ∫ y in Ioi (0 : ℝ), (f y + f (-y)) := by
  have hu : (Iic (0 : ℝ)) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [← setIntegral_univ, ← hu, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hf.integrableOn hf.integrableOn, integral_add hf.integrableOn]
  · rw [integral_comp_neg_Ioi, neg_zero, add_comm]
  · have := (hf.comp_neg).integrableOn (s := Ioi (0 : ℝ))
    exact this

/-- The integrand of `halfPlane_repr` is integrable. -/
theorem integrable_repr_integrand {φ : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn φ closedRHP)
    (hb : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖φ z‖ ≤ C / ‖z‖) {u : ℂ} (hu : 0 < u.re) :
    Integrable fun y : ℝ => φ (y * I) / (u ^ 2 + (y : ℂ) ^ 2) := by
  have hcI : Continuous fun y : ℝ => φ (y * I) :=
    hc.comp_continuous (by fun_prop) fun y => by simp [closedRHP]
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcI.continuousOn
  have hM : ∀ y : ℝ, ‖φ (y * I)‖ ≤ max M1 |C| := fun y => by
    rcases le_or_gt |y| 1 with h | h
    · exact (hM1 y (abs_le.1 h)).trans (le_max_left _ _)
    · have h1 := hb (y * I) (by simp) (by rw [rhp_norm_ofReal_mul_I]; exact h.le)
      rw [rhp_norm_ofReal_mul_I] at h1
      have h2 : C / |y| ≤ |C| := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [le_abs_self C, abs_nonneg C]
      exact h1.trans (h2.trans (le_max_right _ _))
  refine ((integrable_inv_csq_add_sq hu).norm.const_mul (max M1 |C|)).mono'
    ((hcI.div (by fun_prop) (csq_add_sq_ne_zero hu)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [div_eq_mul_one_div, norm_mul]
  exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)

/-- **The half-plane representation, real-part form.** If moreover `φ(z̄) = conj φ(z)`, then
`φ(u) = (2u/π) ∫_0^∞ ℜφ(iy)/(u² + y²) dy`. -/
theorem halfPlane_repr_re {φ : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn φ closedRHP)
    (hd : DifferentiableOn ℂ φ openRHP)
    (hb : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖φ z‖ ≤ C / ‖z‖)
    (hs : ∀ z : ℂ, 0 ≤ z.re → φ (conj z) = conj (φ z)) {u : ℂ} (hu : 0 < u.re) :
    φ u = 2 * u / π * ∫ y in Ioi (0 : ℝ), ((φ (y * I)).re : ℂ) / (u ^ 2 + (y : ℂ) ^ 2) := by
  rw [halfPlane_repr hc hd hb hu]
  have hint := integrable_repr_integrand hc hb hu
  rw [integral_eq_integral_Ioi_add_neg hint]
  have hpt : ∀ y : ℝ, φ (y * I) / (u ^ 2 + (y : ℂ) ^ 2) +
      φ (((-y : ℝ) : ℂ) * I) / (u ^ 2 + ((-y : ℝ) : ℂ) ^ 2) =
      2 * (((φ (y * I)).re : ℂ) / (u ^ 2 + (y : ℂ) ^ 2)) := fun y => by
    have hneg : ((-y : ℝ) : ℂ) * I = conj ((y : ℂ) * I) := by simp
    rw [hneg, hs _ (by simp)]
    push_cast
    rw [show ((φ (y * I)).re : ℂ) = (φ (y * I) + conj (φ (y * I))) / 2 by
      rw [add_conj]; push_cast; ring]
    ring
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y _ => hpt y),
    integral_const_mul]
  ring

/-- A bound `C/|z|` for `|z| ≥ R` and continuity give a bound `C′/|z|` for `|z| ≥ 1`. -/
theorem rhp_bound_of_far {φ : ℂ → ℂ} (hc : ContinuousOn φ closedRHP) {C R : ℝ}
    (hb : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖φ z‖ ≤ C / ‖z‖) :
    ∃ C' : ℝ, ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖φ z‖ ≤ C' / ‖z‖ := by
  have hK : IsCompact (closedRHP ∩ Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).inter_left (isClosed_le continuous_const continuous_re)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono inter_subset_left)
  refine ⟨max C (M * R), fun z hre h1 => ?_⟩
  have hz : 0 < ‖z‖ := by linarith
  rcases le_or_gt R ‖z‖ with h | h
  · exact (hb z hre h).trans (by gcongr; exact le_max_left _ _)
  · have hm := hM z ⟨hre, by rw [Metric.mem_closedBall, dist_zero_right]; exact h.le⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hm
    calc ‖φ z‖ ≤ M := hm
      _ ≤ M * R / ‖z‖ := by rw [le_div_iff₀ hz]; nlinarith
      _ ≤ max C (M * R) / ‖z‖ := by gcongr; exact le_max_right _ _

end Azurite.DLMF
