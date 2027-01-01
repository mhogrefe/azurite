/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHPath
public import Azurite.Texts.DLMF.Chapter10.Section20CxArg

@[expose] public section

/-!
# DLMF 10.20.15, 10.20.16: boundary values of `ζ` on the cut, and the segments `E₁B`, `E₂B`

* **10.20.15** (`dlmf_10_20_15`): as `z` tends to `−x`, `0 < x ≤ 1`, from above (below), `ζ(z)`
  tends to `(3/2)^{2/3}(τ ∓ πi)^{2/3}` with `τ = ln((1 + √(1 − x²))/x) − √(1 − x²)`, and `τ` runs
  over all of `[0, ∞)`: these are the curved boundaries `D₁E₁`, `D₂E₂` of the `ζ`-image.
  Proof: `ζ = (3/2)^{2/3}φ^{2/3}` on the closed upper-left quadrant (`zetaCut_eq_on_ucQ`) and
  `φ = ln(1 + w) − ln z − w → τ − πi` (the principal `ln` is continuous from above at `−x`);
  the lower side by `ζ(z̄) = conj ζ(z)`.
* **10.20.16** (`dlmf_10_20_16_upper`, `dlmf_10_20_16_lower`): the points of the cut plane with
  `ζ = e^{∓πi/3}τ`, `0 ≤ τ ≤ (3π/2)^{2/3}`, are exactly the curves `BP₁E₁`, `BP₂E₂` of 10.20.17
  (without `E = −1`, which lies on the cut). Proof: for `ℑz > 0`, `ζ^{3/2} = (3/2)φ` and
  `ℜφ = −ln F`, and `arg ζ ∈ (−π, 0)`, so `arg ζ = −π/3 ⇔ ℜ ζ^{3/2} = 0 ⇔ F(z) = 1`
  (`arg_zetaCut_eq_iff`); `F = 1` off the real axis forces `|z| ≤ 1` (`one_lt_kapF`), i.e. the
  curves 10.20.17. The length bound `|ζ| < (3π/2)^{2/3}`, i.e. `ℑφ > −π`, holds on the right half
  directly (`arg(1 + w) > −π/2`, `arg z ≤ π/2`, `ℑw ≤ 0`) and on the left half by
  `φ(−z̄) = conj φ(z) − πi`.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### 10.20.15 -/

theorem cw_neg_ofReal {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : cw (-(x : ℂ)) = (√(1 - x ^ 2) : ℝ) := by
  rw [cw, neg_sq, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Real.sqrt_eq_rpow,
    ofReal_cpow (by nlinarith [sq_nonneg x])]
  push_cast; ring_nf

theorem continuousAt_cw_neg_ofReal {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ContinuousAt cw (-(x : ℂ)) := by
  have h : ContinuousAt (fun v : ℂ => v ^ (1 / 2 : ℂ)) (1 - (-(x : ℂ)) ^ 2) := by
    apply continuousAt_cpow_const_of_re_pos _ (by norm_num)
    left; rw [neg_sq, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ofReal_re]; nlinarith
  exact h.comp (f := fun v : ℂ => 1 - v ^ 2) (by fun_prop)

/-- `φ(z) → τ − πi` as `z → −x` from above. -/
theorem phiC_tendsto_cut {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto phiC (𝓝[{z | 0 < z.im}] (-(x : ℂ))) (𝓝 ((unifPhiP x : ℂ) - π * I)) := by
  have hcw := (continuousAt_cw_neg_ofReal hx0 hx1).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.im}))
  rw [cw_neg_ofReal hx0 hx1] at hcw
  have hs : 0 ≤ √(1 - x ^ 2) := Real.sqrt_nonneg _
  have hlog1 : Tendsto (fun z => log (1 + cw z)) (𝓝[{z | 0 < z.im}] (-(x : ℂ)))
      (𝓝 (log (1 + (√(1 - x ^ 2) : ℝ)))) := by
    have hm : (1 + ((√(1 - x ^ 2) : ℝ) : ℂ)) ∈ slitPlane := by
      rw [← ofReal_one, ← ofReal_add]; exact ofReal_mem_slitPlane (by linarith)
    exact (continuousAt_clog hm).tendsto.comp (tendsto_const_nhds.add hcw)
  have hlog2 : Tendsto log (𝓝[{z | 0 < z.im}] (-(x : ℂ))) (𝓝 ((Real.log x : ℂ) + π * I)) := by
    have := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -(x : ℂ))
      (by simp; linarith) (by simp)).mono_left
      (nhdsWithin_mono (-(x : ℂ)) (s := {z : ℂ | 0 < z.im}) (t := {z : ℂ | 0 ≤ z.im})
        fun z hz => by rw [Set.mem_ofPred_eq] at hz ⊢; exact hz.le)
    rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le] at this
  have := (hlog1.sub hlog2).sub hcw
  refine Tendsto.congr (f₁ := fun z => log (1 + cw z) - log z - cw z) (fun z => rfl) ?_
  convert this using 2
  unfold unifPhiP
  rw [Real.log_div (by positivity) hx0.ne',
    ofReal_sub, ofReal_sub, ofReal_log (by positivity)]
  push_cast; ring

/-- The upper boundary value (10.20.15, upper sign). -/
theorem zetaCut_tendsto_cut_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto zetaCut (𝓝[{z | 0 < z.im}] (-(x : ℂ)))
      (𝓝 ((zc : ℂ) * ((unifPhiP x : ℂ) - π * I) ^ (2 / 3 : ℂ))) := by
  have hev : zetaCut =ᶠ[𝓝[{z | 0 < z.im}] (-(x : ℂ))] fun z => (zc : ℂ) * phiC z ^ (2 / 3 : ℂ) := by
    have h1 : ∀ᶠ z in 𝓝[{z | 0 < z.im}] (-(x : ℂ)), z.re < 0 :=
      nhdsWithin_le_nhds ((continuous_re.isOpen_preimage _ isOpen_Iio).mem_nhds (by simpa using hx0))
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
    exact zetaCut_eq_on_ucQ ⟨hz.le, hz'⟩
  refine Tendsto.congr' hev.symm (tendsto_const_nhds.mul ?_)
  have hm : ((unifPhiP x : ℂ) - π * I) ∈ slitPlane := Or.inr (by simp [Real.pi_ne_zero])
  exact (continuousAt_cpow_const hm).tendsto.comp (phiC_tendsto_cut hx0 hx1)

/-- The lower boundary value (10.20.15, lower sign). -/
theorem zetaCut_tendsto_cut_lower {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto zetaCut (𝓝[{z | z.im < 0}] (-(x : ℂ)))
      (𝓝 ((zc : ℂ) * ((unifPhiP x : ℂ) + π * I) ^ (2 / 3 : ℂ))) := by
  have hc : Tendsto conj (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝[{z | 0 < z.im}] (-(x : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Complex.continuous_conj.tendsto (-(x : ℂ))
      rw [map_neg, conj_ofReal] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < 0)
      simpa using hz
  have hev : (fun z => conj (zetaCut (conj z))) =ᶠ[𝓝[{z | z.im < 0}] (-(x : ℂ))] zetaCut := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < 0)
    have hs : conj z ∈ slitPlane := Or.inr (by simp; linarith)
    rw [← zetaCut_conj hs, conj_conj]
  refine Tendsto.congr' hev ?_
  have hT := (Complex.continuous_conj.tendsto _).comp ((zetaCut_tendsto_cut_upper hx0 hx1).comp hc)
  have harg : ((unifPhiP x : ℂ) + π * I).arg ≠ π := by
    intro h
    have := (arg_eq_pi_iff.1 h).2
    simp [Real.pi_ne_zero] at this
  have := cpow_conj ((unifPhiP x : ℂ) + π * I) (2 / 3) harg
  rw [show conj (2 / 3 : ℂ) = 2 / 3 by rw [map_div₀, map_ofNat, map_ofNat]] at this
  have key : conj ((zc : ℂ) * ((unifPhiP x : ℂ) - π * I) ^ (2 / 3 : ℂ)) =
      (zc : ℂ) * ((unifPhiP x : ℂ) + π * I) ^ (2 / 3 : ℂ) := by
    rw [this, map_mul, conj_ofReal]
    simp [map_add, map_mul, conj_ofReal, sub_eq_add_neg]
  rw [← key]; exact hT

/-- `τ = ln((1 + √(1 − x²))/x) − √(1 − x²)` maps `(0, 1]` onto `[0, ∞)`. -/
theorem unifPhiP_image : unifPhiP '' Ioc 0 1 = Ici 0 := by
  ext τ
  constructor
  · rintro ⟨x, hx, rfl⟩; exact unifPhiP_nonneg hx.1 hx.2
  · intro (hτ : 0 ≤ τ)
    set a := Real.exp (-(τ + 1))
    have ha0 : 0 < a := Real.exp_pos _
    have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hfa : τ ≤ unifPhiP a := by
      have hs := Real.sqrt_nonneg (1 - a ^ 2)
      have hs1 : √(1 - a ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
      have : Real.log (1 / a) ≤ Real.log ((1 + √(1 - a ^ 2)) / a) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ha0.le)
      rw [one_div, Real.log_inv, Real.log_exp] at this
      rw [unifPhiP]; linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' ha1 (continuousOn_unifPhiP ha0)
      ⟨by rw [unifPhiP_one]; exact hτ, hfa⟩
    exact ⟨x, ⟨ha0.trans_le hx.1, hx.2⟩, hfx⟩

/-- **DLMF 10.20.15**: the boundary values of `ζ` on the two sides of the cut `[−1, 0)` are
`(3/2)^{2/3}(τ ∓ πi)^{2/3}` with `τ = ln((1 + √(1 − x²))/x) − √(1 − x²)` at `z = −x`, and `τ`
runs over `[0, ∞)` (the curves `D₁E₁`, `D₂E₂`, `E₁, E₂` at `τ = 0`, `x = 1`). -/
theorem dlmf_10_20_15 :
    (∀ x ∈ Ioc (0 : ℝ) 1,
      Tendsto zetaCut (𝓝[{z | 0 < z.im}] (-(x : ℂ)))
          (𝓝 (((3 / 2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * ((unifPhiP x : ℂ) - π * I) ^ (2 / 3 : ℂ))) ∧
        Tendsto zetaCut (𝓝[{z | z.im < 0}] (-(x : ℂ)))
          (𝓝 (((3 / 2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * ((unifPhiP x : ℂ) + π * I) ^ (2 / 3 : ℂ)))) ∧
      unifPhiP '' Ioc 0 1 = Ici 0 :=
  ⟨fun _ hx => ⟨zetaCut_tendsto_cut_upper hx.1 hx.2, zetaCut_tendsto_cut_lower hx.1 hx.2⟩,
    unifPhiP_image⟩

/-! ### 10.20.16 -/

theorem cpow_three_halves_polar {u : ℂ} (hu : u ≠ 0) :
    u ^ (3 / 2 : ℂ) = ((‖u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cexp ((3 / 2 * arg u : ℝ) * I) := by
  rw [cpow_def_of_ne_zero hu, Real.rpow_def_of_pos (norm_pos_iff.2 hu), ofReal_exp, ← exp_add]
  congr 1
  rw [Complex.log]; push_cast; ring

theorem re_cpow_three_halves {u : ℂ} (hu : u ≠ 0) :
    (u ^ (3 / 2 : ℂ)).re = ‖u‖ ^ (3 / 2 : ℝ) * Real.cos (3 / 2 * arg u) := by
  rw [cpow_three_halves_polar hu, re_ofReal_mul, exp_ofReal_mul_I_re]

theorem im_cpow_three_halves {u : ℂ} (hu : u ≠ 0) :
    (u ^ (3 / 2 : ℂ)).im = ‖u‖ ^ (3 / 2 : ℝ) * Real.sin (3 / 2 * arg u) := by
  rw [cpow_three_halves_polar hu, im_ofReal_mul, exp_ofReal_mul_I_im]

theorem zetaCut_ne_zero_of_im {z : ℂ} (him : z.im ≠ 0) : zetaCut z ≠ 0 := by
  rw [Ne, zetaCut_eq_zero_iff]; rintro rfl; simp at him

/-- **On the upper half-plane, `arg ζ = −π/3` exactly on `F = 1`.** -/
theorem arg_zetaCut_eq_iff {z : ℂ} (him : 0 < z.im) : arg (zetaCut z) = -(π / 3) ↔ kapF z = 1 := by
  have hζ := zetaCut_ne_zero_of_im him.ne'
  have hre := re_zetaCut_cpow him.ne'
  rw [re_cpow_three_halves hζ] at hre
  have hF := kapF_pos (show z ≠ 0 by rintro rfl; simp at him)
  have hn := Real.rpow_pos_of_pos (norm_pos_iff.2 hζ) (3 / 2 : ℝ)
  have ha0 : arg (zetaCut z) < 0 := arg_neg_iff.2 (zetaCut_im_neg him)
  have ha1 := neg_pi_lt_arg (zetaCut z)
  constructor
  · intro h
    rw [h, show 3 / 2 * -(π / 3) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two,
      mul_zero] at hre
    have : Real.log (kapF z) = 0 := by linarith
    rcases Real.log_eq_zero.1 this with h | h | h
    · linarith
    · exact h
    · linarith
  · intro h
    rw [h, Real.log_one, mul_zero] at hre
    have hc : Real.cos (3 / 2 * arg (zetaCut z)) = 0 := by
      rcases mul_eq_zero.1 hre with h | h
      · linarith
      · exact h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    have h1 : ((2 * k + 1 : ℤ) : ℝ) < 0 := by
      push_cast
      have : (2 * k + 1) * π / 2 < 0 := by rw [← hk]; nlinarith
      nlinarith [Real.pi_pos]
    have h2 : (-3 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
      push_cast
      have : -(3 * π / 2) < (2 * k + 1) * π / 2 := by rw [← hk]; nlinarith
      nlinarith [Real.pi_pos]
    have hk1 : k = -1 := by
      have h1' : 2 * k + 1 < 0 := by exact_mod_cast h1
      have h2' : -3 < 2 * k + 1 := by exact_mod_cast h2
      omega
    rw [hk1] at hk
    push_cast at hk
    linarith

/-- On `F = 1`, `ℑz > 0`: `φ = −(2/3)|ζ|^{3/2} i`. -/
theorem phiC_im_of_kapF {z : ℂ} (him : 0 < z.im) (hF : kapF z = 1) :
    (phiC z).im = -(2 / 3 * ‖zetaCut z‖ ^ (3 / 2 : ℝ)) := by
  have hζ := zetaCut_ne_zero_of_im him.ne'
  have h := congrArg Complex.im (zetaCut_cpow_three_halves him)
  rw [im_cpow_three_halves hζ, (arg_zetaCut_eq_iff him).2 hF,
    show 3 / 2 * -(π / 3) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at h
  have : (3 / 2 * phiC z).im = 3 / 2 * (phiC z).im := by simp
  rw [this] at h
  linarith

theorem phiC_im_neg_of_kapF {z : ℂ} (him : 0 < z.im) (hF : kapF z = 1) : (phiC z).im < 0 := by
  rw [phiC_im_of_kapF him hF]
  have := Real.rpow_pos_of_pos (norm_pos_iff.2 (zetaCut_ne_zero_of_im him.ne')) (3 / 2 : ℝ)
  linarith

/-- `ℑφ > −π` on the closed upper-right quadrant. -/
theorem phiC_im_gt_of_re_nonneg {z : ℂ} (hre : 0 ≤ z.re) (him : 0 < z.im) : -π < (phiC z).im := by
  have hm := mem_om0_of_im_ne_zero him.ne'
  have hw := cw_re_pos hm.2
  have hcw : (cw z).im ≤ 0 := by
    rw [im_cw_eq hm.2]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hw.le
  have h1 : -(π / 2) < arg (1 + cw z) := by
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (1 + cw z).re by simp; linarith))
    exact (abs_lt.1 this).1
  have h2 : arg z ≤ π / 2 := arg_le_pi_div_two_iff.2 (Or.inl hre)
  simp only [phiC, sub_im, log_im]
  linarith

/-- `φ(−z̄) = conj φ(z) − πi` for `ℑz > 0`. -/
theorem phiC_neg_conj {z : ℂ} (him : 0 < z.im) : phiC (-conj z) = conj (phiC z) - π * I := by
  have hm := mem_om0_of_im_ne_zero him.ne'
  have hv : (conj z).im < 0 := by simpa using him
  have hlog : log (-conj z) = log (conj z) + π * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp only [log_im, arg_neg_eq_arg_add_pi_of_im_neg hv, add_im, mul_im, ofReal_re, I_im,
        ofReal_im, I_re]; ring
  rw [← phiC_conj hm]
  simp only [phiC, cw_neg, hlog]; ring

/-- On `F = 1`, `ℑz > 0`: `ℑφ > −π`. -/
theorem phiC_im_gt_of_kapF {z : ℂ} (him : 0 < z.im) (hF : kapF z = 1) : -π < (phiC z).im := by
  rcases le_or_gt 0 z.re with hre | hre
  · exact phiC_im_gt_of_re_nonneg hre him
  · have him' : 0 < (-conj z).im := by simpa using him
    have hF' : kapF (-conj z) = 1 := by rw [kapF_neg, kapF_conj, hF]
    have h := phiC_im_neg_of_kapF him' hF'
    rw [phiC_neg_conj him] at h
    simp at h
    linarith

/-- On `F = 1`, `ℑz > 0`: `|ζ| < (3π/2)^{2/3}`. -/
theorem norm_zetaCut_lt_of_kapF {z : ℂ} (him : 0 < z.im) (hF : kapF z = 1) :
    ‖zetaCut z‖ < (3 * π / 2) ^ (2 / 3 : ℝ) := by
  have h1 := phiC_im_of_kapF him hF
  have h2 := phiC_im_gt_of_kapF him hF
  have hlt : ‖zetaCut z‖ ^ (3 / 2 : ℝ) < 3 * π / 2 := by linarith
  have hn := norm_nonneg (zetaCut z)
  calc ‖zetaCut z‖ = (‖zetaCut z‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_mul hn]; norm_num
    _ < (3 * π / 2) ^ (2 / 3 : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hn _) hlt (by norm_num)

theorem arg_exp_neg_pi_third : arg (cexp (((-(π / 3) : ℝ) : ℂ) * I)) = -(π / 3) := by
  rw [← Complex.cos_add_sin_I]
  exact arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem im_ray_upper (τ : ℝ) : (cexp (((-(π / 3) : ℝ) : ℂ) * I) * τ).im = -(τ * Real.sin (π / 3)) := by
  rw [mul_comm, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]; ring

theorem kapCurveU_im {z : ℂ} (hz : z ∈ kapCurveU) (h1 : z ≠ 1) (h2 : z ≠ -1) : 0 < z.im := by
  rcases hz with hz | ⟨τ, hτ, s, -, rfl⟩
  · rcases hz with rfl | rfl <;> contradiction
  · simp [kapPt_eq, kapY_pos hτ.1]

/-- **DLMF 10.20.16** (upper sign): the points of the cut plane where `ζ = e^{−πi/3}τ`,
`0 ≤ τ ≤ (3π/2)^{2/3}`, are exactly the curve `BP₁E₁` of 10.20.17, without `E₁ = −1` (which lies
on the cut). -/
theorem dlmf_10_20_16_upper :
    {z ∈ slitPlane | ∃ τ ∈ Icc 0 ((3 * π / 2) ^ (2 / 3 : ℝ)),
      zetaCut z = cexp (((-(π / 3) : ℝ) : ℂ) * I) * τ} = kapCurveU \ {-1} := by
  have hs3 : 0 < Real.sin (π / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  ext z
  constructor
  · rintro ⟨hz, τ, hτ, hζ⟩
    rcases lt_trichotomy z.im 0 with him | him | him
    · exfalso
      have h1 : 0 < (zetaCut z).im := by
        have := zetaCut_im_neg (z := conj z) (by simpa using him)
        rw [zetaCut_conj hz] at this; simpa using this
      rw [hζ, im_ray_upper] at h1
      nlinarith [hτ.1]
    · have hc : zetaCut z = conj (zetaCut z) := by
        rw [← zetaCut_conj hz, conj_eq_iff_im.2 him]
      have h0 : (zetaCut z).im = 0 := conj_eq_iff_im.1 hc.symm
      rw [hζ, im_ray_upper] at h0
      have hτ0 : τ = 0 := by
        rcases mul_eq_zero.1 (neg_eq_zero.1 h0) with h | h
        · exact h
        · linarith
      rw [hτ0, ofReal_zero, mul_zero, zetaCut_eq_zero_iff] at hζ
      exact ⟨Or.inl (Or.inl hζ), by rw [hζ]; norm_num⟩
    · have hne : zetaCut z ≠ 0 := zetaCut_ne_zero_of_im him.ne'
      have hτ0 : 0 < τ := by
        rcases hτ.1.lt_or_eq with h | h
        · exact h
        · rw [← h, ofReal_zero, mul_zero] at hζ; exact absurd hζ hne
      have harg : arg (zetaCut z) = -(π / 3) := by
        rw [hζ, mul_comm, arg_ofReal_mul hτ0 _, arg_exp_neg_pi_third]
      have hF := (arg_zetaCut_eq_iff him).1 harg
      have hn : ‖z‖ ≤ 1 := by
        by_contra h
        exact (one_lt_kapF (not_le.1 h) him.ne').ne' hF
      have hΓ : z ∈ kapGamma := by rw [dlmf_10_20_17]; exact ⟨hF, hn⟩
      refine ⟨?_, fun h => by rw [h] at him; simp at him⟩
      rcases hΓ with h | h
      · exact h
      · rcases h with h | ⟨τ', hτ', s, -, rfl⟩
        · rcases h with rfl | rfl <;> simp at him
        · simp [kapPt_eq] at him; linarith [kapY_pos hτ'.1]
  · rintro ⟨hU, hne⟩
    by_cases h1 : z = 1
    · subst h1
      refine ⟨by simp [mem_slitPlane_iff], 0, ⟨le_rfl, by positivity⟩, ?_⟩
      rw [zetaCut_eq_zero_iff.2 rfl]; simp
    have him := kapCurveU_im hU h1 hne
    have hF : kapF z = 1 := by
      have : z ∈ kapGamma := Or.inl hU
      rw [dlmf_10_20_17] at this; exact this.1
    refine ⟨Or.inr him.ne', ‖zetaCut z‖,
      ⟨norm_nonneg _, (norm_zetaCut_lt_of_kapF him hF).le⟩, ?_⟩
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (zetaCut z), (arg_zetaCut_eq_iff him).2 hF]
    push_cast; ring

theorem conj_mem_kapCurveU_iff {z : ℂ} : conj z ∈ kapCurveU ↔ z ∈ kapCurveL := by
  constructor
  · rintro (h | ⟨τ, hτ, s, hs, h⟩)
    · left
      rcases h with h | h
      · left; rw [← conj_conj z, h, map_one]
      · right; rw [← conj_conj z, h]; simp
    · right
      refine ⟨τ, hτ, s, hs, ?_⟩
      rw [← conj_conj z, h, kapPt_conj]
  · rintro (h | ⟨τ, hτ, s, hs, rfl⟩)
    · left
      rcases h with rfl | rfl
      · left; simp
      · right; simp
    · right
      exact ⟨τ, hτ, s, hs, by rw [kapPt_conj, neg_neg]⟩

/-- **DLMF 10.20.16** (lower sign): the points of the cut plane where `ζ = e^{πi/3}τ`,
`0 ≤ τ ≤ (3π/2)^{2/3}`, are exactly the curve `BP₂E₂` of 10.20.17, without `E₂ = −1`. -/
theorem dlmf_10_20_16_lower :
    {z ∈ slitPlane | ∃ τ ∈ Icc 0 ((3 * π / 2) ^ (2 / 3 : ℝ)),
      zetaCut z = cexp (((π / 3 : ℝ) : ℂ) * I) * τ} = kapCurveL \ {-1} := by
  ext z
  have hcs : conj z ∈ slitPlane ↔ z ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hray : ∀ τ : ℝ, conj (cexp (((π / 3 : ℝ) : ℂ) * I) * τ) =
      cexp (((-(π / 3) : ℝ) : ℂ) * I) * τ := by
    intro τ
    rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
    push_cast; ring_nf
  have key := Set.ext_iff.1 dlmf_10_20_16_upper (conj z)
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, conj_mem_kapCurveU_iff] at key
  have hneg : conj z = -1 ↔ z = -1 := by
    constructor
    · intro h; rw [← conj_conj z, h]; simp
    · rintro rfl; simp
  rw [hneg, hcs] at key
  rw [Set.mem_sdiff, mem_singleton_iff, ← key]
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hz => exists_congr fun τ => and_congr_right fun _ => ?_
  rw [zetaCut_conj hz, ← hray τ]
  exact ⟨fun h => by rw [h], fun h => by simpa using congrArg conj h⟩

end Azurite.DLMF
