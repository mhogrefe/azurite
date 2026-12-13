/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13FresnelZeros

@[expose] public section

/-!
# §7.14: tools for the integrals

* `integral_Ioi_eq_sub_of_deriv`: `∫_0^∞ Ψ′ = Ψ(∞) − Ψ(0+)`, with one-sided limits only.
* Bounds for `erfc`:
  - `|erfc z| ≤ |e^{−z²}|` for `ℜz ≥ 0` (from 7.7.3, `|w| ≤ 1`);
  - `|erfc z| ≤ |e^{−z²}|/(√π ℜz)` for `ℜz > 0` (from 7.7.2);
  - `|erfc z| ≤ 2 + |e^{−z²}|` everywhere.
* `erfcG γ κ t = erfc(γ√t + κ/√t)`: its derivative and its limits as `t → 0+` and `t → ∞`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **FTC on `(0, ∞)` with one-sided limits.** -/
theorem integral_Ioi_eq_sub_of_deriv {Ψ Ψ' : ℝ → ℂ} {A B : ℂ}
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Ψ (Ψ' t) t) (hi : IntegrableOn Ψ' (Ioi 0))
    (h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 A)) (hinf : Tendsto Ψ atTop (𝓝 B)) :
    ∫ t in Ioi (0 : ℝ), Ψ' t = B - A := by
  have h := integral_Ioi_deriv_mul_eq_sub (u := Ψ) (v := fun _ => (1 : ℂ)) (u' := Ψ')
    (v' := fun _ => 0) hd (fun t _ => hasDerivAt_const t (1 : ℂ))
    (by
      have e : (Ψ' * fun _ => (1 : ℂ)) + (Ψ * fun _ => (0 : ℂ)) = Ψ' := by
        funext t; simp
      rw [e]; exact hi) (by simpa [Pi.mul_def] using h0)
    (by simpa [Pi.mul_def] using hinf)
  simpa using h

theorem erfc_neg (z : ℂ) : erfc (-z) = 2 - erfc z := by
  rw [dlmf_7_2_2, dlmf_7_2_2, erf_neg]; ring

theorem norm_cexp_neg_sq (z : ℂ) : ‖cexp (-z ^ 2)‖ = Real.exp (-(z ^ 2).re) := by
  rw [Complex.norm_exp, neg_re]

/-- `|erfc z| ≤ |e^{−z²}|` for `ℜz ≥ 0`. -/
theorem norm_erfc_le_exp {z : ℂ} (hz : 0 ≤ z.re) : ‖erfc z‖ ≤ Real.exp (-(z ^ 2).re) := by
  rw [erfc_eq_exp_mul_faddeeva, norm_mul, norm_cexp_neg_sq]
  have : ‖faddeeva (I * z)‖ ≤ 1 := norm_faddeeva_le_one (by simpa using hz)
  calc Real.exp (-(z ^ 2).re) * ‖faddeeva (I * z)‖ ≤ Real.exp (-(z ^ 2).re) * 1 := by gcongr
    _ = _ := mul_one _

/-- `|w(ζ)| ≤ 1/(√π ℑζ)` for `ℑζ > 0` (from 7.7.2). -/
theorem norm_faddeeva_le_inv {ζ : ℂ} (hζ : 0 < ζ.im) : ‖faddeeva ζ‖ ≤ 1 / (√π * ζ.im) := by
  have hπ := Real.pi_pos
  rw [dlmf_7_7_2 hζ, norm_mul]
  have hbound : ∀ t : ℝ, ‖cexp (-(t : ℂ) ^ 2) / (t - ζ)‖ ≤ Real.exp (-1 * t ^ 2) / ζ.im := by
    intro t
    rw [norm_div, ← ofReal_pow, ← ofReal_neg, Complex.norm_exp_ofReal, neg_one_mul]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le hζ ?_
    calc ζ.im = |((t : ℂ) - ζ).im| := by simp [abs_of_pos hζ]
      _ ≤ ‖(t : ℂ) - ζ‖ := abs_im_le_norm _
  have hint : Integrable fun t : ℝ => Real.exp (-1 * t ^ 2) / ζ.im :=
    (integrable_exp_neg_mul_sq one_pos).div_const _
  have h1 := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  rw [integral_div, integral_gaussian, div_one] at h1
  have h2 : ‖1 / ((π : ℂ) * I)‖ = 1 / π := by
    rw [norm_div, norm_one, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hπ]
  rw [h2]
  calc 1 / π * ‖∫ t : ℝ, cexp (-(t : ℂ) ^ 2) / (t - ζ)‖ ≤ 1 / π * (√π / ζ.im) := by gcongr
    _ = 1 / (√π * ζ.im) := by
        have hs : √π * √π = π := Real.mul_self_sqrt hπ.le
        have h0 : 0 < √π := Real.sqrt_pos.2 hπ
        set r := √π
        rw [← hs]
        field_simp

/-- `|erfc z| ≤ |e^{−z²}|/(√π ℜz)` for `ℜz > 0`. -/
theorem norm_erfc_le_div {z : ℂ} (hz : 0 < z.re) :
    ‖erfc z‖ ≤ Real.exp (-(z ^ 2).re) / (√π * z.re) := by
  rw [erfc_eq_exp_mul_faddeeva, norm_mul, norm_cexp_neg_sq]
  have : ‖faddeeva (I * z)‖ ≤ 1 / (√π * z.re) := by
    have := norm_faddeeva_le_inv (ζ := I * z) (by simpa using hz)
    simpa using this
  calc Real.exp (-(z ^ 2).re) * ‖faddeeva (I * z)‖ ≤
      Real.exp (-(z ^ 2).re) * (1 / (√π * z.re)) := by gcongr
    _ = _ := by ring

/-- `|erfc z| ≤ 2 + |e^{−z²}|`. -/
theorem norm_erfc_le_two_add (z : ℂ) : ‖erfc z‖ ≤ 2 + Real.exp (-(z ^ 2).re) := by
  rcases le_or_gt 0 z.re with h | h
  · linarith [norm_erfc_le_exp h]
  · have e : erfc z = 2 - erfc (-z) := by rw [erfc_neg]; ring
    have h' := norm_erfc_le_exp (z := -z) (by simp; linarith)
    rw [neg_sq] at h'
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith

/-- `erfc(z(x)) → 0` if `ℜz → ∞` while `ℜ(z²)` stays bounded below. -/
theorem tendsto_erfc_zero_of {ι : Type*} {l : Filter ι} {z : ι → ℂ} {M : ℝ}
    (hre : Tendsto (fun x => (z x).re) l atTop) (hM : ∀ᶠ x in l, -M ≤ ((z x) ^ 2).re) :
    Tendsto (fun x => erfc (z x)) l (𝓝 0) := by
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  have h1 : Tendsto (fun x => Real.exp M / (√π * (z x).re)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hπ hre)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hM, hre.eventually_gt_atTop 0] with x hx hx0
  refine (norm_erfc_le_div hx0).trans ?_
  gcongr
  linarith

/-- `erfc(z(x)) → 2` if `ℜz → −∞` while `ℜ(z²)` stays bounded below. -/
theorem tendsto_erfc_two_of {ι : Type*} {l : Filter ι} {z : ι → ℂ} {M : ℝ}
    (hre : Tendsto (fun x => (z x).re) l atBot) (hM : ∀ᶠ x in l, -M ≤ ((z x) ^ 2).re) :
    Tendsto (fun x => erfc (z x)) l (𝓝 2) := by
  have h := tendsto_erfc_zero_of (z := fun x => -z x) (M := M)
    (by simpa using hre) (by simpa [neg_sq] using hM)
  have e : ∀ x, erfc (z x) = 2 - erfc (-z x) := fun x => by rw [erfc_neg]; ring
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := (2 : ℂ))).sub h

/-! ### `erfc(γ√t + κ/√t)` -/

/-- `erfcG γ κ t = erfc(γ√t + κ/√t)`. -/
noncomputable def erfcG (γ κ : ℂ) (t : ℝ) : ℂ := erfc (γ * (√t : ℝ) + κ / (√t : ℝ))

theorem tendsto_sqrt_atTop' : Tendsto (fun t : ℝ => √t) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun _ ht => (le_abs_self b).trans (Real.abs_le_sqrt ht)⟩

theorem tendsto_sqrt_nhdsGT : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ ht => Real.sqrt_pos.2 ht⟩

theorem erfcG_arg_sq (γ κ : ℂ) {t : ℝ} (ht : 0 < t) :
    (γ * (√t : ℝ) + κ / (√t : ℝ)) ^ 2 = γ ^ 2 * t + 2 * γ * κ + κ ^ 2 / t := by
  have hs : ((√t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  have h2 : ((√t : ℝ) : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [← h2]; field_simp; ring

theorem re_erfcG_arg_sq_ge {γ κ : ℂ} (hγ : 0 ≤ (γ ^ 2).re) (hκ : 0 ≤ (κ ^ 2).re) {t : ℝ}
    (ht : 0 < t) : -(2 * ‖γ‖ * ‖κ‖) ≤ ((γ * (√t : ℝ) + κ / (√t : ℝ)) ^ 2).re := by
  rw [erfcG_arg_sq γ κ ht]
  have h1 : (γ ^ 2 * (t : ℂ)).re = (γ ^ 2).re * t := by simp
  have h2 : (κ ^ 2 / (t : ℂ)).re = (κ ^ 2).re / t := by simp [Complex.div_ofReal_re]
  have h3 : -(2 * ‖γ‖ * ‖κ‖) ≤ (2 * γ * κ).re := by
    have := Complex.abs_re_le_norm (2 * γ * κ)
    rw [norm_mul, norm_mul, RCLike.norm_ofNat] at this
    linarith [abs_le.1 this]
  rw [add_re, add_re, h1, h2]
  have : 0 ≤ (γ ^ 2).re * t := mul_nonneg hγ ht.le
  have : 0 ≤ (κ ^ 2).re / t := div_nonneg hκ ht.le
  linarith

theorem re_erfcG_arg (γ κ : ℂ) (t : ℝ) :
    (γ * (√t : ℝ) + κ / (√t : ℝ)).re = γ.re * √t + κ.re / √t := by
  simp [Complex.div_ofReal_re]

/-- The derivative of `erfc(γ√t + κ/√t)`. -/
theorem hasDerivAt_erfcG (γ κ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (erfcG γ κ)
      (-(2 / ((√π : ℝ) : ℂ) * cexp (-(γ * (√t : ℝ) + κ / (√t : ℝ)) ^ 2)) *
        (γ * ((1 / (2 * √t) : ℝ) : ℂ) - κ * ((1 / (2 * t * √t) : ℝ) : ℂ))) t := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun t : ℝ => ((√t : ℝ) : ℂ)) ((1 / (2 * √t) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ((√t : ℝ) : ℂ)⁻¹)
      (-(((1 / (2 * √t) : ℝ) : ℂ)) / ((√t : ℝ) : ℂ) ^ 2) t :=
    h1.inv (ofReal_ne_zero.2 hs.ne')
  have h3 : HasDerivAt (fun t : ℝ => γ * ((√t : ℝ) : ℂ) + κ * ((√t : ℝ) : ℂ)⁻¹)
      (γ * ((1 / (2 * √t) : ℝ) : ℂ) - κ * ((1 / (2 * t * √t) : ℝ) : ℂ)) t := by
    have := (h1.const_mul γ).add (h2.const_mul κ)
    refine this.congr_deriv ?_
    have h2' : ((√t : ℝ) : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
    have hs' : ((√t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    rw [h2']
    push_cast
    field_simp
    ring
  have h4 := (hasDerivAt_erfc_complex _).comp t h3
  have e : erfcG γ κ = erfc ∘ fun t : ℝ => γ * ((√t : ℝ) : ℂ) + κ * ((√t : ℝ) : ℂ)⁻¹ := by
    funext t; simp [erfcG, div_eq_mul_inv]
  rw [e]
  simpa only [div_eq_mul_inv] using h4

theorem continuousOn_erfcG (γ κ : ℂ) : ContinuousOn (erfcG γ κ) (Ioi 0) :=
  fun _ ht => (hasDerivAt_erfcG γ κ ht).continuousAt.continuousWithinAt

/-- Bound: `|erfc(γ√t + κ/√t)| ≤ e^{2|γ||κ|}` for `ℜγ, ℜκ, ℜγ², ℜκ² ≥ 0`. -/
theorem norm_erfcG_le {γ κ : ℂ} (hγ : 0 ≤ γ.re) (hκ : 0 ≤ κ.re) (hγ2 : 0 ≤ (γ ^ 2).re)
    (hκ2 : 0 ≤ (κ ^ 2).re) {t : ℝ} (ht : 0 < t) : ‖erfcG γ κ t‖ ≤ Real.exp (2 * ‖γ‖ * ‖κ‖) := by
  refine (norm_erfc_le_exp ?_).trans (Real.exp_le_exp.2 ?_)
  · rw [re_erfcG_arg]
    have : 0 ≤ κ.re / √t := div_nonneg hκ (Real.sqrt_nonneg _)
    have : 0 ≤ γ.re * √t := mul_nonneg hγ (Real.sqrt_nonneg _)
    linarith
  · linarith [re_erfcG_arg_sq_ge hγ2 hκ2 ht]

theorem tendsto_erfcG_atTop {γ κ : ℂ} (hγ2 : 0 ≤ (γ ^ 2).re) (hκ2 : 0 ≤ (κ ^ 2).re) :
    (0 < γ.re → Tendsto (erfcG γ κ) atTop (𝓝 0)) ∧
      (γ.re < 0 → Tendsto (erfcG γ κ) atTop (𝓝 2)) := by
  have hM : ∀ᶠ t in atTop, -(2 * ‖γ‖ * ‖κ‖) ≤ ((γ * (√t : ℝ) + κ / (√t : ℝ)) ^ 2).re :=
    (eventually_gt_atTop 0).mono fun t ht => re_erfcG_arg_sq_ge hγ2 hκ2 ht
  have hk : Tendsto (fun t : ℝ => κ.re / √t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop'
  constructor
  · intro hγ
    refine tendsto_erfc_zero_of (M := 2 * ‖γ‖ * ‖κ‖) ?_ hM
    exact ((tendsto_sqrt_atTop'.const_mul_atTop hγ).atTop_add hk).congr
      fun t => (re_erfcG_arg γ κ t).symm
  · intro hγ
    refine tendsto_erfc_two_of (M := 2 * ‖γ‖ * ‖κ‖) ?_ hM
    exact ((tendsto_sqrt_atTop'.const_mul_atTop_of_neg hγ).atBot_add hk).congr
      fun t => (re_erfcG_arg γ κ t).symm

theorem tendsto_erfcG_zero {γ κ : ℂ} (hγ2 : 0 ≤ (γ ^ 2).re) (hκ2 : 0 ≤ (κ ^ 2).re) :
    (0 < κ.re → Tendsto (erfcG γ κ) (𝓝[>] 0) (𝓝 0)) ∧
      (κ.re < 0 → Tendsto (erfcG γ κ) (𝓝[>] 0) (𝓝 2)) := by
  have hM : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -(2 * ‖γ‖ * ‖κ‖) ≤ ((γ * (√t : ℝ) + κ / (√t : ℝ)) ^ 2).re :=
    eventually_nhdsWithin_of_forall fun t ht => re_erfcG_arg_sq_ge hγ2 hκ2 ht
  have hg : Tendsto (fun t : ℝ => γ.re * √t) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_sqrt_nhdsGT.mono_right nhdsWithin_le_nhds).const_mul γ.re
    simpa using this
  have hinv : Tendsto (fun t : ℝ => (√t)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT
  constructor
  · intro hκ
    refine tendsto_erfc_zero_of (M := 2 * ‖γ‖ * ‖κ‖) ?_ hM
    exact (hg.add_atTop (hinv.const_mul_atTop hκ)).congr
      fun t => by rw [re_erfcG_arg, div_eq_mul_inv]
  · intro hκ
    refine tendsto_erfc_two_of (M := 2 * ‖γ‖ * ‖κ‖) ?_ hM
    exact (hg.add_atBot (hinv.const_mul_atTop_of_neg hκ)).congr
      fun t => by rw [re_erfcG_arg, div_eq_mul_inv]

theorem tendsto_erfcG_zero_zero (γ : ℂ) : Tendsto (erfcG γ 0) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => γ * ((√t : ℝ) : ℂ) + 0 / ((√t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_ofReal.comp Real.continuous_sqrt).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this.const_mul γ
  have := (dlmf_7_2_i_erfc_entire.continuous.tendsto 0).comp h
  have e0 : erfc 0 = 1 := by rw [dlmf_7_2_2]; simp [erf]
  rw [e0] at this
  exact this

end Azurite.DLMF
