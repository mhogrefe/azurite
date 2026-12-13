/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section2
public import Azurite.Texts.DLMF.Chapter1.Section14TableSinImproper

@[expose] public section

/-!
# DLMF §7.2(iii)–(v): Fresnel integrals, auxiliary functions, Goodwin–Staton integral

Formalizations of <https://dlmf.nist.gov/7.2.iii>, <https://dlmf.nist.gov/7.2.iv> and
<https://dlmf.nist.gov/7.2.v>, equations 7.2.6–7.2.12.

Everything reduces to the error function through the rotation `κ = (√π/2)(1 − i)`
(`κ² = −πi/2`): `e^{πit²/2} = e^{−(κt)²}`, so `P(z) = ∫_0^z e^{πit²/2} dt = (∫_0^{κz} e^{−t²} dt)/κ`
(`fresnelP_eq`).

* 7.2.6: `fresnelF z`, the integral along the ray from `z` in the direction `e^{πi/4}` (where the
  integrand decays fastest; it converges for every `z`); `fresnelF_eq` (`𝓕(z) = (1 + i)/2 − P(z)`),
  `dlmf_7_2_6_contour` (any contour from `z` to `∞` inside `δ ≤ ph t ≤ π/2 − δ`),
  `dlmf_7_2_6_horizontal` (the horizontal ray `∫_z^{z+R}`, `R → ∞`, for `ℑz ≥ 0`: conditionally
  convergent on the real axis).
* 7.2.7, 7.2.8: `fresnelC`, `fresnelS` (segment integrals), `fresnelP_eq_C_add_S`.
* entire: `dlmf_7_2_iii_entire` (`𝓕`, `C`, `S`, `f`, `g`).
* 7.2.9: `dlmf_7_2_9_C`, `dlmf_7_2_9_S` (from the real Fresnel integrals of Table 1.14.2).
* 7.2.10, 7.2.11: `fresnelAuxF`, `fresnelAuxG`.
* 7.2.12: `goodwinStaton z` for `|ph z| < π` (`slitPlane`); `dlmf_7_2_12_integrable`, and
  `goodwinStaton_differentiableOn` (analytic there, by dominated differentiation).
-/

open Complex Filter Topology Set MeasureTheory Bornology
open scoped Real Interval

namespace Azurite.DLMF

/-! ### Segment integrals of entire functions -/

/-- `∫_0^z f(t) dt` along the segment from `0` to `z`. -/
noncomputable def originSegInt (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, f (z * s) * z

/-- The segment integral of an entire function is an entire primitive. -/
theorem hasDerivAt_originSegInt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (originSegInt f) (f z) z := by
  obtain ⟨F, hF⟩ := hf.isExactOn_univ
  have hF' : ∀ w, HasDerivAt F (f w) w := fun w => hF w (mem_univ w)
  have heq : originSegInt f = fun w => F w - F 0 := by
    funext w
    exact segment_eq_sub hF' hf.continuous (fun _ _ => rfl) w
  rw [heq]
  exact (hF' z).sub_const _

theorem originSegInt_zero (f : ℂ → ℂ) : originSegInt f 0 = 0 := by simp [originSegInt]

/-- Two entire primitives agreeing at `0` agree. -/
theorem originSegInt_eq_of_hasDerivAt {f F : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hF : ∀ w, HasDerivAt F (f w) w) (z : ℂ) : originSegInt f z = F z - F 0 :=
  segment_eq_sub hF hf.continuous (fun _ _ => rfl) z

/-! ### The rotation `κ = (√π/2)(1 − i)` -/

/-- `κ = (√π/2)(1 − i)`, with `κ² = −πi/2`. -/
noncomputable def fresnelκ : ℂ := ((√π / 2 : ℝ) : ℂ) * (1 - I)

theorem fresnelκ_sq : fresnelκ ^ 2 = -(π / 2 * I) := by
  have h : ((√π / 2 : ℝ) : ℂ) ^ 2 = π / 4 := by
    rw [← ofReal_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]; push_cast; ring
  rw [fresnelκ, mul_pow, h]
  ring_nf
  rw [I_sq]
  ring

theorem fresnelκ_ne_zero : fresnelκ ≠ 0 := by
  rw [fresnelκ]
  refine mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) ?_
  intro h
  have := congrArg im h
  simp at this

/-- `(√π/2)/κ = (1 + i)/2`. -/
theorem sqrt_pi_div_two_div_fresnelκ : ((√π / 2 : ℝ) : ℂ) / fresnelκ = (1 + I) / 2 := by
  have hs : ((√π / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h1 : (1 - I) ≠ 0 := by
    intro h; have := congrArg im h; simp at this
  rw [fresnelκ, div_mul_cancel_left₀ hs, inv_eq_one_div, div_eq_div_iff h1 two_ne_zero]
  ring_nf
  rw [I_sq]
  ring

/-- `e^{πiz²/2} = e^{−(κz)²}`. -/
theorem cexp_fresnel_eq (z : ℂ) : cexp (π / 2 * I * z ^ 2) = cexp (-(fresnelκ * z) ^ 2) := by
  congr 1
  rw [mul_pow, fresnelκ_sq]
  ring

/-! ### `P(z) = ∫_0^z e^{πit²/2} dt` -/

/-- `P(z) = ∫_0^z e^{πit²/2} dt`. -/
noncomputable def fresnelP (z : ℂ) : ℂ := originSegInt (fun w => cexp (π / 2 * I * w ^ 2)) z

theorem differentiable_cexp_fresnel : Differentiable ℂ fun w : ℂ => cexp (π / 2 * I * w ^ 2) := by
  fun_prop

theorem hasDerivAt_fresnelP (z : ℂ) : HasDerivAt fresnelP (cexp (π / 2 * I * z ^ 2)) z :=
  hasDerivAt_originSegInt differentiable_cexp_fresnel z

/-- **`P(z) = (∫_0^{κz} e^{−t²} dt)/κ`.** -/
theorem fresnelP_eq (z : ℂ) : fresnelP z = erfPrim (fresnelκ * z) / fresnelκ := by
  have hF : ∀ w, HasDerivAt (fun w => erfPrim (fresnelκ * w) / fresnelκ)
      (cexp (π / 2 * I * w ^ 2)) w := by
    intro w
    have h := ((hasDerivAt_erfPrim (fresnelκ * w)).comp w
      ((hasDerivAt_id w).const_mul fresnelκ)).div_const fresnelκ
    convert h using 1
    · rfl
    · rw [cexp_fresnel_eq]
      field_simp [fresnelκ_ne_zero]
  rw [fresnelP, originSegInt_eq_of_hasDerivAt differentiable_cexp_fresnel hF, mul_zero,
    erfPrim_zero,
    zero_div, sub_zero]

/-- A segment integral of an entire function that is real on the real axis, at a real point. -/
theorem originSegInt_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f) {g : ℝ → ℝ}
    (hfg : ∀ t : ℝ, f t = g t) (x : ℝ) :
    originSegInt f x = ((∫ t in (0 : ℝ)..x, g t : ℝ) : ℂ) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => originSegInt f t) (f t) t :=
    fun t _ => (hasDerivAt_originSegInt hf t).comp_ofReal
  have hc : Continuous fun t : ℝ => f t := hf.continuous.comp continuous_ofReal
  rw [← intervalIntegral.integral_ofReal]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  rw [ofReal_zero, originSegInt_zero, sub_zero] at this
  rw [← this]
  exact intervalIntegral.integral_congr fun t _ => hfg t

/-! ### Definitions -/

/-- The direction `e^{πi/4} = (1 + i)/√2`. -/
noncomputable def fresnelω : ℂ := (1 + I) / ((√2 : ℝ) : ℂ)

/-- **DLMF 7.2.6**: the Fresnel integral `𝓕(z) = ∫_z^∞ e^{πit²/2} dt`, along the ray from `z` in
the direction `e^{πi/4}` (it converges for every `z`; other paths: `dlmf_7_2_6_contour`,
`dlmf_7_2_6_horizontal`). -/
noncomputable def fresnelF (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), cexp (π / 2 * I * (z + s * fresnelω) ^ 2) * fresnelω

/-- **DLMF 7.2.7**: `C(z) = ∫_0^z cos(πt²/2) dt`. -/
noncomputable def fresnelC (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, Complex.cos (π / 2 * (z * s) ^ 2) * z

/-- **DLMF 7.2.8**: `S(z) = ∫_0^z sin(πt²/2) dt`. -/
noncomputable def fresnelS (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, Complex.sin (π / 2 * (z * s) ^ 2) * z

/-- **DLMF 7.2.10**: `f(z) = (½ − S(z)) cos(πz²/2) − (½ − C(z)) sin(πz²/2)`. -/
noncomputable def fresnelAuxF (z : ℂ) : ℂ :=
  (1 / 2 - fresnelS z) * Complex.cos (π / 2 * z ^ 2) -
    (1 / 2 - fresnelC z) * Complex.sin (π / 2 * z ^ 2)

/-- **DLMF 7.2.11**: `g(z) = (½ − C(z)) cos(πz²/2) + (½ − S(z)) sin(πz²/2)`. -/
noncomputable def fresnelAuxG (z : ℂ) : ℂ :=
  (1 / 2 - fresnelC z) * Complex.cos (π / 2 * z ^ 2) +
    (1 / 2 - fresnelS z) * Complex.sin (π / 2 * z ^ 2)

/-- **DLMF 7.2.12**: the Goodwin–Staton integral `G(z) = ∫_0^∞ e^{−t²}/(t + z) dt`, for
`|ph z| < π` (`z ∈ slitPlane`; elsewhere a junk value). -/
noncomputable def goodwinStaton (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / (t + z)

/-! ### `C`, `S` and `P` -/

theorem fresnelC_eq : fresnelC = originSegInt fun w => Complex.cos (π / 2 * w ^ 2) := rfl

theorem fresnelS_eq : fresnelS = originSegInt fun w => Complex.sin (π / 2 * w ^ 2) := rfl

theorem hasDerivAt_fresnelC (z : ℂ) : HasDerivAt fresnelC (Complex.cos (π / 2 * z ^ 2)) z := by
  rw [fresnelC_eq]
  exact hasDerivAt_originSegInt (f := fun w => Complex.cos (π / 2 * w ^ 2)) (by fun_prop) z

theorem hasDerivAt_fresnelS (z : ℂ) : HasDerivAt fresnelS (Complex.sin (π / 2 * z ^ 2)) z := by
  rw [fresnelS_eq]
  exact hasDerivAt_originSegInt (f := fun w => Complex.sin (π / 2 * w ^ 2)) (by fun_prop) z

/-- `P = C + iS`. -/
theorem fresnelP_eq_C_add_S (z : ℂ) : fresnelP z = fresnelC z + I * fresnelS z := by
  rw [fresnelP, originSegInt, fresnelC, fresnelS, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [show (π : ℂ) / 2 * I * (z * s) ^ 2 = (π / 2 * (z * s) ^ 2) * I by ring, Complex.exp_mul_I]
  ring

theorem fresnelC_ofReal (x : ℝ) :
    fresnelC x = ((∫ t in (0 : ℝ)..x, Real.cos (π / 2 * t ^ 2) : ℝ) : ℂ) := by
  rw [fresnelC_eq]
  exact originSegInt_ofReal (by fun_prop) (fun t => by push_cast; rfl) x

theorem fresnelS_ofReal (x : ℝ) :
    fresnelS x = ((∫ t in (0 : ℝ)..x, Real.sin (π / 2 * t ^ 2) : ℝ) : ℂ) := by
  rw [fresnelS_eq]
  exact originSegInt_ofReal (by fun_prop) (fun t => by push_cast; rfl) x

theorem sqrt_div_two_sqrt_self {a : ℝ} (ha : 0 < a) : √a / (2 * √a) = 1 / 2 := by
  have : 0 < √a := Real.sqrt_pos.mpr ha
  field_simp

/-- **DLMF 7.2.9**: `C(x) → ½` as `x → ∞`. -/
theorem dlmf_7_2_9_C : Tendsto (fun x : ℝ => fresnelC x) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_cos_mul_sq (a := π / 2) (by positivity)
  rw [sqrt_div_two_sqrt_self (by positivity)] at h
  have h' := (continuous_ofReal.tendsto _).comp h
  rw [show (((1 : ℝ) / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at h'
  simp only [fresnelC_ofReal]
  exact h'

/-- **DLMF 7.2.9**: `S(x) → ½` as `x → ∞`. -/
theorem dlmf_7_2_9_S : Tendsto (fun x : ℝ => fresnelS x) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_sin_mul_sq (a := π / 2) (by positivity)
  rw [sqrt_div_two_sqrt_self (by positivity)] at h
  have h' := (continuous_ofReal.tendsto _).comp h
  rw [show (((1 : ℝ) / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at h'
  simp only [fresnelS_ofReal]
  exact h'

/-- `P(x) → (1 + i)/2` along the real axis. -/
theorem tendsto_fresnelP_ofReal : Tendsto (fun x : ℝ => fresnelP x) atTop (𝓝 ((1 + I) / 2)) := by
  have := dlmf_7_2_9_C.add (dlmf_7_2_9_S.const_mul I)
  simp only [← fresnelP_eq_C_add_S] at this
  convert this using 2
  ring

/-! ### The Fresnel integral `𝓕` -/

theorem fresnelκ_mul_ω : fresnelκ * fresnelω = ((√π / √2 : ℝ) : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [fresnelκ, fresnelω]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **`𝓕(z) = ((1 + i)/2) erfc(κz)`.** -/
theorem fresnelF_eq_erfc (z : ℂ) : fresnelF z = (1 + I) / 2 * erfc (fresnelκ * z) := by
  have hc0 : 0 < √π / √2 := by positivity
  have hint : ∀ s : ℝ, cexp (π / 2 * I * (z + s * fresnelω) ^ 2) * fresnelω =
      fresnelω * (fun u : ℝ => cexp (-(fresnelκ * z + u) ^ 2)) (√π / √2 * s) := by
    intro s
    rw [cexp_fresnel_eq, mul_comm]
    congr 2
    rw [mul_add, show fresnelκ * (s * fresnelω) = fresnelκ * fresnelω * s by ring,
      fresnelκ_mul_ω]
    push_cast
    ring
  rw [fresnelF, integral_congr_ae (ae_of_all _ hint), integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ => cexp (-(fresnelκ * z + u) ^ 2)) 0 hc0, mul_zero,
    erfc, real_smul]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hκ := fresnelκ_ne_zero
  have hω : fresnelω = ((√π / √2 : ℝ) : ℂ) / fresnelκ := by
    rw [eq_div_iff hκ, mul_comm, fresnelκ_mul_ω]
  rw [hω, show (1 + I) / 2 = ((√π / 2 : ℝ) : ℂ) / fresnelκ from sqrt_pi_div_two_div_fresnelκ.symm]
  have hc' : ((√π / √2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc0.ne'
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp

/-- **`𝓕(z) = (1 + i)/2 − ∫_0^z e^{πit²/2} dt`.** -/
theorem fresnelF_eq (z : ℂ) : fresnelF z = (1 + I) / 2 - fresnelP z := by
  rw [fresnelF_eq_erfc, dlmf_7_2_2, erf_eq, fresnelP_eq]
  have hκ := fresnelκ_ne_zero
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h := sqrt_pi_div_two_div_fresnelκ
  rw [← h]
  push_cast
  field_simp

/-- **DLMF §7.2(iii)**: `𝓕`, `C`, `S`, `f`, `g` are entire. -/
theorem dlmf_7_2_iii_entire :
    Differentiable ℂ fresnelF ∧ Differentiable ℂ fresnelC ∧ Differentiable ℂ fresnelS ∧
      Differentiable ℂ fresnelAuxF ∧ Differentiable ℂ fresnelAuxG := by
  have hC : Differentiable ℂ fresnelC := fun z => (hasDerivAt_fresnelC z).differentiableAt
  have hS : Differentiable ℂ fresnelS := fun z => (hasDerivAt_fresnelS z).differentiableAt
  have hP : Differentiable ℂ fresnelP := fun z => (hasDerivAt_fresnelP z).differentiableAt
  refine ⟨?_, hC, hS, ?_, ?_⟩
  · have : fresnelF = fun z => (1 + I) / 2 - fresnelP z := funext fresnelF_eq
    rw [this]
    exact (differentiable_const _).sub hP
  · unfold fresnelAuxF
    fun_prop
  · unfold fresnelAuxG
    fun_prop

/-! ### Other paths for 7.2.6 -/

/-- The sector `δ ≤ ph z ≤ π/2 − δ`, in which `e^{πiz²/2}` decays. -/
def fresnelSector (δ : ℝ) : Set ℂ := {z | δ ≤ arg z ∧ arg z ≤ π / 2 - δ}

/-- `ph(κz) = ph z − π/4` for `0 ≤ ph z ≤ π/2`, `z ≠ 0`. -/
theorem arg_fresnelκ_mul {z : ℂ} (hz : z ≠ 0) (h0 : 0 ≤ arg z) (h1 : arg z ≤ π / 2) :
    arg (fresnelκ * z) = arg z - π / 4 := by
  set φ := arg z
  have hz' : (‖z‖ : ℂ) * (Real.cos φ + Real.sin φ * I) = z := by
    have := norm_mul_cos_add_sin_mul_I z
    push_cast at this ⊢
    exact this
  have hrot : (1 - I) * (Real.cos φ + Real.sin φ * I) =
      ((√2 : ℝ) : ℂ) * (Real.cos (φ - π / 4) + Real.sin (φ - π / 4) * I) := by
    rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
    generalize Real.cos φ = a, Real.sin φ = b
    simp only [ofReal_add, ofReal_sub, ofReal_mul, ofReal_div, ofReal_ofNat]
    linear_combination (-(b : ℂ)) * I_sq - ((a : ℂ) + b + (b - a) * I) / 2 * h2
  have hκz : fresnelκ * z = ((√π / 2 * (√2 * ‖z‖) : ℝ) : ℂ) *
      (Real.cos (φ - π / 4) + Real.sin (φ - π / 4) * I) := by
    conv_lhs => rw [← hz']
    rw [fresnelκ]
    calc ((√π / 2 : ℝ) : ℂ) * (1 - I) * ((‖z‖ : ℂ) * (Real.cos φ + Real.sin φ * I))
        = ((√π / 2 : ℝ) : ℂ) * ‖z‖ * ((1 - I) * (Real.cos φ + Real.sin φ * I)) := by ring
      _ = ((√π / 2 : ℝ) : ℂ) * ‖z‖ * (((√2 : ℝ) : ℂ) *
            (Real.cos (φ - π / 4) + Real.sin (φ - π / 4) * I)) := by rw [hrot]
      _ = _ := by simp only [ofReal_mul]; ring
  rw [hκz, ofReal_cos, ofReal_sin, arg_mul_cos_add_sin_mul_I (by positivity)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

/-- `κ` maps the Fresnel sector into the error-function sector. -/
theorem tendsto_fresnelκ_mul {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z => fresnelκ * z) (cobounded ℂ ⊓ 𝓟 (fresnelSector δ))
      (cobounded ℂ ⊓ 𝓟 (erfSector δ)) := by
  refine Tendsto.inf (tendsto_mul_left_cobounded fresnelκ_ne_zero)
    (tendsto_principal_principal.2 ?_)
  rintro z ⟨h0, h1⟩
  have hz : z ≠ 0 := by
    rintro rfl; rw [arg_zero] at h0; linarith
  show |arg (fresnelκ * z)| ≤ π / 4 - δ
  rw [arg_fresnelκ_mul hz (by linarith) (by linarith), abs_le]
  constructor <;> linarith

/-- `P(z) → (1 + i)/2` as `z → ∞` in `δ ≤ ph z ≤ π/2 − δ`. -/
theorem tendsto_fresnelP_sector {δ : ℝ} (hδ : 0 < δ) :
    Tendsto fresnelP (cobounded ℂ ⊓ 𝓟 (fresnelSector δ)) (𝓝 ((1 + I) / 2)) := by
  have h := ((tendsto_erfPrim_sector hδ).comp (tendsto_fresnelκ_mul hδ)).div_const fresnelκ
  rw [sqrt_pi_div_two_div_fresnelκ] at h
  exact h.congr fun z => (fresnelP_eq z).symm

/-- **DLMF 7.2.6 along any path**: for a contour `c` from `z` going to `∞` inside
`δ ≤ ph t ≤ π/2 − δ` (`δ > 0`), `∫_z^∞ e^{πit²/2} dt = 𝓕(z)`. -/
theorem dlmf_7_2_6_contour {z : ℂ} {c : ℝ → ℂ} {a δ : ℝ} (hδ : 0 < δ) (hca : c a = z)
    (hc : ∀ b, a ≤ b → IsContour c a b)
    (hlim : Tendsto c atTop (cobounded ℂ ⊓ 𝓟 (fresnelSector δ))) :
    ContourConvergesAtTop (fun t => cexp (π / 2 * I * t ^ 2)) c a (fresnelF z) := by
  have heq : ∀ᶠ b in atTop, fresnelP (c b) - fresnelP z =
      contourIntegral (fun t => cexp (π / 2 * I * t ^ 2)) c a b := by
    filter_upwards [eventually_ge_atTop a] with b hb
    rw [contourIntegral_eq_sub_of_hasDerivAt (hc b hb) (U := univ) (fun _ _ => mem_univ _)
      (fun w _ => hasDerivAt_fresnelP w) differentiable_cexp_fresnel.continuous.continuousOn, hca]
  rw [fresnelF_eq]
  exact (((tendsto_fresnelP_sector hδ).comp hlim).sub_const (fresnelP z)).congr' heq

/-- The vertical estimate `|∫_u^{u+iy} e^{πit²/2} dt| ≤ 1/(πu)` for `u > 0`, `y ≥ 0`. -/
theorem norm_fresnelP_sub_le {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    ‖fresnelP (u + y * I) - fresnelP u‖ ≤ 1 / (π * u) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => fresnelP (u + s * y * I))
      (cexp (π / 2 * I * (u + s * y * I) ^ 2) * (y * I)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℂ => (u : ℂ) + s * y * I) (y * I) (s : ℂ) := by
      have := ((hasDerivAt_id (s : ℂ)).mul_const ((y : ℂ) * I)).const_add (u : ℂ)
      simpa [mul_assoc] using this
    exact ((hasDerivAt_fresnelP _).comp (s : ℂ) h1).comp_ofReal
  have hc : Continuous fun s : ℝ => cexp (π / 2 * I * ((u : ℂ) + s * y * I) ^ 2) * (y * I) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at hftc
  rw [← hftc]
  have hpu : 0 < π * u := by positivity
  have hbound : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) 1 →
      ‖cexp (π / 2 * I * ((u : ℂ) + s * y * I) ^ 2) * (y * I)‖ ≤
        y * Real.exp (-(π * u * y) * s) := by
    refine ae_of_all _ fun s _ => ?_
    rw [norm_mul, Complex.norm_exp, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hy, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq (congrArg Real.exp ?_)) hy
    have : (π / 2 * I * ((u : ℂ) + s * y * I) ^ 2 : ℂ) =
        ((-(π * u * y) * s : ℝ) : ℂ) + ((π / 2 * (u ^ 2 - s ^ 2 * y ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      linear_combination ((π : ℂ) * u * s * y + π / 2 * s ^ 2 * y ^ 2 * I) * I_sq
    rw [this, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  have hg : Continuous fun s : ℝ => y * Real.exp (-(π * u * y) * s) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
    (hg.intervalIntegrable 0 1)).trans ?_
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => -Real.exp (-(π * u * y) * s) / (π * u))
      (y * Real.exp (-(π * u * y) * s)) s := by
    intro s _
    have := ((Real.hasDerivAt_exp (-(π * u * y) * s)).comp s
      ((hasDerivAt_id s).const_mul (-(π * u * y)))).neg.div_const (π * u)
    convert this using 1
    · funext x; simp only [Function.comp_def, Pi.neg_apply]
    · simp only [mul_one]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg.intervalIntegrable 0 1)]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [div_sub_div_same, div_le_div_iff_of_pos_right hpu]
  have := Real.exp_pos (-(π * u * y))
  linarith

/-- **DLMF 7.2.6 along the horizontal ray** from `z`, `ℑz ≥ 0` (conditionally convergent when
`ℑz = 0`): `lim_{R→∞} ∫_0^R e^{πi(z+s)²/2} ds = 𝓕(z)`. -/
theorem dlmf_7_2_6_horizontal {z : ℂ} (hz : 0 ≤ z.im) :
    Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, cexp (π / 2 * I * (z + s) ^ 2)) atTop
      (𝓝 (fresnelF z)) := by
  have heq : ∀ R : ℝ, ∫ s in (0 : ℝ)..R, cexp (π / 2 * I * (z + s) ^ 2) =
      fresnelP (z + R) - fresnelP z :=
    fun R => integral_shift_eq_sub hasDerivAt_fresnelP differentiable_cexp_fresnel.continuous
      (fun _ _ => rfl) z R
  simp only [heq, fresnelF_eq]
  refine Tendsto.sub_const ?_ _
  have h1 : Tendsto (fun R : ℝ => fresnelP ((z.re + R : ℝ) : ℂ)) atTop (𝓝 ((1 + I) / 2)) :=
    tendsto_fresnelP_ofReal.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h2 : Tendsto (fun R : ℝ => fresnelP (z + R) - fresnelP ((z.re + R : ℝ) : ℂ)) atTop
      (𝓝 0) := by
    have hg : Tendsto (fun R : ℝ => 1 / (π * (z.re + R))) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_left _ z.re tendsto_id).const_mul_atTop Real.pi_pos)
      simpa [Function.comp_def, one_div] using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_gt_atTop (-z.re)] with R hR
    have h := norm_fresnelP_sub_le (u := z.re + R) (y := z.im) (by linarith) hz
    have hzR : ((z.re + R : ℝ) : ℂ) + z.im * I = z + R := by apply Complex.ext <;> simp
    rw [hzR] at h
    exact h
  have := h1.add h2
  simp only [add_sub_cancel, add_zero] at this
  exact this

/-! ### The Goodwin–Staton integral -/

/-- In `slitPlane`, `|t + z₀| ≥ d₀ = max (ℜz₀) |ℑz₀| > 0` for every `t ≥ 0`. -/
theorem norm_add_ge_of_slitPlane {z₀ : ℂ} (hz : z₀ ∈ slitPlane) :
    0 < max z₀.re |z₀.im| ∧ ∀ t : ℝ, 0 ≤ t → max z₀.re |z₀.im| ≤ ‖(t : ℂ) + z₀‖ := by
  refine ⟨?_, fun t ht => max_le ?_ ?_⟩
  · rcases hz with h | h
    · exact lt_max_of_lt_left h
    · exact lt_max_of_lt_right (abs_pos.mpr h)
  · refine le_trans ?_ (re_le_norm _)
    simp only [add_re, ofReal_re]
    linarith
  · refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
    simp

/-- **DLMF 7.2.12**: the integral converges for `|ph z| < π`. -/
theorem dlmf_7_2_12_integrable {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ) ^ 2) / (t + z)) (Ioi 0) := by
  obtain ⟨hd, hge⟩ := norm_add_ge_of_slitPlane hz
  set d := max z.re |z.im|
  have hg : IntegrableOn (fun t : ℝ => d⁻¹ * Real.exp (-1 * t ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul _).integrableOn
  refine hg.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have hne : (t : ℂ) + z ≠ 0 := fun h => by
      have := hge t (le_of_lt ht); rw [h, norm_zero] at this; linarith
    exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ) ^ 2)).continuousAt.div
      (continuous_ofReal.add continuous_const).continuousAt hne).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have h := hge t (le_of_lt ht)
    rw [norm_div, Complex.norm_exp, div_le_iff₀ (hd.trans_le h), mul_comm]
    have hre : (-(t : ℂ) ^ 2).re = -1 * t ^ 2 := by simp [sq]
    rw [hre]
    calc Real.exp (-1 * t ^ 2) = d * (d⁻¹ * Real.exp (-1 * t ^ 2)) := by field_simp
      _ ≤ ‖(t : ℂ) + z‖ * (d⁻¹ * Real.exp (-1 * t ^ 2)) :=
          mul_le_mul_of_nonneg_right h (by positivity)

/-- The Goodwin–Staton integral is analytic in `|ph z| < π`. -/
theorem goodwinStaton_differentiableOn : DifferentiableOn ℂ goodwinStaton slitPlane := by
  intro z₀ hz₀
  obtain ⟨hd, hge⟩ := norm_add_ge_of_slitPlane hz₀
  set d := max z₀.re |z₀.im|
  have hball : ∀ z ∈ Metric.ball z₀ (d / 2), ∀ t : ℝ, 0 ≤ t → d / 2 ≤ ‖(t : ℂ) + z‖ := by
    intro z hz t ht
    have h1 := hge t ht
    have h2 : ‖z - z₀‖ < d / 2 := by rwa [← dist_eq_norm]
    have : ‖(t : ℂ) + z₀‖ ≤ ‖(t : ℂ) + z‖ + ‖z - z₀‖ := by
      calc ‖(t : ℂ) + z₀‖ = ‖((t : ℂ) + z) - (z - z₀)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hne : ∀ z ∈ Metric.ball z₀ (d / 2), ∀ t : ℝ, 0 ≤ t → (t : ℂ) + z ≠ 0 := by
    intro z hz t ht h
    have := hball z hz t ht
    rw [h, norm_zero] at this
    linarith
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hcont : ∀ z ∈ Metric.ball z₀ (d / 2), AEStronglyMeasurable
      (fun t : ℝ => cexp (-(t : ℂ) ^ 2) / (t + z)) μ := by
    intro z hz
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ) ^ 2)).continuousAt.div
      (continuous_ofReal.add continuous_const).continuousAt
        (hne z hz t (le_of_lt ht))).continuousWithinAt
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (z : ℂ) (t : ℝ) => cexp (-(t : ℂ) ^ 2) / (t + z))
    (F' := fun (z : ℂ) (t : ℝ) => -(cexp (-(t : ℂ) ^ 2) / (t + z) ^ 2))
    (bound := fun t : ℝ => (d / 2)⁻¹ ^ 2 * Real.exp (-1 * t ^ 2)) (x₀ := z₀)
    (Metric.ball_mem_nhds (ε := d / 2) z₀ (half_pos hd))
    (eventually_of_mem (Metric.ball_mem_nhds (ε := d / 2) z₀ (half_pos hd)) hcont)
    (dlmf_7_2_12_integrable hz₀)
    (by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have h0 := hne z₀ (Metric.mem_ball_self (by positivity)) t (le_of_lt ht)
      exact (((by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ) ^ 2)).continuousAt.div
        ((continuous_ofReal.add continuous_const).pow 2).continuousAt
          (pow_ne_zero 2 h0)).neg).continuousWithinAt)
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht z hz => ?_)
      have h := hball z hz t (le_of_lt ht)
      rw [norm_neg, norm_div, norm_pow, Complex.norm_exp]
      have hre : (-(t : ℂ) ^ 2).re = -1 * t ^ 2 := by simp [sq]
      rw [hre, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 2))
    (((integrable_exp_neg_mul_sq one_pos).const_mul _).integrableOn)
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht z hz => ?_)
      have h0 := hne z hz t (le_of_lt ht)
      have := ((hasDerivAt_id z).const_add (t : ℂ)).inv h0
      have h2 := this.const_mul (cexp (-(t : ℂ) ^ 2))
      convert h2 using 1
      · funext w; simp [div_eq_mul_inv]
      · simp only [id]
        field_simp)
  exact hderiv.2.differentiableAt.differentiableWithinAt

end Azurite.DLMF
