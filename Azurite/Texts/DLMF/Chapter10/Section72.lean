/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8Transition
public import Azurite.Texts.DLMF.Chapter9.Section6Principal
public import Azurite.Texts.DLMF.Chapter10.Section28
public import Azurite.Texts.DLMF.Chapter10.Section36

@[expose] public section

/-!
# DLMF §10.72: Mathematical applications

§10.72 surveys which Bessel functions approximate the solutions of `w″ = (u²f(z) + g(z))w` (10.72.1 = 2.8.1,
`IsParamSolution`) near a transition point `z₀`. Formalized here are the exact statements behind the survey: the model
equations, whose solutions are the approximants, and the change of variables which leads to them.

* `dlmf_10_72_model`, `dlmf_10_72_model_cyl`: `w″ = (±u²z^λ + ρ/z²)w` has the solutions `z^{1/2}𝒵_ν(2uz^{(λ+2)/2}/(λ+2))`
  (`z^{1/2}𝒞_ν` for `−u²`) with `((λ + 2)ν)² = 1 + 4ρ`; `dlmf_10_72_wronskian`: `I_ν` and `K_ν` give independent ones. The order is
  * `1/(λ + 2)` for `ρ = 0` (`dlmf_10_72_i`), as DLMF states with its exception, a double pole of `g`;
  * `1/3` for a simple turning point (`dlmf_10_72_i_airy`: `Ai(u^{2/3}x)` is one of these functions);
  * `(1 + 4ρ)^{1/2}` for a simple pole (`dlmf_10_72_ii`).
* `dlmf_10_72_iii`: `f = (z − α)/z²`, `g = ρ/z²`, a turning point `α` which coalesces with the double pole `0`: the order
  `(1 + 4ρ − 4u²α)^{1/2}` depends on `u` and `α`.
* `exists_transition_variable`: if `f = (z − z₀)^λh`, `h` analytic, `h(z₀) ≠ 0`, `ℜλ > −2`, there is an analytic variable
  `ξ = (z − z₀)e^{ℓ}` with "`ξ^λξ′² = f`". For `λ = m ∈ ℕ` this is the transformation 2.8.8 at a turning point of order `m`
  (`dlmf_10_72_i_transition`), known in §2.8(i) for `m = 0, 1`.

Not formalized: the uniform approximations themselves. For simple turning points and simple poles they are those of §2.8(iii), (iv);
for the other cases DLMF gives only references.
-/

open Complex Filter Topology Set

namespace Azurite.DLMF

/-! ### The model equations -/

/-- The domain on which `z^{1/2}𝒵_ν(cz^q)` is defined with principal values, off the cuts. -/
noncomputable def modelDomain (c q : ℂ) : Set ℂ := slitPlane ∩ (fun z : ℂ => c * z ^ q) ⁻¹' slitPlane

theorem isOpen_modelDomain (c q : ℂ) : IsOpen (modelDomain c q) := isOpen_cylDomain c q

/-- **§10.72, the model equation** `w″ = (u²z^λ + ρ/z²)w`, `λ ≠ −2`: solutions `z^{1/2}𝒵_ν(2uz^{(λ+2)/2}/(λ+2))`,
`((λ + 2)ν)² = 1 + 4ρ`. -/
theorem dlmf_10_72_model (A B : ℂ) {u lam ν ρ : ℂ} (hl : lam + 2 ≠ 0) (hν : ((lam + 2) * ν) ^ 2 = 1 + 4 * ρ) :
    IsParamSolution (modelDomain (2 * u / (lam + 2)) ((lam + 2) / 2)) u (fun z => z ^ lam) (fun z => ρ / z ^ 2)
      fun z => z ^ (1 / 2 : ℂ) * modBesselZ A B ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) := by
  constructor
  · intro z hz
    exact ((hasDerivAt_cpow_const' _ hz.1).mul (((hasDerivAt_modBesselZ_ode A B ν hz.2).1).comp z
      (hasDerivAt_lam_cpow _ _ hz.1))).differentiableAt.differentiableWithinAt
  · intro z hz
    have h := dlmf_10_36_13_5 A B ν (2 * u / (lam + 2)) ((lam + 2) / 2) (1 / 2) hz.1 hz.2
    have hz0 := slitPlane_ne_zero hz.1
    change deriv (deriv (modF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν)) z =
      (u ^ 2 * z ^ lam + ρ / z ^ 2) * modF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν z
    rw [show 2 * ((lam + 2) / 2) = lam + 2 by ring, cpow_add _ _ hz0, cpow_ofNat] at h
    have e1 : (2 * u / (lam + 2)) ^ 2 * ((lam + 2) / 2) ^ 2 = u ^ 2 := by field_simp
    generalize deriv (deriv (modF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν)) z = D2 at h ⊢
    generalize deriv (modF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν) z = D1 at h ⊢
    generalize modF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν z = W at h ⊢
    generalize z ^ lam = Z at h ⊢
    refine mul_left_cancel₀ (pow_ne_zero 2 hz0) ?_
    have e2 : z ^ 2 * ((u ^ 2 * Z + ρ / z ^ 2) * W) = (u ^ 2 * Z * z ^ 2 + ρ) * W := by field_simp
    rw [e2]
    linear_combination h + Z * z ^ 2 * W * e1 + W / 4 * hν

/-- The same with `−u²`: `w″ = (−u²z^λ + ρ/z²)w` and the cylinder functions `𝒞_ν`. -/
theorem dlmf_10_72_model_cyl (A B : ℂ) {u lam ν ρ : ℂ} (hl : lam + 2 ≠ 0) (hν : ((lam + 2) * ν) ^ 2 = 1 + 4 * ρ) :
    IsParamSolution (modelDomain (2 * u / (lam + 2)) ((lam + 2) / 2)) u (fun z => -z ^ lam) (fun z => ρ / z ^ 2)
      fun z => z ^ (1 / 2 : ℂ) * cylinderC A B ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) := by
  constructor
  · intro z hz
    exact ((hasDerivAt_cpow_const' _ hz.1).mul (((hasDerivAt_cylinderC_ode A B ν hz.2).1).comp z
      (hasDerivAt_lam_cpow _ _ hz.1))).differentiableAt.differentiableWithinAt
  · intro z hz
    have h := dlmf_10_13_5 A B ν (2 * u / (lam + 2)) ((lam + 2) / 2) (1 / 2) hz.1 hz.2
    have hz0 := slitPlane_ne_zero hz.1
    change deriv (deriv (cylF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν)) z =
      (u ^ 2 * -z ^ lam + ρ / z ^ 2) * cylF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν z
    rw [show 2 * ((lam + 2) / 2) = lam + 2 by ring, cpow_add _ _ hz0, cpow_ofNat] at h
    have e1 : (2 * u / (lam + 2)) ^ 2 * ((lam + 2) / 2) ^ 2 = u ^ 2 := by field_simp
    generalize deriv (deriv (cylF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν)) z = D2 at h ⊢
    generalize deriv (cylF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν) z = D1 at h ⊢
    generalize cylF A B (1 / 2) ((lam + 2) / 2) (2 * u / (lam + 2)) ν z = W at h ⊢
    generalize z ^ lam = Z at h ⊢
    refine mul_left_cancel₀ (pow_ne_zero 2 hz0) ?_
    have e2 : z ^ 2 * ((u ^ 2 * -Z + ρ / z ^ 2) * W) = (-(u ^ 2 * Z * z ^ 2) + ρ) * W := by field_simp
    rw [e2]
    linear_combination h - Z * z ^ 2 * W * e1 + W / 4 * hν

/-- `z^{1/2}K_ν` and `z^{1/2}I_ν` in `dlmf_10_72_model` are linearly independent: their Wronskian is `½(λ + 2)`. -/
theorem dlmf_10_72_wronskian {u lam : ℂ} (ν : ℂ) {z : ℂ} (hz : z ∈ modelDomain (2 * u / (lam + 2)) ((lam + 2) / 2)) :
    wronskian (fun z => z ^ (1 / 2 : ℂ) * besselK ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)))
      (fun z => z ^ (1 / 2 : ℂ) * besselI ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2))) z = (lam + 2) / 2 := by
  have hz0 := slitPlane_ne_zero hz.1
  have hw0 := slitPlane_ne_zero hz.2
  have hW := (dlmf_10_28_2 ν hz.2).2
  have hp := hasDerivAt_cpow_const' (1 / 2) hz.1
  have ht := hasDerivAt_lam_cpow (2 * u / (lam + 2)) ((lam + 2) / 2) hz.1
  have hd {F : ℂ → ℂ} (hF : IsModBesselSol ν slitPlane F) :
      HasDerivAt F (deriv F (2 * u / (lam + 2) * z ^ ((lam + 2) / 2))) (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) :=
    (IsODESolution.hasDerivAt isOpen_slitPlane hF hz.2).1
  have dK := hp.mul ((hd (isModBesselSol_besselK ν)).comp z ht)
  have dI := hp.mul ((hd (isModBesselSol_besselI ν)).comp z ht)
  have hsq : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by rw [← cpow_add _ _ hz0]; norm_num
  simp only [wronskian] at hW ⊢
  rw [show deriv (fun z => z ^ (1 / 2 : ℂ) * besselK ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2))) z = _ from dK.deriv,
    show deriv (fun z => z ^ (1 / 2 : ℂ) * besselI ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2))) z = _ from dI.deriv]
  simp only [Function.comp_apply]
  have hzq : z ^ ((lam + 2) / 2) ≠ 0 := right_ne_zero_of_mul hw0
  have hc : 2 * u / (lam + 2) ≠ 0 := left_ne_zero_of_mul hw0
  rw [Complex.cpow_sub ((lam + 2) / 2) 1 hz0, cpow_one]
  have e : ∀ a b a' b' : ℂ, a * b' - b * a' = 1 / (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) →
      z * (a * (b' * (2 * u / (lam + 2) * ((lam + 2) / 2 * (z ^ ((lam + 2) / 2) / z)))) -
        a' * (2 * u / (lam + 2) * ((lam + 2) / 2 * (z ^ ((lam + 2) / 2) / z))) * b) = (lam + 2) / 2 := by
    intro a b a' b' hab
    generalize 2 * u / (lam + 2) = c at *
    generalize z ^ ((lam + 2) / 2) = Q at *
    have : z * (a * (b' * (c * ((lam + 2) / 2 * (Q / z)))) - a' * (c * ((lam + 2) / 2 * (Q / z))) * b) =
        (lam + 2) / 2 * (c * Q * (a * b' - b * a')) := by field_simp
    rw [this, hab]; field_simp
  have h := e _ _ _ _ hW
  generalize besselK ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) = k at h ⊢
  generalize besselI ν (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) = i at h ⊢
  generalize deriv (besselK ν) (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) = k' at h ⊢
  generalize deriv (besselI ν) (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) = i' at h ⊢
  generalize 2 * u / (lam + 2) * ((lam + 2) / 2 * (z ^ ((lam + 2) / 2) / z)) = t at h ⊢
  linear_combination h + (k * i' * t - i * k' * t) * hsq

/-- **§10.72(i), multiple and fractional turning points**: order `1/(λ + 2)` when `g` has no double pole. -/
theorem dlmf_10_72_i (A B : ℂ) {u lam : ℂ} (hl : lam + 2 ≠ 0) :
    IsParamSolution (modelDomain (2 * u / (lam + 2)) ((lam + 2) / 2)) u (fun z => z ^ lam) (fun _ => 0)
      fun z => z ^ (1 / 2 : ℂ) * modBesselZ A B (1 / (lam + 2)) (2 * u / (lam + 2) * z ^ ((lam + 2) / 2)) := by
  simpa using dlmf_10_72_model (ρ := 0) (ν := 1 / (lam + 2)) (u := u) A B hl (by field_simp; ring)

/-- **§10.72(ii), simple poles** (`λ = −1`): order `(1 + 4ρ)^{1/2}`, argument `2uz^{1/2}`. -/
theorem dlmf_10_72_ii (A B : ℂ) {u ν ρ : ℂ} (hν : ν ^ 2 = 1 + 4 * ρ) :
    IsParamSolution (modelDomain (2 * u) (1 / 2)) u (fun z => 1 / z) (fun z => ρ / z ^ 2)
      fun z => z ^ (1 / 2 : ℂ) * modBesselZ A B ν (2 * u * z ^ (1 / 2 : ℂ)) := by
  have h := dlmf_10_72_model (ρ := ρ) (ν := ν) (u := u) (lam := -1) A B (by norm_num) (by rw [← hν]; ring)
  norm_num at h
  simpa [cpow_neg_one] using h

/-- **§10.72(iii)**: `f(z, α) = (z − α)/z²` has the simple zero `α` and the double pole `0`, and a simple pole for the critical
value `α = 0`; `g = ρ/z²`. The order `ν = (1 + 4ρ − 4u²α)^{1/2}` depends on `u` and `α`. -/
theorem dlmf_10_72_iii (A B : ℂ) {u ν ρ α : ℂ} (hν : ν ^ 2 = 1 + 4 * ρ - 4 * u ^ 2 * α) :
    IsParamSolution (modelDomain (2 * u) (1 / 2)) u (fun z => (z - α) / z ^ 2) (fun z => ρ / z ^ 2)
      fun z => z ^ (1 / 2 : ℂ) * modBesselZ A B ν (2 * u * z ^ (1 / 2 : ℂ)) := by
  obtain ⟨h1, h2⟩ := dlmf_10_72_ii (ρ := ρ - u ^ 2 * α) (u := u) A B (ν := ν) (by rw [hν]; ring)
  refine ⟨h1, fun z hz => (h2 z hz).trans ?_⟩
  have hz0 := slitPlane_ne_zero hz.1
  congr 1
  field_simp
  ring

/-- **§10.72(i), simple turning points** (`λ = 1`): the Airy function `Ai(u^{2/3}x)` is one of the functions of order `1/3`. -/
theorem dlmf_10_72_i_airy {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    airyAi ((u ^ (2 / 3 : ℝ) * x : ℝ) : ℂ) = ((u ^ (1 / 3 : ℝ) / (Real.pi * √3) : ℝ) : ℂ) *
      ((x : ℂ) ^ (1 / 2 : ℂ) * besselK (1 / 3) (2 * u / 3 * (x : ℂ) ^ (3 / 2 : ℂ))) := by
  have hp := Real.pi_pos
  have h3 : (0 : ℝ) < 3 := by norm_num
  set y := u ^ (2 / 3 : ℝ) * x with hy
  have hu' : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
  have hy0 : 0 < y := mul_pos hu' hx
  have harg : arg (y : ℂ) = 0 := arg_ofReal_of_nonneg hy0.le
  have h := (dlmf_9_6_2 (z := (y : ℂ)) (ofReal_ne_zero.2 hy0.ne') (by rw [harg]; linarith) (by rw [harg]; positivity)).1
  have e1 : ((y : ℂ) / 3) ^ (1 / 2 : ℂ) = ((u ^ (1 / 3 : ℝ) / √3 : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) := by
    have e : (y / 3) ^ (1 / 2 : ℝ) = u ^ (1 / 3 : ℝ) / √3 * x ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hy0.le h3.le, hy, Real.mul_rpow hu'.le hx.le, ← Real.rpow_mul hu.le, Real.sqrt_eq_rpow]
      norm_num
      ring
    have a := ofReal_cpow (x := y / 3) (by positivity) (1 / 2)
    have b := ofReal_cpow hx.le (1 / 2)
    push_cast at a b
    rw [← a, ← b, ← ofReal_mul]
    exact congrArg _ e
  have e2 : airyZeta y = 2 * u / 3 * (x : ℂ) ^ (3 / 2 : ℂ) := by
    have e : y ^ (3 / 2 : ℝ) = u * x ^ (3 / 2 : ℝ) := by
      rw [hy, Real.mul_rpow hu'.le hx.le, ← Real.rpow_mul hu.le]; norm_num
    have a := ofReal_cpow hy0.le (3 / 2)
    have b := ofReal_cpow hx.le (3 / 2)
    push_cast at a b
    rw [airyZeta, ← a, ← b]
    have := congrArg (fun r : ℝ => (r : ℂ)) e
    rw [this]; push_cast; ring
  rw [h, e1, e2]; push_cast; ring

/-! ### The change of variables -/

/-- **§10.72(i)**, `λ` real `> −2` or complex, `ℜλ > −2`: if `f = (z − z₀)^λh`, `h` analytic with `h(z₀) ≠ 0`, the variable
`ξ = (z − z₀)e^{ℓ(z)}`, `ℓ` analytic at `z₀`, satisfies `ξ^λξ′² = f`, in the form `e^{λℓ}ξ′² = h`. -/
theorem exists_transition_variable {h : ℂ → ℂ} {z₀ lam : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0) (hl : -2 < lam.re) :
    ∃ ℓ : ℂ → ℂ, AnalyticAt ℂ ℓ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, cexp (lam * ℓ z) * deriv (fun z => (z - z₀) * cexp (ℓ z)) z ^ 2 = h z := by
  set a := (lam + 2) / 2 with ha
  have har : 0 < a.re := by
    have : a.re = (lam.re + 2) / 2 := by
      rw [ha, show (lam + 2) / 2 = ((1 / 2 : ℝ) : ℂ) * (lam + 2) by push_cast; ring, re_ofReal_mul]; simp; ring
    rw [this]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at har; exact lt_irrefl _ har
  obtain ⟨k, hk, hk0, hkh⟩ := exists_analytic_root hh h0 two_ne_zero
  obtain ⟨K, hK, hK0, hKe⟩ := exists_euler_ode (a := a) hk har
  have hKz : K z₀ ≠ 0 := by rw [hK0]; exact div_ne_zero hk0 ha0
  -- `e^{aℓ} = aK`
  set ℓ : ℂ → ℂ := fun z => (log (K z / K z₀) + log (a * K z₀)) / a with hℓ
  have hsl : ∀ᶠ z in 𝓝 z₀, K z / K z₀ ∈ slitPlane :=
    (hK.continuousAt.div_const (K z₀)).eventually (isOpen_slitPlane.mem_nhds (by change K z₀ / K z₀ ∈ slitPlane; rw [div_self hKz]; exact one_mem_slitPlane))
  have hℓa : AnalyticAt ℂ ℓ z₀ :=
    ((((hK.div_const : AnalyticAt ℂ (fun z => K z / K z₀) z₀).clog (by
      change K z₀ / K z₀ ∈ slitPlane; rw [div_self hKz]; exact one_mem_slitPlane)).add analyticAt_const).div_const)
  refine ⟨ℓ, hℓa, ?_⟩
  filter_upwards [hKe, hK.eventually_analyticAt, hK.continuousAt.eventually_ne hKz, hsl] with z e hKa hKne hs
  have hd : HasDerivAt ℓ (deriv K z / K z / a) z := by
    refine ((((hKa.differentiableAt.hasDerivAt.div_const (K z₀)).clog hs).add_const _).div_const a).congr_deriv ?_
    field_simp
  have hexp : cexp (a * ℓ z) = a * K z := by
    rw [hℓ, mul_div_cancel₀ _ ha0, Complex.exp_add, Complex.exp_log (slitPlane_ne_zero hs),
      Complex.exp_log (mul_ne_zero ha0 hKz)]
    field_simp
  have hξ : deriv (fun z => (z - z₀) * cexp (ℓ z)) z = cexp (ℓ z) * (k z / (a * K z)) := by
    rw [(hasDerivAt_sub_mul hd.cexp.differentiableAt).deriv, hd.cexp.deriv, ← e]
    field_simp; ring
  have h2 : cexp (lam * ℓ z) * cexp (ℓ z) ^ 2 = (a * K z) ^ 2 := by
    rw [← hexp, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; rw [ha]; push_cast; ring
  rw [hξ, mul_pow, ← mul_assoc, h2, ← hkh z]
  field_simp

/-- **§10.72(i)**: at a turning point `z₀` of order `m` (a zero of order `m = 0, 1, 2, …` of `f`), there is a variable `ξ`, analytic
with `ξ(z₀) = 0`, `ξ′(z₀) ≠ 0`, such that `ξ^mξ′² = f` (that is `ż²f = ξ^m`, 2.8.8), and `z` is an analytic function of `ξ`. -/
theorem dlmf_10_72_i_transition {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) {m : ℕ} (hm : analyticOrderAt f z₀ = m) :
    ∃ ξ : ℂ → ℂ, AnalyticAt ℂ ξ z₀ ∧ ξ z₀ = 0 ∧ deriv ξ z₀ ≠ 0 ∧ (∀ᶠ z in 𝓝 z₀, ξ z ^ m * deriv ξ z ^ 2 = f z) ∧
      ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = z₀ ∧ ∀ᶠ z in 𝓝 z₀, Z (ξ z) = z := by
  obtain ⟨h, hh, h0, hfh⟩ := hf.analyticOrderAt_eq_natCast.1 hm
  obtain ⟨ℓ, hℓ, he⟩ := exists_transition_variable (lam := m) hh h0 (by rw [natCast_re]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hξa : AnalyticAt ℂ (fun z => (z - z₀) * cexp (ℓ z)) z₀ := (analyticAt_id.sub analyticAt_const).mul hℓ.cexp
  have hd0 : deriv (fun z => (z - z₀) * cexp (ℓ z)) z₀ ≠ 0 := by
    rw [(hasDerivAt_sub_mul hℓ.differentiableAt.cexp).deriv]
    simp [Complex.exp_ne_zero]
  obtain ⟨Z, hZ, hZ0, hZl, -⟩ := exists_analytic_inverse hξa hd0
  refine ⟨_, hξa, by simp, hd0, ?_, Z, by simpa using hZ, by simpa using hZ0, hZl⟩
  filter_upwards [he, hfh] with z h1 h2
  rw [h2, smul_eq_mul, ← h1, mul_pow, ← Complex.exp_natCast_mul]; ring

end Azurite.DLMF
