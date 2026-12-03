/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Chudnovsky.HalfPeriod
public import Azurite.Texts.BrentZimmermann.Chapter4.EllipticIntegrals

@[expose] public section

/-!
# Half periods as AGM integrals

* `period_integral_of_ne_zero`: the half-period integral of `Chudnovsky/HalfPeriod.lean` from
  the hypothesis that `f′` has no zero inside the interval (then `f` decreases from `+∞` to its
  end value `e`, takes every value above `e`, and the cubic is positive there);
* `integral_cubic_eq_agmIntegral`: for `e₂, e₃ < e₁` the substitution `y = e₁ + s²` gives
  `∫_{y > e₁} dy/√(4(y − e₁)(y − e₂)(y − e₃)) = J(√(e₁ − e₂), √(e₁ − e₃))`, the integral of
  Gauss's theorem (`BZ.agmIntegral`).
-/

namespace Azurite.Schneider

open Set MeasureTheory Filter Topology Azurite.Chudnovsky

variable {f q : ℝ → ℝ} {ℓ e a b : ℝ}

/-- **The half-period integral when `f′` has no zero.** -/
theorem period_integral_of_ne_zero (hℓ : 0 < ℓ)
    (hderiv : ∀ x ∈ Ioo 0 ℓ, HasDerivAt f (q x) x)
    (hcont : ContinuousOn f (Ioc 0 ℓ)) (hqcont : ContinuousOn q (Ioo 0 ℓ))
    (hode : ∀ x ∈ Ioo 0 ℓ, q x ^ 2 = 4 * f x ^ 3 - a * f x - b) (hend : f ℓ = e)
    (hq0 : ∀ x ∈ Ioo 0 ℓ, q x ≠ 0)
    (hpole : ∀ B : ℝ, ∃ δ > 0, ∀ x ∈ Ioo 0 δ, B < f x) :
    (∀ x ∈ Ioo 0 ℓ, e < f x) ∧ (∀ y, e < y → 0 < 4 * y ^ 3 - a * y - b) ∧
      ∫ t in Ioi e, (√(4 * t ^ 3 - a * t - b))⁻¹ = ℓ := by
  -- `q < 0`
  have hqneg : ∀ x ∈ Ioo 0 ℓ, q x < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₁, hx₁, hqx₁⟩ := hcon
    have hqx₁' : 0 < q x₁ := lt_of_le_of_ne hqx₁ (Ne.symm (hq0 x₁ hx₁))
    have hall : ∀ x ∈ Ioo 0 ℓ, 0 < q x := by
      intro x hx
      by_contra hneg
      have hneg' : q x < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hq0 x hx)
      have hsub : uIcc x₁ x ⊆ Ioo 0 ℓ := ordConnected_Ioo.uIcc_subset hx₁ hx
      have hiv := intermediate_value_uIcc (hqcont.mono hsub)
      have hmem : (0 : ℝ) ∈ uIcc (q x₁) (q x) := by
        rw [uIcc_of_ge (hneg'.le.trans hqx₁'.le)]
        exact ⟨hneg'.le, hqx₁'.le⟩
      obtain ⟨c, hc, hqc⟩ := hiv hmem
      exact hq0 c (hsub hc) hqc
    have hmono : StrictMonoOn f (Ioo 0 ℓ) :=
      strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Ioo] at hx
          rw [(hderiv x hx).deriv]
          exact hall x hx)
    have hx₀ : ℓ / 2 ∈ Ioo 0 ℓ := ⟨by positivity, by linarith⟩
    obtain ⟨δ, hδ, hB⟩ := hpole (f (ℓ / 2))
    have hm : 0 < min δ (ℓ / 2) := lt_min hδ (by positivity)
    have hx : min δ (ℓ / 2) / 2 ∈ Ioo 0 ℓ :=
      ⟨by positivity, by have := min_le_right δ (ℓ / 2); linarith⟩
    have h1 := hB (min δ (ℓ / 2) / 2) ⟨by positivity, by have := min_le_left δ (ℓ / 2); linarith⟩
    have h2 := hmono hx hx₀ (by have := min_le_right δ (ℓ / 2); linarith)
    linarith
  have hanti : StrictAntiOn f (Ioc 0 ℓ) :=
    strictAntiOn_of_deriv_neg (convex_Ioc 0 ℓ) hcont (fun x hx => by
      rw [interior_Ioc] at hx
      rw [(hderiv x hx).deriv]
      exact hqneg x hx)
  have hgt : ∀ x ∈ Ioo 0 ℓ, e < f x := fun x hx => by
    rw [← hend]
    exact hanti ⟨hx.1, hx.2.le⟩ ⟨hℓ, le_rfl⟩ hx.2
  have hcubic : ∀ y, e < y → 0 < 4 * y ^ 3 - a * y - b := by
    intro y hy
    obtain ⟨δ, hδ, hB⟩ := hpole y
    have hm : 0 < min δ ℓ := lt_min hδ hℓ
    set x₀ := min δ ℓ / 2 with hx₀
    have hx₀ℓ : x₀ < ℓ := by have := min_le_right δ ℓ; linarith
    have hx₀0 : 0 < x₀ := by positivity
    have hy₀ : y < f x₀ := hB x₀ ⟨hx₀0, by have := min_le_left δ ℓ; linarith⟩
    have hsub : Icc x₀ ℓ ⊆ Ioc 0 ℓ := fun x hx => ⟨lt_of_lt_of_le hx₀0 hx.1, hx.2⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hx₀ℓ.le (hcont.mono hsub)
      (show y ∈ Icc (f ℓ) (f x₀) from ⟨by rw [hend]; exact hy.le, hy₀.le⟩)
    have hxℓ : x ≠ ℓ := by
      rintro rfl
      rw [hend] at hfx
      exact hy.ne' hfx.symm
    have hxm : x ∈ Ioo 0 ℓ := ⟨lt_of_lt_of_le hx₀0 hx.1, lt_of_le_of_ne hx.2 hxℓ⟩
    have h := hode x hxm
    rw [hfx] at h
    rw [← h]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hq0 x hxm)))
  exact ⟨hgt, hcubic,
    half_period_integral hℓ hderiv hcont hqcont hode hend hgt hcubic hpole⟩

/-- **A complete elliptic integral in Weierstrass form is an AGM integral.** -/
theorem integral_cubic_eq_agmIntegral {e₁ e₂ e₃ : ℝ} (h2 : e₂ < e₁) (h3 : e₃ < e₁) :
    ∫ y in Ioi e₁, (√(4 * (y - e₁) * (y - e₂) * (y - e₃)))⁻¹
      = BZ.agmIntegral (√(e₁ - e₂)) (√(e₁ - e₃)) := by
  have hinj : InjOn (fun s : ℝ => e₁ + s ^ 2) (Ioi 0) := by
    intro s hs t ht hst
    have hs0 : (0 : ℝ) < s := hs
    have ht0 : (0 : ℝ) < t := ht
    have h1 : s ^ 2 = t ^ 2 := add_left_cancel hst
    nlinarith
  have himage : (fun s : ℝ => e₁ + s ^ 2) '' Ioi 0 = Ioi e₁ := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 : (0 : ℝ) < s := hs
      show e₁ < e₁ + s ^ 2
      have := pow_pos hs0 2
      linarith
    · intro hu
      have hu1 : e₁ < u := hu
      have hq : 0 < u - e₁ := sub_pos.mpr hu1
      refine ⟨√(u - e₁), Real.sqrt_pos.mpr hq, ?_⟩
      show e₁ + √(u - e₁) ^ 2 = u
      rw [Real.sq_sqrt hq.le]
      ring
  have hcov := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun s : ℝ => e₁ + s ^ 2) (f' := fun s => 2 * s) measurableSet_Ioi
    (fun s _ => by
      have := ((hasDerivAt_pow 2 s).const_add e₁).hasDerivWithinAt (s := Ioi (0 : ℝ))
      simpa using this) hinj (fun y => (√(4 * (y - e₁) * (y - e₂) * (y - e₃)))⁻¹)
  rw [himage] at hcov
  rw [hcov, BZ.agmIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  have e : 4 * (e₁ + s ^ 2 - e₁) * (e₁ + s ^ 2 - e₂) * (e₁ + s ^ 2 - e₃)
      = (2 * s) ^ 2 * ((s ^ 2 + √(e₁ - e₂) ^ 2) * (s ^ 2 + √(e₁ - e₃) ^ 2)) := by
    rw [Real.sq_sqrt (sub_pos.mpr h2).le, Real.sq_sqrt (sub_pos.mpr h3).le]
    ring
  show |2 * s| • (√(4 * (e₁ + s ^ 2 - e₁) * (e₁ + s ^ 2 - e₂) * (e₁ + s ^ 2 - e₃)))⁻¹
    = BZ.agmKernel (√(e₁ - e₂)) (√(e₁ - e₃)) s
  rw [BZ.agmKernel, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), smul_eq_mul,
    abs_of_pos (by positivity), mul_inv]
  field_simp

end Azurite.Schneider
