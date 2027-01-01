/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section13

@[expose] public section

/-!
# DLMF §10.13: products of cylinder functions (10.13.9–10.13.11)

`𝒞_ν = cylinderC A B ν`, `𝒟_μ = cylinderC A' B' μ`.
* 10.13.9 is 1.13.23 with `f = 1/z`, `g = 1 − ν²/z²`; 10.13.10 is `deriv_three_mul` for
  `U = z𝒞_ν` (which solves `U″ − U′/z + (1 + (1 − ν²)/z²)U = 0`) and `V = 𝒟_ν`.
* 10.13.11 is stated with `ϑ = z d/dz` (`thetaOp`). `ThetaJet U F G` records `ϑF = G` on `U`
  (as `F′ = G/z`); jets compose (`mul`, `add`, `const_mul`), and for a cylinder function
  `ϑ𝒞 = z𝒞′`, `ϑ(z𝒞′) = (ν² − z²)𝒞`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem hasDerivAt_one_div {z : ℂ} (hz0 : z ≠ 0) :
    HasDerivAt (fun z : ℂ => 1 / z) (-(1 / z ^ 2)) z :=
  ((hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id' z) hz0).congr_deriv (by field_simp; ring)

theorem hasDerivAt_besselG (ν : ℂ) {z : ℂ} (hz0 : z ≠ 0) :
    HasDerivAt (fun z : ℂ => 1 - ν ^ 2 / z ^ 2) (2 * ν ^ 2 / z ^ 3) z :=
  ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_const z (ν ^ 2)).div ((hasDerivAt_id' z).pow 2)
    (pow_ne_zero 2 hz0))).congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

theorem differentiableOn_one_div : DifferentiableOn ℂ (fun z : ℂ => 1 / z) slitPlane :=
  fun _ hz => (hasDerivAt_one_div (slitPlane_ne_zero hz)).differentiableAt.differentiableWithinAt

theorem differentiableOn_besselG (ν : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => 1 - ν ^ 2 / z ^ 2) slitPlane :=
  fun _ hz => (hasDerivAt_besselG ν (slitPlane_ne_zero hz)).differentiableAt.differentiableWithinAt

/-- **DLMF 10.13.9**: `w = 𝒞_ν(z) 𝒟_ν(z)` solves
`z²w‴ + 3zw″ + (4z² + 1 − 4ν²)w′ + 4zw = 0`. -/
theorem dlmf_10_13_9 (A B A' B' ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (deriv fun z => cylinderC A B ν z * cylinderC A' B' ν z)) z +
      3 * z * deriv (deriv fun z => cylinderC A B ν z * cylinderC A' B' ν z) z +
      (4 * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun z => cylinderC A B ν z * cylinderC A' B' ν z) z +
      4 * z * (cylinderC A B ν z * cylinderC A' B' ν z) = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have h := dlmf_1_13_23 isOpen_slitPlane differentiableOn_one_div (differentiableOn_besselG ν)
    (isODESolution_cylinderC A B ν) (isODESolution_cylinderC A' B' ν) hz
  rw [(hasDerivAt_one_div hz0).deriv, (hasDerivAt_besselG ν hz0).deriv] at h
  generalize deriv (deriv (deriv fun z => cylinderC A B ν z * cylinderC A' B' ν z)) z = D3 at h ⊢
  generalize deriv (deriv fun z => cylinderC A B ν z * cylinderC A' B' ν z) z = D2 at h ⊢
  generalize deriv (fun z => cylinderC A B ν z * cylinderC A' B' ν z) z = D1 at h ⊢
  generalize cylinderC A B ν z * cylinderC A' B' ν z = W at h ⊢
  linear_combination (norm := (field_simp; ring)) z ^ 2 * h

/-- **DLMF 10.13.10**: `w = z 𝒞_ν(z) 𝒟_ν(z)` solves
`z³w‴ + z(4z² + 1 − 4ν²)w′ + (4ν² − 1)w = 0`. -/
theorem dlmf_10_13_10 (A B A' B' ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 3 * deriv (deriv (deriv fun z => z * cylinderC A B ν z * cylinderC A' B' ν z)) z +
      z * (4 * z ^ 2 + 1 - 4 * ν ^ 2) *
        deriv (fun z => z * cylinderC A B ν z * cylinderC A' B' ν z) z +
      (4 * ν ^ 2 - 1) * (z * cylinderC A B ν z * cylinderC A' B' ν z) = 0 := by
  have hz0 := slitPlane_ne_zero hz
  set C := cylinderC A B ν
  have hU : ∀ x ∈ slitPlane, HasDerivAt (fun x => x * C x) (C x + x * deriv C x) x ∧
      HasDerivAt (fun x => C x + x * deriv C x)
        (-((fun x : ℂ => -(1 / x)) x * (C x + x * deriv C x) +
          (fun x : ℂ => 1 + (1 - ν ^ 2) / x ^ 2) x * (x * C x))) x := by
    intro x hx
    have hx0 := slitPlane_ne_zero hx
    obtain ⟨c0, c1⟩ := hasDerivAt_cylinderC_ode A B ν hx
    refine ⟨((hasDerivAt_id' x).mul c0).congr_deriv (by ring),
      (c0.add ((hasDerivAt_id' x).mul c1)).congr_deriv ?_⟩
    field_simp; ring
  have hV : ∀ x ∈ slitPlane, HasDerivAt (cylinderC A' B' ν) (deriv (cylinderC A' B' ν) x) x ∧
      HasDerivAt (deriv (cylinderC A' B' ν))
        (-((fun x : ℂ => 1 / x) x * deriv (cylinderC A' B' ν) x +
          (fun x : ℂ => 1 - ν ^ 2 / x ^ 2) x * cylinderC A' B' ν x)) x :=
    fun x hx => hasDerivAt_cylinderC_ode A' B' ν hx
  have ha : ∀ x : ℂ, x ≠ 0 → HasDerivAt (fun x : ℂ => -(1 / x)) (1 / x ^ 2) x :=
    fun x hx => (hasDerivAt_one_div hx).neg.congr_deriv (by ring)
  have hb : ∀ x : ℂ, x ≠ 0 → HasDerivAt (fun x : ℂ => 1 + (1 - ν ^ 2) / x ^ 2)
      (-(2 * (1 - ν ^ 2) / x ^ 3)) x := fun x hx =>
    ((hasDerivAt_const x (1 : ℂ)).add ((hasDerivAt_const x (1 - ν ^ 2)).div ((hasDerivAt_id' x).pow 2)
      (pow_ne_zero 2 hx))).congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)
  obtain ⟨d1, d2, d3⟩ := deriv_three_mul isOpen_slitPlane hU hV
    (fun x hx => (ha x (slitPlane_ne_zero hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hb x (slitPlane_ne_zero hx)).differentiableAt.differentiableWithinAt)
    differentiableOn_one_div (differentiableOn_besselG ν) hz
  rw [d1, d3, (ha z hz0).deriv, (hb z hz0).deriv, (hasDerivAt_one_div hz0).deriv,
    (hasDerivAt_besselG ν hz0).deriv]
  generalize C z = F
  generalize deriv C z = F1
  generalize cylinderC A' B' ν z = G
  generalize deriv (cylinderC A' B' ν) z = G1
  field_simp
  ring


/-! ### 10.13.11: `ϑ`-jets -/

/-- `ϑ = z d/dz`. -/
noncomputable def thetaOp (f : ℂ → ℂ) : ℂ → ℂ := fun z => z * deriv f z

/-- `ϑF = G` on `U`, recorded as `F′ = G/z`. -/
def ThetaJet (U : Set ℂ) (F G : ℂ → ℂ) : Prop := ∀ x ∈ U, HasDerivAt F (G x / x) x

section ThetaJet

variable {U : Set ℂ} {F F' G G' H : ℂ → ℂ}

theorem ThetaJet.thetaOp_eq (h : ThetaJet U F G) (hU0 : ∀ x ∈ U, x ≠ 0) {x : ℂ} (hx : x ∈ U) :
    thetaOp F x = G x := by
  rw [thetaOp, (h x hx).deriv]; field_simp [hU0 x hx]

theorem ThetaJet.theta (hU : IsOpen U) (hU0 : ∀ x ∈ U, x ≠ 0) (h : ThetaJet U F G)
    (h' : ThetaJet U G H) : ThetaJet U (thetaOp F) H := fun x hx =>
  (h' x hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy => h.thetaOp_eq hU0 hy)

theorem ThetaJet.mul (hU0 : ∀ x ∈ U, x ≠ 0) (h : ThetaJet U F G) (h' : ThetaJet U F' G') :
    ThetaJet U (fun x => F x * F' x) (fun x => G x * F' x + F x * G' x) := fun x hx =>
  ((h x hx).mul (h' x hx)).congr_deriv (by field_simp [hU0 x hx])

theorem ThetaJet.add (h : ThetaJet U F G) (h' : ThetaJet U F' G') :
    ThetaJet U (fun x => F x + F' x) (fun x => G x + G' x) := fun x hx =>
  ((h x hx).add (h' x hx)).congr_deriv (by ring)

theorem ThetaJet.const_mul (c : ℂ) (h : ThetaJet U F G) :
    ThetaJet U (fun x => c * F x) (fun x => c * G x) := fun x hx =>
  ((h x hx).const_mul c).congr_deriv (by ring)

theorem ThetaJet.of_eq (h : ThetaJet U F G) (hF : ∀ x, F x = F' x) (hG : ∀ x ∈ U, G x = G' x) :
    ThetaJet U F' G' := fun x hx => by
  rw [← hG x hx, show F' = F from funext fun y => (hF y).symm]; exact h x hx

theorem thetaJet_poly (α β γ : ℂ) :
    ThetaJet U (fun x => α + β * x ^ 2 + γ * x ^ 4) (fun x => 2 * β * x ^ 2 + 4 * γ * x ^ 4) :=
  fun x hx => by
    have h := ((hasDerivAt_const x α).add (((hasDerivAt_id' x).pow 2).const_mul β)).add
      (((hasDerivAt_id' x).pow 4).const_mul γ)
    refine h.congr_deriv ?_
    field_simp
    ring

/-- `ϑ𝒞_ν = z𝒞_ν′`. -/
theorem thetaJet_cyl (A B ν : ℂ) :
    ThetaJet slitPlane (cylinderC A B ν) (fun x => x * deriv (cylinderC A B ν) x) := fun x hx =>
  ((hasDerivAt_cylinderC_ode A B ν hx).1).congr_deriv (by field_simp [slitPlane_ne_zero hx])

/-- `ϑ(z𝒞_ν′) = (ν² − z²)𝒞_ν` (Bessel's equation). -/
theorem thetaJet_cylD (A B ν : ℂ) :
    ThetaJet slitPlane (fun x => x * deriv (cylinderC A B ν) x)
      (fun x => (ν ^ 2 - x ^ 2) * cylinderC A B ν x) := fun x hx =>
  ((hasDerivAt_id' x).mul ((hasDerivAt_cylinderC_ode A B ν hx).2)).congr_deriv
    (by field_simp [slitPlane_ne_zero hx]; ring)

end ThetaJet

/-- **DLMF 10.13.11**: `w = 𝒞_ν(z) 𝒟_μ(z)` solves
`(ϑ⁴ − 2(ν² + μ²)ϑ² + (ν² − μ²)²)w + 4z²(ϑ + 1)(ϑ + 2)w = 0`, `ϑ = z d/dz`. -/
theorem dlmf_10_13_11 (A B A' B' ν μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    thetaOp^[4] (fun z => cylinderC A B ν z * cylinderC A' B' μ z) z -
      2 * (ν ^ 2 + μ ^ 2) * thetaOp^[2] (fun z => cylinderC A B ν z * cylinderC A' B' μ z) z +
      (ν ^ 2 - μ ^ 2) ^ 2 * (cylinderC A B ν z * cylinderC A' B' μ z) +
      4 * z ^ 2 * (thetaOp (fun x => thetaOp (fun z => cylinderC A B ν z * cylinderC A' B' μ z) x +
          2 * (cylinderC A B ν x * cylinderC A' B' μ x)) z +
        (thetaOp (fun z => cylinderC A B ν z * cylinderC A' B' μ z) z +
          2 * (cylinderC A B ν z * cylinderC A' B' μ z))) = 0 := by
  have hU0 : ∀ x ∈ slitPlane, x ≠ 0 := fun x hx => slitPlane_ne_zero hx
  have hU := isOpen_slitPlane
  set a := cylinderC A B ν
  set c := cylinderC A' B' μ
  set b := fun x => x * deriv a x
  set d := fun x => x * deriv c x
  have ja : ThetaJet slitPlane a b := thetaJet_cyl A B ν
  have jb : ThetaJet slitPlane b (fun x => (ν ^ 2 - x ^ 2) * a x) := thetaJet_cylD A B ν
  have jc : ThetaJet slitPlane c d := thetaJet_cyl A' B' μ
  have jd : ThetaJet slitPlane d (fun x => (μ ^ 2 - x ^ 2) * c x) := thetaJet_cylD A' B' μ
  have jac := ja.mul hU0 jc
  have jad := ja.mul hU0 jd
  have jbc := jb.mul hU0 jc
  have jbd := jb.mul hU0 jd
  have P := fun α β : ℂ => thetaJet_poly (U := slitPlane) α β 0
  have j2 : ThetaJet slitPlane (fun x => b x * c x + a x * d x)
      (fun x => (ν ^ 2 + μ ^ 2 - 2 * x ^ 2) * (a x * c x) + 2 * (b x * d x)) :=
    (jbc.add jad).of_eq (fun _ => rfl) fun x _ => by ring
  have j3 : ThetaJet slitPlane
      (fun x => (ν ^ 2 + μ ^ 2 - 2 * x ^ 2) * (a x * c x) + 2 * (b x * d x))
      (fun x => -4 * x ^ 2 * (a x * c x) + (3 * ν ^ 2 + μ ^ 2 - 4 * x ^ 2) * (a x * d x) +
        (ν ^ 2 + 3 * μ ^ 2 - 4 * x ^ 2) * (b x * c x)) :=
    (((P (ν ^ 2 + μ ^ 2) (-2)).mul hU0 jac).add (jbd.const_mul 2)).of_eq (fun x => by ring)
      fun x _ => by ring
  have j4 : ThetaJet slitPlane
      (fun x => -4 * x ^ 2 * (a x * c x) + (3 * ν ^ 2 + μ ^ 2 - 4 * x ^ 2) * (a x * d x) +
        (ν ^ 2 + 3 * μ ^ 2 - 4 * x ^ 2) * (b x * c x))
      (fun x => (-8 * x ^ 2 + (μ ^ 2 - x ^ 2) * (3 * ν ^ 2 + μ ^ 2 - 4 * x ^ 2) +
          (ν ^ 2 - x ^ 2) * (ν ^ 2 + 3 * μ ^ 2 - 4 * x ^ 2)) * (a x * c x) +
        -12 * x ^ 2 * (a x * d x) + -12 * x ^ 2 * (b x * c x) +
        (4 * ν ^ 2 + 4 * μ ^ 2 - 8 * x ^ 2) * (b x * d x)) :=
    ((((P 0 (-4)).mul hU0 jac).add ((P (3 * ν ^ 2 + μ ^ 2) (-4)).mul hU0 jad)).add
      ((P (ν ^ 2 + 3 * μ ^ 2) (-4)).mul hU0 jbc)).of_eq (fun x => by ring) fun x _ => by ring
  have t1 := jac.theta hU hU0 j2
  have t2 := t1.theta hU hU0 j3
  have t3 := t2.theta hU hU0 j4
  have tv := t1.add (jac.const_mul 2)
  have v1 := jac.thetaOp_eq hU0 hz
  have v2 := t1.thetaOp_eq hU0 hz
  have v4 := t3.thetaOp_eq hU0 hz
  have vv := tv.thetaOp_eq hU0 hz
  rw [show thetaOp^[4] (fun z => a z * c z) =
      thetaOp (thetaOp (thetaOp (thetaOp (fun z => a z * c z)))) from rfl,
    show thetaOp^[2] (fun z => a z * c z) = thetaOp (thetaOp (fun z => a z * c z)) from rfl,
    v4, v2, vv, v1]
  ring

end Azurite.DLMF
