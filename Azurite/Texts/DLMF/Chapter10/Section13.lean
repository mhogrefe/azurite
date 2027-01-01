/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section12
public import Azurite.Texts.DLMF.Chapter1.Section13Products

@[expose] public section

/-!
# DLMF §10.13: Other differential equations

Cylinder functions are `cylinderC A B ν = A J_ν + B Y_ν` (§10.2(ii)), on the principal branch;
each equation holds where the arguments of the cylinder functions lie in the cut plane.
* 10.13.5 is the master transformation (`dlmf_10_13_5`, `w = z^r 𝒞_ν(λ z^q)` = `cylF`);
  10.13.1–10.13.4 are its instances.
* 10.13.6 (`w = 𝒞_ν(λ eᶻ)`) and 10.13.7 (`w = 𝒞_ν′`) by the chain rule.
* 10.13.8 by iterating `(z^{ν/2}𝒞_ν(μ√z))′ = ½μ z^{(ν−1)/2}𝒞_{ν−1}(μ√z)` `n` times and
  `(z^{−ν/2}𝒞_ν(μ√z))′ = −½μ z^{−(ν+1)/2}𝒞_{ν+1}(μ√z)` `n` times (10.6.5).
* 10.13.9, 10.13.10 from the product equation 1.13.23 (`deriv_three_mul`).
* 10.13.11 with the operator `ϑ = z d/dz` (`thetaOp`) via `ϑ`-jets (`ThetaJet`):
  `ϑ²𝒞_ν = (ν² − z²)𝒞_ν`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- The domain where `λ z^q` is in the cut plane. -/
theorem isOpen_cylDomain (lam q : ℂ) :
    IsOpen (slitPlane ∩ (fun z : ℂ => lam * z ^ q) ⁻¹' slitPlane) := by
  refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) isOpen_slitPlane isOpen_slitPlane
  exact (((hasDerivAt_id z).cpow_const (c := q) hz).const_mul lam).continuousAt.continuousWithinAt

theorem hasDerivAt_cylinderC_ode (A B ν : ℂ) {u : ℂ} (hu : u ∈ slitPlane) :
    HasDerivAt (cylinderC A B ν) (deriv (cylinderC A B ν) u) u ∧
    HasDerivAt (deriv (cylinderC A B ν))
      (-(1 / u * deriv (cylinderC A B ν) u + (1 - ν ^ 2 / u ^ 2) * cylinderC A B ν u)) u :=
  (isODESolution_cylinderC A B ν).hasDerivAt isOpen_slitPlane hu

theorem hasDerivAt_cpow_const' (s : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    HasDerivAt (fun x : ℂ => x ^ s) (s * x ^ (s - 1)) x := by
  simpa using (hasDerivAt_id x).cpow_const (c := s) hx

theorem hasDerivAt_lam_cpow (lam q : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    HasDerivAt (fun x : ℂ => lam * x ^ q) (lam * (q * x ^ (q - 1))) x :=
  (hasDerivAt_cpow_const' q hx).const_mul lam

/-- **DLMF 10.13.5**: `w = z^r 𝒞_ν(λ z^q)` solves
`z²w″ + (1 − 2r)zw′ + (λ²q²z^{2q} + r² − ν²q²)w = 0`. -/
theorem dlmf_10_13_5 (A B ν lam q r : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ q ∈ slitPlane) :
    z ^ 2 * deriv (deriv (cylF A B r q lam ν)) z + (1 - 2 * r) * z * deriv (cylF A B r q lam ν) z +
      (lam ^ 2 * q ^ 2 * z ^ (2 * q) + r ^ 2 - ν ^ 2 * q ^ 2) * cylF A B r q lam ν z = 0 := by
  have hU := isOpen_cylDomain lam q
  have h1 : ∀ x ∈ slitPlane ∩ (fun z : ℂ => lam * z ^ q) ⁻¹' slitPlane, HasDerivAt
      (cylF A B r q lam ν) (r * x ^ (r - 1) * cylinderC A B ν (lam * x ^ q) +
        x ^ r * (deriv (cylinderC A B ν) (lam * x ^ q) * (lam * (q * x ^ (q - 1))))) x := by
    intro x hx
    have := (hasDerivAt_cpow_const' r hx.1).mul
      (((hasDerivAt_cylinderC_ode A B ν hx.2).1).comp x (hasDerivAt_lam_cpow lam q hx.1))
    exact this
  have h2 := (((hasDerivAt_cpow_const' (r - 1) hz).const_mul r).mul
      (((hasDerivAt_cylinderC_ode A B ν hw).1).comp z (hasDerivAt_lam_cpow lam q hz))).add
    ((hasDerivAt_cpow_const' r hz).mul
      ((((hasDerivAt_cylinderC_ode A B ν hw).2).comp z (hasDerivAt_lam_cpow lam q hz)).mul
        (((hasDerivAt_cpow_const' (q - 1) hz).const_mul q).const_mul lam)))
  obtain ⟨d1, d2⟩ := deriv2_of_hasDerivAt hU ⟨hz, hw⟩ h1 h2
  rw [d1, d2]
  have hz0 := slitPlane_ne_zero hz
  have hw0 := slitPlane_ne_zero hw
  have hzq : z ^ q ≠ 0 := right_ne_zero_of_mul hw0
  have hl : lam ≠ 0 := left_ne_zero_of_mul hw0
  simp only [cylF, Function.comp_apply, Pi.mul_apply]
  simp only [cpow_sub _ _ hz0, cpow_one]
  rw [show (2 : ℂ) * q = (2 : ℕ) * q by norm_num, cpow_nat_mul]
  generalize cylinderC A B ν (lam * z ^ q) = F
  generalize deriv (cylinderC A B ν) (lam * z ^ q) = F1
  generalize z ^ q = W at hw0 hzq ⊢
  generalize z ^ r = P
  field_simp
  ring


/-- **DLMF 10.13.1**: `w = z^{1/2} 𝒞_ν(λz)` solves `w″ + (λ² − (ν² − ¼)/z²) w = 0`. -/
theorem dlmf_10_13_1 (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hw : lam * z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z)) z +
      (lam ^ 2 - (ν ^ 2 - 1 / 4) / z ^ 2) * (z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z)) = 0 := by
  have e : (fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z)) = cylF A B (1 / 2) 1 lam ν :=
    funext fun x => by simp [cylF, cpow_one]
  have h := dlmf_10_13_5 A B ν lam 1 (1 / 2) hz (by rwa [cpow_one])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z) = cylF A B (1 / 2) 1 lam ν z by
    simp [cylF, cpow_one]]
  rw [mul_one, cpow_ofNat] at h
  generalize deriv (deriv (cylF A B (1 / 2) 1 lam ν)) z = D2 at h ⊢
  generalize deriv (cylF A B (1 / 2) 1 lam ν) z = D1 at h ⊢
  generalize cylF A B (1 / 2) 1 lam ν z = W at h ⊢
  field_simp
  linear_combination 4 * h

/-- **DLMF 10.13.2**: `w = z^{1/2} 𝒞_ν(λ z^{1/2})` solves `w″ + (λ²/(4z) − (ν² − 1)/(4z²)) w = 0`. -/
theorem dlmf_10_13_2 (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z ^ (1 / 2 : ℂ))) z +
      (lam ^ 2 / (4 * z) - (ν ^ 2 - 1) / (4 * z ^ 2)) *
        (z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z ^ (1 / 2 : ℂ))) = 0 := by
  have h := dlmf_10_13_5 A B ν lam (1 / 2) (1 / 2) hz hw
  have hz0 := slitPlane_ne_zero hz
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one] at h
  change _ = (0 : ℂ)
  rw [show (fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z ^ (1 / 2 : ℂ))) =
    cylF A B (1 / 2) (1 / 2) lam ν from rfl, show z ^ (1 / 2 : ℂ) * cylinderC A B ν (lam * z ^ (1 / 2 : ℂ)) =
    cylF A B (1 / 2) (1 / 2) lam ν z from rfl]
  generalize deriv (deriv (cylF A B (1 / 2) (1 / 2) lam ν)) z = D2 at h ⊢
  generalize deriv (cylF A B (1 / 2) (1 / 2) lam ν) z = D1 at h ⊢
  generalize cylF A B (1 / 2) (1 / 2) lam ν z = W at h ⊢
  field_simp
  linear_combination 4 * h

/-- **DLMF 10.13.3**: `w = z^{1/2} 𝒞_{1/p}(2λ z^{p/2}/p)` solves `w″ + λ² z^{p−2} w = 0` (`p ≠ 0`). -/
theorem dlmf_10_13_3 (A B lam p : ℂ) (hp : p ≠ 0) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : 2 * lam * z ^ (p / 2) / p ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B (1 / p) (2 * lam * z ^ (p / 2) / p)) z +
      lam ^ 2 * z ^ (p - 2) * (z ^ (1 / 2 : ℂ) * cylinderC A B (1 / p) (2 * lam * z ^ (p / 2) / p)) = 0 := by
  have e : (fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B (1 / p) (2 * lam * z ^ (p / 2) / p)) =
      cylF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p) :=
    funext fun x => by simp only [cylF]; congr 2; ring
  have h := dlmf_10_13_5 A B (1 / p) (2 * lam / p) (p / 2) (1 / 2) hz
    (by rwa [show 2 * lam / p * z ^ (p / 2) = 2 * lam * z ^ (p / 2) / p by ring])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ (1 / 2 : ℂ) * cylinderC A B (1 / p) (2 * lam * z ^ (p / 2) / p) =
    cylF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p) z by rw [← e]]
  rw [show 2 * (p / 2) = p by ring] at h
  rw [cpow_sub _ _ hz0, cpow_ofNat]
  generalize deriv (deriv (cylF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p))) z = D2 at h ⊢
  generalize deriv (cylF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p)) z = D1 at h ⊢
  generalize cylF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p) z = W at h ⊢
  field_simp
  field_simp at h
  linear_combination h / 4

/-- **DLMF 10.13.4** (upper sign): `w = z^ν 𝒞_ν(λz)` solves `w″ + ((1 − 2ν)/z) w′ + λ² w = 0`. -/
theorem dlmf_10_13_4_upper (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hw : lam * z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ ν * cylinderC A B ν (lam * z)) z +
      (1 - 2 * ν) / z * deriv (fun z : ℂ => z ^ ν * cylinderC A B ν (lam * z)) z +
      lam ^ 2 * (z ^ ν * cylinderC A B ν (lam * z)) = 0 := by
  have e : (fun z : ℂ => z ^ ν * cylinderC A B ν (lam * z)) = cylF A B ν 1 lam ν :=
    funext fun x => by simp [cylF, cpow_one]
  have h := dlmf_10_13_5 A B ν lam 1 ν hz (by rwa [cpow_one])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ ν * cylinderC A B ν (lam * z) = cylF A B ν 1 lam ν z by
    simp [cylF, cpow_one]]
  rw [mul_one, cpow_ofNat] at h
  generalize deriv (deriv (cylF A B ν 1 lam ν)) z = D2 at h ⊢
  generalize deriv (cylF A B ν 1 lam ν) z = D1 at h ⊢
  generalize cylF A B ν 1 lam ν z = W at h ⊢
  field_simp
  linear_combination (norm := (field_simp; ring)) h / z

/-- **DLMF 10.13.4** (lower sign): `w = z^{−ν} 𝒞_ν(λz)` solves `w″ + ((1 + 2ν)/z) w′ + λ² w = 0`. -/
theorem dlmf_10_13_4_lower (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hw : lam * z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (-ν) * cylinderC A B ν (lam * z)) z +
      (1 + 2 * ν) / z * deriv (fun z : ℂ => z ^ (-ν) * cylinderC A B ν (lam * z)) z +
      lam ^ 2 * (z ^ (-ν) * cylinderC A B ν (lam * z)) = 0 := by
  have e : (fun z : ℂ => z ^ (-ν) * cylinderC A B ν (lam * z)) = cylF A B (-ν) 1 lam ν :=
    funext fun x => by simp [cylF, cpow_one]
  have h := dlmf_10_13_5 A B ν lam 1 (-ν) hz (by rwa [cpow_one])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ (-ν) * cylinderC A B ν (lam * z) = cylF A B (-ν) 1 lam ν z by
    simp [cylF, cpow_one]]
  rw [mul_one, cpow_ofNat] at h
  generalize deriv (deriv (cylF A B (-ν) 1 lam ν)) z = D2 at h ⊢
  generalize deriv (cylF A B (-ν) 1 lam ν) z = D1 at h ⊢
  generalize cylF A B (-ν) 1 lam ν z = W at h ⊢
  field_simp
  linear_combination (norm := (field_simp; ring)) h / z

/-- **DLMF 10.13.6**: `w = 𝒞_ν(λ eᶻ)` solves `w″ + (λ² e^{2z} − ν²) w = 0`. -/
theorem dlmf_10_13_6 (A B ν lam : ℂ) {z : ℂ} (hw : lam * cexp z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => cylinderC A B ν (lam * cexp z)) z +
      (lam ^ 2 * cexp (2 * z) - ν ^ 2) * cylinderC A B ν (lam * cexp z) = 0 := by
  have hU : IsOpen ((fun z : ℂ => lam * cexp z) ⁻¹' slitPlane) :=
    isOpen_slitPlane.preimage (by fun_prop)
  have hu : ∀ x : ℂ, HasDerivAt (fun x : ℂ => lam * cexp x) (lam * cexp x) x :=
    fun x => (Complex.hasDerivAt_exp x).const_mul lam
  have h1 : ∀ x ∈ (fun z : ℂ => lam * cexp z) ⁻¹' slitPlane, HasDerivAt
      (fun z : ℂ => cylinderC A B ν (lam * cexp z))
      (deriv (cylinderC A B ν) (lam * cexp x) * (lam * cexp x)) x := by
    intro x hx
    have := ((hasDerivAt_cylinderC_ode A B ν hx).1).comp x (hu x)
    exact this
  have h2 := (((hasDerivAt_cylinderC_ode A B ν hw).2).comp z (hu z)).mul (hu z)
  obtain ⟨_, d2⟩ := deriv2_of_hasDerivAt hU hw h1 h2
  rw [d2]
  have hw0 := slitPlane_ne_zero hw
  have hl : lam ≠ 0 := left_ne_zero_of_mul hw0
  have he : cexp z ≠ 0 := Complex.exp_ne_zero z
  simp only [Function.comp_apply]
  rw [show (2 : ℂ) * z = z + z by ring, Complex.exp_add]
  generalize cylinderC A B ν (lam * cexp z) = F
  generalize deriv (cylinderC A B ν) (lam * cexp z) = F1
  field_simp
  ring

/-- **DLMF 10.13.7**: `w = 𝒞_ν′(z)` solves
`z²(z² − ν²)w″ + z(z² − 3ν²)w′ + ((z² − ν²)² − (z² + ν²))w = 0`. -/
theorem dlmf_10_13_7 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * (z ^ 2 - ν ^ 2) * deriv (deriv (deriv (cylinderC A B ν))) z +
      z * (z ^ 2 - 3 * ν ^ 2) * deriv (deriv (cylinderC A B ν)) z +
      ((z ^ 2 - ν ^ 2) ^ 2 - (z ^ 2 + ν ^ 2)) * deriv (cylinderC A B ν) z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have h1 : ∀ x ∈ slitPlane, HasDerivAt (deriv (cylinderC A B ν))
      (-(1 / x * deriv (cylinderC A B ν) x + (1 - ν ^ 2 / x ^ 2) * cylinderC A B ν x)) x :=
    fun x hx => (hasDerivAt_cylinderC_ode A B ν hx).2
  obtain ⟨c0, c1⟩ := hasDerivAt_cylinderC_ode A B ν hz
  have h2 := ((((hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id' z) hz0).mul c1).add
    (((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_const z (ν ^ 2)).div ((hasDerivAt_id' z).pow 2)
      (pow_ne_zero 2 hz0))).mul c0)).neg
  obtain ⟨d1, d2⟩ := deriv2_of_hasDerivAt isOpen_slitPlane hz h1 h2
  rw [d1, d2]
  simp only [Pi.pow_apply, Pi.div_apply, Pi.sub_apply]
  generalize cylinderC A B ν z = F
  generalize deriv (cylinderC A B ν) z = F1
  field_simp
  ring


/-! ### 10.13.8 -/

theorem iterate_deriv_congr {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} (h : EqOn f g U) :
    ∀ k : ℕ, EqOn (deriv^[k] f) (deriv^[k] g) U := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih hy)

/-- A chain `F_j′ = c F_{j+1}` on an open set gives `(d/dz)^k F₀ = c^k F_k`. -/
theorem iterate_deriv_chain {U : Set ℂ} (hU : IsOpen U) (F : ℕ → ℂ → ℂ) (c : ℂ)
    (h : ∀ j : ℕ, ∀ x ∈ U, HasDerivAt (F j) (c * F (j + 1) x) x) :
    ∀ k : ℕ, EqOn (deriv^[k] (F 0)) (fun x => c ^ k * F k x) U := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    rw [Filter.EventuallyEq.deriv_eq (f₁ := deriv^[k] (F 0)) (f := fun x => c ^ k * F k x)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih hy),
      (((h k x hx).const_mul (c ^ k))).deriv]
    ring

/-- `z^{(ν−j)/2} 𝒞_{ν−j}(μ z^{1/2})`. -/
noncomputable def cylPhi (A B μ ν : ℂ) (j : ℕ) : ℂ → ℂ :=
  cylF A B ((ν - j) / 2) (1 / 2) μ (ν - j)

/-- `z^{−j/2} 𝒞_j(μ z^{1/2})`. -/
noncomputable def cylPsi (A B μ : ℂ) (j : ℕ) : ℂ → ℂ :=
  cylF A B (-((j : ℂ) / 2)) (1 / 2) μ j

theorem cpow_half_shift {z : ℂ} (hz0 : z ≠ 0) (a : ℂ) :
    z ^ (1 / 2 : ℂ) * z ^ a / z = z ^ (a - 1 / 2) := by
  rw [show a - 1 / 2 = 1 / 2 + a - 1 by ring, cpow_sub _ _ hz0, cpow_add _ _ hz0, cpow_one]

theorem hasDerivAt_cylF_of_mem (A B p q lam ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ q ∈ slitPlane) :
    HasDerivAt (cylF A B p q lam ν) (deriv (cylF A B p q lam ν) z) z :=
  (hasDerivAt_cylF A B p q lam ν hz hw).differentiableAt.hasDerivAt

/-- `(z^{(ν−j)/2}𝒞_{ν−j}(μ√z))′ = ½μ z^{(ν−j−1)/2}𝒞_{ν−j−1}(μ√z)`. -/
theorem hasDerivAt_cylPhi (A B μ ν : ℂ) (j : ℕ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : μ * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    HasDerivAt (cylPhi A B μ ν j) (μ / 2 * cylPhi A B μ ν (j + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := (dlmf_10_6_5 A B ((ν - j) / 2) (1 / 2) μ (ν - j) hz hw).1
  refine (hasDerivAt_cylF_of_mem A B _ _ _ _ hz hw).congr_deriv ?_
  simp only [cylPhi] at h ⊢
  simp only [cylF] at h ⊢
  rw [show (ν - j) / 2 - (ν - j) * (1 / 2) = 0 by ring, zero_mul, add_zero] at h
  have e : (ν - ((j + 1 : ℕ) : ℂ)) / 2 = (ν - j) / 2 - 1 / 2 := by push_cast; ring
  rw [e, ← cpow_half_shift hz0, show ν - ((j + 1 : ℕ) : ℂ) = ν - j - 1 by push_cast; ring]
  generalize deriv (cylF A B ((ν - ↑j) / 2) (1 / 2) μ (ν - ↑j)) z = D at h ⊢
  field_simp
  linear_combination 2 * h

/-- `(z^{−j/2}𝒞_j(μ√z))′ = −½μ z^{−(j+1)/2}𝒞_{j+1}(μ√z)`. -/
theorem hasDerivAt_cylPsi (A B μ : ℂ) (j : ℕ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : μ * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    HasDerivAt (cylPsi A B μ j) (-(μ / 2) * cylPsi A B μ (j + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := (dlmf_10_6_5 A B (-((j : ℂ) / 2)) (1 / 2) μ j hz hw).2
  refine (hasDerivAt_cylF_of_mem A B _ _ _ _ hz hw).congr_deriv ?_
  simp only [cylPsi] at h ⊢
  simp only [cylF] at h ⊢
  rw [show -((j : ℂ) / 2) + j * (1 / 2) = 0 by ring, zero_mul, add_zero] at h
  have e : -(((j + 1 : ℕ) : ℂ) / 2) = -((j : ℂ) / 2) - 1 / 2 := by push_cast; ring
  rw [e, ← cpow_half_shift hz0, show ((j + 1 : ℕ) : ℂ) = j + 1 by push_cast; ring]
  generalize deriv (cylF A B (-((j : ℂ) / 2)) (1 / 2) μ j) z = D at h ⊢
  field_simp
  linear_combination 2 * h

/-- **DLMF 10.13.8**: `w = z^{n/2} 𝒞_n(2λ e^{kπi/n} z^{1/2})` solves
`w^{(2n)} = (−1)ⁿ λ^{2n} z^{−n} w` (`n ≥ 1`; any integer `k`, DLMF lists `k = 0, …, 2n − 1`). -/
theorem dlmf_10_13_8 (A B lam : ℂ) {n : ℕ} (hn : n ≠ 0) (k : ℤ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : 2 * lam * cexp (k * π * I / n) * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    iteratedDeriv (2 * n) (fun z : ℂ => z ^ ((n : ℂ) / 2) *
        cylinderC A B n (2 * lam * cexp (k * π * I / n) * z ^ (1 / 2 : ℂ))) z =
      (-1) ^ n * lam ^ (2 * n) * (z ^ n)⁻¹ *
        (z ^ ((n : ℂ) / 2) * cylinderC A B n (2 * lam * cexp (k * π * I / n) * z ^ (1 / 2 : ℂ))) := by
  set μ := 2 * lam * cexp (k * π * I / n)
  have hz0 := slitPlane_ne_zero hz
  have hU := isOpen_cylDomain μ (1 / 2)
  have hzU : z ∈ slitPlane ∩ (fun z : ℂ => μ * z ^ (1 / 2 : ℂ)) ⁻¹' slitPlane := ⟨hz, hw⟩
  have e0 : (fun z : ℂ => z ^ ((n : ℂ) / 2) * cylinderC A B n (μ * z ^ (1 / 2 : ℂ))) =
      cylPhi A B μ n 0 := funext fun x => by simp [cylPhi, cylF]
  have hφ := iterate_deriv_chain hU (cylPhi A B μ n) (μ / 2)
    (fun j x hx => hasDerivAt_cylPhi A B μ n j hx.1 hx.2) n
  have hψ := iterate_deriv_chain hU (fun j x => (μ / 2) ^ n * cylPsi A B μ j x) (-(μ / 2))
    (fun j x hx => by
      have := (hasDerivAt_cylPsi A B μ j hx.1 hx.2).const_mul ((μ / 2) ^ n)
      exact this.congr_deriv (by ring)) n
  have hmid : EqOn (deriv^[n] (cylPhi A B μ n 0)) (fun x => (μ / 2) ^ n * cylPsi A B μ 0 x)
      (slitPlane ∩ (fun z : ℂ => μ * z ^ (1 / 2 : ℂ)) ⁻¹' slitPlane) := by
    intro x hx
    rw [hφ hx]
    simp [cylPhi, cylPsi, cylF]
  rw [iteratedDeriv_eq_iterate, e0, two_mul, Function.iterate_add_apply,
    iterate_deriv_congr hU hmid n hzU, hψ hzU]
  -- constants: `(−μ/2)ⁿ(μ/2)ⁿ = (−1)ⁿ λ^{2n}`
  have hμ : (μ / 2) ^ (n + n) = lam ^ (n + n) := by
    simp only [μ]
    rw [show 2 * lam * cexp (k * π * I / n) / 2 = lam * cexp (k * π * I / n) by ring, mul_pow,
      ← Complex.exp_natCast_mul]
    have : ((n + n : ℕ) : ℂ) * (k * π * I / n) = k * (2 * π * I) := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hz2 : z ^ ((n : ℂ) / 2) * z ^ ((n : ℂ) / 2) = z ^ n := by
    rw [← cpow_add _ _ hz0, add_halves, cpow_natCast]
  have hzh : z ^ ((n : ℂ) / 2) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hz0)
  simp only [cylPsi, cylF, cpow_neg]
  rw [← hz2, ← hμ, neg_pow, pow_add]
  field_simp

end Azurite.DLMF
