/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section13Products
public import Azurite.Texts.DLMF.Chapter10.Section29

@[expose] public section

/-!
# DLMF §10.36: Other differential equations for modified Bessel functions

`𝒵_ν = modBesselZ A B ν = A I_ν + B e^{νπi}K_ν` (§10.25(ii)), on the principal branch; each equation holds where the
arguments of the `𝒵` lie in the cut plane, as in §10.13.
* "The quantity `λ²` in 10.13.1–10.13.6 and 10.13.8 can be replaced by `−λ²` if at the same time the symbol `𝒞` … is
  replaced by `𝒵`": `dlmf_10_36_13_1`, …, `dlmf_10_36_13_6`, `dlmf_10_36_13_8`. In 10.13.8 `(−1)ⁿλ^{2n}` becomes `λ^{2n}`.
* 10.36.1 (`w = 𝒵_ν′`) and 10.36.2 (`w = e^{∓z}𝒵_ν`).
* "Differential equations for products can be obtained from 10.13.9–10.13.11 by replacing `z` by `iz`":
  `dlmf_10_36_13_9`, `dlmf_10_36_13_10`, `dlmf_10_36_13_11`.

The proofs are those of §10.13 with `w″ + w′/z − (1 + ν²/z²)w = 0` for Bessel's equation.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem hasDerivAt_modBesselZ_ode (A B ν : ℂ) {u : ℂ} (hu : u ∈ slitPlane) :
    HasDerivAt (modBesselZ A B ν) (deriv (modBesselZ A B ν) u) u ∧
    HasDerivAt (deriv (modBesselZ A B ν))
      (-(1 / u * deriv (modBesselZ A B ν) u + -(1 + ν ^ 2 / u ^ 2) * modBesselZ A B ν u)) u :=
  IsODESolution.hasDerivAt isOpen_slitPlane (isModBesselSol_modBesselZ A B ν) hu

/-- `z^p 𝒵_ν(λ z^q)`. -/
noncomputable def modF (A B p q lam ν z : ℂ) : ℂ := z ^ p * modBesselZ A B ν (lam * z ^ q)

/-! ### 10.13.1–10.13.6 with `λ² ↦ −λ²`, and 10.36.1 -/

/-- **DLMF 10.13.5 with `λ² ↦ −λ²`** (§10.36): `w = z^r 𝒵_ν(λ z^q)` solves
`z²w″ + (1 − 2r)zw′ + (−λ²q²z^{2q} + r² − ν²q²)w = 0`. -/
theorem dlmf_10_36_13_5 (A B ν lam q r : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ q ∈ slitPlane) :
    z ^ 2 * deriv (deriv (modF A B r q lam ν)) z + (1 - 2 * r) * z * deriv (modF A B r q lam ν) z +
      (-(lam ^ 2) * q ^ 2 * z ^ (2 * q) + r ^ 2 - ν ^ 2 * q ^ 2) * modF A B r q lam ν z = 0 := by
  have hU := isOpen_cylDomain lam q
  have h1 : ∀ x ∈ slitPlane ∩ (fun z : ℂ => lam * z ^ q) ⁻¹' slitPlane, HasDerivAt
      (modF A B r q lam ν) (r * x ^ (r - 1) * modBesselZ A B ν (lam * x ^ q) +
        x ^ r * (deriv (modBesselZ A B ν) (lam * x ^ q) * (lam * (q * x ^ (q - 1))))) x := by
    intro x hx
    have := (hasDerivAt_cpow_const' r hx.1).mul
      (((hasDerivAt_modBesselZ_ode A B ν hx.2).1).comp x (hasDerivAt_lam_cpow lam q hx.1))
    exact this
  have h2 := (((hasDerivAt_cpow_const' (r - 1) hz).const_mul r).mul
      (((hasDerivAt_modBesselZ_ode A B ν hw).1).comp z (hasDerivAt_lam_cpow lam q hz))).add
    ((hasDerivAt_cpow_const' r hz).mul
      ((((hasDerivAt_modBesselZ_ode A B ν hw).2).comp z (hasDerivAt_lam_cpow lam q hz)).mul
        (((hasDerivAt_cpow_const' (q - 1) hz).const_mul q).const_mul lam)))
  obtain ⟨d1, d2⟩ := deriv2_of_hasDerivAt hU ⟨hz, hw⟩ h1 h2
  rw [d1, d2]
  have hz0 := slitPlane_ne_zero hz
  have hw0 := slitPlane_ne_zero hw
  have hzq : z ^ q ≠ 0 := right_ne_zero_of_mul hw0
  have hl : lam ≠ 0 := left_ne_zero_of_mul hw0
  simp only [modF, Function.comp_apply, Pi.mul_apply]
  simp only [cpow_sub _ _ hz0, cpow_one]
  rw [show (2 : ℂ) * q = (2 : ℕ) * q by norm_num, cpow_nat_mul]
  generalize modBesselZ A B ν (lam * z ^ q) = F
  generalize deriv (modBesselZ A B ν) (lam * z ^ q) = F1
  generalize z ^ q = W at hw0 hzq ⊢
  generalize z ^ r = P
  field_simp
  ring


/-- **DLMF 10.13.1 with `λ² ↦ −λ²`** (§10.36): `w = z^{1/2} 𝒵_ν(λz)` solves `w″ + (−λ² − (ν² − ¼)/z²) w = 0`. -/
theorem dlmf_10_36_13_1 (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hw : lam * z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z)) z +
      (-lam ^ 2 - (ν ^ 2 - 1 / 4) / z ^ 2) * (z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z)) = 0 := by
  have e : (fun z : ℂ => z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z)) = modF A B (1 / 2) 1 lam ν :=
    funext fun x => by simp [modF, cpow_one]
  have h := dlmf_10_36_13_5 A B ν lam 1 (1 / 2) hz (by rwa [cpow_one])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z) = modF A B (1 / 2) 1 lam ν z by
    simp [modF, cpow_one]]
  rw [mul_one, cpow_ofNat] at h
  generalize deriv (deriv (modF A B (1 / 2) 1 lam ν)) z = D2 at h ⊢
  generalize deriv (modF A B (1 / 2) 1 lam ν) z = D1 at h ⊢
  generalize modF A B (1 / 2) 1 lam ν z = W at h ⊢
  field_simp
  linear_combination 4 * h

/-- **DLMF 10.13.2 with `λ² ↦ −λ²`** (§10.36): `w = z^{1/2} 𝒵_ν(λ z^{1/2})` solves `w″ + (−λ²/(4z) − (ν² − 1)/(4z²)) w = 0`. -/
theorem dlmf_10_36_13_2 (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z ^ (1 / 2 : ℂ))) z +
      (-lam ^ 2 / (4 * z) - (ν ^ 2 - 1) / (4 * z ^ 2)) *
        (z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z ^ (1 / 2 : ℂ))) = 0 := by
  have h := dlmf_10_36_13_5 A B ν lam (1 / 2) (1 / 2) hz hw
  have hz0 := slitPlane_ne_zero hz
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one] at h
  change _ = (0 : ℂ)
  rw [show (fun z : ℂ => z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z ^ (1 / 2 : ℂ))) =
    modF A B (1 / 2) (1 / 2) lam ν from rfl, show z ^ (1 / 2 : ℂ) * modBesselZ A B ν (lam * z ^ (1 / 2 : ℂ)) =
    modF A B (1 / 2) (1 / 2) lam ν z from rfl]
  generalize deriv (deriv (modF A B (1 / 2) (1 / 2) lam ν)) z = D2 at h ⊢
  generalize deriv (modF A B (1 / 2) (1 / 2) lam ν) z = D1 at h ⊢
  generalize modF A B (1 / 2) (1 / 2) lam ν z = W at h ⊢
  field_simp
  linear_combination 4 * h

/-- **DLMF 10.13.3 with `λ² ↦ −λ²`** (§10.36): `w = z^{1/2} 𝒵_{1/p}(2λ z^{p/2}/p)` solves `w″ − λ² z^{p−2} w = 0` (`p ≠ 0`). -/
theorem dlmf_10_36_13_3 (A B lam p : ℂ) (hp : p ≠ 0) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : 2 * lam * z ^ (p / 2) / p ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (1 / 2 : ℂ) * modBesselZ A B (1 / p) (2 * lam * z ^ (p / 2) / p)) z -
      lam ^ 2 * z ^ (p - 2) * (z ^ (1 / 2 : ℂ) * modBesselZ A B (1 / p) (2 * lam * z ^ (p / 2) / p)) = 0 := by
  have e : (fun z : ℂ => z ^ (1 / 2 : ℂ) * modBesselZ A B (1 / p) (2 * lam * z ^ (p / 2) / p)) =
      modF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p) :=
    funext fun x => by simp only [modF]; congr 2; ring
  have h := dlmf_10_36_13_5 A B (1 / p) (2 * lam / p) (p / 2) (1 / 2) hz
    (by rwa [show 2 * lam / p * z ^ (p / 2) = 2 * lam * z ^ (p / 2) / p by ring])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ (1 / 2 : ℂ) * modBesselZ A B (1 / p) (2 * lam * z ^ (p / 2) / p) =
    modF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p) z by rw [← e]]
  rw [show 2 * (p / 2) = p by ring] at h
  rw [cpow_sub _ _ hz0, cpow_ofNat]
  generalize deriv (deriv (modF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p))) z = D2 at h ⊢
  generalize deriv (modF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p)) z = D1 at h ⊢
  generalize modF A B (1 / 2) (p / 2) (2 * lam / p) (1 / p) z = W at h ⊢
  field_simp
  field_simp at h
  linear_combination h / 4

/-- **DLMF 10.13.4 with `λ² ↦ −λ²`** (§10.36) (upper sign): `w = z^ν 𝒵_ν(λz)` solves `w″ + ((1 − 2ν)/z) w′ − λ² w = 0`. -/
theorem dlmf_10_36_13_4_upper (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hw : lam * z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ ν * modBesselZ A B ν (lam * z)) z +
      (1 - 2 * ν) / z * deriv (fun z : ℂ => z ^ ν * modBesselZ A B ν (lam * z)) z -
      lam ^ 2 * (z ^ ν * modBesselZ A B ν (lam * z)) = 0 := by
  have e : (fun z : ℂ => z ^ ν * modBesselZ A B ν (lam * z)) = modF A B ν 1 lam ν :=
    funext fun x => by simp [modF, cpow_one]
  have h := dlmf_10_36_13_5 A B ν lam 1 ν hz (by rwa [cpow_one])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ ν * modBesselZ A B ν (lam * z) = modF A B ν 1 lam ν z by
    simp [modF, cpow_one]]
  rw [mul_one, cpow_ofNat] at h
  generalize deriv (deriv (modF A B ν 1 lam ν)) z = D2 at h ⊢
  generalize deriv (modF A B ν 1 lam ν) z = D1 at h ⊢
  generalize modF A B ν 1 lam ν z = W at h ⊢
  field_simp
  linear_combination (norm := (field_simp; ring)) h / z

/-- **DLMF 10.13.4 with `λ² ↦ −λ²`** (§10.36) (lower sign): `w = z^{−ν} 𝒵_ν(λz)` solves `w″ + ((1 + 2ν)/z) w′ − λ² w = 0`. -/
theorem dlmf_10_36_13_4_lower (A B ν lam : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hw : lam * z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (-ν) * modBesselZ A B ν (lam * z)) z +
      (1 + 2 * ν) / z * deriv (fun z : ℂ => z ^ (-ν) * modBesselZ A B ν (lam * z)) z -
      lam ^ 2 * (z ^ (-ν) * modBesselZ A B ν (lam * z)) = 0 := by
  have e : (fun z : ℂ => z ^ (-ν) * modBesselZ A B ν (lam * z)) = modF A B (-ν) 1 lam ν :=
    funext fun x => by simp [modF, cpow_one]
  have h := dlmf_10_36_13_5 A B ν lam 1 (-ν) hz (by rwa [cpow_one])
  have hz0 := slitPlane_ne_zero hz
  rw [e, show z ^ (-ν) * modBesselZ A B ν (lam * z) = modF A B (-ν) 1 lam ν z by
    simp [modF, cpow_one]]
  rw [mul_one, cpow_ofNat] at h
  generalize deriv (deriv (modF A B (-ν) 1 lam ν)) z = D2 at h ⊢
  generalize deriv (modF A B (-ν) 1 lam ν) z = D1 at h ⊢
  generalize modF A B (-ν) 1 lam ν z = W at h ⊢
  field_simp
  linear_combination (norm := (field_simp; ring)) h / z

/-- **DLMF 10.13.6 with `λ² ↦ −λ²`** (§10.36): `w = 𝒵_ν(λ eᶻ)` solves `w″ + (−λ² e^{2z} − ν²) w = 0`. -/
theorem dlmf_10_36_13_6 (A B ν lam : ℂ) {z : ℂ} (hw : lam * cexp z ∈ slitPlane) :
    deriv (deriv fun z : ℂ => modBesselZ A B ν (lam * cexp z)) z +
      (-(lam ^ 2) * cexp (2 * z) - ν ^ 2) * modBesselZ A B ν (lam * cexp z) = 0 := by
  have hU : IsOpen ((fun z : ℂ => lam * cexp z) ⁻¹' slitPlane) :=
    isOpen_slitPlane.preimage (by fun_prop)
  have hu : ∀ x : ℂ, HasDerivAt (fun x : ℂ => lam * cexp x) (lam * cexp x) x :=
    fun x => (Complex.hasDerivAt_exp x).const_mul lam
  have h1 : ∀ x ∈ (fun z : ℂ => lam * cexp z) ⁻¹' slitPlane, HasDerivAt
      (fun z : ℂ => modBesselZ A B ν (lam * cexp z))
      (deriv (modBesselZ A B ν) (lam * cexp x) * (lam * cexp x)) x := by
    intro x hx
    have := ((hasDerivAt_modBesselZ_ode A B ν hx).1).comp x (hu x)
    exact this
  have h2 := (((hasDerivAt_modBesselZ_ode A B ν hw).2).comp z (hu z)).mul (hu z)
  obtain ⟨_, d2⟩ := deriv2_of_hasDerivAt hU hw h1 h2
  rw [d2]
  have hw0 := slitPlane_ne_zero hw
  have hl : lam ≠ 0 := left_ne_zero_of_mul hw0
  have he : cexp z ≠ 0 := Complex.exp_ne_zero z
  simp only [Function.comp_apply]
  rw [show (2 : ℂ) * z = z + z by ring, Complex.exp_add]
  generalize modBesselZ A B ν (lam * cexp z) = F
  generalize deriv (modBesselZ A B ν) (lam * cexp z) = F1
  field_simp
  ring

/-- **DLMF 10.36.1**: `w = 𝒵_ν′(z)` solves
`z²(z² + ν²)w″ + z(z² + 3ν²)w′ − ((z² + ν²)² + z² − ν²)w = 0`. -/
theorem dlmf_10_36_1 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * (z ^ 2 + ν ^ 2) * deriv (deriv (deriv (modBesselZ A B ν))) z +
      z * (z ^ 2 + 3 * ν ^ 2) * deriv (deriv (modBesselZ A B ν)) z -
      ((z ^ 2 + ν ^ 2) ^ 2 + z ^ 2 - ν ^ 2) * deriv (modBesselZ A B ν) z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have h1 : ∀ x ∈ slitPlane, HasDerivAt (deriv (modBesselZ A B ν))
      (-(1 / x * deriv (modBesselZ A B ν) x + -(1 + ν ^ 2 / x ^ 2) * modBesselZ A B ν x)) x :=
    fun x hx => (hasDerivAt_modBesselZ_ode A B ν hx).2
  obtain ⟨c0, c1⟩ := hasDerivAt_modBesselZ_ode A B ν hz
  have h2 := ((((hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id' z) hz0).mul c1).add
    (((hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_const z (ν ^ 2)).div ((hasDerivAt_id' z).pow 2)
      (pow_ne_zero 2 hz0))).neg.mul c0)).neg
  obtain ⟨d1, d2⟩ := deriv2_of_hasDerivAt isOpen_slitPlane hz h1 h2
  rw [d1, d2]
  simp only [Pi.pow_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply]
  generalize modBesselZ A B ν z = F
  generalize deriv (modBesselZ A B ν) z = F1
  field_simp
  ring


/-- **DLMF 10.36.2** (both signs, `σ = ±1`): `w = e^{∓z} 𝒵_ν(z)` solves `z²w″ + z(1 ± 2z)w′ + (±z − ν²)w = 0`. -/
theorem modBesselZ_exp_ode (A B ν : ℂ) {σ : ℂ} (hσ : σ ^ 2 = 1) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv fun z => cexp (-(σ * z)) * modBesselZ A B ν z) z +
      z * (1 + 2 * σ * z) * deriv (fun z => cexp (-(σ * z)) * modBesselZ A B ν z) z +
      (σ * z - ν ^ 2) * (cexp (-(σ * z)) * modBesselZ A B ν z) = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have he : ∀ x : ℂ, HasDerivAt (fun x : ℂ => cexp (-(σ * x))) (cexp (-(σ * x)) * -σ) x := fun x =>
    (((hasDerivAt_id' x).const_mul σ).neg.cexp).congr_deriv (by show cexp (-(σ * x)) * _ = _; ring)
  have h1 : ∀ x ∈ slitPlane, HasDerivAt (fun z => cexp (-(σ * z)) * modBesselZ A B ν z)
      (cexp (-(σ * x)) * -σ * modBesselZ A B ν x + cexp (-(σ * x)) * deriv (modBesselZ A B ν) x) x :=
    fun x hx => (he x).mul (hasDerivAt_modBesselZ_ode A B ν hx).1
  obtain ⟨c0, c1⟩ := hasDerivAt_modBesselZ_ode A B ν hz
  have h2 := (((he z).mul_const (-σ)).mul c0).add ((he z).mul c1)
  obtain ⟨d1, d2⟩ := deriv2_of_hasDerivAt isOpen_slitPlane hz h1 h2
  rw [d1, d2]
  generalize modBesselZ A B ν z = F
  generalize deriv (modBesselZ A B ν) z = F1
  generalize cexp (-(σ * z)) = E
  field_simp
  linear_combination (-(z ^ 2 * E * F)) * hσ

/-- **DLMF 10.36.2**: `w = e^{∓z} 𝒵_ν(z)` solves `z²w″ + z(1 ± 2z)w′ + (±z − ν²)w = 0` (upper signs, then lower). -/
theorem dlmf_10_36_2 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv fun z => cexp (-z) * modBesselZ A B ν z) z +
      z * (1 + 2 * z) * deriv (fun z => cexp (-z) * modBesselZ A B ν z) z +
      (z - ν ^ 2) * (cexp (-z) * modBesselZ A B ν z) = 0 ∧
    z ^ 2 * deriv (deriv fun z => cexp z * modBesselZ A B ν z) z +
      z * (1 - 2 * z) * deriv (fun z => cexp z * modBesselZ A B ν z) z +
      (-z - ν ^ 2) * (cexp z * modBesselZ A B ν z) = 0 := by
  constructor
  · simpa only [one_mul, mul_one] using modBesselZ_exp_ode A B ν (σ := 1) (by norm_num) hz
  · have h := modBesselZ_exp_ode A B ν (σ := -1) (by norm_num) hz
    simp only [neg_one_mul, neg_neg] at h
    linear_combination h

/-! ### 10.13.8 with `λ² ↦ −λ²` -/

/-- `z^{(ν−j)/2} 𝒵_{ν−j}(μ z^{1/2})`. -/
noncomputable def modPhi (A B μ ν : ℂ) (j : ℕ) : ℂ → ℂ :=
  modF A B ((ν - j) / 2) (1 / 2) μ (ν - j)

/-- `z^{−j/2} 𝒵_j(μ z^{1/2})`. -/
noncomputable def modPsi (A B μ : ℂ) (j : ℕ) : ℂ → ℂ :=
  modF A B (-((j : ℂ) / 2)) (1 / 2) μ j

/-- `(z^{p}𝒵_ν(μ√z))′ = ½μz^{p−½}𝒵_{ν−1}(μ√z) + (p − ½ν)z^{p−1}𝒵_ν(μ√z)
= ½μz^{p−½}𝒵_{ν+1}(μ√z) + (p + ½ν)z^{p−1}𝒵_ν(μ√z)`. -/
theorem hasDerivAt_modF_half (A B p μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hw : μ * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    HasDerivAt (modF A B p (1 / 2) μ ν)
      (μ / 2 * modF A B (p - 1 / 2) (1 / 2) μ (ν - 1) z + (p - ν / 2) * (z ^ p / z * modBesselZ A B ν (μ * z ^ (1 / 2 : ℂ)))) z ∧
    HasDerivAt (modF A B p (1 / 2) μ ν)
      (μ / 2 * modF A B (p - 1 / 2) (1 / 2) μ (ν + 1) z + (p + ν / 2) * (z ^ p / z * modBesselZ A B ν (μ * z ^ (1 / 2 : ℂ)))) z := by
  have hz0 := slitPlane_ne_zero hz
  have hw0 := slitPlane_ne_zero hw
  have hμ : μ ≠ 0 := left_ne_zero_of_mul hw0
  have hs0 : z ^ (1 / 2 : ℂ) ≠ 0 := right_ne_zero_of_mul hw0
  have hs : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by rw [← cpow_add _ _ hz0, add_halves, cpow_one]
  have hc := (hasDerivAt_modBesselZ A B ν hw).comp z (hasDerivAt_lam_cpow μ (1 / 2) hz)
  have h := (hasDerivAt_cpow_const' p hz).mul hc
  have hr := dlmf_10_29_1 A B ν hw0
  have key : p * z ^ (p - 1) * modBesselZ A B ν (μ * z ^ (1 / 2 : ℂ)) + z ^ p *
      ((modBesselZ A B (ν + 1) (μ * z ^ (1 / 2 : ℂ)) + ν / (μ * z ^ (1 / 2 : ℂ)) * modBesselZ A B ν (μ * z ^ (1 / 2 : ℂ))) *
        (μ * (1 / 2 * z ^ ((1 / 2 : ℂ) - 1)))) =
      μ / 2 * modF A B (p - 1 / 2) (1 / 2) μ (ν + 1) z +
        (p + ν / 2) * (z ^ p / z * modBesselZ A B ν (μ * z ^ (1 / 2 : ℂ))) := by
    simp only [modF, cpow_sub _ _ hz0, cpow_one]
    generalize modBesselZ A B (ν + 1) (μ * z ^ (1 / 2 : ℂ)) = Y
    generalize modBesselZ A B ν (μ * z ^ (1 / 2 : ℂ)) = F
    generalize z ^ (1 / 2 : ℂ) = s at hs hs0 ⊢
    generalize z ^ p = P
    subst hs
    field_simp
    ring
  have h2 : HasDerivAt (modF A B p (1 / 2) μ ν) _ z := h.congr_deriv key
  refine ⟨h2.congr_deriv ?_, h2⟩
  simp only [modF, cpow_sub _ _ hz0]
  generalize modBesselZ A B (ν + 1) (μ * z ^ (1 / 2 : ℂ)) = Y at hr ⊢
  generalize modBesselZ A B (ν - 1) (μ * z ^ (1 / 2 : ℂ)) = X at hr ⊢
  generalize modBesselZ A B ν (μ * z ^ (1 / 2 : ℂ)) = F at hr ⊢
  generalize z ^ (1 / 2 : ℂ) = s at hs hs0 hr ⊢
  generalize z ^ p = P
  subst hs
  rw [show Y = X - 2 * ν / (μ * s) * F by linear_combination -hr]
  field_simp
  ring

/-- `(z^{(ν−j)/2}𝒵_{ν−j}(μ√z))′ = ½μ z^{(ν−j−1)/2}𝒵_{ν−j−1}(μ√z)`. -/
theorem hasDerivAt_modPhi (A B μ ν : ℂ) (j : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hw : μ * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    HasDerivAt (modPhi A B μ ν j) (μ / 2 * modPhi A B μ ν (j + 1) z) z := by
  refine (hasDerivAt_modF_half A B ((ν - j) / 2) μ (ν - j) hz hw).1.congr_deriv ?_
  rw [sub_self, zero_mul, add_zero, modPhi, show (ν - ((j + 1 : ℕ) : ℂ)) / 2 = (ν - j) / 2 - 1 / 2 by push_cast; ring,
    show ν - ((j + 1 : ℕ) : ℂ) = ν - j - 1 by push_cast; ring]

/-- `(z^{−j/2}𝒵_j(μ√z))′ = ½μ z^{−(j+1)/2}𝒵_{j+1}(μ√z)`. -/
theorem hasDerivAt_modPsi (A B μ : ℂ) (j : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hw : μ * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    HasDerivAt (modPsi A B μ j) (μ / 2 * modPsi A B μ (j + 1) z) z := by
  refine (hasDerivAt_modF_half A B (-((j : ℂ) / 2)) μ j hz hw).2.congr_deriv ?_
  rw [neg_add_cancel, zero_mul, add_zero, modPsi, show -(((j + 1 : ℕ) : ℂ) / 2) = -((j : ℂ) / 2) - 1 / 2 by push_cast; ring,
    show ((j + 1 : ℕ) : ℂ) = j + 1 by push_cast; ring]

/-- **DLMF 10.13.8 with `λ² ↦ −λ²`** (§10.36): `w = z^{n/2} 𝒵_n(2λ e^{kπi/n} z^{1/2})` solves
`w^{(2n)} = λ^{2n} z^{−n} w` (`n ≥ 1`; any integer `k`, DLMF lists `k = 0, …, 2n − 1`). -/
theorem dlmf_10_36_13_8 (A B lam : ℂ) {n : ℕ} (hn : n ≠ 0) (k : ℤ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : 2 * lam * cexp (k * π * I / n) * z ^ (1 / 2 : ℂ) ∈ slitPlane) :
    iteratedDeriv (2 * n) (fun z : ℂ => z ^ ((n : ℂ) / 2) *
        modBesselZ A B n (2 * lam * cexp (k * π * I / n) * z ^ (1 / 2 : ℂ))) z =
      lam ^ (2 * n) * (z ^ n)⁻¹ *
        (z ^ ((n : ℂ) / 2) * modBesselZ A B n (2 * lam * cexp (k * π * I / n) * z ^ (1 / 2 : ℂ))) := by
  set μ := 2 * lam * cexp (k * π * I / n)
  have hz0 := slitPlane_ne_zero hz
  have hU := isOpen_cylDomain μ (1 / 2)
  have hzU : z ∈ slitPlane ∩ (fun z : ℂ => μ * z ^ (1 / 2 : ℂ)) ⁻¹' slitPlane := ⟨hz, hw⟩
  have e0 : (fun z : ℂ => z ^ ((n : ℂ) / 2) * modBesselZ A B n (μ * z ^ (1 / 2 : ℂ))) =
      modPhi A B μ n 0 := funext fun x => by simp [modPhi, modF]
  have hφ := iterate_deriv_chain hU (modPhi A B μ n) (μ / 2)
    (fun j x hx => hasDerivAt_modPhi A B μ n j hx.1 hx.2) n
  have hψ := iterate_deriv_chain hU (fun j x => (μ / 2) ^ n * modPsi A B μ j x) (μ / 2)
    (fun j x hx => by
      have := (hasDerivAt_modPsi A B μ j hx.1 hx.2).const_mul ((μ / 2) ^ n)
      exact this.congr_deriv (by ring)) n
  have hmid : EqOn (deriv^[n] (modPhi A B μ n 0)) (fun x => (μ / 2) ^ n * modPsi A B μ 0 x)
      (slitPlane ∩ (fun z : ℂ => μ * z ^ (1 / 2 : ℂ)) ⁻¹' slitPlane) := by
    intro x hx
    rw [hφ hx]
    simp [modPhi, modPsi, modF]
  rw [iteratedDeriv_eq_iterate, e0, two_mul, Function.iterate_add_apply,
    iterate_deriv_congr hU hmid n hzU, hψ hzU]
  -- constants: `(μ/2)ⁿ(μ/2)ⁿ = λ^{2n}`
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
  simp only [modPsi, modF, cpow_neg]
  rw [← hz2, ← hμ, pow_add]
  field_simp

/-! ### Products: 10.13.9–10.13.11 with `z ↦ iz` -/

theorem hasDerivAt_modBesselG (ν : ℂ) {z : ℂ} (hz0 : z ≠ 0) :
    HasDerivAt (fun z : ℂ => -(1 + ν ^ 2 / z ^ 2)) (2 * ν ^ 2 / z ^ 3) z :=
  ((hasDerivAt_besselG ν hz0).sub_const 2).congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)

theorem differentiableOn_modBesselG (ν : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => -(1 + ν ^ 2 / z ^ 2)) slitPlane :=
  fun _ hz => (hasDerivAt_modBesselG ν (slitPlane_ne_zero hz)).differentiableAt.differentiableWithinAt

/-- **DLMF 10.13.9 with `z ↦ iz`** (§10.36): `w = 𝒵_ν(z) 𝒴_ν(z)` solves
`z²w‴ + 3zw″ + (−4z² + 1 − 4ν²)w′ − 4zw = 0`. -/
theorem dlmf_10_36_13_9 (A B A' B' ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (deriv fun z => modBesselZ A B ν z * modBesselZ A' B' ν z)) z +
      3 * z * deriv (deriv fun z => modBesselZ A B ν z * modBesselZ A' B' ν z) z +
      (-4 * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun z => modBesselZ A B ν z * modBesselZ A' B' ν z) z -
      4 * z * (modBesselZ A B ν z * modBesselZ A' B' ν z) = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have h := dlmf_1_13_23 isOpen_slitPlane differentiableOn_one_div (differentiableOn_modBesselG ν)
    (isModBesselSol_modBesselZ A B ν) (isModBesselSol_modBesselZ A' B' ν) hz
  rw [(hasDerivAt_one_div hz0).deriv, (hasDerivAt_modBesselG ν hz0).deriv] at h
  generalize deriv (deriv (deriv fun z => modBesselZ A B ν z * modBesselZ A' B' ν z)) z = D3 at h ⊢
  generalize deriv (deriv fun z => modBesselZ A B ν z * modBesselZ A' B' ν z) z = D2 at h ⊢
  generalize deriv (fun z => modBesselZ A B ν z * modBesselZ A' B' ν z) z = D1 at h ⊢
  generalize modBesselZ A B ν z * modBesselZ A' B' ν z = W at h ⊢
  linear_combination (norm := (field_simp; ring)) z ^ 2 * h

/-- **DLMF 10.13.10 with `z ↦ iz`** (§10.36): `w = z 𝒵_ν(z) 𝒴_ν(z)` solves
`z³w‴ + z(−4z² + 1 − 4ν²)w′ + (4ν² − 1)w = 0`. -/
theorem dlmf_10_36_13_10 (A B A' B' ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 3 * deriv (deriv (deriv fun z => z * modBesselZ A B ν z * modBesselZ A' B' ν z)) z +
      z * (-4 * z ^ 2 + 1 - 4 * ν ^ 2) *
        deriv (fun z => z * modBesselZ A B ν z * modBesselZ A' B' ν z) z +
      (4 * ν ^ 2 - 1) * (z * modBesselZ A B ν z * modBesselZ A' B' ν z) = 0 := by
  have hz0 := slitPlane_ne_zero hz
  set C := modBesselZ A B ν
  have hU : ∀ x ∈ slitPlane, HasDerivAt (fun x => x * C x) (C x + x * deriv C x) x ∧
      HasDerivAt (fun x => C x + x * deriv C x)
        (-((fun x : ℂ => -(1 / x)) x * (C x + x * deriv C x) +
          (fun x : ℂ => -1 + (1 - ν ^ 2) / x ^ 2) x * (x * C x))) x := by
    intro x hx
    have hx0 := slitPlane_ne_zero hx
    obtain ⟨c0, c1⟩ := hasDerivAt_modBesselZ_ode A B ν hx
    refine ⟨((hasDerivAt_id' x).mul c0).congr_deriv (by ring),
      (c0.add ((hasDerivAt_id' x).mul c1)).congr_deriv ?_⟩
    field_simp; ring
  have hV : ∀ x ∈ slitPlane, HasDerivAt (modBesselZ A' B' ν) (deriv (modBesselZ A' B' ν) x) x ∧
      HasDerivAt (deriv (modBesselZ A' B' ν))
        (-((fun x : ℂ => 1 / x) x * deriv (modBesselZ A' B' ν) x +
          (fun x : ℂ => -(1 + ν ^ 2 / x ^ 2)) x * modBesselZ A' B' ν x)) x :=
    fun x hx => hasDerivAt_modBesselZ_ode A' B' ν hx
  have ha : ∀ x : ℂ, x ≠ 0 → HasDerivAt (fun x : ℂ => -(1 / x)) (1 / x ^ 2) x :=
    fun x hx => (hasDerivAt_one_div hx).neg.congr_deriv (by ring)
  have hb : ∀ x : ℂ, x ≠ 0 → HasDerivAt (fun x : ℂ => -1 + (1 - ν ^ 2) / x ^ 2)
      (-(2 * (1 - ν ^ 2) / x ^ 3)) x := fun x hx =>
    ((hasDerivAt_const x (-1 : ℂ)).add ((hasDerivAt_const x (1 - ν ^ 2)).div ((hasDerivAt_id' x).pow 2)
      (pow_ne_zero 2 hx))).congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)
  obtain ⟨d1, d2, d3⟩ := deriv_three_mul isOpen_slitPlane hU hV
    (fun x hx => (ha x (slitPlane_ne_zero hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hb x (slitPlane_ne_zero hx)).differentiableAt.differentiableWithinAt)
    differentiableOn_one_div (differentiableOn_modBesselG ν) hz
  rw [d1, d3, (ha z hz0).deriv, (hb z hz0).deriv, (hasDerivAt_one_div hz0).deriv,
    (hasDerivAt_modBesselG ν hz0).deriv]
  generalize C z = F
  generalize deriv C z = F1
  generalize modBesselZ A' B' ν z = G
  generalize deriv (modBesselZ A' B' ν) z = G1
  field_simp
  ring


/-- `ϑ𝒵_ν = z𝒵_ν′`. -/
theorem thetaJet_modZ (A B ν : ℂ) :
    ThetaJet slitPlane (modBesselZ A B ν) (fun x => x * deriv (modBesselZ A B ν) x) := fun x hx =>
  ((hasDerivAt_modBesselZ_ode A B ν hx).1).congr_deriv (by field_simp [slitPlane_ne_zero hx])

/-- `ϑ(z𝒵_ν′) = (ν² + z²)𝒵_ν` (10.25.1). -/
theorem thetaJet_modZD (A B ν : ℂ) :
    ThetaJet slitPlane (fun x => x * deriv (modBesselZ A B ν) x)
      (fun x => (ν ^ 2 + x ^ 2) * modBesselZ A B ν x) := fun x hx =>
  ((hasDerivAt_id' x).mul ((hasDerivAt_modBesselZ_ode A B ν hx).2)).congr_deriv
    (by field_simp [slitPlane_ne_zero hx]; ring)

/-- **DLMF 10.13.11 with `z ↦ iz`** (§10.36): `w = 𝒵_ν(z) 𝒴_μ(z)` solves
`(ϑ⁴ − 2(ν² + μ²)ϑ² + (ν² − μ²)²)w − 4z²(ϑ + 1)(ϑ + 2)w = 0`, `ϑ = z d/dz`. -/
theorem dlmf_10_36_13_11 (A B A' B' ν μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    thetaOp^[4] (fun z => modBesselZ A B ν z * modBesselZ A' B' μ z) z -
      2 * (ν ^ 2 + μ ^ 2) * thetaOp^[2] (fun z => modBesselZ A B ν z * modBesselZ A' B' μ z) z +
      (ν ^ 2 - μ ^ 2) ^ 2 * (modBesselZ A B ν z * modBesselZ A' B' μ z) -
      4 * z ^ 2 * (thetaOp (fun x => thetaOp (fun z => modBesselZ A B ν z * modBesselZ A' B' μ z) x +
          2 * (modBesselZ A B ν x * modBesselZ A' B' μ x)) z +
        (thetaOp (fun z => modBesselZ A B ν z * modBesselZ A' B' μ z) z +
          2 * (modBesselZ A B ν z * modBesselZ A' B' μ z))) = 0 := by
  have hU0 : ∀ x ∈ slitPlane, x ≠ 0 := fun x hx => slitPlane_ne_zero hx
  have hU := isOpen_slitPlane
  set a := modBesselZ A B ν
  set c := modBesselZ A' B' μ
  set b := fun x => x * deriv a x
  set d := fun x => x * deriv c x
  have ja : ThetaJet slitPlane a b := thetaJet_modZ A B ν
  have jb : ThetaJet slitPlane b (fun x => (ν ^ 2 + x ^ 2) * a x) := thetaJet_modZD A B ν
  have jc : ThetaJet slitPlane c d := thetaJet_modZ A' B' μ
  have jd : ThetaJet slitPlane d (fun x => (μ ^ 2 + x ^ 2) * c x) := thetaJet_modZD A' B' μ
  have jac := ja.mul hU0 jc
  have jad := ja.mul hU0 jd
  have jbc := jb.mul hU0 jc
  have jbd := jb.mul hU0 jd
  have P := fun α β : ℂ => thetaJet_poly (U := slitPlane) α β 0
  have j2 : ThetaJet slitPlane (fun x => b x * c x + a x * d x)
      (fun x => (ν ^ 2 + μ ^ 2 + 2 * x ^ 2) * (a x * c x) + 2 * (b x * d x)) :=
    (jbc.add jad).of_eq (fun _ => rfl) fun x _ => by ring
  have j3 : ThetaJet slitPlane
      (fun x => (ν ^ 2 + μ ^ 2 + 2 * x ^ 2) * (a x * c x) + 2 * (b x * d x))
      (fun x => 4 * x ^ 2 * (a x * c x) + (3 * ν ^ 2 + μ ^ 2 + 4 * x ^ 2) * (a x * d x) +
        (ν ^ 2 + 3 * μ ^ 2 + 4 * x ^ 2) * (b x * c x)) :=
    (((P (ν ^ 2 + μ ^ 2) 2).mul hU0 jac).add (jbd.const_mul 2)).of_eq (fun x => by ring)
      fun x _ => by ring
  have j4 : ThetaJet slitPlane
      (fun x => 4 * x ^ 2 * (a x * c x) + (3 * ν ^ 2 + μ ^ 2 + 4 * x ^ 2) * (a x * d x) +
        (ν ^ 2 + 3 * μ ^ 2 + 4 * x ^ 2) * (b x * c x))
      (fun x => (8 * x ^ 2 + (μ ^ 2 + x ^ 2) * (3 * ν ^ 2 + μ ^ 2 + 4 * x ^ 2) +
          (ν ^ 2 + x ^ 2) * (ν ^ 2 + 3 * μ ^ 2 + 4 * x ^ 2)) * (a x * c x) +
        12 * x ^ 2 * (a x * d x) + 12 * x ^ 2 * (b x * c x) +
        (4 * ν ^ 2 + 4 * μ ^ 2 + 8 * x ^ 2) * (b x * d x)) :=
    ((((P 0 4).mul hU0 jac).add ((P (3 * ν ^ 2 + μ ^ 2) 4).mul hU0 jad)).add
      ((P (ν ^ 2 + 3 * μ ^ 2) 4).mul hU0 jbc)).of_eq (fun x => by ring) fun x _ => by ring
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
