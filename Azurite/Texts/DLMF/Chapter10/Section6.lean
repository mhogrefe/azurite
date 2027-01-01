/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section5

@[expose] public section

/-!
# DLMF §10.6: Recurrence relations and derivatives

`𝒞_ν = A J_ν + B Y_ν` is `cylinderC A B` (§10.2); `J_ν`, `Y_ν`, `H^{(1)}_ν`, `H^{(2)}_ν` are the
cases `(1, 0)`, `(0, 1)`, `(1, i)`, `(1, −i)`.

* The `J` recurrences come from the series (`besselJ1_eq_sub`, `besselJ1_eq_add`, §10.5); for `Y`
  the value recurrence `Y_{ν−1} + Y_{ν+1} = (2ν/z) Y_ν` is algebra for `ν ∉ ℤ` and holds at the
  integers by continuity in `ν` (`besselY_rec`). With `Y_ν′ = (ν/z) Y_ν − Y_{ν+1}` (§10.5) this
  gives 10.6.1–10.6.3 for every cylinder function on the cut plane.
* 10.6.4, 10.6.5 for `f_ν(z) = z^p 𝒞_ν(λz^q)` (`cylF`, principal powers), at points with `z` and
  `λz^q` in the cut plane.
* 10.6.6 with the operator `f ↦ (1/z) f′` (`zdOp`) iterated; 10.6.7 with `iteratedDeriv`.
* 10.6.8–10.6.10: Goodwin's cross-products `p_ν, q_ν, r_ν, s_ν` (`crossP`, …), for `a`, `b` in the
  cut plane; 10.6.10 is `𝒲(a) 𝒲(b)` with 10.5.2.
-/

open Complex Filter Topology Set Finset
open scoped Real

namespace Azurite.DLMF

/-! ### Value recurrences -/

/-- `J_{ν−1} + J_{ν+1} = (2ν/z) J_ν` for `z ≠ 0`. -/
theorem besselJ_rec (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (ν - 1) z + besselJ (ν + 1) z = 2 * ν / z * besselJ ν z := by
  have h := (besselJ1_eq_sub ν hz).symm.trans (besselJ1_eq_add ν hz)
  linear_combination h

theorem besselY_sub_one_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselY (ν - 1) z = (cos (ν * π) * besselJ (ν - 1) z + besselJ (-ν + 1) z) / sin (ν * π) := by
  have hν' : ∀ n : ℤ, ν - 1 ≠ n := fun n h => hν (n + 1) (by push_cast; rw [← h]; ring)
  rw [dlmf_10_2_3 hν', show (ν - 1) * π = ν * π - π by ring, cos_sub_pi, sin_sub_pi,
    show -(ν - 1) = -ν + 1 by ring]
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  field_simp
  ring

/-- `Y_{ν−1} + Y_{ν+1} = (2ν/z) Y_ν` for `z ≠ 0`. -/
theorem besselY_rec (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselY (ν - 1) z + besselY (ν + 1) z = 2 * ν / z * besselY ν z := by
  have key : ∀ μ : ℂ, (∀ m : ℤ, μ ≠ m) →
      besselY (μ - 1) z + besselY (μ + 1) z - 2 * μ / z * besselY μ z = 0 := by
    intro μ hμ
    have hs : sin (μ * π) ≠ 0 := (sin_mul_pi_ne_zero_iff μ).2 hμ
    rw [besselY_sub_one_of_not_int hμ, besselY_add_one_of_not_int hμ, dlmf_10_2_3 hμ]
    have h1 := besselJ_rec μ hz
    have h2 := besselJ_rec (-μ) hz
    field_simp at h1 h2
    field_simp
    linear_combination cos (μ * π) * h1 + h2
  have hY := dlmf_10_2_3_entire_nu hz
  have hF : Continuous fun μ => besselY (μ - 1) z + besselY (μ + 1) z - 2 * μ / z * besselY μ z :=
    (((hY.comp (differentiable_id.sub_const 1)).add (hY.comp (differentiable_id.add_const 1))).sub
      (((differentiable_id.const_mul 2).div_const z).mul hY)).continuous
  have h0 : besselY (ν - 1) z + besselY (ν + 1) z - 2 * ν / z * besselY ν z = 0 := by
    by_cases hν : ∃ n : ℤ, ν = n
    · obtain ⟨n, rfl⟩ := hν; exact eq_of_eq_off_int hF key n
    · push Not at hν; exact key ν hν
  linear_combination h0

/-- `Y_ν′ = Y_{ν−1} − (ν/z) Y_ν` on the cut plane. -/
theorem besselY_deriv_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselY ν) z = besselY (ν - 1) z - ν / z * besselY ν z := by
  rw [besselY_deriv_rec ν hz]
  linear_combination -(besselY_rec ν (slitPlane_ne_zero hz))

/-! ### Cylinder functions -/

theorem cylinderC_rec (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    cylinderC A B (ν - 1) z + cylinderC A B (ν + 1) z = 2 * ν / z * cylinderC A B ν z := by
  simp only [cylinderC]
  linear_combination A * besselJ_rec ν hz + B * besselY_rec ν hz

theorem hasDerivAt_cylinderC (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (cylinderC A B ν) (ν / z * cylinderC A B ν z - cylinderC A B (ν + 1) z) z := by
  have h := ((hasDerivAt_besselJ ν hz).const_mul A).add ((hasDerivAt_besselY_rec ν hz).const_mul B)
  refine h.congr_deriv ?_
  rw [besselJ1_eq_add ν (slitPlane_ne_zero hz)]
  simp only [cylinderC]; ring

theorem deriv_cylinderC_add (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (cylinderC A B ν) z = ν / z * cylinderC A B ν z - cylinderC A B (ν + 1) z :=
  (hasDerivAt_cylinderC A B ν hz).deriv

theorem deriv_cylinderC_sub (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (cylinderC A B ν) z = cylinderC A B (ν - 1) z - ν / z * cylinderC A B ν z := by
  rw [deriv_cylinderC_add A B ν hz]
  linear_combination -(cylinderC_rec A B ν (slitPlane_ne_zero hz))

/-- **DLMF 10.6.1**: `𝒞_{ν−1} + 𝒞_{ν+1} = (2ν/z) 𝒞_ν` and `𝒞_{ν−1} − 𝒞_{ν+1} = 2 𝒞_ν′`. -/
theorem dlmf_10_6_1 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    cylinderC A B (ν - 1) z + cylinderC A B (ν + 1) z = 2 * ν / z * cylinderC A B ν z ∧
    cylinderC A B (ν - 1) z - cylinderC A B (ν + 1) z = 2 * deriv (cylinderC A B ν) z := by
  refine ⟨cylinderC_rec A B ν (slitPlane_ne_zero hz), ?_⟩
  rw [deriv_cylinderC_add A B ν hz]
  linear_combination cylinderC_rec A B ν (slitPlane_ne_zero hz)

/-- **DLMF 10.6.2**: `𝒞_ν′ = 𝒞_{ν−1} − (ν/z) 𝒞_ν = −𝒞_{ν+1} + (ν/z) 𝒞_ν`. -/
theorem dlmf_10_6_2 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (cylinderC A B ν) z = cylinderC A B (ν - 1) z - ν / z * cylinderC A B ν z ∧
    deriv (cylinderC A B ν) z = -cylinderC A B (ν + 1) z + ν / z * cylinderC A B ν z :=
  ⟨deriv_cylinderC_sub A B ν hz, by rw [deriv_cylinderC_add A B ν hz]; ring⟩

/-- **DLMF 10.6.3**: `J₀′ = −J₁`, `Y₀′ = −Y₁`, `H^{(1)}₀′ = −H^{(1)}₁`, `H^{(2)}₀′ = −H^{(2)}₁`. -/
theorem dlmf_10_6_3 {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ 0) z = -besselJ 1 z ∧ deriv (besselY 0) z = -besselY 1 z ∧
      deriv (hankelH1 0) z = -hankelH1 1 z ∧ deriv (hankelH2 0) z = -hankelH2 1 z := by
  have hJ := besselJ_deriv_add 0 hz
  have hY := besselY_deriv_rec 0 hz
  simp only [zero_div, zero_mul, zero_sub, zero_add] at hJ hY
  refine ⟨hJ, hY, ?_, ?_⟩
  · rw [deriv_hankelH1 0 hz, hJ, hY, hankelH1]; ring
  · rw [deriv_hankelH2 0 hz, hJ, hY, hankelH2]; ring

/-! ### 10.6.4, 10.6.5 -/

/-- `f_ν(z) = z^p 𝒞_ν(λ z^q)`. -/
noncomputable def cylF (A B p q lam ν z : ℂ) : ℂ := z ^ p * cylinderC A B ν (lam * z ^ q)

/-- **DLMF 10.6.4** (first): `f_{ν−1} + f_{ν+1} = (2ν/λ) z^{−q} f_ν` (`λ z^q ≠ 0`). -/
theorem dlmf_10_6_4_rec (A B p q lam ν : ℂ) {z : ℂ} (hw : lam * z ^ q ≠ 0) :
    cylF A B p q lam (ν - 1) z + cylF A B p q lam (ν + 1) z =
      2 * ν / lam * z ^ (-q) * cylF A B p q lam ν z := by
  have hl : lam ≠ 0 := left_ne_zero_of_mul hw
  have hzq : z ^ q ≠ 0 := right_ne_zero_of_mul hw
  have h := cylinderC_rec A B ν hw
  simp only [cylF]
  rw [cpow_neg]
  generalize cylinderC A B (ν - 1) (lam * z ^ q) = X at h ⊢
  generalize cylinderC A B (ν + 1) (lam * z ^ q) = Y at h ⊢
  generalize cylinderC A B ν (lam * z ^ q) = F at h ⊢
  generalize z ^ q = W at h hzq ⊢
  field_simp
  field_simp at h
  linear_combination z ^ p * h

theorem hasDerivAt_cylF (A B p q lam ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ q ∈ slitPlane) :
    HasDerivAt (cylF A B p q lam ν)
      (p * z ^ (p - 1) * cylinderC A B ν (lam * z ^ q) +
        z ^ p * ((ν / (lam * z ^ q) * cylinderC A B ν (lam * z ^ q) -
          cylinderC A B (ν + 1) (lam * z ^ q)) * (lam * (q * z ^ (q - 1))))) z := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ p) (p * z ^ (p - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := p) hz
  have h2 : HasDerivAt (fun z : ℂ => lam * z ^ q) (lam * (q * z ^ (q - 1))) z := by
    have := (hasDerivAt_id z).cpow_const (c := q) hz
    simpa using this.const_mul lam
  have h3 := (hasDerivAt_cylinderC A B ν hw).comp z h2
  exact h1.mul h3

/-- **DLMF 10.6.5**: `z f_ν′ = λ q z^q f_{ν−1} + (p − νq) f_ν = −λ q z^q f_{ν+1} + (p + νq) f_ν`. -/
theorem dlmf_10_6_5 (A B p q lam ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ q ∈ slitPlane) :
    z * deriv (cylF A B p q lam ν) z =
        lam * q * z ^ q * cylF A B p q lam (ν - 1) z + (p - ν * q) * cylF A B p q lam ν z ∧
    z * deriv (cylF A B p q lam ν) z =
        -(lam * q * z ^ q * cylF A B p q lam (ν + 1) z) + (p + ν * q) * cylF A B p q lam ν z := by
  have hz0 := slitPlane_ne_zero hz
  have hw0 := slitPlane_ne_zero hw
  have hzq : z ^ q ≠ 0 := right_ne_zero_of_mul hw0
  have hl : lam ≠ 0 := left_ne_zero_of_mul hw0
  have hr := cylinderC_rec A B ν hw0
  rw [(hasDerivAt_cylF A B p q lam ν hz hw).deriv]
  simp only [cylF]
  rw [cpow_sub _ _ hz0, cpow_sub _ _ hz0, cpow_one]
  generalize cylinderC A B (ν - 1) (lam * z ^ q) = X at hr ⊢
  generalize cylinderC A B (ν + 1) (lam * z ^ q) = Y at hr ⊢
  generalize cylinderC A B ν (lam * z ^ q) = F at hr ⊢
  generalize z ^ q = W at hr hzq ⊢
  generalize z ^ p = P
  constructor
  · field_simp
    field_simp at hr
    linear_combination (-(P * q)) * hr
  · field_simp
    ring

/-- **DLMF 10.6.4** (second): `(p + νq) f_{ν−1} + (p − νq) f_{ν+1} = (2ν/λ) z^{1−q} f_ν′`. -/
theorem dlmf_10_6_4_deriv (A B p q lam ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : lam * z ^ q ∈ slitPlane) :
    (p + ν * q) * cylF A B p q lam (ν - 1) z + (p - ν * q) * cylF A B p q lam (ν + 1) z =
      2 * ν / lam * z ^ (1 - q) * deriv (cylF A B p q lam ν) z := by
  have hz0 := slitPlane_ne_zero hz
  have hw0 := slitPlane_ne_zero hw
  have hzq : z ^ q ≠ 0 := right_ne_zero_of_mul hw0
  have hl : lam ≠ 0 := left_ne_zero_of_mul hw0
  have h4 := dlmf_10_6_4_rec A B p q lam ν hw0
  have h5 := (dlmf_10_6_5 A B p q lam ν hz hw).1
  rw [cpow_sub _ _ hz0, cpow_one]
  rw [cpow_neg] at h4
  generalize deriv (cylF A B p q lam ν) z = D at h5 ⊢
  generalize cylF A B p q lam (ν - 1) z = X at h4 h5 ⊢
  generalize cylF A B p q lam (ν + 1) z = Y at h4 h5 ⊢
  generalize cylF A B p q lam ν z = F at h4 h5 ⊢
  generalize z ^ q = W at h4 h5 hzq ⊢
  field_simp
  field_simp at h4
  linear_combination (-(2 * ν)) * h5 + (p - ν * q) * h4

/-! ### 10.6.6, 10.6.7 -/

/-- The operator `f ↦ (1/z) f′`. -/
noncomputable def zdOp (f : ℂ → ℂ) : ℂ → ℂ := fun z => 1 / z * deriv f z

theorem iterate_zdOp_of_eq {g h : ℕ → ℂ → ℂ} (h0 : ∀ z ∈ slitPlane, g 0 z = h 0 z)
    (hd : ∀ k, ∀ z ∈ slitPlane, HasDerivAt (h k) (z * h (k + 1) z) z)
    (hg : ∀ k, g (k + 1) = zdOp (g k)) : ∀ k, ∀ z ∈ slitPlane, g k z = h k z := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro z hz
    have he : g k =ᶠ[𝓝 z] h k := Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) ih
    rw [hg, zdOp, he.deriv_eq, (hd k z hz).deriv]
    field_simp [slitPlane_ne_zero hz]

/-- **DLMF 10.6.6** (first): `((1/z) d/dz)^k (z^ν 𝒞_ν(z)) = z^{ν−k} 𝒞_{ν−k}(z)`. -/
theorem dlmf_10_6_6_pos (A B ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    zdOp^[k] (fun z => z ^ ν * cylinderC A B ν z) z = z ^ (ν - k) * cylinderC A B (ν - k) z := by
  refine iterate_zdOp_of_eq (g := fun k => zdOp^[k] (fun z => z ^ ν * cylinderC A B ν z))
    (h := fun k z => z ^ (ν - k) * cylinderC A B (ν - k) z) (fun z _ => by simp) ?_
    (fun k => Function.iterate_succ_apply' _ _ _) k z hz
  intro k z hz
  have hz0 := slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun z : ℂ => z ^ (ν - k)) ((ν - k) * z ^ (ν - k - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := ν - k) hz
  refine (h1.mul (hasDerivAt_cylinderC A B (ν - k) hz)).congr_deriv ?_
  have hr := cylinderC_rec A B (ν - k) hz0
  rw [show (ν - k - 1 : ℂ) = ν - ((k + 1 : ℕ) : ℂ) by push_cast; ring] at hr ⊢
  rw [show (ν - k + 1 : ℂ) = ν - ((k + 1 : ℕ) : ℂ) + 2 by push_cast; ring] at hr ⊢
  rw [show (ν - ((k + 1 : ℕ) : ℂ)) = (ν - k) - 1 by push_cast; ring, cpow_sub _ _ hz0, cpow_one]
  rw [show (ν - ((k + 1 : ℕ) : ℂ)) = (ν - k) - 1 by push_cast; ring] at hr
  rw [show (ν - k - 1 + 2 : ℂ) = ν - k + 1 by ring] at hr ⊢
  generalize z ^ (ν - k) = P
  field_simp
  field_simp at hr
  linear_combination (-P) * hr

/-- **DLMF 10.6.6** (second): `((1/z) d/dz)^k (z^{−ν} 𝒞_ν(z)) = (−1)^k z^{−ν−k} 𝒞_{ν+k}(z)`. -/
theorem dlmf_10_6_6_neg (A B ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    zdOp^[k] (fun z => z ^ (-ν) * cylinderC A B ν z) z =
      (-1) ^ k * z ^ (-ν - k) * cylinderC A B (ν + k) z := by
  refine iterate_zdOp_of_eq (g := fun k => zdOp^[k] (fun z => z ^ (-ν) * cylinderC A B ν z))
    (h := fun k z => (-1) ^ k * z ^ (-ν - k) * cylinderC A B (ν + k) z) (fun z _ => by simp) ?_
    (fun k => Function.iterate_succ_apply' _ _ _) k z hz
  intro k z hz
  have hz0 := slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun z : ℂ => z ^ (-ν - k)) ((-ν - k) * z ^ (-ν - k - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := -ν - k) hz
  refine ((h1.const_mul ((-1 : ℂ) ^ k)).mul (hasDerivAt_cylinderC A B (ν + k) hz)).congr_deriv ?_
  push_cast
  rw [show -ν - ((k : ℂ) + 1) = (-ν - k) - 1 by ring, cpow_sub _ _ hz0, cpow_one,
    show ν + ((k : ℂ) + 1) = ν + k + 1 by ring]
  generalize z ^ (-ν - k) = P
  field_simp
  ring

/-- `∑_{n ≤ k} (−1)ⁿ C(k,n) (βₙ − βₙ₊₁) = ∑_{n ≤ k+1} (−1)ⁿ C(k+1,n) βₙ`. -/
theorem alt_choose_diff (β : ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose n : ℂ) * (β n - β (n + 1)) =
      ∑ n ∈ range (k + 2), (-1 : ℂ) ^ n * ((k + 1).choose n : ℂ) * β n := by
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, pow_succ, Nat.choose_zero_right, pow_zero,
    Nat.cast_one]
  have e1 : ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (-1) * ((k.choose n : ℂ) + (k.choose (n + 1) : ℂ)) *
      β (n + 1) = -(∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose n : ℂ) * β (n + 1)) -
        ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose (n + 1) : ℂ) * β (n + 1) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have e2 : ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose (n + 1) : ℂ) * β (n + 1) =
      -(∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose n : ℂ) * β n) + β 0 := by
    have := Finset.sum_range_succ' (fun n => (-1 : ℂ) ^ n * (k.choose n : ℂ) * β n) (k + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero] at this
    simp only [pow_succ, Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul] at this
    have h2 : ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose (n + 1) : ℂ) * β (n + 1) =
        -∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (-1) * (k.choose (n + 1) : ℂ) * β (n + 1) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [h2]; linear_combination this
  rw [e1, e2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **DLMF 10.6.7**: `𝒞_ν^{(k)}(z) = 2^{−k} ∑_{n=0}^{k} (−1)ⁿ C(k,n) 𝒞_{ν−k+2n}(z)`. -/
theorem dlmf_10_6_7 (A B ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv k (cylinderC A B ν) z = 1 / 2 ^ k *
      ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose n : ℂ) * cylinderC A B (ν - k + 2 * n) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have he : iteratedDeriv k (cylinderC A B ν) =ᶠ[𝓝 z] fun w => 1 / 2 ^ k *
        ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose n : ℂ) *
          cylinderC A B (ν - k + 2 * n) w :=
      Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw => ih hw
    rw [iteratedDeriv_succ, he.deriv_eq]
    have hd : HasDerivAt (fun w => 1 / 2 ^ k * ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n *
          (k.choose n : ℂ) * cylinderC A B (ν - k + 2 * n) w)
        (1 / 2 ^ k * ∑ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose n : ℂ) *
          ((cylinderC A B (ν - k + 2 * n - 1) z - cylinderC A B (ν - k + 2 * n + 1) z) / 2)) z := by
      refine (HasDerivAt.fun_sum fun n _ =>
          ((hasDerivAt_cylinderC A B _ hz).const_mul _)).const_mul _
        |>.congr_deriv ?_
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      linear_combination (-1 / 2 : ℂ) * cylinderC_rec A B (ν - k + 2 * n) (slitPlane_ne_zero hz)
    rw [hd.deriv]
    have hs := alt_choose_diff (fun n => cylinderC A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * n) z) k
    have e1 : ∀ n : ℕ, cylinderC A B (ν - k + 2 * n - 1) z =
        cylinderC A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * n) z := fun n => by
      congr 1; push_cast; ring
    have e2 : ∀ n : ℕ, cylinderC A B (ν - k + 2 * n + 1) z =
        cylinderC A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * ((n + 1 : ℕ) : ℂ)) z := fun n => by
      congr 1; push_cast; ring
    simp only [e1, e2]
    rw [show (2 : ℂ) ^ (k + 1) = 2 ^ k * 2 by ring]
    have hrw : ∀ n ∈ range (k + 1), (-1 : ℂ) ^ n * (k.choose n : ℂ) *
        ((cylinderC A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * n) z -
          cylinderC A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * ((n + 1 : ℕ) : ℂ)) z) / 2) =
        (-1 : ℂ) ^ n * (k.choose n : ℂ) * (cylinderC A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * n) z -
          cylinderC A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * ((n + 1 : ℕ) : ℂ)) z) / 2 :=
      fun n _ => by ring
    rw [Finset.sum_congr rfl hrw, ← Finset.sum_div, hs]
    field_simp

/-! ### 10.6.8–10.6.10: cross-products -/

/-- `p_ν = J_ν(a) Y_ν(b) − J_ν(b) Y_ν(a)`. -/
noncomputable def crossP (a b ν : ℂ) : ℂ := besselJ ν a * besselY ν b - besselJ ν b * besselY ν a

/-- `q_ν = J_ν(a) Y_ν′(b) − J_ν′(b) Y_ν(a)`. -/
noncomputable def crossQ (a b ν : ℂ) : ℂ :=
  besselJ ν a * deriv (besselY ν) b - deriv (besselJ ν) b * besselY ν a

/-- `r_ν = J_ν′(a) Y_ν(b) − J_ν(b) Y_ν′(a)`. -/
noncomputable def crossR (a b ν : ℂ) : ℂ :=
  deriv (besselJ ν) a * besselY ν b - besselJ ν b * deriv (besselY ν) a

/-- `s_ν = J_ν′(a) Y_ν′(b) − J_ν′(b) Y_ν′(a)`. -/
noncomputable def crossS (a b ν : ℂ) : ℂ :=
  deriv (besselJ ν) a * deriv (besselY ν) b - deriv (besselJ ν) b * deriv (besselY ν) a

/-- The rewriting rules at a point `x` of the cut plane: everything in terms of `𝒞_ν(x)`,
`𝒞_{ν+1}(x)`. -/
theorem bessel_rules (ν : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    deriv (besselJ ν) x = ν / x * besselJ ν x - besselJ (ν + 1) x ∧
    deriv (besselY ν) x = ν / x * besselY ν x - besselY (ν + 1) x ∧
    besselJ (ν - 1) x = 2 * ν / x * besselJ ν x - besselJ (ν + 1) x ∧
    besselY (ν - 1) x = 2 * ν / x * besselY ν x - besselY (ν + 1) x ∧
    deriv (besselJ (ν + 1)) x = besselJ ν x - (ν + 1) / x * besselJ (ν + 1) x ∧
    deriv (besselY (ν + 1)) x = besselY ν x - (ν + 1) / x * besselY (ν + 1) x := by
  have hx0 := slitPlane_ne_zero hx
  refine ⟨besselJ_deriv_add ν hx, besselY_deriv_rec ν hx, ?_, ?_, ?_, ?_⟩
  · linear_combination besselJ_rec ν hx0
  · linear_combination besselY_rec ν hx0
  · rw [besselJ_deriv_sub (ν + 1) hx, add_sub_cancel_right]
  · rw [besselY_deriv_sub (ν + 1) hx, add_sub_cancel_right]

/-- **DLMF 10.6.9** (four identities), for `a`, `b` in the cut plane. -/
theorem dlmf_10_6_9 (ν : ℂ) {a b : ℂ} (ha : a ∈ slitPlane) (hb : b ∈ slitPlane) :
    crossP a b (ν + 1) - crossP a b (ν - 1) =
        -(2 * ν / a) * crossQ a b ν - 2 * ν / b * crossR a b ν ∧
    crossQ a b (ν + 1) + crossR a b ν = ν / a * crossP a b ν - (ν + 1) / b * crossP a b (ν + 1) ∧
    crossR a b (ν + 1) + crossQ a b ν = ν / b * crossP a b ν - (ν + 1) / a * crossP a b (ν + 1) ∧
    crossS a b ν = 1 / 2 * crossP a b (ν + 1) + 1 / 2 * crossP a b (ν - 1) -
      ν ^ 2 / (a * b) * crossP a b ν := by
  have ha0 := slitPlane_ne_zero ha
  have hb0 := slitPlane_ne_zero hb
  obtain ⟨aJ, aY, aJm, aYm, aJ1, aY1⟩ := bessel_rules ν ha
  obtain ⟨bJ, bY, bJm, bYm, bJ1, bY1⟩ := bessel_rules ν hb
  simp only [crossP, crossQ, crossR, crossS, aJ, aY, aJm, aYm, aJ1, aY1, bJ, bY, bJm, bYm, bJ1, bY1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **DLMF 10.6.10**: `p_ν s_ν − q_ν r_ν = 4/(π² a b)`. -/
theorem dlmf_10_6_10 (ν : ℂ) {a b : ℂ} (ha : a ∈ slitPlane) (hb : b ∈ slitPlane) :
    crossP a b ν * crossS a b ν - crossQ a b ν * crossR a b ν = 4 / (π ^ 2 * a * b) := by
  have wa := (dlmf_10_5_2 ν ha).2
  have wb := (dlmf_10_5_2 ν hb).2
  rw [wronskian] at wa wb
  have e : crossP a b ν * crossS a b ν - crossQ a b ν * crossR a b ν =
      (besselJ ν a * deriv (besselY ν) a - besselY ν a * deriv (besselJ ν) a) *
        (besselJ ν b * deriv (besselY ν) b - besselY ν b * deriv (besselJ ν) b) := by
    simp only [crossP, crossQ, crossR, crossS]; ring
  rw [e, wa, wb]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

end Azurite.DLMF
