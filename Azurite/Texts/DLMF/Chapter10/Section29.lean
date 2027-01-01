/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section28

@[expose] public section

/-!
# DLMF §10.29: Recurrence relations and derivatives (modified Bessel functions)

`𝒵_ν = A I_ν + B e^{νπi} K_ν` is `modBesselZ A B` (§10.25(ii)); `I_ν` and `e^{νπi}K_ν` are the cases
`(1, 0)` and `(0, 1)`.

* The value recurrence (10.29.1, first) holds for every `z ≠ 0`, principal values: `besselI_rec`,
  `besselK_rec` (from 10.6.1 by 10.27.6 and 10.27.8), `dlmf_10_29_1`.
* The derivative formulas 10.29.1 (second), 10.29.2, 10.29.3 are on the cut plane.
* 10.29.4 with the operator `f ↦ (1/z) f′` (`zdOp`, §10.6) iterated; 10.29.5 with `iteratedDeriv`.
-/

open Complex Filter Topology Set Finset
open scoped Real

namespace Azurite.DLMF

/-! ### (i) Recurrence relations -/

theorem cexp_half_pred (ν : ℂ) : cexp ((ν - 1) * π * I / 2) = -I * cexp (ν * π * I / 2) ∧
    cexp (-((ν - 1) * π * I / 2)) = I * cexp (-(ν * π * I / 2)) := by
  obtain ⟨h1, h2⟩ := cexp_half_succ (ν - 1)
  rw [sub_add_cancel] at h1 h2
  constructor
  · rw [h1]; linear_combination cexp ((ν - 1) * π * I / 2) * I_sq
  · rw [h2]; linear_combination cexp (-((ν - 1) * π * I / 2)) * I_sq

/-- `I_{ν−1} − I_{ν+1} = (2ν/z) I_ν`, `z ≠ 0`. -/
theorem besselI_rec (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI (ν - 1) z - besselI (ν + 1) z = 2 * ν / z * besselI ν z := by
  have hI := I_ne_zero
  obtain ⟨e1, e2⟩ := cexp_half_succ ν
  obtain ⟨p1, p2⟩ := cexp_half_pred ν
  rcases le_or_gt (arg z) (π / 2) with h | h
  · have hr := besselJ_rec ν (mul_ne_zero I_ne_zero hz)
    have h1 : 2 * ν / z = I * (2 * ν / (I * z)) := by field_simp
    rw [(dlmf_10_27_6 ν hz).1 h, (dlmf_10_27_6 (ν - 1) hz).1 h, (dlmf_10_27_6 (ν + 1) hz).1 h,
      e2, p2, h1]
    linear_combination (I * cexp (-(ν * π * I / 2))) * hr
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have hr := besselJ_rec ν (neg_I_mul_ne hz)
    have h1 : 2 * ν / z = -I * (2 * ν / (-I * z)) := by field_simp
    rw [(dlmf_10_27_6 ν hz).2 h', (dlmf_10_27_6 (ν - 1) hz).2 h', (dlmf_10_27_6 (ν + 1) hz).2 h',
      e1, p1, h1]
    linear_combination (-I * cexp (ν * π * I / 2)) * hr

/-- `K_{ν−1} − K_{ν+1} = −(2ν/z) K_ν`, `z ≠ 0`. -/
theorem besselK_rec (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselK (ν - 1) z - besselK (ν + 1) z = -(2 * ν / z * besselK ν z) := by
  have hI := I_ne_zero
  obtain ⟨e1, e2⟩ := cexp_half_succ ν
  obtain ⟨p1, p2⟩ := cexp_half_pred ν
  rcases le_or_gt (arg z) (π / 2) with h | h
  · have hJ := besselJ_rec ν (mul_ne_zero I_ne_zero hz)
    have hY := besselY_rec ν (mul_ne_zero I_ne_zero hz)
    have h1 : 2 * ν / z = I * (2 * ν / (I * z)) := by field_simp
    rw [(dlmf_10_27_8 ν hz).1 h, (dlmf_10_27_8 (ν - 1) hz).1 h, (dlmf_10_27_8 (ν + 1) hz).1 h,
      e1, p1, h1, hankelH1, hankelH1, hankelH1]
    linear_combination (-(π * I / 2) * I * cexp (ν * π * I / 2)) * (hJ + I * hY)
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have hJ := besselJ_rec ν (neg_I_mul_ne hz)
    have hY := besselY_rec ν (neg_I_mul_ne hz)
    have h1 : 2 * ν / z = -I * (2 * ν / (-I * z)) := by field_simp
    rw [(dlmf_10_27_8 ν hz).2 h', (dlmf_10_27_8 (ν - 1) hz).2 h', (dlmf_10_27_8 (ν + 1) hz).2 h',
      e2, p2, h1, hankelH2, hankelH2, hankelH2]
    linear_combination (-(π * I / 2) * I * cexp (-(ν * π * I / 2))) * (hJ - I * hY)

/-- `K_ν′ = −K_{ν−1} − (ν/z)K_ν`. -/
theorem besselK_deriv_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselK ν) z = -besselK (ν - 1) z - ν / z * besselK ν z := by
  linear_combination besselK_deriv_add ν hz + besselK_rec ν (slitPlane_ne_zero hz)

theorem cexp_succ_pi (ν : ℂ) : cexp ((ν + 1) * π * I) = -cexp (ν * π * I) ∧
    cexp ((ν - 1) * π * I) = -cexp (ν * π * I) := by
  constructor
  · rw [show (ν + 1) * π * I = ν * π * I + π * I by ring, Complex.exp_add, exp_pi_mul_I]; ring
  · rw [show (ν - 1) * π * I = ν * π * I - π * I by ring, Complex.exp_sub, exp_pi_mul_I]; ring

/-- **DLMF 10.29.1** (first): `𝒵_{ν−1} − 𝒵_{ν+1} = (2ν/z) 𝒵_ν`, `z ≠ 0`. -/
theorem dlmf_10_29_1 (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    modBesselZ A B (ν - 1) z - modBesselZ A B (ν + 1) z = 2 * ν / z * modBesselZ A B ν z := by
  simp only [modBesselZ]
  rw [(cexp_succ_pi ν).1, (cexp_succ_pi ν).2]
  linear_combination A * besselI_rec ν hz - B * cexp (ν * π * I) * besselK_rec ν hz

theorem hasDerivAt_modBesselZ (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (modBesselZ A B ν) (modBesselZ A B (ν + 1) z + ν / z * modBesselZ A B ν z) z := by
  have h1 := (besselI_analytic ν z hz).differentiableAt.hasDerivAt
  have h2 := (besselK_analytic ν z hz).differentiableAt.hasDerivAt
  rw [besselI_deriv_add ν hz] at h1
  rw [besselK_deriv_add ν hz] at h2
  refine ((h1.const_mul A).add ((h2.const_mul (cexp (ν * π * I))).const_mul B)).congr_deriv ?_
  simp only [modBesselZ]
  rw [(cexp_succ_pi ν).1]
  ring

/-- **DLMF 10.29.2**: `𝒵_ν′ = 𝒵_{ν−1} − (ν/z) 𝒵_ν = 𝒵_{ν+1} + (ν/z) 𝒵_ν`. -/
theorem dlmf_10_29_2 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (modBesselZ A B ν) z = modBesselZ A B (ν - 1) z - ν / z * modBesselZ A B ν z ∧
    deriv (modBesselZ A B ν) z = modBesselZ A B (ν + 1) z + ν / z * modBesselZ A B ν z := by
  have h := (hasDerivAt_modBesselZ A B ν hz).deriv
  exact ⟨by linear_combination h - dlmf_10_29_1 A B ν (slitPlane_ne_zero hz), h⟩

/-- **DLMF 10.29.1** (second): `𝒵_{ν−1} + 𝒵_{ν+1} = 2𝒵_ν′`. -/
theorem dlmf_10_29_1_deriv (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    modBesselZ A B (ν - 1) z + modBesselZ A B (ν + 1) z = 2 * deriv (modBesselZ A B ν) z := by
  obtain ⟨h1, h2⟩ := dlmf_10_29_2 A B ν hz
  linear_combination -h1 - h2

/-- **DLMF 10.29.3**: `I_0′ = I_1`, `K_0′ = −K_1`. -/
theorem dlmf_10_29_3 {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI 0) z = besselI 1 z ∧ deriv (besselK 0) z = -besselK 1 z := by
  constructor
  · simpa using besselI_deriv_add 0 hz
  · simpa using besselK_deriv_add 0 hz

/-! ### (ii) Derivatives -/

/-- **DLMF 10.29.4** (first): `((1/z) d/dz)^k (z^ν 𝒵_ν(z)) = z^{ν−k} 𝒵_{ν−k}(z)`. -/
theorem dlmf_10_29_4_pos (A B ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    zdOp^[k] (fun z => z ^ ν * modBesselZ A B ν z) z = z ^ (ν - k) * modBesselZ A B (ν - k) z := by
  refine iterate_zdOp_of_eq (g := fun k => zdOp^[k] (fun z => z ^ ν * modBesselZ A B ν z))
    (h := fun k z => z ^ (ν - k) * modBesselZ A B (ν - k) z) (fun z _ => by simp) ?_
    (fun k => Function.iterate_succ_apply' _ _ _) k z hz
  intro k z hz
  have hz0 := slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun z : ℂ => z ^ (ν - k)) ((ν - k) * z ^ (ν - k - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := ν - k) hz
  have h2 := hasDerivAt_modBesselZ A B (ν - k) hz
  rw [← h2.deriv, (dlmf_10_29_2 A B (ν - k) hz).1] at h2
  refine (h1.mul h2).congr_deriv ?_
  rw [show (ν - ((k + 1 : ℕ) : ℂ)) = (ν - k) - 1 by push_cast; ring, cpow_sub _ _ hz0, cpow_one]
  generalize z ^ (ν - k) = P
  field_simp
  ring

/-- **DLMF 10.29.4** (second): `((1/z) d/dz)^k (z^{−ν} 𝒵_ν(z)) = z^{−ν−k} 𝒵_{ν+k}(z)`. -/
theorem dlmf_10_29_4_neg (A B ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    zdOp^[k] (fun z => z ^ (-ν) * modBesselZ A B ν z) z =
      z ^ (-ν - k) * modBesselZ A B (ν + k) z := by
  refine iterate_zdOp_of_eq (g := fun k => zdOp^[k] (fun z => z ^ (-ν) * modBesselZ A B ν z))
    (h := fun k z => z ^ (-ν - k) * modBesselZ A B (ν + k) z) (fun z _ => by simp) ?_
    (fun k => Function.iterate_succ_apply' _ _ _) k z hz
  intro k z hz
  have hz0 := slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun z : ℂ => z ^ (-ν - k)) ((-ν - k) * z ^ (-ν - k - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := -ν - k) hz
  refine (h1.mul (hasDerivAt_modBesselZ A B (ν + k) hz)).congr_deriv ?_
  push_cast
  rw [show -ν - ((k : ℂ) + 1) = (-ν - k) - 1 by ring, cpow_sub _ _ hz0, cpow_one,
    show ν + ((k : ℂ) + 1) = ν + k + 1 by ring]
  generalize z ^ (-ν - k) = P
  field_simp
  ring

/-- `∑_{n ≤ k} C(k,n) (βₙ + βₙ₊₁) = ∑_{n ≤ k+1} C(k+1,n) βₙ`. -/
theorem choose_add_sum (β : ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ range (k + 1), (k.choose n : ℂ) * (β n + β (n + 1)) =
      ∑ n ∈ range (k + 2), ((k + 1).choose n : ℂ) * β n := by
  have hs : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
  have h := alt_choose_diff (fun n => (-1) ^ n * β n) k
  refine (Finset.sum_congr rfl fun n _ => ?_).trans (h.trans (Finset.sum_congr rfl fun n _ => ?_))
  · rw [pow_succ]; linear_combination (-((k.choose n : ℂ) * (β n + β (n + 1)))) * hs n
  · linear_combination (((k + 1).choose n : ℂ) * β n) * hs n

/-- **DLMF 10.29.5**: `𝒵_ν^{(k)}(z) = 2^{−k} ∑_{n=0}^{k} C(k,n) 𝒵_{ν−k+2n}(z)`. -/
theorem dlmf_10_29_5 (A B ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv k (modBesselZ A B ν) z = 1 / 2 ^ k *
      ∑ n ∈ range (k + 1), (k.choose n : ℂ) * modBesselZ A B (ν - k + 2 * n) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have he : iteratedDeriv k (modBesselZ A B ν) =ᶠ[𝓝 z] fun w => 1 / 2 ^ k *
        ∑ n ∈ range (k + 1), (k.choose n : ℂ) * modBesselZ A B (ν - k + 2 * n) w :=
      Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw => ih hw
    set β : ℕ → ℂ := fun n => modBesselZ A B (ν - ((k + 1 : ℕ) : ℂ) + 2 * n) z with hβ
    have hd : HasDerivAt (fun w => 1 / 2 ^ k * ∑ n ∈ range (k + 1),
          (k.choose n : ℂ) * modBesselZ A B (ν - k + 2 * n) w)
        (1 / 2 ^ k * ∑ n ∈ range (k + 1), (k.choose n : ℂ) * (β n + β (n + 1)) / 2) z := by
      refine (HasDerivAt.fun_sum fun n _ =>
          ((hasDerivAt_modBesselZ A B _ hz).const_mul _)).const_mul _ |>.congr_deriv ?_
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have e1 : β n = modBesselZ A B (ν - k + 2 * n - 1) z := by
        simp only [hβ]; congr 1; push_cast; ring
      have e2 : β (n + 1) = modBesselZ A B (ν - k + 2 * n + 1) z := by
        simp only [hβ]; congr 1; push_cast; ring
      rw [e1, e2]
      linear_combination (-(k.choose n : ℂ) / 2) *
        dlmf_10_29_1 A B (ν - k + 2 * n) (slitPlane_ne_zero hz)
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, ← Finset.sum_div, choose_add_sum, pow_succ]
    field_simp
    rfl

end Azurite.DLMF
