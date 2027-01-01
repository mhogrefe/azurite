/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section6

@[expose] public section

/-!
# DLMF §10.22(i): indefinite integrals

The indefinite integrals 10.22.1, 10.22.3–10.22.7 of the cylinder functions
`𝒞_ν = AJ_ν + BY_ν` (`cylinderC A B ν`, which includes `J_ν`, `Y_ν`, `H^{(1)}_ν`, `H^{(2)}_ν`),
stated as antiderivatives (`HasDerivAt`) on the cut plane; `𝒟_μ` is a second cylinder function
`cylinderC A' B' μ`. All follow from 10.6.2. (10.22.2, with the Struve function, is in
`Section22Struve`.)
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `𝒞_ν′ = 𝒞_{ν−1} − (ν/z)𝒞_ν`, as a derivative. -/
theorem hasDerivAt_cylinderC_sub (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (cylinderC A B ν) (cylinderC A B (ν - 1) z - ν / z * cylinderC A B ν z) z :=
  (hasDerivAt_cylinderC A B ν hz).congr_deriv (by
    linear_combination -(cylinderC_rec A B ν (slitPlane_ne_zero hz)))

/-- `d/dz 𝒞_μ(az) = a((μ/(az))𝒞_μ(az) − 𝒞_{μ+1}(az))`. -/
theorem hasDerivAt_cylinderC_mul (A B μ a : ℂ) {z : ℂ} (h : a * z ∈ slitPlane) :
    HasDerivAt (fun z => cylinderC A B μ (a * z))
      (a * (μ / (a * z) * cylinderC A B μ (a * z) - cylinderC A B (μ + 1) (a * z))) z := by
  have := (hasDerivAt_cylinderC A B μ h).comp z ((hasDerivAt_id z).const_mul a)
  exact this.congr_deriv (by simp; ring)

/-- `d/dz 𝒞_μ(az) = a(𝒞_{μ−1}(az) − (μ/(az))𝒞_μ(az))`. -/
theorem hasDerivAt_cylinderC_mul_sub (A B μ a : ℂ) {z : ℂ} (h : a * z ∈ slitPlane) :
    HasDerivAt (fun z => cylinderC A B μ (a * z))
      (a * (cylinderC A B (μ - 1) (a * z) - μ / (a * z) * cylinderC A B μ (a * z))) z := by
  have := (hasDerivAt_cylinderC_sub A B μ h).comp z ((hasDerivAt_id z).const_mul a)
  exact this.congr_deriv (by simp; ring)

theorem hasDerivAt_cpow_id (c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => z ^ c) (c * z ^ (c - 1)) z :=
  ((hasDerivAt_id z).cpow_const hz).congr_deriv (by simp)

theorem cpow_sub_one_eq_div {z : ℂ} (hz : z ≠ 0) (c : ℂ) : z ^ (c - 1) = z ^ c / z := by
  rw [cpow_sub _ _ hz, cpow_one]

theorem cpow_add_one_eq {z : ℂ} (hz : z ≠ 0) (c : ℂ) : z ^ (c + 1) = z ^ c * z := by
  rw [cpow_add _ _ hz, cpow_one]

/-- **DLMF 10.22.1**: `∫ z^{ν+1}𝒞_ν(z)dz = z^{ν+1}𝒞_{ν+1}(z)` and
`∫ z^{−ν+1}𝒞_ν(z)dz = −z^{−ν+1}𝒞_{ν−1}(z)`. -/
theorem dlmf_10_22_1 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => z ^ (ν + 1) * cylinderC A B (ν + 1) z)
      (z ^ (ν + 1) * cylinderC A B ν z) z ∧
    HasDerivAt (fun z => -(z ^ (-ν + 1) * cylinderC A B (ν - 1) z))
      (z ^ (-ν + 1) * cylinderC A B ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  constructor
  · have h := (hasDerivAt_cpow_id (ν + 1) hz).mul (hasDerivAt_cylinderC_sub A B (ν + 1) hz)
    refine h.congr_deriv ?_
    simp only [add_sub_cancel_right]
    rw [cpow_add_one_eq hz0]
    field_simp
    ring
  · have h := ((hasDerivAt_cpow_id (-ν + 1) hz).mul (hasDerivAt_cylinderC A B (ν - 1) hz)).neg
    refine h.congr_deriv ?_
    simp only [add_sub_cancel_right, sub_add_cancel]
    rw [cpow_add_one_eq hz0]
    field_simp
    ring

/-- **DLMF 10.22.3**: `∫ e^{iz}z^ν𝒞_ν dz = e^{iz}z^{ν+1}(𝒞_ν − i𝒞_{ν+1})/(2ν+1)` (`ν ≠ −½`) and
`∫ e^{iz}z^{−ν}𝒞_ν dz = e^{iz}z^{−ν+1}(𝒞_ν + i𝒞_{ν−1})/(1−2ν)` (`ν ≠ ½`). -/
theorem dlmf_10_22_3 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (2 * ν + 1 ≠ 0 → HasDerivAt
      (fun z => exp (I * z) * z ^ (ν + 1) / (2 * ν + 1) *
        (cylinderC A B ν z - I * cylinderC A B (ν + 1) z))
      (exp (I * z) * z ^ ν * cylinderC A B ν z) z) ∧
    (1 - 2 * ν ≠ 0 → HasDerivAt
      (fun z => exp (I * z) * z ^ (-ν + 1) / (1 - 2 * ν) *
        (cylinderC A B ν z + I * cylinderC A B (ν - 1) z))
      (exp (I * z) * z ^ (-ν) * cylinderC A B ν z) z) := by
  have hz0 := slitPlane_ne_zero hz
  have hE : HasDerivAt (fun z => exp (I * z)) (I * exp (I * z)) z := by
    have := ((hasDerivAt_id z).const_mul I).cexp
    exact this.congr_deriv (by simp; ring)
  constructor
  · intro h2
    have h := ((hE.mul (hasDerivAt_cpow_id (ν + 1) hz)).div_const (2 * ν + 1)).mul
      ((hasDerivAt_cylinderC A B ν hz).sub
        ((hasDerivAt_cylinderC_sub A B (ν + 1) hz).const_mul I))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, add_sub_cancel_right]
    rw [cpow_add_one_eq hz0]
    have h2' : ν * 2 + 1 ≠ 0 := fun h => h2 (by linear_combination h)
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  · intro h2
    have h := ((hE.mul (hasDerivAt_cpow_id (-ν + 1) hz)).div_const (1 - 2 * ν)).mul
      ((hasDerivAt_cylinderC_sub A B ν hz).add
        ((hasDerivAt_cylinderC A B (ν - 1) hz).const_mul I))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, add_sub_cancel_right, sub_add_cancel]
    rw [cpow_add_one_eq hz0]
    have h2' : 1 - ν * 2 ≠ 0 := fun h => h2 (by linear_combination h)
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- **DLMF 10.22.4**: `∫ z𝒞_μ(az)𝒟_μ(bz)dz = z(a𝒞_{μ+1}(az)𝒟_μ(bz) − b𝒞_μ(az)𝒟_{μ+1}(bz))/(a²−b²)`
(`a² ≠ b²`). -/
theorem dlmf_10_22_4 (A B A' B' μ a b : ℂ) {z : ℂ} (hab : a ^ 2 - b ^ 2 ≠ 0)
    (ha : a * z ∈ slitPlane) (hb : b * z ∈ slitPlane) :
    HasDerivAt (fun z => z * (a * cylinderC A B (μ + 1) (a * z) * cylinderC A' B' μ (b * z) -
        b * cylinderC A B μ (a * z) * cylinderC A' B' (μ + 1) (b * z)) / (a ^ 2 - b ^ 2))
      (z * cylinderC A B μ (a * z) * cylinderC A' B' μ (b * z)) z := by
  have hu := slitPlane_ne_zero ha
  have hv := slitPlane_ne_zero hb
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hu
  have hb0 : b ≠ 0 := left_ne_zero_of_mul hv
  have hz0 : z ≠ 0 := right_ne_zero_of_mul hu
  have h := ((hasDerivAt_id z).mul
    ((((hasDerivAt_cylinderC_mul_sub A B (μ + 1) a ha).const_mul a).mul
        (hasDerivAt_cylinderC_mul A' B' μ b hb)).sub
      (((hasDerivAt_cylinderC_mul A B μ a ha).const_mul b).mul
        (hasDerivAt_cylinderC_mul_sub A' B' (μ + 1) b hb)))).div_const (a ^ 2 - b ^ 2)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, id, add_sub_cancel_right]
  field_simp
  ring

/-- **DLMF 10.22.5**: `∫ z𝒞_μ(az)𝒟_μ(az)dz = ¼z²(2𝒞_μ𝒟_μ − 𝒞_{μ−1}𝒟_{μ+1} − 𝒞_{μ+1}𝒟_{μ−1})`
(all at `az`). -/
theorem dlmf_10_22_5 (A B A' B' μ a : ℂ) {z : ℂ} (ha : a * z ∈ slitPlane) :
    HasDerivAt (fun z => 1 / 4 * z ^ 2 *
        (2 * cylinderC A B μ (a * z) * cylinderC A' B' μ (a * z) -
          cylinderC A B (μ - 1) (a * z) * cylinderC A' B' (μ + 1) (a * z) -
          cylinderC A B (μ + 1) (a * z) * cylinderC A' B' (μ - 1) (a * z)))
      (z * cylinderC A B μ (a * z) * cylinderC A' B' μ (a * z)) z := by
  have hu := slitPlane_ne_zero ha
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hu
  have hz0 : z ≠ 0 := right_ne_zero_of_mul hu
  have hC := hasDerivAt_cylinderC_mul A B μ a ha
  have hD := hasDerivAt_cylinderC_mul A' B' μ a ha
  have hCm := hasDerivAt_cylinderC_mul A B (μ - 1) a ha
  have hDm := hasDerivAt_cylinderC_mul A' B' (μ - 1) a ha
  have hCp := hasDerivAt_cylinderC_mul_sub A B (μ + 1) a ha
  have hDp := hasDerivAt_cylinderC_mul_sub A' B' (μ + 1) a ha
  have h := (((hasDerivAt_id z).pow 2).const_mul (1 / 4 : ℂ)).mul
    ((((hC.const_mul 2).mul hD).sub (hCm.mul hDp)).sub (hCp.mul hDm))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, id, Pi.pow_apply, add_sub_cancel_right, sub_add_cancel]
  -- eliminate `𝒞_{μ+1}`, `𝒟_{μ+1}` by the recurrence
  have rC := cylinderC_rec A B μ hu
  have rD := cylinderC_rec A' B' μ hu
  set c0 := cylinderC A B μ (a * z)
  set cm := cylinderC A B (μ - 1) (a * z)
  set cp := cylinderC A B (μ + 1) (a * z)
  set d0 := cylinderC A' B' μ (a * z)
  set dm := cylinderC A' B' (μ - 1) (a * z)
  set dp := cylinderC A' B' (μ + 1) (a * z)
  have ecp : cp = 2 * μ / (a * z) * c0 - cm := by linear_combination rC
  have edp : dp = 2 * μ / (a * z) * d0 - dm := by linear_combination rD
  rw [ecp, edp]
  field_simp
  ring

/-- **DLMF 10.22.6**: `∫ 𝒞_μ(az)𝒟_ν(az)dz/z = −az(𝒞_{μ+1}𝒟_ν − 𝒞_μ𝒟_{ν+1})/(μ²−ν²) + 𝒞_μ𝒟_ν/(μ+ν)`
(`μ² ≠ ν²`). -/
theorem dlmf_10_22_6 (A B A' B' μ ν a : ℂ) {z : ℂ} (hμν : μ ^ 2 - ν ^ 2 ≠ 0)
    (ha : a * z ∈ slitPlane) :
    HasDerivAt (fun z => -(a * z) * (cylinderC A B (μ + 1) (a * z) * cylinderC A' B' ν (a * z) -
          cylinderC A B μ (a * z) * cylinderC A' B' (ν + 1) (a * z)) / (μ ^ 2 - ν ^ 2) +
        cylinderC A B μ (a * z) * cylinderC A' B' ν (a * z) / (μ + ν))
      (cylinderC A B μ (a * z) * cylinderC A' B' ν (a * z) / z) z := by
  have hu := slitPlane_ne_zero ha
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hu
  have hz0 : z ≠ 0 := right_ne_zero_of_mul hu
  have hpm : μ + ν ≠ 0 := by
    intro h; apply hμν; rw [show μ ^ 2 - ν ^ 2 = (μ + ν) * (μ - ν) by ring, h, zero_mul]
  have hmm : μ - ν ≠ 0 := by
    intro h; apply hμν; rw [show μ ^ 2 - ν ^ 2 = (μ + ν) * (μ - ν) by ring, h, mul_zero]
  have hC := hasDerivAt_cylinderC_mul A B μ a ha
  have hD := hasDerivAt_cylinderC_mul A' B' ν a ha
  have hCp := hasDerivAt_cylinderC_mul_sub A B (μ + 1) a ha
  have hDp := hasDerivAt_cylinderC_mul_sub A' B' (ν + 1) a ha
  have hL : HasDerivAt (fun z : ℂ => -(a * z)) (-a) z := by
    exact (((hasDerivAt_id z).const_mul a).neg).congr_deriv (by simp)
  have h := ((hL.mul ((hCp.mul hD).sub (hC.mul hDp))).div_const (μ ^ 2 - ν ^ 2)).add
    ((hC.mul hD).div_const (μ + ν))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, add_sub_cancel_right]
  rw [show μ ^ 2 - ν ^ 2 = (μ + ν) * (μ - ν) by ring]
  field_simp
  ring

/-- **DLMF 10.22.7**: `∫ z^{μ+ν+1}𝒞_μ(az)𝒟_ν(az)dz = z^{μ+ν+2}(𝒞_μ𝒟_ν + 𝒞_{μ+1}𝒟_{ν+1})/(2(μ+ν+1))`
(`μ + ν ≠ −1`) and `∫ z^{−μ−ν+1}𝒞_μ𝒟_ν dz = z^{−μ−ν+2}(𝒞_μ𝒟_ν + 𝒞_{μ−1}𝒟_{ν−1})/(2(1−μ−ν))`
(`μ + ν ≠ 1`). -/
theorem dlmf_10_22_7 (A B A' B' μ ν a : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (ha : a * z ∈ slitPlane) :
    (μ + ν + 1 ≠ 0 → HasDerivAt
      (fun z => z ^ (μ + ν + 2) / (2 * (μ + ν + 1)) *
        (cylinderC A B μ (a * z) * cylinderC A' B' ν (a * z) +
          cylinderC A B (μ + 1) (a * z) * cylinderC A' B' (ν + 1) (a * z)))
      (z ^ (μ + ν + 1) * cylinderC A B μ (a * z) * cylinderC A' B' ν (a * z)) z) ∧
    (1 - μ - ν ≠ 0 → HasDerivAt
      (fun z => z ^ (-μ - ν + 2) / (2 * (1 - μ - ν)) *
        (cylinderC A B μ (a * z) * cylinderC A' B' ν (a * z) +
          cylinderC A B (μ - 1) (a * z) * cylinderC A' B' (ν - 1) (a * z)))
      (z ^ (-μ - ν + 1) * cylinderC A B μ (a * z) * cylinderC A' B' ν (a * z)) z) := by
  have hu := slitPlane_ne_zero ha
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hu
  have hz0 := slitPlane_ne_zero hz
  constructor
  · intro h1
    have h := ((hasDerivAt_cpow_id (μ + ν + 2) hz).div_const (2 * (μ + ν + 1))).mul
      (((hasDerivAt_cylinderC_mul A B μ a ha).mul (hasDerivAt_cylinderC_mul A' B' ν a ha)).add
        ((hasDerivAt_cylinderC_mul_sub A B (μ + 1) a ha).mul
          (hasDerivAt_cylinderC_mul_sub A' B' (ν + 1) a ha)))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, add_sub_cancel_right]
    rw [show μ + ν + 2 - 1 = μ + ν + 1 by ring, show μ + ν + 2 = (μ + ν + 1) + 1 by ring,
      cpow_add_one_eq hz0 (μ + ν + 1)]
    set p := z ^ (μ + ν + 1)
    field_simp
    ring
  · intro h1
    have h := ((hasDerivAt_cpow_id (-μ - ν + 2) hz).div_const (2 * (1 - μ - ν))).mul
      (((hasDerivAt_cylinderC_mul_sub A B μ a ha).mul
          (hasDerivAt_cylinderC_mul_sub A' B' ν a ha)).add
        ((hasDerivAt_cylinderC_mul A B (μ - 1) a ha).mul
          (hasDerivAt_cylinderC_mul A' B' (ν - 1) a ha)))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, sub_add_cancel]
    rw [show -μ - ν + 2 - 1 = -μ - ν + 1 by ring, show -μ - ν + 2 = (-μ - ν + 1) + 1 by ring,
      cpow_add_one_eq hz0 (-μ - ν + 1)]
    set p := z ^ (-μ - ν + 1)
    field_simp
    ring

end Azurite.DLMF
