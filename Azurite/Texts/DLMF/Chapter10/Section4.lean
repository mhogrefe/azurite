/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section2Y

@[expose] public section

/-!
# DLMF §10.4: Connection formulas

All identities hold for every `z` (for the principal branches as defined in §10.2). For `ν ∉ ℤ`
they are algebra on 10.2.3 with `sin² + cos² = 1`; for `ν = n` the formulas 10.4.1, 10.4.2 and
10.4.6 follow from 10.2.4 and `J_{−n} = (−1)ⁿ J_n`. 10.4.3 is the definition of `H^{(1)}_ν`,
`H^{(2)}_ν` here (`hankelH1`, `hankelH2`).

"In 10.4.5, 10.4.7, and 10.4.8 limiting values are taken when `ν = n`": for `z ≠ 0` the
right-hand sides, which equal the left-hand sides for `ν ∉ ℤ`, tend to the left-hand sides as
`ν → n`, these being entire in `ν` (`dlmf_10_4_5_limit`, `dlmf_10_4_7_limit`, `dlmf_10_4_8_limit`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-! ### Integer order -/

/-- **DLMF 10.4.1** (first): `J_{−n}(z) = (−1)ⁿ J_n(z)`. -/
theorem dlmf_10_4_1_J (n : ℤ) (z : ℂ) : besselJ (-(n : ℂ)) z = (-1 : ℂ) ^ n * besselJ n z :=
  besselJ_neg_int n z

theorem neg_one_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- **DLMF 10.4.1** (second): `Y_{−n}(z) = (−1)ⁿ Y_n(z)`. -/
theorem dlmf_10_4_1_Y (n : ℤ) (z : ℂ) : besselY (-(n : ℂ)) z = (-1 : ℂ) ^ n * besselY n z := by
  have e : (-(n : ℂ)) = ((-n : ℤ) : ℂ) := by push_cast; ring
  rw [e, dlmf_10_2_4, dlmf_10_2_4, neg_one_zpow_neg]
  push_cast
  rw [neg_neg]
  have h1 := neg_one_zpow_mul_self n
  linear_combination (-besselJD (-(n : ℂ)) z / π) * h1

/-- **DLMF 10.4.2** (first): `H^{(1)}_{−n}(z) = (−1)ⁿ H^{(1)}_n(z)`. -/
theorem dlmf_10_4_2_H1 (n : ℤ) (z : ℂ) :
    hankelH1 (-(n : ℂ)) z = (-1 : ℂ) ^ n * hankelH1 n z := by
  rw [hankelH1, hankelH1, dlmf_10_4_1_J, dlmf_10_4_1_Y]; ring

/-- **DLMF 10.4.2** (second): `H^{(2)}_{−n}(z) = (−1)ⁿ H^{(2)}_n(z)`. -/
theorem dlmf_10_4_2_H2 (n : ℤ) (z : ℂ) :
    hankelH2 (-(n : ℂ)) z = (-1 : ℂ) ^ n * hankelH2 n z := by
  rw [hankelH2, hankelH2, dlmf_10_4_1_J, dlmf_10_4_1_Y]; ring

/-! ### Hankel functions -/

/-- **DLMF 10.4.3** (first): `H^{(1)}_ν(z) = J_ν(z) + iY_ν(z)` (the definition). -/
theorem dlmf_10_4_3_H1 (ν z : ℂ) : hankelH1 ν z = besselJ ν z + I * besselY ν z := rfl

/-- **DLMF 10.4.3** (second): `H^{(2)}_ν(z) = J_ν(z) − iY_ν(z)` (the definition). -/
theorem dlmf_10_4_3_H2 (ν z : ℂ) : hankelH2 ν z = besselJ ν z - I * besselY ν z := rfl

/-- **DLMF 10.4.4** (first): `J_ν = ½(H^{(1)}_ν + H^{(2)}_ν)`. -/
theorem dlmf_10_4_4_J (ν z : ℂ) : besselJ ν z = 1 / 2 * (hankelH1 ν z + hankelH2 ν z) := by
  rw [hankelH1, hankelH2]; ring

/-- **DLMF 10.4.4** (second): `Y_ν = (H^{(1)}_ν − H^{(2)}_ν)/(2i)`. -/
theorem dlmf_10_4_4_Y (ν z : ℂ) : besselY ν z = 1 / (2 * I) * (hankelH1 ν z - hankelH2 ν z) := by
  rw [hankelH1, hankelH2]; field_simp; ring

/-! ### Non-integer order -/

theorem besselY_neg_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselY (-ν) z = (besselJ ν z - besselJ (-ν) z * cos (ν * π)) / sin (ν * π) := by
  have hν' : ∀ n : ℤ, -ν ≠ n := fun n h => hν (-n) (by push_cast; rw [← h, neg_neg])
  rw [dlmf_10_2_3 hν', neg_neg, neg_mul, cos_neg, sin_neg]
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  field_simp
  ring

/-- **DLMF 10.4.5**: `J_ν(z) = csc(νπ)(Y_{−ν}(z) − Y_ν(z) cos νπ)` for `ν ∉ ℤ`. -/
theorem dlmf_10_4_5 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselJ ν z = (sin (ν * π))⁻¹ * (besselY (-ν) z - besselY ν z * cos (ν * π)) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [besselY_neg_of_not_int hν, dlmf_10_2_3 hν]
  have h := sin_sq_add_cos_sq (ν * π)
  field_simp
  linear_combination (besselJ ν z) * h

/-- **DLMF 10.4.6** (first): `H^{(1)}_{−ν}(z) = e^{νπi} H^{(1)}_ν(z)`. -/
theorem dlmf_10_4_6_H1 (ν z : ℂ) : hankelH1 (-ν) z = exp (ν * π * I) * hankelH1 ν z := by
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    rw [dlmf_10_4_2_H1, exp_mul_I, cos_int_mul_pi_complex, sin_int_mul_pi_complex]; ring
  push Not at hν
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [hankelH1, hankelH1, besselY_neg_of_not_int hν, dlmf_10_2_3 hν, exp_mul_I]
  have h := sin_sq_add_cos_sq (ν * π)
  field_simp
  linear_combination (-(I * besselJ ν z)) * h +
    (besselJ (-ν) z * sin (ν * π) - sin (ν * π) * besselJ ν z * cos (ν * π)) * I_sq

/-- **DLMF 10.4.6** (second): `H^{(2)}_{−ν}(z) = e^{−νπi} H^{(2)}_ν(z)`. -/
theorem dlmf_10_4_6_H2 (ν z : ℂ) : hankelH2 (-ν) z = exp (-(ν * π * I)) * hankelH2 ν z := by
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    rw [dlmf_10_4_2_H2, show -((n : ℂ) * π * I) = (-(n : ℂ) * π) * I by ring, exp_mul_I,
      neg_mul, cos_neg, sin_neg, cos_int_mul_pi_complex, sin_int_mul_pi_complex]; ring
  push Not at hν
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [hankelH2, hankelH2, besselY_neg_of_not_int hν, dlmf_10_2_3 hν,
    show -(ν * π * I) = (-(ν * π)) * I by ring, exp_mul_I, cos_neg, sin_neg]
  have h := sin_sq_add_cos_sq (ν * π)
  field_simp
  linear_combination (I * besselJ ν z) * h +
    (besselJ (-ν) z * sin (ν * π) - sin (ν * π) * besselJ ν z * cos (ν * π)) * I_sq

/-- **DLMF 10.4.7** (first form): `H^{(1)}_ν = i csc(νπ)(e^{−νπi} J_ν − J_{−ν})` for `ν ∉ ℤ`. -/
theorem dlmf_10_4_7_J {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    hankelH1 ν z = I * (sin (ν * π))⁻¹ * (exp (-(ν * π * I)) * besselJ ν z - besselJ (-ν) z) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [hankelH1, dlmf_10_2_3 hν, show -(ν * π * I) = (-(ν * π)) * I by ring, exp_mul_I, cos_neg,
    sin_neg]
  field_simp
  linear_combination (besselJ ν z * sin (ν * π)) * I_sq

/-- **DLMF 10.4.7** (second form): `H^{(1)}_ν = csc(νπ)(Y_{−ν} − e^{−νπi} Y_ν)` for `ν ∉ ℤ`. -/
theorem dlmf_10_4_7_Y {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    hankelH1 ν z = (sin (ν * π))⁻¹ * (besselY (-ν) z - exp (-(ν * π * I)) * besselY ν z) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [hankelH1, besselY_neg_of_not_int hν, dlmf_10_2_3 hν,
    show -(ν * π * I) = (-(ν * π)) * I by ring, exp_mul_I, cos_neg, sin_neg]
  have h := sin_sq_add_cos_sq (ν * π)
  field_simp
  ring_nf
  linear_combination (besselJ ν z) * h

/-- **DLMF 10.4.8** (first form): `H^{(2)}_ν = i csc(νπ)(J_{−ν} − e^{νπi} J_ν)` for `ν ∉ ℤ`. -/
theorem dlmf_10_4_8_J {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    hankelH2 ν z = I * (sin (ν * π))⁻¹ * (besselJ (-ν) z - exp (ν * π * I) * besselJ ν z) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [hankelH2, dlmf_10_2_3 hν, exp_mul_I]
  field_simp
  linear_combination (besselJ ν z * sin (ν * π)) * I_sq

/-- **DLMF 10.4.8** (second form): `H^{(2)}_ν = csc(νπ)(Y_{−ν} − e^{νπi} Y_ν)` for `ν ∉ ℤ`. -/
theorem dlmf_10_4_8_Y {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    hankelH2 ν z = (sin (ν * π))⁻¹ * (besselY (-ν) z - exp (ν * π * I) * besselY ν z) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [hankelH2, besselY_neg_of_not_int hν, dlmf_10_2_3 hν, exp_mul_I]
  have h := sin_sq_add_cos_sq (ν * π)
  field_simp
  ring_nf
  linear_combination (besselJ ν z) * h

/-! ### Limiting values at `ν = n` -/

/-- Near an integer `n`, all `ν ≠ n` are non-integers. -/
theorem eventually_not_int (n : ℤ) : ∀ᶠ ν in 𝓝[≠] (n : ℂ), ∀ m : ℤ, ν ≠ (m : ℂ) := by
  filter_upwards [self_mem_nhdsWithin, inter_mem_nhdsWithin _ (ball_mem_nhds (n : ℂ)
    (by norm_num : (0 : ℝ) < 1 / 2))] with ν hν hb m hm
  subst hm
  have hb' := hb.2
  rw [mem_ball, dist_eq_norm, ← Int.cast_sub, norm_intCast] at hb'
  have : m - n = 0 := by
    by_contra h0
    have : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    linarith
  exact hν (by rw [mem_singleton_iff, show m = n by omega])

/-- A right-hand side that agrees with an entire-in-`ν` function off `ℤ` tends to its value at
`ν = n`. -/
theorem tendsto_of_eq_off_int {F G : ℂ → ℂ} (hG : Continuous G)
    (hFG : ∀ ν : ℂ, (∀ m : ℤ, ν ≠ m) → F ν = G ν) (n : ℤ) :
    Tendsto F (𝓝[≠] (n : ℂ)) (𝓝 (G n)) :=
  (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    ((eventually_not_int n).mono fun ν hν => (hFG ν hν).symm)

/-- **DLMF 10.4.5**, limiting value: for `z ≠ 0`,
`csc(νπ)(Y_{−ν}(z) − Y_ν(z) cos νπ) → J_n(z)` as `ν → n`. -/
theorem dlmf_10_4_5_limit (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν => (sin (ν * π))⁻¹ * (besselY (-ν) z - besselY ν z * cos (ν * π)))
      (𝓝[≠] (n : ℂ)) (𝓝 (besselJ n z)) :=
  tendsto_of_eq_off_int (dlmf_10_2_2_entire_nu hz).continuous
    (fun _ hν => (dlmf_10_4_5 hν z).symm) n

/-- **DLMF 10.4.7**, limiting values: for `z ≠ 0` both right-hand sides tend to `H^{(1)}_n(z)`. -/
theorem dlmf_10_4_7_limit (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν => I * (sin (ν * π))⁻¹ * (exp (-(ν * π * I)) * besselJ ν z - besselJ (-ν) z))
      (𝓝[≠] (n : ℂ)) (𝓝 (hankelH1 n z)) ∧
    Tendsto (fun ν => (sin (ν * π))⁻¹ * (besselY (-ν) z - exp (-(ν * π * I)) * besselY ν z))
      (𝓝[≠] (n : ℂ)) (𝓝 (hankelH1 n z)) :=
  ⟨tendsto_of_eq_off_int (dlmf_10_2_5_entire_nu hz).continuous
      (fun _ hν => (dlmf_10_4_7_J hν z).symm) n,
    tendsto_of_eq_off_int (dlmf_10_2_5_entire_nu hz).continuous
      (fun _ hν => (dlmf_10_4_7_Y hν z).symm) n⟩

/-- **DLMF 10.4.8**, limiting values: for `z ≠ 0` both right-hand sides tend to `H^{(2)}_n(z)`. -/
theorem dlmf_10_4_8_limit (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν => I * (sin (ν * π))⁻¹ * (besselJ (-ν) z - exp (ν * π * I) * besselJ ν z))
      (𝓝[≠] (n : ℂ)) (𝓝 (hankelH2 n z)) ∧
    Tendsto (fun ν => (sin (ν * π))⁻¹ * (besselY (-ν) z - exp (ν * π * I) * besselY ν z))
      (𝓝[≠] (n : ℂ)) (𝓝 (hankelH2 n z)) :=
  ⟨tendsto_of_eq_off_int (dlmf_10_2_6_entire_nu hz).continuous
      (fun _ hν => (dlmf_10_4_8_J hν z).symm) n,
    tendsto_of_eq_off_int (dlmf_10_2_6_entire_nu hz).continuous
      (fun _ hν => (dlmf_10_4_8_Y hν z).symm) n⟩

end Azurite.DLMF
