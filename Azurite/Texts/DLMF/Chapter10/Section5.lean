/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section4

@[expose] public section

/-!
# DLMF §10.5: Wronskians and cross-products

With `q = ½z`, `u = q²` and `G_ν(u) = ∑ c_k(ν) uᵏ` (so `J_ν(z) = q^ν G_ν(u)`):

* `G_{ν−1} = ν G_ν + u G_ν′` and `G_ν′ = −G_{ν+1}` (`besselG_sub_one`, `besselG_deriv_eq`), whence
  the recurrences `J_ν′ = J_{ν−1} − (ν/z) J_ν = (ν/z) J_ν − J_{ν+1}` (`besselJ1_eq_sub`,
  `besselJ1_eq_add`; DLMF 10.6.2 for `J`).
* `Φ(u) = −ν G_ν G_{−ν} + u (G_ν G_{−ν}′ − G_ν′ G_{−ν})` has derivative `0` by the equations
  `u G″ + (±ν + 1) G′ + G = 0`, so `Φ(u) = Φ(0) = −ν/(Γ(1+ν)Γ(1−ν)) = −sin(νπ)/π`
  (`besselPhi_eq`). The cross-product of 10.5.1 is `Φ(u)/q`, for every `z ≠ 0`
  (`dlmf_10_5_1_cross`); the Wronskian equals it on the cut plane (`dlmf_10_5_1`).
* For `Y_ν` the cross-product 10.5.2 follows from 10.5.1 for `ν ∉ ℤ` and by continuity in `ν` at
  the integers. The Wronskian form needs `Y_ν′ = (ν/z) Y_ν − Y_{ν+1}` (`besselY_deriv_rec`): for
  `ν ∉ ℤ` from the `J` recurrences; for `ν = n` by differentiating the `J` recurrences in `ν`,
  which needs `∂_ν J_ν′ = ∂_z ∂_ν J_ν` (`hasDerivAt_besselJ1_nu`, termwise).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Coefficient identities -/

/-- `c_k(ν − 1) = (ν + k) c_k(ν)`. -/
theorem besselC_sub_one (ν : ℂ) (k : ℕ) : besselC (ν - 1) k = (ν + k) * besselC ν k := by
  unfold besselC
  have h := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + k)
  rw [show ν - 1 + k + 1 = ν + k by ring, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, h]
  ring

/-- `(k + 1) c_{k+1}(ν) = −c_k(ν + 1)`. -/
theorem pshift_besselC (ν : ℂ) (k : ℕ) : pshift (besselC ν) k = -besselC (ν + 1) k := by
  unfold pshift besselC
  rw [show ν + ((k + 1 : ℕ) : ℂ) + 1 = ν + 1 + k + 1 by push_cast; ring, Nat.factorial_succ]
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast
  rw [pow_succ]
  field_simp

theorem pseries_zero (a : ℕ → ℂ) : pseries a 0 = a 0 := by
  rw [pseries, tsum_eq_single 0 fun k hk => by simp [hk]]
  simp

/-- `G_ν′ = −G_{ν+1}`. -/
theorem besselG_deriv_eq (ν u : ℂ) :
    pseries (pshift (besselC ν)) u = -pseries (besselC (ν + 1)) u := by
  rw [pseries, pseries, ← tsum_neg]
  exact tsum_congr fun k => by rw [pshift_besselC]; ring

/-- `G_{ν−1} = ν G_ν + u G_ν′`. -/
theorem besselG_sub_one (ν u : ℂ) :
    pseries (besselC (ν - 1)) u =
      ν * pseries (besselC ν) u + u * pseries (pshift (besselC ν)) u := by
  have h0 := (besselC_entire ν).summable u
  have hm := (besselC_entire (ν - 1)).summable u
  have hk : Summable fun k : ℕ => (k : ℂ) * besselC ν k * u ^ k := by
    have : (fun k : ℕ => (k : ℂ) * besselC ν k * u ^ k) =
        fun k => besselC (ν - 1) k * u ^ k - ν * (besselC ν k * u ^ k) := by
      funext k; rw [besselC_sub_one]; ring
    rw [this]; exact hm.sub (h0.mul_left ν)
  have hT : u * pseries (pshift (besselC ν)) u = ∑' k : ℕ, (k : ℂ) * besselC ν k * u ^ k := by
    rw [hk.tsum_eq_zero_add, pseries, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add, pshift, Nat.cast_add, Nat.cast_one]
    exact tsum_congr fun k => by ring
  rw [hT, pseries, pseries, ← tsum_mul_left, ← h0.mul_left ν |>.tsum_add hk]
  exact tsum_congr fun k => by rw [besselC_sub_one]; ring

/-! ### Recurrences for `J_ν′` -/

theorem half_mul_ne_zero {z : ℂ} (hz : z ≠ 0) : (1 / 2 * z) ≠ 0 := mul_ne_zero (by norm_num) hz

theorem half_cpow_add_one {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    (1 / 2 * z) ^ (ν + 1) = (1 / 2 * z) ^ ν * (1 / 2 * z) := by
  rw [cpow_add _ _ (half_mul_ne_zero hz), cpow_one]

theorem besselJ_eq_G (ν z : ℂ) :
    besselJ ν z = (1 / 2 * z) ^ ν * pseries (besselC ν) (1 / 4 * z ^ 2) :=
  besselJ_eq_mul_besselE ν z

theorem quarter_sq (z : ℂ) : 1 / 4 * z ^ 2 = (1 / 2 * z) ^ 2 := by ring

/-- `J_ν′ = J_{ν−1} − (ν/z) J_ν` (as the formula `besselJ1` for the derivative). -/
theorem besselJ1_eq_sub (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ1 ν z = besselJ (ν - 1) z - ν / z * besselJ ν z := by
  rw [besselJ1, besselJ_eq_G, besselJ_eq_G, besselG_sub_one, half_cpow_sub_one hz, besselE_eq_qser,
    qser, qser1]
  generalize (1 / 2 * z) ^ ν = p
  generalize pseries (besselC ν) (1 / 4 * z ^ 2) = G0
  generalize pseries (pshift (besselC ν)) (1 / 4 * z ^ 2) = G1
  field_simp
  ring

/-- `J_ν′ = (ν/z) J_ν − J_{ν+1}`. -/
theorem besselJ1_eq_add (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ1 ν z = ν / z * besselJ ν z - besselJ (ν + 1) z := by
  rw [besselJ1, besselJ_eq_G, besselJ_eq_G (ν + 1), ← neg_neg (pseries (besselC (ν + 1)) _),
    ← besselG_deriv_eq, half_cpow_sub_one hz, half_cpow_add_one hz, besselE_eq_qser, qser, qser1]
  generalize (1 / 2 * z) ^ ν = p
  generalize pseries (besselC ν) (1 / 4 * z ^ 2) = G0
  generalize pseries (pshift (besselC ν)) (1 / 4 * z ^ 2) = G1
  field_simp
  ring

/-- **DLMF 10.6.2** for `J_ν`: `J_ν′(z) = J_{ν−1}(z) − (ν/z) J_ν(z)` on the cut plane. -/
theorem besselJ_deriv_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = besselJ (ν - 1) z - ν / z * besselJ ν z := by
  rw [deriv_besselJ ν hz, besselJ1_eq_sub ν (slitPlane_ne_zero hz)]

/-- **DLMF 10.6.2** for `J_ν`: `J_ν′(z) = −J_{ν+1}(z) + (ν/z) J_ν(z)` on the cut plane. -/
theorem besselJ_deriv_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = ν / z * besselJ ν z - besselJ (ν + 1) z := by
  rw [deriv_besselJ ν hz, besselJ1_eq_add ν (slitPlane_ne_zero hz)]

/-! ### The invariant `Φ` and 10.5.1 -/

/-- `Φ(u) = −ν G_ν G_{−ν} + u (G_ν G_{−ν}′ − G_ν′ G_{−ν})`. -/
noncomputable def besselPhi (ν u : ℂ) : ℂ :=
  -ν * pseries (besselC ν) u * pseries (besselC (-ν)) u +
    u * (pseries (besselC ν) u * pseries (pshift (besselC (-ν))) u -
      pseries (pshift (besselC ν)) u * pseries (besselC (-ν)) u)

theorem hasDerivAt_besselPhi (ν u : ℂ) : HasDerivAt (besselPhi ν) 0 u := by
  have a0 := (besselC_entire ν).hasDerivAt u
  have a1 := (besselC_entire ν).shift.hasDerivAt u
  have b0 := (besselC_entire (-ν)).hasDerivAt u
  have b1 := (besselC_entire (-ν)).shift.hasDerivAt u
  have h := ((((a0.const_mul (-ν)).mul b0)).add ((hasDerivAt_id u).mul
    ((a0.mul b1).sub (a1.mul b0))))
  refine h.congr_deriv ?_
  have oa := besselG_ode ν u
  have ob := besselG_ode (-ν) u
  simp only [id, Pi.mul_apply, Pi.sub_apply]
  linear_combination (pseries (besselC ν) u) * ob - (pseries (besselC (-ν)) u) * oa

/-- `Φ(u) = −sin(νπ)/π` for every `u`. -/
theorem besselPhi_eq (ν u : ℂ) : besselPhi ν u = -sin (ν * π) / π := by
  have hc := is_const_of_deriv_eq_zero (fun u => (hasDerivAt_besselPhi ν u).differentiableAt)
    (fun u => (hasDerivAt_besselPhi ν u).deriv) u 0
  rw [hc, besselPhi, zero_mul, add_zero, pseries_zero, pseries_zero]
  unfold besselC
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, CharP.cast_eq_zero, add_zero]
  have h := inv_Gamma_eq_mul_inv_Gamma_add_one ν
  have hr := Complex.Gamma_mul_Gamma_one_sub ν
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show -ν + 1 = 1 - ν by ring]
  calc -ν * (1 / Gamma (ν + 1)) * (1 / Gamma (1 - ν)) = -((Gamma ν)⁻¹ * (Gamma (1 - ν))⁻¹) := by
        rw [h]; ring
    _ = -(Gamma ν * Gamma (1 - ν))⁻¹ := by rw [mul_inv]
    _ = -sin (ν * π) / π := by rw [hr, inv_div, mul_comm (π : ℂ) ν]; ring

/-- The cross-product of 10.5.1: `J_{ν+1} J_{−ν} + J_ν J_{−ν−1} = −2 sin(νπ)/(πz)`, `z ≠ 0`. -/
theorem dlmf_10_5_1_cross (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (ν + 1) z * besselJ (-ν) z + besselJ ν z * besselJ (-ν - 1) z =
      -2 * sin (ν * π) / (π * z) := by
  have hq := half_mul_ne_zero hz
  have hp : (1 / 2 * z) ^ ν ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hq)
  have hΦ := besselPhi_eq ν (1 / 4 * z ^ 2)
  rw [besselPhi] at hΦ
  rw [besselJ_eq_G (ν + 1), besselJ_eq_G (-ν), besselJ_eq_G ν, besselJ_eq_G (-ν - 1),
    besselG_sub_one, ← neg_neg (pseries (besselC (ν + 1)) _), ← besselG_deriv_eq,
    half_cpow_add_one hz, cpow_sub _ _ hq, cpow_neg, cpow_one]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  generalize (1 / 2 * z) ^ ν = p at hp ⊢
  generalize pseries (besselC ν) (1 / 4 * z ^ 2) = G0 at hΦ ⊢
  generalize pseries (pshift (besselC ν)) (1 / 4 * z ^ 2) = G1 at hΦ ⊢
  generalize pseries (besselC (-ν)) (1 / 4 * z ^ 2) = H0 at hΦ ⊢
  generalize pseries (pshift (besselC (-ν))) (1 / 4 * z ^ 2) = H1 at hΦ ⊢
  field_simp
  field_simp at hΦ
  linear_combination 4 * hΦ


/-- **DLMF 10.5.1**: `𝒲{J_ν, J_{−ν}} = J_{ν+1} J_{−ν} + J_ν J_{−ν−1} = −2 sin(νπ)/(πz)` on the cut
plane. -/
theorem dlmf_10_5_1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    wronskian (besselJ ν) (besselJ (-ν)) z =
      besselJ (ν + 1) z * besselJ (-ν) z + besselJ ν z * besselJ (-ν - 1) z ∧
    wronskian (besselJ ν) (besselJ (-ν)) z = -2 * sin (ν * π) / (π * z) := by
  have hz0 := slitPlane_ne_zero hz
  have e : wronskian (besselJ ν) (besselJ (-ν)) z =
      besselJ (ν + 1) z * besselJ (-ν) z + besselJ ν z * besselJ (-ν - 1) z := by
    rw [wronskian, besselJ_deriv_sub (-ν) hz, besselJ_deriv_add ν hz]
    field_simp; ring
  exact ⟨e, e.trans (dlmf_10_5_1_cross ν hz0)⟩

/-! ### `∂_ν J_ν′` and the recurrences for `∂J_ν/∂ν` -/

/-- `(k + 1) c_{k+1}′(ν) = −c_k′(ν + 1)`. -/
theorem pshift_besselCD (ν : ℂ) (k : ℕ) : pshift (besselCD ν) k = -besselCD (ν + 1) k := by
  have h1 : HasDerivAt (fun μ => pshift (besselC μ) k) (pshift (besselCD ν) k) ν :=
    (hasDerivAt_besselC ν (k + 1)).const_mul _
  have h2 : HasDerivAt (fun μ => -besselC (μ + 1) k) (-besselCD (ν + 1) k) ν :=
    ((hasDerivAt_besselC (ν + 1) k).comp_add_const ν 1).neg
  have e : (fun μ => pshift (besselC μ) k) = fun μ => -besselC (μ + 1) k :=
    funext fun μ => pshift_besselC μ k
  rw [e] at h1
  exact h1.unique h2

theorem hasDerivAt_half_cpow_nu {z : ℂ} (hz : z ≠ 0) (a ν : ℂ) :
    HasDerivAt (fun μ => (1 / 2 * z) ^ (μ + a)) (log (1 / 2 * z) * (1 / 2 * z) ^ (ν + a)) ν := by
  have hq := half_mul_ne_zero hz
  have e : (fun μ => (1 / 2 * z) ^ (μ + a)) = fun μ => exp (log (1 / 2 * z) * (μ + a)) :=
    funext fun μ => cpow_def_of_ne_zero hq _
  rw [e, cpow_def_of_ne_zero hq]
  exact (((hasDerivAt_id ν).add_const a).const_mul _).cexp.congr_deriv (by simp [mul_comm])

/-- `∂_ν J_ν′(z)` (with `J_ν′ = besselJ1`) is `∂_z ∂_ν J_ν(z)` (`besselJDz1`). -/
theorem hasDerivAt_besselJ1_nu (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun μ => besselJ1 μ z) (besselJDz1 ν z) ν := by
  have hq := half_mul_ne_zero hz
  set u : ℂ := 1 / 4 * z ^ 2
  have hE := hasDerivAt_besselE_nu ν u
  have hE1 : HasDerivAt (fun μ => pseries (pshift (besselC μ)) u)
      (pseries (pshift (besselCD ν)) u) ν := by
    have e : (fun μ => pseries (pshift (besselC μ)) u) = fun μ => -pseries (besselC (μ + 1)) u :=
      funext fun μ => besselG_deriv_eq μ u
    have e2 : pseries (pshift (besselCD ν)) u = -pseries (besselCD (ν + 1)) u := by
      rw [pseries, pseries, ← tsum_neg]
      exact tsum_congr fun k => by rw [pshift_besselCD]; ring
    rw [e, e2]
    exact ((hasDerivAt_besselE_nu (ν + 1) u).comp_add_const ν 1).neg
  have hP1 := hasDerivAt_half_cpow_nu hz (-1) ν
  have hP0 := hasDerivAt_half_cpow_nu hz 0 ν
  simp only [add_zero] at hP0
  have e : (fun μ => besselJ1 μ z) = fun μ =>
      μ * (1 / 2 * z) ^ (μ + -1) * (1 / 2) * pseries (besselC μ) u +
        (1 / 2 * z) ^ μ * (pseries (pshift (besselC μ)) u * (1 / 2 * z)) := by
    funext μ; simp only [besselJ1, besselE_eq_qser, qser, qser1, u, ← sub_eq_add_neg]
  rw [e]
  have h := ((((hasDerivAt_id ν).mul hP1).mul_const (1 / 2 : ℂ)).mul hE).add
    (hP0.mul (hE1.mul_const (1 / 2 * z)))
  refine h.congr_deriv ?_
  simp only [besselJDz1, besselJ1, besselJ_eq_G, besselE_eq_qser, qser, qser1, id, u, Pi.mul_apply,
    ← sub_eq_add_neg, half_cpow_sub_one hz]
  generalize (1 / 2 * z) ^ ν = p
  field_simp
  ring

/-- `∂_z D_ν = J_ν/z + (ν/z) D_ν − D_{ν+1}` for `D_ν = ∂J_ν/∂ν`. -/
theorem besselJDz1_eq_add (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJDz1 ν z = besselJ ν z / z + ν / z * besselJD ν z - besselJD (ν + 1) z := by
  have hJ : ∀ μ, HasDerivAt (fun μ => besselJ μ z) (besselJD μ z) μ := fun μ =>
    ((dlmf_10_2_2_entire_nu hz) μ).hasDerivAt
  have h2 : HasDerivAt (fun μ => μ / z * besselJ μ z - besselJ (μ + 1) z)
      (besselJ ν z / z + ν / z * besselJD ν z - besselJD (ν + 1) z) ν :=
    (((hasDerivAt_id ν).div_const z).mul (hJ ν)).sub
      ((hJ (ν + 1)).comp_add_const ν 1) |>.congr_deriv (by simp; ring)
  have e : (fun μ => besselJ1 μ z) = fun μ => μ / z * besselJ μ z - besselJ (μ + 1) z :=
    funext fun μ => besselJ1_eq_add μ hz
  have h1 := hasDerivAt_besselJ1_nu ν hz
  rw [e] at h1
  exact h1.unique h2

/-- `∂_z D_ν = D_{ν−1} − J_ν/z − (ν/z) D_ν`. -/
theorem besselJDz1_eq_sub (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJDz1 ν z = besselJD (ν - 1) z - besselJ ν z / z - ν / z * besselJD ν z := by
  have hJ : ∀ μ, HasDerivAt (fun μ => besselJ μ z) (besselJD μ z) μ := fun μ =>
    ((dlmf_10_2_2_entire_nu hz) μ).hasDerivAt
  have h2 : HasDerivAt (fun μ => besselJ (μ - 1) z - μ / z * besselJ μ z)
      (besselJD (ν - 1) z - besselJ ν z / z - ν / z * besselJD ν z) ν :=
    ((hJ (ν - 1)).comp_sub_const ν 1).sub
      (((hasDerivAt_id ν).div_const z).mul (hJ ν)) |>.congr_deriv (by simp; ring)
  have e : (fun μ => besselJ1 μ z) = fun μ => besselJ (μ - 1) z - μ / z * besselJ μ z :=
    funext fun μ => besselJ1_eq_sub μ hz
  have h1 := hasDerivAt_besselJ1_nu ν hz
  rw [e] at h1
  exact h1.unique h2

/-! ### Recurrence for `Y_ν′` -/

theorem besselY_add_one_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselY (ν + 1) z = (cos (ν * π) * besselJ (ν + 1) z + besselJ (-ν - 1) z) / sin (ν * π) := by
  have hν' : ∀ n : ℤ, ν + 1 ≠ n := fun n h => hν (n - 1) (by push_cast; rw [← h]; ring)
  rw [dlmf_10_2_3 hν', show (ν + 1) * π = ν * π + π by ring, cos_add_pi, sin_add_pi,
    show -(ν + 1) = -ν - 1 by ring]
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  field_simp
  ring

/-- `Y_ν′ = (ν/z) Y_ν − Y_{ν+1}` on the cut plane (DLMF 10.6.2 for `Y`), with `Y_ν′` given by
`HasDerivAt`. -/
theorem hasDerivAt_besselY_rec (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (ν / z * besselY ν z - besselY (ν + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    rw [besselY_int_eq]
    have h := ((hasDerivAt_besselJD (n : ℂ) hz).const_mul (1 / (π : ℂ))).add
      ((hasDerivAt_besselJD (-(n : ℂ)) hz).const_mul ((-1 : ℂ) ^ n / π))
    refine h.congr_deriv ?_
    have e1 : ((n : ℂ) + 1) = ((n + 1 : ℤ) : ℂ) := by push_cast; ring
    rw [e1, dlmf_10_2_4 (n + 1), besselJDz1_eq_add _ hz0, besselJDz1_eq_sub _ hz0,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), besselJ_neg_int]
    push_cast
    rw [show -(n : ℂ) - 1 = -((n : ℂ) + 1) by ring]
    have h1 := neg_one_zpow_mul_self n
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    linear_combination (-besselJ n z) * h1
  · push Not at hν
    have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
    rw [besselY_eq_of_not_int hν]
    have h := ((hasDerivAt_besselJ ν hz).const_mul (cos (ν * π) / sin (ν * π))).add
      ((hasDerivAt_besselJ (-ν) hz).const_mul (-1 / sin (ν * π)))
    refine h.congr_deriv ?_
    rw [besselJ1_eq_add ν hz0, besselJ1_eq_sub (-ν) hz0, besselY_add_one_of_not_int hν]
    beta_reduce
    field_simp
    ring

theorem besselY_deriv_rec (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselY ν) z = ν / z * besselY ν z - besselY (ν + 1) z :=
  (hasDerivAt_besselY_rec ν hz).deriv

/-! ### 10.5.2–10.5.5 -/

/-- If a function continuous in `ν` is constant off the integers, it is that constant. -/
theorem eq_of_eq_off_int {F : ℂ → ℂ} (hF : Continuous F) {c : ℂ}
    (h : ∀ ν : ℂ, (∀ m : ℤ, ν ≠ m) → F ν = c) (n : ℤ) : F n = c :=
  tendsto_nhds_unique (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_not_int n).mono fun ν hν => (h ν hν).symm))

/-- The cross-product of 10.5.2: `J_{ν+1} Y_ν − J_ν Y_{ν+1} = 2/(πz)` for every `z ≠ 0`. -/
theorem dlmf_10_5_2_cross (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z = 2 / (π * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∀ μ : ℂ, (∀ m : ℤ, μ ≠ m) →
      besselJ (μ + 1) z * besselY μ z - besselJ μ z * besselY (μ + 1) z = 2 / (π * z) := by
    intro μ hμ
    have hs : sin (μ * π) ≠ 0 := (sin_mul_pi_ne_zero_iff μ).2 hμ
    have h1 := dlmf_10_5_1_cross μ hz
    rw [besselY_add_one_of_not_int hμ, dlmf_10_2_3 hμ]
    field_simp
    field_simp at h1
    linear_combination (-1 : ℂ) * h1
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    have hJ := dlmf_10_2_2_entire_nu hz
    have hY := dlmf_10_2_3_entire_nu hz
    exact eq_of_eq_off_int (F := fun μ => besselJ (μ + 1) z * besselY μ z -
        besselJ μ z * besselY (μ + 1) z)
      (((hJ.comp (differentiable_id.add_const 1)).mul hY).sub
        (hJ.mul (hY.comp (differentiable_id.add_const 1)))).continuous key n
  · push Not at hν; exact key ν hν

/-- **DLMF 10.5.2**: `𝒲{J_ν, Y_ν} = J_{ν+1} Y_ν − J_ν Y_{ν+1} = 2/(πz)` on the cut plane. -/
theorem dlmf_10_5_2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    wronskian (besselJ ν) (besselY ν) z =
      besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z ∧
    wronskian (besselJ ν) (besselY ν) z = 2 / (π * z) := by
  have e : wronskian (besselJ ν) (besselY ν) z =
      besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z := by
    rw [wronskian, besselY_deriv_rec ν hz, besselJ_deriv_add ν hz]; ring
  exact ⟨e, e.trans (dlmf_10_5_2_cross ν (slitPlane_ne_zero hz))⟩

theorem deriv_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) z = deriv (besselJ ν) z + I * deriv (besselY ν) z :=
  (((hasDerivAt_besselJ ν hz)).add ((hasDerivAt_besselY_rec ν hz).const_mul I)).deriv.trans
    (by rw [deriv_besselJ ν hz, besselY_deriv_rec ν hz])

theorem deriv_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2 ν) z = deriv (besselJ ν) z - I * deriv (besselY ν) z :=
  (((hasDerivAt_besselJ ν hz)).sub ((hasDerivAt_besselY_rec ν hz).const_mul I)).deriv.trans
    (by rw [deriv_besselJ ν hz, besselY_deriv_rec ν hz])

/-- **DLMF 10.5.3**: `𝒲{J_ν, H^{(1)}_ν} = J_{ν+1} H^{(1)}_ν − J_ν H^{(1)}_{ν+1} = 2i/(πz)`. -/
theorem dlmf_10_5_3 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    wronskian (besselJ ν) (hankelH1 ν) z =
      besselJ (ν + 1) z * hankelH1 ν z - besselJ ν z * hankelH1 (ν + 1) z ∧
    wronskian (besselJ ν) (hankelH1 ν) z = 2 * I / (π * z) := by
  have hc := dlmf_10_5_2_cross ν (slitPlane_ne_zero hz)
  have hw := (dlmf_10_5_2 ν hz).1
  have e : wronskian (besselJ ν) (hankelH1 ν) z =
      besselJ (ν + 1) z * hankelH1 ν z - besselJ ν z * hankelH1 (ν + 1) z := by
    rw [wronskian, deriv_hankelH1 ν hz]
    simp only [hankelH1]
    rw [wronskian] at hw
    linear_combination I * hw
  refine ⟨e, e.trans ?_⟩
  simp only [hankelH1]
  linear_combination I * hc

/-- **DLMF 10.5.4**: `𝒲{J_ν, H^{(2)}_ν} = J_{ν+1} H^{(2)}_ν − J_ν H^{(2)}_{ν+1} = −2i/(πz)`. -/
theorem dlmf_10_5_4 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    wronskian (besselJ ν) (hankelH2 ν) z =
      besselJ (ν + 1) z * hankelH2 ν z - besselJ ν z * hankelH2 (ν + 1) z ∧
    wronskian (besselJ ν) (hankelH2 ν) z = -2 * I / (π * z) := by
  have hc := dlmf_10_5_2_cross ν (slitPlane_ne_zero hz)
  have hw := (dlmf_10_5_2 ν hz).1
  have e : wronskian (besselJ ν) (hankelH2 ν) z =
      besselJ (ν + 1) z * hankelH2 ν z - besselJ ν z * hankelH2 (ν + 1) z := by
    rw [wronskian, deriv_hankelH2 ν hz]
    simp only [hankelH2]
    rw [wronskian] at hw
    linear_combination (-I) * hw
  refine ⟨e, e.trans ?_⟩
  simp only [hankelH2]
  linear_combination (-I) * hc

/-- **DLMF 10.5.5**: `𝒲{H^{(1)}_ν, H^{(2)}_ν} = H^{(1)}_{ν+1} H^{(2)}_ν − H^{(1)}_ν H^{(2)}_{ν+1}
= −4i/(πz)`. -/
theorem dlmf_10_5_5 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    wronskian (hankelH1 ν) (hankelH2 ν) z =
      hankelH1 (ν + 1) z * hankelH2 ν z - hankelH1 ν z * hankelH2 (ν + 1) z ∧
    wronskian (hankelH1 ν) (hankelH2 ν) z = -4 * I / (π * z) := by
  have hc := dlmf_10_5_2_cross ν (slitPlane_ne_zero hz)
  have hw := (dlmf_10_5_2 ν hz).1
  have e : wronskian (hankelH1 ν) (hankelH2 ν) z =
      hankelH1 (ν + 1) z * hankelH2 ν z - hankelH1 ν z * hankelH2 (ν + 1) z := by
    rw [wronskian, deriv_hankelH1 ν hz, deriv_hankelH2 ν hz]
    simp only [hankelH1, hankelH2]
    rw [wronskian] at hw
    linear_combination (-2 * I) * hw
  refine ⟨e, e.trans ?_⟩
  simp only [hankelH1, hankelH2]
  linear_combination (-2 * I) * hc

end Azurite.DLMF
