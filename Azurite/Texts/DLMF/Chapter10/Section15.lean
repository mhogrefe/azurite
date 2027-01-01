/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section14Hansen

@[expose] public section

/-!
# DLMF §10.15: Derivatives with respect to order

* 10.15.1 from the series 10.2.2: `d(1/Γ(s))/ds = −ψ(s)/Γ(s)`.
* 10.15.2 by differentiating 10.2.3 on the open set `sin νπ ≠ 0`.
* 10.15.5 from 10.2.4 and the reflection `Y_{−ν} = cos(νπ) Y_ν + sin(νπ) J_ν`.
* 10.15.3, 10.15.4 by recurrence: differentiating `𝒞_{ν−1} + 𝒞_{ν+1} = (2ν/z)𝒞_ν` in `ν`,
  `R_n = ∂J_ν/∂ν|_n − (π/2)Y_n` satisfies `R_{n+1} = (n/a)R_n − R_{n−1} + J_n/a` (`a = z/2`),
  `R_0 = 0`, `R_1 = J_0/z`; the closed form `n!/(2aⁿ)∑_{k<n} a^k J_k/(k!(n−k))` satisfies the same
  recurrence by the three-term relation `a²u_k + (k+1)(k+2)u_{k+2} = (k+1)²u_{k+1}`,
  `u_k = a^k J_k/k!` (`hansen_closed_rec`). Likewise for `Y`.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The closed form -/

/-- `V_m = ∑_{k<m} u_k/(m − k)`. -/
noncomputable def ordV (u : ℕ → ℂ) (m : ℕ) : ℂ := ∑ k ∈ Finset.range m, u k / ((m : ℂ) - k)

theorem ordV_identity (a : ℂ) (u : ℕ → ℂ)
    (hu : ∀ k : ℕ, a ^ 2 * u k + ((k : ℂ) + 1) * ((k : ℂ) + 2) * u (k + 2) = ((k : ℂ) + 1) ^ 2 * u (k + 1))
    (m : ℕ) :
    ((m : ℂ) + 1) * ((m : ℂ) + 2) * ordV u (m + 2) - ((m : ℂ) + 1) ^ 2 * ordV u (m + 1) +
      a ^ 2 * ordV u m = 2 * ((m : ℂ) + 1) * u (m + 1) := by
  -- `a² V_m` rewritten through the three-term relation
  have e1 : ∀ k ∈ Finset.range m, a ^ 2 * (u k / ((m : ℂ) - k)) =
      ((k + 1 : ℕ) : ℂ) ^ 2 * u (k + 1) / ((m : ℂ) + 1 - (k + 1 : ℕ)) -
        (((k + 1 + 1 : ℕ) : ℂ) - 1) * ((k + 1 + 1 : ℕ) : ℂ) * u (k + 1 + 1) /
          ((m : ℂ) + 2 - (k + 1 + 1 : ℕ)) := by
    intro k hk
    have hmk : (m : ℂ) - k ≠ 0 := by
      have : (k : ℝ) < m := by exact_mod_cast Finset.mem_range.1 hk
      intro h; have := congrArg re h; simp at this; linarith
    have h := hu k
    push_cast
    rw [show (m : ℂ) + 1 - (k + 1) = m - k by ring, show (m : ℂ) + 2 - (k + 1 + 1) = m - k by ring]
    field_simp
    linear_combination h
  have hA1 : ∑ j ∈ Finset.range (m + 1), (j : ℂ) ^ 2 * u j / ((m : ℂ) + 1 - j) =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℂ) ^ 2 * u (k + 1) / ((m : ℂ) + 1 - (k + 1 : ℕ)) := by
    rw [Finset.sum_range_succ', show ((0 : ℕ) : ℂ) ^ 2 * u 0 / ((m : ℂ) + 1 - ((0 : ℕ) : ℂ)) = 0 by
      simp, add_zero]
  have hA2 : ∑ j ∈ Finset.range (m + 2), ((j : ℂ) - 1) * j * u j / ((m : ℂ) + 2 - j) =
      ∑ k ∈ Finset.range m, (((k + 1 + 1 : ℕ) : ℂ) - 1) * ((k + 1 + 1 : ℕ) : ℂ) * u (k + 1 + 1) /
        ((m : ℂ) + 2 - (k + 1 + 1 : ℕ)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      show (((0 + 1 : ℕ) : ℂ) - 1) * ((0 + 1 : ℕ) : ℂ) * u (0 + 1) / ((m : ℂ) + 2 - ((0 + 1 : ℕ) : ℂ)) = 0
        by simp,
      show (((0 : ℕ) : ℂ) - 1) * ((0 : ℕ) : ℂ) * u 0 / ((m : ℂ) + 2 - ((0 : ℕ) : ℂ)) = 0 by simp,
      add_zero, add_zero]
  have hA : a ^ 2 * ordV u m = ∑ j ∈ Finset.range (m + 1), (j : ℂ) ^ 2 * u j / ((m : ℂ) + 1 - j) -
      ∑ j ∈ Finset.range (m + 2), ((j : ℂ) - 1) * j * u j / ((m : ℂ) + 2 - j) := by
    rw [hA1, hA2, ← Finset.sum_sub_distrib]
    unfold ordV
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl e1
  rw [hA]
  unfold ordV
  rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((m : ℂ) + 1) * ((m : ℂ) + 2) * (u j / (((m + 2 : ℕ) : ℂ) - j)) -
        ((m : ℂ) + 1) ^ 2 * (u j / (((m + 1 : ℕ) : ℂ) - j)) + (j : ℂ) ^ 2 * u j / ((m : ℂ) + 1 - j) -
        ((j : ℂ) - 1) * j * u j / ((m : ℂ) + 2 - j) = 0 := by
    intro j hj
    have hjm : (j : ℝ) < m + 1 := by exact_mod_cast Finset.mem_range.1 hj
    have h1 : (m : ℂ) + 1 - j ≠ 0 := by intro h; have := congrArg re h; simp at this; linarith
    have h2 : (m : ℂ) + 2 - j ≠ 0 := by intro h; have := congrArg re h; simp at this; linarith
    push_cast
    field_simp
    ring
  have k := Finset.sum_eq_zero hterm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at k
  have b1 : (((m + 2 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) = 1 := by push_cast; ring
  have b2 : ((m : ℂ) + 2 - ((m + 1 : ℕ) : ℂ)) = 1 := by push_cast; ring
  rw [b1, b2]
  push_cast at k ⊢
  linear_combination k


/-- `S_n = n!/(2aⁿ) ∑_{k<n} a^k w_k/(k!(n−k))`. -/
noncomputable def ordS (a : ℂ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  n ! / (2 * a ^ n) * ∑ k ∈ Finset.range n, a ^ k * w k / (k ! * ((n : ℂ) - k))

theorem ordS_eq (a : ℂ) (w : ℕ → ℂ) (n : ℕ) :
    ordS a w n = n ! / (2 * a ^ n) * ordV (fun k => a ^ k * w k / (k ! : ℂ)) n := by
  unfold ordS ordV
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_div]

/-- The closed form satisfies `S_{m+2} = ((m+1)/a) S_{m+1} − S_m + w_{m+1}/a` whenever
`w_k + w_{k+2} = ((k+1)/a) w_{k+1}`. -/
theorem ordS_rec {a : ℂ} (ha : a ≠ 0) (w : ℕ → ℂ)
    (hw : ∀ k : ℕ, w k + w (k + 2) = ((k : ℂ) + 1) / a * w (k + 1)) (m : ℕ) :
    ordS a w (m + 2) = ((m : ℂ) + 1) / a * ordS a w (m + 1) - ordS a w m + w (m + 1) / a := by
  set u : ℕ → ℂ := fun k => a ^ k * w k / (k ! : ℂ)
  have hu : ∀ k : ℕ, a ^ 2 * u k + ((k : ℂ) + 1) * ((k : ℂ) + 2) * u (k + 2) =
      ((k : ℂ) + 1) ^ 2 * u (k + 1) := by
    intro k
    have h := hw k
    simp only [u, Nat.factorial_succ]
    push_cast
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have hk2 : (k : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
    field_simp
    field_simp at h
    linear_combination ((k : ℂ) + 2) * a ^ (k + 1) * h
  have hV := ordV_identity a u hu m
  rw [ordS_eq, ordS_eq, ordS_eq]
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  simp only [u] at hV
  generalize ordV (fun k => a ^ k * w k / (k ! : ℂ)) (m + 2) = V2 at hV ⊢
  generalize ordV (fun k => a ^ k * w k / (k ! : ℂ)) (m + 1) = V1 at hV ⊢
  generalize ordV (fun k => a ^ k * w k / (k ! : ℂ)) m = V0 at hV ⊢
  simp only [Nat.factorial_succ, pow_succ] at hV ⊢
  push_cast at hV ⊢
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have hP : a ^ m ≠ 0 := pow_ne_zero _ ha
  linear_combination (norm := (field_simp; ring)) ((m ! : ℂ) / (2 * a ^ m * a * a)) * hV

theorem ordS_zero (a : ℂ) (w : ℕ → ℂ) : ordS a w 0 = 0 := by simp [ordS]

theorem ordS_one (a : ℂ) (w : ℕ → ℂ) : ordS a w 1 = w 0 / (2 * a) := by
  simp [ordS]; ring


/-! ### Derivatives in the order -/

/-- `∂Y_ν(z)/∂ν`. -/
noncomputable def besselYD (ν z : ℂ) : ℂ := deriv (fun μ => besselY μ z) ν

theorem hasDerivAt_besselJ_order {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    HasDerivAt (fun μ => besselJ μ z) (besselJD ν z) ν :=
  ((dlmf_10_2_2_entire_nu hz) ν).hasDerivAt

theorem hasDerivAt_besselY_order {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    HasDerivAt (fun μ => besselY μ z) (besselYD ν z) ν :=
  ((dlmf_10_2_3_entire_nu hz) ν).hasDerivAt

theorem besselJ_rec_all (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (ν - 1) z + besselJ (ν + 1) z = 2 * ν / z * besselJ ν z := by
  have := cylinderC_rec 1 0 ν hz
  simpa only [← cylinderC_besselJ] using this

theorem besselY_rec_all (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselY (ν - 1) z + besselY (ν + 1) z = 2 * ν / z * besselY ν z := by
  have := cylinderC_rec 0 1 ν hz
  simpa only [← cylinderC_besselY] using this

/-- 10.6.1 differentiated in `ν`. -/
theorem order_deriv_rec {F FD : ℂ → ℂ} {z : ℂ}
    (hF : ∀ μ, HasDerivAt F (FD μ) μ) (hrec : ∀ μ, F (μ - 1) + F (μ + 1) = 2 * μ / z * F μ) (ν : ℂ) :
    FD (ν - 1) + FD (ν + 1) = 2 / z * F ν + 2 * ν / z * FD ν := by
  have h1 : HasDerivAt (fun μ => F (μ - 1) + F (μ + 1)) (FD (ν - 1) + FD (ν + 1)) ν := by
    have a := (hF (ν - 1)).comp ν ((hasDerivAt_id ν).sub_const 1)
    have b := (hF (ν + 1)).comp ν ((hasDerivAt_id ν).add_const 1)
    have := a.add b
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun μ => 2 * μ / z * F μ) (2 / z * F ν + 2 * ν / z * FD ν) ν := by
    have := (((hasDerivAt_id' ν).const_mul 2).div_const z).mul (hF ν)
    exact this.congr_deriv (by ring)
  rw [show (fun μ => F (μ - 1) + F (μ + 1)) = fun μ => 2 * μ / z * F μ from funext hrec] at h1
  exact h1.unique h2

theorem besselJD_rec {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    besselJD (ν - 1) z + besselJD (ν + 1) z = 2 / z * besselJ ν z + 2 * ν / z * besselJD ν z :=
  order_deriv_rec (F := fun μ => besselJ μ z) (hasDerivAt_besselJ_order hz)
    (fun μ => besselJ_rec_all μ hz) ν

theorem besselYD_rec {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    besselYD (ν - 1) z + besselYD (ν + 1) z = 2 / z * besselY ν z + 2 * ν / z * besselYD ν z :=
  order_deriv_rec (F := fun μ => besselY μ z) (hasDerivAt_besselY_order hz)
    (fun μ => besselY_rec_all μ hz) ν

/-- `Y_{−ν} = cos(νπ) Y_ν + sin(νπ) J_ν` for every `ν`. -/
theorem besselY_neg_all {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    besselY (-ν) z = cos (ν * π) * besselY ν z + sin (ν * π) * besselJ ν z := by
  have hoff : ∀ μ : ℂ, (∀ m : ℤ, μ ≠ m) →
      besselY (-μ) z - (cos (μ * π) * besselY μ z + sin (μ * π) * besselJ μ z) = 0 := by
    intro μ hμ
    have hs : sin (μ * π) ≠ 0 := (sin_mul_pi_ne_zero_iff μ).2 hμ
    rw [besselY_neg_of_not_int hμ, dlmf_10_2_3 hμ]
    have hcs := sin_sq_add_cos_sq (μ * π)
    field_simp
    linear_combination (-besselJ μ z) * hcs
  by_cases h : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := h
    have hc : Continuous fun μ : ℂ =>
        besselY (-μ) z - (cos (μ * π) * besselY μ z + sin (μ * π) * besselJ μ z) := by
      have hY := (dlmf_10_2_3_entire_nu hz).continuous
      have hJ := (dlmf_10_2_2_entire_nu hz).continuous
      exact (hY.comp continuous_neg).sub (((by fun_prop : Continuous fun μ : ℂ => cos (μ * π)).mul hY).add
        ((by fun_prop : Continuous fun μ : ℂ => sin (μ * π)).mul hJ))
    have := eq_of_eq_off_int hc hoff n
    linear_combination this
  · push Not at h
    linear_combination hoff ν h

/-- The reflection differentiated: `−Y′_{−ν} = −π sin(νπ)Y_ν + cos(νπ)Y′_ν + π cos(νπ)J_ν + sin(νπ)J′_ν`. -/
theorem besselYD_neg {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    -besselYD (-ν) z = -(π * sin (ν * π)) * besselY ν z + cos (ν * π) * besselYD ν z +
      π * cos (ν * π) * besselJ ν z + sin (ν * π) * besselJD ν z := by
  have h1 : HasDerivAt (fun μ => besselY (-μ) z) (besselYD (-ν) z * -1) ν :=
    (hasDerivAt_besselY_order hz (-ν)).comp ν (hasDerivAt_neg ν)
  have hc : HasDerivAt (fun μ : ℂ => cos (μ * π)) (-sin (ν * π) * π) ν := by
    simpa using ((hasDerivAt_id ν).mul_const (π : ℂ)).ccos
  have hs : HasDerivAt (fun μ : ℂ => sin (μ * π)) (cos (ν * π) * π) ν := by
    simpa using ((hasDerivAt_id ν).mul_const (π : ℂ)).csin
  have h2 := (hc.mul (hasDerivAt_besselY_order hz ν)).add (hs.mul (hasDerivAt_besselJ_order hz ν))
  rw [show (fun μ => besselY (-μ) z) = fun μ => cos (μ * π) * besselY μ z + sin (μ * π) * besselJ μ z
    from funext (besselY_neg_all hz)] at h1
  have := h1.unique h2
  linear_combination this

/-- **DLMF 10.15.5**: `∂J_ν/∂ν|_{ν=0} = (π/2)Y₀(z)`, `∂Y_ν/∂ν|_{ν=0} = −(π/2)J₀(z)`. -/
theorem dlmf_10_15_5 {z : ℂ} (hz : z ≠ 0) :
    deriv (fun ν => besselJ ν z) 0 = π / 2 * besselY 0 z ∧
      deriv (fun ν => besselY ν z) 0 = -(π / 2 * besselJ 0 z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  constructor
  · have h := dlmf_10_2_4 0 z
    simp only [Int.cast_zero, neg_zero, zpow_zero] at h
    rw [h]
    change besselJD 0 z = _
    field_simp
    ring
  · have h := besselYD_neg hz 0
    simp only [neg_zero, zero_mul, Complex.sin_zero, Complex.cos_zero, mul_zero, zero_mul,
      neg_zero, mul_one, zero_add, add_zero] at h
    change besselYD 0 z = _
    linear_combination -h / 2


/-- A two-step recurrence `R_{n+2} = ((n+1)/a)R_{n+1} − R_n + w_{n+1}/a` with `R_0 = 0`,
`R_1 = w_0/(2a)` is solved by the closed form `ordS a w`. -/
theorem eq_ordS {a : ℂ} (ha : a ≠ 0) (w R : ℕ → ℂ)
    (hw : ∀ k : ℕ, w k + w (k + 2) = ((k : ℂ) + 1) / a * w (k + 1))
    (h0 : R 0 = 0) (h1 : R 1 = w 0 / (2 * a))
    (hR : ∀ n : ℕ, R (n + 2) = ((n : ℂ) + 1) / a * R (n + 1) - R n + w (n + 1) / a) (n : ℕ) :
    R n = ordS a w n := by
  have key : ∀ n : ℕ, R n = ordS a w n ∧ R (n + 1) = ordS a w (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [h0, ordS_zero], by rw [h1, ordS_one]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hR, ordS_rec ha w hw, ih.1, ih.2]
  exact (key n).1

theorem besselJ_nat_rec {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    besselJ (k : ℂ) z + besselJ ((k + 2 : ℕ) : ℂ) z = ((k : ℂ) + 1) / (z / 2) * besselJ ((k + 1 : ℕ) : ℂ) z := by
  have h := besselJ_rec_all ((k + 1 : ℕ) : ℂ) hz
  rw [show ((k + 1 : ℕ) : ℂ) - 1 = k by push_cast; ring,
    show ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) by push_cast; ring] at h
  rw [h]; push_cast; field_simp

theorem besselY_nat_rec {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    besselY (k : ℂ) z + besselY ((k + 2 : ℕ) : ℂ) z = ((k : ℂ) + 1) / (z / 2) * besselY ((k + 1 : ℕ) : ℂ) z := by
  have h := besselY_rec_all ((k + 1 : ℕ) : ℂ) hz
  rw [show ((k + 1 : ℕ) : ℂ) - 1 = k by push_cast; ring,
    show ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) by push_cast; ring] at h
  rw [h]; push_cast; field_simp

/-- **DLMF 10.15.3**: `∂J_ν/∂ν|_{ν=n} = (π/2)Y_n(z) + n!/(2(½z)ⁿ) ∑_{k<n} (½z)^k J_k(z)/(k!(n−k))`. -/
theorem dlmf_10_15_3 {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    deriv (fun ν => besselJ ν z) n = π / 2 * besselY n z +
      n ! / (2 * (1 / 2 * z) ^ n) * ∑ k ∈ Finset.range n,
        (1 / 2 * z) ^ k * besselJ k z / (k ! * ((n : ℂ) - k)) := by
  have ha : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have h := eq_ordS ha (fun k => besselJ k z) (fun n => besselJD n z - π / 2 * besselY n z)
    (besselJ_nat_rec hz) ?_ ?_ ?_ n
  · change besselJD n z = _
    have e : ordS (z / 2) (fun k => besselJ k z) n = n ! / (2 * (1 / 2 * z) ^ n) *
        ∑ k ∈ Finset.range n, (1 / 2 * z) ^ k * besselJ k z / (k ! * ((n : ℂ) - k)) := by
      unfold ordS; rw [show z / 2 = 1 / 2 * z by ring]
    rw [← e, ← h]; ring
  · simp only [CharP.cast_eq_zero]
    have := (dlmf_10_15_5 hz).1
    change besselJD 0 z = _ at this
    rw [this]; ring
  · -- `R₁ = J₀/z`
    have hr := besselJD_rec hz 0
    have hy := dlmf_10_2_4 1 z
    simp only [zero_sub, zero_add, mul_zero, zero_div, Int.cast_one, zpow_one] at hr hy
    simp only [Nat.cast_one, Nat.cast_zero]
    rw [hy]
    linear_combination (norm := (field_simp; ring)) hr / 2
  · intro n
    have hr := besselJD_rec hz ((n + 1 : ℕ) : ℂ)
    have hy := besselY_nat_rec hz n
    rw [show ((n + 1 : ℕ) : ℂ) - 1 = n by push_cast; ring,
      show ((n + 1 : ℕ) : ℂ) + 1 = ((n + 2 : ℕ) : ℂ) by push_cast; ring] at hr
    push_cast at hr hy ⊢
    linear_combination (norm := (field_simp; ring)) hr - π / 2 * hy

/-- **DLMF 10.15.4**: `∂Y_ν/∂ν|_{ν=n} = −(π/2)J_n(z) + n!/(2(½z)ⁿ) ∑_{k<n} (½z)^k Y_k(z)/(k!(n−k))`. -/
theorem dlmf_10_15_4 {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    deriv (fun ν => besselY ν z) n = -(π / 2) * besselJ n z +
      n ! / (2 * (1 / 2 * z) ^ n) * ∑ k ∈ Finset.range n,
        (1 / 2 * z) ^ k * besselY k z / (k ! * ((n : ℂ) - k)) := by
  have ha : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h := eq_ordS ha (fun k => besselY k z) (fun n => besselYD n z + π / 2 * besselJ n z)
    (besselY_nat_rec hz) ?_ ?_ ?_ n
  · change besselYD n z = _
    have e : ordS (z / 2) (fun k => besselY k z) n = n ! / (2 * (1 / 2 * z) ^ n) *
        ∑ k ∈ Finset.range n, (1 / 2 * z) ^ k * besselY k z / (k ! * ((n : ℂ) - k)) := by
      unfold ordS; rw [show z / 2 = 1 / 2 * z by ring]
    rw [← e, ← h]; ring
  · simp only [CharP.cast_eq_zero]
    have := (dlmf_10_15_5 hz).2
    change besselYD 0 z = _ at this
    rw [this]; ring
  · -- `R₁ = Y₀/z`, using `Y′_{−1} = Y′_1 + πJ_1`
    have hr := besselYD_rec hz 0
    have hn := besselYD_neg hz 1
    simp only [zero_sub, zero_add, mul_zero, zero_div, one_mul, Complex.sin_pi,
      Complex.cos_pi] at hr hn
    simp only [Nat.cast_one, Nat.cast_zero]
    linear_combination (norm := (field_simp; ring)) hr / 2 + hn / 2
  · intro n
    have hr := besselYD_rec hz ((n + 1 : ℕ) : ℂ)
    have hj := besselJ_nat_rec hz n
    rw [show ((n + 1 : ℕ) : ℂ) - 1 = n by push_cast; ring,
      show ((n + 1 : ℕ) : ℂ) + 1 = ((n + 2 : ℕ) : ℂ) by push_cast; ring] at hr
    push_cast at hr hj ⊢
    linear_combination (norm := (field_simp; ring)) hr + π / 2 * hj


/-! ### 10.15.1, 10.15.2 -/

theorem besselCD_eq {ν : ℂ} (k : ℕ) (hs : ∀ m : ℕ, ν + k + 1 ≠ -m) :
    besselCD ν k = -((-1) ^ k / k ! * (digamma (ν + k + 1) / Gamma (ν + k + 1))) := by
  have h := ((hasDerivAt_inv_Gamma hs).comp ν
    (((hasDerivAt_id ν).add_const (k : ℂ)).add_const 1)).const_mul ((-1 : ℂ) ^ k / k !)
  have e : (fun μ => besselC μ k) = fun μ => (-1 : ℂ) ^ k / k ! * (Gamma (μ + k + 1))⁻¹ := by
    funext μ; rw [besselC]; field_simp
  have h2 := hasDerivAt_besselC ν k
  rw [e] at h2
  rw [h2.unique h]
  simp; ring

/-- **DLMF 10.15.1** (upper sign): `∂J_ν/∂ν = J_ν(z) ln(½z) − (½z)^ν ∑ (−1)^k ψ(k+1+ν)/Γ(k+1+ν) (¼z²)^k/k!`
(`ν ≠ −1, −2, …`). -/
theorem dlmf_10_15_1 {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ m : ℕ, ν ≠ -((m : ℂ) + 1)) :
    deriv (fun ν => besselJ ν z) ν = besselJ ν z * log (1 / 2 * z) -
      (1 / 2 * z) ^ ν * ∑' k : ℕ, (-1) ^ k * (digamma (k + 1 + ν) / Gamma (k + 1 + ν)) *
        (1 / 4 * z ^ 2) ^ k / k ! := by
  rw [(hasDerivAt_besselJ_nu ν hz).deriv, qser, pseries]
  have hterm : ∀ k : ℕ, besselCD ν k * (1 / 4 * z ^ 2) ^ k =
      -((-1) ^ k * (digamma (k + 1 + ν) / Gamma (k + 1 + ν)) * (1 / 4 * z ^ 2) ^ k / k !) := by
    intro k
    rw [besselCD_eq k (fun m h => hν (m + k) (by push_cast; linear_combination h))]
    rw [show ν + k + 1 = (k : ℂ) + 1 + ν by ring]
    ring
  rw [tsum_congr hterm, tsum_neg]
  ring

/-- **DLMF 10.15.1** (lower sign): `∂J_{−ν}/∂ν = −J_{−ν}(z) ln(½z) + (½z)^{−ν} ∑ (−1)^k ψ(k+1−ν)/Γ(k+1−ν)
(¼z²)^k/k!` (`ν ≠ 1, 2, …`). -/
theorem dlmf_10_15_1_neg {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ m : ℕ, -ν ≠ -((m : ℂ) + 1)) :
    deriv (fun ν => besselJ (-ν) z) ν = -(besselJ (-ν) z * log (1 / 2 * z)) +
      (1 / 2 * z) ^ (-ν) * ∑' k : ℕ, (-1) ^ k * (digamma (k + 1 - ν) / Gamma (k + 1 - ν)) *
        (1 / 4 * z ^ 2) ^ k / k ! := by
  have h := ((hasDerivAt_besselJ_order hz (-ν)).comp ν (hasDerivAt_neg ν))
  rw [show deriv (fun ν => besselJ (-ν) z) ν = besselJD (-ν) z * -1 from h.deriv]
  have e := dlmf_10_15_1 hz hν
  change besselJD (-ν) z = _ at e
  rw [e]
  simp only [sub_eq_add_neg]
  ring

/-- **DLMF 10.15.2** (`ν ∉ ℤ`): `∂Y_ν/∂ν = cot(νπ)(∂J_ν/∂ν − πY_ν) − csc(νπ) ∂J_{−ν}/∂ν − πJ_ν`. -/
theorem dlmf_10_15_2 {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ n : ℤ, ν ≠ n) :
    deriv (fun ν => besselY ν z) ν =
      Complex.cot (ν * π) * (deriv (fun ν => besselJ ν z) ν - π * besselY ν z) -
        1 / sin (ν * π) * deriv (fun ν => besselJ (-ν) z) ν - π * besselJ ν z := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  set U : Set ℂ := {μ | sin (μ * π) ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hev : (fun μ => besselY μ z) =ᶠ[𝓝 ν]
      fun μ => (besselJ μ z * cos (μ * π) - besselJ (-μ) z) / sin (μ * π) := by
    filter_upwards [hU.mem_nhds hs] with μ hμ
    exact dlmf_10_2_3 (fun n h => hμ (by rw [h]; exact sin_int_mul_pi n)) z
  have hJn : HasDerivAt (fun μ => besselJ (-μ) z) (deriv (fun ν => besselJ (-ν) z) ν) ν :=
    (((hasDerivAt_besselJ_order hz (-ν)).comp ν (hasDerivAt_neg ν))).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun μ : ℂ => cos (μ * π)) (-sin (ν * π) * π) ν := by
    simpa using ((hasDerivAt_id ν).mul_const (π : ℂ)).ccos
  have hsn : HasDerivAt (fun μ : ℂ => sin (μ * π)) (cos (ν * π) * π) ν := by
    simpa using ((hasDerivAt_id ν).mul_const (π : ℂ)).csin
  have hf := (((hasDerivAt_besselJ_order hz ν).mul hc).sub hJn).div hsn hs
  rw [(hf.congr_of_eventuallyEq hev).deriv, (hasDerivAt_besselJ_order hz ν).deriv,
    Complex.cot_eq_cos_div_sin, dlmf_10_2_3 hν]
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring_nf

end Azurite.DLMF
