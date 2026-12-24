/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Asymp

@[expose] public section

/-!
# DLMF 10.18.19: `N_ν²` for large argument

From 10.18.10, `F = x²N² + (x² − ν²)M²` has `F′ = 2xM²` (`hasDerivAt_besselF`). Integrating the
expansion 10.18.17 of `2xM²` from `∞` (`abs_le_of_deriv_tail`), with `F − 4x/π → 0` from the
leading terms, gives the expansion of `N²`. Its coefficients are those of 10.18.19–10.18.20
(`besselN2_sum_identity`).
-/

open Complex Filter Topology Set Asymptotics
open scoped Real

namespace Azurite.DLMF

/-- `F = x²N² + (x² − ν²)M²`. -/
noncomputable def besselF (ν x : ℝ) : ℝ := x ^ 2 * besselQ ν x + (x ^ 2 - ν ^ 2) * besselP ν x

/-- `F′ = 2xM²` (from 10.18.10). -/
theorem hasDerivAt_besselF (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselF ν) (2 * x * besselP ν x) x := by
  have h := (((hasDerivAt_id x).fun_pow 2).fun_mul (hasDerivAt_besselQ ν hx)).fun_add
    ((((hasDerivAt_id x).fun_pow 2).fun_sub (hasDerivAt_const x (ν ^ 2))).fun_mul (hasDerivAt_besselP ν hx))
  convert h using 1
  · funext y; simp [besselF]
  · simp only [id, Nat.cast_ofNat]
    have := hx.ne'
    field_simp
    ring

/-- The algebraic identity behind 10.18.19. -/
theorem besselN2_sum_identity (ν : ℝ) {x : ℝ} (hx : x ≠ 0) (K : ℕ) :
    2 - 2 / x * (∑ k ∈ Finset.range K, besselM2CoeffR ν (k + 1) /
        (4 ^ (k + 1) * (2 * k + 1)) * (x ^ (2 * k + 1))⁻¹) -
      (1 - ν ^ 2 / x ^ 2) * (∑ k ∈ Finset.range (K + 1), besselM2CoeffR ν k / (2 * x) ^ (2 * k)) -
      ∑ k ∈ Finset.range (K + 1), besselN2CoeffR ν k / (2 * x) ^ (2 * k) =
    ν ^ 2 * besselM2CoeffR ν K / ((2 * x) ^ (2 * K) * x ^ 2) := by
  induction K with
  | zero =>
    simp [besselN2CoeffR, besselM2CoeffR]
    field_simp
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := K + 1),
      Finset.sum_range_succ (n := K + 1)]
    have hrel := besselN2CoeffR_rel ν K
    have h1 : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
    rw [hrel]
    set S1 := ∑ k ∈ Finset.range K, besselM2CoeffR ν (k + 1) / (4 ^ (k + 1) * (2 * k + 1)) *
      (x ^ (2 * k + 1))⁻¹
    set S2 := ∑ k ∈ Finset.range (K + 1), besselM2CoeffR ν k / (2 * x) ^ (2 * k)
    set S3 := ∑ k ∈ Finset.range (K + 1), besselN2CoeffR ν k / (2 * x) ^ (2 * k)
    set d0 := besselM2CoeffR ν K
    set d1 := besselM2CoeffR ν (K + 1)
    have ih' : S3 = 2 - 2 / x * S1 - (1 - ν ^ 2 / x ^ 2) * S2 -
        ν ^ 2 * d0 / ((2 * x) ^ (2 * K) * x ^ 2) := by linarith
    rw [ih']
    have h4 : (4 : ℝ) ^ (K + 1) = 2 ^ (2 * K + 2) := by
      rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul]; norm_num
    rw [h4]
    simp only [mul_pow, pow_add, pow_mul]
    field_simp
    ring

/-- The antiderivative part `G(x) = ∑_{k<K} d_{k+1}/(4^{k+1}(2k+1)) x^{−(2k+1)}`. -/
noncomputable def besselGX (ν : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, besselM2CoeffR ν (k + 1) / (4 ^ (k + 1) * (2 * k + 1)) *
    (x ^ (2 * k + 1))⁻¹

theorem hasDerivAt_besselGX (ν : ℝ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselGX ν K)
      (-∑ k ∈ Finset.range K, besselM2CoeffR ν (k + 1) / (2 * x) ^ (2 * (k + 1))) x := by
  have h := HasDerivAt.fun_sum (u := Finset.range K) (x := x)
    (A := fun k y => besselM2CoeffR ν (k + 1) / (4 ^ (k + 1) * (2 * k + 1)) * (y ^ (2 * k + 1))⁻¹)
    (fun k _ => ((hasDerivAt_pow (2 * k + 1) x).inv (pow_ne_zero _ hx.ne')).const_mul _)
  convert h using 1
  · rfl
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h4 : (4 : ℝ) ^ (k + 1) = 2 ^ (2 * (k + 1)) := by rw [pow_mul]; norm_num
  rw [h4, mul_pow]
  have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have := hx.ne'
  push_cast
  field_simp
  ring

theorem besselP_eq_besselM_sq (ν x : ℝ) : besselP ν x = besselM ν x ^ 2 := by
  rw [besselP, besselM_sq]

theorem besselQ_eq_besselN_sq (ν x : ℝ) : besselQ ν x = besselN ν x ^ 2 := by
  rw [besselQ, besselN_sq]

/-- **DLMF 10.18.19** (with 10.18.20 for the coefficients): `N_ν(x)² = (2/(πx)) ∑_{k≤K}
e_k/(2x)^{2k} + O(x^{−2K−3})`, `e_k = besselN2CoeffR ν k`, all real `ν`. -/
theorem dlmf_10_18_19 (ν : ℝ) (K : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x →
    |besselN ν x ^ 2 - 2 / (π * x) *
      ∑ k ∈ Finset.range (K + 1), besselN2CoeffR ν k / (2 * x) ^ (2 * k)| ≤
        C / x ^ (2 * K + 3) := by
  have hπ := Real.pi_pos
  obtain ⟨C1, R1, hR1, h1⟩ := dlmf_10_18_17 ν (K + 1)
  obtain ⟨C2, R2, hR2, h2⟩ := dlmf_10_18_17 ν 1
  obtain ⟨C3, R3, hR3, h3⟩ := besselN_sq_leading ν
  set R := max (max R1 R2) R3
  have hR : 1 ≤ R := hR1.trans ((le_max_left _ _).trans (le_max_left _ _))
  set S : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (K + 1), besselM2CoeffR ν k / (2 * x) ^ (2 * k)
  set hf : ℝ → ℝ := fun x => besselF ν x - 4 / π * x + 4 / π * besselGX ν K x
  -- the remainder of `(πx/2)M²`
  have hε : ∀ x, R ≤ x → |π / 2 * x * besselP ν x - S x| ≤ π / 2 * |C1| / x ^ (2 * K + 2) := by
    intro x hx
    have hx1 : 1 ≤ x := hR.trans hx
    have hx0 : 0 < x := by linarith
    have hb := h1 x ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
    rw [← besselP_eq_besselM_sq] at hb
    rw [show π / 2 * x * besselP ν x - S x =
      π / 2 * x * (besselP ν x - 2 / (π * x) * S x) by field_simp, abs_mul,
      abs_of_pos (by positivity : 0 < π / 2 * x)]
    calc π / 2 * x * |besselP ν x - 2 / (π * x) * S x| ≤ π / 2 * x * (|C1| / x ^ (2 * (K + 1) + 1)) := by
          gcongr; exact hb.trans (by gcongr; exact le_abs_self _)
      _ = _ := by rw [show 2 * (K + 1) + 1 = 2 * K + 2 + 1 by ring, pow_succ]; field_simp
  -- `h′ = (4/π)((πx/2)M² − S)`
  have hd : ∀ x, R ≤ x → HasDerivAt hf (4 / π * (π / 2 * x * besselP ν x - S x)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h := ((hasDerivAt_besselF ν hx0).sub ((hasDerivAt_id x).const_mul (4 / π))).add
      ((hasDerivAt_besselGX ν K hx0).const_mul (4 / π))
    convert h using 1
    · funext y; simp only [hf, Pi.add_apply, Pi.sub_apply, id]
    simp only [S, mul_one]
    rw [Finset.sum_range_succ', show besselM2CoeffR ν 0 = 1 from rfl]
    field_simp
    ring
  -- `h → 0`
  have hlim : Tendsto hf atTop (𝓝 0) := by
    set A : ℝ := 2 / π * |C3| + |C2| + ν ^ 2 * (2 / π * (1 + π / 2 * |C2|)) +
      4 / π * ∑ k ∈ Finset.range K, |besselM2CoeffR ν (k + 1) / (4 ^ (k + 1) * (2 * k + 1))|
    have hb : ∀ x, R ≤ x → |hf x| ≤ A / x := by
      intro x hx
      have hx1 : 1 ≤ x := hR.trans hx
      have hx0 : 0 < x := by linarith
      have hN := h3 x ((le_max_right _ _).trans hx)
      have hM := h2 x ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
      simp only [Finset.sum_range_one, pow_zero, mul_zero, div_one,
        show besselM2CoeffR ν 0 = 1 from rfl, mul_one] at hM
      rw [← besselP_eq_besselM_sq] at hM
      rw [← besselQ_eq_besselN_sq] at hN
      have hM' : |π / 2 * x * besselP ν x - 1| ≤ π / 2 * |C2| / x ^ 2 := by
        rw [show π / 2 * x * besselP ν x - 1 = π / 2 * x * (besselP ν x - 2 / (π * x)) by
          field_simp, abs_mul, abs_of_pos (by positivity : 0 < π / 2 * x)]
        calc π / 2 * x * |besselP ν x - 2 / (π * x)| ≤ π / 2 * x * (|C2| / x ^ 3) := by
              gcongr; exact hM.trans (by gcongr; exact le_abs_self _)
          _ = _ := by field_simp
      have hP0 : 0 ≤ besselP ν x := by rw [besselP]; positivity
      have hPb : besselP ν x ≤ 2 / π * (1 + π / 2 * |C2|) / x := by
        have := (abs_le.mp hM').2
        rw [le_div_iff₀ hx0]
        have hx2 : π / 2 * |C2| / x ^ 2 ≤ π / 2 * |C2| := div_le_self (by positivity)
          (one_le_pow₀ hx1)
        have : π / 2 * (x * besselP ν x) ≤ 1 + π / 2 * |C2| := by nlinarith
        calc besselP ν x * x = 2 / π * (π / 2 * (x * besselP ν x)) := by field_simp
          _ ≤ 2 / π * (1 + π / 2 * |C2|) := by gcongr
      have hG : |besselGX ν K x| ≤ (∑ k ∈ Finset.range K,
          |besselM2CoeffR ν (k + 1) / (4 ^ (k + 1) * (2 * k + 1))|) / x := by
        rw [besselGX, Finset.sum_div]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have hi : (x ^ (2 * k + 1))⁻¹ ≤ x⁻¹ :=
          inv_anti₀ hx0 (le_self_pow₀ hx1 (by omega))
        rw [abs_mul, abs_inv, abs_of_pos (pow_pos hx0 _), div_eq_mul_inv (|_|) x]
        gcongr
      have e : hf x = 2 / π * x * (π / 2 * x * besselQ ν x - 1) +
          2 / π * x * (π / 2 * x * besselP ν x - 1) - ν ^ 2 * besselP ν x +
            4 / π * besselGX ν K x := by
        simp only [hf, besselF]; field_simp; ring
      rw [e]
      have t1 : |2 / π * x * (π / 2 * x * besselQ ν x - 1)| ≤ 2 / π * |C3| / x := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / π * x)]
        calc 2 / π * x * |π / 2 * x * besselQ ν x - 1| ≤ 2 / π * x * (|C3| / x ^ 2) := by
              gcongr; exact hN.trans (by gcongr; exact le_abs_self _)
          _ = _ := by field_simp
      have t2 : |2 / π * x * (π / 2 * x * besselP ν x - 1)| ≤ |C2| / x := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / π * x)]
        calc 2 / π * x * |π / 2 * x * besselP ν x - 1| ≤ 2 / π * x * (π / 2 * |C2| / x ^ 2) := by
              gcongr
          _ = _ := by field_simp
      have t3 : |ν ^ 2 * besselP ν x| ≤ ν ^ 2 * (2 / π * (1 + π / 2 * |C2|)) / x := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ν), abs_of_nonneg hP0, mul_div_assoc]
        gcongr
      have t4 : |4 / π * besselGX ν K x| ≤ 4 / π * (∑ k ∈ Finset.range K,
          |besselM2CoeffR ν (k + 1) / (4 ^ (k + 1) * (2 * k + 1))|) / x := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / π), mul_div_assoc]
        gcongr
      calc _ ≤ |2 / π * x * (π / 2 * x * besselQ ν x - 1)| +
            |2 / π * x * (π / 2 * x * besselP ν x - 1)| + |ν ^ 2 * besselP ν x| +
            |4 / π * besselGX ν K x| := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
              (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ _ := by
            have := add_le_add (add_le_add (add_le_add t1 t2) t3) t4
            refine this.trans (le_of_eq ?_)
            simp only [A]; ring
    have hA : Tendsto (fun x : ℝ => A / x) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat A
      |>.comp tendsto_id |> fun _ => (tendsto_const_nhds.div_atTop tendsto_id)
    refine squeeze_zero_norm' ?_ hA
    filter_upwards [eventually_ge_atTop R] with x hx
    rw [Real.norm_eq_abs]; exact hb x hx
  -- the tail bound
  have htail := abs_le_of_deriv_tail (h := hf) (m := 2 * K) (C := 2 * |C1|)
    (by linarith : (0 : ℝ) < R) hd (fun t ht => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / π)]
      calc 4 / π * |π / 2 * t * besselP ν t - S t| ≤ 4 / π * (π / 2 * |C1| / t ^ (2 * K + 2)) := by
            gcongr; exact hε t ht
        _ = _ := by field_simp; ring) hlim
  set D := ν ^ 2 * |besselM2CoeffR ν K| + π * |C1| + (1 + ν ^ 2) * (π / 2 * |C1|)
  refine ⟨2 / π * D, R, hR, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hR.trans hx
  have hx0 : 0 < x := by linarith
  have hT := htail x hx
  have hE := hε x hx
  have hid := besselN2_sum_identity ν hx0.ne' K
  set Se := ∑ k ∈ Finset.range (K + 1), besselN2CoeffR ν k / (2 * x) ^ (2 * k)
  have hGX : besselGX ν K x = ∑ k ∈ Finset.range K, besselM2CoeffR ν (k + 1) /
      (4 ^ (k + 1) * (2 * k + 1)) * (x ^ (2 * k + 1))⁻¹ := rfl
  rw [← hGX] at hid
  have hQ : π / 2 * x * besselQ ν x - Se = ν ^ 2 * besselM2CoeffR ν K / ((2 * x) ^ (2 * K) * x ^ 2) +
      π / (2 * x) * hf x - (1 - ν ^ 2 / x ^ 2) * (π / 2 * x * besselP ν x - S x) := by
    rw [← hid]
    simp only [hf, besselF, S]
    field_simp
    ring
  have hxK : x ^ (2 * K) ≤ (2 * x) ^ (2 * K) := pow_le_pow_left₀ hx0.le (by linarith) _
  have b1 : |ν ^ 2 * besselM2CoeffR ν K / ((2 * x) ^ (2 * K) * x ^ 2)| ≤
      ν ^ 2 * |besselM2CoeffR ν K| / x ^ (2 * K + 2) := by
    have hpos : 0 < (2 * x) ^ (2 * K) * x ^ 2 := by positivity
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ν), abs_of_pos hpos]
    calc ν ^ 2 * |besselM2CoeffR ν K| / ((2 * x) ^ (2 * K) * x ^ 2) ≤
        ν ^ 2 * |besselM2CoeffR ν K| / (x ^ (2 * K) * x ^ 2) := by gcongr
      _ = _ := by rw [pow_add]
  have b2 : |π / (2 * x) * hf x| ≤ π * |C1| / x ^ (2 * K + 2) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / (2 * x))]
    calc π / (2 * x) * |hf x| ≤ π / (2 * x) * (2 * |C1| / ((↑(2 * K) + 1) * x ^ (2 * K + 1))) := by
          gcongr
      _ ≤ π / (2 * x) * (2 * |C1| / x ^ (2 * K + 1)) := by
          gcongr
          have : (0 : ℝ) ≤ (2 * K : ℕ) := Nat.cast_nonneg _
          have hp := pow_pos hx0 (2 * K + 1)
          nlinarith
      _ = π * |C1| / x ^ (2 * K + 2) := by rw [pow_succ]; field_simp; ring
  have b3 : |(1 - ν ^ 2 / x ^ 2) * (π / 2 * x * besselP ν x - S x)| ≤
      (1 + ν ^ 2) * (π / 2 * |C1|) / x ^ (2 * K + 2) := by
    rw [abs_mul, mul_div_assoc]
    have h1 : |1 - ν ^ 2 / x ^ 2| ≤ 1 + ν ^ 2 := by
      have : ν ^ 2 / x ^ 2 ≤ ν ^ 2 := div_le_self (sq_nonneg ν) (one_le_pow₀ hx1)
      have : 0 ≤ ν ^ 2 / x ^ 2 := by positivity
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ν]
    calc |1 - ν ^ 2 / x ^ 2| * |π / 2 * x * besselP ν x - S x| ≤
        (1 + ν ^ 2) * (π / 2 * |C1| / x ^ (2 * K + 2)) :=
          mul_le_mul h1 hE (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmain : |π / 2 * x * besselQ ν x - Se| ≤ D / x ^ (2 * K + 2) := by
    rw [hQ]
    calc _ ≤ |ν ^ 2 * besselM2CoeffR ν K / ((2 * x) ^ (2 * K) * x ^ 2)| +
          |π / (2 * x) * hf x| + |(1 - ν ^ 2 / x ^ 2) * (π / 2 * x * besselP ν x - S x)| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
          have := add_le_add (add_le_add b1 b2) b3
          refine this.trans (le_of_eq ?_)
          simp only [D]; ring
  rw [← besselQ_eq_besselN_sq, show besselQ ν x - 2 / (π * x) * Se =
      2 / (π * x) * (π / 2 * x * besselQ ν x - Se) by field_simp, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / (π * x))]
  calc 2 / (π * x) * |π / 2 * x * besselQ ν x - Se| ≤ 2 / (π * x) * (D / x ^ (2 * K + 2)) := by
        gcongr
    _ = 2 / π * D / x ^ (2 * K + 3) := by rw [show 2 * K + 3 = 2 * K + 2 + 1 by ring, pow_succ]; field_simp; ring

end Azurite.DLMF
