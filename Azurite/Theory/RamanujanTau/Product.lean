/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.RamanujanTau.Basic
public import Azurite.Theory.RamanujanTau.Jacobi
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

@[expose] public section

/-!
# `τ` from the product `q ∏ (1 - q ^ n) ^ 24`

* **`coeff_X_mul_qPoch_pow`**: `τ(m)` is the coefficient of `q ^ m` in
  `q ∏_{i < M} (1 - q ^ (i + 1)) ^ 24` for `m ≤ M + 1`.

From Mathlib's `Δ(z) = q ∏' (1 - q ^ (n + 1)) ^ 24` and its pentagonal number theorem
(`∏' (1 - x ^ (n + 1)) = ∑ p(n) x ^ n` for `‖x‖ < 1`, `p` the coefficients of
`PowerSeries.pentagonalSeries`): Cauchy products give `Δ(z) = ∑ c(m) q ^ m` with `c` the
coefficients of `X · pentagonalSeries ^ 24`, so `c(m) = τ(m)` by uniqueness of q-expansions;
and `pentagonalSeries` agrees with `(q; q)_M` below degree `M + 1`.

* **`coeff_jacobiSum_pow`**: with Jacobi's identity (`X_pow_dvd_jacobiSum_pow_sub`),
  `τ(m + 1)` is the coefficient of `q ^ m` in `J_K ^ 8` when `C(K + 1, 2) > m`.
-/

namespace Azurite.RamanujanTau

open PowerSeries UpperHalfPlane ModularForm
open scoped Real

/-- `∑ (f g)ₙ xⁿ = (∑ fₙ xⁿ)(∑ gₙ xⁿ)` for norm-summable series, and the product series is
norm-summable. -/
theorem hasSum_coeff_mul {f g : PowerSeries ℂ} {x A B : ℂ}
    (hf : HasSum (fun n => coeff n f * x ^ n) A) (hg : HasSum (fun n => coeff n g * x ^ n) B)
    (hf' : Summable fun n => ‖coeff n f * x ^ n‖) (hg' : Summable fun n => ‖coeff n g * x ^ n‖) :
    HasSum (fun n => coeff n (f * g) * x ^ n) (A * B) ∧
      Summable fun n => ‖coeff n (f * g) * x ^ n‖ := by
  have key : ∀ n, coeff n (f * g) * x ^ n = ∑ kl ∈ Finset.antidiagonal n,
      (coeff kl.1 f * x ^ kl.1) * (coeff kl.2 g * x ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg'
  simp only [← key] at hs
  refine ⟨?_, hs⟩
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg'
  simp only [← key, hf.tsum_eq, hg.tsum_eq] at ht
  rw [ht]
  exact hs.of_norm.hasSum

theorem norm_coeff_pentagonalSeries_le (n : ℕ) : ‖coeff n (pentagonalSeries ℂ)‖ ≤ 1 := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    simp
  · simp [coeff_pentagonalSeries_eq_zero ℂ hn]

/-- For `‖x‖ < 1`: `∑ pₙ xⁿ` sums to `∏' (1 - x ^ (n + 1))`, norm-summably. -/
theorem hasSum_pentagonalSeries {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n => coeff n (pentagonalSeries ℂ) * x ^ n) (∏' n : ℕ, (1 - x ^ (n + 1))) ∧
      Summable fun n => ‖coeff n (pentagonalSeries ℂ) * x ^ n‖ := by
  refine ⟨?_, ?_⟩
  · rw [← eulerFunction_eq_tprod hx]
    exact hasSum_eulerFunction_pentagonalSeries hx
  · refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_coeff_pentagonalSeries_le n)

theorem hasSum_pow {f : PowerSeries ℂ} {x A : ℂ} (hf : HasSum (fun n => coeff n f * x ^ n) A)
    (hf' : Summable fun n => ‖coeff n f * x ^ n‖) (k : ℕ) :
    HasSum (fun n => coeff n (f ^ k) * x ^ n) (A ^ k) ∧
      Summable fun n => ‖coeff n (f ^ k) * x ^ n‖ := by
  induction k with
  | zero =>
    have h : (fun n => coeff n (f ^ 0) * x ^ n) = fun n => if n = 0 then 1 else 0 := by
      funext n; rcases n with _ | n <;> simp [coeff_one]
    refine ⟨by rw [h, pow_zero]; exact hasSum_ite_eq 0 1,
      summable_of_ne_finset_zero (s := {0}) fun n hn => ?_⟩
    simp only [Finset.mem_singleton] at hn
    simp [coeff_one, hn]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hasSum_coeff_mul ih.1 hf ih.2 hf'

theorem hasSum_X (x : ℂ) : HasSum (fun n => coeff n (X : PowerSeries ℂ) * x ^ n) x ∧
    Summable fun n => ‖coeff n (X : PowerSeries ℂ) * x ^ n‖ := by
  have h : (fun n => coeff n (X : PowerSeries ℂ) * x ^ n) = fun n => if n = 1 then x else 0 := by
    funext n; rcases n with _ | _ | n <;> simp [coeff_X]
  refine ⟨by rw [h]; exact hasSum_ite_eq 1 x,
    summable_of_ne_finset_zero (s := {1}) fun n hn => ?_⟩
  simp only [Finset.mem_singleton] at hn
  simp [coeff_X, hn]

/-- `Δ(z) = ∑ c(m) q ^ m`, `c` the coefficients of `X · pentagonalSeries ^ 24`. -/
theorem hasSum_discriminant_pentagonal (z : ℍ) :
    HasSum (fun m => coeff m (X * pentagonalSeries ℂ ^ 24) * Function.Periodic.qParam 1 z ^ m)
      (ModularForm.discriminant z) := by
  have hq : ‖Function.Periodic.qParam 1 (z : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  obtain ⟨h1, h1'⟩ := hasSum_pentagonalSeries hq
  obtain ⟨h2, h2'⟩ := hasSum_pow h1 h1' 24
  have h3 := (hasSum_coeff_mul (hasSum_X _).1 h2 (hasSum_X _).2 h2').1
  rw [discriminant_eq_q_prod]
  convert h3 using 2
  have hm := multipliable_one_sub_pow hq
  exact hm.tprod_pow 24

/-- `X · pentagonalSeries ^ 24` has the coefficients `τ(m)` (over `ℂ`). -/
theorem coeff_X_mul_pentagonalSeries_pow_complex (m : ℕ) :
    coeff m ((X : PowerSeries ℂ) * pentagonalSeries ℂ ^ 24) = (ramanujanTau m : ℂ) := by
  rw [ramanujanTau_eq_coeff, ← CuspForm.coe_discriminant]
  refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := CuspForm.discriminant) (c := fun m => coeff m ((X : PowerSeries ℂ) *
      pentagonalSeries ℂ ^ 24)) (fun z => ?_) m
  simpa [smul_eq_mul] using hasSum_discriminant_pentagonal z

theorem pentagonalSeries_complex :
    pentagonalSeries ℂ = PowerSeries.map (Int.castRingHom ℂ) (pentagonalSeries ℤ) := by
  ext n
  rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [Int.coe_negOnePow]
  · simp [coeff_pentagonalSeries_eq_zero _ hn]

/-- **`X · pentagonalSeries ^ 24` has the coefficients `τ(m)`.** -/
theorem coeff_X_mul_pentagonalSeries_pow (m : ℕ) :
    coeff m (X * pentagonalSeries ℤ ^ 24) = ramanujanTau m := by
  have h := coeff_X_mul_pentagonalSeries_pow_complex m
  rw [pentagonalSeries_complex, ← map_pow, ← map_X (Int.castRingHom ℂ), ← map_mul,
    coeff_map, eq_intCast] at h
  exact_mod_cast h

/-- `(q; q)_M` agrees with `pentagonalSeries` below degree `M + 1`. -/
theorem coeff_qPoch (M j : ℕ) (hj : j ≤ M) :
    coeff j ((qPoch M : Polynomial ℤ) : PowerSeries ℤ) = coeff j (pentagonalSeries ℤ) := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (coeff_prod_one_sub_X_pow_eventually_eq ℤ j)
  set K := max M (s₀.sup id + 1)
  have hsub : s₀ ⊆ Finset.range K := fun i hi => Finset.mem_range.2
    (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _))
  have h1 := hs₀ _ hsub
  have h2 : ((qPoch K : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ n ∈ Finset.range K, (1 - X ^ (n + 1) : PowerSeries ℤ) := by
    have := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (fun i => (1 - Polynomial.X ^ (i + 1) : Polynomial ℤ)) (Finset.range K)
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X] at this
    rw [qPoch]
    exact this
  have h3 := X_pow_dvd_qPoch_sub (le_max_left M (s₀.sup id + 1))
  obtain ⟨c, hc⟩ := h3
  have h4 : (qPoch M).coeff j = (qPoch K).coeff j := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff j) hc
    simp [Polynomial.coeff_X_pow_mul', show ¬(M + 1 ≤ j) by omega] at this
    linarith
  rw [Polynomial.coeff_coe, h4, ← Polynomial.coeff_coe, h2, h1]

/-- **`τ(m)` is the coefficient of `q ^ m` in `q (q; q)_M ^ 24`** for `m ≤ M + 1`. -/
theorem coeff_X_mul_qPoch_pow {m M : ℕ} (hm : m ≤ M + 1) :
    (Polynomial.X * qPoch M ^ 24).coeff m = ramanujanTau m := by
  have hd : (X : PowerSeries ℤ) ^ (M + 1) ∣
      ((qPoch M : Polynomial ℤ) : PowerSeries ℤ) - pentagonalSeries ℤ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, coeff_qPoch M j (by omega), sub_self]
  have hd2 : (X : PowerSeries ℤ) ^ (M + 1 + 1) ∣
      X * ((qPoch M : Polynomial ℤ) : PowerSeries ℤ) ^ 24 - X * pentagonalSeries ℤ ^ 24 := by
    rw [pow_succ', ← mul_sub]
    exact mul_dvd_mul_left _ (hd.trans (sub_dvd_pow_sub_pow _ _ 24))
  rw [PowerSeries.X_pow_dvd_iff] at hd2
  have := hd2 m (by omega)
  rw [map_sub, sub_eq_zero, coeff_X_mul_pentagonalSeries_pow] at this
  rw [← this, ← Polynomial.coeff_coe]
  simp [Polynomial.coe_pow]

/-- **`τ(m + 1)` is the coefficient of `q ^ m` in `J_K ^ 8`** (Jacobi's identity), for
`C(K + 1, 2) > m`. -/
theorem coeff_jacobiSum_pow {m K : ℕ} (hK : m + 1 ≤ (K + 1).choose 2) :
    (jacobiSum K ^ 8).coeff m = ramanujanTau (m + 1) := by
  have h := X_pow_dvd_jacobiSum_pow_sub (n := m) hK
  obtain ⟨c, hc⟩ := h
  have h2 := congrArg (fun p : Polynomial ℤ => p.coeff m) hc
  simp [Polynomial.coeff_X_pow_mul', show ¬(m + 1 ≤ m) by omega] at h2
  rw [sub_eq_zero.1 h2, ← coeff_X_mul_qPoch_pow (M := m) (by omega), Polynomial.coeff_X_mul]

end Azurite.RamanujanTau
