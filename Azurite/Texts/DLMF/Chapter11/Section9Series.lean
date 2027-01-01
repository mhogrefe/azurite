/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section9

@[expose] public section

/-!
# DLMF §11.9(ii) Lommel functions: expansions in series of Bessel functions

* `dlmf_11_9_7`: `μ ± ν ≠ −1, −3, …` and `μ ≠ −1, −2, …`. The page asks for `μ ± ν ≠ −1, −2, −3, …`; this does not exclude the poles of `Γ(k + μ + 1)`
  (`μ = −1`, `ν = ½`), and the even values need not be excluded.
* `dlmf_11_9_8`: `μ ± ν ≠ −1, −3, …`.

Both double series converge absolutely (`hasSum_of_antidiagonal`), and the coefficients satisfy the recurrence of 11.9.3 (`eq_lommelC`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- Rearrangement of a double series with terms `O(r^k/k!·r^j/j!)` by diagonals. -/
theorem hasSum_of_antidiagonal {T : ℕ → ℕ → ℂ} {B r : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hT : ∀ k j, ‖T k j‖ ≤ B * (r ^ k / k !) * (r ^ j / j !)) {R D : ℕ → ℂ}
    {A : ℂ} (hR : ∀ k, HasSum (T k) (R k)) (hD : ∀ m, ∑ k ∈ Finset.range (m + 1), T k (m - k) = D m) (hA : HasSum D A) : HasSum R A := by
  have he := Real.summable_pow_div_factorial r
  have hs : Summable fun p : ℕ × ℕ => T p.1 p.2 :=
    Summable.of_norm_bounded ((he.mul_left B).mul_of_nonneg he (fun k => by positivity) fun k => by positivity) fun p => hT p.1 p.2
  have h1 := hs.hasSum.prod_fiberwise hR
  have h2 := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff).2 hs.hasSum
  have h3 : HasSum D (∑' p : ℕ × ℕ, T p.1 p.2) := by
    refine (h2.sigma fun m => hasSum_fintype _).congr_fun fun m => ?_
    rw [← hD m, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ T m]
    exact (Finset.sum_coe_sort (Finset.antidiagonal m) fun p : ℕ × ℕ => T p.1 p.2).symm
  rwa [hA.unique h3]

/-- The recurrence of the coefficients of `s_{μ,ν}` determines them. -/
theorem eq_lommelC {μ ν : ℂ} (h : LommelReg μ ν) {E : ℕ → ℂ} (h0 : ((μ + 1) ^ 2 - ν ^ 2) * E 0 = 1)
    (hE : ∀ m : ℕ, ((μ + 1 + 2 * ((m + 1 : ℕ) : ℂ)) ^ 2 - ν ^ 2) * E (m + 1) = -4 * E m) (m : ℕ) : E m = lommelC μ ν m := by
  induction m with
  | zero =>
    have h1 := h.factor_ne 0
    rw [Nat.cast_zero, mul_zero, add_zero] at h1
    exact mul_left_cancel₀ h1 (h0.trans (lommelC_zero h).symm)
  | succ m ih =>
    have h1 := h.factor_ne (m + 1)
    rw [show μ + 2 * ((m + 1 : ℕ) : ℂ) + 1 = μ + 1 + 2 * ((m + 1 : ℕ) : ℂ) by ring] at h1
    exact mul_left_cancel₀ h1 (by rw [hE, lommelC_rec h, ih])

/-- `1/(w + 2k)` is bounded. -/
theorem exists_inv_add_two_mul_le (w : ℂ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖(w + 2 * k)⁻¹‖ ≤ B := by
  set N := ⌈‖w‖⌉₊ + 1
  refine ⟨1 + ∑ i ∈ Finset.range N, ‖(w + 2 * i)⁻¹‖, by positivity, fun k => ?_⟩
  by_cases hk : k < N
  · have := Finset.single_le_sum (f := fun i : ℕ => ‖(w + 2 * i)⁻¹‖) (fun i _ => norm_nonneg _) (Finset.mem_range.2 hk)
    linarith
  · push Not at hk
    have h1 : ‖w‖ + 1 ≤ k := (add_le_add_left (Nat.le_ceil _) _).trans (by exact_mod_cast hk)
    have h2 : 1 ≤ ‖w + 2 * k‖ := by
      have h3 : ‖((2 * k : ℕ) : ℂ)‖ ≤ ‖w + 2 * k‖ + ‖w‖ := by
        calc _ = ‖(w + 2 * k) - w‖ := by congr 1; push_cast; ring
          _ ≤ _ := norm_sub_le _ _
      rw [Complex.norm_natCast] at h3; push_cast at h3
      linarith [norm_nonneg w]
    have h4 : ‖(w + 2 * k)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h2
    have : 0 ≤ ∑ i ∈ Finset.range N, ‖(w + 2 * i)⁻¹‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith

/-- `Γ(λ + a)/Γ(λ + a + b)` is bounded. -/
theorem exists_Gamma_ratio_le {lam : ℂ} (hl : ∀ n : ℕ, lam ≠ -n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : ℕ, ‖Gamma (lam + a)‖ * ‖(Gamma (lam + (a + b : ℕ)))⁻¹‖ ≤ B := by
  set r : ℕ → ℝ := fun n => ‖Gamma (lam + n)‖ with hr
  have hl' : ∀ n : ℕ, lam + n ≠ 0 := fun n e => hl n (by linear_combination e)
  have hpos : ∀ n, 0 < r n := fun n => norm_pos_iff.2 (Complex.Gamma_ne_zero fun m e => hl (n + m) (by push_cast; linear_combination e))
  set N := ⌈‖lam‖⌉₊ + 1 with hN
  have hmono : ∀ n d, N ≤ n → r n ≤ r (n + d) := fun n d hn => by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      refine ih.trans ?_
      have h1 : ‖lam‖ + 1 ≤ ((n + d : ℕ) : ℝ) := (add_le_add_left (Nat.le_ceil _) _).trans (by exact_mod_cast hn.trans (Nat.le_add_right n d))
      have h2 : 1 ≤ ‖lam + (n + d : ℕ)‖ := by
        have h3 : ‖((n + d : ℕ) : ℂ)‖ ≤ ‖lam + (n + d : ℕ)‖ + ‖lam‖ := by
          calc _ = ‖(lam + (n + d : ℕ)) - lam‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        rw [Complex.norm_natCast] at h3; linarith
      simp only [hr]
      rw [show lam + ((n + (d + 1) : ℕ) : ℂ) = lam + (n + d : ℕ) + 1 by push_cast; ring, Complex.Gamma_add_one _ (hl' _), norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) h2
  set M := ∑ i ∈ Finset.range (N + 1), r i
  set m := ∑ i ∈ Finset.range (N + 1), (r i)⁻¹
  have hM : ∀ i ≤ N, r i ≤ M := fun i hi => Finset.single_le_sum (f := r) (fun i _ => (hpos i).le) (Finset.mem_range.2 (by omega))
  have hm : ∀ i ≤ N, (r i)⁻¹ ≤ m := fun i hi => Finset.single_le_sum (f := fun i => (r i)⁻¹) (fun i _ => (inv_pos.2 (hpos i)).le) (Finset.mem_range.2 (by omega))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => (hpos i).le
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => (inv_pos.2 (hpos i)).le
  refine ⟨M * m + 1, by positivity, fun a b => ?_⟩
  rw [norm_inv]
  change r a * (r (a + b))⁻¹ ≤ _
  by_cases ha : a ≤ N
  · have h1 : (r (a + b))⁻¹ ≤ m := by
      by_cases hb : a + b ≤ N
      · exact hm _ hb
      · push Not at hb
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb.le
        rw [hd]
        exact (inv_anti₀ (hpos N) (hmono N d le_rfl)).trans (hm N le_rfl)
    have := mul_le_mul (hM a ha) h1 (inv_pos.2 (hpos _)).le hM0
    linarith
  · push Not at ha
    have h1 : r a * (r (a + b))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hpos _)]; exact hmono a b ha.le
    have := mul_nonneg hM0 hm0
    linarith

/-! ### 11.9.7 -/

/-- The coefficient of `(½z)^{λ+2(k+j)}` in `(λ+2k)Γ(λ+k)/k!·J_{λ+2k}(z)`. -/
noncomputable def lommelT (lam : ℂ) (k j : ℕ) : ℂ := (lam + 2 * k) * Gamma (lam + k) / (k ! : ℂ) * besselC (lam + 2 * k) j

theorem lommelT_succ (lam : ℂ) (k j : ℕ) :
    ((j : ℂ) + 1) * (lam + 2 * k + j + 1) * lommelT lam k (j + 1) = -lommelT lam k j := by
  have h := besselC_rec (lam + 2 * k) j
  push_cast at h
  rw [lommelT, lommelT]
  linear_combination ((lam + 2 * k) * Gamma (lam + k) / (k ! : ℂ)) * h

theorem lommelT_partial {lam : ℂ} (hl : ∀ n : ℕ, lam ≠ -n) (n j : ℕ) (hnj : n + j ≠ 0) : ∑ k ∈ Finset.range (n + 1), lommelT lam k (n + j - k) =
    (-1) ^ j * j * Gamma (lam + n + 1) / ((n ! : ℂ) * (j ! : ℂ) * (n + j) * Gamma (lam + 2 * n + j + 1)) := by
  have hl' : ∀ n : ℕ, lam + n ≠ 0 := fun n e => hl n (by linear_combination e)
  have hG : ∀ n : ℕ, Gamma (lam + n) ≠ 0 := fun n => Complex.Gamma_ne_zero fun m e => hl (n + m) (by push_cast; linear_combination e)
  induction n generalizing j with
  | zero =>
    have hj : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have h1 : Gamma (lam + j + 1) ≠ 0 := by have := hG (j + 1); rwa [Nat.cast_succ, ← add_assoc] at this
    have h2 := Complex.Gamma_add_one lam (by simpa using hl' 0)
    have hjf : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, lommelT, besselC, Nat.cast_zero, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, Nat.sub_zero, h2]
    field_simp
  | succ n ih =>
    have e : ∀ k ∈ Finset.range (n + 1), lommelT lam k (n + 1 + j - k) = lommelT lam k (n + (j + 1) - k) := fun k _ => by congr 1; omega
    rw [Finset.sum_range_succ, Finset.sum_congr rfl e, ih (j + 1) (by omega), show n + 1 + j - (n + 1) = j by omega, lommelT, besselC]
    have h3 := Complex.Gamma_add_one (lam + n + 1) (by have := hl' (n + 1); rwa [Nat.cast_succ, ← add_assoc] at this)
    have h4 := Complex.Gamma_add_one (lam + 2 * n + j + 2) (by have := hl' (2 * n + j + 2); push_cast at this; convert this using 1; ring)
    have n1 : Gamma (lam + 2 * n + j + 2) ≠ 0 := by have := hG (2 * n + j + 2); push_cast at this; convert this using 2; ring
    have n2 : lam + 2 * n + j + 2 ≠ 0 := by have := hl' (2 * n + j + 2); push_cast at this; convert this using 1; ring
    have n3 : (n : ℂ) + 1 + j ≠ 0 := by exact_mod_cast (by omega : n + 1 + j ≠ 0)
    have n4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have n5 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
    have hjf : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hnf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [show lam + 2 * (n : ℂ) + (j + 1) + 1 = lam + 2 * n + j + 2 by ring, show lam + 2 * ((n : ℂ) + 1) + j + 1 = lam + 2 * n + j + 2 + 1 by ring, h4,
      show lam + ((n : ℂ) + 1) + 1 = lam + n + 1 + 1 by ring, h3, show lam + ((n : ℂ) + 1) = lam + n + 1 by ring, show (n : ℂ) + (j + 1) = n + 1 + j by ring, pow_succ (-1 : ℂ) j]
    generalize Gamma (lam + n + 1) = G1 at *
    generalize Gamma (lam + 2 * n + j + 2) = G2 at *
    generalize (-1 : ℂ) ^ j = e1
    generalize hN : lam + 2 * n + j + 2 = N at *
    rw [show lam = N - 2 * n - j - 2 by rw [← hN]; ring]
    field_simp
    ring

theorem lommelT_sum {lam : ℂ} (hl : ∀ n : ℕ, lam ≠ -n) (m : ℕ) : ∑ k ∈ Finset.range (m + 2), lommelT lam k (m + 1 - k) = 0 := by
  have h := lommelT_partial hl (m + 1) 0 (by omega)
  simpa using h

/-- The coefficients of the right-hand side of 11.9.7 are those of `s_{μ,ν}`. -/
theorem lommelT_div_sum {μ ν : ℂ} (h : LommelReg μ ν) (hμ : ∀ n : ℕ, μ + 1 ≠ -n) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), lommelT (μ + 1) k (m - k) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) = lommelC μ ν m := by
  have hd : ∀ k : ℕ, (μ + 1 + 2 * (k : ℂ)) ^ 2 - ν ^ 2 ≠ 0 := fun k => by have := h.factor_ne k; rwa [show μ + 2 * (k : ℂ) + 1 = μ + 1 + 2 * k by ring] at this
  refine eq_lommelC h (E := fun m => ∑ k ∈ Finset.range (m + 1), lommelT (μ + 1) k (m - k) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2)) ?_ (fun m => ?_) m
  · have h0 := hd 0
    have h1 : μ + 1 ≠ 0 := by simpa using hμ 0
    have hG : Gamma (μ + 1) ≠ 0 := Complex.Gamma_ne_zero hμ
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, lommelT, besselC, Nat.cast_zero, mul_zero, add_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Complex.Gamma_add_one _ h1] at h0 ⊢
    field_simp
  · have e : ∀ k ∈ Finset.range (m + 2), ((μ + 1 + 2 * ((m + 1 : ℕ) : ℂ)) ^ 2 - ν ^ 2) * (lommelT (μ + 1) k (m + 1 - k) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2)) =
        lommelT (μ + 1) k (m + 1 - k) + 4 * ((m + 1 - k : ℕ) * (μ + 1 + 2 * k + (m + 1 - k : ℕ)) * lommelT (μ + 1) k (m + 1 - k)) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) := fun k hk => by
      have hk' : k ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
      have h1 := hd k
      rw [Nat.cast_sub hk']; field_simp; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl e, Finset.sum_add_distrib, lommelT_sum hμ, zero_add, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, mul_zero,
      zero_div, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by have := Finset.mem_range.1 hk; omega : k ≤ m)
    rw [show k + j + 1 - k = j + 1 by omega, show k + j - k = j by omega, show ((j + 1 : ℕ) : ℂ) * (μ + 1 + 2 * k + (j + 1 : ℕ)) = (j + 1) * (μ + 1 + 2 * k + j + 1) by push_cast; ring,
      lommelT_succ]
    ring

/-- `J_{λ+2k}(z) = (½z)^λ(¼z²)^kE_{λ+2k}(z)`. -/
theorem besselJ_add_two_mul (lam : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    besselJ (lam + 2 * k) z = (1 / 2 * z) ^ lam * ((1 / 4 * z ^ 2) ^ k * besselE (lam + 2 * k) z) := by
  rw [besselJ_eq_mul_besselE, show lam + 2 * (k : ℂ) = lam + ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ (mul_ne_zero (by norm_num) hz), cpow_natCast, pow_mul,
    show (1 / 2 * z) ^ 2 = 1 / 4 * z ^ 2 by ring]
  ring

theorem two_cpow_mul_half_cpow (a z : ℂ) : (2 : ℂ) ^ a * (1 / 2 * z) ^ a = z ^ a := by
  have h := ofReal_pos_mul_cpow two_pos (1 / 2 * z) a
  rw [show ((2 : ℝ) : ℂ) = 2 by push_cast; rfl] at h
  rw [← h]; congr 1; ring

/-- **DLMF 11.9.7**: `s_{μ,ν}(z) = 2^{μ+1}∑ (2k+μ+1)Γ(k+μ+1)/(k!(2k+μ−ν+1)(2k+μ+ν+1))·J_{2k+μ+1}(z)`, `μ ± ν ≠ −1, −3, …`, `μ ≠ −1, −2, …`. -/
theorem dlmf_11_9_7 {μ ν : ℂ} (h : LommelReg μ ν) (hμ : ∀ n : ℕ, μ + 1 ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => 2 ^ (μ + 1) * ((2 * k + μ + 1) * Gamma (k + μ + 1) / ((k ! : ℂ) * (2 * k + μ - ν + 1) * (2 * k + μ + ν + 1)) * besselJ (2 * k + μ + 1) z))
      (lommels μ ν z) := by
  set x := 1 / 4 * z ^ 2 with hx
  obtain ⟨B1, hB1, b1⟩ := exists_Gamma_ratio_le hμ
  obtain ⟨B2, hB2, b2⟩ := exists_inv_add_two_mul_le (μ + 1 - ν)
  obtain ⟨B3, hB3, b3⟩ := exists_inv_add_two_mul_le (μ + 1 + ν)
  have hd : ∀ k : ℕ, (μ + 1 - ν + 2 * k) ≠ 0 ∧ (μ + 1 + ν + 2 * k) ≠ 0 := fun k =>
    ⟨fun e => (h k).2 (by linear_combination e), fun e => (h k).1 (by linear_combination e)⟩
  have hq : ∀ k : ℕ, ‖(μ + 1 + 2 * k) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2)‖ ≤ B2 + B3 := fun k => by
    obtain ⟨d1, d2⟩ := hd k
    have e : (μ + 1 + 2 * k) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) = 1 / 2 * ((μ + 1 - ν + 2 * k)⁻¹ + (μ + 1 + ν + 2 * k)⁻¹) := by
      rw [show (μ + 1 + 2 * (k : ℂ)) ^ 2 - ν ^ 2 = (μ + 1 - ν + 2 * k) * (μ + 1 + ν + 2 * k) by ring]; field_simp; ring
    rw [e, norm_mul]
    have h1 := (norm_add_le (μ + 1 - ν + 2 * (k : ℂ))⁻¹ (μ + 1 + ν + 2 * k)⁻¹).trans (add_le_add (b2 k) (b3 k))
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h2]; linarith
  have key := hasSum_of_antidiagonal (T := fun k j => lommelT (μ + 1) k j / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) * x ^ (k + j)) (B := B1 * (B2 + B3)) (r := ‖x‖)
    (R := fun k => (μ + 1 + 2 * k) * Gamma (μ + 1 + k) / (k ! : ℂ) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) * (x ^ k * besselE (μ + 1 + 2 * k) z))
    (D := fun m => lommelC μ ν m * x ^ m) (A := qser (lommelC μ ν) z) (norm_nonneg _) (by positivity) (fun k j => ?_) (fun k => ?_) (fun m => ?_)
    ((lommelC_entire μ ν).summable x).hasSum
  · have h1 := key.mul_left (z ^ (μ + 1))
    rw [← lommels_eq] at h1
    refine h1.congr_fun fun k => ?_
    rw [show 2 * (k : ℂ) + μ + 1 = μ + 1 + 2 * k by ring, besselJ_add_two_mul _ hz, ← two_cpow_mul_half_cpow (μ + 1) z, show (k : ℂ) + μ + 1 = μ + 1 + k by ring,
      show (k ! : ℂ) * (2 * k + μ - ν + 1) * (2 * k + μ + ν + 1) = (k ! : ℂ) * ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) by ring, ← div_div]
    ring
  · have hc : ‖besselC (μ + 1 + 2 * k) j‖ = 1 / (j ! : ℝ) * ‖(Gamma (μ + 1 + (k + (k + j + 1) : ℕ)))⁻¹‖ := by
      rw [besselC, show μ + 1 + 2 * (k : ℂ) + j + 1 = μ + 1 + ((k + (k + j + 1) : ℕ) : ℂ) by push_cast; ring, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul,
        Complex.norm_natCast, norm_inv, one_div, one_div, mul_inv]
    have e : lommelT (μ + 1) k j / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) * x ^ (k + j) =
        (μ + 1 + 2 * k) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) * Gamma (μ + 1 + k) * besselC (μ + 1 + 2 * k) j / (k ! : ℂ) * (x ^ k * x ^ j) := by rw [lommelT, pow_add]; ring
    rw [e, norm_mul, norm_div, norm_mul, norm_mul, hc, Complex.norm_natCast, norm_mul, norm_pow, norm_pow]
    calc _ = ‖Gamma (μ + 1 + k)‖ * ‖(Gamma (μ + 1 + (k + (k + j + 1) : ℕ)))⁻¹‖ * ‖(μ + 1 + 2 * k) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2)‖ * (‖x‖ ^ k / k !) * (‖x‖ ^ j / j !) := by ring
      _ ≤ _ := by gcongr; exacts [b1 k (k + j + 1), hq k]
  · have h1 := ((besselC_entire (μ + 1 + 2 * k)).summable x).hasSum.mul_left ((μ + 1 + 2 * k) * Gamma (μ + 1 + k) / (k ! : ℂ) / ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) * x ^ k)
    rw [mul_assoc] at h1
    exact h1.congr_fun fun j => by simp only [lommelT, pow_add]; ring
  · rw [← lommelT_div_sum h hμ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.add_sub_cancel' (by have := Finset.mem_range.1 hk; omega)]

/-! ### 11.9.8 -/

theorem sum_neg_one_pow_div_factorial (m : ℕ) : ∑ k ∈ Finset.range (m + 2), (-1 : ℂ) ^ (m + 1 - k) / ((k ! : ℂ) * ((m + 1 - k)! : ℂ)) = 0 := by
  have h := add_pow (1 : ℂ) (-1) (m + 1)
  rw [add_neg_cancel, zero_pow (by omega)] at h
  have hf : ((m + 1)! : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun k hk => ?_) h.symm))).resolve_left hf
  have hk' : k ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hk'
  have h2 : ((m + 1).choose k : ℂ) * (k ! : ℂ) * ((m + 1 - k)! : ℂ) = ((m + 1)! : ℂ) := by exact_mod_cast h1
  have f1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have f2 : ((m + 1 - k)! : ℂ) ≠ 0 := by exact_mod_cast (m + 1 - k).factorial_ne_zero
  rw [← h2, one_pow]; field_simp

/-- `Γ(q)/(4k!(k + p))·c_j(q + k)`, `p = ½(μ−ν+1)`, `q = ½(μ+ν+1)`. -/
noncomputable def lommelU (p q : ℂ) (k j : ℕ) : ℂ := 1 / 4 * Gamma q * ((-1) ^ j / ((k ! : ℂ) * (j ! : ℂ)) / (p + k)) * (Gamma (q + (k + j : ℕ) + 1))⁻¹

theorem lommelU_sum {μ ν : ℂ} (h : LommelReg μ ν) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), lommelU (1 / 2 * μ - 1 / 2 * ν + 1 / 2) (1 / 2 * μ + 1 / 2 * ν + 1 / 2) k (m - k) = lommelC μ ν m := by
  obtain ⟨g1, g2⟩ := h.gamma_poles
  set p := 1 / 2 * μ - 1 / 2 * ν + 1 / 2 with hp
  set q := 1 / 2 * μ + 1 / 2 * ν + 1 / 2 with hq
  have hp0 : ∀ k : ℕ, p + k ≠ 0 := fun k e => g2 k (by linear_combination e)
  have hq0 : ∀ k : ℕ, q + k ≠ 0 := fun k e => g1 k (by linear_combination e)
  have hd : ∀ k : ℕ, (μ + 1 + 2 * (k : ℂ)) ^ 2 - ν ^ 2 = 4 * (p + k) * (q + k) := fun k => by rw [hp, hq]; ring
  refine eq_lommelC h (E := fun m => ∑ k ∈ Finset.range (m + 1), lommelU p q k (m - k)) ?_ (fun m => ?_) m
  · have h0 := hd 0
    rw [Nat.cast_zero, mul_zero, add_zero, add_zero, add_zero] at h0
    have n1 : p ≠ 0 := by simpa using hp0 0
    have n2 : q ≠ 0 := by simpa using hq0 0
    have hG : Gamma q ≠ 0 := Complex.Gamma_ne_zero g1
    rw [h0]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, lommelU, Nat.cast_zero, add_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Complex.Gamma_add_one _ n2]
    field_simp
  · rw [hd, Finset.mul_sum, Finset.mul_sum]
    have hG := inv_Gamma_eq_mul_inv_Gamma_add_one (q + ((m + 1 : ℕ) : ℂ))
    have e : ∀ k ∈ Finset.range (m + 2), 4 * (p + ((m + 1 : ℕ) : ℂ)) * (q + ((m + 1 : ℕ) : ℂ)) * lommelU p q k (m + 1 - k) =
        Gamma q * (Gamma (q + ((m + 1 : ℕ) : ℂ)))⁻¹ * ((-1) ^ (m + 1 - k) / ((k ! : ℂ) * ((m + 1 - k)! : ℂ))) +
          Gamma q * (Gamma (q + ((m + 1 : ℕ) : ℂ)))⁻¹ * ((m + 1 - k : ℕ) * ((-1) ^ (m + 1 - k) / ((k ! : ℂ) * ((m + 1 - k)! : ℂ))) / (p + k)) := fun k hk => by
      have hk' : k ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
      rw [lommelU, Nat.add_sub_cancel' hk', hG, Nat.cast_sub hk']
      have := hp0 k
      field_simp; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_neg_one_pow_div_factorial, mul_zero, zero_add, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div,
      mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by have := Finset.mem_range.1 hk; omega : k ≤ m)
    have f1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have f2 : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have f3 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
    have := hp0 k
    rw [show k + j + 1 - k = j + 1 by omega, show k + j - k = j by omega, lommelU, Nat.factorial_succ, pow_succ, show q + ((k + j + 1 : ℕ) : ℂ) = q + ((k + j : ℕ) : ℂ) + 1 by push_cast; ring]
    push_cast
    field_simp

/-- **DLMF 11.9.8**: `s_{μ,ν}(z) = 2^{(μ+ν−1)/2}Γ(½μ+½ν+½)z^{(μ+1−ν)/2}∑ (½z)^k/(k!(2k+μ−ν+1))·J_{k+½(μ+ν+1)}(z)`, `μ ± ν ≠ −1, −3, …`. -/
theorem dlmf_11_9_8 {μ ν : ℂ} (h : LommelReg μ ν) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => 2 ^ ((μ + ν - 1) / 2) * Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) * z ^ ((μ + 1 - ν) / 2) *
      ((1 / 2 * z) ^ k / ((k ! : ℂ) * (2 * k + μ - ν + 1)) * besselJ (k + 1 / 2 * (μ + ν + 1)) z)) (lommels μ ν z) := by
  obtain ⟨g1, g2⟩ := h.gamma_poles
  have hU := lommelU_sum h
  set p := 1 / 2 * μ - 1 / 2 * ν + 1 / 2 with hp
  set q := 1 / 2 * μ + 1 / 2 * ν + 1 / 2 with hq
  set x := 1 / 4 * z ^ 2 with hx
  obtain ⟨B1, hB1, b1⟩ := exists_norm_inv_Gamma_le_ball q 0
  obtain ⟨B2, hB2, b2⟩ := exists_inv_add_two_mul_le (2 * p)
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  have hpk : ∀ k : ℕ, ‖(p + k)⁻¹‖ ≤ 2 * B2 := fun k => by
    have e : (p + k)⁻¹ = 2 * (2 * p + 2 * k)⁻¹ := by rw [← mul_add, mul_inv]; ring
    rw [e, norm_mul, Complex.norm_two]; gcongr; exact b2 k
  have key := hasSum_of_antidiagonal (T := fun k j => lommelU p q k j * x ^ (k + j)) (B := 1 / 4 * ‖Gamma q‖ * (2 * B2) * B1) (r := ‖x‖)
    (R := fun k => 1 / 4 * Gamma q / ((k ! : ℂ) * (p + k)) * (x ^ k * besselE (q + k) z))
    (D := fun m => lommelC μ ν m * x ^ m) (A := qser (lommelC μ ν) z) (norm_nonneg _) (by positivity) (fun k j => ?_) (fun k => ?_) (fun m => ?_)
    ((lommelC_entire μ ν).summable x).hasSum
  · have h1 := key.mul_left (z ^ (μ + 1))
    rw [← lommels_eq] at h1
    refine h1.congr_fun fun k => ?_
    have e1 : (2 : ℂ) ^ ((μ + ν - 1) / 2) * (1 / 2 * z) ^ q * z ^ ((μ + 1 - ν) / 2) = 1 / 2 * z ^ (μ + 1) := by
      rw [show (μ + ν - 1) / 2 = q - 1 by rw [hq]; ring, cpow_sub _ _ two_ne_zero, cpow_one, div_mul_eq_mul_div, two_cpow_mul_half_cpow, div_mul_eq_mul_div, ← cpow_add _ _ hz,
        show q + (μ + 1 - ν) / 2 = μ + 1 by rw [hq]; ring]
      ring
    have e2 : (1 / 2 * z) ^ k * (1 / 2 * z) ^ k = x ^ k := by rw [← mul_pow, hx]; congr 1; ring
    rw [show (k : ℂ) + 1 / 2 * (μ + ν + 1) = q + k by rw [hq]; ring, besselJ_eq_mul_besselE, cpow_add _ _ hz2, cpow_natCast, show 2 * (k : ℂ) + μ - ν + 1 = 2 * (p + k) by rw [hp]; ring,
      ← e2]
    simp only [div_eq_mul_inv, mul_inv] at e1 ⊢
    linear_combination (Gamma q * ((k ! : ℂ)⁻¹ * (2⁻¹ * (p + k)⁻¹)) * ((1 * 2⁻¹ * z) ^ k * (1 * 2⁻¹ * z) ^ k) * besselE (q + k) z) * e1
  · have e : lommelU p q k j * x ^ (k + j) = 1 / 4 * Gamma q * (p + k)⁻¹ * (Gamma (q + (k + j : ℕ) + 1))⁻¹ * ((-1) ^ j * (x ^ k / (k ! : ℂ)) * (x ^ j / (j ! : ℂ))) := by
      rw [lommelU, pow_add]; simp only [div_eq_mul_inv, mul_inv]; ring
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by simp
    rw [e]
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, h4]
    have h5 := b1 q (by simp) (k + j)
    have h6 := hpk k
    rw [← mul_assoc]
    gcongr
  · have h1 := ((besselC_entire (q + k)).summable x).hasSum.mul_left (1 / 4 * Gamma q / ((k ! : ℂ) * (p + k)) * x ^ k)
    rw [mul_assoc] at h1
    refine h1.congr_fun fun j => ?_
    rw [lommelU, besselC, pow_add, show q + ((k + j : ℕ) : ℂ) + 1 = q + k + j + 1 by push_cast; ring]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [← hU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.add_sub_cancel' (by have := Finset.mem_range.1 hk; omega)]

end Azurite.DLMF
