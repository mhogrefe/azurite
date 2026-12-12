/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic

@[expose] public section

/-!
# Jacobi's identity `∏ (1 - q ^ n) ^ 3 = ∑ (-1) ^ k (2k + 1) q ^ (k (k + 1) / 2)`

Everything here is a polynomial identity in `ℤ[q]`.

* `gaussBinom N k`: the Gaussian binomial coefficient `[N; k]_q`, by
  `[N + 1; k + 1] = [N; k] + q ^ (k + 1) [N; k + 1]`;
  `qPoch m = (q; q)_m = ∏_{i < m} (1 - q ^ (i + 1))`.
* `gaussBinom_mul`: `[N; k] (q; q)_k (q; q)_{N - k} = (q; q)_N`; `gaussBinom_symm`.
* `prod_add_eq_sum` (**q-binomial theorem**, homogeneous): in any commutative ring,
  `∏_{i < N} (y + q ^ i z) = ∑_k q ^ C(k, 2) [N; k] z ^ k y ^ (N - k)`.
* `finite_jacobi`: `∑_{k ≤ n} (-1) ^ k (2k + 1) q ^ C(k + 1, 2) [2n + 1; n - k] = (q; q)_n ^ 2`.
  From the q-binomial theorem for `∏_{i ≤ 2n} (q ^ n - q ^ i w)`: the coefficients are
  antisymmetric under `k ↦ 2n + 1 - k`, so the sum is `(1 - w)` times a polynomial, which at
  `w = 1` gives both sides.
* **`jacobi_congr`**: `q ^ (n + 1) ∣ ∑_{k ≤ n} (-1) ^ k (2k + 1) q ^ C(k + 1, 2) - (q; q)_n ^ 3`,
  since `[2n + 1; n - k] (q; q)_n ≡ 1 (mod q ^ (n - k + 1))`.
-/

namespace Azurite.RamanujanTau

open Polynomial

/-- The Gaussian binomial coefficient `[N; k]_q`. -/
noncomputable def gaussBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, k + 1 => gaussBinom N k + X ^ (k + 1) * gaussBinom N (k + 1)

/-- `(q; q)_m = ∏_{i < m} (1 - q ^ (i + 1))`. -/
noncomputable def qPoch (m : ℕ) : ℤ[X] := ∏ i ∈ Finset.range m, (1 - X ^ (i + 1))

@[simp] theorem gaussBinom_zero_right (N : ℕ) : gaussBinom N 0 = 1 := by
  cases N <;> rfl

theorem gaussBinom_succ_succ (N k : ℕ) :
    gaussBinom (N + 1) (k + 1) = gaussBinom N k + X ^ (k + 1) * gaussBinom N (k + 1) := rfl

theorem gaussBinom_eq_zero {N k : ℕ} (h : N < k) : gaussBinom N k = 0 := by
  induction N generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl
  | succ N ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [gaussBinom_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

theorem qPoch_succ (m : ℕ) : qPoch (m + 1) = qPoch m * (1 - X ^ (m + 1)) :=
  Finset.prod_range_succ _ _

theorem qPoch_ne_zero (m : ℕ) : qPoch m ≠ 0 := by
  rw [qPoch, Finset.prod_ne_zero_iff]
  intro i _ h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- `[N; k] (q; q)_k (q; q)_{N - k} = (q; q)_N` for `k ≤ N`. -/
theorem gaussBinom_mul {N k : ℕ} (h : k ≤ N) :
    gaussBinom N k * qPoch k * qPoch (N - k) = qPoch N := by
  induction N generalizing k with
  | zero => obtain rfl : k = 0 := by omega
            simp [qPoch]
  | succ N ih =>
    rcases k with _ | k
    · simp [qPoch]
    rw [gaussBinom_succ_succ, qPoch_succ k, show N + 1 - (k + 1) = N - k by omega, qPoch_succ N]
    rcases Nat.lt_or_ge k N with hk | hk
    · have h1 := ih (k := k) (by omega)
      have h2 := ih (k := k + 1) (by omega)
      rw [qPoch_succ k, show N - k = N - (k + 1) + 1 by omega, qPoch_succ] at *
      rw [show N - (k + 1) + 1 = N - k by omega] at h1
      rw [show N - (k + 1) + 1 = N - k by omega]
      have hp : (X : ℤ[X]) ^ (k + 1) * X ^ (N - k) = X ^ (N + 1) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (1 - X ^ (k + 1)) * h1 + X ^ (k + 1) * (1 - X ^ (N - k)) * h2 -
        qPoch N * hp
    · have hkN : N = k := by omega
      subst hkN
      rw [gaussBinom_eq_zero (by omega : N < N + 1), mul_zero, add_zero, Nat.sub_self]
      have := ih (k := N) le_rfl
      rw [Nat.sub_self] at this
      linear_combination (1 - X ^ (N + 1)) * this

/-- `[N; N - k] = [N; k]`. -/
theorem gaussBinom_symm {N k : ℕ} (h : k ≤ N) : gaussBinom N (N - k) = gaussBinom N k := by
  have h1 := gaussBinom_mul h
  have h2 := gaussBinom_mul (Nat.sub_le N k)
  rw [Nat.sub_sub_self h] at h2
  have hne : qPoch k * qPoch (N - k) ≠ 0 := mul_ne_zero (qPoch_ne_zero k) (qPoch_ne_zero _)
  refine mul_right_cancel₀ hne ?_
  linear_combination h2 - h1

section QBinomial

variable {R : Type*} [CommRing R] (q : R)

/-- `[N; k]` at `q`. -/
noncomputable abbrev gb (N k : ℕ) : R := aeval q (gaussBinom N k)

omit [CommRing R] in
theorem gb_def [CommRing R] (N k : ℕ) : gb q N k = aeval q (gaussBinom N k) := rfl

theorem gb_zero_right (N : ℕ) : gb q N 0 = 1 := by simp [gb]

theorem gb_succ_succ (N k : ℕ) :
    gb q (N + 1) (k + 1) = gb q N k + q ^ (k + 1) * gb q N (k + 1) := by
  simp [gb, gaussBinom_succ_succ]

theorem gb_eq_zero {N k : ℕ} (h : N < k) : gb q N k = 0 := by
  simp [gb, gaussBinom_eq_zero h]

/-- **The q-binomial theorem**, homogeneous:
`∏_{i < N} (y + q ^ i z) = ∑_{k ≤ N} q ^ C(k, 2) [N; k] z ^ k y ^ (N - k)`. -/
theorem prod_add_eq_sum (y : R) (N : ℕ) : ∀ z : R,
    ∏ i ∈ Finset.range N, (y + q ^ i * z) =
      ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * gb q N k * z ^ k * y ^ (N - k) := by
  induction N with
  | zero => intro z; simp [gb_zero_right]
  | succ N ih =>
    intro z
    have hc : ∀ k : ℕ, (k + 1).choose 2 = k.choose 2 + k := fun k => by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    have hL : ∏ i ∈ Finset.range (N + 1), (y + q ^ i * z) =
        (∏ i ∈ Finset.range N, (y + q ^ i * (q * z))) * (y + z) := by
      rw [Finset.prod_range_succ']
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by ring
      · ring
    let A : ℕ → R := fun k => q ^ (k + 1).choose 2 * gb q N k * z ^ (k + 1) * y ^ (N - k)
    let B : ℕ → R := fun k =>
      q ^ (k + 1).choose 2 * (q ^ (k + 1) * gb q N (k + 1)) * z ^ (k + 1) * y ^ (N - k)
    have hA : ∑ k ∈ Finset.range (N + 1),
        q ^ k.choose 2 * gb q N k * (q * z) ^ k * y ^ (N - k) * z =
        ∑ k ∈ Finset.range (N + 1), A k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [A, hc, pow_add, mul_pow, pow_succ]
      ring
    have hB : ∑ k ∈ Finset.range (N + 1),
        q ^ k.choose 2 * gb q N k * (q * z) ^ k * y ^ (N - k) * y =
        y ^ (N + 1) + ∑ k ∈ Finset.range N, B k := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp [gb_zero_right, pow_succ]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk := Finset.mem_range.1 hk
        have hy : y ^ (N - (k + 1)) * y = y ^ (N - k) := by
          rw [← pow_succ]; congr 1; omega
        simp only [B, ← hy]
        ring
    have hBN : B N = 0 := by simp [B, gb_eq_zero q (by omega : N < N + 1)]
    have hR : ∑ k ∈ Finset.range (N + 1 + 1),
        q ^ k.choose 2 * gb q (N + 1) k * z ^ k * y ^ (N + 1 - k) =
        y ^ (N + 1) + ∑ k ∈ Finset.range (N + 1), (A k + B k) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp [gb_zero_right]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [A, B, gb_succ_succ, show N + 1 - (k + 1) = N - k by omega]
        ring
    rw [hL, ih (q * z), mul_add, Finset.sum_mul, Finset.sum_mul, hA, hB, hR,
      Finset.sum_add_distrib, Finset.sum_range_succ B N, hBN, add_zero]
    ring

end QBinomial

/-! ### The finite identity -/

theorem two_mul_choose_two_add (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    nlinarith

theorem exp_symm (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    (2 * n + 1 - k).choose 2 + n * k = k.choose 2 + n * (2 * n + 1 - k) := by
  obtain ⟨r, hr⟩ : ∃ r, 2 * n + 1 = k + r := ⟨2 * n + 1 - k, by omega⟩
  rw [hr, Nat.add_sub_cancel_left]
  have h1 := two_mul_choose_two_add r
  have h2 := two_mul_choose_two_add k
  have : 2 * (r.choose 2 + n * k) = 2 * (k.choose 2 + n * r) := by
    zify at h1 h2 hr ⊢
    linear_combination h1 - h2 + (k - r : ℤ) * hr
  omega

theorem exp_center (n m : ℕ) (hm : m ≤ n) :
    (n - m).choose 2 + n * (2 * n + 1 - (n - m)) = n + n.choose 2 + n * n + (m + 1).choose 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + m := ⟨n - m, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (s + m) + 1 - s = s + 2 * m + 1 by omega]
  have h1 := two_mul_choose_two_add s
  have h2 := two_mul_choose_two_add (s + m)
  have h3 := two_mul_choose_two_add (m + 1)
  have : 2 * (s.choose 2 + (s + m) * (s + 2 * m + 1)) =
      2 * (s + m + (s + m).choose 2 + (s + m) * (s + m) + (m + 1).choose 2) := by
    zify at h1 h2 h3 ⊢
    linear_combination h1 - h2 - h3
  omega

/-- The coefficient of `w ^ k` in `∏_{i ≤ 2n} (q ^ n - q ^ i w)`. -/
noncomputable def jacA (n k : ℕ) : ℤ[X] :=
  (-1) ^ k * X ^ (k.choose 2 + n * (2 * n + 1 - k)) * gaussBinom (2 * n + 1) k

theorem jacA_symm (n k : ℕ) (hk : k ≤ 2 * n + 1) : jacA n (2 * n + 1 - k) = -jacA n k := by
  unfold jacA
  rw [gaussBinom_symm hk, Nat.sub_sub_self hk, exp_symm n k hk]
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have ho : Odd (2 * n + 1 - k) := ⟨n - j, by omega⟩
    rw [ho.neg_one_pow, Even.neg_one_pow ⟨j, hj⟩]
    ring
  · have he : Even (2 * n + 1 - k) := ⟨n - j, by omega⟩
    rw [he.neg_one_pow, Odd.neg_one_pow ⟨j, hj⟩]
    ring

theorem aeval_C_X (p : ℤ[X]) : aeval (C X : ℤ[X][X]) p = C p := by
  induction p using Polynomial.induction_on <;> simp_all

set_option maxRecDepth 4000 in
/-- The q-binomial theorem for `∏_{i ≤ 2n} (q ^ n - q ^ i w)` in `ℤ[q][w]`. -/
theorem prod_eq_sum_jacA (n : ℕ) :
    ∏ i ∈ Finset.range (2 * n + 1),
      (C ((X : ℤ[X]) ^ n) + (C (X : ℤ[X]) : ℤ[X][X]) ^ i * -(X : ℤ[X][X])) =
      ∑ k ∈ Finset.range (2 * n + 1 + 1), C (jacA n k) * X ^ k := by
  rw [prod_add_eq_sum (C X : ℤ[X][X]) (C (X ^ n)) (2 * n + 1) (-X)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow (X : ℤ[X][X]) k]
  simp only [gb, jacA, map_mul, map_pow, map_neg, map_one, pow_add, pow_mul]
  erw [aeval_C_X]
  ring

/-- `∏_{i < n} (q ^ n - q ^ i) = (-1) ^ n q ^ C(n, 2) (q; q)_n`. -/
theorem prod_low (n : ℕ) :
    ∏ i ∈ Finset.range n, ((X : ℤ[X]) ^ n - X ^ i) = (-1) ^ n * X ^ n.choose 2 * qPoch n := by
  rw [← Finset.prod_range_reflect]
  have h : ∀ j ∈ Finset.range n, (X : ℤ[X]) ^ n - X ^ (n - 1 - j) =
      (-1) * X ^ (n - 1 - j) * (1 - X ^ (j + 1)) := fun j hj => by
    have := Finset.mem_range.1 hj
    have e : (X : ℤ[X]) ^ (n - 1 - j) * X ^ (j + 1) = X ^ n := by
      rw [← pow_add]; congr 1; omega
    linear_combination -e
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum, qPoch]
  congr 2
  rw [Finset.sum_range_reflect (fun j => j) n, Finset.sum_range_id, Nat.choose_two_right]

/-- `∏_{j < n} (q ^ n - q ^ (n + j + 1)) = q ^ (n n) (q; q)_n`. -/
theorem prod_high (n : ℕ) :
    ∏ j ∈ Finset.range n, ((X : ℤ[X]) ^ n - X ^ (n + (j + 1))) = X ^ (n * n) * qPoch n := by
  have h : ∀ j ∈ Finset.range n, (X : ℤ[X]) ^ n - X ^ (n + (j + 1)) =
      X ^ n * (1 - X ^ (j + 1)) := fun j _ => by
    rw [pow_add]; ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul, qPoch]

set_option maxRecDepth 4000 in
/-- **Finite form of Jacobi's identity**:
`∑_{m ≤ n} (-1) ^ m (2m + 1) q ^ C(m + 1, 2) [2n + 1; n - m] = (q; q)_n ^ 2`. -/
theorem finite_jacobi (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℤ[X]) ^ m * (2 * (m : ℤ[X]) + 1) * X ^ (m + 1).choose 2 *
      gaussBinom (2 * n + 1) (n - m) = qPoch n ^ 2 := by
  set N := 2 * n + 1 with hN
  set w : ℤ[X][X] := X
  let f : ℕ → ℤ[X][X] := fun i => C ((X : ℤ[X]) ^ n) + (C (X : ℤ[X]) : ℤ[X][X]) ^ i * -w
  let G : ℕ → ℤ[X][X] := fun m => ∑ i ∈ Finset.range m, w ^ i
  -- the product, split at `i = n`
  have hprod : ∏ i ∈ Finset.range N, f i =
      C (X ^ n) * (1 - w) *
        ((∏ i ∈ Finset.range n, f i) * ∏ j ∈ Finset.range n, f (n + (j + 1))) := by
    rw [hN, show 2 * n + 1 = n + (n + 1) by ring, Finset.prod_range_add, Finset.prod_range_succ']
    have hf : f (n + 0) = C (X ^ n) * (1 - w) := by simp only [f, add_zero, map_pow]; ring
    rw [hf]
    ring
  -- the sum, paired by `k ↦ N - k`
  have hsum : ∑ k ∈ Finset.range (N + 1), C (jacA n k) * w ^ k =
      (1 - w) * ∑ k ∈ Finset.range (n + 1), C (jacA n k) * (w ^ k * G (N - 2 * k)) := by
    rw [hN, show 2 * n + 1 + 1 = (n + 1) + (n + 1) by ring, Finset.sum_range_add,
      ← Finset.sum_range_reflect (fun j => C (jacA n (n + 1 + j)) * w ^ (n + 1 + j)) (n + 1),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have e1 : n + 1 + (n + 1 - 1 - k) = 2 * n + 1 - k := by omega
    rw [e1, jacA_symm n k (by omega)]
    have hg := geom_sum_mul_neg w (2 * n + 1 - 2 * k)
    have e2 : w ^ (2 * n + 1 - k) = w ^ k * w ^ (2 * n + 1 - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    simp only [G, map_neg]
    rw [e2]
    linear_combination (-(C (jacA n k) * w ^ k)) * hg
  have h1 := prod_eq_sum_jacA n
  change ∏ i ∈ Finset.range N, f i = ∑ k ∈ Finset.range (N + 1), C (jacA n k) * w ^ k at h1
  rw [hprod, hsum] at h1
  have hw : (1 - w) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [w] at this
  have h2 : C (X ^ n) * ((∏ i ∈ Finset.range n, f i) * ∏ j ∈ Finset.range n, f (n + (j + 1))) =
      ∑ k ∈ Finset.range (n + 1), C (jacA n k) * (w ^ k * G (N - 2 * k)) := by
    refine mul_left_cancel₀ hw ?_
    linear_combination h1
  -- evaluate at `w = 1`
  have h3 := congrArg (Polynomial.eval 1) h2
  simp only [f, G, w, eval_mul, eval_C, eval_prod, eval_add, eval_pow, eval_neg, eval_X,
    eval_finsetSum, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_neg] at h3
  simp only [← sub_eq_add_neg, one_mul] at h3
  rw [prod_low, prod_high] at h3
  -- reflect the sum
  rw [← Finset.sum_range_reflect] at h3
  have h4 : ∀ m ∈ Finset.range (n + 1),
      jacA n (n + 1 - 1 - m) * (((N - 2 * (n + 1 - 1 - m) : ℕ) : ℤ[X])) =
      (-1 : ℤ[X]) ^ n * X ^ (n + n.choose 2 + n * n) * ((-1 : ℤ[X]) ^ m * (2 * (m : ℤ[X]) + 1) *
        X ^ (m + 1).choose 2 * gaussBinom (2 * n + 1) (n - m)) := by
    intro m hm
    have hm := Finset.mem_range.1 hm
    rw [show n + 1 - 1 - m = n - m by omega, show N - 2 * (n - m) = 2 * m + 1 by omega, jacA,
      exp_center n m (by omega), pow_add _ (n + n.choose 2 + n * n)]
    have hs : (-1 : ℤ[X]) ^ (n - m) = (-1) ^ n * (-1) ^ m := by
      have e : (-1 : ℤ[X]) ^ (n - m) * (-1) ^ m = (-1) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have e2 : ((-1 : ℤ[X]) ^ m) * (-1) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-1 : ℤ[X]) ^ m * e - (-1 : ℤ[X]) ^ (n - m) * e2
    rw [hs]
    push_cast
    ring
  rw [Finset.sum_congr rfl h4, ← Finset.mul_sum] at h3
  have hU : (-1 : ℤ[X]) ^ n * X ^ (n + n.choose 2 + n * n) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ X_ne_zero)
  refine (mul_left_cancel₀ hU ?_).symm
  rw [← h3]
  ring

/-! ### The congruence -/

/-- `∑_{k < K} (-1) ^ k (2k + 1) q ^ C(k + 1, 2)`, Jacobi's series cut to `K` terms. -/
noncomputable def jacobiSum (K : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range K, (-1 : ℤ[X]) ^ k * (2 * (k : ℤ[X]) + 1) * X ^ (k + 1).choose 2

theorem eval_zero_qPoch (m : ℕ) : (qPoch m).eval 0 = 1 := by
  simp [qPoch, eval_prod]

theorem not_X_dvd_qPoch (m : ℕ) : ¬(X : ℤ[X]) ∣ qPoch m := by
  rintro ⟨c, hc⟩
  have := congrArg (Polynomial.eval 0) hc
  simp [eval_zero_qPoch] at this

theorem X_pow_dvd_qPoch_sub {m a : ℕ} (h : m ≤ a) : (X : ℤ[X]) ^ (m + 1) ∣ qPoch a - qPoch m := by
  induction a, h using Nat.le_induction with
  | base => simp
  | succ a hma ih =>
    rw [qPoch_succ, show qPoch a * (1 - X ^ (a + 1)) - qPoch m =
      (qPoch a - qPoch m) - qPoch a * X ^ (a + 1) by ring]
    exact dvd_sub ih (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _)

/-- `[N; m] (q; q)_m ≡ 1 (mod q ^ (m + 1))` for `2m ≤ N`. -/
theorem X_pow_dvd_gaussBinom_mul_sub {N m : ℕ} (h : 2 * m ≤ N) :
    (X : ℤ[X]) ^ (m + 1) ∣ gaussBinom N m * qPoch m - 1 := by
  have hg := gaussBinom_mul (by omega : m ≤ N)
  have h1 := X_pow_dvd_qPoch_sub (by omega : m ≤ N - m)
  have h2 := X_pow_dvd_qPoch_sub (by omega : m ≤ N)
  refine prime_X.pow_dvd_of_dvd_mul_left (m + 1) (not_X_dvd_qPoch m) ?_
  have : qPoch m * (gaussBinom N m * qPoch m - 1) =
      -(gaussBinom N m * qPoch m) * (qPoch (N - m) - qPoch m) + (qPoch N - qPoch m) := by
    rw [← hg]; ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left h1 _) h2

theorem le_choose_two_succ (k : ℕ) : k ≤ (k + 1).choose 2 := by
  have := two_mul_choose_two_add (k + 1)
  nlinarith

/-- **Jacobi's identity, to order `n`**: `q ^ (n + 1) ∣ J_{n+1} - (q; q)_n ^ 3`. -/
theorem jacobi_congr (n : ℕ) : (X : ℤ[X]) ^ (n + 1) ∣ jacobiSum (n + 1) - qPoch n ^ 3 := by
  have h := finite_jacobi n
  have e : jacobiSum (n + 1) - qPoch n ^ 3 = -∑ m ∈ Finset.range (n + 1),
      (-1 : ℤ[X]) ^ m * (2 * (m : ℤ[X]) + 1) * X ^ (m + 1).choose 2 *
        (gaussBinom (2 * n + 1) (n - m) * qPoch n - 1) := by
    rw [show qPoch n ^ 3 = qPoch n ^ 2 * qPoch n by ring, ← h, Finset.sum_mul, jacobiSum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [e]
  refine (Finset.dvd_sum fun m hm => ?_).neg_right
  have hm := Finset.mem_range.1 hm
  have h1 := X_pow_dvd_gaussBinom_mul_sub (N := 2 * n + 1) (m := n - m) (by omega)
  have h2 := X_pow_dvd_qPoch_sub (by omega : n - m ≤ n)
  have h3 : (X : ℤ[X]) ^ (n - m + 1) ∣ gaussBinom (2 * n + 1) (n - m) * qPoch n - 1 := by
    have : gaussBinom (2 * n + 1) (n - m) * qPoch n - 1 =
        (gaussBinom (2 * n + 1) (n - m) * qPoch (n - m) - 1) +
          gaussBinom (2 * n + 1) (n - m) * (qPoch n - qPoch (n - m)) := by ring
    rw [this]
    exact dvd_add h1 (Dvd.dvd.mul_left h2 _)
  have h4 : (X : ℤ[X]) ^ (n + 1) ∣ X ^ (m + 1).choose 2 * X ^ (n - m + 1) := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by have := le_choose_two_succ m; omega)
  exact h4.trans (by
    rw [show (-1 : ℤ[X]) ^ m * (2 * (m : ℤ[X]) + 1) * X ^ (m + 1).choose 2 *
      (gaussBinom (2 * n + 1) (n - m) * qPoch n - 1) =
      ((-1 : ℤ[X]) ^ m * (2 * (m : ℤ[X]) + 1)) * (X ^ (m + 1).choose 2 *
        (gaussBinom (2 * n + 1) (n - m) * qPoch n - 1)) by ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul_left _ h3) _)

/-- Terms with `C(k + 1, 2) > n` do not matter modulo `q ^ (n + 1)`. -/
theorem X_pow_dvd_jacobiSum_sub {n a b : ℕ} (ha : n + 1 ≤ (a + 1).choose 2)
    (hb : n + 1 ≤ (b + 1).choose 2) : (X : ℤ[X]) ^ (n + 1) ∣ jacobiSum a - jacobiSum b := by
  have key : ∀ a j, n + 1 ≤ (a + 1).choose 2 →
      (X : ℤ[X]) ^ (n + 1) ∣ jacobiSum (a + j) - jacobiSum a := by
    intro a j ha
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, jacobiSum, Finset.sum_range_succ, ← jacobiSum,
        show jacobiSum (a + j) + (-1 : ℤ[X]) ^ (a + j) * (2 * ((a + j : ℕ) : ℤ[X]) + 1) *
          X ^ (a + j + 1).choose 2 - jacobiSum a = (jacobiSum (a + j) - jacobiSum a) +
          (-1 : ℤ[X]) ^ (a + j) * (2 * ((a + j : ℕ) : ℤ[X]) + 1) * X ^ (a + j + 1).choose 2 by ring]
      refine dvd_add ih (Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _)
      exact ha.trans (Nat.choose_le_choose 2 (by omega))
  rcases Nat.le_total a b with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have := key a j ha
    rw [← neg_sub]
    exact this.neg_right
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key b j hb

/-- **The eighth power**: `q ^ (n + 1) ∣ J_K ^ 8 - (q; q)_n ^ 24` once `C(K + 1, 2) > n`. -/
theorem X_pow_dvd_jacobiSum_pow_sub {n K : ℕ} (hK : n + 1 ≤ (K + 1).choose 2) :
    (X : ℤ[X]) ^ (n + 1) ∣ jacobiSum K ^ 8 - qPoch n ^ 24 := by
  have h1 := X_pow_dvd_jacobiSum_sub (n := n) hK (b := n + 1)
    (by have := le_choose_two_succ (n + 1); omega)
  have h2 : (X : ℤ[X]) ^ (n + 1) ∣ jacobiSum K - qPoch n ^ 3 := by
    rw [show jacobiSum K - qPoch n ^ 3 = (jacobiSum K - jacobiSum (n + 1)) +
      (jacobiSum (n + 1) - qPoch n ^ 3) by ring]
    exact dvd_add h1 (jacobi_congr n)
  rw [show qPoch n ^ 24 = (qPoch n ^ 3) ^ 8 by ring]
  exact h2.trans (sub_dvd_pow_sub_pow _ _ 8)

end Azurite.RamanujanTau
