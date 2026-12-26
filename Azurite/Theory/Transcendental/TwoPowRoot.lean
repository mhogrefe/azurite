/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# The parts of a `2^k`-th root

Let `K` be a subfield of `ℂ` that contains `i` and is closed under conjugation, such as `ℚ(i)`, and let `x`
be a complex number that is not in `K`, although some `x ^ 2 ^ k` is.  Then a part of `x` that lies in `K` is
`0` (`re_eq_zero_of_two_pow_mem`, `im_eq_zero_of_two_pow_mem`).  So for a dyadic exponent `m / 2^k` in lowest
terms, a part of `z ^ (m / 2^k)`, `z ∈ ℚ(i)`, is `0` or irrational, unless the principal `2^k`-th root of `z`
is in `ℚ(i)`.

The polynomial `X ^ 2 ^ j - a` is irreducible over a field in which `-1` is a square and `a` is not
(`irreducible_X_pow_two_pow_sub_C`).  So every polynomial over `K` that vanishes at `x` also vanishes at `-x`.
If the real part `c / 2` of `x` is in `K`, then `conj x = c - x`, and therefore `|c + x| = |x| = |c - x|`, which
gives `c = 0`.
-/

namespace Azurite

open Polynomial

/-- Over a field in which `-1` is a square and `a` is not, `X ^ 2 ^ j - a` is irreducible. -/
theorem irreducible_X_pow_two_pow_sub_C (j : ℕ) : ∀ (K : Type) [Field K] (i a : K), i ^ 2 = -1 →
    (∀ b : K, b ^ 2 ≠ a) → Irreducible (X ^ 2 ^ j - C a) := by
  induction j with
  | zero => intro K _ i a _ _; simpa using irreducible_X_sub_C a
  | succ j ih =>
    intro K _ i a hi ha
    have h2 : Irreducible (X ^ 2 - C a) := irreducible_X_pow_sub_C_of_prime Nat.prime_two ha
    rw [pow_succ]
    have : Fact (Irreducible (X ^ 2 - C a)) := ⟨h2⟩
    refine irreducible_X_pow_mul_sub_C h2 (ih (AdjoinRoot (X ^ 2 - C a)) (algebraMap K _ i) _
      (by rw [← map_pow, hi, map_neg, map_one]) fun b hb => ?_)
    -- the norm of a square root of `√a` would give a square root of `a`
    have hn := congrArg (Algebra.norm K) hb
    rw [map_pow, norm_root_X_pow_sub_C two_ne_zero] at hn
    exact ha (i * Algebra.norm K b) (by rw [mul_pow, hi, hn]; ring)

section

variable (K : Subfield ℂ) (hI : Complex.I ∈ K) {x : ℂ} {k : ℕ}
include hI

/-- Every polynomial over `K` that vanishes at `x` vanishes at `-x`. -/
theorem aeval_neg_of_two_pow_mem (hx : x ∉ K) (hk : x ^ 2 ^ k ∈ K) :
    ∃ j, x ^ 2 ^ j ∈ K ∧ ∀ P : K[X], aeval x P = 0 → aeval (-x) P = 0 := by
  classical
  have hex : ∃ j, x ^ 2 ^ j ∈ K := ⟨k, hk⟩
  set j := Nat.find hex with hj
  have hjm : x ^ 2 ^ j ∈ K := Nat.find_spec hex
  have hj0 : j ≠ 0 := fun h => hx (by rw [h] at hjm; simpa using hjm)
  obtain ⟨l, hl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have hmin : x ^ 2 ^ l ∉ K := Nat.find_min hex (by omega)
  refine ⟨j, hjm, fun P hP => ?_⟩
  have hirr : Irreducible (X ^ 2 ^ j - C (⟨_, hjm⟩ : K)) := by
    refine irreducible_X_pow_two_pow_sub_C j K ⟨_, hI⟩ _ (Subtype.ext (by simp)) fun b hb => ?_
    have hb' : (b : ℂ) ^ 2 = (x ^ 2 ^ l) ^ 2 := by
      have := congrArg (Subtype.val) hb
      rw [← pow_mul, ← pow_succ, ← hl]
      exact this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb' with h | h
    · exact hmin (h ▸ b.2)
    · exact hmin (by rw [← neg_eq_iff_eq_neg.mpr h]; exact K.neg_mem b.2)
  have hroot : ∀ y : ℂ, y ^ 2 ^ j = x ^ 2 ^ j → aeval y (X ^ 2 ^ j - C (⟨_, hjm⟩ : K)) = 0 := fun y hy => by
    rw [map_sub, map_pow, aeval_X, aeval_C, hy]
    exact sub_self _
  have hmon : (X ^ 2 ^ j - C (⟨_, hjm⟩ : K)).Monic := monic_X_pow_sub_C _ (by positivity)
  have hdvd := minpoly.dvd K x hP
  rw [← minpoly.eq_of_irreducible_of_monic hirr (hroot x rfl) hmon] at hdvd
  obtain ⟨Q, rfl⟩ := hdvd
  rw [map_mul, hroot (-x) (by rw [hl, pow_succ', pow_mul, pow_mul, neg_sq]), zero_mul]

/-- If `conj x = s x + c` with `s = ±1` and `c ∈ K`, then `c = 0`. -/
theorem eq_zero_of_conj_eq (hK : ∀ y ∈ K, (starRingEnd ℂ) y ∈ K) (hx : x ∉ K) (hk : x ^ 2 ^ k ∈ K)
    {s c : ℂ} (hs : s = 1 ∨ s = -1) (hc : c ∈ K) (h : (starRingEnd ℂ) x = s * x + c) : c = 0 := by
  obtain ⟨j, hj, hP⟩ := aeval_neg_of_two_pow_mem K hI hx hk
  have hsK : s ∈ K := by rcases hs with rfl | rfl; exacts [K.one_mem, K.neg_mem K.one_mem]
  set P : K[X] := (C ⟨s, hsK⟩ * X + C ⟨c, hc⟩) ^ 2 ^ j - C ⟨_, hK _ hj⟩ with hPdef
  have hev : ∀ y : ℂ, aeval y P = (s * y + c) ^ 2 ^ j - (starRingEnd ℂ) (x ^ 2 ^ j) := fun y => by
    rw [hPdef]
    simp only [map_sub, map_pow, map_add, map_mul, aeval_X, aeval_C]
    rfl
  have h1 := hP P (by rw [hev, ← h, map_pow, sub_self])
  rw [hev, sub_eq_zero, map_pow] at h1
  have h2 : ‖s * -x + c‖ = ‖x‖ := by
    have h3 := congrArg norm h1
    rw [norm_pow, norm_pow, Complex.norm_conj] at h3
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by positivity)).mp h3
  have h4 : ‖s * x + c‖ = ‖x‖ := by rw [← h, Complex.norm_conj]
  have h5 := parallelogram_law_with_norm ℝ c (s * x)
  have hsn : ‖s * x‖ = ‖x‖ := by rcases hs with rfl | rfl <;> simp
  rw [add_comm c, h4, sub_eq_add_neg, add_comm c, ← mul_neg, h2, hsn] at h5
  have : ‖c‖ * ‖c‖ = 0 := by linarith
  exact norm_eq_zero.mp (mul_self_eq_zero.mp this)

/-- If `x ∉ K` but `x ^ 2 ^ k ∈ K`, and the real part of `x` is in `K`, it is `0`. -/
theorem re_eq_zero_of_two_pow_mem (hK : ∀ y ∈ K, (starRingEnd ℂ) y ∈ K) (hx : x ∉ K)
    (hk : x ^ 2 ^ k ∈ K) (hre : (x.re : ℂ) ∈ K) : x.re = 0 := by
  have h := eq_zero_of_conj_eq K hI hK hx hk (Or.inr rfl) (K.add_mem hre hre)
    (by apply Complex.ext <;> simp)
  have := congrArg Complex.re h
  simp at this
  linarith

/-- If `x ∉ K` but `x ^ 2 ^ k ∈ K`, and the imaginary part of `x` is in `K`, it is `0`. -/
theorem im_eq_zero_of_two_pow_mem (hK : ∀ y ∈ K, (starRingEnd ℂ) y ∈ K) (hx : x ∉ K)
    (hk : x ^ 2 ^ k ∈ K) (him : (x.im : ℂ) ∈ K) : x.im = 0 := by
  have h := eq_zero_of_conj_eq K hI hK hx hk (Or.inl rfl)
    (K.neg_mem (K.mul_mem (K.add_mem him him) hI)) (by apply Complex.ext <;> simp)
  have := congrArg Complex.im h
  simp at this
  linarith

end

end Azurite
