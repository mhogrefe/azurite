/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.KroneckerBits
public import Azurite.AzPolynomial.Equiv.KroneckerInt
public import Azurite.AzNat.Equiv.KroneckerBits
public import Azurite.AzNat.Equiv.Square.Dispatch

@[expose] public section

/-!
# Kronecker multiplication with blocks of bits is multiplication

`mulKroneckerBitsNat_eq_mulBasecase`, `mulKroneckerBitsInt_eq_mulBasecase`, hence
`toPoly_mulKroneckerBitsNat`, `toPoly_mulKroneckerBitsInt`.  The arguments of
`mulKroneckerNat_eq_mulBasecase` and `mulKroneckerInt_eq_mulBasecase` with `B = 2^b`: the
packed numbers are the values of the factors at `B` (`AzNat.packBits_toNat_eval`), the
coefficients of the product are below `B` (below `B / 2` in absolute value for `AzInt`), so they
are the base-`B` digits of the product (of the product plus `∑ (B/2) Bᵏ`).  A square packs once:
`(packBits b p)² = packBits b p · packBits b q` for `p = q`.
-/

open Polynomial

namespace Azurite.AzPolynomial

/-- `n · 2^s₁ · 2^s₂ < 2^(s₁ + s₂ + log₂ n + 1)`. -/
theorem bits_width_bound (s₁ s₂ n : ℕ) :
    n * (2 ^ s₁ * 2 ^ s₂) < 2 ^ (s₁ + s₂ + n.log2 + 1) := by
  have := Nat.lt_log2_self (n := n)
  calc n * (2 ^ s₁ * 2 ^ s₂) < 2 ^ (n.log2 + 1) * (2 ^ s₁ * 2 ^ s₂) :=
        Nat.mul_lt_mul_of_pos_right this (by positivity)
    _ = 2 ^ (s₁ + s₂ + n.log2 + 1) := by rw [← pow_add, ← pow_add]; congr 1; omega

theorem mulKroneckerBitsNat_eq_mulBasecase (p q : AzPolynomial AzNat) :
    mulKroneckerBitsNat p q = mulBasecase p q := by
  unfold mulKroneckerBitsNat mulBasecase
  split
  · rfl
  · dsimp only
    congr 1
    congr 1
    funext k
    obtain ⟨k, -⟩ := k
    dsimp only
    set s₁ := AzNat.maxSize p.coeffs
    set s₂ := AzNat.maxSize q.coeffs
    set b := s₁ + s₂ + (p.coeffs.size + q.coeffs.size).log2 + 1
    have hx : (if p = q then AzNat.square (AzNat.packBits b p.coeffs)
        else AzNat.packBits b p.coeffs * AzNat.packBits b q.coeffs).toNat =
        (AzNat.packBits b p.coeffs).toNat * (AzNat.packBits b q.coeffs).toNat := by
      split
      · next h => subst h; rw [AzNat.toNat_square, sq]
      · exact AzNat.toNat_mul _ _
    apply AzNat.toNat_injective
    rw [AzNat.getBits_mul_toNat b p.coeffs q.coeffs (2 ^ s₁) (2 ^ s₂)
      (fun c hc => (AzNat.toNat_lt_two_pow_maxSize _ c hc).le)
      (fun c hc => (AzNat.toNat_lt_two_pow_maxSize _ c hc).le)
      (bits_width_bound s₁ s₂ _) _ hx]
    change _ = AzNat.toNatRingHom _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, natList_getD, natList_getD]
    rfl

@[simp] theorem toPoly_mulKroneckerBitsNat (p q : AzPolynomial AzNat) :
    AzPolynomial.toPoly (mulKroneckerBitsNat p q) =
      AzPolynomial.toPoly p * AzPolynomial.toPoly q := by
  rw [mulKroneckerBitsNat_eq_mulBasecase, toPoly_mulBasecase]

/-- The signed packed number is the value of `signedPoly` at `2^b`. -/
theorem packBitsInt_toInt (b : ℕ) (a : Array AzInt) :
    (packBitsInt b a).toInt = (signedPoly a).eval (((2 ^ b : ℕ) : ℤ)) := by
  unfold packBitsInt signedPoly
  rw [AzInt.toInt_sub, toInt_toAzInt, toInt_toAzInt, AzNat.packBits_toNat_eval,
    AzNat.packBits_toNat_eval, eval_sub, eval_natCast_map, eval_natCast_map]
  rfl

theorem abs_toInt_le_maxSize (a : Array AzInt) (i : ℕ) :
    |(a[i]?.getD 0).toInt| ≤ ((2 ^ AzNat.maxSize (a.map AzInt.abs) : ℕ) : ℤ) := by
  by_cases hi : i < a.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some, abs_toInt]
    exact_mod_cast (AzNat.toNat_lt_two_pow_maxSize (a.map AzInt.abs) a[i].abs
      (Array.mem_map.mpr ⟨a[i], Array.getElem_mem hi, rfl⟩)).le
  · rw [Array.getElem?_eq_none (by omega)]
    simp

theorem mulKroneckerBitsInt_eq_mulBasecase (p q : AzPolynomial AzInt) :
    mulKroneckerBitsInt p q = mulBasecase p q := by
  unfold mulKroneckerBitsInt mulBasecase
  split
  · rfl
  · next hne =>
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
    obtain ⟨hp, hq⟩ := hne
    dsimp only
    congr 1
    congr 1
    funext k
    obtain ⟨k, hk0⟩ := k
    dsimp only
    obtain ⟨n, hn⟩ : ∃ n, n = p.coeffs.size + q.coeffs.size := ⟨_, rfl⟩
    have hk : k < n - 1 := hn ▸ hk0
    rw [← hn]
    obtain ⟨s₁, hs₁⟩ : ∃ s, s = AzNat.maxSize (p.coeffs.map AzInt.abs) := ⟨_, rfl⟩
    obtain ⟨s₂, hs₂⟩ : ∃ s, s = AzNat.maxSize (q.coeffs.map AzInt.abs) := ⟨_, rfl⟩
    rw [← hs₁, ← hs₂]
    obtain ⟨b, hbdef⟩ : ∃ b, b = s₁ + s₂ + n.log2 + 2 := ⟨_, rfl⟩
    rw [← hbdef]
    obtain ⟨half, hhalf⟩ : ∃ h : ℕ, h = 2 ^ (b - 1) := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = 2 ^ b := ⟨_, rfl⟩
    have hB2 : B = 2 * half := by
      rw [hBdef, hhalf, ← pow_succ']
      congr 1
      omega
    -- the bound `n · M₁ M₂ < half`
    have hbound : n * (2 ^ s₁ * 2 ^ s₂) < half := by
      rw [hhalf, show b - 1 = s₁ + s₂ + n.log2 + 1 by omega]
      exact bits_width_bound s₁ s₂ n
    -- the product polynomial
    obtain ⟨R, hR⟩ : ∃ R : ℤ[X], R = signedPoly p.coeffs * signedPoly q.coeffs := ⟨_, rfl⟩
    have hcoeff : ∀ i, R.coeff i =
        ∑ j ∈ Finset.range (i + 1), (p.coeff j).toInt * (q.coeff (i - j)).toInt := by
      intro i
      rw [hR, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (signedPoly p.coeffs).coeff a * (signedPoly q.coeffs).coeff b)]
      simp only [signedPoly_coeff]
      rfl
    have hzero : ∀ i, n - 1 ≤ i → R.coeff i = 0 := by
      intro i hi
      rw [hcoeff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjp : p.coeffs.size ≤ j
      · have : p.coeff j = 0 := by
          unfold coeff
          rw [Array.getElem?_eq_none hjp]
          rfl
        rw [this]
        simp
      · have : q.coeff (i - j) = 0 := by
          unfold coeff
          rw [Array.getElem?_eq_none (by omega)]
          rfl
        rw [this]
        simp
    have habs : ∀ i, i < n - 1 → |R.coeff i| < (half : ℤ) := by
      intro i hi
      rw [hcoeff]
      have h1 : |∑ j ∈ Finset.range (i + 1), (p.coeff j).toInt * (q.coeff (i - j)).toInt| ≤
          ∑ j ∈ Finset.range (i + 1), |(p.coeff j).toInt * (q.coeff (i - j)).toInt| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ j ∈ Finset.range (i + 1), |(p.coeff j).toInt * (q.coeff (i - j)).toInt| ≤
          (Finset.range (i + 1)).card •
            (((2 ^ s₁ : ℕ) : ℤ) * ((2 ^ s₂ : ℕ) : ℤ)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hs₁ ▸ abs_toInt_le_maxSize p.coeffs j)
          (hs₂ ▸ abs_toInt_le_maxSize q.coeffs (i - j))
          (abs_nonneg _) (by positivity)
      rw [Finset.card_range, nsmul_eq_mul] at h2
      have h3 : ((i + 1 : ℕ) : ℤ) * (((2 ^ s₁ : ℕ) : ℤ) * ((2 ^ s₂ : ℕ) : ℤ)) <
          (half : ℤ) := by
        have : (i + 1) * (2 ^ s₁ * 2 ^ s₂) < half :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hbound
        exact_mod_cast this
      linarith
    -- the value of the signed product
    have hprod : ((if p = q then (AzNat.square (packBitsInt b p.coeffs).abs).toAzInt
        else packBitsInt b p.coeffs * packBitsInt b q.coeffs).toInt) =
        (packBitsInt b p.coeffs).toInt * (packBitsInt b q.coeffs).toInt := by
      split
      · next h =>
        subst h
        rw [toInt_toAzInt, AzNat.toNat_square, Nat.cast_pow, ← abs_toInt, sq_abs, sq]
      · exact AzInt.toInt_mul _ _
    have hX : ((if p = q then (AzNat.square (packBitsInt b p.coeffs).abs).toAzInt
        else packBitsInt b p.coeffs * packBitsInt b q.coeffs).toInt) =
        ∑ i ∈ Finset.range (n - 1), R.coeff i * (B : ℤ) ^ i := by
      rw [hprod, packBitsInt_toInt, packBitsInt_toInt, ← eval_mul, ← hR, ← hBdef]
      refine eval_eq_sum_range' ?_ _
      have : R.natDegree ≤ n - 2 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hzero N (by omega)
      omega
    -- the offset
    have hhalf_lt : half < B := by omega
    have hoff : (AzNat.packBits b (Array.replicate (n - 1) (AzNat.pow2 (b - 1)))).toNat =
        ∑ i ∈ Finset.range (n - 1), half * B ^ i := by
      rw [AzNat.toNat_packBits, Array.size_replicate]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Array.getElem?_replicate, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.1 hi)),
        Option.getD_some, AzNat.toNat_pow2, ← hhalf, hBdef, pow_mul]
    -- the digits
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun i => (R.coeff i + half).toNat := ⟨_, rfl⟩
    have hgi : ∀ i, i < n - 1 → ((g i : ℕ) : ℤ) = R.coeff i + half := by
      intro i hi
      rw [hg]
      have := abs_lt.mp (habs i hi)
      exact Int.toNat_of_nonneg (by linarith)
    have hgB : ∀ i, i < n - 1 → g i < B := by
      intro i hi
      have h1 := hgi i hi
      have := abs_lt.mp (habs i hi)
      have : ((g i : ℕ) : ℤ) < (B : ℤ) := by rw [h1, hB2]; push_cast; linarith
      exact_mod_cast this
    have hY : (((if p = q then (AzNat.square (packBitsInt b p.coeffs).abs).toAzInt
        else packBitsInt b p.coeffs * packBitsInt b q.coeffs) +
        (AzNat.packBits b
          (Array.replicate (n - 1) (AzNat.pow2 (b - 1)))).toAzInt).abs).toNat
        = ∑ i ∈ Finset.range (n - 1), g i * B ^ i := by
      apply toNat_abs_of_toInt
      rw [AzInt.toInt_add, hX, toInt_toAzInt, hoff]
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hgi i (Finset.mem_range.mp hi)]
      ring
    apply AzInt.ringEquivInt.injective
    show AzInt.toInt _ = AzInt.toInt _
    rw [AzInt.toInt_sub, toInt_toAzInt, toInt_toAzInt, AzNat.toNat_getBits,
      Nat.add_sub_cancel_left, hY, AzNat.toNat_pow2, ← hhalf, pow_mul, ← hBdef,
      sum_div_pow_mod B (n - 1) g hgB k hk, hgi k hk, add_sub_cancel_right, hcoeff]
    change _ = AzInt.toIntRingHom _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    rfl

@[simp] theorem toPoly_mulKroneckerBitsInt (p q : AzPolynomial AzInt) :
    AzPolynomial.toPoly (mulKroneckerBitsInt p q) =
      AzPolynomial.toPoly p * AzPolynomial.toPoly q := by
  rw [mulKroneckerBitsInt_eq_mulBasecase, toPoly_mulBasecase]

end Azurite.AzPolynomial
