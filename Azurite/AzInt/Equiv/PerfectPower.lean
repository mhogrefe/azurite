/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.PerfectPower
public import Azurite.AzInt.Equiv.Add
public import Azurite.AzNat.Equiv.PerfectPower
public import Azurite.AzNat.Equiv.Pow

@[expose] public section

/-!
# Correctness of `AzInt.expressAsPower` and `AzInt.isPerfectPower`

`expressAsPower_eq_some`: a decomposition `x ^ k = z` with `k > 1`, `k` odd for `z < 0`,
and `k` maximal (every exponent `j > 1` of `z` divides it) for `|z| ≥ 2`;
`expressAsPower_eq_none_iff`, `isPerfectPower_eq_true_iff`: exactly on the perfect powers
(`IsPerfectPowerInt`).  Maximality for `z ≤ -2`: an exponent of `z` is odd and divides
`K = 2 ^ v o` (`AzNat.expressAsPower_exponent_dvd`), hence divides `o`.
-/

namespace Azurite.AzInt

/-- `twoAdicSplit` splits `K = 2 ^ v o` with `o` odd. -/
theorem twoAdicSplit_spec (fuel K : ℕ) (hK : 0 < K) (hf : K ≤ fuel) :
    2 ^ (twoAdicSplit fuel K).1 * (twoAdicSplit fuel K).2 = K ∧ Odd (twoAdicSplit fuel K).2 := by
  induction fuel generalizing K with
  | zero => omega
  | succ f ih =>
    unfold twoAdicSplit
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (K / 2) (by omega) (by omega)
      refine ⟨?_, h2⟩
      rw [pow_succ, mul_comm _ 2, mul_assoc, h1]; omega
    · refine ⟨by simp, ?_⟩
      rw [Nat.odd_iff]; omega

/-- The value of a nonnegative `AzInt`. -/
theorem toInt_of_sign {z : AzInt} (h : z.sign = true) : z.toInt = z.abs.toNat := by
  unfold toInt; simp [h]

/-- The value of a negative `AzInt`, whose magnitude is nonzero. -/
theorem toInt_of_not_sign {z : AzInt} (h : z.sign = false) :
    z.toInt = -(z.abs.toNat : ℤ) ∧ 0 < z.abs.toNat := by
  refine ⟨by unfold toInt; simp [h], Nat.pos_of_ne_zero fun h0 => ?_⟩
  have : z.abs = 0 := AzNat.toNat_injective (by rw [h0, AzNat.toNat_zero])
  rw [z.zero_sign this] at h; exact absurd h (by decide)

/-- **`expressAsPower` returns the decomposition with the largest exponent.** -/
theorem expressAsPower_eq_some {z x : AzInt} {k : ℕ} (h : z.expressAsPower = some (x, k)) :
    1 < k ∧ x.toInt ^ k = z.toInt ∧ (z.toInt < 0 → Odd k) ∧
      (2 ≤ |z.toInt| → ∀ (y : ℤ) (j : ℕ), 1 < j → y ^ j = z.toInt → j ∣ k) := by
  unfold expressAsPower at h
  by_cases hs : z.sign = true
  · simp only [hs, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨⟨b, K⟩, hb, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hK, hbK, -⟩ := AzNat.expressAsPower_eq_some hb
    have hz := toInt_of_sign hs
    have hx : b.toAzInt.toInt = b.toNat := rfl
    refine ⟨hK, by rw [hx, hz]; exact_mod_cast hbK, fun hneg => by rw [hz] at hneg; omega, ?_⟩
    intro h2 y j hj hy
    rw [hz] at h2 hy
    have hn : 2 ≤ z.abs.toNat := by rw [abs_of_nonneg (by positivity)] at h2; exact_mod_cast h2
    refine AzNat.expressAsPower_exponent_dvd hb hn hj (y := y.natAbs) ?_
    have := congrArg Int.natAbs hy
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  · have hs' : z.sign = false := by simpa using hs
    obtain ⟨hz, hpos⟩ := toInt_of_not_sign hs'
    simp only [hs', Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : z.abs.beqUInt64 1 = true
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hn1 : z.abs.toNat = 1 := by rw [AzNat.beqUInt64_eq] at h1; exact h1
      refine ⟨by norm_num, ?_, fun _ => by decide, ?_⟩
      · rw [hz, hn1, toInt_neg, toInt_one]; norm_num
      · intro h2; rw [hz, hn1] at h2; norm_num at h2
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      have hn : 2 ≤ z.abs.toNat := by
        rw [AzNat.beqUInt64_eq] at h1
        have : z.abs.toNat ≠ 1 := h1
        omega
      rcases he : AzNat.expressAsPower z.abs with _ | ⟨b, K⟩
      · rw [he] at h; exact absurd h (by simp)
      rw [he] at h
      simp only [] at h
      split_ifs at h with ho
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hK, hbK, -⟩ := AzNat.expressAsPower_eq_some he
      obtain ⟨hvo, hodd⟩ := twoAdicSplit_spec K K (by omega) le_rfl
      generalize twoAdicSplit K K = vo at hvo hodd ho ⊢
      obtain ⟨v, o⟩ := vo
      simp only [] at hvo hodd ho ⊢
      have ho1 : 1 < o := by obtain ⟨c, rfl⟩ := hodd; omega
      refine ⟨ho1, ?_, fun _ => hodd, ?_⟩
      · rw [toInt_neg, AzNat.toInt_toAzInt, AzNat.toNat_pow, hodd.neg_pow, hz, ← hbK, ← hvo]
        push_cast; rw [← pow_mul]
      · intro _ y j hj hy
        rw [hz] at hy
        have hjodd : Odd j := by
          by_contra he'
          rw [Nat.not_odd_iff_even] at he'
          have := he'.pow_nonneg y
          omega
        have hyn : y.natAbs ^ j = z.abs.toNat := by
          have := congrArg Int.natAbs hy
          rwa [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast] at this
        have hjK := AzNat.expressAsPower_exponent_dvd he hn hj hyn
        rw [← hvo] at hjK
        exact (Nat.Coprime.pow_right v (Nat.coprime_two_right.mpr hjodd)).dvd_of_dvd_mul_left hjK

/-- **`expressAsPower` fails exactly on the integers that are not perfect powers.** -/
theorem expressAsPower_eq_none_iff (z : AzInt) :
    z.expressAsPower = none ↔ ¬ IsPerfectPowerInt z.toInt := by
  constructor
  · intro hnone hpp
    unfold expressAsPower at hnone
    by_cases hs : z.sign = true
    · simp only [hs, ↓reduceIte, Option.map_eq_none_iff] at hnone
      rw [toInt_of_sign hs, isPerfectPowerInt_natCast_iff] at hpp
      exact (AzNat.expressAsPower_eq_none_iff _).mp hnone hpp
    · have hs' : z.sign = false := by simpa using hs
      obtain ⟨hz, hpos⟩ := toInt_of_not_sign hs'
      simp only [hs', Bool.false_eq_true, ↓reduceIte] at hnone
      by_cases h1 : z.abs.beqUInt64 1 = true
      · simp [h1] at hnone
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnone
      have hn : 2 ≤ z.abs.toNat := by
        rw [AzNat.beqUInt64_eq] at h1
        have : z.abs.toNat ≠ 1 := h1
        omega
      rw [hz, isPerfectPowerInt_neg_iff hn] at hpp
      obtain ⟨y, j, hj, hjodd, hy⟩ := hpp
      rcases he : AzNat.expressAsPower z.abs with _ | ⟨b, K⟩
      · exact (AzNat.expressAsPower_eq_none_iff _).mp he ⟨y, j, hj, hy⟩
      rw [he] at hnone
      simp only [] at hnone
      obtain ⟨hK, -, -⟩ := AzNat.expressAsPower_eq_some he
      obtain ⟨hvo, -⟩ := twoAdicSplit_spec K K (by omega) le_rfl
      split_ifs at hnone with ho
      · have hjK := AzNat.expressAsPower_exponent_dvd he hn hj hy
        rw [← hvo, ho, mul_one] at hjK
        have := (Nat.Coprime.pow_right (twoAdicSplit K K).1
          (Nat.coprime_two_right.mpr hjodd)).eq_one_of_dvd hjK
        omega
  · intro hnp
    rcases h : z.expressAsPower with _ | ⟨x, k⟩
    · rfl
    · obtain ⟨hk, hx, -, -⟩ := expressAsPower_eq_some h
      exact absurd ⟨x.toInt, k, hk, hx⟩ hnp

/-- **Correctness of the integer perfect-power test.** -/
theorem isPerfectPower_eq_true_iff (z : AzInt) :
    z.isPerfectPower = true ↔ IsPerfectPowerInt z.toInt := by
  unfold isPerfectPower
  by_cases hs : z.sign = true
  · simp only [hs, ↓reduceIte]
    rw [AzNat.isPerfectPower_eq_true_iff, toInt_of_sign hs, isPerfectPowerInt_natCast_iff]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [Option.isSome_iff_ne_none, Ne, expressAsPower_eq_none_iff, not_not]

end Azurite.AzInt
