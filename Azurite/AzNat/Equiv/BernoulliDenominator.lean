/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.BernoulliDenominator
public import Azurite.AzNat.Equiv.Prime.IsPrime
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Mathlib.NumberTheory.Bernoulli

@[expose] public section

/-!
# Equivalence: the denominator of a Bernoulli number

`bernoulliNumberDenominator_eq`: `bernoulliNumberDenominator n` is `(bernoulli n).den` in
Mathlib's convention (`B_1 = −1/2`; the denominators are those of `bernoulli'` too).  The even
case goes through `toNat_bernoulliDenLoop` (the loop is the product over the primes `p < n + 2`
with `(p − 1) ∣ n`) and `den_bernoulli_two_mul`, which reads the denominator off Mathlib's
`Bernoulli.vonStaudt_clausen` with `den_sum_one_div_primes` (a sum of reciprocals of distinct
primes has their product as denominator).
-/

namespace Azurite.AzNat

open Finset

/-- Adding `1/p` for a prime `p` not dividing the denominator multiplies it by `p`. -/
theorem den_add_one_div_prime (a : ℚ) {p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a.den) :
    (a + 1 / p).den = a.den * p := by
  have hpden : ((1 : ℚ) / p).den = p := by
    rw [one_div, Rat.inv_natCast_den, ite_eq_right_of_eq_false _ _ (eq_false hp.ne_zero)]
  have h1 : (a + 1 / p).den ∣ a.den * p := by
    have := Rat.add_den_dvd a (1 / p)
    rwa [hpden] at this
  have h2 : a.den ∣ (a + 1 / p).den * p := by
    have := Rat.add_den_dvd (a + 1 / p) (-(1 / p))
    rwa [add_neg_cancel_right, Rat.den_neg_eq_den, hpden] at this
  have h3 : p ∣ (a + 1 / p).den * a.den := by
    have := Rat.add_den_dvd (a + 1 / p) (-a)
    rwa [show a + 1 / p + -a = 1 / p by ring, Rat.den_neg_eq_den, hpden] at this
  have hpD : p ∣ (a + 1 / p).den := (hp.dvd_mul.mp h3).resolve_right hpa
  have hcop : Nat.Coprime a.den p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
  exact Nat.dvd_antisymm h1
    (hcop.mul_dvd_of_dvd_of_dvd (hcop.dvd_of_dvd_mul_right h2) hpD)

/-- A sum of reciprocals of distinct primes has their product as denominator. -/
theorem den_sum_one_div_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, (1 : ℚ) / p).den = ∏ p ∈ P, p := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    have hpp : p.Prime := hP p (mem_insert_self p P)
    have ih' := ih (fun q hq => hP q (mem_insert_of_mem hq))
    have hnd : ¬ p ∣ (∑ q ∈ P, (1 : ℚ) / q).den := by
      rw [ih']
      intro hdvd
      obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have hqp : q.Prime := hP q (mem_insert_of_mem hq)
      rw [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq] at hp
      exact hp hq
    rw [sum_insert hp, prod_insert hp, add_comm, den_add_one_div_prime _ hpp hnd, ih', mul_comm]

/-- **Von Staudt–Clausen, denominator form**: the denominator of `B_{2k}` is the product of
the primes `p` with `(p − 1) ∣ 2k`. -/
theorem den_bernoulli_two_mul (k : ℕ) :
    (bernoulli (2 * k)).den
      = ∏ p ∈ (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k), p := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set S := ∑ p ∈ (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k), (1 : ℚ) / p
  have hB : bernoulli (2 * k) = -S + z := by rw [hz]; ring
  rw [hB, Rat.add_intCast_den, Rat.den_neg_eq_den]
  exact den_sum_one_div_primes _ (fun p hp => (mem_filter.mp hp).2.1)

theorem bernoulliDenFactor_iff (n p : ℕ) :
    bernoulliDenFactor n p = true ↔ p.Prime ∧ (p - 1) ∣ n := by
  rw [bernoulliDenFactor, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff, isPrime_eq_true_iff, toNat_ofNat, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨_, hd⟩, hpr⟩
    exact ⟨hpr, hd⟩
  · rintro ⟨hpr, hd⟩
    exact ⟨⟨hpr.two_le, hd⟩, hpr⟩

/-- The loop multiplies `acc` by the primes `i ∈ [p, p + fuel)` with `(i − 1) ∣ n`. -/
theorem toNat_bernoulliDenLoop (n : ℕ) :
    ∀ fuel p (acc : AzNat), (bernoulliDenLoop n fuel p acc).toNat
      = acc.toNat * ∏ i ∈ Ico p (p + fuel), (if i.Prime ∧ (i - 1) ∣ n then i else 1) := by
  intro fuel
  induction fuel with
  | zero => intro p acc; simp [bernoulliDenLoop]
  | succ fuel ih =>
    intro p acc
    rw [bernoulliDenLoop, ih, show p + 1 + fuel = p + (fuel + 1) by omega,
      prod_eq_prod_Ico_succ_bot (a := p) (b := p + (fuel + 1)) (by omega), ← mul_assoc]
    congr 1
    by_cases h : bernoulliDenFactor n p = true
    · rw [ite_eq_left h, toNat_mul, toNat_ofNat,
        ite_eq_left_of_eq_true _ _ (eq_true ((bernoulliDenFactor_iff n p).mp h))]
    · rw [ite_eq_right h, ite_eq_right_of_eq_false _ _
        (eq_false (fun h' => h ((bernoulliDenFactor_iff n p).mpr h'))), mul_one]

/-- **`bernoulliNumberDenominator` is correct**: it is the denominator of Mathlib's
`bernoulli n` in lowest terms. -/
theorem bernoulliNumberDenominator_eq (n : ℕ) :
    (bernoulliNumberDenominator n).toNat = (bernoulli n).den := by
  unfold bernoulliNumberDenominator
  by_cases hodd : n % 2 = 1
  · rw [ite_eq_left hodd]
    by_cases h1 : n = 1
    · rw [ite_eq_left h1, h1, bernoulli_one, toNat_ofNat]
      norm_num
    · rw [ite_eq_right h1, toNat_ofNat,
        bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr hodd) (by omega)]
      rfl
  · rw [ite_eq_right hodd, toNat_bernoulliDenLoop, toNat_ofNat, one_mul, zero_add,
      ← Finset.range_eq_Ico, ← prod_filter]
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    exact (den_bernoulli_two_mul k).symm

end Azurite.AzNat
