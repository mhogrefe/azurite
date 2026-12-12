/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.DivisorSigma
public import Azurite.AzNat.Equiv.Factor
public import Azurite.AzNat.Equiv.DivExact
public import Azurite.AzNat.Equiv.Pow
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.Ring.GeomSum

@[expose] public section

/-!
# Correctness of the divisor function

**`toNat_sigmaPrimePow`**: for a prime `p`, `sigmaPrimePow p e k` is `σ_k(p^e)`
(`ArithmeticFunction.sigma_apply_prime_pow`, the geometric sum `Nat.geomSum_eq`).
**`toNat_divisorSigmaOfFactor`**: for a list `f` of distinct primes with exponents,
`divisorSigmaOfFactor f k` is `σ_k(∏ p^e)`, by multiplicativity of `σ_k` over the coprime
prime powers. With `factor_prod`, **`toNat_divisorSigma`**: `divisorSigma n k` is
`ArithmeticFunction.sigma k n.toNat`.
-/

namespace Azurite.AzNat

open ArithmeticFunction

/-- **`sigmaPrimePow` is `σ_k(p^e)`**, for a prime `p`. -/
theorem toNat_sigmaPrimePow {p : AzNat} (hp : p.toNat.Prime) (e k : ℕ) :
    (sigmaPrimePow p e k).toNat = sigma k (p.toNat ^ e) := by
  rw [sigma_apply_prime_pow hp]
  simp only [pow_mul']
  unfold sigmaPrimePow
  simp only []
  have hq : (pow p k).toNat = p.toNat ^ k := toNat_pow p k
  by_cases hs : (pow p k).size ≤ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hlt : (pow p k).toNat < 2 := by
      rw [← size_toNat] at hs
      exact Nat.size_le.1 hs |>.trans_le (by norm_num)
    have hk : k = 0 := by
      by_contra hk
      rw [hq] at hlt
      have := Nat.pow_le_pow_left hp.two_le k
      have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow hk 2
      omega
    subst hk
    simp [toNat_ofNat]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    have h2 : 2 ≤ p.toNat ^ k := by
      rw [← hq]
      by_contra h
      apply hs
      rw [← size_toNat]
      exact Nat.size_le.2 (by omega)
    have hdvd : (pow p k - 1).toNat ∣ (pow (pow p k) (e + 1) - 1).toNat := by
      rw [toNat_sub, toNat_sub, toNat_pow, toNat_one, toNat_pow]
      simpa using Nat.sub_dvd_pow_sub_pow (p.toNat ^ k) 1 (e + 1)
    rw [toNat_divExact _ _ hdvd, toNat_sub, toNat_sub, toNat_pow, toNat_one, toNat_pow,
      Nat.geomSum_eq h2]

/-- The fold of `divisorSigmaOfFactor` as a product over the list. -/
private theorem toNat_sigmaFold (L : List (AzNat × ℕ)) (k : ℕ) (acc : AzNat) :
    (L.foldl (fun acc pe => acc * sigmaPrimePow pe.1 pe.2 k) acc).toNat =
      acc.toNat * (L.map fun pe => (sigmaPrimePow pe.1 pe.2 k).toNat).prod := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih, toNat_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- **`divisorSigmaOfFactor` is `σ_k` of the product**, for distinct primes. -/
theorem toNat_divisorSigmaOfFactor (f : List (AzNat × ℕ)) (k : ℕ)
    (hp : ∀ pe ∈ f, pe.1.toNat.Prime) (hnd : (f.map (·.1.toNat)).Nodup) :
    (divisorSigmaOfFactor f k).toNat = sigma k (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  rw [divisorSigmaOfFactor, toNat_sigmaFold]
  have h1 : (1 : AzNat).toNat = 1 := by decide
  rw [h1, one_mul]
  induction f with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hp a List.mem_cons_self
    have hpL : ∀ pe ∈ L, pe.1.toNat.Prime := fun pe h => hp pe (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      isMultiplicative_sigma.map_mul_of_coprime (coprime_pow_prod_of_notMem ha hpL hnd.1),
      toNat_sigmaPrimePow ha, ih hpL hnd.2]

/-- `divisorSigmaOfFactor (factor n) k` is `σ_k(n)` for `n ≠ 0`. -/
theorem toNat_divisorSigmaOfFactor_factor {n : AzNat} (hn : n.toNat ≠ 0) (k : ℕ) :
    (divisorSigmaOfFactor (factor n) k).toNat = sigma k n.toNat := by
  rw [toNat_divisorSigmaOfFactor _ k (fun _ h => factor_prime h) (factor_nodup n),
    factor_prod hn]

/-- **`divisorSigma` is Mathlib's `σ_k`.** -/
theorem toNat_divisorSigma (n : AzNat) (k : ℕ) :
    (divisorSigma n k).toNat = sigma k n.toNat := by
  unfold divisorSigma
  by_cases h0 : n.size = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    rw [← size_toNat, Nat.size_eq_zero] at h0
    rw [h0]
    simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  exact toNat_divisorSigmaOfFactor_factor (fun h => h0 (by rw [← size_toNat, h]; rfl)) k

end Azurite.AzNat
