/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.Moebius
public import Azurite.AzNat.Equiv.Factor
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

/-!
# Correctness of the Möbius function

**`moebiusOfFactor_eq`**: for any list `f` of distinct primes with positive exponents,
`moebiusOfFactor f = μ(∏ p ^ e)`, by multiplicativity of `μ` over the coprime prime powers and
`μ(p^e) = -1` for `e = 1`, `0` for `e ≥ 2` (`ArithmeticFunction.moebius_apply_prime_pow`).
With `factor_prod`, **`moebius_eq`**: `moebius n = ArithmeticFunction.moebius n.toNat`.
-/

namespace Azurite.AzNat

open ArithmeticFunction

theorem moebiusOfFactor_nil : moebiusOfFactor [] = 1 := rfl

theorem moebiusOfFactor_cons (a : AzNat × ℕ) (L : List (AzNat × ℕ)) :
    moebiusOfFactor (a :: L) = (if a.2 = 1 then -1 else 0) * moebiusOfFactor L := by
  unfold moebiusOfFactor
  by_cases ha : a.2 = 1
  · simp only [List.all_cons, ha, BEq.rfl, Bool.true_and, List.length_cons, pow_succ,
      ↓reduceIte]
    split_ifs <;> ring
  · simp [ha]

/-- **`moebiusOfFactor` is the Möbius function of the product**, for distinct primes with
positive exponents. -/
theorem moebiusOfFactor_eq (f : List (AzNat × ℕ)) (hp : ∀ pe ∈ f, pe.1.toNat.Prime)
    (hpos : ∀ pe ∈ f, 0 < pe.2) (hnd : (f.map (·.1.toNat)).Nodup) :
    moebiusOfFactor f = ArithmeticFunction.moebius (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  induction f with
  | nil => simp [moebiusOfFactor_nil]
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hp a List.mem_cons_self
    have hpL : ∀ pe ∈ L, pe.1.toNat.Prime := fun pe h => hp pe (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons,
      isMultiplicative_moebius.map_mul_of_coprime (coprime_pow_prod_of_notMem ha hpL hnd.1),
      moebius_apply_prime_pow ha (hpos a List.mem_cons_self).ne',
      ← ih hpL (fun pe h => hpos pe (List.mem_cons_of_mem _ h)) hnd.2, moebiusOfFactor_cons]

/-- `moebiusOfFactor (factor n)` is `μ(n)` for `n ≠ 0`. -/
theorem moebiusOfFactor_factor {n : AzNat} (hn : n.toNat ≠ 0) :
    moebiusOfFactor (factor n) = ArithmeticFunction.moebius n.toNat := by
  rw [moebiusOfFactor_eq _ (fun _ h => factor_prime h) (fun _ h => factor_pos h)
    (factor_nodup n), factor_prod hn]

/-- **`moebius` is Mathlib's Möbius function.** -/
theorem moebius_eq (n : AzNat) : moebius n = ArithmeticFunction.moebius n.toNat := by
  unfold moebius
  by_cases h0 : n.size = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    rw [← size_toNat, Nat.size_eq_zero] at h0
    rw [h0]
    simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  exact moebiusOfFactor_factor fun h => h0 (by rw [← size_toNat, h]; rfl)

end Azurite.AzNat
