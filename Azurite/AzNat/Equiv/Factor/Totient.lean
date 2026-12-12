/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.Totient
public import Azurite.AzNat.Equiv.Factor
public import Azurite.AzNat.Equiv.Pow
public import Mathlib.Data.Nat.Totient
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Correctness of the totient function

**`toNat_totient`**: `(totient n).toNat = Nat.totient n.toNat`.  From `factor_sorted`,
`factor_expand` and `factor_exponent`, the primes of `factor n` are those of
`n.toNat.primeFactors`, each once, with the exponents of `Nat.factorization`; the product
formula is Mathlib's `Nat.totient_eq_prod_factorization`.

**`toNat_totientOfFactor`**: for any list `f` of distinct primes with positive exponents,
`totientOfFactor f` is `φ(∏ p ^ e)`, by multiplicativity (`Nat.totient_mul`) and
`Nat.totient_prime_pow`; `totientOfFactor_factor` is the case `f = factor n`.
-/

namespace Azurite.AzNat

/-- The fold of `totient` as a product over the list. -/
private theorem toNat_totientFold (L : List (AzNat × ℕ)) (acc : AzNat) :
    (L.foldl (fun acc pe => acc * (pow pe.1 (pe.2 - 1) * (pe.1 - 1))) acc).toNat =
      acc.toNat * (L.map fun pe => pe.1.toNat ^ (pe.2 - 1) * (pe.1.toNat - 1)).prod := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih, toNat_mul, toNat_mul, toNat_pow, toNat_sub, List.map_cons,
      List.prod_cons, mul_assoc]
    rfl

/-- **`totientOfFactor` is Euler's totient function of the product**, for distinct primes with
positive exponents. -/
theorem toNat_totientOfFactor (f : List (AzNat × ℕ)) (hp : ∀ pe ∈ f, pe.1.toNat.Prime)
    (hpos : ∀ pe ∈ f, 0 < pe.2) (hnd : (f.map (·.1.toNat)).Nodup) :
    (totientOfFactor f).toNat = Nat.totient (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  rw [totientOfFactor, toNat_totientFold]
  have h1 : (1 : AzNat).toNat = 1 := by decide
  rw [h1, one_mul]
  induction f with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hp a List.mem_cons_self
    have hpL : ∀ pe ∈ L, pe.1.toNat.Prime := fun pe h => hp pe (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Nat.totient_mul (coprime_pow_prod_of_notMem ha hpL hnd.1),
      Nat.totient_prime_pow ha (hpos a List.mem_cons_self),
      ih hpL (fun pe h => hpos pe (List.mem_cons_of_mem _ h)) hnd.2]

/-- `totientOfFactor (factor n)` is `φ(n)` for `n ≠ 0`. -/
theorem toNat_totientOfFactor_factor {n : AzNat} (hn : n.toNat ≠ 0) :
    (totientOfFactor (factor n)).toNat = Nat.totient n.toNat := by
  rw [toNat_totientOfFactor _ (fun _ h => factor_prime h) (fun _ h => factor_pos h)
    (factor_nodup n), factor_prod hn]

/-- **`totient` is Euler's totient function.** -/
theorem toNat_totient (n : AzNat) : (totient n).toNat = Nat.totient n.toNat := by
  unfold totient
  split_ifs with h0
  · subst h0
    rfl
  have hn : n.toNat ≠ 0 := fun h => h0 (toNat_injective (h.trans (by rfl)))
  rw [totientOfFactor, toNat_totientFold, Nat.totient_eq_prod_factorization hn, Finsupp.prod,
    Nat.support_factorization]
  have hnd : ((factor n).map (·.1.toNat)).Nodup := (factor_sorted n).imp (fun h => h.ne)
  have hset : ((factor n).map (·.1.toNat)).toFinset = n.toNat.primeFactors := by
    ext p
    rw [List.mem_toFinset, Nat.mem_primeFactors_iff_mem_primeFactorsList, ← factor_expand,
      List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨pe, hpe, rfl⟩
      exact ⟨pe, hpe, List.mem_replicate.2 ⟨(factor_pos hpe).ne', rfl⟩⟩
    · rintro ⟨pe, hpe, hp⟩
      exact ⟨pe, hpe, (List.mem_replicate.1 hp).2.symm⟩
  rw [← hset, List.prod_toFinset _ hnd, List.map_map]
  have h1 : (1 : AzNat).toNat = 1 := by decide
  rw [h1, one_mul]
  congr 1
  apply List.map_congr_left
  intro pe hpe
  simp only [Function.comp_apply]
  rw [← factor_exponent hpe]

end Azurite.AzNat
