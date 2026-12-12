/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.Radical
public import Azurite.AzNat.Equiv.Factor
public import Azurite.AzNat.Equiv.SumProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

/-!
# Correctness of the radical and the squarefree part

For a list `f` of distinct primes `p` with exponents `e` and `N = ∏ p^e`:

* **`toNat_radicalOfFactor_eq`**: `radicalOfFactor f` is `radical N`, by multiplicativity of the
  radical over the coprime prime powers and `radical (p^e) = p`;
* **`squarefree_squarefreePartOfFactor`** and **`squarefreePartOfFactor_mul_sq`**: `s =
  squarefreePartOfFactor f` is squarefree and `s · (∏ p^(e/2))² = N`.

A squarefree `s` with `s m² = N ≠ 0` is unique (`eq_of_squarefree_mul_sq`: compare the
exponents of every prime, `≤ 1` in `s`), so **`toNat_squarefreePartOfFactor_eq_iff`** and, with
`factor_prod`, **`toNat_squarefreePart_eq_iff`**: for `n ≠ 0`, `squarefreePart n = s` iff `s` is
squarefree and `s m² = n` for some `m`.  **`toNat_radical`**: `radical n` is Mathlib's
`UniqueFactorizationMonoid.radical n.toNat`.
-/

namespace Azurite.AzNat

open UniqueFactorizationMonoid

/-- The radical of a factorization as a product of naturals. -/
theorem toNat_radicalOfFactor (f : List (AzNat × ℕ)) :
    (radicalOfFactor f).toNat = (f.map (·.1.toNat)).prod := by
  rw [radicalOfFactor, toNat_product, List.map_map]
  rfl

/-- **`radicalOfFactor` is the radical of the product**, for distinct primes with positive
exponents. -/
theorem toNat_radicalOfFactor_eq (f : List (AzNat × ℕ)) (hp : ∀ pe ∈ f, pe.1.toNat.Prime)
    (hpos : ∀ pe ∈ f, 0 < pe.2) (hnd : (f.map (·.1.toNat)).Nodup) :
    (radicalOfFactor f).toNat =
      UniqueFactorizationMonoid.radical (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  rw [toNat_radicalOfFactor]
  induction f with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hp a List.mem_cons_self
    have hpL : ∀ pe ∈ L, pe.1.toNat.Prime := fun pe h => hp pe (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      radical_mul (Nat.coprime_iff_isRelPrime.1 (coprime_pow_prod_of_notMem ha hpL hnd.1)),
      radical_pow_of_prime ha.prime (hpos a List.mem_cons_self).ne',
      ← ih hpL (fun pe h => hpos pe (List.mem_cons_of_mem _ h)) hnd.2]
    simp

/-- `radicalOfFactor (factor n)` is the radical of `n`, for `n ≠ 0`. -/
theorem toNat_radicalOfFactor_factor {n : AzNat} (hn : n.toNat ≠ 0) :
    (radicalOfFactor (factor n)).toNat = UniqueFactorizationMonoid.radical n.toNat := by
  rw [toNat_radicalOfFactor_eq _ (fun _ h => factor_prime h) (fun _ h => factor_pos h)
    (factor_nodup n), factor_prod hn]

/-- **`radical` is Mathlib's radical** (`radical 0 = 1`). -/
theorem toNat_radical (n : AzNat) :
    (radical n).toNat = UniqueFactorizationMonoid.radical n.toNat := by
  unfold AzNat.radical
  by_cases h0 : n.size = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    rw [← size_toNat, Nat.size_eq_zero] at h0
    rw [h0]
    simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  exact toNat_radicalOfFactor_factor fun h => h0 (by rw [← size_toNat, h]; rfl)

/-- The squarefree part of a factorization as a product of naturals. -/
theorem toNat_squarefreePartOfFactor (f : List (AzNat × ℕ)) :
    (squarefreePartOfFactor f).toNat = ((f.filter (·.2 % 2 == 1)).map (·.1.toNat)).prod := by
  rw [squarefreePartOfFactor, toNat_product, List.map_map]
  rfl

/-- `s · (∏ p^(e/2))² = ∏ p^e`. -/
theorem squarefreePartOfFactor_mul_sq (f : List (AzNat × ℕ)) :
    (squarefreePartOfFactor f).toNat * ((f.map fun pe => pe.1.toNat ^ (pe.2 / 2)).prod) ^ 2 =
      (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  rw [toNat_squarefreePartOfFactor]
  induction f with
  | nil => simp
  | cons a L ih =>
    have he : a.2 = 2 * (a.2 / 2) + a.2 % 2 := (Nat.div_add_mod _ _).symm
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih, List.filter_cons]
    rcases Nat.mod_two_eq_zero_or_one a.2 with h | h
    · rw [ite_eq_right_of_eq_false _ _ (by simp [h])]
      conv_rhs => rw [he, h]
      ring
    · rw [ite_eq_left_of_eq_true _ _ (by simp [h]), List.map_cons, List.prod_cons]
      conv_rhs => rw [he, h]
      ring

/-- **The squarefree part of a factorization is squarefree**, for distinct primes. -/
theorem squarefree_squarefreePartOfFactor (f : List (AzNat × ℕ))
    (hp : ∀ pe ∈ f, pe.1.toNat.Prime) (hnd : (f.map (·.1.toNat)).Nodup) :
    Squarefree (squarefreePartOfFactor f).toNat := by
  rw [toNat_squarefreePartOfFactor]
  induction f with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hp a List.mem_cons_self
    have hpL : ∀ pe ∈ L, pe.1.toNat.Prime := fun pe h => hp pe (List.mem_cons_of_mem _ h)
    have ihL := ih hpL hnd.2
    rw [List.filter_cons]
    by_cases h : a.2 % 2 = 1
    · rw [ite_eq_left_of_eq_true _ _ (by simp [h]), List.map_cons, List.prod_cons,
        Nat.squarefree_mul_iff]
      refine ⟨?_, ha.prime.squarefree, ihL⟩
      rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hq
      have hpe' := List.mem_of_mem_filter hpe
      rw [Nat.coprime_primes ha (hpL pe hpe')]
      intro he
      exact hnd.1 (List.mem_map.2 ⟨pe, hpe', he.symm⟩)
    · rw [ite_eq_right_of_eq_false _ _ (by simp [h])]
      exact ihL

/-- **A squarefree `s` with `s m² = N` is unique** for `N ≠ 0`. -/
theorem eq_of_squarefree_mul_sq {s s' m m' : ℕ} (hs : Squarefree s) (hs' : Squarefree s')
    (h : s * m ^ 2 = s' * m' ^ 2) (h0 : s * m ^ 2 ≠ 0) : s = s' := by
  have hm : m ≠ 0 := fun hm => h0 (by simp [hm])
  have hm' : m' ≠ 0 := fun hm => h0 (by rw [h]; simp [hm])
  apply Nat.eq_of_factorization_eq hs.ne_zero hs'.ne_zero
  intro p
  have hp := congrArg (fun x => x.factorization p) h
  simp only [Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 hm),
    Nat.factorization_mul hs'.ne_zero (pow_ne_zero 2 hm'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
  have h1 := hs.natFactorization_le_one p
  have h2 := hs'.natFactorization_le_one p
  omega

/-- **`squarefreePartOfFactor` is the squarefree part of the product**: for distinct primes,
it is the unique squarefree `s` with `s m² = ∏ p^e`. -/
theorem toNat_squarefreePartOfFactor_eq_iff (f : List (AzNat × ℕ))
    (hp : ∀ pe ∈ f, pe.1.toNat.Prime) (hnd : (f.map (·.1.toNat)).Nodup) (s : ℕ) :
    (squarefreePartOfFactor f).toNat = s ↔
      Squarefree s ∧ ∃ m, s * m ^ 2 = (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  have hsq := squarefree_squarefreePartOfFactor f hp hnd
  have hmul := squarefreePartOfFactor_mul_sq f
  constructor
  · rintro rfl
    exact ⟨hsq, _, hmul⟩
  · rintro ⟨hs, m, hm⟩
    have h0 : (f.map fun pe => pe.1.toNat ^ pe.2).prod ≠ 0 := by
      intro h
      rw [List.prod_eq_zero_iff] at h
      obtain ⟨pe, hpe, h⟩ := List.mem_map.1 h
      exact (hp pe hpe).ne_zero (pow_eq_zero_iff'.1 h).1
    exact eq_of_squarefree_mul_sq hsq hs (hmul.trans hm.symm) (hmul ▸ h0)

/-- `squarefreePart 0 = 0`. -/
theorem squarefreePart_zero {n : AzNat} (hn : n.toNat = 0) : (squarefreePart n).toNat = 0 := by
  unfold squarefreePart
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [← size_toNat, hn]; rfl))]
  rfl

/-- **`squarefreePart n` is the squarefree part of `n`**: for `n ≠ 0`, the unique squarefree
`s` with `s m² = n` for some `m`. -/
theorem toNat_squarefreePart_eq_iff {n : AzNat} (hn : n.toNat ≠ 0) (s : ℕ) :
    (squarefreePart n).toNat = s ↔ Squarefree s ∧ ∃ m, s * m ^ 2 = n.toNat := by
  have h0 : n.size ≠ 0 := fun h => hn (by rw [← size_toNat, Nat.size_eq_zero] at h; exact h)
  unfold squarefreePart
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0),
    toNat_squarefreePartOfFactor_eq_iff _ (fun _ h => factor_prime h) (factor_nodup n),
    factor_prod hn]

/-- The squarefree part of `n ≠ 0` is squarefree. -/
theorem squarefree_squarefreePart {n : AzNat} (hn : n.toNat ≠ 0) :
    Squarefree (squarefreePart n).toNat :=
  ((toNat_squarefreePart_eq_iff hn _).1 rfl).1

/-- `n` is its squarefree part times a square. -/
theorem exists_squarefreePart_mul_sq (n : AzNat) :
    ∃ m, (squarefreePart n).toNat * m ^ 2 = n.toNat := by
  by_cases hn : n.toNat = 0
  · exact ⟨0, by rw [squarefreePart_zero hn, hn]; rfl⟩
  · exact ((toNat_squarefreePart_eq_iff hn _).1 rfl).2

end Azurite.AzNat
