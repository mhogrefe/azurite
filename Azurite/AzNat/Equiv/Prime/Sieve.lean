/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Prime.Sieve
public import Azurite.AzNat.Equiv.Basic
public import Azurite.Algorithm.Equiv.PrimeSieve
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Nth

@[expose] public section

/-!
# Correctness of the sieve and of prime enumeration

* `primesBelowNat_eq`, `toNat_primesLessThan`, `toNat_primesLessThanOrEqualTo`: the primes in
  range, increasing.
* `take_exhaustivePrimes`: the first `k` outputs of the stream are `nth Prime 0, …, nth Prime (k−1)`.
* `firstOddPrimes_spec`: `firstOddPrimes k` is a prefix of the sorted odd primes, of length `k`.
-/

namespace Azurite.AzNat

theorem mem_primesBelowNat {N k : Nat} : k ∈ primesBelowNat N ↔ k < N ∧ Nat.Prime k := by
  unfold primesBelowNat
  split_ifs with h
  · subst h; simp
  · rw [Array.mem_toList_iff, mem_primesUpTo]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩

theorem pairwise_primesBelowNat (N : Nat) : (primesBelowNat N).Pairwise (· < ·) := by
  unfold primesBelowNat
  split_ifs
  · exact List.Pairwise.nil
  · exact primesUpTo_sorted _

/-- **The primes below `N`**: `primesBelowNat N` is the increasing list of primes `< N`. -/
theorem primesBelowNat_eq (N : Nat) :
    primesBelowNat N = (List.range N).filter fun k => decide (Nat.Prime k) := by
  have h1 := pairwise_primesBelowNat N
  have h2 : ((List.range N).filter fun k => decide (Nat.Prime k)).Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl a))
    h1 h2 ?_
  refine (List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)).mpr fun k => ?_
  rw [mem_primesBelowNat, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- **`primesLessThan n`**: the primes `< n`, increasing. -/
theorem toNat_primesLessThan (n : AzNat) :
    (primesLessThan n).map toNat = (List.range n.toNat).filter fun k => decide (Nat.Prime k) := by
  rw [primesLessThan, List.map_map, ← primesBelowNat_eq]
  conv_rhs => rw [← List.map_id (primesBelowNat n.toNat)]
  exact List.map_congr_left fun k _ => toNat_ofNat k

/-- **`primesLessThanOrEqualTo n`**: the primes `≤ n`, increasing. -/
theorem toNat_primesLessThanOrEqualTo (n : AzNat) :
    (primesLessThanOrEqualTo n).map toNat =
      (List.range (n.toNat + 1)).filter fun k => decide (Nat.Prime k) := by
  rw [primesLessThanOrEqualTo, List.map_map, ← primesBelowNat_eq]
  conv_rhs => rw [← List.map_id (primesBelowNat (n.toNat + 1))]
  exact List.map_congr_left fun k _ => toNat_ofNat k

/-! ### The stream -/

/-- The stream invariant: the buffer is increasing and holds exactly the primes of `[lo, hi)`. -/
def StreamInv (lo : Nat) (s : PrimeStream) : Prop :=
  1 ≤ s.hi ∧ lo ≤ s.hi ∧ s.buf.Pairwise (· < ·) ∧ ∀ x, x ∈ s.buf ↔ lo ≤ x ∧ x < s.hi ∧ Nat.Prime x

theorem count_eq_of_no_primes {lo p : Nat} (hle : lo ≤ p)
    (h : ∀ q, lo ≤ q → q < p → ¬ Nat.Prime q) : Nat.count Nat.Prime p = Nat.count Nat.Prime lo := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih (by omega) (fun q h1 h2 => h q h1 (by omega)),
      ite_eq_right (h (lo + d) (by omega) (by omega)), add_zero]

/-- One step of the stream: the output is the least prime `≥ lo`. -/
theorem next_spec {lo : Nat} {s : PrimeStream} (h : StreamInv lo s) :
    let p := s.next.1.toNat
    Nat.Prime p ∧ lo ≤ p ∧ (∀ q, lo ≤ q → q < p → ¬ Nat.Prime q) ∧ StreamInv (p + 1) s.next.2 := by
  -- the head case
  have cons_case : ∀ (lo hi p : Nat) (rest : List Nat), 1 ≤ hi → lo ≤ hi →
      (p :: rest).Pairwise (· < ·) → (∀ x, x ∈ p :: rest ↔ lo ≤ x ∧ x < hi ∧ Nat.Prime x) →
      Nat.Prime p ∧ lo ≤ p ∧ (∀ q, lo ≤ q → q < p → ¬ Nat.Prime q) ∧
        StreamInv (p + 1) ⟨rest, hi⟩ := by
    intro lo hi p rest hhi hlohi hpw hmem
    obtain ⟨hlo, hhi', hp⟩ := (hmem p).mp List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    refine ⟨hp, hlo, fun q hq1 hq2 hq => ?_, hhi, by simp only; omega, hpw.2, fun x => ?_⟩
    · have hqm : q ∈ p :: rest := (hmem q).mpr ⟨hq1, by omega, hq⟩
      rcases List.mem_cons.mp hqm with h | h
      · omega
      · have := hpw.1 q h; omega
    · constructor
      · intro hx
        have := hpw.1 x hx
        obtain ⟨-, h2, h3⟩ := (hmem x).mp (List.mem_cons_of_mem _ hx)
        exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hxm := (hmem x).mpr ⟨by omega, h2, h3⟩
        rcases List.mem_cons.mp hxm with h | h
        · omega
        · exact h
  obtain ⟨hhi, hlohi, hpw, hmem⟩ := h
  unfold PrimeStream.next
  rcases hb : s.buf with _ | ⟨p, rest⟩
  · -- refill
    simp only
    set hi' := 2 * s.hi + 2 with hhi'
    set L := (primesBelowNat hi').filter (fun p => decide (s.hi ≤ p)) with hL
    have hLmem : ∀ x, x ∈ L ↔ lo ≤ x ∧ x < hi' ∧ Nat.Prime x := by
      intro x
      rw [hL, List.mem_filter, mem_primesBelowNat, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨?_, h1, h2⟩
        by_contra hc
        push Not at hc
        -- no prime of `[lo, hi)` exists, so `x ≥ hi ≥ lo`
        omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h2, h3⟩, ?_⟩
        by_contra hc
        push Not at hc
        have := (hmem x).mpr ⟨h1, hc, h3⟩
        rw [hb] at this
        simp at this
    have hLpw : L.Pairwise (· < ·) := (pairwise_primesBelowNat hi').filter _
    -- Bertrand: `L` is not empty
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul s.hi (by omega)
    have hqL : q ∈ L := by
      rw [hL, List.mem_filter, mem_primesBelowNat, decide_eq_true_eq]
      exact ⟨⟨by omega, hq⟩, by omega⟩
    rcases hLc : L with _ | ⟨p, rest⟩
    · rw [hLc] at hqL; simp at hqL
    · simp only
      rw [hLc] at hLpw hLmem
      rw [toNat_ofNat]
      exact cons_case lo hi' p rest (by omega) (by omega) hLpw hLmem
  · simp only
    rw [hb] at hpw hmem
    rw [toNat_ofNat]
    exact cons_case lo s.hi p rest hhi hlohi hpw hmem

theorem take_spec : ∀ (k lo : Nat) (s : PrimeStream), StreamInv lo s →
    (s.take k).map toNat = (List.range k).map fun i => Nat.nth Nat.Prime (Nat.count Nat.Prime lo + i)
  | 0, _, _, _ => rfl
  | k + 1, lo, s, h => by
    obtain ⟨hp, hlo, hno, hinv⟩ := next_spec h
    have hcount := count_eq_of_no_primes hlo hno
    rw [PrimeStream.take, List.map_cons, take_spec k _ _ hinv, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    · rw [add_zero, ← hcount, Nat.nth_count hp]
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      rw [Nat.count_succ, ite_eq_left hp, hcount]
      congr 1; omega

/-- **The stream of primes**: its first `k` outputs are the first `k` primes. -/
theorem take_exhaustivePrimes (k : Nat) :
    (exhaustivePrimes.take k).map toNat = (List.range k).map (Nat.nth Nat.Prime) := by
  have h : StreamInv 0 exhaustivePrimes :=
    ⟨le_rfl, Nat.zero_le _, List.Pairwise.nil, fun x => by
      simp only [exhaustivePrimes, List.not_mem_nil, false_iff, not_and]
      intro _ h hp; have := hp.two_le; omega⟩
  rw [take_spec k 0 _ h]
  simp

/-! ### The first `k` odd primes -/

theorem mem_oddPrimesBelow {B x : Nat} : x ∈ oddPrimesBelow B ↔ x < B ∧ Nat.Prime x ∧ x ≠ 2 := by
  rw [oddPrimesBelow, List.mem_filter, mem_primesBelowNat, bne_iff_ne, ne_eq]
  tauto

theorem pairwise_oddPrimesBelow (B : Nat) : (oddPrimesBelow B).Pairwise (· < ·) :=
  (pairwise_primesBelowNat B).filter _

theorem oddPrimesBelow_eq (B : Nat) :
    oddPrimesBelow B = (List.range B).filter fun x => decide (Nat.Prime x ∧ x ≠ 2) := by
  rw [oddPrimesBelow, primesBelowNat_eq, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases h : x = 2 <;> simp [h]

/-- Bertrand: doubling the bound adds an odd prime. -/
theorem length_oddPrimesBelow_two_mul {B : Nat} (hB : 2 ≤ B) :
    (oddPrimesBelow B).length + 1 ≤ (oddPrimesBelow (2 * B)).length := by
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
  have hq2' : q < 2 * B := by
    rcases lt_or_eq_of_le hq2 with h | h
    · exact h
    · exfalso; rw [h] at hq; exact (Nat.not_prime_mul (by omega) (by omega)) hq
  rw [oddPrimesBelow_eq, oddPrimesBelow_eq, show 2 * B = B + B by ring, List.range_add,
    List.filter_append, List.length_append]
  have : 1 ≤ ((List.map (fun x => B + x) (List.range B)).filter
      fun x => decide (Nat.Prime x ∧ x ≠ 2)).length := by
    refine List.length_pos_of_mem (a := q) ?_
    rw [List.mem_filter, List.mem_map]
    exact ⟨⟨q - B, List.mem_range.mpr (by omega), by omega⟩, by simp [hq]; omega⟩
  omega

theorem length_firstOddPrimes_go (k : Nat) : ∀ (fuel B : Nat), 2 ≤ B →
    min k ((oddPrimesBelow B).length + fuel) ≤ (firstOddPrimes.go k fuel B).length ∧
      ∃ B', firstOddPrimes.go k fuel B = (oddPrimesBelow B').take k
  | 0, B, _ => ⟨by simp [firstOddPrimes.go], B, rfl⟩
  | fuel + 1, B, hB => by
    unfold firstOddPrimes.go
    simp only
    by_cases hk : k ≤ (oddPrimesBelow B).length
    · rw [ite_eq_left hk]
      exact ⟨by rw [List.length_take]; omega, B, rfl⟩
    · rw [ite_eq_right hk]
      obtain ⟨h1, h2⟩ := length_firstOddPrimes_go k fuel (2 * B) (by omega)
      have := length_oddPrimesBelow_two_mul hB
      exact ⟨by omega, h2⟩

/-- **The first `k` odd primes**: `firstOddPrimes k` has length `k` and is the length-`k` prefix of
the increasing list of odd primes below some bound. -/
theorem firstOddPrimes_spec (k : Nat) :
    (firstOddPrimes k).length = k ∧ ∃ B, firstOddPrimes k = (oddPrimesBelow B).take k := by
  obtain ⟨h1, h2⟩ := length_firstOddPrimes_go k (k + 1) 64 (by norm_num)
  refine ⟨le_antisymm ?_ (by unfold firstOddPrimes; omega), h2⟩
  obtain ⟨B, hB⟩ := h2
  unfold firstOddPrimes
  rw [hB, List.length_take]
  exact min_le_left _ _

theorem prime_of_mem_firstOddPrimes {k p : Nat} (h : p ∈ firstOddPrimes k) :
    Nat.Prime p ∧ p ≠ 2 := by
  obtain ⟨-, B, hB⟩ := firstOddPrimes_spec k
  rw [hB] at h
  have := mem_oddPrimesBelow.mp (List.mem_of_mem_take h)
  exact ⟨this.2.1, this.2.2⟩

/-- `firstOddPrimes k` is closed downwards among odd primes. -/
theorem mem_firstOddPrimes_of_lt {k p q : Nat} (hp : p ∈ firstOddPrimes k) (hq : Nat.Prime q)
    (hq2 : q ≠ 2) (hqp : q < p) : q ∈ firstOddPrimes k := by
  obtain ⟨-, B, hB⟩ := firstOddPrimes_spec k
  rw [hB] at hp ⊢
  have hpB := (mem_oddPrimesBelow.mp (List.mem_of_mem_take hp)).1
  have hqm : q ∈ oddPrimesBelow B := mem_oddPrimesBelow.mpr ⟨by omega, hq, hq2⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
  rw [List.getElem_take] at hqp
  have hpw := List.pairwise_iff_getElem.mp (pairwise_oddPrimesBelow B)
  have hji : j < i := by
    by_contra hc
    push Not at hc
    rcases lt_or_eq_of_le hc with h | h
    · have := hpw i j (by rw [List.length_take] at hi; omega) hj h; omega
    · subst h; omega
  rw [List.length_take] at hi
  exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega,
    by rw [List.getElem_take]⟩

/-- Every element of `firstOddPrimes k` is less than any `n` that has at least `k` odd primes
below it. -/
theorem lt_of_mem_firstOddPrimes {k p n : Nat} (hp : p ∈ firstOddPrimes k)
    (hn : k ≤ (oddPrimesBelow n).length) : p < n := by
  by_contra hc
  push Not at hc
  -- all odd primes below `n` are in `firstOddPrimes k` and different from `p`
  have hsub : ∀ q ∈ oddPrimesBelow n, q ∈ (firstOddPrimes k).erase p := by
    intro q hq
    obtain ⟨hqn, hqp, hq2⟩ := mem_oddPrimesBelow.mp hq
    exact (List.mem_erase_of_ne (by omega)).mpr
      (mem_firstOddPrimes_of_lt hp hqp hq2 (by omega))
  have hnd : (oddPrimesBelow n).Nodup := (pairwise_oddPrimesBelow n).imp (fun h => ne_of_lt h)
  have hle := List.Subperm.length_le
    (List.subperm_of_subset hnd (fun q hq => hsub q hq))
  rw [List.length_erase_of_mem hp, (firstOddPrimes_spec k).1] at hle
  have : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [firstOddPrimes, firstOddPrimes.go] at hp
    · exact h
  omega

end Azurite.AzNat
