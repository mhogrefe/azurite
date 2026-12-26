/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Prime.ProbablePrime
public import Azurite.AzNat.Equiv.Prime.LucasProbablePrime
public import Azurite.AzNat.Equiv.Prime.Sieve
public import Azurite.AzNat.Equiv.Prime.IsPrime
public import Azurite.AzNat.Equiv.Compare
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-!
# Correctness of `isProbablePrime`, `nextProbablePrime` and `nextPrime`

* `oddPrimesBelow_length_ge`: below `n ≥ 2^128` (`b` bits) there are at least `b + 63` odd
  primes — from Chebyshev's `2^M ≤ (M + 1) lcm(1, …, M) ≤ (M + 1) M^{π(M)}` at `M = 2^{b−1}`; so
  the trial primes are all `< n`.
* **`isProbablePrime_of_prime`**: every prime is a probable prime.
* `isProbablePrime_eq_isPrime`: below the Sorenson–Webster bound it is `isPrime`;
  `isProbablePrime_mid`, `isProbablePrime_large`: above it, the conjunction of the definition.
* **`nextProbablePrime_spec`**, **`nextPrime_spec`**: the least probable prime, resp. prime,
  `> n`.
-/

namespace Azurite.AzNat

open Finset in
/-- `2^M ≤ (M + 1) M^{π(M)}`. -/
theorem two_pow_le_pow_primeCounting {M : ℕ} (hM : M ≠ 0) :
    2 ^ M ≤ (M + 1) * M ^ (Nat.primesLE M).card := by
  refine (Chebyshev.two_pow_le_mul_lcmUpto M).trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.lcmUpto_eq_prod_pow_log]
  refine Finset.prod_le_pow_card _ _ _ fun p hp => Nat.pow_log_le_self p hM

theorem four_mul_sq_le_two_pow : ∀ c : ℕ, 128 ≤ c → 4 * (c + 66) ^ 2 ≤ 2 ^ c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    have h1 : 4 * (c + 1 + 66) ^ 2 ≤ 2 * (4 * (c + 66) ^ 2) := by nlinarith
    rw [pow_succ 2 c]
    omega

theorem card_primesLE_ge {b : ℕ} (hb : 129 ≤ b) : b + 64 ≤ (Nat.primesLE (2 ^ (b - 1))).card := by
  set M := 2 ^ (b - 1) with hM
  have hM0 : M ≠ 0 := by positivity
  by_contra hlt
  push Not at hlt
  have h1 := two_pow_le_pow_primeCounting hM0
  have hM2 : 2 ≤ M := by
    rw [hM]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : M ^ (Nat.primesLE M).card ≤ M ^ (b + 63) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : M + 1 ≤ M ^ 2 := by rw [sq]; nlinarith
  have h4 : 2 ^ M ≤ M ^ (b + 65) := by
    calc 2 ^ M ≤ (M + 1) * M ^ (Nat.primesLE M).card := h1
      _ ≤ M ^ 2 * M ^ (b + 63) := Nat.mul_le_mul h3 h2
      _ = M ^ (b + 65) := by rw [← pow_add]; congr 1; omega
  rw [hM, ← pow_mul] at h4
  have h5 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h4
  have h6 := four_mul_sq_le_two_pow (b - 1) (by omega)
  have h7 : (b - 1) * (b + 65) < 4 * (b - 1 + 66) ^ 2 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  omega

/-- **At least `b + 63` odd primes below `n`** for `n ≥ 2^128` with `b` bits. -/
theorem oddPrimesBelow_length_ge {N : ℕ} (hN : 2 ^ 128 ≤ N) :
    N.size + 63 ≤ (oddPrimesBelow N).length := by
  set b := N.size with hb
  have hb129 : 129 ≤ b := by rw [hb]; exact Nat.lt_size.mpr hN
  have hMN : 2 ^ (b - 1) ≤ N := Nat.lt_size.mp (by omega)
  have hcard := card_primesLE_ge hb129
  have hnd : (oddPrimesBelow N).Nodup := (pairwise_oddPrimesBelow N).imp ne_of_lt
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (Nat.primesLE (2 ^ (b - 1))).erase 2 ⊆ (oddPrimesBelow N).toFinset := by
    intro p hp
    rw [Finset.mem_erase] at hp
    obtain ⟨hp2, hp⟩ := hp
    rw [Nat.mem_primesLE] at hp
    rw [List.mem_toFinset, mem_oddPrimesBelow]
    refine ⟨?_, hp.2, hp2⟩
    rcases lt_or_eq_of_le hp.1 with h | h
    · omega
    · exfalso
      have : Nat.Prime (2 ^ (b - 1)) := h ▸ hp.2
      have e : 2 ^ (b - 1) = 2 * 2 ^ (b - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [e] at this
      exact Nat.not_prime_mul (by norm_num)
        (by have : 2 ≤ 2 ^ (b - 2) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (b - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega) this
  have := Finset.card_le_card hsub
  have h2 := Finset.pred_card_le_card_erase (s := Nat.primesLE (2 ^ (b - 1))) (a := 2)
  omega

/-! ### Trial division -/

theorem anyDivides_eq_true_iff (n : AzNat) (ps : List ℕ) :
    anyDivides n ps = true ↔ ∃ p ∈ ps, p ∣ n.toNat := by
  unfold anyDivides
  rw [List.any_eq_true]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [beq_iff_eq, ← toNat_eq_zero_iff, toNat_mod, toNat_ofNat, Nat.dvd_iff_mod_eq_zero]

/-- A prime `n` is not divisible by any prime of the list below it. -/
theorem anyDivides_eq_false_of_prime {n : AzNat} (hn : Nat.Prime n.toNat) {ps : List ℕ}
    (hps : ∀ p ∈ ps, Nat.Prime p ∧ p < n.toNat) : anyDivides n ps = false := by
  cases h : anyDivides n ps
  · rfl
  · obtain ⟨p, hp, hd⟩ := (anyDivides_eq_true_iff n ps).mp h
    obtain ⟨hpp, hlt⟩ := hps p hp
    rcases (Nat.dvd_prime hn).mp hd with h1 | h1
    · exact absurd h1 hpp.one_lt.ne'
    · omega

theorem testBit_zero_of_odd {n : AzNat} (h : n.toNat % 2 = 1) : n.testBit 0 = true := by
  rw [testBit_eq_toNat_testBit, Nat.testBit_zero]; simp [h]

theorem odd_of_prime {n : AzNat} (hn : Nat.Prime n.toNat) (h3 : 3 ≤ n.toNat) :
    n.toNat % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n.toNat with h | h
  · rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  · exact h

theorem not_isSquare_of_prime {n : ℕ} (hp : Nat.Prime n) : ¬ IsSquare n := fun ⟨r, hr⟩ => by
  rcases hp.eq_one_or_self_of_dvd r ⟨r, hr⟩ with h | h
  · have : n = 1 := by rw [hr, h]
    exact hp.one_lt.ne' this
  · have h2 := hp.two_le
    rw [hr] at h h2
    nlinarith

theorem bpswCore_of_prime {n : AzNat} (hn : Nat.Prime n.toNat) : bpswCore n = true := by
  rw [bpswCore, isStrongProbablePrime_of_prime hn, isLucasProbablePrime_of_prime hn]; rfl

theorem two_pow_le_of_size {n : AzNat} {k : ℕ} (h : ¬ n.size ≤ k) : 2 ^ k ≤ n.toNat := by
  rw [← size_toNat] at h
  exact Nat.lt_size.mp (by omega)

/-- **Every prime is a probable prime.** -/
theorem isProbablePrime_of_prime {n : AzNat} (hn : Nat.Prime n.toNat) :
    isProbablePrime n = true := by
  unfold isProbablePrime
  by_cases h64 : n.size ≤ 64
  · rw [ite_eq_left h64]; exact (isPrime_eq_true_iff n).mpr hn
  rw [ite_eq_right h64]
  have hbig := two_pow_le_of_size h64
  have hodd := odd_of_prime hn (by
    have : (3 : ℕ) ≤ 2 ^ 64 := by norm_num
    omega)
  have ht := testBit_zero_of_odd hodd
  have hsmall : ∀ B, B ≤ 2 ^ 64 → ∀ p ∈ oddPrimesBelow B, Nat.Prime p ∧ p < n.toNat :=
    fun B hB p hp => by
      have := mem_oddPrimesBelow.mp hp
      exact ⟨this.2.1, by omega⟩
  by_cases h128 : n.size ≤ 128
  · rw [ite_eq_left h128]
    split_ifs with h1 h2 h3 h4
    · exact (isPrime_eq_true_iff n).mpr hn
    · exfalso
      rw [ht, show oddPrimesTo137 = oddPrimesBelow 138 from rfl,
        anyDivides_eq_false_of_prime hn (hsmall 138 (by norm_num))] at h2
      simp at h2
    · exact bpswCore_of_prime hn
    · exfalso
      rw [anyDivides_eq_false_of_prime hn (fun p hp => by
        rw [oddPrimes139To313, List.mem_filter] at hp
        exact hsmall 314 (by norm_num) p hp.1)] at h4
      exact Bool.false_ne_true h4
    · exact bpswCore_of_prime hn
  · rw [ite_eq_right h128]
    have hbig' := two_pow_le_of_size h128
    have hlen := oddPrimesBelow_length_ge hbig'
    rw [size_toNat] at hlen
    have hfirst : ∀ p ∈ firstOddPrimes (n.size + 63), Nat.Prime p ∧ p < n.toNat :=
      fun p hp => ⟨(prime_of_mem_firstOddPrimes hp).1, lt_of_mem_firstOddPrimes hp hlen⟩
    have hsq : isSquare n = false := by
      cases h : isSquare n
      · rfl
      · exact absurd ((isSquare_eq_true_iff n).mp h) (not_isSquare_of_prime hn)
    rw [ht, anyDivides_eq_false_of_prime hn hfirst, hsq, bpswCore_of_prime hn]
    rfl

/-! ### The definition in terms of `ℕ` -/

theorem toNat_sorensonWebsterBound : sorensonWebsterBound.toNat = 3317044064679887385961981 :=
  toNat_ofNat _

/-- **Below the Sorenson–Webster bound, `isProbablePrime` is `isPrime`.** -/
theorem isProbablePrime_eq_isPrime {n : AzNat} (h : n.toNat < 3317044064679887385961981) :
    isProbablePrime n = isPrime n := by
  unfold isProbablePrime
  by_cases h64 : n.size ≤ 64
  · rw [ite_eq_left h64]
  rw [ite_eq_right h64]
  have h128 : n.size ≤ 128 := by
    rw [← size_toNat]
    exact Nat.size_le.mpr (by omega)
  rw [ite_eq_left h128, ite_eq_left ((lt_iff_toNat_lt _ _).mpr (by rw [toNat_sorensonWebsterBound]; exact h))]

/-- **Between the Sorenson–Webster bound and `2^128`**: `n` is odd, not divisible by an odd prime
`≤ 137` (`≤ 313` from `357913941 · 2^64` on), a strong probable prime to base 2 and a Lucas
probable prime. -/
theorem isProbablePrime_mid {n : AzNat} (h1 : 3317044064679887385961981 ≤ n.toNat)
    (h2 : n.toNat < 2 ^ 128) :
    isProbablePrime n = true ↔
      n.toNat % 2 = 1 ∧ (∀ p, Nat.Prime p → p ≠ 2 → p ≤ 137 → ¬ p ∣ n.toNat) ∧
      (357913941 * 2 ^ 64 ≤ n.toNat →
        ∀ p, Nat.Prime p → 139 ≤ p → p ≤ 313 → ¬ p ∣ n.toNat) ∧
      isStrongProbablePrime n 2 = true ∧ isLucasProbablePrime n = true := by
  have h64 : ¬ n.size ≤ 64 := by
    rw [← size_toNat, Nat.size_le]; omega
  have h128 : n.size ≤ 128 := by rw [← size_toNat, Nat.size_le]; exact h2
  have hsw : ¬ n < sorensonWebsterBound := by
    rw [lt_iff_toNat_lt, toNat_sorensonWebsterBound]; omega
  have hbit : n.testBit 0 = true ↔ n.toNat % 2 = 1 := by
    rw [testBit_eq_toNat_testBit, Nat.testBit_zero]; simp
  have h137 : anyDivides n oddPrimesTo137 = false ↔
      ∀ p, Nat.Prime p → p ≠ 2 → p ≤ 137 → ¬ p ∣ n.toNat := by
    rw [← Bool.not_eq_true, anyDivides_eq_true_iff]
    simp only [oddPrimesTo137, mem_oddPrimesBelow, not_exists, not_and]
    constructor
    · intro h p hp hp2 hp137 hd; exact h p ⟨by omega, hp, hp2⟩ hd
    · intro h p ⟨hp1, hp2, hp3⟩ hd; exact h p hp2 hp3 (by omega) hd
  have h313 : anyDivides n oddPrimes139To313 = false ↔
      ∀ p, Nat.Prime p → 139 ≤ p → p ≤ 313 → ¬ p ∣ n.toNat := by
    rw [← Bool.not_eq_true, anyDivides_eq_true_iff]
    simp only [oddPrimes139To313, List.mem_filter, mem_oddPrimesBelow, decide_eq_true_eq,
      not_exists, not_and]
    constructor
    · intro h p hp h1 h2 hd; exact h p ⟨⟨by omega, hp, by omega⟩, h1⟩ hd
    · intro h p ⟨⟨hp1, hp2, hp3⟩, hp4⟩ hd; exact h p hp2 hp4 (by omega) hd
  have hll : n < llSmallLimit ↔ n.toNat < 357913941 * 2 ^ 64 := by
    rw [lt_iff_toNat_lt, llSmallLimit, toNat_ofNat]
  unfold isProbablePrime
  rw [ite_eq_right h64, ite_eq_left h128, ite_eq_right hsw, bpswCore]
  by_cases hodd : n.toNat % 2 = 1
  · have ht : n.testBit 0 = true := hbit.mpr hodd
    simp only [ht, Bool.true_eq_false, decide_false, Bool.false_or]
    cases hd : anyDivides n oddPrimesTo137
    · have hnd := h137.mp hd
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hl : n < llSmallLimit
      · rw [ite_eq_left hl, Bool.and_eq_true]
        have : ¬ 357913941 * 2 ^ 64 ≤ n.toNat := by rw [hll] at hl; omega
        tauto
      · rw [ite_eq_right hl]
        have hl' : 357913941 * 2 ^ 64 ≤ n.toNat := by rw [hll] at hl; omega
        cases hd2 : anyDivides n oddPrimes139To313
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          have := h313.mp hd2
          tauto
        · simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_and]
          intro _ _ h3
          have := h3 hl'
          rw [← h313] at this
          rw [this] at hd2
          exact absurd hd2 Bool.false_ne_true
    · simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro _ h; rw [← h137] at h; rw [h] at hd; exact absurd hd Bool.false_ne_true
  · have ht : n.testBit 0 = false := by
      cases h : n.testBit 0
      · rfl
      · exact absurd (hbit.mp h) hodd
    simp only [ht, decide_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro h; exact absurd h hodd

/-- **From `2^128` on**: `n` is odd, not divisible by any of the first `b + 63` odd primes (`b`
the number of bits), not a square, a strong probable prime to base 2 and a Lucas probable
prime. -/
theorem isProbablePrime_large {n : AzNat} (h : 2 ^ 128 ≤ n.toNat) :
    isProbablePrime n = true ↔
      n.toNat % 2 = 1 ∧ (∀ p ∈ firstOddPrimes (n.toNat.size + 63), ¬ p ∣ n.toNat) ∧
      ¬ IsSquare n.toNat ∧ isStrongProbablePrime n 2 = true ∧ isLucasProbablePrime n = true := by
  have h128 : ¬ n.size ≤ 128 := by
    rw [← size_toNat, Nat.size_le]; omega
  have h64 : ¬ n.size ≤ 64 := by
    rw [← size_toNat, Nat.size_le]
    have : (2 : ℕ) ^ 64 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  unfold isProbablePrime
  rw [ite_eq_right h64, ite_eq_right h128, size_toNat, bpswCore]
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, anyDivides_eq_true_iff,
    isSquare_eq_true_iff, not_exists, not_and]
  have hbit : n.testBit 0 = true ↔ n.toNat % 2 = 1 := by
    rw [testBit_eq_toNat_testBit, Nat.testBit_zero]; simp
  rw [hbit]
  tauto

/-! ### The search -/

theorem searchFrom_spec (test : AzNat → Bool) :
    ∀ (fuel : ℕ) (m : AzNat), (∃ k, m.toNat ≤ k ∧ k < m.toNat + fuel ∧ test (ofNat k) = true) →
      let r := searchFrom test fuel m
      test r = true ∧ m.toNat ≤ r.toNat ∧ ∀ k, m.toNat ≤ k → k < r.toNat → test (ofNat k) = false
  | 0, m, ⟨k, h1, h2, _⟩ => by omega
  | fuel + 1, m, ⟨k, h1, h2, hk⟩ => by
    unfold searchFrom
    by_cases ht : test m = true
    · rw [ite_eq_left ht]
      exact ⟨ht, le_rfl, fun k h1 h2 => by omega⟩
    · rw [ite_eq_right ht]
      have hm : test (ofNat m.toNat) = false := by
        rw [ofNat_toNat]; simpa using ht
      have hk' : m.toNat + 1 ≤ k := by
        rcases lt_or_eq_of_le h1 with h | h
        · omega
        · subst h; rw [hm] at hk; exact absurd hk Bool.false_ne_true
      obtain ⟨r1, r2, r3⟩ := searchFrom_spec test fuel (m + 1)
        ⟨k, by rw [toNat_add, toNat_one]; exact hk', by rw [toNat_add, toNat_one]; omega, hk⟩
      rw [toNat_add, toNat_one] at r2 r3
      refine ⟨r1, by omega, fun j hj1 hj2 => ?_⟩
      rcases lt_or_eq_of_le hj1 with h | h
      · exact r3 j (by omega) hj2
      · subst h; exact hm

theorem toNat_le_shift (n : AzNat) : 2 * n.toNat + 2 ≤ (1 : ℕ) <<< (n.size + 1) + 2 := by
  rw [Nat.shiftLeft_eq, one_mul, pow_succ, ← size_toNat]
  have := Nat.lt_size_self n.toNat
  omega

/-- Bertrand: there is a prime in `(n, 2n + 2)`. -/
theorem exists_prime_in_range (n : ℕ) : ∃ k, n + 1 ≤ k ∧ k < n + 1 + (2 * n + 2) ∧ Nat.Prime k := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact ⟨2, by omega, by omega, Nat.prime_two⟩
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    exact ⟨p, by omega, by omega, hp⟩

/-- **`nextProbablePrime n` is the least probable prime `> n`.** -/
theorem nextProbablePrime_spec (n : AzNat) :
    n.toNat < (nextProbablePrime n).toNat ∧ isProbablePrime (nextProbablePrime n) = true ∧
      ∀ k, n.toNat < k → k < (nextProbablePrime n).toNat → isProbablePrime (ofNat k) = false := by
  obtain ⟨k, h1, h2, hk⟩ := exists_prime_in_range n.toNat
  have hle := toNat_le_shift n
  obtain ⟨r1, r2, r3⟩ := searchFrom_spec isProbablePrime ((1 : ℕ) <<< (n.size + 1) + 2) (n + 1)
    ⟨k, by rw [toNat_add, toNat_one]; exact h1, by rw [toNat_add, toNat_one]; omega,
      isProbablePrime_of_prime (by rw [toNat_ofNat]; exact hk)⟩
  rw [toNat_add, toNat_one] at r2 r3
  exact ⟨by unfold nextProbablePrime; omega, r1, fun j hj1 hj2 => r3 j (by omega) hj2⟩

/-- **`nextPrime n` is the least prime `> n`.** -/
theorem nextPrime_spec (n : AzNat) :
    n.toNat < (nextPrime n).toNat ∧ Nat.Prime (nextPrime n).toNat ∧
      ∀ k, n.toNat < k → k < (nextPrime n).toNat → ¬ Nat.Prime k := by
  obtain ⟨k, h1, h2, hk⟩ := exists_prime_in_range n.toNat
  have hle := toNat_le_shift n
  have htest : ∀ m : AzNat, (isProbablePrime m && isPrime m) = true ↔ Nat.Prime m.toNat := by
    intro m
    rw [Bool.and_eq_true, isPrime_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨isProbablePrime_of_prime h, h⟩⟩
  obtain ⟨r1, r2, r3⟩ := searchFrom_spec (fun m => isProbablePrime m && isPrime m)
    ((1 : ℕ) <<< (n.size + 1) + 2) (n + 1)
    ⟨k, by rw [toNat_add, toNat_one]; exact h1, by rw [toNat_add, toNat_one]; omega,
      (htest _).mpr (by rw [toNat_ofNat]; exact hk)⟩
  rw [toNat_add, toNat_one] at r2 r3
  refine ⟨by unfold nextPrime; omega, (htest _).mp r1, fun j hj1 hj2 hj => ?_⟩
  have := r3 j (by omega) hj2
  rw [← Bool.not_eq_true, htest, toNat_ofNat] at this
  exact this hj

end Azurite.AzNat
