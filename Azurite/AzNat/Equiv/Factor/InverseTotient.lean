/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.InverseTotient
public import Azurite.AzNat.Equiv.Factor.Divisors
public import Azurite.AzNat.Equiv.Factor.Totient
public import Azurite.AzNat.Equiv.Add

@[expose] public section

/-!
# Correctness of the inverse of the totient function

**`mem_inverseTotient`**: `m ∈ inverseTotient n ↔ totient m = n`, and
**`inverseTotient_sorted`**: the list is strictly increasing.

The proof is in three layers.

* **Theory** (natural numbers, `InverseTotient.Sol`): `Sol ps r k` says that `k ≠ 0` has all
  its prime factors in the list `ps` and `φ(k) = r`.  `sol_cons` splits off a prime `ℓ` of
  the list: `k` does not have it, or `k = ℓ ^ (a + 1) k'` and
  `r = (ℓ − 1) ℓ ^ a φ(k')`.  `sol_filter`: the primes `q` with `q − 1 ∤ r` can be dropped
  (`q ∣ k` gives `q − 1 ∣ φ(k)`).
* **The search on natural numbers** (`powersN`, `goN`, the model of `invTotientPowers` and
  `invTotientGo`): `goN_spec`, the search gives exactly the `m k` with `Sol ps r k`.
* **`AzNat`**: the search is its model under `toNat` (`toNat_invTotientGo`); every divisor
  of `n` is in `divisorsOfFactors (factor n)` (`mem_divisorsOfFactors`), so every prime `ℓ`
  with `ℓ − 1 ∣ n` is in `totientPrimes n`, and these are all the primes of a solution.

The search is proven once for any list of primes that contains all those `ℓ`
(`mem_inverseTotientWith_iff`), which gives both `inverseTotient` and
`inverseTotientOfFactor` (**`mem_inverseTotientOfFactor_iff`**: for a list `f` of primes `p`
with exponents `e`, exactly the `m` with `φ(m) = ∏ p ^ e`; `inverseTotientOfFactor_factor`:
on `factor n` it is `inverseTotient n`).
-/

namespace Azurite.InverseTotient

open Nat

/-- `k ≠ 0` has all its prime factors in `ps`, and `φ(k) = r`. -/
def Sol (ps : List ℕ) (r k : ℕ) : Prop :=
  k ≠ 0 ∧ (∀ p ∈ k.primeFactors, p ∈ ps) ∧ φ k = r

theorem sol_nil {r k : ℕ} : Sol [] r k ↔ k = 1 ∧ r = 1 := by
  constructor
  · rintro ⟨h0, hp, hr⟩
    have h1 : k = 1 := by
      rcases Nat.primeFactors_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hpk => by
        simpa using hp p hpk) with h | h
      · exact absurd h h0
      · exact h
    subst h1
    exact ⟨rfl, by rw [← hr]; rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨one_ne_zero, by simp, by simp⟩

/-- The primes `q` with `q − 1 ∤ r` cannot divide a `k` with `φ(k) = r`. -/
theorem sol_filter {ps : List ℕ} {r k : ℕ} :
    Sol (ps.filter fun q => r % (q - 1) = 0) r k ↔ Sol ps r k := by
  constructor
  · rintro ⟨h0, hp, hr⟩
    exact ⟨h0, fun p hpk => (List.mem_filter.1 (hp p hpk)).1, hr⟩
  · rintro ⟨h0, hp, hr⟩
    refine ⟨h0, fun p hpk => List.mem_filter.2 ⟨hp p hpk, ?_⟩, hr⟩
    have hd : φ p ∣ φ k := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpk)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hpk), hr] at hd
    simpa using Nat.mod_eq_zero_of_dvd hd

/-- **Splitting off a prime of the list.** -/
theorem sol_cons {ℓ : ℕ} {ps : List ℕ} {r k : ℕ} (hℓ : ℓ.Prime) (hnot : ℓ ∉ ps) :
    Sol (ℓ :: ps) r k ↔
      Sol ps r k ∨ ∃ a r' k', k = ℓ ^ (a + 1) * k' ∧ r = (ℓ - 1) * (ℓ ^ a * r') ∧
        Sol ps r' k' := by
  constructor
  · rintro ⟨h0, hp, hr⟩
    by_cases hd : ℓ ∣ k
    · right
      obtain ⟨e, k', hnd, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 ℓ hℓ.ne_one
      obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := by
        rcases e with _ | a
        · rw [pow_zero, one_mul] at hk
          exact absurd (hk ▸ hd) hnd
        · exact ⟨a, rfl⟩
      have hk0 : k' ≠ 0 := by rintro rfl; exact hnd (dvd_zero _)
      have hco : Nat.Coprime (ℓ ^ (a + 1)) k' :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hnd)
      refine ⟨a, φ k', k', hk, ?_, hk0, fun p hpk => ?_, rfl⟩
      · rw [← hr, hk, Nat.totient_mul hco, Nat.totient_prime_pow_succ hℓ]
        ring
      · have hpk' : p ∣ k' := Nat.dvd_of_mem_primeFactors hpk
        have hmem := hp p (Nat.mem_primeFactors.2
          ⟨Nat.prime_of_mem_primeFactors hpk, hk ▸ Dvd.dvd.mul_left hpk' _, h0⟩)
        rcases List.mem_cons.1 hmem with rfl | h
        · exact absurd hpk' hnd
        · exact h
    · left
      refine ⟨h0, fun p hpk => ?_, hr⟩
      rcases List.mem_cons.1 (hp p hpk) with rfl | h
      · exact absurd (Nat.dvd_of_mem_primeFactors hpk) hd
      · exact h
  · rintro (⟨h0, hp, hr⟩ | ⟨a, r', k', rfl, rfl, h0, hp, rfl⟩)
    · exact ⟨h0, fun p hpk => List.mem_cons_of_mem _ (hp p hpk), hr⟩
    · have hnd : ¬ ℓ ∣ k' := fun hd => hnot (hp ℓ (Nat.mem_primeFactors.2 ⟨hℓ, hd, h0⟩))
      have hco : Nat.Coprime (ℓ ^ (a + 1)) k' :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hnd)
      refine ⟨mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) h0, fun p hpk => ?_, ?_⟩
      · have hpp := Nat.prime_of_mem_primeFactors hpk
        rcases (Nat.Prime.dvd_mul hpp).1 (Nat.dvd_of_mem_primeFactors hpk) with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hpp hℓ).1 (hpp.dvd_of_dvd_pow h)]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hp p (Nat.mem_primeFactors.2 ⟨hpp, h, h0⟩))
      · rw [Nat.totient_mul hco, Nat.totient_prime_pow_succ hℓ]
        ring

/-! ### The search on natural numbers -/

/-- The model of `invTotientPowers`. -/
def powersN (rec : ℕ → ℕ → List ℕ) (ℓ : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, r, m =>
    rec r m ++ (if r % ℓ = 0 then powersN rec ℓ fuel (r / ℓ) (m * ℓ) else [])

/-- The model of `invTotientGo`. -/
def goN (fuel : ℕ) : ℕ → List ℕ → ℕ → ℕ → List ℕ
  | _, [], r, m => if r = 1 then [m] else []
  | 0, _ :: _, _, _ => []
  | len + 1, ℓ :: ps, r, m =>
    goN fuel len ps r m ++
      (if r % (ℓ - 1) = 0 then
        powersN (fun r m => goN fuel len (ps.filter fun q => r % (q - 1) = 0) r m)
          ℓ fuel (r / (ℓ - 1)) (m * ℓ)
      else [])

theorem powersN_spec {rec : ℕ → ℕ → List ℕ} {ps : List ℕ} {ℓ B : ℕ} (hℓ : 2 ≤ ℓ)
    (hrec : ∀ r m x, 0 < r → r < B → (x ∈ rec r m ↔ ∃ k, Sol ps r k ∧ x = m * k)) :
    ∀ (f r m x : ℕ), 0 < r → r < B → r < 2 ^ f →
      (x ∈ powersN rec ℓ f r m ↔
        ∃ a r' k, r = ℓ ^ a * r' ∧ Sol ps r' k ∧ x = m * ℓ ^ a * k) := by
  intro f
  induction f with
  | zero => intro r m x hr _ h; simp at h; omega
  | succ f ih =>
    intro r m x hr hB hf
    simp only [powersN, List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨k, hk, rfl⟩ := (hrec r m x hr hB).1 h
        exact ⟨0, r, k, by simp, hk, by simp⟩
      · split_ifs at h with hd
        · have hdvd : ℓ ∣ r := Nat.dvd_of_mod_eq_zero hd
          have hpos : 0 < r / ℓ := Nat.div_pos (Nat.le_of_dvd hr hdvd) (by omega)
          have hle : r / ℓ ≤ r / 2 := Nat.div_le_div_left hℓ (by norm_num)
          obtain ⟨a, r', k, hr', hk, rfl⟩ :=
            (ih (r / ℓ) (m * ℓ) x hpos (by omega) (by rw [pow_succ] at hf; omega)).1 h
          refine ⟨a + 1, r', k, ?_, hk, by ring⟩
          rw [pow_succ, mul_right_comm, ← hr', Nat.div_mul_cancel hdvd]
        · simp at h
    · rintro ⟨a, r', k, rfl, hk, rfl⟩
      rcases a with _ | a
      · left
        exact (hrec _ m _ hr hB).2 ⟨k, by simpa using hk, by simp⟩
      · right
        have hd : ℓ ^ (a + 1) * r' % ℓ = 0 :=
          Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self ℓ (by omega)) r')
        have hq : ℓ ^ (a + 1) * r' / ℓ = ℓ ^ a * r' := by
          rw [pow_succ, mul_right_comm, Nat.mul_div_cancel _ (by omega)]
        simp only [hd, ↓reduceIte]
        have hpos : 0 < ℓ ^ a * r' := by
          rcases Nat.eq_zero_or_pos (ℓ ^ a * r') with h | h
          · rw [pow_succ, mul_right_comm, h, zero_mul] at hr; omega
          · exact h
        have hle : ℓ ^ (a + 1) * r' / ℓ ≤ ℓ ^ (a + 1) * r' / 2 :=
          Nat.div_le_div_left hℓ (by norm_num)
        rw [hq] at hle ⊢
        exact (ih _ (m * ℓ) _ hpos (by omega) (by rw [pow_succ 2] at hf; omega)).2
          ⟨a, r', k, rfl, hk, by ring⟩

/-- **The search gives exactly the `m k` with `Sol ps r k`.** -/
theorem goN_spec (fuel : ℕ) :
    ∀ (len : ℕ) (ps : List ℕ) (r m x : ℕ), ps.length ≤ len → (∀ p ∈ ps, p.Prime) →
      ps.Nodup → 0 < r → r < 2 ^ fuel →
      (x ∈ goN fuel len ps r m ↔ ∃ k, Sol ps r k ∧ x = m * k) := by
  have hnil : ∀ (len r m x : ℕ),
      (x ∈ goN fuel len [] r m ↔ ∃ k, Sol [] r k ∧ x = m * k) := by
    intro len r m x
    have : goN fuel len [] r m = if r = 1 then [m] else [] := by cases len <;> rfl
    rw [this]
    constructor
    · intro h
      split_ifs at h with h1
      · exact ⟨1, sol_nil.2 ⟨rfl, h1⟩, by simpa using h⟩
      · simp at h
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨rfl, rfl⟩ := sol_nil.1 hk
      simp
  intro len
  induction len with
  | zero =>
    intro ps r m x hlen
    obtain rfl : ps = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
    intro _ _ _ _
    exact hnil 0 r m x
  | succ len ih =>
    intro ps r m x hlen hprime hnd hr hB
    rcases ps with _ | ⟨ℓ, ps⟩
    · exact hnil _ r m x
    have hℓ : ℓ.Prime := hprime ℓ List.mem_cons_self
    have hps : ∀ p ∈ ps, p.Prime := fun p hp => hprime p (List.mem_cons_of_mem _ hp)
    rw [List.nodup_cons] at hnd
    have hlen' : ps.length ≤ len := by simpa using hlen
    have hrec : ∀ r' m' x', 0 < r' → r' < 2 ^ fuel →
        (x' ∈ (fun r m => goN fuel len (ps.filter fun q => r % (q - 1) = 0) r m) r' m' ↔
          ∃ k, Sol ps r' k ∧ x' = m' * k) := by
      intro r' m' x' hr' hB'
      have := ih (ps.filter fun q => r' % (q - 1) = 0) r' m' x'
        ((List.length_filter_le _ _).trans hlen')
        (fun p hp => hps p (List.mem_filter.1 hp).1) (hnd.2.filter _) hr' hB'
      rw [this]
      exact exists_congr fun k => and_congr_left fun _ => sol_filter
    have hsp := powersN_spec hℓ.two_le hrec
    simp only [goN, List.mem_append]
    rw [ih ps r m x hlen' hps hnd.2 hr hB]
    constructor
    · rintro (⟨k, hk, rfl⟩ | h)
      · exact ⟨k, (sol_cons hℓ hnd.1).2 (Or.inl hk), rfl⟩
      · split_ifs at h with hd
        · have hdvd : ℓ - 1 ∣ r := Nat.dvd_of_mod_eq_zero hd
          have h1 : 0 < ℓ - 1 := by have := hℓ.two_le; omega
          have hpos : 0 < r / (ℓ - 1) := Nat.div_pos (Nat.le_of_dvd hr hdvd) h1
          have hle : r / (ℓ - 1) ≤ r := Nat.div_le_self _ _
          obtain ⟨a, r', k, hr', hk, rfl⟩ :=
            (hsp fuel (r / (ℓ - 1)) (m * ℓ) x hpos (by omega) (by omega)).1 h
          refine ⟨ℓ ^ (a + 1) * k, (sol_cons hℓ hnd.1).2 (Or.inr ⟨a, r', k, rfl, ?_, hk⟩),
            by ring⟩
          rw [← hr', Nat.mul_div_cancel' hdvd]
        · simp at h
    · rintro ⟨k, hk, rfl⟩
      rcases (sol_cons hℓ hnd.1).1 hk with hk | ⟨a, r', k', rfl, rfl, hk'⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · right
        have h1 : 0 < ℓ - 1 := by have := hℓ.two_le; omega
        have hd : (ℓ - 1) * (ℓ ^ a * r') % (ℓ - 1) = 0 := Nat.mul_mod_right _ _
        have hq : (ℓ - 1) * (ℓ ^ a * r') / (ℓ - 1) = ℓ ^ a * r' := Nat.mul_div_cancel_left _ h1
        simp only [hd, ↓reduceIte]
        rw [hq]
        have hpos : 0 < ℓ ^ a * r' := by
          rcases Nat.eq_zero_or_pos (ℓ ^ a * r') with h | h
          · rw [h, mul_zero] at hr; omega
          · exact h
        have hle : ℓ ^ a * r' ≤ (ℓ - 1) * (ℓ ^ a * r') := Nat.le_mul_of_pos_left _ h1
        exact (hsp fuel _ (m * ℓ) _ hpos (by omega) (by omega)).2 ⟨a, r', k', rfl, hk', by ring⟩

end Azurite.InverseTotient

namespace Azurite.AzNat

open InverseTotient

/-! ### The search is its model -/

theorem toNat_invTotientPowers {rec : AzNat → AzNat → List AzNat} {recN : ℕ → ℕ → List ℕ}
    (hrec : ∀ r m, (rec r m).map toNat = recN r.toNat m.toNat) (ℓ : AzNat) :
    ∀ (f : ℕ) (r m : AzNat), (invTotientPowers rec ℓ f r m).map toNat =
      powersN recN ℓ.toNat f r.toNat m.toNat := by
  intro f
  induction f with
  | zero => intro r m; rfl
  | succ f ih =>
    intro r m
    have hc : (r % ℓ = 0) ↔ (r.toNat % ℓ.toNat = 0) := by rw [eq_zero_iff_toNat, toNat_mod]
    simp only [invTotientPowers, powersN, List.map_append, hrec]
    by_cases h : r.toNat % ℓ.toNat = 0
    · simp only [hc.2 h, h, ↓reduceIte, ih, toNat_div, toNat_mul]
    · simp only [mt hc.1 h, h, ↓reduceIte, List.map_nil]

theorem toNat_invTotientGo (fuel : ℕ) :
    ∀ (len : ℕ) (ps : List AzNat) (r m : AzNat), (invTotientGo fuel len ps r m).map toNat =
      goN fuel len (ps.map toNat) r.toNat m.toNat := by
  have hnil : ∀ (len : ℕ) (r m : AzNat), (invTotientGo fuel len [] r m).map toNat =
      goN fuel len [] r.toNat m.toNat := by
    intro len r m
    have h1 : invTotientGo fuel len [] r m = if r = 1 then [m] else [] := by cases len <;> rfl
    have h2 : goN fuel len [] r.toNat m.toNat = if r.toNat = 1 then [m.toNat] else [] := by
      cases len <;> rfl
    rw [h1, h2]
    by_cases h : r.toNat = 1
    · simp only [(eq_one_iff_toNat r).2 h, toNat_one, ↓reduceIte, List.map_cons, List.map_nil]
    · simp only [mt (eq_one_iff_toNat r).1 h, h, ↓reduceIte, List.map_nil]
  intro len
  induction len with
  | zero =>
    intro ps r m
    rcases ps with _ | ⟨ℓ, ps⟩
    · exact hnil 0 r m
    · rfl
  | succ len ih =>
    intro ps r m
    rcases ps with _ | ⟨ℓ, ps⟩
    · exact hnil _ r m
    have hc : (r % (ℓ - 1) = 0) ↔ (r.toNat % (ℓ.toNat - 1) = 0) := by
      rw [eq_zero_iff_toNat, toNat_mod, toNat_sub, toNat_one]
    have hrec : ∀ r' m' : AzNat,
        ((fun r m => invTotientGo fuel len (ps.filter fun q => r % (q - 1) = 0) r m) r' m').map
          toNat =
        (fun r m => goN fuel len ((ps.map toNat).filter fun q => r % (q - 1) = 0) r m)
          r'.toNat m'.toNat := by
      intro r' m'
      simp only [ih]
      congr 1
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro q _
      simp only [Function.comp_apply, decide_eq_decide]
      rw [eq_zero_iff_toNat, toNat_mod, toNat_sub, toNat_one]
    simp only [invTotientGo, goN, List.map_cons, List.map_append, ih]
    by_cases h : r.toNat % (ℓ.toNat - 1) = 0
    · simp only [hc.2 h, h, ↓reduceIte]
      rw [toNat_invTotientPowers (recN := fun r m =>
        goN fuel len ((ps.map toNat).filter fun q => r % (q - 1) = 0) r m) hrec,
        toNat_div, toNat_sub, toNat_one, toNat_mul]
    · simp only [mt hc.1 h, h, ↓reduceIte, List.map_nil]

/-! ### Sorting -/

theorem mem_sortDedup {l : List AzNat} {x : AzNat} : x ∈ sortDedup l ↔ x ∈ l := by
  unfold sortDedup
  constructor
  · intro h
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 h
    exact List.mem_mergeSort.1 (groupRuns_key_mem _ pe hpe)
  · intro h
    have hs : x ∈ l.mergeSort (· ≤ ·) := List.mem_mergeSort.2 h
    rw [← groupRuns_expand (l.mergeSort (· ≤ ·))] at hs
    obtain ⟨pe, hpe, hx⟩ := List.mem_flatMap.1 hs
    exact List.mem_map.2 ⟨pe, hpe, (List.mem_replicate.1 hx).2.symm⟩

theorem sortDedup_sorted (l : List AzNat) : (sortDedup l).Pairwise (· < ·) :=
  groupRuns_sorted _ (List.sortedLE_mergeSort (l := l)).pairwise

/-! ### The primes of a solution -/

theorem totientPrimesOfFactor_prime {f : List (AzNat × ℕ)} {x : AzNat}
    (h : x ∈ totientPrimesOfFactor f) : x.toNat.Prime := by
  unfold totientPrimesOfFactor at h
  exact (isPrime_eq_true_iff x).1 (List.mem_filter.1 (mem_sortDedup.1 (List.mem_reverse.1 h))).2

theorem totientPrimesOfFactor_nodup (f : List (AzNat × ℕ)) :
    ((totientPrimesOfFactor f).map toNat).Nodup := by
  unfold totientPrimesOfFactor
  rw [List.map_reverse, List.nodup_reverse]
  have h := sortDedup_sorted (((divisorsOfFactors f).map (· + 1)).filter isPrime)
  have h' : (List.map toNat (sortDedup (((divisorsOfFactors f).map
      (· + 1)).filter isPrime))).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact h.imp fun h => (lt_iff_toNat_lt _ _).1 h
  exact h'.imp fun h => h.ne

/-- Every prime `p` with `p − 1 ∣ ∏ p ^ e` is found, for a list of primes. -/
theorem mem_totientPrimesOfFactor {f : List (AzNat × ℕ)} (hf : ∀ pe ∈ f, pe.1.toNat.Prime)
    {p : ℕ} (hp : p.Prime) (hd : p - 1 ∣ (f.map fun pe => pe.1.toNat ^ pe.2).prod) :
    p ∈ (totientPrimesOfFactor f).map toNat := by
  obtain ⟨x, hx, hxd⟩ := mem_divisorsOfFactors f hf hd
  have hxp : (x + 1).toNat = p := by
    rw [toNat_add, toNat_one, hxd]
    have := hp.two_le
    omega
  refine List.mem_map.2 ⟨x + 1, ?_, hxp⟩
  unfold totientPrimesOfFactor
  refine List.mem_reverse.2 (mem_sortDedup.2 (List.mem_filter.2
    ⟨List.mem_map.2 ⟨x, hx, rfl⟩, (isPrime_eq_true_iff _).2 (hxp ▸ hp)⟩))

theorem totientPrimes_prime {n x : AzNat} (h : x ∈ totientPrimes n) : x.toNat.Prime :=
  totientPrimesOfFactor_prime h

theorem totientPrimes_nodup (n : AzNat) : ((totientPrimes n).map toNat).Nodup :=
  totientPrimesOfFactor_nodup _

/-- Every prime `p` with `p − 1 ∣ n` is found. -/
theorem mem_totientPrimes {n : AzNat} (hn : n.toNat ≠ 0) {p : ℕ} (hp : p.Prime)
    (hd : p - 1 ∣ n.toNat) : p ∈ (totientPrimes n).map toNat := by
  rw [← factor_prod hn] at hd
  exact mem_totientPrimesOfFactor (fun pe h => factor_prime h) hp hd

/-! ### The theorems -/

/-- **The search lists exactly the `m` with `φ(m) = n`**, given distinct primes `ps` that
include every prime `p` with `p − 1 ∣ n`. -/
theorem mem_inverseTotientWith_iff {n : AzNat} (hn : n.toNat ≠ 0) {ps : List AzNat}
    (hprime : ∀ x ∈ ps, x.toNat.Prime) (hnd : (ps.map toNat).Nodup)
    (hall : ∀ p : ℕ, p.Prime → p - 1 ∣ n.toNat → p ∈ ps.map toNat) (m : AzNat) :
    m ∈ inverseTotientWith n ps ↔ Nat.totient m.toNat = n.toNat := by
  unfold inverseTotientWith
  rw [mem_sortDedup, ← List.mem_map_of_injective (f := toNat) (fun a b h => toNat_injective h),
    toNat_invTotientGo,
    goN_spec n.size _ _ _ _ _ (by simp) (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact hprime x hx) hnd (Nat.pos_of_ne_zero hn)
      (by rw [← size_toNat]; exact Nat.lt_size_self _)]
  rw [toNat_one]
  constructor
  · rintro ⟨k, ⟨_, _, hk⟩, hm⟩
    rw [hm, one_mul, hk]
  · intro h
    have hm0 : m.toNat ≠ 0 := by
      rintro h'
      rw [h', Nat.totient_zero] at h
      exact hn h.symm
    refine ⟨m.toNat, ⟨hm0, fun p hp => ?_, h⟩, (one_mul _).symm⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    apply hall p hpp
    rw [← h, ← Nat.totient_prime hpp]
    exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)

/-- **`inverseTotient n` lists exactly the `m` with `φ(m) = n`** (in natural numbers). -/
theorem mem_inverseTotient_iff (n m : AzNat) :
    m ∈ inverseTotient n ↔ Nat.totient m.toNat = n.toNat := by
  unfold inverseTotient
  split_ifs with h0
  · subst h0
    rw [List.mem_singleton, toNat_zero, Nat.totient_eq_zero, eq_zero_iff_toNat]
  have hn : n.toNat ≠ 0 := mt (eq_zero_iff_toNat n).2 h0
  exact mem_inverseTotientWith_iff hn (fun _ h => totientPrimes_prime h) (totientPrimes_nodup n)
    (fun _ hp hd => mem_totientPrimes hn hp hd) m

/-- **`inverseTotient` inverts `totient`.** -/
theorem mem_inverseTotient (n m : AzNat) : m ∈ inverseTotient n ↔ totient m = n := by
  rw [mem_inverseTotient_iff, ← toNat_totient]
  exact ⟨fun h => toNat_injective h, fun h => h ▸ rfl⟩

/-- **The list is strictly increasing.** -/
theorem inverseTotient_sorted (n : AzNat) : (inverseTotient n).Pairwise (· < ·) := by
  unfold inverseTotient
  split_ifs
  · simp
  · exact sortDedup_sorted _

/-- **`inverseTotientOfFactor f` lists exactly the `m` with `φ(m) = ∏ p ^ e`**, for a list
of primes `p` (not necessarily distinct). -/
theorem mem_inverseTotientOfFactor_iff {f : List (AzNat × ℕ)}
    (hf : ∀ pe ∈ f, pe.1.toNat.Prime) (m : AzNat) :
    m ∈ inverseTotientOfFactor f ↔
      Nat.totient m.toNat = (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  have hval : (listProd (f.map fun pe => pow pe.1 pe.2)).toNat =
      (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
    rw [toNat_listProd, List.map_map]
    congr 1
    apply List.map_congr_left
    intro pe _
    simp only [Function.comp_apply, toNat_pow]
  have hn : (listProd (f.map fun pe => pow pe.1 pe.2)).toNat ≠ 0 := by
    rw [hval, Ne, List.prod_eq_zero_iff, List.mem_map]
    rintro ⟨pe, hpe, h⟩
    exact (hf pe hpe).ne_zero (pow_eq_zero_iff'.1 h).1
  unfold inverseTotientOfFactor
  rw [mem_inverseTotientWith_iff hn (fun _ h => totientPrimesOfFactor_prime h)
    (totientPrimesOfFactor_nodup f)
    (fun _ hp hd => mem_totientPrimesOfFactor hf hp (hval ▸ hd)) m, hval]

/-- `inverseTotientOfFactor (factor n)` is `inverseTotient n`, for `n ≠ 0`. -/
theorem inverseTotientOfFactor_factor {n : AzNat} (hn : n.toNat ≠ 0) :
    inverseTotientOfFactor (factor n) = inverseTotient n := by
  have h0 : n ≠ 0 := fun h => hn (by rw [h]; rfl)
  have hp : (listProd ((factor n).map fun pe => pow pe.1 pe.2)) = n := by
    apply toNat_injective
    rw [toNat_listProd, List.map_map, ← factor_prod hn]
    congr 1
    apply List.map_congr_left
    intro pe _
    simp only [Function.comp_apply, toNat_pow]
  unfold inverseTotientOfFactor inverseTotient totientPrimes
  rw [hp, ite_eq_right_of_eq_false _ _ (eq_false h0)]

/-- **The list is strictly increasing.** -/
theorem inverseTotientOfFactor_sorted (f : List (AzNat × ℕ)) :
    (inverseTotientOfFactor f).Pairwise (· < ·) :=
  sortDedup_sorted _

end Azurite.AzNat
