/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.Divisors
public import Azurite.AzNat.Equiv.SqrtRem
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Compare
public import Azurite.AzNat.Equiv.Factor
public import Azurite.AzNat.Equiv.Pow
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Correctness of the divisor lists

**`divisorsOfFactor_eq`**: for a list `f` of distinct primes with exponents,
`divisorsOfFactor f` is `Nat.divisors (∏ p ^ e)` in increasing order. The products
`∏ p ^ a` (`a ≤ e`) are all the divisors (`mem_divisorsOfFactors`, `Nat.dvd_prime_pow`), each
divides the product (`dvd_of_mem_divisorsOfFactors`), and they are distinct
(`nodup_divisorsOfFactors`: `d p^a = d' p^b` with `p ∤ d d'` forces `a = b`, `d = d'`).
With `factor_prod`, **`divisors_eq`**: `divisors n` is `Nat.divisors n.toNat` in increasing
order.

For the trial-division `divisorsTrial`: soundness (`mem_divisorsTrial_dvd`) and completeness
(`divisorsTrial_complete`), by the square-root pairing: a divisor `k` of `n` has
`min(k, n/k)² ≤ n`, so the loop reaches it either directly or as the complement `n / d`.
-/

namespace Azurite

namespace AzNat

/-- Soundness: everything `divisorsTrialAux` emits divides `n` (for `n ≠ 0`). -/
theorem mem_divisorsTrialAux_dvd {n : AzNat} :
    ∀ (fuel : ℕ) (d x : AzNat), x ∈ divisorsTrialAux n fuel d → x.toNat ∣ n.toNat := by
  intro fuel
  induction fuel with
  | zero => intro d x hx; exact absurd hx (by simp [divisorsTrialAux])
  | succ fuel ih =>
    intro d x hx
    rw [divisorsTrialAux] at hx
    by_cases hstop : compare (d * d) n == .gt
    · rw [ite_eq_left hstop] at hx
      exact absurd hx (List.not_mem_nil)
    rw [ite_eq_right hstop] at hx
    by_cases hdvd : n % d = 0
    · rw [ite_eq_left hdvd] at hx
      have hd : d.toNat ∣ n.toNat := by
        have h0 : (n % d).toNat = 0 := by rw [hdvd]; rfl
        rw [toNat_mod] at h0
        exact Nat.dvd_of_mod_eq_zero h0
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [toNat_div]
        exact Nat.div_dvd_of_dvd hd
      · exact ih (d + 1) x hx
    · rw [ite_eq_right hdvd] at hx
      exact ih (d + 1) x hx

/-- The completeness invariant: a divisor `k` with `d ≤ k` and `k² ≤ n`
is reached (as is its complement) provided the fuel spans from `d` past
`√n`. -/
theorem divisorsTrialAux_complete {n : AzNat} :
    ∀ (fuel : ℕ) (d : AzNat) (k : ℕ), k ∣ n.toNat → d.toNat ≤ k →
      k * k ≤ n.toNat → Nat.sqrt n.toNat + 1 ≤ d.toNat + fuel →
      (∃ x ∈ divisorsTrialAux n fuel d, x.toNat = k) ∧
      (∃ x ∈ divisorsTrialAux n fuel d, x.toNat = n.toNat / k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d k hk hdk hkk hfuel
    exfalso
    have hks : k ≤ Nat.sqrt n.toNat := Nat.le_sqrt.mpr hkk
    omega
  | succ fuel ih =>
    intro d k hk hdk hkk hfuel
    rw [divisorsTrialAux]
    have hstop : ¬(compare (d * d) n == .gt) := by
      rw [compare_eq_compare_toNat, toNat_mul]
      have hdd : d.toNat * d.toNat ≤ n.toNat :=
        Nat.le_trans (Nat.mul_le_mul hdk hdk) hkk
      intro h
      have := Nat.compare_eq_gt.mp (by simpa using h)
      omega
    rw [ite_eq_right hstop]
    rcases Nat.lt_or_ge d.toNat k with hlt | hge
    · -- not yet at `k`: recurse (whichever branch is taken)
      have hrec := ih (d + 1) k hk (by rw [toNat_add, toNat_one]; omega) hkk
        (by rw [toNat_add, toNat_one]; omega)
      by_cases hdvd : n % d = 0
      · rw [ite_eq_left hdvd]
        exact ⟨⟨hrec.1.choose, List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hrec.1.choose_spec.1), hrec.1.choose_spec.2⟩,
          ⟨hrec.2.choose, List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hrec.2.choose_spec.1), hrec.2.choose_spec.2⟩⟩
      · rw [ite_eq_right hdvd]
        exact hrec
    · -- `d.toNat = k`: this step emits both
      have hdk' : d.toNat = k := by omega
      have h0 : (n % d).toNat = 0 := by
        rw [toNat_mod, hdk']
        exact Nat.mod_eq_zero_of_dvd hk
      have hdvd : n % d = 0 := by
        apply toNat_injective
        rw [h0]
        rfl
      rw [ite_eq_left hdvd]
      refine ⟨⟨d, List.mem_cons_self, hdk'⟩,
        ⟨n / d, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩⟩
      rw [toNat_div, hdk']

/-- **Completeness**: every positive divisor of `n ≠ 0` is listed. -/
theorem divisorsTrial_complete {n : AzNat} (hn : n.toNat ≠ 0) {k : ℕ}
    (hk : k ∣ n.toNat) : ∃ x ∈ AzNat.divisorsTrial n, x.toNat = k := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hn (Nat.eq_zero_of_zero_dvd hk)
  -- the smaller of `k` and `n / k` is below the square root
  rcases Nat.lt_or_ge n.toNat (k * k) with hbig | hsmall
  case inr =>
    -- `k` itself is reached directly
    have h := divisorsTrialAux_complete (n.sqrt.toNat + 1) 1 k hk
      (by rw [toNat_one]; omega) hsmall
      (by rw [toNat_one, toNat_sqrt]; omega)
    exact h.1
  case inl =>
    -- `k` is the complement of `m := n / k`
    have hm : n.toNat / k ∣ n.toNat := Nat.div_dvd_of_dvd hk
    have hm0 : n.toNat / k ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hk)
        (Nat.pos_of_ne_zero hk0)
      omega
    have hmm : (n.toNat / k) * (n.toNat / k) ≤ n.toNat := by
      have hlt : n.toNat / k < k :=
        (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk0)).mpr hbig
      calc (n.toNat / k) * (n.toNat / k) ≤ (n.toNat / k) * k :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ n.toNat := Nat.div_mul_le_self n.toNat k
    have h := divisorsTrialAux_complete (n.sqrt.toNat + 1) 1 (n.toNat / k) hm
      (by
        rw [toNat_one]
        have := Nat.pos_of_ne_zero hm0
        omega) hmm
      (by rw [toNat_one, toNat_sqrt]; omega)
    obtain ⟨x, hx, hxval⟩ := h.2
    refine ⟨x, hx, ?_⟩
    rw [hxval]
    exact Nat.div_div_self hk hn

/-- Soundness at the top level. -/
theorem mem_divisorsTrial_dvd {n : AzNat} {x : AzNat}
    (hx : x ∈ AzNat.divisorsTrial n) : x.toNat ∣ n.toNat :=
  mem_divisorsTrialAux_dvd _ _ _ hx

/-! ### Divisors from a factorization -/

/-- **Every divisor is listed.** -/
theorem mem_divisorsOfFactors (L : List (AzNat × ℕ)) (hL : ∀ pe ∈ L, pe.1.toNat.Prime) :
    ∀ {d : ℕ}, d ∣ (L.map fun pe => pe.1.toNat ^ pe.2).prod →
      ∃ x ∈ divisorsOfFactors L, x.toNat = d := by
  induction L with
  | nil =>
    intro d hd
    exact ⟨1, by simp [divisorsOfFactors], by
      rw [toNat_one]; exact (Nat.dvd_one.1 (by simpa using hd)).symm⟩
  | cons pe L ih =>
    intro d hd
    obtain ⟨p, e⟩ := pe
    rw [List.map_cons, List.prod_cons] at hd
    obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).1 hd
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow (hL (p, e) List.mem_cons_self)).1 hy
    obtain ⟨x, hx, rfl⟩ := ih (fun pe h => hL pe (List.mem_cons_of_mem _ h)) hz
    refine ⟨x * pow p a, ?_, by rw [toNat_mul, toNat_pow, mul_comm]⟩
    simp only [divisorsOfFactors, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨x, hx, a, by omega, rfl⟩

/-- **Everything listed is a divisor.** -/
theorem dvd_of_mem_divisorsOfFactors (L : List (AzNat × ℕ)) :
    ∀ x ∈ divisorsOfFactors L, x.toNat ∣ (L.map fun pe => pe.1.toNat ^ pe.2).prod := by
  induction L with
  | nil =>
    intro x hx
    simp only [divisorsOfFactors, List.mem_singleton] at hx
    rw [hx, toNat_one]
    exact one_dvd _
  | cons pe L ih =>
    intro x hx
    obtain ⟨p, e⟩ := pe
    simp only [divisorsOfFactors, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨d, hd, a, ha, rfl⟩ := hx
    rw [List.map_cons, List.prod_cons, toNat_mul, toNat_pow, mul_comm]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (ih d hd)

/-- `d p^a = d' p^b` with `p` prime dividing neither `d` nor `d'` forces `d = d'`, `a = b`. -/
private theorem eq_of_mul_pow_eq {p d d' a b : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d)
    (hd' : ¬ p ∣ d') (h : d * p ^ a = d' * p ^ b) : d = d' ∧ a = b := by
  have hp0 : ∀ k, 0 < p ^ k := fun k => Nat.pow_pos hp.pos
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    have : d * p ^ a = (d' * p ^ (b - a)) * p ^ a := by
      rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
    have h2 := Nat.eq_of_mul_eq_mul_right (hp0 a) this
    exact hd (h2 ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
  · exact ⟨Nat.eq_of_mul_eq_mul_right (hp0 a) h, rfl⟩
  · exfalso
    have : (d * p ^ (a - b)) * p ^ b = d' * p ^ b := by
      rw [← h, mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
    have h2 := Nat.eq_of_mul_eq_mul_right (hp0 b) this
    exact hd' (h2 ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)

/-- **No divisor is listed twice**, for distinct primes. -/
theorem nodup_divisorsOfFactors (L : List (AzNat × ℕ)) (hp : ∀ pe ∈ L, pe.1.toNat.Prime)
    (hnd : (L.map (·.1.toNat)).Nodup) : ((divisorsOfFactors L).map toNat).Nodup := by
  induction L with
  | nil => simp [divisorsOfFactors]
  | cons pe L ih =>
    obtain ⟨p, e⟩ := pe
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpp : p.toNat.Prime := hp (p, e) List.mem_cons_self
    have hpL : ∀ pe ∈ L, pe.1.toNat.Prime := fun pe h => hp pe (List.mem_cons_of_mem _ h)
    have ih' := ih hpL hnd.2
    -- `p` divides no divisor of the rest
    have hndvd : ∀ d ∈ divisorsOfFactors L, ¬ p.toNat ∣ d.toNat := by
      intro d hd
      have hcop := coprime_pow_prod_of_notMem (a := (p, 1)) hpp hpL hnd.1
      rw [pow_one] at hcop
      exact (Nat.Prime.coprime_iff_not_dvd hpp).1
        (Nat.Coprime.coprime_dvd_right (dvd_of_mem_divisorsOfFactors L d hd) hcop)
    have hval : ∀ (d : AzNat) (a : ℕ), (d * pow p a).toNat = d.toNat * p.toNat ^ a := by
      intro d a
      rw [toNat_mul, toNat_pow]
    rw [divisorsOfFactors, List.map_flatMap, List.nodup_flatMap]
    constructor
    · intro d hd
      rw [List.map_map]
      apply List.Nodup.map_on _ List.nodup_range
      intro a _ b _ hab
      simp only [Function.comp_apply, hval] at hab
      exact (eq_of_mul_pow_eq hpp (hndvd d hd) (hndvd d hd) hab).2
    · refine (List.pairwise_map.1 ih').imp_of_mem ?_
      intro d d' hd hd' hne x hx hx'
      simp only [List.map_map, List.mem_map, Function.comp_apply, hval] at hx hx'
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨b, -, hb⟩ := hx'
      exact hne (eq_of_mul_pow_eq hpp (hndvd d' hd') (hndvd d hd) hb).1.symm

private theorem prod_pow_ne_zero (L : List (AzNat × ℕ)) (hp : ∀ pe ∈ L, pe.1.toNat.Prime) :
    (L.map fun pe => pe.1.toNat ^ pe.2).prod ≠ 0 := by
  rw [Ne, List.prod_eq_zero_iff, List.mem_map]
  rintro ⟨pe, hpe, h⟩
  exact (hp pe hpe).ne_zero (pow_eq_zero_iff'.1 h).1

/-- **`divisorsOfFactor` is the sorted list of divisors** of `∏ p ^ e`, for distinct primes. -/
theorem divisorsOfFactor_eq (f : List (AzNat × ℕ)) (hp : ∀ pe ∈ f, pe.1.toNat.Prime)
    (hnd : (f.map (·.1.toNat)).Nodup) :
    (divisorsOfFactor f).map toNat =
      (Nat.divisors (f.map fun pe => pe.1.toNat ^ pe.2).prod).sort (· ≤ ·) := by
  unfold divisorsOfFactor
  have hperm := (List.mergeSort_perm (divisorsOfFactors f) (· ≤ ·)).map toNat
  apply List.Perm.eq_of_sortedLE
  · rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    have := (List.sortedLE_mergeSort (l := divisorsOfFactors f)).pairwise
    exact this.imp fun h => (le_iff_toNat_le _ _).1 h
  · exact (Finset.sortedLT_sort _).sortedLE
  · rw [List.perm_ext_iff_of_nodup ((nodup_divisorsOfFactors f hp hnd).perm hperm.symm)
      (Finset.sort_nodup _ _)]
    intro x
    rw [hperm.mem_iff, Finset.mem_sort, Nat.mem_divisors, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨dvd_of_mem_divisorsOfFactors f y hy, prod_pow_ne_zero f hp⟩
    · rintro ⟨hx, -⟩
      exact mem_divisorsOfFactors f hp hx

/-- `divisorsOfFactor (factor n)` is the sorted list of divisors of `n ≠ 0`. -/
theorem divisorsOfFactor_factor {n : AzNat} (hn : n.toNat ≠ 0) :
    (divisorsOfFactor (factor n)).map toNat = (Nat.divisors n.toNat).sort (· ≤ ·) := by
  rw [divisorsOfFactor_eq _ (fun _ h => factor_prime h) (factor_nodup n), factor_prod hn]

/-- **`divisors n` is Mathlib's `Nat.divisors n.toNat`, in increasing order.** -/
theorem divisors_eq (n : AzNat) :
    (divisors n).map toNat = (Nat.divisors n.toNat).sort (· ≤ ·) := by
  unfold divisors
  by_cases h0 : n.size = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    rw [← size_toNat, Nat.size_eq_zero] at h0
    rw [h0]
    simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  exact divisorsOfFactor_factor fun h => h0 (by rw [← size_toNat, h]; rfl)

/-- The divisors are strictly increasing. -/
theorem divisors_sorted (n : AzNat) : ((divisors n).map toNat).Pairwise (· < ·) := by
  rw [divisors_eq]
  exact (Finset.sortedLT_sort _).pairwise

/-- **Membership**: `x ∈ divisors n` iff `x ∣ n` and `n ≠ 0`. -/
theorem mem_divisors {n x : AzNat} : x ∈ divisors n ↔ x.toNat ∣ n.toNat ∧ n.toNat ≠ 0 := by
  rw [← Nat.mem_divisors, ← Finset.mem_sort (· ≤ ·), ← divisors_eq, List.mem_map]
  constructor
  · intro h
    exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    rwa [← toNat_injective hxy]

end AzNat

end Azurite
