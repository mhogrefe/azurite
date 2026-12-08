/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Combinatorics.StirlingSecond
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Equiv.Combinatorics.Factorial
public import Azurite.AzNat.Equiv.Conversion
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.Pow
public import Azurite.AzNat.Equiv.Sub
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Combinatorics.Enumerative.Stirling

@[expose] public section

/-!
# Equivalence: Stirling numbers of the second kind

`stirlingSecond_eq`: `(stirlingSecond n k).toNat = Nat.stirlingSecond n k`.

* **The explicit formula** `sum_alt_choose_pow`:
  `Σ_{j ≤ k} (−1)^{k−j} C(k, j) jⁿ = k! S(n, k)` in `ℤ`.  Writing `xⁿ` in the binomial basis
  (`pow_eq_sum_choose`, from Mathlib's `pow_eq_sum_stirlingSecond_mul_descFactorial`), the
  `k`-th forward difference at `0` is `k! S(n, k)` (`fwdDiff_iter_choose_zero`), and it is
  the alternating sum by `fwdDiff_iter_eq_sum_shift`.  `toNat_powCached` (a composite
  power from the table of powers, `PowTable`), `stirlingSecondSums_spec` identifies
  the loop's two sums, `stirlingSecondFormula_eq` the result.
* **The diagonal band**: `stirlingSecondDiagNat_step` (row `i` to row `i + 1` on the entries
  `secondDiag i t = S(i, i − t)`), `toNat_stirlingSecondDiagLoop`, `stirlingSecondDiag_eq`.
-/

namespace Azurite.AzNat

open Nat Finset

/-! ### The explicit formula -/

/-- `xⁿ` in the binomial basis: `xⁿ = Σ_i S(n, i) i! C(x, i)`. -/
theorem pow_eq_sum_choose (n x : ℕ) :
    ((x : ℤ)) ^ n
      = ∑ i ∈ range (n + 1), ((Nat.stirlingSecond n i * i ! : ℕ) : ℤ) * (x.choose i : ℤ) := by
  have h := pow_eq_sum_stirlingSecond_mul_descFactorial x n
  simp only [descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast (by rw [h]; refine sum_congr rfl fun i _ => by ring)

/-- **The explicit formula**: `Σ_{j ≤ k} (−1)^{k−j} C(k, j) jⁿ = k! S(n, k)`. -/
theorem sum_alt_choose_pow (n k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j) * (j : ℤ) ^ n
      = (k ! * Nat.stirlingSecond n k : ℕ) := by
  have hf : (fun x : ℕ => ((x : ℤ)) ^ n)
      = ∑ i ∈ range (n + 1),
          ((Nat.stirlingSecond n i * i ! : ℕ) : ℤ) • (fun x : ℕ => (x.choose i : ℤ)) := by
    funext x
    rw [Finset.sum_apply, pow_eq_sum_choose]
    rfl
  have key := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun x : ℕ => ((x : ℤ)) ^ n) k 0
  rw [hf, fwdDiff_iter_finsetSum, Finset.sum_apply] at key
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range] at key
  simp only [zero_add] at key
  rw [← key]
  by_cases h : k < n + 1
  · rw [ite_eq_left h, Nat.mul_comm]
  · rw [ite_eq_right h, stirlingSecond_eq_zero_of_lt (by omega), Nat.mul_zero, Nat.cast_zero]

/-- The term `(−1)^{k−j} C(k, j) jⁿ` of the formula. -/
def secondTerm (n k j : ℕ) : ℤ := (-1 : ℤ) ^ (k - j) * (k.choose j) * (j : ℤ) ^ n

/-- The binomial update of the loop. -/
theorem choose_succ_eq_div (k j : ℕ) : k.choose j * (k - j) / (j + 1) = k.choose (j + 1) :=
  Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq k j).symm

/-- The table of powers: `iⁿ` at index `i`. -/
def PowTable (n : ℕ) (cache : Array AzNat) : Prop :=
  ∀ i (h : i < cache.size), (cache[i]).toNat = i ^ n

theorem PowTable.getD {n : ℕ} {cache : Array AzNat} (hc : PowTable n cache) {i : ℕ}
    (hi : i < cache.size) : (cache.getD i 0).toNat = i ^ n := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact hc i hi

/-- **The cached power is the power**, whatever the factor table says. -/
theorem toNat_powCached (n : ℕ) (spf : Array ℕ) (cache : Array AzNat) (hc : PowTable n cache)
    (j : ℕ) : (powCached n spf cache j).toNat = j ^ n := by
  unfold powCached
  dsimp only
  split
  · next h =>
    obtain ⟨_, hdvd, hd, he⟩ := h
    rw [toNat_mul, hc.getD hd, hc.getD he, ← Nat.mul_pow,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)]
  · rw [toNat_pow, toNat_ofNat]

theorem PowTable.push {n : ℕ} {cache : Array AzNat} (hc : PowTable n cache) (x : AzNat)
    (hx : x.toNat = cache.size ^ n) : PowTable n (cache.push x) := by
  intro i hi
  rw [Array.size_push] at hi
  rw [Array.getElem_push]
  split
  · exact hc i (by omega)
  · rw [hx, show i = cache.size by omega]

/-- **The loop's sums**: their difference is the formula's partial sum over `[j, j + fuel)`. -/
theorem stirlingSecondSums_spec (n k : ℕ) (spf : Array ℕ) :
    ∀ (fuel j : ℕ) (c : AzNat) (cache : Array AzNat) (pos neg : AzNat),
      c.toNat = k.choose j → PowTable n cache →
      ((stirlingSecondSums n k spf fuel j c cache pos neg).1.toNat : ℤ)
          - (stirlingSecondSums n k spf fuel j c cache pos neg).2.toNat
        = (pos.toNat : ℤ) - neg.toNat + ∑ i ∈ Ico j (j + fuel), secondTerm n k i := by
  intro fuel
  induction fuel with
  | zero => intro j c cache pos neg _ _; simp [stirlingSecondSums]
  | succ fuel ih =>
    intro j c cache pos neg hc hcache
    have hc' : (c * ofNat (k - j) / ofNat (j + 1)).toNat = k.choose (j + 1) := by
      rw [toNat_div, toNat_mul, toNat_ofNat, toNat_ofNat, hc, choose_succ_eq_div]
    have hpj := toNat_powCached n spf cache hcache j
    have hcache' : PowTable n (if cache.size = j ∧ 2 * j ≤ k then
        cache.push (powCached n spf cache j) else cache) := by
      split
      · next h => exact hcache.push _ (by rw [hpj, h.1])
      · exact hcache
    have ht : ((c * powCached n spf cache j).toNat : ℤ) = (k.choose j : ℤ) * (j : ℤ) ^ n := by
      rw [toNat_mul, hpj, hc]
      push_cast
      rfl
    rw [sum_eq_sum_Ico_succ_bot (by omega), show j + (fuel + 1) = j + 1 + fuel by omega]
    unfold stirlingSecondSums
    dsimp only
    by_cases hpar : (k - j) % 2 = 0
    · rw [ite_eq_left hpar, ih _ _ _ _ _ hc' hcache', toNat_add, secondTerm,
        (Nat.even_iff.mpr hpar).neg_one_pow]
      push_cast
      rw [ht]
      ring
    · rw [ite_eq_right hpar, ih _ _ _ _ _ hc' hcache', toNat_add, secondTerm,
        (Nat.odd_iff.mpr (by omega)).neg_one_pow]
      push_cast
      rw [ht]
      ring

/-- **The formula computes `S(n, k)`.** -/
theorem stirlingSecondFormula_eq (n k : ℕ) :
    (stirlingSecondFormula n k).toNat = Nat.stirlingSecond n k := by
  unfold stirlingSecondFormula
  dsimp only
  have h := stirlingSecondSums_spec n k (smallestFactors (k + 1)) (k + 1) 0 (ofNat 1) #[] 0 0
    (by rw [toNat_ofNat, Nat.choose_zero_right]) (fun i hi => absurd hi (by simp))
  rw [toNat_zero, Nat.cast_zero, sub_zero, zero_add, Nat.zero_add, ← range_eq_Ico] at h
  simp only [secondTerm] at h
  rw [sum_alt_choose_pow] at h
  rw [toNat_div, toNat_sub, toNat_factorial]
  have hsub : (stirlingSecondSums n k (smallestFactors (k + 1)) (k + 1) 0 (ofNat 1) #[] 0 0).1.toNat
      - (stirlingSecondSums n k (smallestFactors (k + 1)) (k + 1) 0 (ofNat 1) #[] 0 0).2.toNat
        = k ! * Nat.stirlingSecond n k := by
    omega
  rw [hsub, Nat.mul_div_cancel_left _ (factorial_pos k)]

/-! ### The diagonal band -/

/-- `S(i, i − t)` for `t ≤ i`, `0` beyond: the entries of row `i` along its diagonals. -/
def secondDiag (i t : ℕ) : ℕ := if t ≤ i then Nat.stirlingSecond i (i - t) else 0

/-- `stirlingSecondDiagStep` on `ℕ`. -/
def stirlingSecondDiagNat (i : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | t, p, x :: xs => (x + (i + 1 - t) * p) :: stirlingSecondDiagNat i (t + 1) x xs

theorem map_toNat_stirlingSecondDiagStep (i : ℕ) :
    ∀ (L : List AzNat) (t : ℕ) (p : AzNat),
      (stirlingSecondDiagStep i t p L).map toNat = stirlingSecondDiagNat i t p.toNat (L.map toNat)
  | [], _, _ => rfl
  | x :: xs, t, p => by
    rw [stirlingSecondDiagStep, List.map_cons, List.map_cons, stirlingSecondDiagNat, toNat_add,
      toNat_mul, toNat_ofNat, map_toNat_stirlingSecondDiagStep i xs (t + 1) x]

/-- The diagonal step turns row `i` into row `i + 1`. -/
theorem stirlingSecondDiagNat_step (i : ℕ) :
    ∀ (len t p : ℕ), p = (if t = 0 then 0 else secondDiag i (t - 1)) →
      stirlingSecondDiagNat i t p ((List.range' t len).map (secondDiag i))
        = (List.range' t len).map (secondDiag (i + 1))
  | 0, _, _, _ => rfl
  | len + 1, t, p, hp => by
    rw [List.range'_succ, List.map_cons, List.map_cons, stirlingSecondDiagNat,
      stirlingSecondDiagNat_step i len (t + 1) (secondDiag i t)
        (by rw [ite_eq_right (by omega), Nat.add_sub_cancel])]
    congr 1
    rcases t with _ | s
    · rw [ite_eq_left rfl] at hp
      rw [hp, secondDiag, secondDiag, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _),
        Nat.sub_zero, Nat.sub_zero, stirlingSecond_self, stirlingSecond_self, mul_zero, add_zero]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel] at hp
      rw [hp]
      unfold secondDiag
      by_cases h1 : s + 1 ≤ i
      · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega),
          show i + 1 - (s + 1) = (i - (s + 1)) + 1 by omega,
          show i - s = (i - (s + 1)) + 1 by omega, stirlingSecond_succ_succ]
        ring
      · rw [ite_eq_right h1]
        by_cases h2 : s = i
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), h2, Nat.sub_self,
            Nat.sub_self, stirlingSecond_succ_zero, zero_mul, add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 - (s + 1) = 0 by omega,
            zero_mul, add_zero]

theorem toNat_stirlingSecondDiagLoop (len : ℕ) :
    ∀ (s i : ℕ) (r : List AzNat), r.map toNat = (List.range len).map (secondDiag i) →
      (stirlingSecondDiagLoop s i r).map toNat = (List.range len).map (secondDiag (i + s))
  | 0, i, r, hr => by rw [stirlingSecondDiagLoop, hr]; rfl
  | s + 1, i, r, hr => by
    rw [stirlingSecondDiagLoop, toNat_stirlingSecondDiagLoop len s (i + 1),
      show i + 1 + s = i + (s + 1) by omega]
    rw [map_toNat_stirlingSecondDiagStep, hr, toNat_zero, List.range_eq_range']
    exact stirlingSecondDiagNat_step i len 0 0 (by rw [ite_eq_left rfl])

/-- **The diagonal band computes `S(n, k)`** for `k ≤ n`. -/
theorem stirlingSecondDiag_eq (n k : ℕ) (hk : k ≤ n) :
    (stirlingSecondDiag n k).toNat = Nat.stirlingSecond n k := by
  unfold stirlingSecondDiag
  have hstart : (1 :: List.replicate (n - k) (0 : AzNat)).map toNat
      = (List.range (n - k + 1)).map (secondDiag 0) := by
    apply List.ext_getElem
    · simp
    · intro m h1 h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      rcases m with _ | m
      · rfl
      · rw [List.getElem_cons_succ, List.getElem_replicate, secondDiag, ite_eq_right (by omega)]
        rfl
  have hrow := toNat_stirlingSecondDiagLoop (n - k + 1) n 0 _ hstart
  have hget : ((stirlingSecondDiagLoop n 0 (1 :: List.replicate (n - k) 0))[n - k]?.getD 0).toNat
      = (((List.range (n - k + 1)).map (secondDiag (0 + n)))[n - k]?).getD 0 := by
    rw [← hrow, List.getElem?_map]
    cases (stirlingSecondDiagLoop n 0 (1 :: List.replicate (n - k) 0))[n - k]? with
    | none => rfl
    | some x => rfl
  rw [hget, List.getElem?_map, List.getElem?_range (by omega)]
  show secondDiag (0 + n) (n - k) = _
  rw [secondDiag, ite_eq_left (by omega), Nat.zero_add, show n - (n - k) = k by omega]

/-- **`stirlingSecond` is Mathlib's `Nat.stirlingSecond`.** -/
theorem stirlingSecond_eq (n k : ℕ) :
    (AzNat.stirlingSecond n k).toNat = Nat.stirlingSecond n k := by
  unfold AzNat.stirlingSecond
  by_cases hlt : n < k
  · rw [ite_eq_left hlt, toNat_zero, stirlingSecond_eq_zero_of_lt hlt]
  rw [ite_eq_right hlt]
  by_cases hd : useStirlingSecondDiag n k = true
  · rw [ite_eq_left hd, stirlingSecondDiag_eq n k (by omega)]
  · rw [ite_eq_right hd, stirlingSecondFormula_eq]

end Azurite.AzNat
