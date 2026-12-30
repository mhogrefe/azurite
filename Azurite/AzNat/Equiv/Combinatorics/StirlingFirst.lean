/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Combinatorics.StirlingFirst
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Equiv.Conversion
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Azurite.AzPolynomial.Equiv.Mul

@[expose] public section

/-!
# Equivalence: unsigned Stirling numbers of the first kind

`unsignedStirlingFirst_eq`: `(unsignedStirlingFirst n k).toNat = Nat.stirlingFirst n k`.  The
column rows are `(range len).map (stirlingFirst i)` (`stirlingStepNat_col`), the diagonal rows
`(range len).map (stirlingDiag i)` with `stirlingDiag i t = c(i, i − t)` for `t ≤ i` and `0`
otherwise (`stirlingStepNat_diag`); `toNat_stirlingFirstLoop_col`/`_diag` carry them through
the loop.
-/

namespace Azurite.AzNat

open Nat

/-- `stirlingStep` on `ℕ`. -/
def stirlingStepNat (g : ℕ → ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, x :: xs => g x p :: stirlingStepNat g x xs

theorem map_toNat_stirlingStep (f : AzNat → AzNat → AzNat) (g : ℕ → ℕ → ℕ)
    (hf : ∀ x p, (f x p).toNat = g x.toNat p.toNat) :
    ∀ (L : List AzNat) (p : AzNat),
      (stirlingStep f p L).map toNat = stirlingStepNat g p.toNat (L.map toNat)
  | [], _ => rfl
  | x :: xs, p => by
    rw [stirlingStep, List.map_cons, List.map_cons, stirlingStepNat, hf,
      map_toNat_stirlingStep f g hf xs x]

/-- The column step turns row `i` into row `i + 1`. -/
theorem stirlingStepNat_col (i : ℕ) :
    ∀ (len j p : ℕ), p = (if j = 0 then 0 else stirlingFirst i (j - 1)) →
      stirlingStepNat (fun x p => i * x + p) p ((List.range' j len).map (stirlingFirst i))
        = (List.range' j len).map (stirlingFirst (i + 1))
  | 0, _, _, _ => rfl
  | len + 1, j, p, hp => by
    rw [List.range'_succ, List.map_cons, List.map_cons, stirlingStepNat,
      stirlingStepNat_col i len (j + 1) (stirlingFirst i j)
        (by rw [ite_eq_right (by omega), Nat.add_sub_cancel])]
    congr 1
    rcases j with _ | j
    · rw [ite_eq_left rfl] at hp
      rw [hp, stirlingFirst_succ_zero]
      rcases i with _ | i
      · rfl
      · rw [stirlingFirst_succ_zero, mul_zero]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel] at hp
      rw [hp, stirlingFirst_succ_succ]

/-- `c(i, i − t)` for `t ≤ i`, `0` beyond: the entries of row `i` along its diagonals. -/
def stirlingDiag (i t : ℕ) : ℕ := if t ≤ i then stirlingFirst i (i - t) else 0

/-- The diagonal step turns row `i` into row `i + 1`. -/
theorem stirlingStepNat_diag (i : ℕ) :
    ∀ (len t p : ℕ), p = (if t = 0 then 0 else stirlingDiag i (t - 1)) →
      stirlingStepNat (fun x p => x + i * p) p ((List.range' t len).map (stirlingDiag i))
        = (List.range' t len).map (stirlingDiag (i + 1))
  | 0, _, _, _ => rfl
  | len + 1, t, p, hp => by
    rw [List.range'_succ, List.map_cons, List.map_cons, stirlingStepNat,
      stirlingStepNat_diag i len (t + 1) (stirlingDiag i t)
        (by rw [ite_eq_right (by omega), Nat.add_sub_cancel])]
    congr 1
    rcases t with _ | s
    · rw [ite_eq_left rfl] at hp
      rw [hp, stirlingDiag, stirlingDiag, ite_eq_left (Nat.zero_le _),
        ite_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero, stirlingFirst_self,
        stirlingFirst_self, mul_zero, add_zero]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel] at hp
      rw [hp]
      unfold stirlingDiag
      by_cases h1 : s + 1 ≤ i
      · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega),
          show i + 1 - (s + 1) = (i - (s + 1)) + 1 by omega,
          show i - s = (i - (s + 1)) + 1 by omega, stirlingFirst_succ_succ]
        ring
      · rw [ite_eq_right h1]
        by_cases h2 : s = i
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), h2, Nat.sub_self,
            Nat.sub_self, stirlingFirst_succ_zero]
          rcases i with _ | i
          · rfl
          · rw [stirlingFirst_succ_zero, mul_zero, add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]

theorem toNat_stirlingFirstLoop_col (len : ℕ) :
    ∀ (s i : ℕ) (r : List AzNat), r.map toNat = (List.range len).map (stirlingFirst i) →
      (stirlingFirstLoop false s i r).map toNat = (List.range len).map (stirlingFirst (i + s))
  | 0, i, r, hr => by rw [stirlingFirstLoop, hr]; rfl
  | s + 1, i, r, hr => by
    rw [stirlingFirstLoop]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
      toNat_stirlingFirstLoop_col len s (i + 1), show i + 1 + s = i + (s + 1) by omega]
    rw [map_toNat_stirlingStep _ (fun x p => i * x + p)
      (fun x p => by rw [toNat_add, toNat_mul, toNat_ofNat]), hr, toNat_zero,
      List.range_eq_range']
    exact stirlingStepNat_col i len 0 0 (by rw [ite_eq_left rfl])

theorem toNat_stirlingFirstLoop_diag (len : ℕ) :
    ∀ (s i : ℕ) (r : List AzNat), r.map toNat = (List.range len).map (stirlingDiag i) →
      (stirlingFirstLoop true s i r).map toNat = (List.range len).map (stirlingDiag (i + s))
  | 0, i, r, hr => by rw [stirlingFirstLoop, hr]; rfl
  | s + 1, i, r, hr => by
    rw [stirlingFirstLoop]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
      toNat_stirlingFirstLoop_diag len s (i + 1), show i + 1 + s = i + (s + 1) by omega]
    rw [map_toNat_stirlingStep _ (fun x p => x + i * p)
      (fun x p => by rw [toNat_add, toNat_mul, toNat_ofNat]), hr, toNat_zero,
      List.range_eq_range']
    exact stirlingStepNat_diag i len 0 0 (by rw [ite_eq_left rfl])

/-- Reading entry `m` of a list through `toNat`. -/
theorem toNat_getD_of_map {r : List AzNat} {L : List ℕ} (h : r.map toNat = L) (m : ℕ) :
    ((r[m]?).getD 0).toNat = (L[m]?).getD 0 := by
  rw [← h, List.getElem?_map]
  cases r[m]? with
  | none => rfl
  | some x => rfl

/-- The starting row: `1` followed by `len` zeros is row `0`, both ways. -/
theorem map_toNat_start (len : ℕ) (c : ℕ → ℕ) (h0 : c 0 = 1) (hpos : ∀ t, 0 < t → c t = 0) :
    (1 :: List.replicate len (0 : AzNat)).map toNat = (List.range (len + 1)).map c := by
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    rcases m with _ | m
    · rw [List.getElem_cons_zero, h0]
      rfl
    · rw [List.getElem_cons_succ, List.getElem_replicate, hpos _ (by omega)]
      rfl

/-- **The band computes Mathlib's `Nat.stirlingFirst`.** -/
theorem unsignedStirlingFirstBand_eq (n k : ℕ) :
    (unsignedStirlingFirstBand n k).toNat = stirlingFirst n k := by
  unfold unsignedStirlingFirstBand
  by_cases hlt : n < k
  · rw [ite_eq_left hlt, toNat_zero, stirlingFirst_eq_zero_of_lt hlt]
  rw [ite_eq_right hlt]
  by_cases hk : k ≤ n - k
  · rw [ite_eq_left hk]
    have hrow := toNat_stirlingFirstLoop_col (k + 1) n 0 _
      (map_toNat_start k (stirlingFirst 0) rfl
        (fun t ht => stirlingFirst_eq_zero_of_lt ht))
    rw [toNat_getD_of_map hrow, zero_add, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · rw [ite_eq_right hk]
    have hrow := toNat_stirlingFirstLoop_diag (n - k + 1) n 0 _
      (map_toNat_start (n - k) (stirlingDiag 0) rfl
        (fun t ht => by rw [stirlingDiag, ite_eq_right (by omega)]))
    rw [toNat_getD_of_map hrow, zero_add, List.getElem?_map, List.getElem?_range (by omega)]
    show stirlingDiag n (n - k) = _
    rw [stirlingDiag, ite_eq_left (by omega), show n - (n - k) = k by omega]

/-! ### The product tree -/

open Polynomial

/-- **The rising factorial's coefficients are the Stirling numbers**: the coefficient of `X^k`
in `X (X + 1) ⋯ (X + n − 1)` is `c(n, k)`, over any commutative semiring. -/
theorem coeff_prod_X_add_C_natCast {R : Type*} [CommSemiring R] (n k : ℕ) :
    (∏ i ∈ Finset.range n, (X + C (i : R))).coeff k = (stirlingFirst n k : R) := by
  induction n generalizing k with
  | zero =>
    rw [Finset.prod_range_zero, coeff_one]
    rcases k with _ | k
    · rw [ite_eq_left rfl, stirlingFirst_zero, Nat.cast_one]
    · rw [ite_eq_right (by omega), stirlingFirst_zero_succ, Nat.cast_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_add, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · rw [coeff_mul_X_zero, ih, stirlingFirst_succ_zero, zero_add]
      rcases n with _ | n
      · rw [stirlingFirst_zero, Nat.cast_one, Nat.cast_zero, mul_zero]
      · rw [stirlingFirst_succ_zero, Nat.cast_zero, zero_mul]
    · rw [coeff_mul_X, ih, ih, stirlingFirst_succ_succ]
      push_cast
      ring

theorem toPoly_risingLinear (a : ℕ) :
    AzPolynomial.toPoly (risingLinear a) = X + C (a : AzNat) := by
  rw [risingLinear, AzPolynomial.toPoly_normalize]
  show List.toPoly [ofNat a, 1] = _
  simp only [List.toPoly, map_one, mul_zero, add_zero, mul_one]
  exact add_comm _ _

/-- **The tree is the product of the linear factors.** -/
theorem toPoly_risingProduct (a len : ℕ) (hlen : 1 ≤ len) :
    AzPolynomial.toPoly (risingProduct a len)
      = ∏ i ∈ Finset.range len, (X + C ((a + i : ℕ) : AzNat)) := by
  induction len using Nat.strong_induction_on generalizing a with
  | _ len ih =>
    rw [risingProduct]
    by_cases h1 : len ≤ 1
    · rw [ite_eq_left h1, show len = 1 by omega, Finset.prod_range_one, toPoly_risingLinear,
        Nat.add_zero]
    · rw [ite_eq_right h1]
      have hmul : AzPolynomial.toPoly (if len < 16 then
            risingProduct a (len / 2) * risingProduct (a + len / 2) (len - len / 2)
          else AzPolynomial.mulKroneckerNat (risingProduct a (len / 2))
            (risingProduct (a + len / 2) (len - len / 2)))
          = AzPolynomial.toPoly (risingProduct a (len / 2))
            * AzPolynomial.toPoly (risingProduct (a + len / 2) (len - len / 2)) := by
        split
        · exact AzPolynomial.toPoly_mul _ _
        · exact AzPolynomial.toPoly_mulKroneckerNat _ _
      rw [hmul, ih _ (by omega) a (by omega), ih _ (by omega) (a + len / 2) (by omega)]
      conv_rhs => rw [show len = len / 2 + (len - len / 2) by omega, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.add_assoc]

/-- A left fold of additions is the sum. -/
theorem foldl_add_eq_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : M) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) a = a + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp [add_assoc]

/-- `coeffDot` is the coefficient of the product. -/
theorem coeffDot_eq (L R : AzPolynomial AzNat) (k : ℕ) :
    coeffDot L R k = (AzPolynomial.toPoly L * AzPolynomial.toPoly R).coeff k := by
  rw [coeffDot, foldl_add_eq_sum, zero_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [_root_.coeff_toPoly_eq]

/-- **The tree gives the Stirling numbers.** -/
theorem unsignedStirlingFirstTree_eq (n k : ℕ) (hn : 2 ≤ n) :
    (unsignedStirlingFirstTree n k).toNat = stirlingFirst n k := by
  rw [unsignedStirlingFirstTree, coeffDot_eq, toPoly_risingProduct 0 _ (by omega),
    toPoly_risingProduct _ _ (by omega)]
  have hsplit : (∏ i ∈ Finset.range (n / 2), (X + C ((0 + i : ℕ) : AzNat)))
      * ∏ i ∈ Finset.range (n - n / 2), (X + C ((n / 2 + i : ℕ) : AzNat))
      = ∏ i ∈ Finset.range n, (X + C ((i : ℕ) : AzNat)) := by
    conv_rhs => rw [show n = n / 2 + (n - n / 2) by omega, Finset.prod_range_add]
    simp only [Nat.zero_add]
  rw [hsplit, coeff_prod_X_add_C_natCast]
  exact toNat_ofNat _

/-- **`unsignedStirlingFirst` is Mathlib's `Nat.stirlingFirst`.** -/
theorem unsignedStirlingFirst_eq (n k : ℕ) :
    (unsignedStirlingFirst n k).toNat = stirlingFirst n k := by
  unfold unsignedStirlingFirst
  by_cases h : n < k ∨ useStirlingFirstBand n k = true
  · rw [ite_eq_left h, unsignedStirlingFirstBand_eq]
  · rw [ite_eq_right h]
    simp only [useStirlingFirstBand, decide_eq_true_eq, not_or] at h
    exact unsignedStirlingFirstTree_eq n k (by omega)

end Azurite.AzNat
