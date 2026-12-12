/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.RamanujanTau
public import Azurite.AzNat.Equiv.Factor
public import Azurite.AzNat.Equiv.DivExact
public import Azurite.AzNat.Equiv.Pow
public import Azurite.AzNat.Equiv.RingEquiv
public import Azurite.AzInt.Equiv.Basic
public import Azurite.AzInt.Equiv.Sub
public import Azurite.AzInt.Equiv.Mul
public import Azurite.AzPolynomial.Equiv.Mul
public import Azurite.AzPolynomial.Equiv.Truncate
public import Azurite.AzPolynomial.Equiv.Kronecker
public import Azurite.AzPolynomial.Equiv.KroneckerInt
public import Azurite.AzPolynomial.Equiv.KroneckerBits
public import Azurite.Theory.RamanujanTau.Mordell
public import Azurite.Theory.RamanujanTau.Product
public import Azurite.AzInt.Equiv.RingEquiv
public import Azurite.AzInt.Equiv.Add

@[expose] public section

/-!
# Correctness of Ramanujan's tau function

Against `Azurite.RamanujanTau.ramanujanTau`, whose values are the q-expansion coefficients of
Mathlib's `Δ` (`RamanujanTau.ramanujanTau_eq_coeff`):

* `getN_sigmaTable`: the sieve gives `σ_k(n)` for `n < len`.
* `getZ_jacobiSquare`: the direct square of the sparse Jacobi series is `J_K ^ 2`.
* `toInt_ramanujanTauCoeffs`, **`coeff_ramanujanTauSeries`**: the series gives `τ(n)` for
  `n < len` (and `0` beyond), by Jacobi's identity (`RamanujanTau.coeff_jacobiSum_pow`).
* `toInt_ramanujanTauCoeffsEisenstein`, `coeff_ramanujanTauSeriesEisenstein`: the same for the
  method by `E₄` and `E₆` (`RamanujanTau.ramanujanTau_eq_sigma`).
* `toInt_ramanujanTauPrimePow`: the recurrence gives `τ(p ^ e)` from `τ(p)`
  (`RamanujanTau.ramanujanTau_prime_pow_succ_succ`).
* **`toInt_ramanujanTauOfFactor`**: for a list of distinct primes with exponents, the result is
  `τ(∏ p ^ e)` (multiplicativity, `RamanujanTau.ramanujanTau_mul`).
* **`toInt_ramanujanTau`**: `ramanujanTau n` is `τ(n)`; `ramanujanTau_eq_qExpansion`: it is the
  `n`th q-expansion coefficient of `Δ`.
-/

namespace Azurite.AzNat

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The entry `i` of an array of `AzNat`s as a natural number (`0` past the end). -/
def getN (a : Array AzNat) (i : ℕ) : ℕ := ((a[i]?).getD 0).toNat

/-- `toNat` of a numeral. -/
theorem toNat_ofNat_lit (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : AzNat).toNat = OfNat.ofNat n :=
  map_ofNat toNatRingHom n

theorem getN_modify (a : Array AzNat) (m : ℕ) (v : AzNat) (i : ℕ) :
    getN (a.modify m (· + v)) i = getN a i + if i = m ∧ i < a.size then v.toNat else 0 := by
  unfold getN
  rw [Array.getElem?_modify]
  by_cases hm : m = i
  · subst hm
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    by_cases hs : m < a.size
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hs⟩), Array.getElem?_eq_getElem hs]
      simp [toNat_add]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hs h.2),
        Array.getElem?_eq_none (by omega)]
      simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hm h.1.symm)]
    simp

theorem size_addEvery (d : ℕ) (v : AzNat) (cnt m : ℕ) (a : Array AzNat) :
    (addEvery d v cnt m a).size = a.size := by
  induction cnt generalizing m a with
  | zero => rfl
  | succ cnt ih => rw [addEvery, ih, Array.size_modify]

open Classical in
/-- `addEvery` adds `v` at the indices `j d` with `s ≤ j < s + cnt` inside the array. -/
theorem getN_addEvery {d : ℕ} (hd : 0 < d) (v : AzNat) (cnt s : ℕ) (a : Array AzNat) (i : ℕ) :
    getN (addEvery d v cnt (s * d) a) i =
      getN a i + if i < a.size ∧ ∃ j, s ≤ j ∧ j < s + cnt ∧ i = j * d then v.toNat else 0 := by
  induction cnt generalizing s a with
  | zero =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨_, j, h1, h2, _⟩ => by omega)]
    rfl
  | succ cnt ih =>
    rw [addEvery, show s * d + d = (s + 1) * d by ring, ih, getN_modify, Array.size_modify]
    by_cases hi : i = s * d
    · have hno : ¬∃ j, s + 1 ≤ j ∧ j < s + 1 + cnt ∧ i = j * d := by
        rintro ⟨j, h1, -, h3⟩
        have : j * d = s * d := h3.symm.trans hi
        have := Nat.eq_of_mul_eq_mul_right hd this
        omega
      by_cases hs : i < a.size
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, hs⟩),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hno h.2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hs, s, le_rfl, by omega, hi⟩), add_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hs h.2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hs h.1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hs h.1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hi h.1), add_zero]
      congr 2
      apply propext
      refine and_congr_right fun _ => ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, by omega, by omega, h3⟩,
        fun ⟨j, h1, h2, h3⟩ => ⟨j, ?_, by omega, h3⟩⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · exact absurd (h ▸ h3) hi
      · omega

theorem size_sigmaSieve (k cnt D : ℕ) (a : Array AzNat) :
    (sigmaSieve k cnt D a).size = a.size := by
  induction cnt generalizing D a with
  | zero => rfl
  | succ cnt ih => rw [sigmaSieve, ih, size_addEvery]

/-- The multiples `j d` with `1 ≤ j ≤ (size - 1) / d` are the positive multiples below the
size. -/
theorem exists_mul_iff {d size i : ℕ} (hd : 0 < d) (hi : i < size) :
    (∃ j, 1 ≤ j ∧ j < 1 + (size - 1) / d ∧ i = j * d) ↔ d ∣ i ∧ 0 < i := by
  constructor
  · rintro ⟨j, h1, -, rfl⟩
    exact ⟨dvd_mul_left d j, Nat.mul_pos h1 hd⟩
  · rintro ⟨⟨j, rfl⟩, hpos⟩
    refine ⟨j, Nat.pos_of_ne_zero fun h => by simp [h] at hpos, ?_, mul_comm d j⟩
    have : j ≤ (size - 1) / d := (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; omega)
    omega

/-- `sigmaSieve` adds `∑ d ^ k` over the divisors `d ∈ [D, D + cnt)` of a positive index. -/
theorem getN_sigmaSieve (k cnt : ℕ) {D : ℕ} (hD : 0 < D) (a : Array AzNat) {i : ℕ}
    (hi : i < a.size) :
    getN (sigmaSieve k cnt D a) i =
      getN a i + ∑ d ∈ Finset.Ico D (D + cnt), if d ∣ i ∧ 0 < i then d ^ k else 0 := by
  induction cnt generalizing D a with
  | zero => simp [sigmaSieve]
  | succ cnt ih =>
    have hA := getN_addEvery hD (pow (ofNat D) k) ((a.size - 1) / D) 1 a i
    rw [one_mul] at hA
    rw [sigmaSieve, ih (by omega) _ (by rw [size_addEvery]; exact hi), hA,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : D < D + (cnt + 1)),
      show D + 1 + cnt = D + (cnt + 1) by ring]
    have he := exists_mul_iff (size := a.size) hD hi
    by_cases hc : D ∣ i ∧ 0 < i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, he.2 hc⟩),
        ite_eq_left_of_eq_true _ _ (eq_true hc), toNat_pow, toNat_ofNat]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc (he.1 h.2)),
        ite_eq_right_of_eq_false _ _ (eq_false hc)]
      ring

/-- **The sieve gives `σ_k`**: entry `n < len` of `sigmaTable k len` is `σ_k(n)`. -/
theorem getN_sigmaTable (k len : ℕ) {n : ℕ} (hn : n < len) :
    getN (sigmaTable k len) n = σ k n := by
  rw [sigmaTable, getN_sigmaSieve k _ one_pos _ (by simpa using hn)]
  have h0 : getN (Array.replicate len 0) n = 0 := by
    simp [getN, hn]
  rw [h0, zero_add]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  rw [sigma_apply, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors, hpos, and_true]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨h, hpos.ne'⟩
  · rintro ⟨h, -⟩
    have := Nat.le_of_dvd hpos h
    have := Nat.pos_of_dvd_of_pos h hpos
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem size_sigmaTable (k len : ℕ) : (sigmaTable k len).size = len := by
  simp [sigmaTable, size_sigmaSieve]

/-! ### The series -/

theorem mulKroneckerBitsNat_eq (p q : AzPolynomial AzNat) :
    AzPolynomial.mulKroneckerBitsNat p q = p * q :=
  _root_.toPoly_inj.1 (by rw [AzPolynomial.toPoly_mulKroneckerBitsNat, AzPolynomial.toPoly_mul])

theorem mulKroneckerBitsInt_eq (p q : AzPolynomial AzInt) :
    AzPolynomial.mulKroneckerBitsInt p q = p * q :=
  _root_.toPoly_inj.1 (by rw [AzPolynomial.toPoly_mulKroneckerBitsInt, AzPolynomial.toPoly_mul])

/-- A coefficient of a product of `AzNat` polynomials, from the coefficients up to `n`. -/
theorem toNat_coeff_mul {P Q : AzPolynomial AzNat} {Φ Ψ : PowerSeries ℤ} {n : ℕ}
    (hP : ∀ i ≤ n, ((P.coeff i).toNat : ℤ) = PowerSeries.coeff i Φ)
    (hQ : ∀ i ≤ n, ((Q.coeff i).toNat : ℤ) = PowerSeries.coeff i Ψ) :
    (((P * Q).coeff n).toNat : ℤ) = PowerSeries.coeff n (Φ * Ψ) := by
  rw [AzPolynomial.coeff_mul, PowerSeries.coeff_mul, ← toNatRingHom_apply, map_sum,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_antidiagonal.1 hx
  rw [map_mul, Nat.cast_mul, toNatRingHom_apply, toNatRingHom_apply, hP x.1 (by omega),
    hQ x.2 (by omega)]

/-- The polynomial of `sigmaTable k len` has the coefficients of `S_k` below `len`. -/
theorem coeff_sigmaPoly (k len : ℕ) {i : ℕ} (hi : i < len) :
    (((AzPolynomial.normalize (sigmaTable k len)).coeff i).toNat : ℤ) =
      PowerSeries.coeff i (RamanujanTau.sigmaSeries k) := by
  rw [AzPolynomial.coeff_normalize]
  change ((getN (sigmaTable k len) i : ℕ) : ℤ) = _
  rw [getN_sigmaTable k len hi, RamanujanTau.sigmaSeries, PowerSeries.coeff_mk]

/-- `ramanujanTauCoeffsEisenstein len` holds `τ(n)` at `n < len`. -/
theorem toInt_ramanujanTauCoeffsEisenstein {len n : ℕ} (hn : n < len) :
    (((ramanujanTauCoeffsEisenstein len)[n]?).getD 0).toInt = RamanujanTau.ramanujanTau n := by
  rw [ramanujanTauCoeffsEisenstein, Array.getElem?_eq_getElem (by simpa using hn), Option.getD_some,
    Array.getElem_ofFn]
  dsimp only
  simp only [mulKroneckerBitsNat_eq]
  set S3 := RamanujanTau.sigmaSeries 3
  set S5 := RamanujanTau.sigmaSeries 5
  set p3 := AzPolynomial.normalize (sigmaTable 3 len)
  set p5 := AzPolynomial.normalize (sigmaTable 5 len)
  set q2 := AzPolynomial.truncate (len - 1) (p3 * p3)
  have h3 : ∀ i ≤ n, ((p3.coeff i).toNat : ℤ) = PowerSeries.coeff i S3 :=
    fun i hi => coeff_sigmaPoly 3 len (by omega)
  have h5 : ∀ i ≤ n, ((p5.coeff i).toNat : ℤ) = PowerSeries.coeff i S5 :=
    fun i hi => coeff_sigmaPoly 5 len (by omega)
  have hq2 : ∀ i ≤ n, ((q2.coeff i).toNat : ℤ) = PowerSeries.coeff i (S3 ^ 2) := by
    intro i hi
    rw [AzPolynomial.coeff_truncate, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), pow_two]
    exact toNat_coeff_mul (fun j hj => h3 j (by omega)) (fun j hj => h3 j (by omega))
  have hq3 : (((p3 * q2).coeff n).toNat : ℤ) = PowerSeries.coeff n (S3 ^ 3) := by
    rw [show S3 ^ 3 = S3 * S3 ^ 2 by ring]
    exact toNat_coeff_mul h3 hq2
  have hr2 : (((p5 * p5).coeff n).toNat : ℤ) = PowerSeries.coeff n (S5 ^ 2) := by
    rw [pow_two]
    exact toNat_coeff_mul h5 h5
  have hs3 : ((sigmaTable 3 len)[n]?.getD 0).toNat = σ 3 n := getN_sigmaTable 3 len hn
  have hs5 : ((sigmaTable 5 len)[n]?.getD 0).toNat = σ 5 n := getN_sigmaTable 5 len hn
  have hdvd : (12 : AzNat).toNat ∣
      (5 * (sigmaTable 3 len)[n]?.getD 0 + 7 * (sigmaTable 5 len)[n]?.getD 0).toNat := by
    rw [toNat_add, toNat_mul, toNat_mul, hs3, hs5, toNat_ofNat_lit, toNat_ofNat_lit,
      toNat_ofNat_lit, ← Int.natCast_dvd_natCast]
    push_cast
    exact RamanujanTau.twelve_dvd_sigma n
  have hX : ∀ x : AzNat, x.toAzInt.toInt = x.toNat := fun _ => rfl
  rw [AzInt.toInt_sub, hX, hX, toNat_add, toNat_add, toNat_mul, toNat_mul,
    toNat_divExact _ _ hdvd, toNat_mul,
    toNat_add, toNat_mul, toNat_mul, hs3, hs5, toNat_ofNat_lit, toNat_ofNat_lit, toNat_ofNat_lit,
    toNat_ofNat_lit, toNat_ofNat_lit, toNat_ofNat_lit]
  push_cast
  rw [hq2 n le_rfl, hq3, hr2, RamanujanTau.ramanujanTau_eq_sigma]

/-- Coefficient `n` of `ramanujanTauSeriesEisenstein len` is `τ(n)` for `n < len` and `0`
beyond. -/
theorem coeff_ramanujanTauSeriesEisenstein (len n : ℕ) :
    ((ramanujanTauSeriesEisenstein len).coeff n).toInt =
      if n < len then RamanujanTau.ramanujanTau n else 0 := by
  rw [ramanujanTauSeriesEisenstein, AzPolynomial.coeff_normalize]
  by_cases hn : n < len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hn), toInt_ramanujanTauCoeffsEisenstein hn]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      Array.getElem?_eq_none (by simpa [ramanujanTauCoeffsEisenstein] using hn)]
    exact AzInt.toInt_zero

/-! ### The series by Jacobi's identity -/

/-- The entry `i` of an array of `AzInt`s as an integer (`0` past the end). -/
def getZ (a : Array AzInt) (i : ℕ) : ℤ := ((a[i]?).getD 0).toInt

theorem getZ_modify (a : Array AzInt) (m : ℕ) (v : AzInt) (i : ℕ) :
    getZ (a.modify m (· + v)) i = getZ a i + if i = m ∧ i < a.size then v.toInt else 0 := by
  unfold getZ
  rw [Array.getElem?_modify]
  by_cases hm : m = i
  · subst hm
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    by_cases hs : m < a.size
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hs⟩), Array.getElem?_eq_getElem hs]
      simp [AzInt.toInt_add]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hs h.2),
        Array.getElem?_eq_none (by omega)]
      simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hm h.1.symm)]
    simp

theorem size_jacobiSqRow (t : ℕ) (c : AzInt) (cnt : ℕ) (a : Array AzInt) :
    (jacobiSqRow t c cnt a).size = a.size := by
  induction cnt generalizing a with
  | zero => rfl
  | succ cnt ih => rw [jacobiSqRow, ih, Array.size_modify]

theorem size_jacobiSqLoop (K cnt : ℕ) (a : Array AzInt) :
    (jacobiSqLoop K cnt a).size = a.size := by
  induction cnt generalizing a with
  | zero => rfl
  | succ cnt ih => rw [jacobiSqLoop, ih, size_jacobiSqRow]

theorem getZ_jacobiSqRow (t : ℕ) (c : AzInt) (cnt : ℕ) (a : Array AzInt) {e : ℕ}
    (he : e < a.size) :
    getZ (jacobiSqRow t c cnt a) e = getZ a e + ∑ j ∈ Finset.range cnt,
      if t + triangle j = e then c.toInt * (jacobiCoeff j).toInt else 0 := by
  induction cnt generalizing a with
  | zero => simp [jacobiSqRow]
  | succ cnt ih =>
    rw [jacobiSqRow, ih _ (by rw [Array.size_modify]; exact he), getZ_modify,
      Finset.sum_range_succ]
    by_cases h : t + triangle cnt = e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h.symm, he⟩),
        ite_eq_left_of_eq_true _ _ (eq_true h), AzInt.toInt_mul]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h h'.1.symm),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      ring

theorem getZ_jacobiSqLoop (K cnt : ℕ) (a : Array AzInt) {e : ℕ} (he : e < a.size) :
    getZ (jacobiSqLoop K cnt a) e = getZ a e + ∑ i ∈ Finset.range cnt, ∑ j ∈ Finset.range K,
      if triangle i + triangle j = e then (jacobiCoeff i).toInt * (jacobiCoeff j).toInt
      else 0 := by
  induction cnt generalizing a with
  | zero => simp [jacobiSqLoop]
  | succ cnt ih =>
    rw [jacobiSqLoop, ih _ (by rw [size_jacobiSqRow]; exact he), getZ_jacobiSqRow _ _ _ _ he,
      Finset.sum_range_succ]
    ring

theorem triangle_eq (k : ℕ) : triangle k = (k + 1).choose 2 := by
  rw [triangle, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem toInt_jacobiCoeff (k : ℕ) : (jacobiCoeff k).toInt = (-1) ^ k * (2 * k + 1) := by
  unfold jacobiCoeff
  rcases Nat.even_or_odd k with h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.even_iff.1 h)), h.neg_one_pow,
      AzInt.toInt_natCast]
    push_cast
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [Nat.odd_iff.1 h]; decide)),
      h.neg_one_pow, AzInt.toInt_neg, AzInt.toInt_natCast]
    push_cast
    ring

/-- Jacobi's series as a sum of monomials. -/
theorem jacobiSum_eq (K : ℕ) : RamanujanTau.jacobiSum K = ∑ k ∈ Finset.range K,
    Polynomial.C ((jacobiCoeff k).toInt) * Polynomial.X ^ triangle k := by
  rw [RamanujanTau.jacobiSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toInt_jacobiCoeff, triangle_eq]
  simp

theorem coeff_jacobiSum_sq (K e : ℕ) : (RamanujanTau.jacobiSum K ^ 2).coeff e =
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
      if triangle i + triangle j = e then (jacobiCoeff i).toInt * (jacobiCoeff j).toInt
      else 0 := by
  rw [pow_two, jacobiSum_eq, Finset.sum_mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Polynomial.C ((jacobiCoeff i).toInt) * Polynomial.X ^ triangle i *
      (Polynomial.C ((jacobiCoeff j).toInt) * Polynomial.X ^ triangle j) =
      Polynomial.C ((jacobiCoeff i).toInt * (jacobiCoeff j).toInt) *
        Polynomial.X ^ (triangle i + triangle j) by
    rw [Polynomial.C_mul, pow_add]; ring, Polynomial.coeff_C_mul_X_pow]
  by_cases h : triangle i + triangle j = e
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h.symm), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h h'.symm),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The direct square**: `jacobiSquare L K` holds the coefficients of `J_K ^ 2` below `L`. -/
theorem getZ_jacobiSquare {L K e : ℕ} (he : e < L) :
    getZ (jacobiSquare L K) e = (RamanujanTau.jacobiSum K ^ 2).coeff e := by
  rw [jacobiSquare, getZ_jacobiSqLoop _ _ _ (by simpa using he), coeff_jacobiSum_sq]
  simp [getZ, he]

/-- A coefficient of a product of `AzInt` polynomials, from the coefficients up to `n`. -/
theorem toInt_coeff_mul {P Q : AzPolynomial AzInt} {Φ Ψ : Polynomial ℤ} {n : ℕ}
    (hP : ∀ i ≤ n, (P.coeff i).toInt = Φ.coeff i) (hQ : ∀ i ≤ n, (Q.coeff i).toInt = Ψ.coeff i) :
    ((P * Q).coeff n).toInt = (Φ * Ψ).coeff n := by
  rw [AzPolynomial.coeff_mul, Polynomial.coeff_mul, ← AzInt.toIntRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_antidiagonal.1 hx
  rw [map_mul, AzInt.toIntRingHom_apply, AzInt.toIntRingHom_apply, hP x.1 (by omega),
    hQ x.2 (by omega)]

theorem le_choose_sqrt (L : ℕ) : L ≤ (Nat.sqrt (2 * L) + 1 + 1).choose 2 := by
  have h1 := Nat.lt_succ_sqrt' (2 * L)
  have h2 := RamanujanTau.two_mul_choose_two_add (Nat.sqrt (2 * L) + 1 + 1)
  nlinarith

/-- **`ramanujanTauCoeffs len` holds `τ(n)` at `n < len`.** -/
theorem toInt_ramanujanTauCoeffs {len n : ℕ} (hn : n < len) :
    (((ramanujanTauCoeffs len)[n]?).getD 0).toInt = RamanujanTau.ramanujanTau n := by
  rw [ramanujanTauCoeffs, Array.getElem?_eq_getElem (by simpa using hn), Option.getD_some,
    Array.getElem_ofFn]
  dsimp only
  simp only [mulKroneckerBitsInt_eq]
  rcases n with _ | m
  · simp [RamanujanTau.ramanujanTau_zero]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero m)), Nat.add_sub_cancel]
  set L := len - 1
  set K := Nat.sqrt (2 * L) + 1
  set J := RamanujanTau.jacobiSum K
  set p2 := AzPolynomial.normalize (jacobiSquare L K)
  have hm : m < L := by omega
  have hK : L ≤ (K + 1).choose 2 := le_choose_sqrt L
  have h2 : ∀ i ≤ m, (p2.coeff i).toInt = (J ^ 2).coeff i := fun i hi => by
    rw [AzPolynomial.coeff_normalize]
    exact getZ_jacobiSquare (by omega)
  have h4 : ∀ i ≤ m, ((AzPolynomial.truncate (L - 1) (p2 * p2)).coeff i).toInt =
      (J ^ 4).coeff i := fun i hi => by
    rw [AzPolynomial.coeff_truncate, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      show J ^ 4 = J ^ 2 * J ^ 2 by ring]
    exact toInt_coeff_mul (fun j hj => h2 j (by omega)) (fun j hj => h2 j (by omega))
  rw [toInt_coeff_mul h4 h4, show J ^ 4 * J ^ 4 = J ^ 8 by ring,
    RamanujanTau.coeff_jacobiSum_pow (by omega)]

/-- **The series**: coefficient `n` of `ramanujanTauSeries len` is `τ(n)` for `n < len` and `0`
beyond. -/
theorem coeff_ramanujanTauSeries (len n : ℕ) :
    ((ramanujanTauSeries len).coeff n).toInt =
      if n < len then RamanujanTau.ramanujanTau n else 0 := by
  rw [ramanujanTauSeries, AzPolynomial.coeff_normalize]
  by_cases hn : n < len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hn), toInt_ramanujanTauCoeffs hn]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      Array.getElem?_eq_none (by simpa [ramanujanTauCoeffs] using hn)]
    exact AzInt.toInt_zero

/-! ### Prime powers and factorizations -/

/-- The recurrence, from `(τ(p ^ j), τ(p ^ (j + 1)))`, reaches `τ(p ^ (j + i))`. -/
theorem toInt_tauPrimePowLoop {p : ℕ} (hp : p.Prime) {t c : AzInt}
    (ht : t.toInt = RamanujanTau.ramanujanTau p) (hc : c.toInt = (p : ℤ) ^ 11) (i : ℕ) :
    ∀ (j : ℕ) (u u' : AzInt), u.toInt = RamanujanTau.ramanujanTau (p ^ j) →
      u'.toInt = RamanujanTau.ramanujanTau (p ^ (j + 1)) →
      (tauPrimePowLoop t c i u u').toInt = RamanujanTau.ramanujanTau (p ^ (j + i)) := by
  have : Fact p.Prime := ⟨hp⟩
  induction i with
  | zero => intro j u u' hu _; simpa [tauPrimePowLoop] using hu
  | succ i ih =>
    intro j u u' hu hu'
    rw [tauPrimePowLoop, ih (j + 1) u' _ hu' ?_, show j + 1 + i = j + (i + 1) by ring]
    rw [AzInt.toInt_sub, AzInt.toInt_mul, AzInt.toInt_mul, ht, hc, hu, hu',
      RamanujanTau.ramanujanTau_prime_pow_succ_succ]

/-- **`ramanujanTauPrimePow p t e` is `τ(p ^ e)`** when `t = τ(p)`, for a prime `p`. -/
theorem toInt_ramanujanTauPrimePow {p : AzNat} (hp : p.toNat.Prime) {t : AzInt}
    (ht : t.toInt = RamanujanTau.ramanujanTau p.toNat) (e : ℕ) :
    (ramanujanTauPrimePow p t e).toInt = RamanujanTau.ramanujanTau (p.toNat ^ e) := by
  rw [ramanujanTauPrimePow]
  have h := toInt_tauPrimePowLoop hp ht (c := (pow p 11).toAzInt)
    (by change (((pow p 11).toNat : ℕ) : ℤ) = _; rw [toNat_pow]; push_cast; rfl) e 0 1 t
    (by simp [RamanujanTau.ramanujanTau_one]) (by simpa using ht)
  simpa using h

/-- The running maximum bounds every entry. -/
theorem le_foldl_max_toNat (L : List (AzNat × ℕ)) (m : ℕ) :
    m ≤ L.foldl (fun m pe => max m pe.1.toNat) m ∧
      ∀ pe ∈ L, pe.1.toNat ≤ L.foldl (fun m pe => max m pe.1.toNat) m := by
  induction L generalizing m with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih (max m a.1.toNat)
    refine ⟨_root_.le_trans (le_max_left _ _) h1, fun pe hpe => ?_⟩
    rcases List.mem_cons.1 hpe with rfl | hpe
    · exact _root_.le_trans (le_max_right _ _) h1
    · exact h2 pe hpe

/-- The fold of `ramanujanTauOfFactor` as a product over the list. -/
theorem toInt_tauFold (L : List (AzNat × ℕ)) (s : Array AzInt) (acc : AzInt) :
    (L.foldl (fun acc pe => acc * ramanujanTauPrimePow pe.1 ((s[pe.1.toNat]?).getD 0) pe.2)
      acc).toInt =
      acc.toInt * (L.map fun pe =>
        (ramanujanTauPrimePow pe.1 ((s[pe.1.toNat]?).getD 0) pe.2).toInt).prod := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih, AzInt.toInt_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- The product of the `τ(p ^ e)`, for distinct primes below `len`. -/
theorem prod_tauPrimePow (L : List (AzNat × ℕ)) (len : ℕ)
    (hp : ∀ pe ∈ L, pe.1.toNat.Prime) (hnd : (L.map (·.1.toNat)).Nodup)
    (hlt : ∀ pe ∈ L, pe.1.toNat < len) :
    (L.map fun pe => (ramanujanTauPrimePow pe.1
      (((ramanujanTauCoeffs len)[pe.1.toNat]?).getD 0) pe.2).toInt).prod =
      RamanujanTau.ramanujanTau (L.map fun pe => pe.1.toNat ^ pe.2).prod := by
  induction L with
  | nil => simp [RamanujanTau.ramanujanTau_one]
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hp a List.mem_cons_self
    have hpL : ∀ pe ∈ L, pe.1.toNat.Prime := fun pe h => hp pe (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      RamanujanTau.ramanujanTau_mul (coprime_pow_prod_of_notMem ha hpL hnd.1),
      toInt_ramanujanTauPrimePow ha (toInt_ramanujanTauCoeffs (hlt a List.mem_cons_self)),
      ih hpL hnd.2 fun pe h => hlt pe (List.mem_cons_of_mem _ h)]

/-- **`ramanujanTauOfFactor f` is `τ` of the product**, for distinct primes. -/
theorem toInt_ramanujanTauOfFactor (f : List (AzNat × ℕ))
    (hp : ∀ pe ∈ f, pe.1.toNat.Prime) (hnd : (f.map (·.1.toNat)).Nodup) :
    (ramanujanTauOfFactor f).toInt =
      RamanujanTau.ramanujanTau (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  rw [ramanujanTauOfFactor, toInt_tauFold, AzInt.toInt_one, one_mul]
  exact prod_tauPrimePow f _ hp hnd fun pe h =>
    Nat.lt_succ_of_le ((le_foldl_max_toNat f 0).2 pe h)

/-- `ramanujanTauOfFactor (factor n)` is `τ(n)` for `n ≠ 0`. -/
theorem toInt_ramanujanTauOfFactor_factor {n : AzNat} (hn : n.toNat ≠ 0) :
    (ramanujanTauOfFactor (factor n)).toInt = RamanujanTau.ramanujanTau n.toNat := by
  rw [toInt_ramanujanTauOfFactor _ (fun _ h => factor_prime h) (factor_nodup n),
    factor_prod hn]

/-- **`ramanujanTau n` is `τ(n)`.** -/
theorem toInt_ramanujanTau (n : AzNat) :
    (ramanujanTau n).toInt = RamanujanTau.ramanujanTau n.toNat := by
  unfold ramanujanTau
  by_cases h0 : n.size = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    rw [← size_toNat, Nat.size_eq_zero] at h0
    rw [h0, RamanujanTau.ramanujanTau_zero]
    exact AzInt.toInt_zero
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  exact toInt_ramanujanTauOfFactor_factor (fun h => h0 (by rw [← size_toNat, h]; rfl))

/-- **`ramanujanTau n` is the `n`th q-expansion coefficient of `Δ = q ∏ (1 - q ^ k) ^ 24`.** -/
theorem ramanujanTau_eq_qExpansion (n : AzNat) :
    ((ramanujanTau n).toInt : ℂ) =
      (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n.toNat := by
  rw [toInt_ramanujanTau, RamanujanTau.ramanujanTau_eq_coeff]

end Azurite.AzNat
