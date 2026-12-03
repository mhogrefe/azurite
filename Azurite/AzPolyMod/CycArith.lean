/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  **Dedicated arithmetic in the cyclotomic ring `CycT n p k`** — Phase D of
  `docs/aprcl_implementation_plan.md`.

  The generic `AzPolyMod` multiplication reduces the product polynomial modulo
  `Φ_{p^k}` by polynomial division, which for a modulus with coefficients in
  `{0, 1}` wastes more than half of the time in coefficient multiplications.
  Here the reduction is additive (`reduceCyc`): with `m = (p−1)p^(k−1)` and
  `P = p^(k−1)`, a monomial `x^j` reduces via `x^(p^k) = 1` to `x^l`, `l = j mod
  p^k`, and for `l ≥ m` via `Σ_{i<p} x^(iP) = 0` to `−Σ_{i<p−1} x^((l mod P) + iP)`.
  So the coefficient of `x^i` (`i < m`) in the reduction is
  `Σ_{j ≡ i} c_j − Σ_{j : m ≤ j mod p^k, j ≡ i (mod P)} c_j` — additions only.
  `cycMul` is the polynomial product over unreduced `AzNat` coefficients followed
  by `reduceCycNat`: the same additive reduction in one pass over the unreduced
  coefficients, then one reduction modulo `n` per output coefficient (`m` of
  them, the negative sums entering as `n·2^t − neg`, by the divisor data of `n`
  computed once per product, `AzNat.DivPrecomputed`) instead of one per
  coefficient product; the wrapper type `CycF` carries `cycMul`
  as its multiplication and squaring so that the fixed-window exponentiation
  (`cycPow`, `windowPowAzNat`) uses it.  Correctness
  (`cycMul_eq`, `cycPow_eq`) is in `Azurite/AzPolyMod/Equiv/CycArith.lean`.
-/
module

public import Azurite.AzPolyMod.Cyclotomic
public import Azurite.Algorithm.SlidingWindowPowAzNat
public import Azurite.Algorithm.WindowPowAzNat
public import Azurite.AzPolynomial.Equiv.Mul
public import Azurite.AzPolyMod.Equiv.Cyclotomic
public import Azurite.AzNat.Equiv.DivPrecomputed

@[expose] public section

namespace Azurite

namespace AzPolyMod

open _root_.Azurite.AzPolynomial

variable (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)]

/-- **Additive reduction modulo `Φ_{p^k}`** of a polynomial given by its coefficients. -/
def reduceCyc (c : AzPolynomial (AzZMod n)) : CycT n p k :=
  let m := (p - 1) * p ^ (k - 1)
  let P := p ^ (k - 1)
  let N := c.coeffs.size
  ofCoeffFn m fun i =>
    (∑ j ∈ (Finset.range N).filter (fun j => j % p ^ k = i), c.coeff j)
      - ∑ j ∈ (Finset.range N).filter (fun j => m ≤ j % p ^ k ∧ j % p ^ k % P = i % P), c.coeff j

/-- Each coefficient reduced modulo `n` (once). -/
def reduceCoeffs (P : AzPolynomial AzNat) : AzPolynomial (AzZMod n) :=
  AzPolynomial.normalize (Array.ofFn fun i : Fin P.coeffs.size => AzZMod.ofAzNat n (P.coeff i))

/-- **One pass of additions into buckets**: `f j` is added to entry `key j` of `acc` for each
`j < N` with `keep j` (an entry out of bounds is left alone). -/
def foldAdd (f : ℕ → AzNat) (keep : ℕ → Bool) (key : ℕ → ℕ) (N : ℕ) (acc : Array AzNat) :
    Array AzNat :=
  (List.range N).foldl (fun acc j => if keep j then acc.modify (key j) (· + f j) else acc) acc

/-- Reduction modulo `n` by the precomputed divisor data `c` of `n`. -/
def redPre (c : AzNat.DivPrecomputed) (hc : c = AzNat.DivPrecomputed.make n) (x : AzNat) :
    AzZMod n :=
  ⟨c.mod x, by
    rw [hc, AzNat.DivPrecomputed.toNat_mod]
    exact Nat.mod_lt _ (by have := (Fact.out : 1 < n.toNat); omega)⟩

/-- **`n·2^t − neg` for the least `t` from the bit lengths with `n·2^t ≥ neg`**
(`t = size neg + 1 − size n`): a multiple of `n` minus `neg`, so that `pos + negOffset n neg`
is `pos − neg` modulo `n`, and only one or two bits longer than `neg`. -/
def negOffset (neg : AzNat) : AzNat :=
  (n <<< (neg.size + 1 - n.size)) - neg

/-- The class of `Σ (pos_i + off_(i mod P)) x^i` (`i < m`), each coefficient reduced once. -/
def cycFinish (c : AzNat.DivPrecomputed) (hc : c = AzNat.DivPrecomputed.make n) (m P : ℕ)
    (pos off : Array AzNat) : CycT n p k :=
  ofCoeffFn m fun i => redPre n c hc (pos.getD i 0 + off.getD (i % P) 0)

/-- `reduceCycNat` with `p^k`, `m` and `P` and the divisor data of `n` passed in. -/
def reduceCycNatWith (c : AzNat.DivPrecomputed) (hc : c = AzNat.DivPrecomputed.make n)
    (pk m P : ℕ) (Pol : AzPolynomial AzNat) : CycT n p k :=
  cycFinish n p k c hc m P
    (foldAdd Pol.coeff (fun j => decide (j % pk < m)) (fun j => j % pk) Pol.coeffs.size
      (Array.replicate m 0))
    ((foldAdd Pol.coeff (fun j => decide (m ≤ j % pk)) (fun j => j % pk % P) Pol.coeffs.size
      (Array.replicate P 0)).map (negOffset n))

/-- **Additive reduction modulo `Φ_{p^k}` before the reduction modulo `n`**: one pass over the
product coefficients adds `c_j` (`l = j mod p^k`) to the positive sum of `x^l` when `l < m` and
to the negative sum of the class `l mod P` otherwise, all over `AzNat`; each negative sum is
turned into the offset `n·2^t − neg` (`negOffset`), and each output coefficient `pos + offset` is
reduced modulo `n` once (by `AzNat.DivPrecomputed`): `m` reductions instead of the `2m − 1`
product coefficients.  Equal to `reduceCyc n p k (reduceCoeffs n Pol)` (`reduceCycNat_eq`). -/
def reduceCycNat (Pol : AzPolynomial AzNat) : CycT n p k :=
  reduceCycNatWith n p k (AzNat.DivPrecomputed.make n) rfl (p ^ k) ((p - 1) * p ^ (k - 1))
    (p ^ (k - 1)) Pol

/-- The coefficients lifted to `AzNat` (their canonical residues), for the lazy product. -/
def liftNat (a : CycT n p k) : AzPolynomial AzNat :=
  AzPolynomial.normalize (Array.ofFn fun i : Fin a.val.coeffs.size => (a.val.coeff i).val)

/-- **Multiplication with lazy coefficient reduction and additive `Φ`-reduction**: the
polynomial product is taken over unreduced `AzNat` coefficients, `Φ` is reduced additively
over `AzNat`, and the `m` output coefficients are reduced modulo `n` once each
(`reduceCycNat`). -/
def cycMul (a b : CycT n p k) : CycT n p k :=
  reduceCycNat n p k (liftNat n p k a * liftNat n p k b)

/-- The coefficient of `x^d` in the square of `Σ c_i x^i`: `2·Σ_{i<j, i+j=d} c_i c_j` plus
`c_{d/2}²` for even `d` (the `AzNat` fast squaring). -/
def coeffSq (c : ℕ → AzNat) (d : ℕ) : AzNat :=
  let t := ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.1 < x.2), c x.1 * c x.2
  t + t + (if d % 2 = 0 then Azurite.Square.square (c (d / 2)) else 0)

/-- `s + Σ_{x < cnt} c (i + x) · c (d − (i + x))`, accumulated in a loop. -/
def sqLoop (c : ℕ → AzNat) (d : ℕ) : ℕ → ℕ → AzNat → AzNat
  | _, 0, s => s
  | i, cnt + 1, s => sqLoop c d (i + 1) cnt (s + c i * c (d - i))

/-- **`coeffSq` without `Finset` sums**, for `c` vanishing from `N` on: the products `c_i c_{d−i}`
with `i < d − i` and `d − i < N` (`d + 1 − N ≤ i < (d + 1)/2`) in a loop (`coeffSqFast_eq`). -/
def coeffSqFast (c : ℕ → AzNat) (N d : ℕ) : AzNat :=
  let lo := d + 1 - N
  let t := sqLoop c d lo ((d + 1) / 2 - lo) 0
  t + t + (if d % 2 = 0 then Azurite.Square.square (c (d / 2)) else 0)

/-- **Symmetric squaring** of an `AzNat` polynomial: `m(m+1)/2` coefficient products. -/
def squareNat (P : AzPolynomial AzNat) : AzPolynomial AzNat :=
  AzPolynomial.normalize
    (Array.ofFn fun d : Fin (2 * P.coeffs.size - 1) => coeffSqFast P.coeff P.coeffs.size d)

theorem sqLoop_eq (c : ℕ → AzNat) (d : ℕ) (cnt : ℕ) : ∀ i s,
    sqLoop c d i cnt s = s + ∑ x ∈ Finset.range cnt, c (i + x) * c (d - (i + x)) := by
  induction cnt with
  | zero => intro i s; simp [sqLoop]
  | succ cnt ih =>
    intro i s
    rw [sqLoop, ih, Finset.sum_range_succ', add_assoc, add_comm (∑ x ∈ _, _)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- **The loop is the `Finset` definition** when `c` vanishes from `N` on. -/
theorem coeffSqFast_eq (c : ℕ → AzNat) (N d : ℕ) (hc : ∀ i, N ≤ i → c i = 0) :
    coeffSqFast c N d = coeffSq c d := by
  have ht : sqLoop c d (d + 1 - N) ((d + 1) / 2 - (d + 1 - N)) 0
      = ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.1 < x.2), c x.1 * c x.2 := by
    rw [sqLoop_eq, zero_add, Finset.sum_filter,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_filter]
    have hf : (Finset.range (d + 1)).filter (fun k => k < d - k) = Finset.range ((d + 1) / 2) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf, ← Finset.sum_Ico_eq_sum_range (fun k => c k * c (d - k))]
    by_cases hle : d + 1 - N ≤ (d + 1) / 2
    · rw [← Finset.sum_range_add_sum_Ico _ hle,
        Finset.sum_eq_zero (s := Finset.range (d + 1 - N)) ?_, zero_add]
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hc (d - k) (by omega), mul_zero]
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, eq_comm]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hc (d - k) (by omega), mul_zero]
  simp only [coeffSqFast, coeffSq, ht]

open Finset in
/-- The symmetric-square identity on the antidiagonal: for `f` symmetric,
`Σ_{i+j=d} f i j = 2·Σ_{i<j} f i j + [d even]·f (d/2) (d/2)`. -/
theorem sum_antidiagonal_symm {M : Type _} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (hf : ∀ i j, f i j = f j i) (d : ℕ) :
    ∑ x ∈ antidiagonal d, f x.1 x.2
      = (∑ x ∈ (antidiagonal d).filter (fun x => x.1 < x.2), f x.1 x.2)
        + (∑ x ∈ (antidiagonal d).filter (fun x => x.1 < x.2), f x.1 x.2)
        + (if d % 2 = 0 then f (d / 2) (d / 2) else 0) := by
  have hB : ∑ x ∈ (antidiagonal d).filter (fun x => ¬ x.1 < x.2), f x.1 x.2
      = (∑ x ∈ (antidiagonal d).filter (fun x => x.1 < x.2), f x.1 x.2)
        + (if d % 2 = 0 then f (d / 2) (d / 2) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((antidiagonal d).filter (fun x => ¬ x.1 < x.2))
      (fun x => x.2 < x.1), Finset.filter_filter, Finset.filter_filter]
    congr 1
    · -- the `i > j` part is the swap of the `i < j` part
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hx ⊢
        omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hx ⊢
        omega
      · intro x _; rfl
      · intro x _; rfl
      · intro x _
        exact hf _ _
    · -- the diagonal
      by_cases hd : d % 2 = 0
      · rw [ite_eq_left hd]
        rw [Finset.sum_eq_single (d / 2, d / 2)]
        · intro x hx hne
          exfalso
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
          apply hne
          ext <;> simp only <;> omega
        · intro h
          exfalso
          apply h
          simp only [Finset.mem_filter, Finset.mem_antidiagonal]
          omega
      · rw [ite_eq_right hd]
        apply Finset.sum_eq_zero
        intro x hx
        exfalso
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        omega
  rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal d) (fun x => x.1 < x.2), hB, add_assoc]

/-- **The symmetric square is the product** (as `AzNat` polynomials). -/
theorem squareNat_eq_mul (P : AzPolynomial AzNat) : squareNat P = P * P := by
  rw [← toPoly_inj, toPoly_mul, squareNat,
    toPoly_normalize_ofFn _ (coeffSqFast P.coeff P.coeffs.size)]
  ext d
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
  simp only [Polynomial.coeff_C_mul_X_pow, coeff_toPoly_eq]
  rw [Finset.sum_ite_eq]
  have hvan : ∀ x ∈ Finset.antidiagonal d, 2 * P.coeffs.size - 1 ≤ d → P.coeff x.1 * P.coeff x.2 = 0 := by
    intro x hx hd
    rw [Finset.mem_antidiagonal] at hx
    rcases Nat.lt_or_ge x.1 P.coeffs.size with h1 | h1
    · rw [coeff_eq_zero_of_size_le P (by omega : P.coeffs.size ≤ x.2), mul_zero]
    · rw [coeff_eq_zero_of_size_le P h1, zero_mul]
  split_ifs with hd
  · rw [coeffSqFast_eq _ _ _ fun i h => coeff_eq_zero_of_size_le P h, coeffSq,
      sum_antidiagonal_symm (fun i j => P.coeff i * P.coeff j) (fun i j => mul_comm _ _)]
    simp only [Azurite.Square.square_eq]
  · rw [Finset.mem_range, not_lt] at hd
    exact (Finset.sum_eq_zero fun x hx => hvan x hx hd).symm

/-- **Squaring with lazy reduction and additive `Φ`-reduction.** -/
def cycSquare (a : CycT n p k) : CycT n p k :=
  reduceCycNat n p k (squareNat (liftNat n p k a))

/-- **The wrapper type** whose ring operations are the dedicated ones. -/
def CycF (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] := CycT n p k

/-- Into the wrapper. -/
def toF (a : CycT n p k) : CycF n p k := a

/-- Out of the wrapper. -/
def ofF (a : CycF n p k) : CycT n p k := a

instance : Mul (CycF n p k) := ⟨fun a b => cycMul n p k (ofF n p k a) (ofF n p k b)⟩
instance : One (CycF n p k) := ⟨toF n p k 1⟩
instance : Pow (CycF n p k) ℕ := ⟨fun a e => toF n p k (ofF n p k a ^ e)⟩
instance : Azurite.Square (CycF n p k) where
  square a := toF n p k (cycSquare n p k (ofF n p k a))
  square_eq a := by
    show cycSquare n p k (ofF n p k a) = cycMul n p k (ofF n p k a) (ofF n p k a)
    rw [cycSquare, cycMul, squareNat_eq_mul]

/-- **The `u`-th power in `CycT` with the dedicated multiplication** (sliding window,
`AzNat` exponent). -/
def cycPow (a : CycT n p k) (u : AzNat) : CycT n p k :=
  ofF n p k (Azurite.windowPowAzNat (toF n p k a) u)

end AzPolyMod

end Azurite
