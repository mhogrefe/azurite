/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  BPR Algorithm 8.16 (Dodgson-Jordan-Bareiss): fraction-free determinant.

  At each step `k` of the elimination, an entry `b_{i, j}^{(k+1)}` is computed
  from level-`k` entries via the Sylvester-style recurrence

    b_{i,j}^{(k+1)} := (b_{k+1,k+1}^{(k)} · b_{i,j}^{(k)}
                       - b_{i,k+1}^{(k)} · b_{k+1,j}^{(k)}) /ₑ b_{k,k}^{(k-1)}   (8.9)

  with the convention `b_{0,0}^{(-1)} := 1`. After `n - 1` steps the
  bottom-right entry holds `b_{n,n}^{(n-1)}`, and the determinant is
  `(-1)^s · b_{n,n}^{(n-1)}` where `s` is the number of column swaps
  (equation (8.10)).

  **Fraction-free over a domain.** By BPR Proposition 8.20, the divisions
  performed in (8.9) are always exact when the entries of `M` lie in a
  domain `D`: each intermediate `b_{i,j}^{(k)}` is a determinant of a
  submatrix of `M` and so belongs to `D`. The implementation requires
  `[ExactDiv D]` (`Azurite/Algorithm/ExactDiv.lean`), which is satisfied by
  any field via the default instance and by integral domains for which a
  computable exact division has been provided (e.g., `AzInt`).
-/
module

public import Azurite.AzMatrix.Bareiss
public import Azurite.AzMatrix.Det
public import Azurite.AzMatrix.RowEchelon
public import Azurite.Algorithm.ExactDiv
public import Azurite.AzInt.ExactDiv
public import Azurite.AzInt.Instances
public import Azurite.AzInt.Conversion
public import Azurite.AzInt.ParsableElement
public import Azurite.AzInt.ToString
public import Azurite.AzPolynomial.ExactDiv
public import Azurite.AzPolynomial.Equiv.ExactDiv
public import Azurite.AzPolynomial.Monomial
public import Azurite.AzPolynomial.Equiv.Algebra
public import Azurite.AzPolynomial.ParsableElement
public import Azurite.AzMvPolynomial.ExactDivCommRing
public import Azurite.AzMvPolynomial.Equiv.ExactDivCR
public import Azurite.AzMvPolynomial.Equiv.Algebra
public import Azurite.AzMvPolynomial.ParsableElement
public import Azurite.AzMvPolynomial.ParsableCoeff.AzInt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Azurite.AzRat.Instances
public import Azurite.AzRat.ParsableElement
public import Azurite.AzRat.Conversion

@[expose] public section

namespace Azurite

variable {D : Type _} {n : Nat}

/-! ### One step of Bareiss elimination (BPR equation 8.9) -/

/-- One Bareiss elimination step using (8.9). For row `i > k` and column
    `j > k`:

      `M'[i][j] := (M[k][k] · M[i][j] − M[i][k] · M[k][j]) /ₑ b_prev`,

    where `/ₑ` is exact division. Column `k` below the pivot is zeroed;
    rows `≤ k` and columns `< k` (which the algorithm's loop invariant
    keeps at zero below the diagonal) are unchanged. -/
def AzMatrix.bareissEliminate [CommRing D] [ExactDiv D]
    (M : AzMatrix D n n) (k : Fin n) (b_prev : D) : AzMatrix D n n :=
  AzMatrix.ofFn fun i j =>
    if i.val ≤ k.val then M.get i j
    else if j.val < k.val then M.get i j
    else if j = k then 0
    else ExactDiv.exactDiv
      (M.get k k * M.get i j - M.get i k * M.get k j) b_prev

/-! ### Recursive algorithm -/

/-- Recursive helper for `bareissDet`. At step `start`, look for a column
    pivot in row `start`; on `none` return `0` (early-abort, signaling
    `det = 0`); on a non-pivot index, swap columns (incrementing `s`); then
    apply one `bareissEliminate` step using `b_prev = b_{start, start}^{(start - 1)}`
    as the divisor, and recurse with the new divisor `M[start][start]`. -/
def AzMatrix.bareissAux [CommRing D] [DecidableEq D] [ExactDiv D]
    (M : AzMatrix D n n) (start : Nat) (s : Nat) (b_prev : D) : D :=
  if h : start + 1 < n then
    let kp : Fin n := ⟨start, by omega⟩
    match M.findPivot kp with
    | none => 0
    | some j =>
      if j = kp then
        AzMatrix.bareissAux (M.bareissEliminate kp b_prev) (start + 1) s
          (M.get kp kp)
      else
        let M' := M.swapCols kp j
        AzMatrix.bareissAux (M'.bareissEliminate kp b_prev) (start + 1) (s + 1)
          (M'.get kp kp)
  else
    if hn : 0 < n then
      (-1 : D) ^ s * M.get ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
    else
      1
termination_by n - start

/-- **BPR Algorithm 8.16 (Dodgson-Jordan-Bareiss).** Determinant of `M`
    computed by the fraction-free Bareiss recurrence (8.9), with output
    formula (8.10):

      `det(M) = (-1)^s · b_{n, n}^{(n - 1)}`.

    Requires `[ExactDiv D]` because each step's division is guaranteed
    exact by BPR Proposition 8.20 — so the algorithm stays in the entry
    ring `D` without needing fractions. -/
def AzMatrix.bareissDet [CommRing D] [DecidableEq D] [ExactDiv D]
    (M : AzMatrix D n n) : D :=
  AzMatrix.bareissAux M 0 0 1

end Azurite
