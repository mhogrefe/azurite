/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Rank of a square matrix via the fraction-free Dodgson-Jordan-Bareiss
  recurrence (BPR Exercise 8.1, Bareiss variant).

  Structurally parallel to `AzMatrix.gaussRank` but uses `bareissEliminate`
  for the row-reduction step, keeping intermediate quotients inside the
  ring `D`. Requires `[Azurite.ExactDiv D]` (bundled with lawfulness) to
  perform the exact divisions of BPR equation (8.9).
-/
module

public import Azurite.AzMatrix.BareissDet
public import Azurite.AzMatrix.RowEchelon
public import Azurite.Algorithm.ExactDiv
public import Azurite.AzInt.ExactDiv
public import Azurite.AzInt.Instances
public import Azurite.AzInt.Conversion
public import Azurite.AzInt.ParsableElement
public import Azurite.AzPolynomial.ExactDiv
public import Azurite.AzPolynomial.Equiv.ExactDiv
public import Azurite.AzPolynomial.Equiv.Algebra
public import Azurite.AzPolynomial.ParsableElement
public import Azurite.AzMvPolynomial.ExactDivCommRing
public import Azurite.AzMvPolynomial.Equiv.ExactDivCR
public import Azurite.AzMvPolynomial.Equiv.Algebra
public import Azurite.AzMvPolynomial.ParsableElement
public import Azurite.AzMvPolynomial.ParsableCoeff.AzInt

@[expose] public section

namespace Azurite

variable {D : Type _} {n : Nat}

/-! ### Recursive helper -/

/-- At step `start` with previous-level divisor `b_prev`, count one more
    pivot if a nonzero entry exists in the lower-right `(n - start) × (n -
    start)` submatrix; otherwise stop and return `start` as the rank. -/
def AzMatrix.bareissRankAux [CommRing D] [DecidableEq D] [Azurite.ExactDiv D]
    (M : AzMatrix D n n) (start : Nat) (b_prev : D) : Nat :=
  if h : start + 1 < n then
    let kp : Fin n := ⟨start, by omega⟩
    match M.findFirstNonzero start start with
    | none => start
    | some (i, j) =>
      let M_row := if i = kp then M else M.swapRows kp i
      let M_swapped := if j = kp then M_row else M_row.swapCols kp j
      AzMatrix.bareissRankAux
        (M_swapped.bareissEliminate kp b_prev) (start + 1) (M_swapped.get kp kp)
  else
    if hn : 0 < n then
      let kp : Fin n := ⟨n - 1, by omega⟩
      match M.findFirstNonzero (n - 1) (n - 1) with
      | none => n - 1
      | some _ => n
    else
      0
termination_by n - start

/-- **BPR Exercise 8.1 (Bareiss variant).** The rank of a square matrix
    `M` computed by the fraction-free Dodgson-Jordan-Bareiss recurrence
    with full pivoting (row + column swaps). Keeps all intermediate
    quotients inside `D` — no fraction-field detour. -/
def AzMatrix.bareissRank [CommRing D] [DecidableEq D] [Azurite.ExactDiv D]
    (M : AzMatrix D n n) : Nat :=
  AzMatrix.bareissRankAux M 0 1

end Azurite
