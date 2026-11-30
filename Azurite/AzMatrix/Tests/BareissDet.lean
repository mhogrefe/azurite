/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.BareissDet

/-! Tests of `Azurite.AzMatrix.BareissDet`. -/

namespace Azurite

section Tests

-- 2×2 over AzRat: det [[1, 2], [3, 4]] = 1·4 − 2·3 = −2.
#guard
  match (AzMatrix.parseStr "[1, 2; 3, 4]" : Option (AzMatrix AzRat 2 2)) with
  | some M => Azurite.AzRat.toString M.bareissDet == "-2"
  | none => False

-- 4×4 over AzRat matching the Gauss-based `gaussDet`.
#guard
  match (AzMatrix.parseStr "[2, 1, 1; 1, 3, 2; 1, 0, 0]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => Azurite.AzRat.toString M.bareissDet == "-1"
  | none => False

-- Identity over AzRat has determinant 1.
#guard Azurite.AzRat.toString ((1 : AzMatrix AzRat 4 4).bareissDet) == "1"

-- Singular matrix (rank-deficient): determinant 0.
#guard
  match (AzMatrix.parseStr "[1, 2, 3; 2, 4, 6; 1, 1, 1]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => Azurite.AzRat.toString M.bareissDet == "0"
  | none => False

-- Column-pivoting test: zero in the (0, 0) position forces a swap.
#guard
  match (AzMatrix.parseStr "[0, 1; 1, 0]" : Option (AzMatrix AzRat 2 2)) with
  | some M => Azurite.AzRat.toString M.bareissDet == "-1"
  | none => False

-- 4×4 — Bareiss agrees with Gauss-based `det`.
#guard
  match (AzMatrix.parseStr "[2, 1, 3, 4; 1, 0, 2, 1; 3, 2, 1, 0; 4, 1, 1, 2]" :
      Option (AzMatrix AzRat 4 4)) with
  | some M => Azurite.AzRat.toString M.bareissDet == Azurite.AzRat.toString M.gaussDet
  | none => False

/-! #### `bareissDet` over `AzInt` (fraction-free over a domain) -/

-- Identical 3×3 to the AzRat test above, but stays in `AzInt`.
#guard
  match (AzMatrix.parseStr "[2, 1, 1; 1, 3, 2; 1, 0, 0]" :
      Option (AzMatrix AzInt 3 3)) with
  | some M => Azurite.AzInt.toString M.bareissDet == "-1"
  | none => False

-- 4×4 over `AzInt` — fraction-free determinant. Cross-checked against the
-- AzRat Gauss-det computation on the same matrix.
#guard
  match
    ((AzMatrix.parseStr "[2, 1, 3, 4; 1, 0, 2, 1; 3, 2, 1, 0; 4, 1, 1, 2]" :
        Option (AzMatrix AzInt 4 4)),
     (AzMatrix.parseStr "[2, 1, 3, 4; 1, 0, 2, 1; 3, 2, 1, 0; 4, 1, 1, 2]" :
        Option (AzMatrix AzRat 4 4))) with
  | (some Mz, some Mq) =>
    Azurite.AzRat.toString Mz.bareissDet.toAzRat == Azurite.AzRat.toString Mq.gaussDet
  | _ => False

/-! #### `bareissDet` over `AzPolynomial AzInt`

This is the headline use case: a matrix whose entries are polynomials in
`AzInt[x]`. The `ExactDiv` chain is `ExactDiv AzInt → ExactDiv (AzPolynomial
AzInt)`, so `bareissDet` runs purely inside `AzInt[x]` — no fraction
field, no Mathlib detour. -/

-- det [[x, 1], [2, x]] = x² − 2 in AzInt[x].
#guard
  match (AzMatrix.parseStr "[x, 1; 2, x]" :
      Option (AzMatrix (AzPolynomial AzInt) 2 2)) with
  | some M => toString M.bareissDet = "x^2-2"
  | none => False

/-! #### `bareissDet` over `AzMvPolynomial 1 AzInt _` -/

-- Generic 2×2 with distinct entries in `AzMvPolynomial 4 AzInt .Degrevlex`,
-- yielding the symbolic determinant `x₀·x₃ − x₁·x₂` (printed in degrevlex
-- order). The `ExactDiv` chain `ExactDiv AzInt → ExactDiv (AzMvPolynomial 4
-- AzInt _)` gives `bareissDet` automatically — no fraction-field detour.
-- Variables are displayed and parsed using Unicode subscripts: `x₀`, `x₁`, …
#guard
  match (AzMatrix.parseStr "[x₀, x₁; x₂, x₃]" :
      Option (AzMatrix
        (AzMvPolynomial 4 AzInt MonomialOrder.Degrevlex) 2 2)) with
  | some M => toString M.bareissDet = "-x₁*x₂+x₀*x₃"
  | none => False

end Tests

end Azurite
