/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.BareissRank

/-! Tests of `Azurite.AzMatrix.BareissRank`. -/

namespace Azurite

section Tests

/-! #### Over `AzInt` -/

-- 3×3 rank 3 (full).
#guard
  match (AzMatrix.parseStr "[1, 2, 3; 4, 5, 6; 7, 8, 10]" :
      Option (AzMatrix AzInt 3 3)) with
  | some M => M.bareissRank = 3
  | none => False

-- 3×3 rank 2 (rows 1, 2 collinear).
#guard
  match (AzMatrix.parseStr "[1, 2, 3; 2, 4, 6; 1, 1, 1]" :
      Option (AzMatrix AzInt 3 3)) with
  | some M => M.bareissRank = 2
  | none => False

-- Zero matrix: rank 0.
#guard (0 : AzMatrix AzInt 4 4).bareissRank = 0

-- Identity: rank n.
#guard (1 : AzMatrix AzInt 5 5).bareissRank = 5

/-! #### Over `AzPolynomial AzInt` -/

-- det [[x, 1], [2, x]] = x² − 2, generically rank 2.
#guard
  match (AzMatrix.parseStr "[x, 1; 2, x]" :
      Option (AzMatrix (AzPolynomial AzInt) 2 2)) with
  | some M => M.bareissRank = 2
  | none => False

/-! #### Over `AzMvPolynomial 4 AzInt _` -/

-- Generic 2×2 with distinct multivariate entries: rank 2.
#guard
  match (AzMatrix.parseStr "[x₀, x₁; x₂, x₃]" :
      Option (AzMatrix
        (AzMvPolynomial 4 AzInt MonomialOrder.Degrevlex) 2 2)) with
  | some M => M.bareissRank = 2
  | none => False

end Tests

end Azurite
