/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.CharPoly

/-! Tests of `Azurite.AzMatrix.CharPoly`. -/

namespace Azurite

namespace AzMatrix

section Tests

-- `M = [[1, 2], [3, 4]]`: `CharPol = X² − 5X − 2` (trace 5, det −2).
#guard
  match (AzMatrix.parseStr "[1, 2; 3, 4]" : Option (AzMatrix AzRat 2 2)) with
  | some M => toString M.charPoly == "x^2-5*x-2"
  | none => False

-- The `2 × 2` identity: `CharPol = (X − 1)² = X² − 2X + 1`.
#guard toString (1 : AzMatrix AzRat 2 2).charPoly == "x^2-2*x+1"

-- `M = diag(1, 2, 3)`: `CharPol = (X−1)(X−2)(X−3) = X³ − 6X² + 11X − 6`.
#guard
  match (AzMatrix.parseStr "[1, 0, 0; 0, 2, 0; 0, 0, 3]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => toString M.charPoly == "x^3-6*x^2+11*x-6"
  | none => False

-- A general `3 × 3` matrix `M = [[2,1,1],[1,3,2],[1,0,0]]`: trace 5, det −1,
-- sum of 2×2 principal minors 5 − 1 + 0 = 4, so `CharPol = X³ − 5X² + 4X + 1`.
#guard
  match (AzMatrix.parseStr "[2, 1, 1; 1, 3, 2; 1, 0, 0]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => toString M.charPoly == "x^3-5*x^2+4*x+1"
  | none => False

-- `4 × 4` identity: `CharPol = (X − 1)⁴ = X⁴ − 4X³ + 6X² − 4X + 1`
-- (exercises the `r = 3` baby-step/giant-step split, since `⌊√4⌋ + 1 = 3`).
#guard toString (1 : AzMatrix AzRat 4 4).charPoly == "x^4-4*x^3+6*x^2-4*x+1"

end Tests

end AzMatrix

end Azurite
