/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.Det

/-! Tests of `Azurite.AzMatrix.Det`. -/

namespace Azurite

section Tests

-- 2×2 over AzRat: det [[1, 2], [3, 4]] = 1·4 − 2·3 = −2.
#guard
  match (AzMatrix.parseStr "[1, 2; 3, 4]" : Option (AzMatrix AzRat 2 2)) with
  | some M => Azurite.AzRat.toString M.gaussDet == "-2"
  | none => False

-- 3×3 over AzRat: det [[2, 1, 1], [1, 3, 2], [1, 0, 0]] = −1.
#guard
  match (AzMatrix.parseStr "[2, 1, 1; 1, 3, 2; 1, 0, 0]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => Azurite.AzRat.toString M.gaussDet == "-1"
  | none => False

-- Identity over AzRat has determinant 1.
#guard Azurite.AzRat.toString ((1 : AzMatrix AzRat 4 4).gaussDet) == "1"

-- Singular matrix (rank-deficient): determinant 0.
#guard
  match (AzMatrix.parseStr "[1, 2, 3; 2, 4, 6; 1, 1, 1]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => Azurite.AzRat.toString M.gaussDet == "0"
  | none => False

-- Column-pivoting test: zero in the (0,0) position forces a swap.
#guard
  match (AzMatrix.parseStr "[0, 1; 1, 0]" : Option (AzMatrix AzRat 2 2)) with
  | some M => Azurite.AzRat.toString M.gaussDet == "-1"
  | none => False

end Tests

end Azurite
