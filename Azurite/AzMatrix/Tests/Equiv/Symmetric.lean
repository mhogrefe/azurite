/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.Equiv.Symmetric

/-! Tests of `Azurite.AzMatrix.Equiv.Symmetric`. -/

namespace Azurite.AzMatrix

section Tests

-- `[[1, 2], [2, 3]]` is symmetric; `[[1, 2], [3, 4]]` is not.
#guard (AzMatrix.parseStr "[1, 2; 2, 3]" : Option (AzMatrix AzInt 2 2)).map (·.isSymmetricB)
  == some true
#guard (AzMatrix.parseStr "[1, 2; 3, 4]" : Option (AzMatrix AzInt 2 2)).map (·.isSymmetricB)
  == some false

-- A `3 × 3` symmetric matrix.
#guard (AzMatrix.parseStr "[2, 1, 1; 1, 3, 0; 1, 0, 5]" :
  Option (AzMatrix AzInt 3 3)).map (·.isSymmetricB) == some true

-- The identity is symmetric.
#guard (1 : AzMatrix AzInt 3 3).isSymmetricB == true

end Tests

end Azurite.AzMatrix
