/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.RankDispatch

/-! Tests of `Azurite.AzMatrix.RankDispatch`. -/

namespace Azurite

section Tests

-- Over AzRat (a field), `rank` dispatches to Gauss.
example (M : AzMatrix AzRat 3 3) : M.rank = M.gaussRank := rfl

-- Over `AzInt` (a domain, not a field), `rank` dispatches to Bareiss.
example (M : AzMatrix AzInt 3 3) : M.rank = M.bareissRank := rfl

-- Concrete examples via the dispatcher.
#guard
  match (AzMatrix.parseStr "[1, 2, 3; 4, 5, 6; 7, 8, 10]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => M.rank = 3
  | none => False

#guard
  match (AzMatrix.parseStr "[1, 2, 3; 2, 4, 6; 1, 1, 1]" :
      Option (AzMatrix AzInt 3 3)) with
  | some M => M.rank = 2
  | none => False

end Tests

end Azurite
