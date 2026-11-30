/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.DetDispatch

/-! Tests of `Azurite.AzMatrix.DetDispatch`. -/

namespace Azurite

section Tests

-- Over AzRat (a field), `det` dispatches to Gauss.
example (M : AzMatrix AzRat 3 3) : M.det = M.gaussDet := rfl

-- Over a Domain without Field (here AzInt), `det` dispatches to Bareiss.
example (M : AzMatrix AzInt 3 3) : M.det = M.bareissDet := rfl

end Tests

end Azurite
