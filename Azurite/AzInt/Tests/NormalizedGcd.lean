/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.NormalizedGcd

/-! Tests of `Azurite.AzInt.NormalizedGcd`. -/

namespace Azurite.AzInt

section Tests

-- normalized gcd is nonnegative regardless of input signs
#guard NormalizedGcd.ngcd (-6 : AzInt) (4 : AzInt) == (2 : AzInt)
#guard NormalizedGcd.ngcd (6 : AzInt) (-4 : AzInt) == (2 : AzInt)
#guard NormalizedGcd.ngcd (-6 : AzInt) (-4 : AzInt) == (2 : AzInt)
-- zero conventions: `ngcd a 0 = |a|`, `ngcd 0 0 = 0`
#guard NormalizedGcd.ngcd (0 : AzInt) (-5 : AzInt) == (5 : AzInt)
#guard NormalizedGcd.ngcd (-5 : AzInt) (0 : AzInt) == (5 : AzInt)
#guard NormalizedGcd.ngcd (0 : AzInt) (0 : AzInt) == (0 : AzInt)
-- derived normalization and unit part
#guard NormalizedGcd.norm (-7 : AzInt) == (7 : AzInt)
#guard NormalizedGcd.norm (7 : AzInt) == (7 : AzInt)
#guard NormalizedGcd.unitPart (-7 : AzInt) == (-1 : AzInt)
#guard NormalizedGcd.unitPart (7 : AzInt) == (1 : AzInt)

end Tests

end Azurite.AzInt
