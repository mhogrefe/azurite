/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.IsInteger
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for `isInteger`, `isReal`, `isGaussianInteger`. -/

#guard (0 : AzNat).isInteger
#guard (0 : AzNat).isReal
#guard (0 : AzNat).isGaussianInteger
#guard (AzNat.parse "123").get!.isInteger
#guard (AzNat.parse "1000000000000000000000000").get!.isReal
#guard (AzNat.parse "1000000000000000000000000").get!.isGaussianInteger

end Azurite.AzNat
