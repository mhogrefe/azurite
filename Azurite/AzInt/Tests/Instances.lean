/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.Instances

namespace Azurite

open AbsSquared

-- `absSquared`: `|x|²`, a natural number for both `AzNat` and `AzInt`.
#guard absSquared (AzNat.ofNat 12) == AzNat.ofNat 144
#guard absSquared (0 : AzNat) == 0
#guard absSquared (AzNat.ofNat (2 ^ 100 + 1)) == AzNat.ofNat ((2 ^ 100 + 1) ^ 2)
#guard absSquared (AzInt.ofInt (-12)) == AzNat.ofNat 144
#guard absSquared (AzInt.ofInt 12) == AzNat.ofNat 144
#guard absSquared (0 : AzInt) == 0
#guard absSquared (AzInt.ofInt (-(2 ^ 100))) == AzNat.ofNat (2 ^ 200)

end Azurite
