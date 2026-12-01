/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Kronecker

namespace Azurite.AzNat

#guard sumLimbs #[ofNat 5, ofNat (2 ^ 100), 0] == 3
#guard maxLimbs #[ofNat 5, ofNat (2 ^ 100), 0] == 2
#guard kroneckerPack 1 #[ofNat 5, ofNat 7, ofNat 11] == ofNat (5 + 7 * 2 ^ 64 + 11 * 2 ^ 128)
#guard kroneckerPack 2 #[ofNat (2 ^ 100), 0, ofNat 3] == ofNat (2 ^ 100 + 3 * 2 ^ 256)
#guard kroneckerPack 2 #[ofNat 9, 0, 0] == ofNat 9
#guard kroneckerPack 3 #[] == 0
#guard kroneckerCoeff 2 (ofNat (2 ^ 100 + 3 * 2 ^ 256)) 0 == ofNat (2 ^ 100)
#guard kroneckerCoeff 2 (ofNat (2 ^ 100 + 3 * 2 ^ 256)) 1 == 0
#guard kroneckerCoeff 2 (ofNat (2 ^ 100 + 3 * 2 ^ 256)) 2 == ofNat 3
#guard kroneckerCoeff 2 (ofNat (2 ^ 100 + 3 * 2 ^ 256)) 5 == 0

end Azurite.AzNat
