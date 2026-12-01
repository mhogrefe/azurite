/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Kronecker2

namespace Azurite.AzNat

#guard limbBlock (ofNat (2 ^ 200 + 5 * 2 ^ 64 + 3)) 1 2 == ofNat 5
#guard limbBlock (ofNat (2 ^ 200 + 5 * 2 ^ 64 + 3)) 3 5 == ofNat (2 ^ 8)
#guard kroneckerPackEven 1 #[ofNat 5, ofNat 7, ofNat 11] == ofNat (5 + 11 * 2 ^ 128)
#guard kroneckerPackOdd 1 #[ofNat 5, ofNat 7, ofNat 11] == ofNat (7 * 2 ^ 64)
#guard kroneckerPackOdd 1 #[ofNat 5] == 0
#guard (kroneckerEvalPair 1 #[ofNat 5, ofNat 7, ofNat 11]).1
  == ofNat (5 + 7 * 2 ^ 64 + 11 * 2 ^ 128)
#guard (kroneckerEvalPair 1 #[ofNat 5, ofNat 7]).2 == (ofNat 5).toAzInt - (ofNat (7 * 2 ^ 64)).toAzInt
#guard kroneckerHalves (ofNat 10) (-(ofNat 4).toAzInt) == (ofNat 3, ofNat 7)
#guard kroneckerCoeff2 1 (ofNat (5 + 11 * 2 ^ 128)) (ofNat (7 * 2 ^ 64)) 1 == ofNat 7
#guard kroneckerCoeff2 1 (ofNat (5 + 11 * 2 ^ 128)) (ofNat (7 * 2 ^ 64)) 2 == ofNat 11

end Azurite.AzNat
