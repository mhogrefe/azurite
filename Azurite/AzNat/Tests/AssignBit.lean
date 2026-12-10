/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.AssignBit
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for `testBit`, `setBit`, `clearBit`, `assignBit`, and `flipBit`. -/

-- 100 = 0b1100100
#guard (AzNat.parse "100").get!.testBit 2
#guard !(AzNat.parse "100").get!.testBit 3
#guard !(AzNat.parse "100").get!.testBit 200
#guard toString ((AzNat.parse "100").get!.setBit 0) = "101"
#guard toString ((AzNat.parse "100").get!.clearBit 2) = "96"

-- assignBit
#guard toString ((AzNat.parse "100").get!.assignBit 0 true) = "101"
#guard toString ((AzNat.parse "100").get!.assignBit 2 false) = "96"
#guard toString ((AzNat.parse "100").get!.assignBit 2 true) = "100"
#guard toString ((AzNat.parse "100").get!.assignBit 3 false) = "100"
#guard toString ((0 : AzNat).assignBit 100 true) = "1267650600228229401496703205376"
#guard toString ((AzNat.parse "1267650600228229401496703205376").get!.assignBit 100 false) = "0"

-- flipBit
#guard toString ((AzNat.parse "100").get!.flipBit 0) = "101"
#guard toString ((AzNat.parse "100").get!.flipBit 2) = "96"
#guard toString ((AzNat.parse "100").get!.flipBit 6) = "36"
#guard toString ((AzNat.parse "36").get!.flipBit 6) = "100"
#guard toString ((AzNat.parse "100").get!.flipBit 64) = "18446744073709551716"
#guard toString ((AzNat.parse "18446744073709551716").get!.flipBit 64) = "100"
#guard toString ((0 : AzNat).flipBit 0) = "1"
#guard toString ((1 : AzNat).flipBit 0) = "0"
