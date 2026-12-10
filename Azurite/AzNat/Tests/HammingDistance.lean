/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.HammingDistance
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!

/-! `#guard` tests for `hammingDistance`. -/

#guard hammingDistance (N "123") (N "123") = 0
#guard hammingDistance (N "14") (N "15") = 1
#guard hammingDistance (N "0") (N "105") = 4
-- operands of different limb counts
#guard hammingDistance (N "18446744073709551616") (N "1") = 2
#guard hammingDistance (N "3") (N "1606938044258990275541962092341162602522202993782792835301381")
  = 3
#guard hammingDistance (N "1606938044258990275541962092341162602522202993782792835301375") (N "0")
  = 200
#guard hammingDistance (N "1000000000000000000000000000000") (N "42391158275216203514294433201")
  = 49
#guard hammingDistance (N "42391158275216203514294433201") (N "1000000000000000000000000000000")
  = 49
