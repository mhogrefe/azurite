/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Lcm
import Azurite.AzNat.Combinatorics.Bell

/-! Tests of `Azurite.AzNat.lcm` and the Bell-number stream. -/

namespace Azurite.AzNat

#guard (lcm (ofNat 26145954) (ofNat 3731388)).toNat == 16260116500692
#guard (lcm 0 (ofNat 5)).toNat == 0
#guard (lcm (ofNat 5) 0).toNat == 0
#guard (lcm 0 0).toNat == 0
#guard (List.range 40).all fun a => (List.range 40).all fun b =>
  (lcm (ofNat a) (ofNat b)).toNat == Nat.lcm a b

#guard (exhaustiveBellNumbers.take 10).map toNat == [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147]
#guard exhaustiveBellNumbers.take 30 == bellNumbersPrefix 30

end Azurite.AzNat
