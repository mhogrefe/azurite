/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.DivShift

/-! Tests of `Azurite.AzZModPow2.div?`, `shl`, `shr`. -/

namespace Azurite.AzZModPow2

private def dv (k x y : Nat) : Option Nat :=
  (div? (ofNat k x) (ofNat k y)).map (·.val.toNat)

-- Malachite's examples
#guard dv 4 6 3 == some 2
#guard dv 4 6 4 == none
#guard dv 4 12 4 == some 3
#guard dv 4 0 0 == some 0
#guard dv 4 5 0 == none
#guard dv 0 0 0 == some 0
-- the least quotient, against a naive search, for every `k ≤ 6`
#guard (List.range 7).all fun k =>
  (List.range (2 ^ k)).all fun x => (List.range (2 ^ k)).all fun y =>
    dv k x y == (List.range (2 ^ k)).find? fun q => q * y % 2 ^ k == x

#guard (shl (ofNat 8 3) 2).val.toNat == 12
#guard (shl (ofNat 8 3) 7).val.toNat == 128
#guard (shl (ofNat 8 3) 8).val.toNat == 0
#guard (shl (ofNat 8 3) 1000).val.toNat == 0
#guard (shl (ofNat 8 13) (-2)).val.toNat == 3
#guard (shr (ofNat 8 13) 2).val.toNat == 3
#guard (shr (ofNat 8 13) (-4)).val.toNat == 208

end Azurite.AzZModPow2
