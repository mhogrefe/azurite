/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Crt
import Azurite.AzNat.DivisibleBy

/-! Tests of `Azurite.AzNat.crt` and `Azurite.AzNat.divisibleBy`. -/

namespace Azurite.AzNat

private def c (r1 m1 r2 m2 : Nat) : Option Nat :=
  (crt (ofNat r1) (ofNat m1) (ofNat r2) (ofNat m2)).map toNat

#guard c 2 3 3 5 == some 8
#guard c 0 1 0 1 == some 0
#guard c 1 4 3 6 == none
#guard c 0 0 0 5 == none
-- against a naive search for all moduli up to 12
#guard (List.range 13).all fun m1 => (List.range 13).all fun m2 =>
  (List.range m1).all fun r1 => (List.range m2).all fun r2 =>
    c r1 m1 r2 m2 == if Nat.gcd m1 m2 == 1 then
      (List.range (m1 * m2)).find? fun x => x % m1 == r1 && x % m2 == r2 else none

#guard divisibleBy (ofNat 12) (ofNat 4) == true
#guard divisibleBy (ofNat 12) (ofNat 5) == false
#guard divisibleBy (ofNat 0) (ofNat 0) == true
#guard divisibleBy (ofNat 3) (ofNat 0) == false
#guard divisibleBy (ofNat 0) (ofNat 7) == true

end Azurite.AzNat
