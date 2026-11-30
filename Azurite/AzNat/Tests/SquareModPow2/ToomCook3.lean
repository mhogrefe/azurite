/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.SquareModPow2.ToomCook3

/-! Tests of `Azurite.AzNat.SquareModPow2.ToomCook3`. -/

section Tests

open Azurite Azurite.AzNat

private def parse (s : String) : AzNat := (AzNat.parse s).get!

#guard (squareToomCook3ModPow2 2 2 (parse "7") 4).toNat == 49 % 16
#guard (squareToomCook3ModPow2 2 2 (parse "255") 16).toNat == 65025
#guard (squareToomCook3ModPow2 2 2 (parse "0") 32).toNat == 0
#guard (squareToomCook3ModPow2 2 2 (parse "18446744073709551617") 64).toNat == 1
#guard (squareToomCook3ModPow2 2 2 (parse "123456789012345678901234567890") 200).toNat ==
  (123456789012345678901234567890 ^ 2) % (2 ^ 200)
#guard (squareToomCook3ModPow2 3 2 (parse "123456789012345678901234567890") 100).toNat ==
  (123456789012345678901234567890 ^ 2) % (2 ^ 100)
#guard (squareToomCook3ModPow2 2 2
  (parse "31415926535897932384626433832795028841971693993751058209749445923") 333).toNat ==
  (31415926535897932384626433832795028841971693993751058209749445923 ^ 2) % (2 ^ 333)
#guard (squareToomCook3ModPow2 2 2 (parse "123456789012345678901234567890") 150).toNat ==
  (squareSchoolbookModPow2 (parse "123456789012345678901234567890") 150).toNat

end Tests
