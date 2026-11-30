/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.MulModPow2.ToomCook3

/-! Tests of `Azurite.AzNat.MulModPow2.ToomCook3`. -/

section Tests

open Azurite Azurite.AzNat

private def parse (s : String) : AzNat := (AzNat.parse s).get!

-- Force the recursion (toomThreshold 2) and cross-check against `(x * y) % 2^k`.
#guard (mulToomCook3ModPow2 2 2 (parse "7") (parse "9") 4).toNat == 63 % 16
#guard (mulToomCook3ModPow2 2 2 (parse "255") (parse "255") 8).toNat == 65025 % 256
#guard (mulToomCook3ModPow2 2 2 (parse "255") (parse "255") 16).toNat == 65025
#guard (mulToomCook3ModPow2 2 2 (parse "0") (parse "12345") 32).toNat == 0
#guard (mulToomCook3ModPow2 2 2 (parse "1") (parse "12345") 32).toNat == 12345
#guard (mulToomCook3ModPow2 2 2 (parse "18446744073709551617")
  (parse "18446744073709551617") 64).toNat == 1
#guard (mulToomCook3ModPow2 2 2 (parse "18446744073709551617")
  (parse "18446744073709551617") 128).toNat == 36893488147419103233
#guard (mulToomCook3ModPow2 2 2 (parse "123456789012345678901234567890")
  (parse "987654321098765432109876543210") 200).toNat ==
  (123456789012345678901234567890 * 987654321098765432109876543210) % (2 ^ 200)
#guard (mulToomCook3ModPow2 3 2 (parse "123456789012345678901234567890")
  (parse "987654321098765432109876543210") 100).toNat ==
  (123456789012345678901234567890 * 987654321098765432109876543210) % (2 ^ 100)
#guard (mulToomCook3ModPow2 2 2
  (parse "31415926535897932384626433832795028841971693993751058209749445923")
  (parse "27182818284590452353602874713526624977572470936999595749669676277") 333).toNat ==
  (31415926535897932384626433832795028841971693993751058209749445923 *
   27182818284590452353602874713526624977572470936999595749669676277) % (2 ^ 333)
#guard (mulToomCook3ModPow2 2 2 (parse "123456789") (parse "987654321") 0).toNat == 0
-- Agreement with the Karatsuba-low and schoolbook-low variants.
#guard (mulToomCook3ModPow2 2 2 (parse "123456789012345678901234567890")
  (parse "987654321098765432109876543210") 150).toNat ==
  (mulSchoolbookModPow2 (parse "123456789012345678901234567890")
    (parse "987654321098765432109876543210") 150).toNat

end Tests
