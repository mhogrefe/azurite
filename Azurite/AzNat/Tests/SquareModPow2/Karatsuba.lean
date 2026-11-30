/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.SquareModPow2.Karatsuba

/-! Tests of `Azurite.AzNat.SquareModPow2.Karatsuba`. -/

section Tests

open Azurite Azurite.AzNat

private def parse (s : String) : AzNat := (AzNat.parse s).get!

-- Force the recursion (threshold 2); cross-check against `(x^2) % 2^k`.
#guard (squareKaratsubaModPow2 2 (parse "7") 4).toNat == 49 % 16
#guard (squareKaratsubaModPow2 2 (parse "255") 8).toNat == 65025 % 256
#guard (squareKaratsubaModPow2 2 (parse "255") 16).toNat == 65025
#guard (squareKaratsubaModPow2 2 (parse "0") 32).toNat == 0
#guard (squareKaratsubaModPow2 2 (parse "1") 32).toNat == 1
#guard (squareKaratsubaModPow2 2 (parse "18446744073709551617") 64).toNat == 1
#guard (squareKaratsubaModPow2 2 (parse "18446744073709551617") 128).toNat ==
  (18446744073709551617 ^ 2) % (2 ^ 128)
#guard (squareKaratsubaModPow2 2 (parse "123456789012345678901234567890") 200).toNat ==
  (123456789012345678901234567890 ^ 2) % (2 ^ 200)
#guard (squareKaratsubaModPow2 3 (parse "123456789012345678901234567890") 100).toNat ==
  (123456789012345678901234567890 ^ 2) % (2 ^ 100)
#guard (squareKaratsubaModPow2 2
  (parse "31415926535897932384626433832795028841971693993751058209749445923") 333).toNat ==
  (31415926535897932384626433832795028841971693993751058209749445923 ^ 2) % (2 ^ 333)
#guard (squareKaratsubaModPow2 2 (parse "123456789") 0).toNat == 0
-- Agreement with the schoolbook-low square.
#guard (squareKaratsubaModPow2 2 (parse "123456789012345678901234567890") 150).toNat ==
  (squareSchoolbookModPow2 (parse "123456789012345678901234567890") 150).toNat

end Tests
