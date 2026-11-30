/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.MulModPow2.Schoolbook

/-! Tests of `Azurite.AzNat.MulModPow2.Schoolbook`. -/

section Tests

open Azurite Azurite.AzNat

private def parse (s : String) : AzNat := (AzNat.parse s).get!

-- Small single-limb cases (compare to the full product reduced by hand).
-- `7 * 9 = 63`; mod 2^4 = 16 → 15.
#guard (mulSchoolbookModPow2 (parse "7") (parse "9") 4).toNat == 15
-- `13 * 11 = 143`; mod 2^4 → 15, mod 2^8 → 143.
#guard (mulSchoolbookModPow2 (parse "13") (parse "11") 4).toNat == 143 % 16
#guard (mulSchoolbookModPow2 (parse "13") (parse "11") 8).toNat == 143
-- `255 * 255 = 65025`; mod 2^8 → 1, mod 2^16 → 65025.
#guard (mulSchoolbookModPow2 (parse "255") (parse "255") 8).toNat == 65025 % 256
#guard (mulSchoolbookModPow2 (parse "255") (parse "255") 16).toNat == 65025
-- Zero / one.
#guard (mulSchoolbookModPow2 (parse "0") (parse "12345") 32).toNat == 0
#guard (mulSchoolbookModPow2 (parse "1") (parse "12345") 32).toNat == 12345

-- Multi-limb operands crossing the 64-bit boundary.
-- `(2^64 + 1) * (2^64 + 1) = 2^128 + 2^65 + 1`; mod 2^64 → 1.
#guard (mulSchoolbookModPow2 (parse "18446744073709551617")
  (parse "18446744073709551617") 64).toNat == 1
-- mod 2^128 → 2^128 + 2^65 + 1 reduced = 2^65 + 1 = 36893488147419103233.
#guard (mulSchoolbookModPow2 (parse "18446744073709551617")
  (parse "18446744073709551617") 128).toNat == 36893488147419103233
-- Full multi-limb agreement: low 200 bits of a large product.
#guard (mulSchoolbookModPow2 (parse "123456789012345678901234567890")
  (parse "987654321098765432109876543210") 200).toNat ==
  (123456789012345678901234567890 * 987654321098765432109876543210) % (2 ^ 200)
-- `k` not a multiple of 64: low 100 bits.
#guard (mulSchoolbookModPow2 (parse "123456789012345678901234567890")
  (parse "987654321098765432109876543210") 100).toNat ==
  (123456789012345678901234567890 * 987654321098765432109876543210) % (2 ^ 100)
-- `k = 0`: everything collapses to 0.
#guard (mulSchoolbookModPow2 (parse "123456789") (parse "987654321") 0).toNat == 0

end Tests
