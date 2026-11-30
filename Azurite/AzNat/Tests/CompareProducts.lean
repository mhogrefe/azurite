/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.CompareProducts

/-! Tests of `Azurite.AzNat.CompareProducts`. -/

section Tests

open Azurite Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!
private def C (a b c d : AzNat) : Ordering := compareProducts a b c d

#guard C 0 (N "5") 0 0 == .eq
#guard C 0 (N "5") (N "3") (N "7") == .lt
#guard C (N "3") (N "7") 0 (N "9") == .gt
#guard C (N "3") (N "7") (N "3") (N "7") == .eq
#guard C (N "3") (N "7") (N "7") (N "3") == .eq
#guard C (N "3") (N "7") (N "4") (N "8") == .lt
#guard C (N "3") (N "7") (N "3") (N "8") == .lt
#guard C (N "3") (N "7") (N "2") (N "7") == .gt
#guard C (N "3") (N "7") (N "4") (N "5") == .gt          -- 21 > 20, opposite pairings
#guard C (N "3") (N "7") (N "5") (N "4") == .gt
#guard C (N "3") (N "7") (N "2") (N "11") == .lt         -- 21 < 22
#guard C (N "1000000") (N "1000000") (N "999999") (N "1000001") == .gt   -- the last resort
#guard C (N "123456789012345678901234567890") (N "987654321098765432109876543210")
  (N "123456789012345678901234567891") (N "987654321098765432109876543209") == .lt
-- agreement with the multiplied comparison on a grid
private def grid : List AzNat :=
  [0, 1, N "2", N "3", N "7", N "255", N "256", N "65535", N "4294967296",
   N "18446744073709551615", N "18446744073709551616", N "18446744073709551617",
   N "340282366920938463463374607431768211456", N "1000000000000000000000000000000000000001"]
#guard grid.all fun a => grid.all fun b => grid.all fun c => grid.all fun d =>
  compareProducts a b c d == AzNat.compare (a * b) (c * d)

end Tests
