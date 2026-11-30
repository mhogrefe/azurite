/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.CompareProduct

/-! Tests of `Azurite.AzNat.CompareProduct`. -/

section Tests

open Azurite Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!
private def C (a b c : AzNat) : Ordering := compareProduct a b c

#guard C 0 (N "5") 0 == .eq
#guard C 0 (N "5") (N "3") == .lt
#guard C (N "3") (N "7") 0 == .gt
#guard C 1 (N "7") (N "7") == .eq
#guard C (N "7") 1 (N "8") == .lt
#guard C (N "3") (N "7") (N "21") == .eq
#guard C (N "3") (N "7") (N "20") == .gt
#guard C (N "3") (N "7") (N "22") == .lt
#guard C (N "3") (N "7") (N "5") == .gt                 -- decided by the bit lengths
#guard C (N "3") (N "7") (N "100") == .lt                -- the bit lengths
#guard C (N "255") (N "255") (N "65025") == .eq           -- the last resort
#guard C (N "255") (N "255") (N "65024") == .gt
#guard C (N "123456789012345678901234567890") (N "987654321098765432109876543210")
  (N "121932631137021795226185032733622923332237463801111263526900") == .eq
-- agreement with the multiplied comparison on a grid
private def grid : List AzNat :=
  [0, 1, N "2", N "3", N "7", N "255", N "256", N "65535", N "65536", N "4294967296",
   N "18446744073709551615", N "18446744073709551616", N "18446744073709551617",
   N "340282366920938463463374607431768211456", N "340282366920938463463374607431768211457",
   N "1000000000000000000000000000000000000001"]
#guard grid.all fun a => grid.all fun b => grid.all fun c =>
  compareProduct a b c == AzNat.compare (a * b) c
#guard grid.all fun a => grid.all fun b =>
  compareProduct a b (a * b) == .eq && compareProduct a b (a * b + 1) == .lt

end Tests
