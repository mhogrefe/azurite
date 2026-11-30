/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.CompareProducts

/-! Tests of `Azurite.AzRat.CompareProducts`. -/

section Tests

open Azurite Azurite.AzRat

private def Q (s : String) : AzRat := (AzRat.parse s).get!

#guard compareProducts (Q "3/7") (Q "7/3") (Q "1/2") (Q "2") == .eq
#guard compareProducts (Q "3/7") (Q "7/3") (Q "1/2") (Q "3") == .lt
#guard compareProducts (Q "-3/7") (Q "-7/3") (Q "-1/2") (Q "-3") == .lt
#guard compareProducts (Q "-3/7") (Q "7/3") (Q "1/2") (Q "-2") == .eq
#guard compareProducts (Q "-3/7") (Q "7/3") (Q "1/2") (Q "-3") == .gt
#guard compareProducts (Q "3/7") (Q "7/3") (Q "-1/2") (Q "3") == .gt
#guard compareProducts (Q "-3/7") (Q "7/3") (Q "1/2") (Q "3") == .lt
#guard compareProducts (Q "0") (Q "7/3") (Q "0") (Q "-5") == .eq
#guard compareProducts (Q "0") (Q "7/3") (Q "1/2") (Q "-5") == .gt
#guard compareProducts (Q "3/7") (Q "7/3") (Q "0") (Q "-5") == .gt
#guard compareProducts (Q "3/7") (Q "-7/3") (Q "0") (Q "5") == .lt
#guard compareProducts (Q "1/3") (Q "1/5") (Q "7") (Q "9/2") == .lt      -- the first screen
#guard compareProducts (Q "2/3") (Q "1/5") (Q "3/5") (Q "1/4") == .lt    -- `w ≤ y`, `x ≤ z`
#guard compareProducts (Q "2/3") (Q "1/4") (Q "3/5") (Q "1/5") == .gt
#guard compareProducts (Q "11/10") (Q "9/10") (Q "9/10") (Q "11/10") == .eq
#guard compareProducts (Q "11/10") (Q "9/10") (Q "99/100") (Q "1") == .eq   -- the last resort
#guard compareProducts (Q "11/10") (Q "9/10") (Q "49/50") (Q "1") == .gt
#guard compareProducts (Q "11/10") (Q "9/10") (Q "1") (Q "1") == .lt
-- agreement with the multiplied comparison on a grid
private def grid : List AzRat :=
  ["0", "1", "-1", "-1/2", "3/7", "-7/3", "255/256", "65535/65536", "-18446744073709551616/3",
   "340282366920938463463374607431768211456/7",
   "1000000000000000000000000000000000000001/1000000000000000000000000000000000000000"].map Q
#guard grid.all fun w => grid.all fun x => grid.all fun y => grid.all fun z =>
  compareProducts w x y z == AzRat.cmp (w * x) (y * z)

end Tests
