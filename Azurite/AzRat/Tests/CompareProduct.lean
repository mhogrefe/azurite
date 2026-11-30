/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.CompareProduct

/-! Tests of `Azurite.AzRat.CompareProduct`. -/

section Tests

open Azurite Azurite.AzRat

private def Q (s : String) : AzRat := (AzRat.parse s).get!

#guard compareProduct (Q "3/7") (Q "7/3") (Q "1") == .eq
#guard compareProduct (Q "3/7") (Q "7/3") (Q "2") == .lt
#guard compareProduct (Q "-3/7") (Q "-7/3") (Q "1/2") == .gt
#guard compareProduct (Q "-3/7") (Q "7/3") (Q "-1") == .eq
#guard compareProduct (Q "-3/7") (Q "7/3") (Q "-2") == .gt
#guard compareProduct (Q "-3/7") (Q "7/3") (Q "-1/2") == .lt
#guard compareProduct (Q "3/7") (Q "7/3") (Q "-5") == .gt
#guard compareProduct (Q "-3/7") (Q "7/3") (Q "5") == .lt
#guard compareProduct (Q "0") (Q "7/3") (Q "0") == .eq
#guard compareProduct (Q "0") (Q "7/3") (Q "-1/9") == .gt
#guard compareProduct (Q "3/7") (Q "0") (Q "1/9") == .lt
#guard compareProduct (Q "3/7") (Q "7/3") (Q "0") == .gt
#guard compareProduct (Q "3/7") (Q "-7/3") (Q "0") == .lt
#guard compareProduct (Q "1/3") (Q "1/5") (Q "7") == .lt              -- the first screen
#guard compareProduct (Q "5") (Q "3") (Q "1/7") == .gt
#guard compareProduct (Q "2/3") (Q "1/5") (Q "3/5") == .lt            -- `x ≤ z`, `y ≤ 1`
#guard compareProduct (Q "7/5") (Q "6/5") (Q "7/5") == .gt
#guard compareProduct (Q "11/10") (Q "9/10") (Q "99/100") == .eq      -- the last resort
#guard compareProduct (Q "11/10") (Q "9/10") (Q "49/50") == .gt
#guard compareProduct (Q "11/10") (Q "9/10") (Q "1") == .lt
-- agreement with the multiplied comparison on a grid
private def grid : List AzRat :=
  ["0", "1", "-1", "2", "-1/2", "3/7", "-7/3", "255/256", "-256/255", "65535/65536",
   "18446744073709551616/3", "-3/18446744073709551615",
   "340282366920938463463374607431768211456/7", "-7/340282366920938463463374607431768211457",
   "1000000000000000000000000000000000000001/1000000000000000000000000000000000000000"].map Q
#guard grid.all fun x => grid.all fun y => grid.all fun z =>
  compareProduct x y z == AzRat.cmp (x * y) z

end Tests
