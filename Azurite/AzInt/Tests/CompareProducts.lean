/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.CompareProducts

/-! Tests of `Azurite.AzInt.CompareProducts`. -/

section Tests

open Azurite Azurite.AzInt

private def Z (s : String) : AzInt := (AzInt.parse s).get!

#guard compareProducts (Z "3") (Z "7") (Z "7") (Z "3") == .eq
#guard compareProducts (Z "-3") (Z "-7") (Z "7") (Z "3") == .eq
#guard compareProducts (Z "-3") (Z "7") (Z "-7") (Z "3") == .eq
#guard compareProducts (Z "3") (Z "7") (Z "-4") (Z "5") == .gt
#guard compareProducts (Z "-3") (Z "7") (Z "4") (Z "5") == .lt
#guard compareProducts (Z "-3") (Z "7") (Z "-4") (Z "5") == .lt            -- −21 < −20
#guard compareProducts (Z "-3") (Z "7") (Z "-4") (Z "6") == .gt            -- −21 > −24
#guard compareProducts (Z "0") (Z "7") (Z "0") (Z "-5") == .eq
#guard compareProducts (Z "0") (Z "7") (Z "4") (Z "-5") == .gt
#guard compareProducts (Z "0") (Z "7") (Z "4") (Z "5") == .lt
#guard compareProducts (Z "3") (Z "7") (Z "0") (Z "5") == .gt
#guard compareProducts (Z "3") (Z "-7") (Z "0") (Z "5") == .lt
-- agreement with the multiplied comparison on a grid
private def grid : List AzInt :=
  ["0", "1", "-1", "2", "-2", "7", "-255", "256", "-65536", "18446744073709551616",
   "-18446744073709551615", "340282366920938463463374607431768211456",
   "-1000000000000000000000000000000000000001"].map Z
#guard grid.all fun a => grid.all fun b => grid.all fun c => grid.all fun d =>
  compareProducts a b c d == AzInt.compare (a * b) (c * d)

end Tests
