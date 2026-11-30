/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.CompareProduct

/-! Tests of `Azurite.AzInt.CompareProduct`. -/

section Tests

open Azurite Azurite.AzInt

private def Z (s : String) : AzInt := (AzInt.parse s).get!

#guard compareProduct (Z "3") (Z "7") (Z "21") == .eq
#guard compareProduct (Z "-3") (Z "-7") (Z "21") == .eq
#guard compareProduct (Z "-3") (Z "7") (Z "-21") == .eq
#guard compareProduct (Z "3") (Z "7") (Z "-21") == .gt
#guard compareProduct (Z "-3") (Z "7") (Z "21") == .lt
#guard compareProduct (Z "-3") (Z "7") (Z "-20") == .lt
#guard compareProduct (Z "-3") (Z "7") (Z "-22") == .gt
#guard compareProduct (Z "0") (Z "7") (Z "0") == .eq
#guard compareProduct (Z "0") (Z "7") (Z "5") == .lt
#guard compareProduct (Z "0") (Z "-7") (Z "-5") == .gt
#guard compareProduct (Z "3") (Z "7") (Z "0") == .gt
#guard compareProduct (Z "-3") (Z "7") (Z "0") == .lt
-- agreement with the multiplied comparison on a grid
private def grid : List AzInt :=
  ["0", "1", "-1", "2", "-2", "7", "-255", "256", "-65536", "18446744073709551616",
   "-18446744073709551615", "340282366920938463463374607431768211456",
   "-1000000000000000000000000000000000000001"].map Z
#guard grid.all fun a => grid.all fun b => grid.all fun c =>
  compareProduct a b c == AzInt.compare (a * b) c

end Tests
