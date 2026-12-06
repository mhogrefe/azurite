/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Add
import Azurite.AzBigExpFloat.Div
import Azurite.AzBigExpFloat.Mul
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.Rsqrt
import Azurite.AzBigExpFloat.Sqrt
import Azurite.AzBigExpFloat.Literals
import Azurite.AzBigExpFloat.Sci
import Azurite.AzBigExpFloat.ToString
import Azurite.AzRat.Parse

/-!
# Tests for literals, `Repr`, and `toSci` with options
-/

open Azurite Azurite.AzBigExpFloat

/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!
private def D (s : String) : AzBigExpFloat := ofAzRat ((AzRat.fromSci s).get!) 53

/-! ## Literals -/

#guard (5 : AzBigExpFloat) == X "5" 3
#guard (1000000 : AzBigExpFloat) == X "1000000" 20
#guard (0 : AzBigExpFloat) == zero
#guard (1 : AzBigExpFloat) == one
#guard (2.5 : AzBigExpFloat) == X "2.5" 53
#guard (1e-3 : AzBigExpFloat) == X "0.001" 53
#guard (0.1 : AzBigExpFloat) == X "0.1" 53
#guard (123.456e2 : AzBigExpFloat) == D "12345.6"
#guard toString (0.1 : AzBigExpFloat) == "0.1"
#guard toString ((2.5 : AzBigExpFloat) + 1) == "3.5"
#guard toString ((0.1 : AzBigExpFloat) + 0.2) == "0.30000000000000002" -- exact

/-! ## `Repr` is the hexadecimal debug format -/

#guard (repr (1.5 : AzBigExpFloat)).pretty == toHexString (X "1.5" 53)
#guard (repr (X "0.5" 5)).pretty == "0x0.80#5"
#guard (repr nan).pretty == "NaN"

/-! ## `toSci` with options -/

#guard toSci (X "0.3333333333333333" 53) == some "0.3333333333333333"
#guard toSci (X "0.3333333333333333" 53) { size := .precision 5 } == some "0.33333"
#guard toSci (X "0.3333333333333333" 53) { size := .precision 5, mode := .Ceiling } == some
    "0.33334"
#guard toSci one { size := .precision 3, format := { includeTrailingZeros := true } } == some "1.00"
#guard toSci (X "0.125" 3) { base := 2 } == some "0.001"
#guard toSci (X "255" 8) { base := 16 } == some "ff"
#guard toSci (X "1000000" 20) { size := .precision 2 } == some "1e6"
#guard toSci nan == some "NaN"
#guard toSci (infinity false) == some "-Infinity"
#guard toSci zero == some "0"
#guard toSci one { base := 1 } == none
