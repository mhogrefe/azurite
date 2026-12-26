/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.ToString
import Azurite.AzComplexFloat.Arith

/-!
# Tests for the strings, constants, exact operations and operators of the complex floats
-/

open Azurite

private def R (s : String) : Option String := (AzComplexFloat.ofDecimalString s 53).map toString
private def B (s : String) : Option String := (AzComplexBigExpFloat.ofDecimalString s 53).map toString
private def Z (s : String) : AzComplexFloat := (AzComplexFloat.ofDecimalString s 53).get!

/-! ## Round trips -/

#guard ["0.0", "1.5", "-2.0i", "1.5-2.0i", "1.5+2.0i", "1.0i", "-1.0i", "NaN", "NaN+NaN*i", "1.5+NaN*i",
  "Infinity*i", "-Infinity*i", "1.0-Infinity*i", "Infinity+Infinity*i", "1.0e100-1.0e-100i",
  "1.0e-100+1.0e100i"].all fun s => R s == some s && B s == some s

/-! ## Signed zeros are kept by `AzComplexFloat` only -/

#guard ["1.5-0.0i", "-0.0", "-0.0i", "-0.0-0.0i", "-0.0+2.0i", "NaN-0.0i"].all fun s => R s == some s
#guard B "1.5-0.0i" == some "1.5"
#guard B "-0.0" == some "0.0"

/-! ## Other spellings -/

#guard R "i" == some "1.0i"
#guard R "-i" == some "-1.0i"
#guard R "2+i" == some "2.0+1.0i"
#guard R "2-3i" == some "2.0-3.0i"
#guard R "2-3*i" == some "2.0-3.0i"
#guard R "1e3-1e-3i" == some "1.0e3-0.001i"
#guard R "1.5+-2i" == none
#guard R "" == none
#guard R "x" == none
#guard R "1.5+xi" == none

/-! ## The parts are rounded independently -/

#guard (AzComplexFloat.ofDecimalStringRound "0.1-0.1i" 53 4 .Floor .Ceiling).map
  (fun r => (toString r.1.re, r.1.im.precision?, r.2.1, r.2.2)) == some ("0.09999999999999999", some 4, .lt, .gt)

/-! ## Constants and exact operations -/

#guard toString AzComplexFloat.zero == "0.0"
#guard toString AzComplexFloat.one == "1.0"
#guard toString AzComplexFloat.i == "1.0i"
#guard toString AzComplexFloat.nan == "NaN+NaN*i"
#guard toString (AzComplexFloat.ofFloat (-.posZero)) == "-0.0"
#guard toString (-Z "1.5") == "-1.5-0.0i"
#guard toString (Z "1.5+2i").conj == "1.5-2.0i"
#guard toString (Z "1.5").conj == "1.5-0.0i"
#guard toString (Z "1.5+2i").mulI == "-2.0+1.5i"
#guard toString (Z "1.5+2i").divI == "2.0-1.5i"
#guard (Z "1.5-0.0i").eqIEEE (Z "1.5")
#guard Z "1.5-0.0i" != Z "1.5"
#guard !(Z "NaN").eqIEEE (Z "NaN")

/-! ## Operators -/

#guard toString (Z "0.1+0.2i" + Z "0.2-0.2i") == "0.30000000000000004"
#guard toString (Z "0.1+0.2i" - Z "0.2+0.2i") == "-0.1"
#guard toString (Z "1.5+2i" * Z "2-i") == "5.0+2.5i"
#guard toString (Z "5+2.5i" / Z "2-i") == "1.5+2.0i"
#guard toString (Z "1.5+2i").sqr == "-1.75+6.0i"
#guard toString (Z "3+4i").absSquared == "25.0"
#guard (Z "3+4i" + ⟨.posZero, (AzFloat.ofDecimalString "1" 80).get!⟩).im.precision? == some 80
#guard ((Z "3+4i") * ⟨.posZero, (AzFloat.ofDecimalString "1" 80).get!⟩).re.precision? == some 80
