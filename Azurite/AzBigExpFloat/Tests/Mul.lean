/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.HexString
import Azurite.AzBigExpFloat.Mul
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.ToString
import Azurite.AzRat.Parse

/-!
# Tests for multiplication and squaring

Expected values computed by hand (the exact product, then rounding), shown as the decimal output
of the result (`D`: the decimal and the comparison tag).  `H` is the exact hexadecimal rendering.
-/

open Azurite Azurite.AzBigExpFloat


/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!

private def H (x : AzBigExpFloat) : String := toHexString x

private def M (x y : AzBigExpFloat) (p : Nat) (m : RoundingMode := .Nearest) : AzBigExpFloat × Ordering :=
  mulPrecRound x y p m

private def Sq (x : AzBigExpFloat) (p : Nat) (m : RoundingMode := .Nearest) : AzBigExpFloat × Ordering :=
  sqrPrecRound x p m
/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

/-! ## Multiplication -/

#guard D (M one one 1) == ("1.0", .eq)
#guard D (M two two 5) == ("4.0", .eq)
#guard D (M (X "3" 2) (X "3" 2) 4) == ("9.0", .eq)
#guard D (M (X "3" 2) (X "3" 2) 2) == ("8.0", .lt)  -- 9 → 8
#guard D (M (X "3" 2) (X "5" 3) 3) == ("16.0", .gt)  -- 15 tie → 16
#guard D (M (X "3" 2) (X "5" 3) 3 .Floor) == ("14.0", .lt)
#guard D (M (X "0.3333333333333333" 53) (X "3" 2) 53) == ("1.0", .gt)  -- (2^54−1)/2^54 tie
#guard D (M (X "0.3333333333333333" 53) (X "3" 2) 53 .Floor) == ("0.9999999999999999", .lt)
#guard D (M negOne (X "3" 2) 2) == ("-3.0", .eq)
#guard D (M negOne negOne 1) == ("1.0", .eq)
#guard D (M (one <<< 1000) (one >>> 999) 1) == ("2.0", .eq)
#guard D (M nan one 5) == ("NaN", .eq)
#guard D (M one nan 5) == ("NaN", .eq)
#guard D (M (infinity true) (infinity false) 5) == ("-Infinity", .eq)
#guard D (M (infinity false) (infinity false) 5) == ("Infinity", .eq)
#guard D (M (infinity true) zero 5) == ("NaN", .eq)
#guard D (M zero (infinity false) 5) == ("NaN", .eq)
#guard D (M (infinity false) negOne 5) == ("Infinity", .eq)
#guard D (M (X "0.3333333333333333" 53) (infinity false) 5) == ("-Infinity", .eq)
#guard D (M zero (X "0.3333333333333333" 53) 5) == ("0.0", .eq)
#guard D (M (X "0.3333333333333333" 53) zero 5) == ("0.0", .eq)
#guard D (M zero zero 5) == ("0.0", .eq)

/-! ## Squaring -/

#guard D (Sq (X "3" 2) 4) == ("9.0", .eq)
#guard D (Sq (X "3" 2) 2) == ("8.0", .lt)
#guard D (Sq (X "3" 2) 2 .Ceiling) == ("12.0", .gt)
#guard D (Sq negOne 1) == ("1.0", .eq)
#guard (Sq (X "-0.3333333333333333" 53) 53)
  == (M (X "-0.3333333333333333" 53) (X "-0.3333333333333333" 53) 53)
#guard D (Sq (one >>> 500) 1) == ("9.0e-302", .eq)
#guard D (Sq (infinity false) 3) == ("Infinity", .eq)
#guard D (Sq zero 3) == ("0.0", .eq)
#guard D (Sq nan 3) == ("NaN", .eq)

/-! ## Instances -/

#guard toString (two * two) == "4.0"
#guard toString ((X "3" 2) * (X "5" 3)) == "15.0" -- exact
-- exact, 106 bits
#guard toString (X "0.1" 53 * X "0.1" 53) == "0.0100000000000000011102230246251566"
-- `sqr` is exact (Malachite's `Square` for `BigExponentFloat`): the square has twice the bits.
#guard toString (sqr (X "0.1" 53)) == "0.0100000000000000011102230246251566"
#guard toString (sqr (X "-0.3333333333333333" 53)) == "0.11111111111111109877529972638715"
#guard toHexString (sqr (X "3" 2)) == "0x9.0#4"
