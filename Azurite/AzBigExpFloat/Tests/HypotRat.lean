/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.HypotRat
import Azurite.AzBigExpFloat.ToString
import Azurite.AzBigExpFloat.OfString
import Azurite.AzRat.Parse
import Azurite.AzBigExpFloat.SqrtRat
import Azurite.AzBigExpFloat.HexString

/-!
# Tests for the hypotenuse with rational arguments

Expected values from exact rational arithmetic (the exact square compared with squares of
candidate results), given as exactly representable decimal inputs.
-/

open Azurite Azurite.AzBigExpFloat

private def Q (s : String) : AzRat := (AzRat.parse s).get!

/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!

/-- `√13 / 6` at 53 bits: nearest (above) and floor. -/
private def r13N : AzBigExpFloat := X "0.60092521257733155781721734456368722021579742431640625" 53
private def r13F : AzBigExpFloat := X "0.600925212577331446794914882048033177852630615234375" 53

/-- `1/3` at 53 bits: nearest (= floor, below) and ceiling. -/
private def t3N : AzBigExpFloat := X "0.333333333333333314829616256247390992939472198486328125" 53
private def t3C : AzBigExpFloat := X "0.33333333333333337034076748750521801412105560302734375" 53

/-! ## Two rationals -/

#guard D (hypotRatPrecRound (Q "3/7") (Q "-4/7") 53 .Nearest) == ("0.7142857142857143", .gt)
#guard hypotRatPrecRound (Q "3/7") (Q "-4/7") 20 .Floor
  == sqrtRatPrecRound (Q "25/49") 20 .Floor
#guard D (hypotRatPrecRound (Q "-3") (Q "4") 5 .Floor) == ("5.0", .eq)
#guard hypotRatPrecRound (Q "1/2") (Q "1/3") 53 .Nearest == (r13N, .gt)
#guard hypotRatPrecRound (Q "1/2") (Q "1/3") 53 .Floor == (r13F, .lt)
#guard hypotRatPrecRound (Q "1/3") (Q "-1/2") 10 .Ceiling == (X "0.6015625" 10, .gt)
#guard D (hypotRatPrecRound (Q "1/3") (Q "1/4") 53 .Nearest) == ("0.4166666666666667", .gt)
#guard D (hypotRatPrecRound (Q "0") (Q "0") 10 .Nearest) == ("0.0", .eq)
#guard hypotRatPrecRound (Q "0") (Q "-1/3") 53 .Nearest == (t3N, .lt)

/-! ## A float and a rational -/

#guard hypotFloatRatPrecRound (X "0.5" 53) (Q "1/3") 53 .Nearest == (r13N, .gt)
#guard hypotFloatRatPrecRound (X "-0.5" 53) (Q "-1/3") 53 .Floor == (r13F, .lt)
#guard hypotRatFloatPrecRound (Q "1/3") (X "0.5" 53) 53 .Nearest == (r13N, .gt)
#guard D (hypotFloatRatPrecRound (X "-2.5" 53) (Q "0") 2 .Nearest) == ("2.0", .lt)
#guard hypotFloatRatPrecRound zero (Q "-1/3") 53 .Nearest == (t3N, .lt)
-- a float far below the rational (exact path)
#guard hypotFloatRatPrecRound (X "1" 53 >>> 1000) (Q "1/3") 53 .Nearest == (t3N, .lt)
#guard hypotFloatRatPrecRound (X "1" 53 >>> 1000) (Q "1/3") 53 .Floor == (t3N, .lt)
#guard hypotFloatRatPrecRound (X "1" 53 >>> 1000) (Q "1/3") 53 .Ceiling == (t3C, .gt)
-- a float far above the rational (far case, no long arithmetic)
#guard hypotFloatRatPrecRound (X "1" 53 <<< 1000000) (Q "1/3") 53 .Nearest
  == (X "1" 53 <<< 1000000, .lt)
#guard hypotRatFloatPrecRound (Q "-1/3") (X "1" 53 <<< 1000000) 53 .Ceiling
  == (X "4503599627370497" 53 <<< (1000000 - 52), .gt)
-- special values
#guard D (hypotFloatRatPrecRound nan (Q "1/3") 10 .Nearest) == ("NaN", .eq)
#guard D (hypotFloatRatPrecRound (infinity false) (Q "1/3") 10 .Nearest) == ("Infinity", .eq)
#guard D (hypotRatFloatPrecRound (Q "1/3") (infinity true) 10 .Floor) == ("Infinity", .eq)
#guard toString (hypotRat (Q "5") (Q "12") 10) == "13.0"
#guard toString (hypotFloatRat (X "5" 10) (Q "12") 10) == "13.0"

/-! ## Far-below and far-above floats with huge exponents (shortcuts, no huge fractions) -/

/-- `2^(−10²⁰)` and `2^(10²⁰)`. -/
private def tiny : AzBigExpFloat := shiftRight (X "1" 10) (AzInt.ofInt (10 ^ 20))
private def huge : AzBigExpFloat := shiftLeft (X "1" 10) (AzInt.ofInt (10 ^ 20))

-- Malachite's check: `x = 2^(−10²⁰)`, `q = 1/3`, precision 10
#guard toHexString (hypotFloatRatPrecRound tiny (Q "1/3") 10 .Floor).1 == "0x0.554#10"
#guard toHexString (hypotFloatRatPrecRound tiny (Q "1/3") 10 .Ceiling).1 == "0x0.556#10"
#guard D (hypotFloatRatPrecRound tiny (Q "1/3") 10 .Floor) == ("0.333", .lt)
#guard D (hypotFloatRatPrecRound tiny (Q "1/3") 10 .Ceiling) == ("0.3335", .gt)
#guard D (hypotFloatRatPrecRound tiny (Q "1/3") 10 .Nearest) == ("0.3335", .gt)
#guard D (hypotRatFloatPrecRound (Q "-1/3") (-tiny) 10 .Floor) == ("0.333", .lt)
-- `|q|` itself a boundary: the result is `|q|`, just below the exact value
#guard D (hypotFloatRatPrecRound (-tiny) (Q "-7/2") 20 .Nearest) == ("3.5", .lt)
#guard (hypotFloatRatPrecRound tiny (Q "-7/2") 20 .Ceiling).2 == .gt
-- far above
#guard toHexString (hypotRatFloatPrecRound (Q "1/3") huge 10 .Floor).1 ==
  "0x1.000E+25000000000000000000#10"
#guard (hypotRatFloatPrecRound (Q "1/3") huge 10 .Floor).2 == .lt
