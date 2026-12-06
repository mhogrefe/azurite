/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Ln
import Azurite.AzBigExpFloat.Ln2
import Azurite.AzBigExpFloat.LnRat
import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.ToString
import Azurite.AzBigExpFloat.OfString
import Azurite.AzRat.Parse

/-!
# Tests for `ln` of a rational

`ln (1/3) = −1.098612288668109691395245236922525704…`, `ln (22/7) = 1.145132304303002548373822…`,
`ln (3/2) = 0.405465108108164381978013115464349…`, `ln (123456789/1000) = 11.7236464871858809811…`.
-/

open Azurite Azurite.AzBigExpFloat

private def Q (s : String) : AzRat := (AzRat.parse s).get!
/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)
/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!

-- special values
#guard toString (lnRat (Q "0") 53) == "-Infinity"
#guard toString (lnRat (Q "-1") 53) == "NaN"
#guard toString (lnRat (Q "-1/3") 53) == "NaN"
#guard toString (lnRat (Q "1") 53) == "0.0"
#guard D (lnRatPrecRound (Q "1") 53 .Nearest) == ("0.0", .eq)

-- agreement with the float logarithm and the constant `ln 2`
#guard lnRat (Q "2") 53 == ln2 53
#guard lnRat (Q "2") 200 == ln2 200
#guard lnRat (Q "10") 53 == ln (X "10" 53)
#guard lnRat (Q "3/2") 53 == ln (X "1.5" 53)
#guard lnRat (Q "1/2") 53 == ln (X "0.5" 53)
#guard lnRatPrecRound (Q "10") 53 .Floor == lnPrecRound (X "10" 53) 53 .Floor

-- known values at 53 bits
#guard toString (lnRat (Q "1/3") 53) == "-1.0986122886681098"
#guard toString (lnRat (Q "22/7") 53) == "1.1451323043030026"
#guard toString (lnRat (Q "3/2") 53) == "0.4054651081081644"
#guard toString (lnRat (Q "123456789/1000") 53) == "11.723646487185881"
#guard toString (lnRat (Q "1/1000000000000") 53) == "-27.631021115928547"

-- directed rounding brackets the exact value
#guard (lnRatPrecRound (Q "22/7") 53 .Floor).2 == .lt
#guard (lnRatPrecRound (Q "22/7") 53 .Ceiling).2 == .gt
#guard (lnRatPrecRound (Q "22/7") 53 .Floor).1 != (lnRatPrecRound (Q "22/7") 53 .Ceiling).1

-- high precision
#guard toString (lnRat (Q "1/3") 200)
  == "-1.098612288668109691395245236922525704647490557822749451734695"
#guard toString (lnRat (Q "22/7") 200)
  == "1.145132304303002548373822955980126138260122258715811240879858"
#guard toString (lnRat (Q "123456789/1000") 200)
  == "11.72364648718588098113995898391011158691037737513408304708511"

-- precomputed constants: the same results
#guard lnRatWith (LnConsts.forPrecision 53) (Q "10") 53 == lnRat (Q "10") 53
#guard lnRatWith (LnConsts.forPrecision 53) (Q "1/3") 53 == lnRat (Q "1/3") 53
#guard lnRatWith (LnConsts.forPrecision 200) (Q "22/7") 200 == lnRat (Q "22/7") 200
#guard lnRatPrecRoundWith (LnConsts.forPrecision 53) (Q "10") 53 .Floor
  == lnRatPrecRound (Q "10") 53 .Floor
