/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.Hypot
import Azurite.AzBigExpFloat.ToString
import Azurite.AzBigExpFloat.OfString

/-!
# Tests for the hypotenuse

Expected values from exact rational arithmetic (the exact square compared with squares of
candidate results), shown as decimal output or as exactly representable decimal inputs.
-/

open Azurite Azurite.AzBigExpFloat

/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!

private def R (x y : AzBigExpFloat) (p : Nat) (m : RoundingMode := .Nearest) :
    AzBigExpFloat × Ordering :=
  hypotPrecRound x y p m

/-! ## Exact and near cases -/

#guard D (R (X "3" 2) (X "4" 3) 10) == ("5.0", .eq)
#guard D (R (X "-5" 3) (X "12" 4) 10) == ("13.0", .eq)
#guard D (R (X "0.3" 53) (X "0.4" 53) 53) == ("0.5", .lt)
#guard D (R one one 53) == ("1.4142135623730951", .gt)
#guard D (R one one 53 .Floor) == ("1.414213562373095", .lt)
#guard D (R one negOne 1) == ("1.0", .lt)
#guard D (R one negOne 1 .Ceiling) == ("2.0", .gt)

/-! ## Around the near/far threshold: `hypot(1, 2^−30)`, `1 + 2^−61 − …` -/

-- far case at 53 bits (`2 · 30 ≥ 53 + 2`)
#guard R one (X "1" 53 >>> 30) 53 == (X "1" 53, .lt)
#guard R one (X "1" 53 >>> 30) 53 .Floor == (X "1" 53, .lt)
#guard R one (X "1" 53 >>> 30) 53 .Ceiling
  == (X "1.0000000000000002220446049250313080847263336181640625" 53, .gt)
-- near case at 70 bits (`2 · 30 < 70 + 2`)
#guard R one (X "1" 53 >>> 30) 70
  == (X "1.0000000000000000004336808689942017736029811203479766845703125" 70, .gt)
#guard R one (X "1" 53 >>> 30) 70 .Ceiling
  == (X "1.0000000000000000004336808689942017736029811203479766845703125" 70, .gt)
#guard R one (X "1" 53 >>> 30) 70 .Floor
  == (X "1.000000000000000000431986803099693172924844475346617400646209716796875" 70, .lt)

/-! ## Huge exponent gaps: the cost is bounded by the precisions -/

#guard R (X "1" 53 <<< 1000000) negOne 53 == (X "1" 53 <<< 1000000, .lt)
#guard R negOne (X "1" 53 <<< 1000000) 53 .Down == (X "1" 53 <<< 1000000, .lt)
#guard R (X "1" 53 <<< 1000000) one 53 .Up
  == (X "4503599627370497" 53 <<< (1000000 - 52), .gt)
#guard R (X "1" 53 >>> 1000000) (X "3" 53) 53 == (X "3" 53, .lt)

/-! ## Zeros and special values -/

#guard D (R zero zero 10) == ("0.0", .eq)
#guard D (R zero (X "-2.5" 53) 53) == ("2.5", .eq)
#guard D (R (X "-2.5" 53) zero 2) == ("2.0", .lt)
#guard D (R nan one 10) == ("NaN", .eq)
#guard D (R one nan 10) == ("NaN", .eq)
#guard D (R (infinity false) nan 10) == ("NaN", .eq)
#guard D (R (infinity false) one 10) == ("Infinity", .eq)
#guard D (R zero (infinity true) 10) == ("Infinity", .eq)
#guard toString (hypot (X "3" 53) (X "4" 53)) == "5.0"
