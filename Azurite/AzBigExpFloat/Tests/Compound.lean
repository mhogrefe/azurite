/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.Compound
import Azurite.AzBigExpFloat.ToString
import Azurite.AzBigExpFloat.OfString

/-!
# Tests for the compound function `(1 + x)^n`

Expected values from exact rational arithmetic, given as exactly representable decimal inputs or
as decimal output.
-/

open Azurite Azurite.AzBigExpFloat

/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!

private def R (x : AzBigExpFloat) (n : Int) (p : Nat) (m : RoundingMode := .Nearest) :
    AzBigExpFloat × Ordering :=
  compoundPrecRound x (AzInt.ofInt n) p m

/-! ## Malachite's examples and ordinary values -/

#guard D (R (X "3" 2) 2 10) == ("16.0", .eq)
#guard R (X "2" 2) (-2) 10 .Floor == (X "0.111083984375" 10, .lt)
#guard R (X "2" 2) (-2) 10 .Ceiling == (X "0.1112060546875" 10, .gt)
-- `1.05^30` with the double nearest to `0.05`
#guard R (X "0.05" 53) 30 53 == (X "4.32194237515066248533912585116922855377197265625" 53, .gt)
#guard D (R (X "0.75" 2) 5 4 .Floor) == ("16.0", .lt)
#guard R (X "-1" 53 >>> 20) (-7) 53 == (X "1.00000667574568069539964199066162109375" 53, .lt)
-- far from one: `(1 + 2^1000)^(±2)`
#guard R (X "1" 53 <<< 1000) 2 53 == (X "1" 53 <<< 2000, .lt)
#guard R (X "1" 53 <<< 1000) (-2) 53 == (X "1" 53 >>> 2000, .gt)

/-! ## Around the near-one threshold -/

-- `(1 + 2^−60)^3`: near one at 53 bits, through the exact `1 + x` at 60 bits
#guard R (X "1" 53 >>> 60) 3 53 == (X "1" 53, .lt)
#guard R (X "1" 53 >>> 60) 3 53 .Ceiling
  == (X "1.0000000000000002220446049250313080847263336181640625" 53, .gt)
#guard R (X "1" 53 >>> 60) 3 60
  == (X "1.0000000000000000034694469519536141888238489627838134765625" 60, .gt)
#guard R (X "1" 53 >>> 60) 3 60 .Floor
  == (X "1.00000000000000000173472347597680709441192448139190673828125" 60, .lt)
-- the four sign combinations near one
#guard R (X "-1" 53 >>> 60) (-3) 53 == (X "1" 53, .lt)
#guard R (X "-1" 53 >>> 60) (-3) 53 .Ceiling
  == (X "1.0000000000000002220446049250313080847263336181640625" 53, .gt)
#guard R (X "1" 53 >>> 60) (-3) 53 == (X "1" 53, .gt)
#guard R (X "1" 53 >>> 60) (-3) 53 .Floor
  == (X "0.99999999999999988897769753748434595763683319091796875" 53, .lt)
#guard R (X "-1" 53 >>> 60) 3 53 .Floor
  == (X "0.99999999999999988897769753748434595763683319091796875" 53, .lt)
-- a tiny `x` is never added to `1` exactly
#guard R (X "1" 53 >>> 1000000) 1000 53 .Up
  == (X "1.0000000000000002220446049250313080847263336181640625" 53, .gt)
#guard R (X "-1" 53 >>> 1000000) 1000 53 .Down
  == (X "0.99999999999999988897769753748434595763683319091796875" 53, .lt)

/-! ## Special values -/

#guard D (R nan 0 10) == ("1.0", .eq)
#guard D (R nan 3 10) == ("NaN", .eq)
#guard D (R (infinity false) 0 10) == ("NaN", .eq)
#guard D (R (infinity true) 0 10) == ("1.0", .eq)
#guard D (R (infinity true) 2 10) == ("Infinity", .eq)
#guard D (R (infinity true) (-2) 10) == ("0.0", .eq)
#guard D (R zero (-5) 10) == ("1.0", .eq)
#guard D (R (X "-1.5" 10) 0 10) == ("NaN", .eq)
#guard D (R (X "-1.5" 10) 2 10) == ("NaN", .eq)
#guard D (R negOne 0 10) == ("1.0", .eq)
#guard D (R negOne 3 10) == ("0.0", .eq)
#guard D (R negOne (-3) 10) == ("Infinity", .eq)
#guard D (R (X "-0.5" 10) 0 10) == ("1.0", .eq)
#guard toString (compound (X "0.5" 53) (AzInt.ofInt 2)) == "2.25"
