/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Dot
import Azurite.AzFloat.Conversion

/-!
# Tests for dot products on `AzFloat`

Signs of zeros and the ends of the exponent range.  Finite values in range are tested in `AzBigExpFloat/Tests/Dot.lean`.
-/

open Azurite Azurite.AzFloat

private def F (n : Int) : AzFloat := .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt n))
/-- `2^e`. -/
private def P (e : Int) : AzFloat := .ofBig (AzBigExpFloat.powerOf2 (AzInt.ofInt e))
private def nz : AzFloat := .zero false
/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzFloat × Ordering) : String × Ordering := (toString r.1, r.2)

/-! ## Signs of zeros -/

#guard D (dotPrecRound [] [] 10 .Floor) == ("0.0", .eq)
#guard D (dotPrecRound [nz] [F 1] 10 .Nearest) == ("-0.0", .eq)
#guard D (dotPrecRound [nz, 0] [F 1, F (-2)] 10 .Nearest) == ("-0.0", .eq)
#guard D (dotPrecRound [nz, 0] [F 1, F 2] 10 .Nearest) == ("0.0", .eq)
#guard D (dotPrecRound [nz, 0] [F 1, F 2] 10 .Floor) == ("-0.0", .eq)
#guard D (dotPrecRound [0, nz] [F 1, F (-2)] 10 .Floor) == ("0.0", .eq)
#guard D (dotPrecRound [F 1, F 1] [F 3, F (-3)] 10 .Nearest) == ("0.0", .eq)
#guard D (dotPrecRound [F 1, F 1] [F 3, F (-3)] 10 .Floor) == ("-0.0", .eq)

/-! ## The exponent range -/

#guard D (dotPrecRound [F 1, F 2, F 3] [F 4, F 5, F 6] 10 .Nearest) == ("32.0", .eq)
-- The products are beyond the range, but the sum is not.
#guard D (dotPrecRound [P 1000000000, P 1000000000, F 3] [P 1000000000, -P 1000000000, F 1] 10 .Nearest) == ("3.0", .eq)
#guard D (dotPrecRound [P 1000000000] [P 1000000000] 10 .Nearest) == ("Infinity", .gt)
#guard D (dotPrecRound [P 1000000000] [-P 1000000000] 10 .Nearest) == ("-Infinity", .lt)
#guard D (dotPrecRound [P (-1000000000)] [-P (-1000000000)] 10 .Nearest) == ("-0.0", .gt)
#guard D (dotPrecRound [P (-1000000000)] [P (-1000000000)] 10 .Down) == ("0.0", .lt)

/-! ## Infinities and `NaN` -/

#guard D (dotPrecRound [.infinity true, F 1] [F (-2), F 1] 10 .Nearest) == ("-Infinity", .eq)
#guard D (dotPrecRound [.infinity true, .infinity true] [F 1, F (-1)] 10 .Nearest) == ("NaN", .eq)
#guard D (dotPrecRound [nz, F 1] [.infinity true, F 1] 10 .Nearest) == ("NaN", .eq)
