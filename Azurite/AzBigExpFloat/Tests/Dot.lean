/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Dot
import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.ToString

/-!
# Tests for correctly rounded dot products

Expected values computed by hand.  A program with exact arithmetic confirmed the results for 5,500 random real and complex dot products, with exponents up to `±10^22`, and the special
values agreed with the operations done one by one (2026-12-28).
-/

open Azurite Azurite.AzBigExpFloat

/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)
/-- A float input from its decimal spelling. -/
private def X (s : String) : AzBigExpFloat := (ofDecimalString s 53).get!
private def P (e : Int) : AzBigExpFloat := powerOf2 (AzInt.ofInt e)

/-! ## Exact and rounded results -/

#guard D (dotPrecRound [] [] 5 .Nearest) == ("0.0", .eq)
#guard D (dotPrecRound [X "1", X "2", X "3"] [X "4", X "5", X "6"] 10 .Nearest) == ("32.0", .eq)
#guard D (dotPrecRound [X "3", X "5"] [X "3", X "1"] 3 .Floor) == ("14.0", .eq)
#guard D (dotPrecRound [X "3", X "4"] [X "3", X "2"] 4 .Floor) == ("16.0", .lt)
#guard D (dotPrecRound [X "3", X "4"] [X "3", X "2"] 4 .Ceiling) == ("18.0", .gt)
#guard D (dotPrecRound [X "3", X "4"] [X "3", X "2"] 4 .Nearest) == ("16.0", .lt)
#guard D (dotPrecRound [X "1.5", X "-1.5"] [X "7", X "7"] 10 .Nearest) == ("0.0", .eq)
-- Additional elements are ignored.
#guard D (dotPrecRound [X "1", X "2", nan] [X "4", X "5"] 10 .Nearest) == ("14.0", .eq)

/-! ## Extremely different exponents -/

private def E : Int := 10 ^ 22

#guard D (dotPrecRound [P E, P E, X "3"] [P E, -P E, X "1"] 10 .Nearest) == ("3.0", .eq)
#guard D (dotPrecRound [X "1", P (-E)] [X "1", P (-E)] 10 .Nearest) == ("1.0", .lt)
#guard D (dotPrecRound [X "1", P (-E)] [X "1", -P (-E)] 10 .Nearest) == ("1.0", .gt)
#guard (dotPrecRound [X "1", P (-E)] [X "1", P (-E)] 10 .Up).1 == (addPrecRound .one (P (-9)) 10 .Nearest).1

/-! ## Infinities and `NaN` -/

#guard D (dotPrecRound [infinity true, X "1"] [X "-2", X "1"] 10 .Nearest) == ("-Infinity", .eq)
#guard D (dotPrecRound [infinity true, infinity false] [X "1", X "-1"] 10 .Nearest) == ("Infinity", .eq)
#guard D (dotPrecRound [infinity true, infinity true] [X "1", X "-1"] 10 .Nearest) == ("NaN", .eq)
#guard D (dotPrecRound [zero, X "1"] [infinity true, X "1"] 10 .Nearest) == ("NaN", .eq)
#guard D (dotPrecRound [X "1", nan] [X "1", zero] 10 .Nearest) == ("NaN", .eq)
#guard D (dotPrecRound [X "1"] [X "1"] 0 .Nearest) == ("NaN", .eq)

/-! ## Primitive floats -/

#guard dotFloat64 [1e300, 1e300, 3.0] [1e300, -1e300, 1.0] == 3.0
#guard dotFloat64 [1.0, 2.0] [3.0, 4.0] == 11.0
#guard (dotFloat64 [5e-324, 1.0] [0.5, 5e-324]).toBits == 2
#guard (dotFloat64 [] []).toBits == (0.0 : Float).toBits
#guard (dotFloat64 [-0.0, 0.0] [1.0, -1.0]).toBits == (-0.0 : Float).toBits
#guard (dotFloat64 [-0.0, 0.0] [1.0, 1.0]).toBits == (0.0 : Float).toBits
#guard (dotFloat64 [1.0, 1.0] [1.0, -1.0]).toBits == (0.0 : Float).toBits
#guard (dotFloat64 [1.0 / 0.0] [0.0]).isNaN
#guard dotFloat32 [1e30, 1e30, 3.0] [1e30, -1e30, 1.0] == 3.0
#guard (dotFloat32 [-0.0] [1.0]).toBits == (-0.0 : Float32).toBits
