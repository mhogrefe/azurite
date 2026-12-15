/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Hypot
import Azurite.AzFloat.Conversion
import Azurite.AzRat.Parse

/-! Tests of the `AzFloat` hypotenuse: values, signed zeros, and the exponent range
`±(2^30 − 1)`. -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

/-- `2^e` at precision 1. -/
private def P (e : Int) : AzFloat := ofBig (AzBigExpFloat.powerOf2 (AzInt.ofInt e))

private def D (r : AzFloat × Ordering) : String × Ordering := (toString r.1, r.2)

private def Q (s : String) : AzRat := (AzRat.parse s).get!

private def E (x : AzFloat) : Option Int := x.exponent?.map AzInt.toInt

#guard D (hypotPrecRound (F "3") (F "-4") 10 .Nearest) == ("5.0", .eq)
#guard D (hypotPrecRound (F "1") (F "1") 10 .Floor) == ("1.414", .lt)
#guard toString (hypot (F "5") (F "12")) == "13.0"

-- zeros: the result is `+0` whatever the operand signs
#guard D (hypotPrecRound (-F "0") (-F "0") 10 .Floor) == ("0.0", .eq)
#guard D (hypotPrecRound (-F "0") (F "-1.5") 10 .Nearest) == ("1.5", .eq)

-- special values
#guard D (hypotPrecRound (-P 1073741823) (F "1") 10 .Nearest) == ("Infinity", .eq)

-- `2^1073741822 · √2` stays in range (exponent `2^30 − 1`)
#guard E (hypotPrecRound (P 1073741822) (P 1073741822) 10 .Nearest).1 == some 1073741823
-- `1.5 · √2 · 2^1073741822` overflows: `+∞` to nearest, the largest value toward zero
#guard D (hypotPrecRound (F "1.5" * P 1073741822) (F "1.5" * P 1073741822) 10 .Nearest)
  == ("Infinity", .gt)
#guard (hypotPrecRound (F "1.5" * P 1073741822) (F "1.5" * P 1073741822) 10 .Floor).1.isFinite
-- the smallest exponent is kept
#guard E (hypotPrecRound (P (-1073741824)) (F "0") 10 .Nearest).1 == some (-1073741823)

-- rational arguments
#guard D (hypotRatPrecRound (Q "3/7") (Q "-4/7") 10 .Nearest) == ("0.714", .lt)
#guard D (hypotRatPrecRound (Q "0") (Q "0") 10 .Floor) == ("0.0", .eq)
#guard D (hypotFloatRatPrecRound (-F "0") (Q "-5/2") 10 .Nearest) == ("2.5", .eq)
#guard D (hypotRatFloatPrecRound (Q "12") (F "-5") 10 .Nearest) == ("13.0", .eq)
#guard D (hypotFloatRatPrecRound (-P 1073741823) (Q "1/3") 10 .Nearest) == ("Infinity", .eq)
-- a float at the top of the range with a small rational stays in range (far case)
#guard E (hypotFloatRatPrecRound (F "1.5" * P 1073741822) (Q "1/3") 10 .Nearest).1
  == some 1073741823
-- a float at the bottom of the range with an ordinary rational (far-below shortcut)
#guard D (hypotFloatRatPrecRound (P (-1073741824)) (Q "1/3") 10 .Floor) == ("0.333", .lt)
#guard D (hypotFloatRatPrecRound (P (-1073741824)) (Q "1/3") 10 .Ceiling) == ("0.3335", .gt)
#guard D (hypotRatFloatPrecRound (Q "-1/3") (-P (-1073741824)) 10 .Nearest) == ("0.3335", .gt)

end Azurite.AzFloat
