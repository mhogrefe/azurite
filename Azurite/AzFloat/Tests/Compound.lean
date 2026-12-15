/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Compound
import Azurite.AzRat.Parse
import Azurite.AzFloat.Conversion

/-! Tests of the `AzFloat` compound function: values, signed zeros, and the exponent range
`±(2^30 − 1)`. -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

private def D (r : AzFloat × Ordering) : String × Ordering := (toString r.1, r.2)

private def I (n : Int) : AzInt := AzInt.ofInt n

#guard D (compoundPrecRound (F "3") (I 2) 10 .Nearest) == ("16.0", .eq)
#guard D (compoundPrecRound (F "2") (I (-2)) 10 .Floor) == ("0.1111", .lt)
#guard toString (compound (F "0.5") (I 2)) == "2.25"

-- signed zeros: `(1 ± 0)^n = 1`, and a zero result is `+0`
#guard D (compoundPrecRound (-F "0") (I (-3)) 10 .Nearest) == ("1.0", .eq)
#guard D (compoundPrecRound (F "-1") (I 3) 10 .Floor) == ("0.0", .eq)
#guard D (compoundPrecRound (F "-1") (I (-3)) 10 .Floor) == ("Infinity", .eq)

-- overflow: `2^(2^30)` is out of range
#guard D (compoundPrecRound (F "1") (I 1073741824) 10 .Nearest) == ("Infinity", .gt)
#guard (compoundPrecRound (F "1") (I 1073741824) 10 .Floor).1.isFinite
-- `2^(2^30 − 2)` is in range
#guard (compoundPrecRound (F "1") (I 1073741822) 10 .Nearest).1.isFinite
-- underflow: `2^(−2^31)` is below the range
#guard D (compoundPrecRound (F "1") (I (-2147483648)) 10 .Floor) == ("0.0", .lt)
#guard (compoundPrecRound (F "1") (I (-2147483648)) 10 .Ceiling).1.isFinite

-- the rational compound function
private def Q (s : String) : AzRat := (AzRat.parse s).get!

#guard D (compoundRatPrecRound (Q "1/2") (I 2) 10 .Nearest) == ("2.25", .eq)
#guard D (compoundRatPrecRound (Q "-1") (I (-1)) 10 .Nearest) == ("Infinity", .eq)
#guard D (compoundRatPrecRound (Q "-1") (I 1) 10 .Nearest) == ("0.0", .eq)
#guard D (compoundRatPrecRound (Q "-2") (I 1) 10 .Nearest) == ("NaN", .eq)
#guard toString (compoundRat (Q "1/2") (I 2) 53) == "2.25"
-- overflow and underflow of the exponent range
#guard D (compoundRatPrecRound (Q "1") (I 1073741824) 10 .Nearest) == ("Infinity", .gt)
#guard D (compoundRatPrecRound (Q "1") (I (-2147483648)) 10 .Floor) == ("0.0", .lt)

end Azurite.AzFloat
