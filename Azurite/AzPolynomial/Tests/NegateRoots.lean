/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.NegateRoots

/-! Tests of `Azurite.AzPolynomial.NegateRoots`. -/

namespace Azurite.AzPolynomial

section Tests

-- (x+1)(x+2) = x² + 3x + 2 with roots −1, −2 becomes (x−1)(x−2) = x² − 3x + 2
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+3*x+2").get!.negateRoots)
    == "x^2-3*x+2"

-- Odd degree flips the sign of the polynomial: x³ ↦ −x³
#guard toChars ((parseAzPolynomial (R := AzInt) "x^3").get!.negateRoots)
    == "-x^3"

-- Root 5 becomes root −5 (up to overall sign): x − 5 ↦ −x − 5
#guard toChars ((parseAzPolynomial (R := AzInt) "x-5").get!.negateRoots)
    == "-x-5"

-- Constants unchanged
#guard toChars ((parseAzPolynomial (R := AzInt) "7").get!.negateRoots)
    == "7"

-- Zero unchanged
#guard toChars ((0 : AzPolynomial AzInt).negateRoots) == "0"

-- Involution
#guard toChars ((parseAzPolynomial (R := AzInt) "x^4-2*x^3+x-11").get!.negateRoots.negateRoots)
    == "x^4-2*x^3+x-11"

end Tests

end Azurite.AzPolynomial
