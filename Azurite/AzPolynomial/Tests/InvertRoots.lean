/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.InvertRoots

/-! Tests of `Azurite.AzPolynomial.InvertRoots`. -/

namespace Azurite.AzPolynomial

section Tests

-- (x−1)(x−2) = x² − 3x + 2 with roots 1, 2 becomes 2x² − 3x + 1 (roots 1, 1/2)
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-3*x+2").get!.invertRoots)
    == "2*x^2-3*x+1"

-- x(x−1): the root 0 is dropped, only 1/1 remains: −x + 1
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-x").get!.invertRoots)
    == "-x+1"

-- x³: all roots at 0, everything drops: the constant 1
#guard toChars ((parseAzPolynomial (R := AzInt) "x^3").get!.invertRoots)
    == "1"

-- Constants unchanged
#guard toChars ((parseAzPolynomial (R := AzInt) "7").get!.invertRoots)
    == "7"

-- Zero unchanged
#guard toChars ((0 : AzPolynomial AzInt).invertRoots) == "0"

-- Involution when the constant term is nonzero
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-3*x+2").get!.invertRoots.invertRoots)
    == "x^2-3*x+2"

end Tests

end Azurite.AzPolynomial
