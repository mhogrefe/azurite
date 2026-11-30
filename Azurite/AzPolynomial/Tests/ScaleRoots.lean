/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.ScaleRoots

/-! Tests of `Azurite.AzPolynomial.ScaleRoots`. -/

namespace Azurite.AzPolynomial

section Tests

-- roots ±1 scaled by 2: x² − 1 ↦ x² − 4 (b-powers keep the result monic)
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-1").get!.scaleRoots 2 1)
    == "x^2-4"

-- roots ±1 scaled by 1/2: x² − 1 ↦ 4x² − 1 (roots ±1/2)
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-1").get!.scaleRoots 1 2)
    == "4*x^2-1"

-- root 2 scaled by 3/2: x − 2 ↦ 2x − 6 (root 3)
#guard toChars ((parseAzPolynomial (R := AzInt) "x-2").get!.scaleRoots 3 2)
    == "2*x-6"

-- roots scaled by 0: all roots collapse to 0, degree preserved
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-1").get!.scaleRoots 0 1)
    == "x^2"

-- denominator 0 (degenerate): only the constant term survives; normalize
-- strips the vanished leading coefficients
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-1").get!.scaleRoots 1 0)
    == "-1"

-- scaling by 1/1 is the identity
#guard toChars ((parseAzPolynomial (R := AzInt) "x^3-2*x+7").get!.scaleRoots 1 1)
    == "x^3-2*x+7"

-- zero polynomial
#guard toChars ((0 : AzPolynomial AzInt).scaleRoots 5 3) == "0"

end Tests

end Azurite.AzPolynomial
