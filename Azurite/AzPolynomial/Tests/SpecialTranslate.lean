/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.SpecialTranslate

/-! Tests of `Azurite.AzPolynomial.SpecialTranslate`. -/

namespace Azurite.AzPolynomial

section Tests

-- (x² + 1) shifted by 1/2: 2²·((x−1/2)² + 1) = 4x² − 4x + 5
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+1").get!.specialTranslate 1 2)
    == "4*x^2-4*x+5"

-- (2x − 3) shifted by −1/2: 2·(2(x+1/2) − 3) = 4x − 4
#guard toChars ((parseAzPolynomial (R := AzInt) "2*x-3").get!.specialTranslate (-1) 2)
    == "4*x-4"

-- c = 1 degenerates to plain translation: (x² + 1) shifted by 1 is x² − 2x + 2
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+1").get!.specialTranslate 1 1)
    == "x^2-2*x+2"

-- Constant: c⁰·P = P
#guard toChars ((parseAzPolynomial (R := AzInt) "5").get!.specialTranslate 1 2)
    == "5"

-- Zero polynomial: zero
#guard toChars ((0 : AzPolynomial AzInt).specialTranslate 3 2) == "0"

end Tests

end Azurite.AzPolynomial
