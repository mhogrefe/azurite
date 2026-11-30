/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Expand

/-! Tests of `Azurite.AzPolynomial.Expand`. -/

namespace Azurite.AzPolynomial

section Tests

-- x − 2 (root 2) expanded by 2: x² − 2 (roots ±√2)
#guard toChars ((parseAzPolynomial (R := AzInt) "x-2").get!.expand 2)
    == "x^2-2"

-- (x−1)(x−2) expanded by 3: roots are the cube roots of 1 and 2
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-3*x+2").get!.expand 3)
    == "x^6-3*x^3+2"

-- n = 1 is the identity
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+x+1").get!.expand 1)
    == "x^2+x+1"

-- Constants unchanged
#guard toChars ((parseAzPolynomial (R := AzInt) "7").get!.expand 5)
    == "7"

-- Zero unchanged
#guard toChars ((0 : AzPolynomial AzInt).expand 3) == "0"

-- n = 0 degenerates to C (P(1)) — here P(1) = 0 and P(1) = 3 respectively
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-3*x+2").get!.expand 0) == "0"
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2-3*x+5").get!.expand 0)
    == "3"

end Tests

end Azurite.AzPolynomial
