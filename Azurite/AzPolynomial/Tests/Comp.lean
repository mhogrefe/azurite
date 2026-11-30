/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Comp

/-! Tests of `Azurite.AzPolynomial.Comp`. -/

namespace Azurite.AzPolynomial

section Tests

-- x² ∘ (x+1) = (x+1)² = x²+2x+1
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2").get!.comp (parseAzPolynomial (R := AzInt) "x+1").get!)
    == "x^2+2*x+1"

-- (2x+1) ∘ (x+1) = 2(x+1)+1 = 2x+3
#guard toChars ((parseAzPolynomial (R := AzInt) "2*x+1").get!.comp (parseAzPolynomial (R := AzInt) "x+1").get!)
    == "2*x+3"

-- x³ ∘ 2x = (2x)³ = 8x³
#guard toChars ((parseAzPolynomial (R := AzInt) "x^3").get!.comp (parseAzPolynomial (R := AzInt) "2*x").get!)
    == "8*x^3"

-- Identity: x ∘ g = g
#guard toChars ((parseAzPolynomial (R := AzInt) "x").get!.comp (parseAzPolynomial (R := AzInt) "x^2+1").get!)
    == "x^2+1"

-- Constant: 5 ∘ g = 5
#guard toChars ((parseAzPolynomial (R := AzInt) "5").get!.comp (parseAzPolynomial (R := AzInt) "x^10").get!)
    == "5"

-- Zero: 0 ∘ g = 0
#guard toChars ((0 : AzPolynomial AzInt).comp (parseAzPolynomial (R := AzInt) "x+1").get!) == "0"

-- g ∘ 0 = f(0) = constant term
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+3*x+7").get!.comp (0 : AzPolynomial AzInt))
    == "7"

-- (x+1)² ∘ (x-1) = ((x-1)+1)² = x²
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+2*x+1").get!.comp (parseAzPolynomial (R := AzInt) "x-1").get!)
    == "x^2"

end Tests

end Azurite.AzPolynomial
