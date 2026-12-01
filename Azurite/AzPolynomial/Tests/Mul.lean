/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Mul

open Polynomial

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R] [DecidableEq R]

-- Verify old implementation still works
#guard toChars (mulBasecaseList (parseAzPolynomial (R := AzInt) "x+1").get! (parseAzPolynomial (R := AzInt) "x+2").get!) == "x^2+3*x+2"

-- Verify fold implementation works
#guard toChars (mulBasecaseFold (parseAzPolynomial (R := AzInt) "x+1").get! (parseAzPolynomial (R := AzInt) "x+2").get!) == "x^2+3*x+2"

-- `AzPolynomial AzRat` round-trips through strings (rational coefficients render
-- as `"3/2"`, `-1` coefficients as `"-x"`).  (Relocated from `ParsableCoeff/AzRat`.)
#guard (parseAzPolynomial "3/2*x^2-1/3*x+5" :
    Option (AzPolynomial AzRat)).map toChars == some "3/2*x^2-1/3*x+5"
#guard (parseAzPolynomial "x^2-x-1/2" :
    Option (AzPolynomial AzRat)).map toChars == some "x^2-x-1/2"

end Azurite.AzPolynomial
