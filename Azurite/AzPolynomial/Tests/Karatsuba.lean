/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Karatsuba

namespace Azurite.AzPolynomial

variable {R : Type _} [Ring R] [DecidableEq R]

-- Basic correctness tests
#guard toChars (mulKaratsuba (parseAzPolynomial (R := AzInt) "x+1").get! (parseAzPolynomial (R := AzInt) "x+2").get!)
    == "x^2+3*x+2"

#guard toChars (mulKaratsuba (parseAzPolynomial (R := AzInt) "2*x^2+x").get! (parseAzPolynomial (R := AzInt) "x-1").get!)
    == "2*x^3-x^2-x"

#guard toChars (mulKaratsuba (0 : AzPolynomial AzInt) (parseAzPolynomial (R := AzInt) "x^2+1").get!) == "0"

#guard toChars (mulKaratsuba (parseAzPolynomial (R := AzInt) "3").get! (parseAzPolynomial (R := AzInt) "4").get!)
    == "12"

-- Consistency with mulBasecaseFold
#guard toChars (mulKaratsuba (parseAzPolynomial (R := AzInt) "x+1").get! (parseAzPolynomial (R := AzInt) "x+2").get!)
    == toChars (mulBasecaseFold (parseAzPolynomial (R := AzInt) "x+1").get! (parseAzPolynomial (R := AzInt) "x+2").get!)

#guard toChars (mulKaratsuba (parseAzPolynomial (R := AzInt) "2*x^2+x").get! (parseAzPolynomial (R := AzInt) "x-1").get!)
    == toChars (mulBasecaseFold (parseAzPolynomial (R := AzInt) "2*x^2+x").get! (parseAzPolynomial (R := AzInt) "x-1").get!)

end Azurite.AzPolynomial
