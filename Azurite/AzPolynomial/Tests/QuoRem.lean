/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.QuoRem

namespace Azurite.AzPolynomial

variable {K : Type _} [Field K] [DecidableEq K]

-- Basic: (x^2 + 2x + 1) / (x + 1) = (x + 1, 0)
#guard toChars (quo (parseAzPolynomial (R := AzRat) "x^2+2*x+1").get! (parseAzPolynomial (R := AzRat) "x+1").get!)
  == "x+1"
#guard toChars (rem (parseAzPolynomial (R := AzRat) "x^2+2*x+1").get! (parseAzPolynomial (R := AzRat) "x+1").get!)
  == "0"

-- With nonzero remainder: (x^2 + 1) / (x + 1) = (x - 1, 2)
#guard toChars (quo (parseAzPolynomial (R := AzRat) "x^2+1").get! (parseAzPolynomial (R := AzRat) "x+1").get!)
  == "x-1"
#guard toChars (rem (parseAzPolynomial (R := AzRat) "x^2+1").get! (parseAzPolynomial (R := AzRat) "x+1").get!)
  == "2"

-- Division by a constant: (3x^2 + 6x) / 3 = (x^2 + 2x, 0)
#guard toChars (quo (parseAzPolynomial (R := AzRat) "3*x^2+6*x").get! (parseAzPolynomial (R := AzRat) "3").get!)
  == "x^2+2*x"
#guard toChars (rem (parseAzPolynomial (R := AzRat) "3*x^2+6*x").get! (parseAzPolynomial (R := AzRat) "3").get!)
  == "0"

-- deg P < deg Q: (x + 1) / (x^2 + 1) = (0, x + 1)
#guard toChars (quo (parseAzPolynomial (R := AzRat) "x+1").get! (parseAzPolynomial (R := AzRat) "x^2+1").get!)
  == "0"
#guard toChars (rem (parseAzPolynomial (R := AzRat) "x+1").get! (parseAzPolynomial (R := AzRat) "x^2+1").get!)
  == "x+1"

-- P = 0: 0 / (x + 1) = (0, 0)
#guard toChars (quo (0 : AzPolynomial AzRat) (parseAzPolynomial (R := AzRat) "x+1").get!)
  == "0"

-- Non-monic divisor: (2x^2 + 3x + 1) / (2x + 1) = (x + 1, 0)
#guard toChars (quo (parseAzPolynomial (R := AzRat) "2*x^2+3*x+1").get! (parseAzPolynomial (R := AzRat) "2*x+1").get!)
  == "x+1"
#guard toChars (rem (parseAzPolynomial (R := AzRat) "2*x^2+3*x+1").get! (parseAzPolynomial (R := AzRat) "2*x+1").get!)
  == "0"

#guard toChars (quo (parseAzPolynomial (R := AzRat) "x^3+1").get! (parseAzPolynomial (R := AzRat) "2*x^2+3*x+1").get!) == "1/2*x-3/4"
#guard toChars (rem (parseAzPolynomial (R := AzRat) "x^3+1").get! (parseAzPolynomial (R := AzRat) "2*x^2+3*x+1").get!) == "7/4*x+7/4"

end Azurite.AzPolynomial
