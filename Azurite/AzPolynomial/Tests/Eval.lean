/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Eval

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R]

#guard (parseAzPolynomial (R := AzInt) "3*x^4-x^2+1").get!.eval 2 == 45
#guard (parseAzPolynomial (R := AzInt) "3*x^4-x^2+1").get!.eval 0 == 1
#guard (parseAzPolynomial (R := AzInt) "3*x^4+x^3+8*x^2+2*x+1").get!.eval 10 == 31821

-- P = 3x^2 + 2x + 1, b = 5, c = 2
-- c^2 * P(5/2) = 4 * (75/4 + 5 + 1) = 99
-- ∑ a_k b^k c^{p-k} = 1·1·4 + 2·5·2 + 3·25·1 = 4 + 20 + 75 = 99
#guard (parseAzPolynomial (R := AzInt) "3*x^2+2*x+1").get!.evalSpecial 5 2 == 99

-- c = 1 recovers ordinary eval
#guard (parseAzPolynomial (R := AzInt) "3*x^4-x^2+1").get!.evalSpecial 2 1 == 45

-- P = x^2 + 1, b = 3, c = 2: c^2(9/4 + 1) = 13
#guard (parseAzPolynomial (R := AzInt) "x^2+1").get!.evalSpecial 3 2 == 13

-- c = 0 gives a_p * b^p
-- P = 2x^2 + x + 3, b = 5, c = 0: 2·25 = 50
#guard (parseAzPolynomial (R := AzInt) "2*x^2+x+3").get!.evalSpecial 5 0 == 50

end Azurite.AzPolynomial
