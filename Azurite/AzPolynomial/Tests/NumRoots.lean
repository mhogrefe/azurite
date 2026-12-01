/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.NumRoots

namespace Azurite.AzPolynomial

open Azurite.BPR (ExtendedPoint)

/-- `P = X² + 1` has no real roots. -/
private def P_no_roots : AzPolynomial AzRat := (parseAzPolynomial "x^2+1").get!

#guard numRoots P_no_roots = 0

/-- `P = X² − 1` has roots at `±1`. -/
private def P_two_roots : AzPolynomial AzRat := (parseAzPolynomial "x^2-1").get!

#guard numRoots P_two_roots = 2
#guard numRootsOn P_two_roots (.finite 0) .posInf = 1

-- Integer-coefficient examples.
#guard numRootsInt ((parseAzPolynomial "x^4-5*x^2+4").get! : AzPolynomial AzInt) = 4
#guard numRootsInt ((parseAzPolynomial "x^2+1").get! : AzPolynomial AzInt) = 0

end Azurite.AzPolynomial
