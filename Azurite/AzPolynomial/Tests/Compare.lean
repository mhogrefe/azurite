/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Compare

/-! Tests of `Azurite.AzPolynomial.Compare`. -/

namespace Azurite.AzPolynomial

section Tests

private def pp (s : String) : AzPolynomial AzInt := (parseAzPolynomial s).get!
private def pq (s : String) : AzPolynomial AzRat := (parseAzPolynomial s).get!

-- degree dominates, regardless of signs
#guard pp "x" < pp "-5*x^2"
#guard pp "0" < pp "-3"
#guard pp "7" < pp "x"
-- equal degree: top coefficient first …
#guard pp "2*x^2+100*x" < pp "3*x^2-100*x"
-- … then the next coefficients down
#guard pp "x^2+x+5" < pp "x^2+2*x-100"
#guard pp "x^2+x+1" < pp "x^2+x+2"
#guard compare (pp "x^2+x+1") (pp "x^2+x+1") == .eq
#guard pp "x^3-1" > pp "x^2+50*x"
-- over `AzRat` too
#guard pq "1/2*x+1/3" < pq "2/3*x"
#guard pq "0" < pq "-1/2"
-- sorting a list gives the canonical order
#guard ([pp "x^2", pp "0", pp "-x^3", pp "x^2-1", pp "5"].mergeSort (· ≤ ·)).map toChars
    == ["0", "5", "x^2-1", "x^2", "-x^3"]

end Tests

end Azurite.AzPolynomial
