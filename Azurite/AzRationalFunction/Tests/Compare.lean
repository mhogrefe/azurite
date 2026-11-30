/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRationalFunction.Compare

/-! Tests of `Azurite.AzRationalFunction.Compare`. -/

namespace Azurite.AzRationalFunction

open Azurite.AzPolynomial

section Tests

private def rr (s : String) : AzRationalFunction := (parse s).get!

-- the canonical map preserves the `AzPolynomial` order
#guard rr "x" < rr "-5*x^2"
#guard rr "0" < rr "-3"
#guard rr "x^2+x+1" < rr "x^2+x+2"
#guard rr "-6*x-9" < rr "x^2"
-- polynomials (denominator 1) precede proper fractions
#guard rr "x^5" < rr "1/x"
-- fractions: denominator first, then numerator
#guard rr "1/x" < rr "1/(x+1)"
#guard rr "1/x" < rr "x^2/(x+1)"
#guard rr "(x-1)/(x+1)" < rr "x/(x+1)"
#guard compare (rr "2*x/4") (rr "x/2") == .eq
#guard (0 : AzRationalFunction) < 1

end Tests

end Azurite.AzRationalFunction
