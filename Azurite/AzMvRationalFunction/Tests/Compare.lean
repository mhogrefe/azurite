/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvRationalFunction.Compare

/-! Tests of `Azurite.AzMvRationalFunction.Compare`. -/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩

private def r2 (s : String) : AzMvRationalFunction 2 .Degrevlex :=
  (parseStrWith (XyzVar 2) s).getD 0

-- the canonical map preserves the `AzMvPolynomial` order
#guard r2 "x" < r2 "-5*x^2"
#guard r2 "0" < r2 "-3"
#guard r2 "x^2+x+1" < r2 "x^2+x+2"
-- polynomials (denominator 1) precede proper fractions
#guard r2 "x^5" < r2 "1/x"
-- fractions: denominator first, then numerator
#guard r2 "1/x" < r2 "1/(x+1)"
#guard r2 "1/x" < r2 "x^2/(x+1)"
#guard compare (r2 "2*x/4") (r2 "x/2") == .eq
#guard (0 : AzMvRationalFunction 2 .Degrevlex) < 1

end Tests

end Azurite.AzMvRationalFunction
