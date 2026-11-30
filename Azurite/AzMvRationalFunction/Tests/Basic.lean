/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvRationalFunction.Basic

/-! Tests of `Azurite.AzMvRationalFunction.Basic`. -/

namespace Azurite

namespace AzMvRationalFunction

open Azurite.AzMvPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩

private def p2 (s : String) : AzMvPolynomial 2 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (XyzVar 2) s).getD 0

private def render (r : AzMvRationalFunction 2 .Degrevlex) : String × String × String :=
  (toString r.factor, r.num.toStrWith (XyzVar 2), r.den.toStrWith (XyzVar 2))

-- `2*x / 3`: factor `2/3`, num `x`, den `1` (content and sign into the factor)
#guard render (ofNumDen (p2 "2*x") (p2 "3")) == ("2/3", "x", "1")
-- reducing example: `(x²−y²)/(x−y)` normalizes to num `x+y`, den `1`, factor `1`
#guard render (ofNumDen (p2 "x^2-y^2") (p2 "x-y")) == ("1", "x+y", "1")
-- sign/content into the factor: `(-2x-2)/(4)` → factor `-1/2`, num `x+1`, den `1`
#guard render (ofNumDen (p2 "-2*x-2") (p2 "4")) == ("-1/2", "x+1", "1")
-- zero denominator is the zero function
#guard ofNumDen (p2 "2*x") 0 == 0
#guard ofNumDen (p2 "2*x") (p2 "0") == 0
-- zero numerator is the zero function
#guard ofNumDen (p2 "0") (p2 "x") == 0
-- conversions
#guard render (ofAzRat (AzRat.parse "3/4").get!) == ("3/4", "1", "1")
#guard render (ofAzInt (-5 : AzInt)) == ("-5", "1", "1")
#guard render (ofMvPolynomial (p2 "6*x+4*y")) == ("2", "3*x+2*y", "1")
-- 0 and 1 render as `0·1/1` and `1·1/1`
#guard render (0 : AzMvRationalFunction 2 .Degrevlex) == ("0", "1", "1")
#guard render (1 : AzMvRationalFunction 2 .Degrevlex) == ("1", "1", "1")

end Tests

end AzMvRationalFunction

end Azurite
