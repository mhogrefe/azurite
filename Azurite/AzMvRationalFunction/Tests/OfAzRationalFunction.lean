/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvRationalFunction.OfAzRationalFunction

/-! Tests of `Azurite.AzMvRationalFunction.OfAzRationalFunction`. -/

namespace Azurite

open Azurite.AzMvPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩

private def pu (s : String) : AzPolynomial AzInt :=
  (AzPolynomial.parseAzPolynomial (R := AzInt) s).get!

private def render2 (r : AzMvRationalFunction 2 .Degrevlex) : String × String × String :=
  (toString r.factor, r.num.toStrWith (XyzVar 2), r.den.toStrWith (XyzVar 2))

-- `(x-1)/2` lifted into variable `x₀`: factor `1/2`, num `x-1`, den `1`
#guard render2 ((AzRationalFunction.ofNumDen (pu "x-1") (pu "2")).toAzMvRationalFunction 0)
  == ("1/2", "x-1", "1")
-- `(2x²-2)/(x+1) = 2·(x-1)` lifted into variable `x₁`: factor `2`, num `y-1`, den `1`
#guard render2 ((AzRationalFunction.ofNumDen (pu "2*x^2-2") (pu "x+1")).toAzMvRationalFunction 1)
  == ("2", "y-1", "1")
-- the scalar factor is unchanged by the lift
#guard toString
    ((AzRationalFunction.ofNumDen (pu "x-1") (pu "2")).toAzMvRationalFunction (0 : Fin 2)).factor
  == "1/2"

end Tests

end Azurite
