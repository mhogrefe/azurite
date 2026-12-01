/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.GathenGerhard.Chapter14.DistinctDegree

namespace Azurite

namespace GG

open Polynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] [DecidableEq F]

end GG

end Azurite

namespace Azurite

open ExhaustiveGenerator Azurite.AzPolynomial

private def p3 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 3)) :=
  (parseAzPolynomial s).get!

-- the degree-1 part: x(x+1) = x²+x
#guard toChars (p3 "x" * p3 "x+1") == "x^2+x"

-- the degree-2 part: (x²+1)(x²+x+2) = x⁴+x³+x+2 (the `3x²` term vanishes)
#guard toChars (p3 "x^2+1" * p3 "x^2+x+2") == "x^4+x^3+x+2"

-- the parts multiply to f
#guard toChars (p3 "x^2+x" * p3 "x^4+x^3+x+2")
  == toChars (p3 "x" * p3 "x+1" * p3 "x^2+1" * p3 "x^2+x+2")

-- the quadratics are irreducible: no zeros in `F_3` (degree `≤ 3` with no
-- roots forces irreducibility), the test points drawn from the exhaustive
-- field enumeration
#guard (firstN (AzZMod (AzNat.ofNat 3)) 3).all fun c =>
  ((p3 "x^2+1").eval c).val.toNat != 0
#guard (firstN (AzZMod (AzNat.ofNat 3)) 3).all fun c =>
  ((p3 "x^2+x+2").eval c).val.toNat != 0

-- while the linear factors and f itself of course do have roots
#guard ((firstN (AzZMod (AzNat.ofNat 3)) 3).all fun c =>
  ((p3 "x" * p3 "x+1" * p3 "x^2+1" * p3 "x^2+x+2").eval c).val.toNat != 0) == false

end Azurite
