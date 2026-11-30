/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvRationalFunction.Arithmetic

/-! Tests of `Azurite.AzMvRationalFunction.Arithmetic`. -/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩

private def r2 (s : String) : AzMvRationalFunction 2 .Degrevlex :=
  (parseStrWith (XyzVar 2) s).getD 0

private def render (r : AzMvRationalFunction 2 .Degrevlex) : String :=
  toStrWith (XyzVar 2) r

-- negation
#guard render (-(r2 "(x*y-1)/2")) == "(-x*y+1)/2"
#guard render (-(r2 "-3/4")) == "3/4"
#guard render (-(0 : AzMvRationalFunction 2 .Degrevlex)) == "0"
-- double negation is the identity
#guard -(-(r2 "(x^2+y^2)/(x-y)")) == r2 "(x^2+y^2)/(x-y)"
-- reciprocal: swap the parts
#guard render ((r2 "(x^2+y^2)/(x-y)")⁻¹) == "(x-y)/(x^2+y^2)"
#guard render ((r2 "-3/4")⁻¹) == "-4/3"
#guard render ((0 : AzMvRationalFunction 2 .Degrevlex)⁻¹) == "0"
#guard render ((r2 "3*x^2/(x+y)")⁻¹) == "(x+y)/(3*x^2)"
-- double reciprocal is the identity
#guard ((r2 "(x^2+y^2)/(x-y)")⁻¹)⁻¹ == r2 "(x^2+y^2)/(x-y)"
-- multiplication: cross-reduction, contents into the factor
#guard render (r2 "(x*y-1)/2" * r2 "4/(x*y-1)") == "2"
#guard render (r2 "(x^2-y^2)/(x+2*y)" * r2 "(x+2*y)/(x+y)") == "x-y"
#guard render (r2 "2*x/3" * r2 "3/(2*x)") == "1"
#guard render (r2 "x*y/2" * (0 : AzMvRationalFunction 2 .Degrevlex)) == "0"
#guard render (r2 "x*y/2" * (1 : AzMvRationalFunction 2 .Degrevlex)) == "x*y/2"
-- division
#guard render (r2 "(x^2-y^2)/2" / r2 "(x-y)/2") == "x+y"
#guard render (r2 "x*y/2" / r2 "x*y/2") == "1"
#guard render (r2 "x*y/2" / (0 : AzMvRationalFunction 2 .Degrevlex)) == "0"
#guard render (r2 "3/4" / r2 "x") == "3/(4*x)"
-- addition: coprime-denominator fast path
#guard render (r2 "(x-1)/2" + r2 "(x+1)/2") == "x"
#guard render (r2 "1/2" + r2 "1/3") == "5/6"
#guard render (r2 "x" + r2 "1/x") == "(x^2+1)/x"
-- addition: common-denominator-factor path
#guard render (r2 "1/x" + r2 "1/x^2") == "(x+1)/x^2"
#guard render (r2 "1/(x*y)" + r2 "1/(x*y)") == "2/(x*y)"
#guard render (r2 "1/(x-y)" + r2 "1/(x+y)") == "2*x/(x^2-y^2)"
-- cancellation to zero and identities
#guard (r2 "(x^2+y^2)/(x-y)" + (-(r2 "(x^2+y^2)/(x-y)"))) == 0
#guard render (r2 "x*y/2" + (0 : AzMvRationalFunction 2 .Degrevlex)) == "x*y/2"
#guard render ((0 : AzMvRationalFunction 2 .Degrevlex) + r2 "x*y/2") == "x*y/2"
-- subtraction
#guard render (r2 "1/(x-y)" - r2 "1/(x+y)") == "2*y/(x^2-y^2)"
#guard render (r2 "x*y" - r2 "x*y") == "0"
#guard render (r2 "(x^2-y^2)/(x-y)" - r2 "x") == "y"
-- exponentiation: componentwise, no reduction
#guard pow (r2 "(x*y+1)/(x-y)") 2 == r2 "(x^2*y^2+2*x*y+1)/(x^2-2*x*y+y^2)"
#guard pow (r2 "x/2") 3 == r2 "x^3/8"
#guard pow (r2 "(x^2+y^2)/(x-y)") 0 == 1
#guard pow (0 : AzMvRationalFunction 2 .Degrevlex) 3 == 0
#guard zpow (r2 "x*y/2") (-2) == r2 "4/(x^2*y^2)"
#guard zpow (r2 "(x^2+y^2)/(x-y)") 0 == 1

end Tests

end Azurite.AzMvRationalFunction
