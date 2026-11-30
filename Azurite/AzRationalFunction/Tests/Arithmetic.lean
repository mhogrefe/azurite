/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRationalFunction.Arithmetic

/-! Tests of `Azurite.AzRationalFunction.Arithmetic`. -/

namespace Azurite.AzRationalFunction

open Azurite.AzPolynomial

section Tests

private def rr (s : String) : AzRationalFunction := (parse s).get!

#guard toString (-(rr "(x-1)/2")) == "(-x+1)/2"
#guard toString (-(rr "-3/4")) == "3/4"
#guard toString (-(0 : AzRationalFunction)) == "0"
#guard -(-(rr "(x^2+1)/(x-1)")) == rr "(x^2+1)/(x-1)"
#guard toString ((rr "(x-1)/2")⁻¹) == "2/(x-1)"
#guard toString ((rr "-3/4")⁻¹) == "-4/3"
#guard toString ((0 : AzRationalFunction)⁻¹) == "0"
#guard ((rr "(x^2+1)/(x-1)")⁻¹)⁻¹ == rr "(x^2+1)/(x-1)"
#guard toString ((rr "3*x^2/(x+1)")⁻¹) == "(x+1)/(3*x^2)"
-- multiplication: cross-reduction, contents into the factor
#guard toString (rr "(x-1)/2" * rr "4/(x-1)") == "2"
#guard toString (rr "(x^2-1)/(x+2)" * rr "(x+2)/(x+1)") == "x-1"
#guard toString (rr "2*x/3" * rr "3/(2*x)") == "1"
#guard toString (rr "(x+1)/(x-1)" * rr "(x+1)/(x-1)") == "(x^2+2*x+1)/(x^2-2*x+1)"
#guard toString (rr "x/2" * 0) == "0"
#guard toString (rr "x/2" * 1) == "x/2"
-- division
#guard toString (rr "(x^2-1)/2" / rr "(x-1)/2") == "x+1"
#guard toString (rr "x/2" / rr "x/2") == "1"
#guard toString (rr "x/2" / 0) == "0"
#guard toString (rr "3/4" / rr "x") == "3/(4*x)"
-- addition: contents into the factor, coprime-denominator fast path
#guard toString (rr "(x-1)/2" + rr "(x+1)/2") == "x"
#guard toString (rr "1/2" + rr "1/3") == "5/6"
#guard toString (rr "x" + rr "1/x") == "(x^2+1)/x"
-- addition: the Knuth H-path (common denominator factor)
#guard toString (rr "1/x" + rr "1/x^2") == "(x+1)/x^2"
#guard toString (rr "1/(2*x)" + rr "1/(2*x)") == "1/x"
-- cancellation to zero and identities
#guard rr "(x^2+1)/(x-1)" + (-(rr "(x^2+1)/(x-1)")) == 0
#guard toString (rr "x/2" + 0) == "x/2"
#guard toString ((0 : AzRationalFunction) + rr "x/2") == "x/2"
-- subtraction
#guard toString (rr "1/(x-1)" - rr "1/(x+1)") == "2/(x^2-1)"
#guard toString (rr "x" - rr "x") == "0"
#guard toString (rr "(x^2+1)/(x-1)" - rr "2*x/(x-1)") == "x-1"
-- exponentiation: componentwise, no reduction
#guard toString (pow (rr "(x+1)/(x-1)") 2) == "(x^2+2*x+1)/(x^2-2*x+1)"
#guard pow (rr "x/2") 3 == rr "x^3/8"
#guard pow (rr "(x^2+1)/(x-1)") 0 == 1
#guard pow (0 : AzRationalFunction) 3 == 0
#guard zpow (rr "x/2") (-2) == rr "4/x^2"
#guard zpow (rr "(x^2+1)/(x-1)") 0 == 1
-- composition
#guard comp (rr "(x+1)/(x-1)") (rr "x^2") == rr "(x^2+1)/(x^2-1)"
#guard comp (rr "(x+1)/(x-1)") (rr "x+2") == rr "(x+3)/(x+1)"
#guard comp (rr "(x+1)/(x-1)") (rr "3") == rr "2"
#guard comp (rr "(x+1)/(x-1)") (rr "1") == 0
#guard comp (rr "(x^2+1)/(x-1)") (rr "x") == rr "(x^2+1)/(x-1)"
#guard comp (rr "x") (rr "(x^2+1)/(x-1)") == rr "(x^2+1)/(x-1)"
#guard comp (rr "x^2/(x+1)") (rr "1/x") == rr "1/(x^2+x)"
-- derivative: the quotient rule
#guard derivative (rr "1/x") == rr "-1/x^2"
#guard derivative (rr "(x^2+1)/(x-1)") == rr "(x^2-2*x-1)/(x^2-2*x+1)"
#guard derivative (rr "x^3+x") == rr "3*x^2+1"
#guard derivative (rr "5/7") == 0
#guard derivative (rr "x/2") == rr "1/2"
-- integer degree
#guard intDegree (rr "(x^3+1)/x") == 2
#guard intDegree (rr "1/(x^2-1)") == -2
#guard intDegree (0 : AzRationalFunction) == 0
-- asymptotic signs
#guard signTop (rr "(x+1)/(x-1)") == 1
#guard signTop (rr "-x/2") == -1
#guard signTop (0 : AzRationalFunction) == 0
#guard signBot (rr "x") == -1
#guard signBot (rr "x^2") == 1
#guard signBot (rr "1/x") == -1
-- polynomial retraction
#guard toPolynomial (rr "x^2+3")
    == some ((AzPolynomial.parseAzPolynomial (R := AzInt) "x^2+3").get!)
#guard toPolynomial (rr "-2*x")
    == some ((AzPolynomial.parseAzPolynomial (R := AzInt) "-2*x").get!)
#guard toPolynomial (rr "x/2") == none
#guard toPolynomial (rr "1/x") == none
#guard toPolynomial (0 : AzRationalFunction) == some 0

end Tests

end Azurite.AzRationalFunction
