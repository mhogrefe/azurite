/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRationalFunction.Eval

/-! Tests of `Azurite.AzRationalFunction.Eval`. -/

namespace Azurite.AzRationalFunction

open Azurite.AzPolynomial

section Tests

private def rr (s : String) : AzRationalFunction := (parse s).get!
private def qq (s : String) : AzRat := (Azurite.AzRat.parse s).get!
private def zz (s : String) : AzInt := (AzInt.parse s).get!

-- polynomial at a rational: `(x^2+1)(1/2) = 5/4`
#guard Azurite.AzRat.toString (AzPolynomial.evalAzRat ((parseAzPolynomial "x^2+1").get!) (qq "1/2")) == "5/4"
#guard Azurite.AzRat.toString (AzPolynomial.evalAzRat ((parseAzPolynomial "2*x^3-x").get!) (qq "-3/2")) == "-21/4"
#guard Azurite.AzRat.toString (AzPolynomial.evalAzRat ((parseAzPolynomial "7").get!) (qq "100/3")) == "7"
#guard Azurite.AzRat.toString (AzPolynomial.evalAzRat (0 : AzPolynomial AzInt) (qq "5/3")) == "0"
-- rational function at rational points
#guard ((rr "(x-1)/2").evalAzRat (qq "1/2")).map ToString.toString == some "-1/4"
#guard ((rr "(x^2+1)/(x-1)").evalAzRat (qq "3")).map ToString.toString == some "5"
#guard ((rr "(x^2+1)/(x-1)").evalAzRat (qq "1/2")).map ToString.toString == some "-5/2"
#guard ((rr "-3/4").evalAzRat (qq "17/5")).map ToString.toString == some "-3/4"
-- poles
#guard (rr "(x^2+1)/(x-1)").evalAzRat (qq "1") == none
#guard (rr "1/x").evalAzRat (qq "0") == none
-- integer points
#guard ((rr "(x^2+1)/(x-1)").evalAzInt (zz "3")).map ToString.toString == some "5"
#guard (rr "(x^2+1)/(x-1)").evalAzInt (zz "1") == none
#guard ((rr "x/2").evalAzInt (zz "-7")).map ToString.toString == some "-7/2"
-- the two evaluators agree on integer points
#guard ((rr "(2*x^2-2)/(4*x+4)").evalAzInt (zz "5")).map ToString.toString
    == ((rr "(2*x^2-2)/(4*x+4)").evalAzRat ((zz "5").toAzRat)).map ToString.toString

end Tests

end Azurite.AzRationalFunction
