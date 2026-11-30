/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvRationalFunction.Parse

/-! Tests of `Azurite.AzMvRationalFunction.Parse`. -/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩

private def rt (s : String) : Option String :=
  (parseStrWith (XyzVar 2) (ord := .Degrevlex) s).map (toStrWith (XyzVar 2))

-- construction and normalization
#guard rt "(2*x^2-2)/(4*x+4)" == some "(x-1)/2"
#guard rt "x/-2" == some "-x/2"
#guard rt "(x^2+1)/(x-1)" == some "(x^2+1)/(x-1)"
#guard rt "3*x^2/(x+1)" == some "3*x^2/(x+1)"
#guard rt "0/(7*x+7)" == some "0"
#guard rt "-6*x-9" == some "-6*x-9"
-- multivariate reduction
#guard rt "(x^2-y^2)/(x-y)" == some "x+y"
-- the multivariate `wrapDenominator` rule
#guard rt "1/(x*y)" == some "1/(x*y)"
#guard rt "1/x^2" == some "1/x^2"
#guard rt "1/(x^2*y)" == some "1/(x^2*y)"
#guard rt "x/(x*y)" == some "1/y"
-- liberal: one level of unnecessary parens
#guard rt "(x+y)" == some "x+y"
#guard rt "(x)/(2)" == some "x/2"
-- constants
#guard rt "-3/4" == some "-3/4"
#guard toStrWith (XyzVar 2) (0 : AzMvRationalFunction 2 .Degrevlex) == "0"
#guard toStrWith (XyzVar 2) (1 : AzMvRationalFunction 2 .Degrevlex) == "1"
-- canonical: the same function parses to the same value
#guard parseStrWith (XyzVar 2) (ord := .Degrevlex) "2*x/(-4*x^2-4*x*y)"
  == parseStrWith (XyzVar 2) (ord := .Degrevlex) "-x/(2*x^2+2*x*y)"
-- rejections: zero denominator, malformed
#guard parseStrWith (XyzVar 2) (ord := .Degrevlex) "x/0" == none
#guard parseStrWith (XyzVar 2) (ord := .Degrevlex) "x//2" == none

end Tests

end Azurite.AzMvRationalFunction
