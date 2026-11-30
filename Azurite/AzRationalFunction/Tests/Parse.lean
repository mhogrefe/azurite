/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRationalFunction.Parse

/-! Tests of `Azurite.AzRationalFunction.Parse`. -/

namespace Azurite.AzRationalFunction

open Azurite.AzPolynomial

section Tests

-- construction and normalization
#guard (parse "(2*x^2-2)/(4*x+4)").map toString == some "(x-1)/2"
#guard (parse "x/-2").map toString == some "-x/2"
#guard (parse "(x^2+1)/(x-1)").map toString == some "(x^2+1)/(x-1)"
#guard (parse "3*x^2/(x+1)").map toString == some "3*x^2/(x+1)"
#guard (parse "6*x/-4").map toString == some "-3*x/2"
#guard (parse "0/(7*x+7)").map toString == some "0"
#guard (parse "-6*x-9").map toString == some "-6*x-9"
-- liberal: one level of unnecessary parens
#guard (parse "(x+1)").map toString == some "x+1"
#guard (parse "(x)/(2)").map toString == some "x/2"
-- constants
#guard (parse "-3/4").map toString == some "-3/4"
#guard toString (0 : AzRationalFunction) == "0"
#guard toString (1 : AzRationalFunction) == "1"
-- canonical: the same function parses to the same value
#guard parse "2*x/(-4*x^2-4*x)" == parse "-x/(2*x^2+2*x)"
-- conversions agree with parsing
#guard (parse "x+1") == (parseAzPolynomial "x+1").map ofPolynomial
#guard toString (ofAzInt ((AzInt.parse "-5").get!)) == "-5"
#guard toString (ofAzRat ((Azurite.AzRat.parse "-3/4").get!)) == "-3/4"
-- rejections: zero denominator, malformed
#guard parse "x/0" == none
#guard parse "x//2" == none
-- the house polynomial parser reads the empty string as `0`
#guard parse "" == some 0

end Tests

end Azurite.AzRationalFunction
