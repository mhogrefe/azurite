/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvRationalFunction.Composition

/-! Tests of `Azurite.AzMvRationalFunction.Composition`. -/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩

private def r2 (s : String) : AzMvRationalFunction 2 .Degrevlex :=
  (parseStrWith (XyzVar 2) s).getD 0

private def render (r : AzMvRationalFunction 2 .Degrevlex) : String :=
  toStrWith (XyzVar 2) r

-- constant tuple: composition = evaluation at (3, -1) → (3-1)/(3+1) = 1/2
#guard render (comp (r2 "(x+y)/(x-y)") ![r2 "3", r2 "-1"]) == "1/2"
#guard comp (r2 "(x+y)/(x-y)") ![r2 "3", r2 "-1"] == r2 "1/2"
-- variables-for-variables: identity
#guard comp (r2 "(x+y)/(x-y)") ![r2 "x", r2 "y"] == r2 "(x+y)/(x-y)"
-- rename/swap x ↔ y: (y+x)/(y-x) = -(x+y)/(x-y)
#guard render (comp (r2 "(x+y)/(x-y)") ![r2 "y", r2 "x"]) == "(-x-y)/(x-y)"
-- a genuine composition
#guard comp (r2 "(x+y)/(x-y)") ![r2 "x^2", r2 "y^2"] == r2 "(x^2+y^2)/(x^2-y^2)"
-- a common-factor-creating example: (x/y) ∘ [x*y, y] = (x*y)/y = x
#guard render (comp (r2 "x/y") ![r2 "x*y", r2 "y"]) == "x"
-- the tuple hits a pole (denominator x - x = 0) → 0
#guard comp (r2 "1/(x-y)") ![r2 "x", r2 "x"] == 0

end Tests

end Azurite.AzMvRationalFunction
