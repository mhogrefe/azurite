/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianRat.Unary
import Azurite.AzGaussianRat.Parse

/-! Tests of `Azurite.AzGaussianRat.Unary`. -/

section Tests
open Azurite

/-- Apply a unary operation to each parsed Gaussian rational and print the results. -/
def gaussianRatUnary (f : AzGaussianRat → String) (ss : List String) : List (Option String) :=
  ss.map fun s => (AzGaussianRat.parse s).map f

private def samples : List String :=
  ["0", "1", "-1/2", "i", "-i/2", "1/2-3i/4", "-2+i", "5-7i/3", "3i/4"]

-- Negation.
#guard gaussianRatUnary (fun z => (-z).toString) samples
  == [some "0", some "-1", some "1/2", some "-i", some "i/2", some "-1/2+3i/4", some "2-i",
    some "-5+7i/3", some "-3i/4"]

-- Conjugation.
#guard gaussianRatUnary (fun z => z.conj.toString) samples
  == [some "0", some "1", some "-1/2", some "-i", some "i/2", some "1/2+3i/4", some "-2-i",
    some "5+7i/3", some "-3i/4"]

-- The squared absolute value, reduced.
#guard gaussianRatUnary (fun z => (AbsSquared.absSquared z).toString) samples
  == [some "0", some "1", some "1/4", some "1", some "1/4", some "13/16", some "5",
    some "274/9", some "9/16"]
#guard gaussianRatUnary (fun z => z.absSquared.toString) ["1/2+i/2", "3/5+4i/5", "1+i"]
  == [some "1/2", some "1", some "2"]
end Tests
