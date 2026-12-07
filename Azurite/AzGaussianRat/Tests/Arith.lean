/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianRat.Instances
import Azurite.AzGaussianRat.Parse

/-! Tests of `Azurite.AzGaussianRat.Arith` (expected values computed with Python's fractions). -/

section Tests
open Azurite

/-- Apply a binary operation to pairs of parsed Gaussian rationals and print the results. -/
def gaussianRatBinary (f : AzGaussianRat → AzGaussianRat → AzGaussianRat)
    (ps : List (String × String)) : List (Option String) :=
  ps.map fun (s, t) => do
    let z ← AzGaussianRat.parse s
    let w ← AzGaussianRat.parse t
    return (f z w).toString

private def pairs : List (String × String) :=
  [("1/2-3i/4", "-2+i"), ("5-7i/3", "i"), ("1/2+i/2", "1/2-3i/4"), ("1/6+i/10", "1/3"),
    ("1/2+i/2", "1/2+i/2"), ("i", "0")]

-- Addition: the common denominator `lcm(d, e)`, then reduced.
#guard gaussianRatBinary (· + ·) pairs
  == [some "-3/2+i/4", some "5-4i/3", some "1-i/4", some "1/2+i/10", some "1+i", some "i"]

-- Subtraction.
#guard gaussianRatBinary (· - ·) pairs
  == [some "5/2-7i/4", some "5-10i/3", some "5i/4", some "-1/6+i/10", some "0", some "i"]

-- Multiplication.
#guard gaussianRatBinary (· * ·) pairs
  == [some "-1/4+2i", some "7/3+5i", some "5/8-i/8", some "1/18+i/30", some "i/2", some "0"]

-- Division; division by `0` gives `0`.
#guard gaussianRatBinary (· / ·) pairs
  == [some "-7/20+i/5", some "-7/3-5i", some "-2/13+10i/13", some "1/2+3i/10", some "1",
    some "0"]

-- The reciprocal; `0⁻¹ = 0`.
#guard (["1/2-3i/4", "-2+i", "5-7i/3", "i", "1/3", "0", "1/2+i/2"].map fun s =>
    (AzGaussianRat.parse s).map fun z => z⁻¹.toString)
  == [some "8/13+12i/13", some "-2/5-i/5", some "45/274+21i/274", some "-i", some "3", some "0",
    some "1-i"]

-- The field structure: powers (negative ones through the reciprocal), casts and scalars.
#guard ((AzGaussianRat.parse "1/2+i/2").map fun z => (z ^ 4).toString) == some "-1/4"
#guard ((AzGaussianRat.parse "1/2+i/2").map fun z => (z ^ (-2 : ℤ)).toString) == some "-2i"
#guard ((AzGaussianRat.parse "1-i/3").map fun z => ((3 : ℕ) • z).toString) == some "3-i"
#guard ((AzGaussianRat.parse "1-i/3").map fun z => ((3/4 : ℚ) • z).toString) == some "3/4-i/4"
#guard ((-5/6 : ℚ) : AzGaussianRat).toString == "-5/6"
#guard ((7 : ℕ) : AzGaussianRat).toString == "7"
#guard ((-7 : ℤ) : AzGaussianRat).toString == "-7"
end Tests
