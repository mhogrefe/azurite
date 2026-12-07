/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianInt.Instances
import Azurite.AzGaussianInt.Parse

/-! Tests of `Azurite.AzGaussianInt.Arith`. -/

section Tests
open Azurite

/-- Apply a binary operation to two parsed Gaussian integers and print the result. -/
def gaussianOp (f : AzGaussianInt → AzGaussianInt → AzGaussianInt) (s t : String) :
    Option String := do
  let z ← AzGaussianInt.parse s
  let w ← AzGaussianInt.parse t
  return (f z w).toString

-- Addition.
#guard gaussianOp (· + ·) "2+3i" "4-5i" == some "6-2i"
#guard gaussianOp (· + ·) "2+3i" "-2-3i" == some "0"
#guard gaussianOp (· + ·) "i" "i" == some "2i"
#guard gaussianOp (· + ·) "1" "-i" == some "1-i"
#guard gaussianOp (· + ·) "0" "-7+i" == some "-7+i"

-- Subtraction.
#guard gaussianOp (· - ·) "2+3i" "4-5i" == some "-2+8i"
#guard gaussianOp (· - ·) "2+3i" "2+3i" == some "0"
#guard gaussianOp (· - ·) "0" "i" == some "-i"
#guard gaussianOp (· - ·) "5" "3i" == some "5-3i"

-- Multiplication.
#guard gaussianOp (· * ·) "i" "i" == some "-1"
#guard gaussianOp (· * ·) "-i" "i" == some "1"
#guard gaussianOp (· * ·) "1+i" "1-i" == some "2"
#guard gaussianOp (· * ·) "1+i" "1+i" == some "2i"
#guard gaussianOp (· * ·) "2+3i" "4-5i" == some "23+2i"
#guard gaussianOp (· * ·) "3-4i" "3+4i" == some "25"
#guard gaussianOp (· * ·) "0" "7-i" == some "0"
#guard gaussianOp (· * ·) "-3" "2+5i" == some "-6-15i"
#guard gaussianOp (· * ·) "123456789012345678901+98765432109876543210i"
    "-111111111111111111111+222222222222222222222i"
  == some "-35665294803566529480075445816307544581631+16460905101646090510205761317120576131712i"

-- The ring structure: powers, casts and scalar multiples.
#guard ((AzGaussianInt.parse "1+i").map fun z => (z ^ 8).toString) == some "16"
#guard ((AzGaussianInt.parse "2+3i").map fun z => ((5 : ℕ) • z).toString) == some "10+15i"
#guard ((AzGaussianInt.parse "2+3i").map fun z => ((-2 : ℤ) • z).toString) == some "-4-6i"
#guard ((7 : ℕ) : AzGaussianInt).toString == "7"
#guard ((-7 : ℤ) : AzGaussianInt).toString == "-7"
end Tests
