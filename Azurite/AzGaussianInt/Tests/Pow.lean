/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianInt.Instances
import Azurite.AzGaussianInt.Parse

/-! Tests of `Azurite.AzGaussianInt.Pow`. -/

section Tests
open Azurite

/-- Raise a parsed Gaussian integer to the power `n` and print the result. -/
def gaussianPow (s : String) (n : ℕ) : Option String :=
  (AzGaussianInt.parse s).map fun z => (z ^ n).toString

-- Squares.
#guard ((["0", "1", "i", "-i", "1+i", "1-i", "2+3i", "-2-3i", "3-4i", "5"].map fun s =>
    (AzGaussianInt.parse s).map fun z => (AzGaussianInt.square z).toString))
  == [some "0", some "1", some "-1", some "-1", some "2i", some "-2i", some "-5+12i",
    some "-5+12i", some "-7-24i", some "25"]

-- The powers of `i` cycle with period 4.
#guard ((List.range 9).map fun n => gaussianPow "i" n)
  == [some "1", some "i", some "-1", some "-i", some "1", some "i", some "-1", some "-i",
    some "1"]

-- Small cases.
#guard gaussianPow "0" 0 == some "1"
#guard gaussianPow "0" 5 == some "0"
#guard gaussianPow "1+i" 2 == some "2i"
#guard gaussianPow "1+i" 4 == some "-4"
#guard gaussianPow "1+i" 8 == some "16"
#guard gaussianPow "2+3i" 3 == some "-46+9i"

-- Larger powers, against Python.
#guard gaussianPow "2+3i" 10 == some "-341525-145668i"
#guard gaussianPow "-3+4i" 25 == some "110422359737857437-276811749100242716i"
#guard gaussianPow "1+i" 100 == some "-1125899906842624"
#guard gaussianPow "12345678901-98765432109i" 7
  == some ("-74004736095905102768359822167210380860680648980237137222188693996888837633752"
    ++ "+62372730606725444143014807917277909277227480382270994276883977895301018549992i")
end Tests
