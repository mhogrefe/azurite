/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianRat.Instances
import Azurite.AzGaussianRat.Parse

/-! Tests of `Azurite.AzGaussianRat.Pow` (expected values computed with Python's fractions). -/

section Tests
open Azurite

/-- Raise a parsed Gaussian rational to each integer power and print the results. -/
def gaussianRatPowers (s : String) (ks : List ℤ) : Option (List String) :=
  (AzGaussianRat.parse s).map fun z => ks.map fun k => (z ^ k).toString

-- Powers, positive and negative; the reduction after `nᵏ/dᵏ` is needed (`((1 + i)/2)² = i/2`).
#guard gaussianRatPowers "1/2+i/2" [0, 1, 2, 3, 4, 8, -1, -2, -3, -8]
  == some ["1", "1/2+i/2", "i/2", "-1/4+i/4", "-1/4", "1/16", "1-i", "-2i", "-2-2i", "16"]
#guard gaussianRatPowers "1/2-3i/4" [2, 5, -1, -3]
  == some ["-5/16-3i/4", "61/512+597i/1024", "8/13+12i/13", "-2944/2197+576i/2197"]
#guard gaussianRatPowers "-2+i" [3, -2] == some ["-2+11i", "3/25+4i/25"]
#guard gaussianRatPowers "2/3" [5, -5] == some ["32/243", "243/32"]
#guard gaussianRatPowers "i/2" [3, -3] == some ["-i/8", "8i"]

-- `0⁰ = 1`, and `0⁻ᵏ = 0`, as in Mathlib.
#guard gaussianRatPowers "0" [0, 1, -1, -3] == some ["1", "0", "0", "0"]

-- `ℕ` exponents run the same `pow`.
#guard ((AzGaussianRat.parse "1/2+i/2").map fun z => (z ^ (8 : ℕ)).toString) == some "1/16"
#guard ((AzGaussianRat.parse "1/2+i/2").map fun z => (z.pow 3).toString) == some "-1/4+i/4"
#guard ((AzGaussianRat.parse "1/2+i/2").map fun z => (z.powNeg 3).toString) == some "-2-2i"
end Tests
