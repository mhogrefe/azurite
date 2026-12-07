/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianRat.Parse
import Azurite.AzGaussianInt.Parse

/-! Tests of `Azurite.AzGaussianRat.ToString` and `Azurite.AzGaussianRat.Parse`. -/

section Tests
open Azurite

-- The canonical forms round-trip.
#guard ["0", "1", "-1", "1/2", "-1/2", "i", "-i", "i/2", "-i/2", "3i/4", "-3i/4", "7i", "-7i",
    "1/2-3i/4", "1/2+3i/4", "-1/2+i", "-1/2-i/3", "2+i", "5-7i/3", "-2/3+4i/9",
    "123456789012345678901/2-98765432109876543210i/7"].all
  fun s => (AzGaussianRat.parse s).map AzGaussianRat.toString == some s

-- The printer on values built from a numerator and a denominator.
#guard ((AzGaussianInt.parse "3-4i").map fun n =>
  (AzGaussianRat.ofNumDen n (AzNat.ofNat 6)).toString) == some "1/2-2i/3"
#guard ((AzGaussianInt.parse "2+2i").map fun n =>
  (AzGaussianRat.ofNumDen n (AzNat.ofNat 4)).toString) == some "1/2+i/2"
#guard ((AzGaussianInt.parse "-5i").map fun n =>
  (AzGaussianRat.ofNumDen n (AzNat.ofNat 5)).toString) == some "-i"
#guard AzGaussianRat.i.toString == "i"
#guard (0 : AzGaussianRat).toString == "0"
#guard (1 : AzGaussianRat).toString == "1"

-- Non-canonical forms accepted by the rational parser.
#guard (["2/4+i", "1/2+0i", "0+i", "5/0", "i/0", "3/4i", "1/2-6i/8", "-7i/14", "0x10+i"].map
    fun s => (AzGaussianRat.parse s).map AzGaussianRat.toString)
  == [some "1/2+i", some "1/2", some "i", some "0", some "0", some "3i/4", some "1/2-3i/4",
    some "-i/2", some "16+i"]

-- Rejected inputs.
#guard ["", "+i", "i+1/2", "1/2+-i", "-0i", "--i", "1/2-3i/", "1/2-3i/4x", "1/2+", "ii",
    "1/2 + i", "i/-2", "1//2", "1/2/3+i"].all fun s => (AzGaussianRat.parse s).isNone
end Tests
