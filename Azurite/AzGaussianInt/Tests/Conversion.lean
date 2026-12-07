/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianInt.Conversion
import Azurite.AzGaussianInt.Parse

/-! Tests of `Azurite.AzGaussianInt.Conversion`. -/

section Tests
open Azurite

-- Natural numbers and integers into Gaussian integers.
#guard (AzNat.parse "123").map (fun n => n.toAzGaussianInt.toString) == some "123"
#guard (AzNat.parse "0").map (fun n => n.toAzGaussianInt.toString) == some "0"
#guard (AzInt.parse "-45").map (fun a => a.toAzGaussianInt.toString) == some "-45"

-- `toAzInt?`: `none` exactly when the imaginary part is nonzero.
#guard (["0", "7", "-7", "2+0i"].map fun s =>
    ((AzGaussianInt.parse s).bind AzGaussianInt.toAzInt?).map AzInt.toString)
  == [some "0", some "7", some "-7", some "2"]
#guard ["i", "-i", "2+3i", "-2-3i", "5i"].all fun s =>
  ((AzGaussianInt.parse s).bind AzGaussianInt.toAzInt?).isNone

-- `toAzNat?`: also `none` for a negative real part.
#guard (["0", "7", "2+0i"].map fun s =>
    ((AzGaussianInt.parse s).bind AzGaussianInt.toAzNat?).map AzNat.toString)
  == [some "0", some "7", some "2"]
#guard ["-7", "i", "-i", "2+3i", "-2-3i"].all fun s =>
  ((AzGaussianInt.parse s).bind AzGaussianInt.toAzNat?).isNone

-- The predicates.
#guard (["0", "-7", "7", "i", "2+3i"].map fun s =>
    (AzGaussianInt.parse s).map AzGaussianInt.isInteger)
  == [some true, some true, some true, some false, some false]
#guard (["0", "-7", "7", "i", "2+3i"].map fun s =>
    (AzGaussianInt.parse s).map AzGaussianInt.isNatural)
  == [some true, some false, some true, some false, some false]
end Tests
