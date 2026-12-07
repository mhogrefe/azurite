/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianRat.Conversion
import Azurite.AzGaussianRat.Parse

/-! Tests of `Azurite.AzGaussianRat.Conversion`. -/

section Tests
open Azurite

-- Into `AzGaussianRat`.
#guard (AzNat.parse "123").map (fun n => n.toAzGaussianRat.toString) == some "123"
#guard (AzInt.parse "-45").map (fun a => a.toAzGaussianRat.toString) == some "-45"
#guard (AzRat.parse "-3/4").map (fun q => q.toAzGaussianRat.toString) == some "-3/4"
#guard (AzRat.parse "0").map (fun q => q.toAzGaussianRat.toString) == some "0"
#guard (AzGaussianInt.parse "2-3i").map (fun n => n.toAzGaussianRat.toString) == some "2-3i"

/-- Parse a Gaussian rational and apply a conversion. -/
def convertGaussianRat {α : Type} (f : AzGaussianRat → Option α) (p : α → String)
    (s : String) : Option (Option String) :=
  (AzGaussianRat.parse s).map fun z => (f z).map p

-- Out of `AzGaussianRat`.
#guard (["0", "7", "-7", "1/2", "i", "2-3i", "1/2+i", "i/2"].map
    (convertGaussianRat AzGaussianRat.toAzGaussianInt? AzGaussianInt.toString))
  == [some (some "0"), some (some "7"), some (some "-7"), some none, some (some "i"),
    some (some "2-3i"), some none, some none]
#guard (["0", "7", "-7", "1/2", "-5/3", "i", "2-3i", "1/2+i"].map
    (convertGaussianRat AzGaussianRat.toAzRat? AzRat.toString))
  == [some (some "0"), some (some "7"), some (some "-7"), some (some "1/2"), some (some "-5/3"),
    some none, some none, some none]
#guard (["0", "7", "-7", "1/2", "i", "2-3i"].map
    (convertGaussianRat AzGaussianRat.toAzInt? AzInt.toString))
  == [some (some "0"), some (some "7"), some (some "-7"), some none, some none, some none]
#guard (["0", "7", "-7", "1/2", "i", "2-3i"].map
    (convertGaussianRat AzGaussianRat.toAzNat? AzNat.toString))
  == [some (some "0"), some (some "7"), some none, some none, some none, some none]

-- The tests.
#guard (["0", "-7", "7", "1/2", "i", "2+3i", "i/2"].map fun s =>
    (AzGaussianRat.parse s).map fun z =>
      (z.isGaussianInteger, z.isRational, z.isInteger, z.isNatural))
  == [some (true, true, true, true), some (true, true, true, false),
    some (true, true, true, true), some (false, true, false, false),
    some (true, false, false, false), some (true, false, false, false),
    some (false, false, false, false)]
end Tests
