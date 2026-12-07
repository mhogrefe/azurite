/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianInt.Unary
import Azurite.AzGaussianInt.Parse

/-! Tests of `Azurite.AzGaussianInt.Unary`. -/

section Tests
open Azurite

-- Negation.
#guard (["0", "1", "i", "-i", "2+3i", "-2-3i", "2-i", "-5", "7i"].map fun s =>
    (AzGaussianInt.parse s).map fun z => (-z).toString)
  == [some "0", some "-1", some "-i", some "i", some "-2-3i", some "2+3i", some "-2+i",
    some "5", some "-7i"]

-- Conjugation.
#guard (["0", "1", "i", "-i", "2+3i", "-2-3i", "2-i", "-5", "7i"].map fun s =>
    (AzGaussianInt.parse s).map fun z => z.conj.toString)
  == [some "0", some "1", some "-i", some "i", some "2-3i", some "-2+3i", some "2+i",
    some "-5", some "-7i"]

-- The squared absolute value `re² + im²`.
#guard (["0", "1", "i", "-i", "2+3i", "-2-3i", "3-4i", "-5", "7i"].map fun s =>
    (AzGaussianInt.parse s).map fun z => (AbsSquared.absSquared z).toString)
  == [some "0", some "1", some "1", some "1", some "13", some "13", some "25", some "25",
    some "49"]
#guard (AzGaussianInt.parse "123456789012345678901234567890+98765432109876543210i").map
    (fun z => (AzGaussianInt.absSquared z).toString)
  == some "15241578753238836760249962142386831313179393387654016156200"
end Tests
