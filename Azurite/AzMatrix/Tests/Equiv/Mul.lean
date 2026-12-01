/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.Equiv.Mul

namespace Azurite
variable {R : Type _} [CommSemiring R] {m n p : Nat}

private def testA : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[1, 2], [3, 4]]
private def testB : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[5, 6], [7, 8]]

#guard toString (testA * testB) = "[19, 22; 43, 50]"

end Azurite
