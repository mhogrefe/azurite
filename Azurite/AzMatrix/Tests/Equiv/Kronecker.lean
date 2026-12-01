/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.Equiv.Kronecker

namespace Azurite

open scoped Kronecker

variable {R : Type _} [Mul R] {m n p q : Nat}

private def kA : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[1, 2], [3, 4]]
private def kB : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[0, 5], [6, 7]]

-- `[aᵢⱼ B]`: block `(i,j)` is `aᵢⱼ • B`.
#guard toString (kA.kronecker kB) =
  "[0, 5, 0, 10; 6, 7, 12, 14; 0, 15, 0, 20; 18, 21, 24, 28]"

end Azurite
