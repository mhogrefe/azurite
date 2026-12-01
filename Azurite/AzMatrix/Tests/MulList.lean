/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.MulList

namespace Azurite
variable {R : Type _} {n : Nat}

end Azurite

namespace Azurite

private def testA : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[1, 2], [3, 4]]
private def testB : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[5, 6], [7, 8]]
private def testC : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[9, 10], [11, 12]]

-- Empty list → identity.
#guard AzMatrix.mulList ([] : List (AzMatrix AzInt 2 2)) = AzMatrix.identity
-- Single matrix → itself.
#guard AzMatrix.mulList [testA] = testA
-- Three matrices: A * B * C.
#guard AzMatrix.mulList [testA, testB, testC] = testA * testB * testC

end Azurite
