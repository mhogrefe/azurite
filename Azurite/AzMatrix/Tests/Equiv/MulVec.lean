/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.Equiv.MulVec

namespace Azurite
variable {R : Type _} [CommSemiring R] {m n : Nat}

private def testM : AzMatrix AzInt 2 2 := AzMatrix.ofLists [[1, 2], [3, 4]]
private def testV : AzVector AzInt 2 := AzVector.ofList [5, 6]

#guard toString (testM.mulVec testV) = "(17, 39)"

#guard toString (testM.vecMul testV) = "(23, 34)"

-- matrices without entries spell out their dimensions, as Malachite's `Matrix`
#guard (AzMatrix.parseStr (R := AzInt) (m := 4) (n := 0) "[]_{4,0}").map toString
  = some "[]_{4,0}"
#guard (AzMatrix.parseStr (R := AzInt) (m := 0) (n := 3) "[]_{0,3}").map toString
  = some "[]_{0,3}"
#guard (AzMatrix.parseStr (R := AzInt) (m := 0) (n := 0) "[]_{0,0}").map toString
  = some "[]_{0,0}"
#guard (AzMatrix.parseStr (R := AzInt) (m := 4) (n := 0) "[]").isNone
#guard (AzMatrix.parseStr (R := AzInt) (m := 4) (n := 0) "[]_{0,4}").isNone

end Azurite
