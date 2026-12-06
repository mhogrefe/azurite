/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.AddMulRat
import Azurite.AzBigExpFloat.MulAddMul
import Azurite.AzBigExpFloat.MulAddMulRat
import Azurite.AzBigExpFloat.Sum
import Azurite.AzBigExpFloat.Product

/-! Tests of the signs of exact zeros from the `…Float64` functions (Malachite's zero-sign rules:
an exact zero is `−0` only when both terms are `−0`; a product of zeros has the sign of the
product of the signs; a result that underflows to zero keeps the sign of the exact value). -/

namespace Azurite.AzBigExpFloat

/-- `true` for `−0` (and for negative values). -/
private def isNeg (f : Float) : Bool := 1.0 / f < 0.0

private def q (n : Int) : AzRat := AzRat.ofAzInts (AzInt.ofInt n) 1

private def tiny : Float := Float.ofScientific 1 true 180

-- Sums.
#guard isNeg (sumFloat64 [-0.0, -0.0])
#guard !isNeg (sumFloat64 [-0.0, 0.0])
#guard !isNeg (sumFloat64 [])
#guard !isNeg (sumFloat64 [1.0, -1.0])
#guard !isNeg (sumFloat64 [-1.0, 1.0, -0.0])

-- Products.
#guard isNeg (productFloat64 [-0.0, 1.0])
#guard !isNeg (productFloat64 [-0.0, -1.0])
#guard isNeg (productFloat64 [0.0, -2.0, 3.0])
#guard isNeg (productFloat64 [-tiny, tiny, tiny])

-- `x ± y·z`.
#guard isNeg (addMulFloat64 (-0.0) (-0.0) 1.0)
#guard !isNeg (addMulFloat64 (-0.0) 0.0 1.0)
#guard !isNeg (addMulFloat64 0.0 (-0.0) 1.0)
#guard !isNeg (addMulFloat64 (-1.0) 1.0 1.0)
#guard isNeg (addMulFloat64 0.0 (-tiny) tiny)
#guard isNeg (subMulFloat64 (-0.0) 0.0 1.0)
#guard !isNeg (subMulFloat64 (-0.0) (-0.0) 1.0)
#guard isNeg (addMulRatFloat64 (-0.0) (-0.0) (q 2))
#guard isNeg (addMulRatFloat64 (-0.0) (-1.0) (q 0))
#guard !isNeg (addMulRatFloat64 (-0.0) 1.0 (q 0))
#guard isNeg (subMulRatFloat64 (-0.0) 1.0 (q 0))
#guard !isNeg (subMulRatFloat64 (-0.0) (-1.0) (q 0))

-- `x·y ± z·w`.
#guard isNeg (mulAddMulFloat64 (-0.0) 1.0 0.0 (-1.0))
#guard !isNeg (mulAddMulFloat64 (-0.0) 1.0 0.0 1.0)
#guard !isNeg (mulAddMulFloat64 1.0 1.0 (-1.0) 1.0)
#guard isNeg (mulSubMulFloat64 (-0.0) 1.0 0.0 1.0)
#guard !isNeg (mulSubMulFloat64 (-0.0) 1.0 (-0.0) 1.0)
#guard isNeg (mulAddMulRatFloat64 (-0.0) 1.0 (-1.0) (q 0))
#guard !isNeg (mulAddMulRatFloat64 (-0.0) 1.0 1.0 (q 0))
#guard isNeg (mulSubMulRatFloat64 (-0.0) 1.0 1.0 (q 0))
#guard !isNeg (mulSubMulRatFloat64 (-0.0) 1.0 (-1.0) (q 0))

end Azurite.AzBigExpFloat
