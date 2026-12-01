/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Multiplication of several square `AzMatrix` values.

  `mulList Ms` multiplies a list of `n × n` matrices left-to-right, returning
  the identity matrix when the list is empty. The current implementation is a
  simple left fold over `mul`; a future revision may swap in a more efficient
  algorithm (e.g. balanced reductions or matrix-chain ordering).
-/
module

public import Azurite.AzMatrix.Mul
public import Azurite.AzInt.Instances
public import Azurite.AzMatrix.Operations

@[expose] public section

namespace Azurite
variable {R : Type _} {n : Nat}

/-- `mulList Ms = M_1 * M_2 * ⋯ * M_m` for a list `Ms = [M_1, …, M_m]`,
    via a left fold over `mul` starting from the identity matrix. The empty
    list returns the identity. -/
def AzMatrix.mulList [Mul R] [Add R] [Zero R] [One R]
    (Ms : List (AzMatrix R n n)) : AzMatrix R n n :=
  Ms.foldl AzMatrix.mul AzMatrix.identity

end Azurite

-- Sanity checks.

namespace Azurite

end Azurite
