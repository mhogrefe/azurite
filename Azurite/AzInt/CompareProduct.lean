/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.Basic
public import Azurite.AzInt.Add
public import Azurite.AzInt.Mul
public import Azurite.AzInt.Compare
public import Azurite.AzNat.CompareProduct
public import Azurite.AzInt.Parse
public import Azurite.AzInt.ToString

@[expose] public section

/-!
## Comparing a product with an integer without multiplying

`compareProduct a b c` compares `a · b` with `c`.  The signs settle every case except when
`a · b` and `c` are nonzero and have the same sign, where the magnitudes are compared by
`AzNat.compareProduct`, which multiplies only as a last resort.  (A comparison with `−c` is
`compareProduct a b (-c)`, negation of an integer being one sign flip.)

Correctness: `Equiv/CompareProduct.lean` (`compareProduct_eq`).
-/

namespace Azurite.AzInt

/-- **Compare `a · b` with `c`**, multiplying only as a last resort. -/
def compareProduct (a b c : AzInt) : Ordering :=
  if a.abs = 0 ∨ b.abs = 0 then
    if c.abs = 0 then .eq else if c.sign then .lt else .gt
  else if c.abs = 0 then (if a.sign == b.sign then .gt else .lt)
  else if a.sign == b.sign then
    if c.sign then AzNat.compareProduct a.abs b.abs c.abs else .gt
  else if c.sign then .lt
  else (AzNat.compareProduct a.abs b.abs c.abs).swap

end Azurite.AzInt

/-! ### Tests -/
