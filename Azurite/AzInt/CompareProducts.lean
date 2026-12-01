/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.CompareProduct
public import Azurite.AzNat.CompareProducts

@[expose] public section

/-!
## Comparing two products of integers without multiplying

`compareProducts a b c d` compares `a · b` with `c · d`.  The signs settle every case except
when both products are nonzero and have the same sign, where the magnitudes are compared by
`AzNat.compareProducts`, which multiplies only as a last resort.

Correctness: `Equiv/CompareProducts.lean` (`compareProducts_eq`).
-/

namespace Azurite.AzInt

/-- **Compare `a · b` with `c · d`**, multiplying only as a last resort. -/
def compareProducts (a b c d : AzInt) : Ordering :=
  if a.abs = 0 ∨ b.abs = 0 then
    if c.abs = 0 ∨ d.abs = 0 then .eq else if c.sign == d.sign then .lt else .gt
  else if c.abs = 0 ∨ d.abs = 0 then (if a.sign == b.sign then .gt else .lt)
  else if a.sign == b.sign then
    if c.sign == d.sign then AzNat.compareProducts a.abs b.abs c.abs d.abs else .gt
  else if c.sign == d.sign then .lt
  else (AzNat.compareProducts a.abs b.abs c.abs d.abs).swap

end Azurite.AzInt

/-! ### Tests -/
