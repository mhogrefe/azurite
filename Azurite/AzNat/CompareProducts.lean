/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Compare
public import Azurite.AzNat.Mul
public import Azurite.AzNat.Size
public import Azurite.AzNat.ToStringBase
public import Azurite.AzNat.ParseBase
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Comparing two products without multiplying

`compareProducts a b c d` compares `a · b` with `c · d`.  Multiplication is the expensive step,
so, as in `AzRat.cmp`, the products are formed only as a last resort, after cheap screens that
decide most cases:

1. a zero factor on either side;
2. the bit lengths: `2^(size a + size b − 2) ≤ a · b < 2^(size a + size b)`, so a difference of
   at least `2` between `size a + size b` and `size c + size d` decides — four constant-time
   bit counts, so this comes before any comparison of limbs;
3. the pairing `(a, c), (b, d)`: if the two comparisons agree the products compare the same
   way, and if one of them is an equality the other decides;
4. the same for the other pairing `(a, d), (b, c)`;
5. the two multiplications and one comparison.

Correctness: `Equiv/CompareProducts.lean` (`compareProducts_eq`).
-/

namespace Azurite.AzNat

/-- **Compare `a · b` with `c · d`**, multiplying only as a last resort. -/
def compareProducts (a b c d : AzNat) : Ordering :=
  if a = 0 ∨ b = 0 then (if c = 0 ∨ d = 0 then .eq else .lt)
  else if c = 0 ∨ d = 0 then .gt
  else
    let sl := a.size + b.size
    let sr := c.size + d.size
    if sr + 2 ≤ sl then .gt
    else if sl + 2 ≤ sr then .lt
    else
      let ac := compare a c
      let bd := compare b d
      if ac == bd then ac
      else if ac == .eq then bd
      else if bd == .eq then ac
      else
        let ad := compare a d
        let bc := compare b c
        if ad == bc then ad
        else if ad == .eq then bc
        else if bc == .eq then ad
        else compare (a * b) (c * d)

end Azurite.AzNat

/-! ### Tests -/
