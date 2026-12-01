/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.CompareProducts
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Comparing a product with a number without multiplying

`compareProduct a b c` compares `a · b` with `c`.  As in `compareProducts`, the multiplication
is the last resort, after screens that decide most cases:

1. a zero factor, or `c = 0`;
2. a unit factor, `a = 1` or `b = 1`, which reduces to one comparison;
3. the bit lengths: `2^(size a + size b − 2) ≤ a · b < 2^(size a + size b)` against
   `2^(size c − 1) ≤ c < 2^(size c)`, so `size a + size b ≥ size c + 2` or
   `size a + size b + 1 ≤ size c` decides;
4. the multiplication and one comparison.

A screen "some factor is at least `c`" would be redundant here: with both factors at least `2`,
`c ≤ a` gives `size c ≤ size a` and `size b ≥ 2`, so the bit-length screen already answers
`.gt`, at no cost.

Correctness: `Equiv/CompareProduct.lean` (`compareProduct_eq`).
-/

namespace Azurite.AzNat

/-- **Compare `a · b` with `c`**, multiplying only as a last resort. -/
def compareProduct (a b c : AzNat) : Ordering :=
  if a = 0 ∨ b = 0 then (if c = 0 then .eq else .lt)
  else if c = 0 then .gt
  else if a = 1 then compare b c
  else if b = 1 then compare a c
  else
    let s := a.size + b.size
    if c.size + 2 ≤ s then .gt
    else if s + 1 ≤ c.size then .lt
    else compare (a * b) c

end Azurite.AzNat

/-! ### Tests -/
