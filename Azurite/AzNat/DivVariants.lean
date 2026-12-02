/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Div
public import Azurite.AzNat.Sub
public import Azurite.AzNat.Add

@[expose] public section

/-!
# Division variants

* `checkedDiv x y`: `x / y`, or `none` when `y = 0` (Malachite's `checked_div`).
* `ceilingDivNegMod x y`: `(⌈x / y⌉, y ⌈x / y⌉ − x)`, the quotient and remainder of
  `x = q y − r` with `0 ≤ r < y` (Malachite's `ceiling_div_neg_mod`).  One division with
  remainder `r₀`: `(q₀, 0)` when `r₀ = 0`, else `(q₀ + 1, y − r₀)`.  Malachite panics for `y = 0`;
  here the result is `(0, 0)`, which is the same formula in `Nat` (`x / 0 = 0`, truncated
  subtraction).
* `negMod x y`: the second component alone (Malachite's `neg_mod`), from `x % y` without the
  quotient.

Correctness: `Equiv/DivVariants.lean`.
-/

namespace Azurite.AzNat

/-- `x / y`, or `none` when `y = 0` (Malachite's `checked_div`). -/
def checkedDiv (x y : AzNat) : Option AzNat :=
  if y.limbs.size = 0 then none else some (x / y)

/-- `(⌈x / y⌉, y ⌈x / y⌉ − x)` (Malachite's `ceiling_div_neg_mod`): `x = q y − r`, `0 ≤ r < y`. -/
def ceilingDivNegMod (x y : AzNat) : AzNat × AzNat :=
  if y.limbs.size = 0 then (0, 0)
  else
    let qr := x.divMod y
    if qr.2.limbs.size = 0 then (qr.1, 0) else (qr.1.addUInt64 1, y - qr.2)

/-- `y ⌈x / y⌉ − x`, the second component of `ceilingDivNegMod` (Malachite's `neg_mod`), from the
remainder alone (`%`, which does not keep the quotient): `0` when `y ∣ x`, else `y − x mod y`;
`0` for `y = 0`. -/
def negMod (x y : AzNat) : AzNat :=
  if y.limbs.size = 0 then 0
  else
    let r := x % y
    if r.limbs.size = 0 then 0 else y - r

end Azurite.AzNat
