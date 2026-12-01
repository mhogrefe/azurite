/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.AddMul
public import Azurite.AzNat.SubMul

@[expose] public section

/-!
# `x · y + z · w` and `x · y - z · w`

Malachite's `mul_add_mul`, `mul_sub_mul` and `checked_mul_sub_mul` (Malachite's `mul_sub_mul` panics
when `z · w > x · y`; here `mulSubMul` is `0` then, the truncated subtraction of `AzNat`, and
`checkedMulSubMul` is `none`).

Only one of the two products is formed: the other is added or subtracted by the fused passes of
`addMul` and `checkedSubMul`, which never form a product with a one-limb factor.

* `mulAddMul`: `addMul (x · y) z w` when `z` or `w` is one limb, else `addMul (z · w) x y`.
* `checkedMulSubMul`: `checkedSubMul (x · y) z w`, after a size test: when `z`, `w` have at
  least two limbs more than `x`, `y` together, `z · w > x · y` and nothing is multiplied.

Correctness: `Equiv/MulAddMul.lean`.
-/

namespace Azurite.AzNat

/-- `x · y + z · w` (Malachite's `mul_add_mul`): one product and one fused multiply-add. -/
def mulAddMul (x y z w : AzNat) : AzNat :=
  if z.limbs.size = 1 ∨ w.limbs.size = 1 then addMul (x * y) z w
  else addMul (z * w) x y

/-- `x · y - z · w`, or `none` when `z · w > x · y` (Malachite's `checked_mul_sub_mul`). -/
def checkedMulSubMul (x y z w : AzNat) : Option AzNat :=
  if z.limbs.size ≠ 0 ∧ w.limbs.size ≠ 0 ∧
      x.limbs.size + y.limbs.size + 2 ≤ z.limbs.size + w.limbs.size then none
  else checkedSubMul (x * y) z w

/-- `x · y - z · w`, `0` when `z · w > x · y`: the truncated subtraction of `AzNat`
(Malachite's `saturating_mul_sub_mul`; its `mul_sub_mul` panics instead). -/
def mulSubMul (x y z w : AzNat) : AzNat := (checkedMulSubMul x y z w).getD 0

end Azurite.AzNat
