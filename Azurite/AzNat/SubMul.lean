/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Mul
public import Azurite.AzNat.Sub
public import Azurite.AzNat.FusedMulAdd

@[expose] public section

/-!
# Fused multiply-subtract: `x - y · z`

Malachite's `checked_sub_mul` and `sub_mul`.  Malachite's `sub_mul` panics when `y · z > x`;
here `checkedSubMul` gives `none` then and `subMul` gives `0`, Lean's truncated subtraction (as
`x - y * z` on `AzNat` and `Nat`; this is Malachite's `saturating_sub_mul`).

* When `y` or `z` is a single limb `b`, the product is never formed: one pass,
  `subMulLimbPass`, computes `x - f · b` limb by limb (`f` the other factor).  Each step is a
  wide multiplication `f_i · b + c` and one subtraction from `x_i`; the high limb plus the
  borrow is the next carry, and a nonzero final carry means `f · b > x`.
* When the factors together have at least two limbs more than `x`, the product exceeds `x`
  (its value is at least `2^(64(|y| + |z| - 2))`) and nothing is computed.
* Otherwise the product is formed and subtracted by `checkedSub` (one pass).

Correctness: `Equiv/SubMul.lean`.
-/

namespace Azurite.AzNat

/-- `x - y · z`, or `none` when `y · z > x` (Malachite's `checked_sub_mul`). -/
def checkedSubMul (x y z : AzNat) : Option AzNat :=
  if y.limbs.size = 0 ∨ z.limbs.size = 0 then some x
  else if x.limbs.size + 2 ≤ y.limbs.size + z.limbs.size then none
  else if z.limbs.size = 1 then checkedSubMulLimb x.limbs y.limbs (z.limbs.getD 0 0)
  else if y.limbs.size = 1 then checkedSubMulLimb x.limbs z.limbs (y.limbs.getD 0 0)
  else x.checkedSub (y * z)

/-- `x - y · z`, `0` when `y · z > x`: the truncated subtraction of `AzNat` and `Nat`
(Malachite's `saturating_sub_mul`; its `sub_mul` panics instead). -/
def subMul (x y z : AzNat) : AzNat := (checkedSubMul x y z).getD 0

end Azurite.AzNat
