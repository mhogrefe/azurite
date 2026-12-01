/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Mul
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.FusedMulAdd

@[expose] public section

/-!
# Fused multiply-add: `x + y · z` and `x + y · z · 2^k`

Malachite's `add_mul` and `add_mul_shl` (here `addMul`, `addMulShl`).  Both reduce to one
pass, `addMulLimbsAt`, that writes `x + f · b · 2^(64q)` limb by limb for an array `f` and a
single limb `b`:

* The low `q` limbs of `x` are copied, never added to.
* Each further limb is one `mulAddWithCarry` (`f_i · b + x_(q+i) + carry`, which fits in two
  limbs), pushed onto the output, and the carry goes into the next step.

When `y` or `z` is a single limb `b`, the product is never formed: `x + y · b` is that one
pass (`f = y`), instead of a multiplication pass, a new array, and an addition pass.  Otherwise
`f = y · z` (by the multiplication dispatcher) and `b = 1`.

For `addMulShl` with a one-limb factor, `k = 64q + r`: the `r`-bit shift is applied to a factor
(the one-limb one if it stays one limb, else the other), and the `64q`-bit shift is the offset of
the pass, so the product is never formed or shifted and no zero limbs are added to `x`.
Correctness: `Equiv/AddMul.lean`.
-/

namespace Azurite.AzNat

/-- `x + y · z · 2^(64q)`: fused when `y` or `z` is a single limb. -/
def addMulLimbShifted (x y z : AzNat) (q : Nat) : AzNat :=
  if y.limbs.size = 0 ∨ z.limbs.size = 0 then x
  else if z.limbs.size = 1 then addMulLimbsShifted x.limbs q y.limbs (z.limbs.getD 0 0)
  else if y.limbs.size = 1 then addMulLimbsShifted x.limbs q z.limbs (y.limbs.getD 0 0)
  else addMulLimbsShifted x.limbs q (y * z).limbs 1

/-- `x + y · z` (Malachite's `add_mul`): one fused pass when `y` or `z` is a single limb,
otherwise the product followed by one addition pass. -/
def addMul (x y z : AzNat) : AzNat :=
  if y.limbs.size = 1 ∨ z.limbs.size = 1 then addMulLimbShifted x y z 0
  else x + y * z

/-- Whether the limb `u` shifted left by `r < 64` bits is still one limb (its top `r` bits are
zero).  Only steers `addMulShl`; correctness does not depend on it. -/
def fitsShift (u : UInt64) (r : Nat) : Bool :=
  r == 0 || u >>> (64 - r).toUInt64 == 0

/-- `x + y · z · 2^k` (Malachite's `add_mul_shl`).  With a one-limb factor the result is one
fused pass: the bit part `k % 64` of the shift goes to that factor if it stays one limb, else to
the other factor, and the limb part `k / 64` is the offset of the pass.  Otherwise the product
dominates and this is `x + (y · z) <<< k`. -/
def addMulShl (x y z : AzNat) (k : Nat) : AzNat :=
  if z.limbs.size = 1 ∧ fitsShift (z.limbs.getD 0 0) (k % 64) then
    addMulLimbShifted x y (z <<< (k % 64)) (k / 64)
  else if y.limbs.size = 1 ∧ fitsShift (y.limbs.getD 0 0) (k % 64) then
    addMulLimbShifted x (y <<< (k % 64)) z (k / 64)
  else if z.limbs.size = 1 then addMulLimbShifted x (y <<< (k % 64)) z (k / 64)
  else if y.limbs.size = 1 then addMulLimbShifted x y (z <<< (k % 64)) (k / 64)
  else x + (y * z) <<< k

end Azurite.AzNat
