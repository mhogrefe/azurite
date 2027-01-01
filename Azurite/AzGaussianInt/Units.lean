/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Unary
public import Azurite.AzInt.Compare

@[expose] public section

/-!
# Units of the Gaussian integers, and the order of Gaussian integers

* `mulI z = i z`, `divI z = z / i`, `mulIPow z k = i^k z` (Malachite's `mul_i`, `div_i`, `mul_i_pow`).
* `canonicalUnitIPow z` is the `k` from `0` to `3` for which `i^k z` is in canonical unit form, and `canonicalizeUnit z` is that
  associate (Malachite's `canonical_unit_i_pow`, `canonicalize_unit`): its real part is positive and its imaginary part
  is in `(−re, re]`, unless `z = 0`.
* `lexCompare`: the order by the real part and then the imaginary part (Malachite's `ComparableGaussianInteger`).

`Equiv/Units.lean` has the specifications.
-/

namespace Azurite.AzGaussianInt

/-- `i z`. -/
def mulI (z : AzGaussianInt) : AzGaussianInt := ⟨-z.im, z.re⟩

/-- `z / i = −i z`. -/
def divI (z : AzGaussianInt) : AzGaussianInt := ⟨z.im, -z.re⟩

/-- `i^k z`. -/
def mulIPow (z : AzGaussianInt) (k : ℕ) : AzGaussianInt :=
  match k % 4 with
  | 0 => z
  | 1 => mulI z
  | 2 => -z
  | _ => divI z

/-- The `k` from `0` to `3` for which `i^k z` is in canonical unit form. -/
def canonicalUnitIPow (z : AzGaussianInt) : ℕ :=
  match AzInt.compare z.re z.im with
  | .eq => if z.re.sign then 0 else 2
  | .gt => if AzNat.compare z.re.abs z.im.abs != .gt then 1 else 0
  | .lt => if AzNat.compare z.re.abs z.im.abs != .gt then 3 else 2

/-- The associate of `z` in canonical unit form: a positive real part, and an imaginary part in `(−re, re]`. -/
def canonicalizeUnit (z : AzGaussianInt) : AzGaussianInt := mulIPow z (canonicalUnitIPow z)

/-- The comparison by the real part and then the imaginary part. -/
def lexCompare (z w : AzGaussianInt) : Ordering := (AzInt.compare z.re w.re).then (AzInt.compare z.im w.im)

/-- `z ≤ w` in the order by the real part and then the imaginary part. -/
def lexLe (z w : AzGaussianInt) : Bool := lexCompare z w != .gt

end Azurite.AzGaussianInt
