/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Units
public import Azurite.AzNat.CeilingSqrt
public import Azurite.AzNat.Parity
public import Azurite.AzNat.ShiftRight

@[expose] public section

/-!
# Square roots of Gaussian integers

* `checkedSqrt z` is the principal square root of `z`, or `none` if `z` is not a square (Malachite's `checked_sqrt`).  The
  principal root is the one with a positive real part, or with the real part `0` and a nonnegative imaginary part.
* `checkedSqrts z` is the list of all square roots, in the order of `lexCompare` (Malachite's `checked_sqrts`).

The root is found through the norm: if `a + bi = (x + yi)²`, then `n = √(a² + b²)` is an integer, `x² = (n + a)/2`,
`y² = (n − a)/2`, and the sign of `b = 2xy` gives the sign of `y` for `x > 0`.

`Equiv/Sqrt.lean` has the specifications.
-/

namespace Azurite.AzGaussianInt

/-- `n + a` and `n − a` for `|a| ≤ n`. -/
def sqrtHalves (a : AzInt) (n : AzNat) : AzNat × AzNat :=
  if a.sign then (n + a.abs, n - a.abs) else (n - a.abs, n + a.abs)

/-- The principal square root of `z`, if `z` is a square. -/
def checkedSqrt (z : AzGaussianInt) : Option AzGaussianInt :=
  if z.im.abs = 0 then
    (AzNat.checkedSqrt z.re.abs).map fun r => if z.re.sign then ⟨r.toAzInt, 0⟩ else ⟨0, r.toAzInt⟩
  else
    match AzNat.checkedSqrt (absSquared z) with
    | none => none
    | some n =>
      let h := sqrtHalves z.re n
      if h.1.isOdd then none
      else
        match AzNat.checkedSqrt (h.1 >>> 1), AzNat.checkedSqrt (h.2 >>> 1) with
        | some x, some y => some ⟨x.toAzInt, AzInt.mkNorm z.im.sign y⟩
        | _, _ => none

/-- All square roots of `z`, in the order of `lexCompare`. -/
def checkedSqrts (z : AzGaussianInt) : List AzGaussianInt :=
  match checkedSqrt z with
  | none => []
  | some r => if r = 0 then [r] else if lexLe r (-r) then [r, -r] else [-r, r]

end Azurite.AzGaussianInt
