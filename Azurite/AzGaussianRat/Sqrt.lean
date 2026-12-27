/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
module

public import Azurite.AzGaussianRat.Unary
public import Azurite.AzGaussianInt.Sqrt

@[expose] public section

/-!
# Square roots of Gaussian rationals

`checkedSqrt z` is the principal square root of `z` if `z` is a square in `ℚ(i)`, and `none` otherwise; `checkedSqrts z` is
the list of all square roots, in the order by the real part and then the imaginary part.  They are Malachite's `checked_sqrt`
and `checked_sqrts` for `GaussianRational`.

For `z = S/L` in lowest terms, `z` is a square exactly when the Gaussian integer `S L` is one, and then
`√z = √(S L) / L`; the root is principal because `L` is positive.

The specifications are in `AzGaussianRat/Equiv/Sqrt.lean`.
-/

namespace Azurite.AzGaussianRat

/-- The principal square root of `z`, if `z` is a square: the root with a positive real part, or with the real part `0` and a
non-negative imaginary part. -/
def checkedSqrt (z : AzGaussianRat) : Option AzGaussianRat :=
  if z = 0 then some 0
  else
    (AzGaussianInt.checkedSqrt ⟨z.num.re * z.den.toAzInt, z.num.im * z.den.toAzInt⟩).map fun r => ofNumDen r z.den

/-- All square roots of `z`, in the order by the real part and then the imaginary part. -/
def checkedSqrts (z : AzGaussianRat) : List AzGaussianRat :=
  match checkedSqrt z with
  | none => []
  | some r => if r = 0 then [r] else if AzGaussianInt.lexLe r.num (-r.num) then [r, -r] else [-r, r]

end Azurite.AzGaussianRat
