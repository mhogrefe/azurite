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
public import Azurite.AzGaussianInt.Root

@[expose] public section

/-!
# Roots of Gaussian rationals

`checkedRoot z n` is the principal `n`-th root of `z` if `z` is an `n`-th power in `ℚ(i)`, and `none` otherwise (also for
`n = 0`); `checkedRoots z n` is the list of all `n`-th roots, in the order by the real part and then the imaginary part.  They
are Malachite's `checked_root` and `checked_roots` for `GaussianRational`.

For `z = S/L` in lowest terms, the denominator `D` of a root is found from `L` alone.  Its odd part is the `n`-th root of the
odd part of `L`.  For the power of `2`: if `(1 + i)^e` is the part of the root's denominator at the prime `1 + i`, then `D`
has `2^⌈e/2⌉` and `L` has `2^⌈ne/2⌉`, which leaves at most one `e`.  Then `Dⁿ/L` is a power of `2`, and the root is the
`n`-th root of the Gaussian integer `S Dⁿ/L`, divided by `D`.  Dividing by the positive `D` keeps the root principal.

The specifications are in `AzGaussianRat/Equiv/Root.lean`.
-/

namespace Azurite.AzGaussianRat

/-- The principal `n`-th root of `z`, if `z` is an `n`-th power and `n ≠ 0`: the numerator is the principal root of
`AzGaussianInt.checkedRoot`. -/
def checkedRoot (z : AzGaussianRat) (n : ℕ) : Option AzGaussianRat :=
  if n = 0 then none
  else if z = 0 then some 0
  else
    let lTwos := z.den.trailingZeros.getD 0
    match AzNat.kthRoot? (z.den >>> lTwos) n with
    | none => none
    | some dOdd =>
      let e := 2 * lTwos / n
      if (n * e + 1) / 2 ≠ lTwos then none
      else
        let dTwos := (e + 1) / 2
        let shift := n * dTwos - lTwos
        (AzGaussianInt.checkedRoot ⟨z.num.re <<< shift, z.num.im <<< shift⟩ n).map fun r => ofNumDen r (dOdd <<< dTwos)

/-- All `n`-th roots of `z`, in the order by the real part and then the imaginary part: the principal root times the
units `u` with `uⁿ = 1`. -/
def checkedRoots (z : AzGaussianRat) (n : ℕ) : List AzGaussianRat :=
  match checkedRoot z n with
  | none => []
  | some w =>
    if w = 0 then [w]
    else
      let g := Nat.gcd n 4
      (((List.range g).map fun j => AzGaussianInt.mulIPow w.num (j * (4 / g))).foldr AzGaussianInt.lexInsert []).map
        fun r => ofNumDen r w.den

end Azurite.AzGaussianRat
