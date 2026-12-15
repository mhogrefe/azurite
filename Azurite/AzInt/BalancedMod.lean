/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.Add
public import Azurite.AzNat.CompareDouble
public import Azurite.AzNat.Div
public import Azurite.AzNat.Sub
public import Azurite.AzNat.Pow2

@[expose] public section

/-!
# Balanced remainder

Malachite's `balanced_mod` on naturals: `AzNat.balancedMod x y` is the representative `r` of `x`
modulo `y` closest to zero, `-y/2 < r ≤ y/2` (a remainder of exactly `y/2` is positive).  It is an
`AzInt`, which is why it lives above `AzInt`.

One division with remainder `m = x % y`, then one `cmpDouble y m` (`y` against `2m`, without
forming `2m`): `m` when `2m ≤ y`, else `m - y`.  For `y = 0` the result is `x` (congruence modulo
`0` is equality; Malachite panics), which is also what Lean's `Int.bmod` convention gives.

Correctness: `Equiv/BalancedMod.lean` (`toInt_balancedMod`, `toInt_balancedMod_eq_neg_bmod`).
-/

namespace Azurite.AzNat

/-- The balanced remainder of `x` modulo `y`: congruent to `x`, in `(-y/2, y/2]`; `x` for
`y = 0`. -/
def balancedMod (x y : AzNat) : AzInt :=
  if y.limbs.size = 0 then AzInt.mkNorm true x
  else
    let m := x % y
    match cmpDouble y m with
    | .lt => AzInt.mkNorm false (y - m)
    | _ => AzInt.mkNorm true m

/-- The balanced remainder of `n` modulo `2^k` (Malachite's `balanced_mod_power_of_2`): the
`r ≡ n (mod 2^k)` with `−2^(k−1) < r ≤ 2^(k−1)`, and `0` for `k = 0`. -/
def balancedModPow2 (n : AzNat) (k : Nat) : AzInt := balancedMod n (AzNat.pow2 k)

end Azurite.AzNat
