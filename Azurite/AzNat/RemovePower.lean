/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Div
public import Azurite.AzNat.Mul
public import Azurite.AzNat.Size

@[expose] public section

/-!
# Removing the largest power of a factor

`removePower n f` is `some (n / f^k, k)` where `f^k` is the largest power of `f` dividing `n`
(Malachite's `remove_power`; the factor need not be prime). Zero is left alone with exponent
`0`. Malachite panics for `f ≤ 1`; here the result is `none`.

The recursion squares the factor: after removing one `f` from `n`, it removes the largest power
of `f²` from the quotient, then at most one more `f`. The depth is `O(log log n)`, and the
divisions are by `f, f², f⁴, …`.
-/

namespace Azurite.AzNat

/-- `(n / f^k, k)` for the largest `k` with `f^k ∣ n`, given `n ≠ 0`, `f ≥ 2`, and fuel with
`n < 2^fuel` (fuel never runs out then). -/
def removePowerAux (f n : AzNat) : Nat → AzNat × Nat
  | 0 => (n, 0)
  | fuel + 1 =>
    let qr := divMod n f
    if qr.2.limbs.size = 0 then
      let rk := removePowerAux (f * f) qr.1 fuel
      let qr2 := divMod rk.1 f
      if qr2.2.limbs.size = 0 then (qr2.1, 2 * rk.2 + 2) else (rk.1, 2 * rk.2 + 1)
    else (n, 0)

/-- `some (n / f^k, k)` for the largest power `f^k` dividing `n` (`(0, 0)` for `n = 0`); `none`
for `f ≤ 1`. -/
def removePower (n f : AzNat) : Option (AzNat × Nat) :=
  if f.size ≤ 1 then none
  else if n.limbs.size = 0 then some (0, 0)
  else some (removePowerAux f n n.size)

end Azurite.AzNat
