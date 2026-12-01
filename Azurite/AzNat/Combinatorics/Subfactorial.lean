/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Mul
public import Azurite.AzNat.ToStringBase
public import Azurite.AzInt.Add
public import Azurite.AzInt.Mul
public import Azurite.AzInt.Conversion

@[expose] public section

/-!
## Subfactorial

`subfactorial n = !n`, the number of derangements of `n` objects (Mathlib's `numDerangements`,
defined by the recurrence `!(n+2) = (n+1) (!n + !(n+1))` and proved equal to the number of
fixed-point-free permutations of `Fin n`).

The computation uses the closed form `!n = Σ_{k=0}^{n} (−1)^k n!/k! = Σ_{k=0}^{n} (−1)^k
(k+1)(k+2)⋯n` by **binary splitting**: for an interval `(a, b]` let `P(a, b) = (a+1)⋯b` and
`T(a, b) = Σ_{k=a+1}^{b} (−1)^k (k+1)⋯b`; then for `a < m < b`

`P(a, b) = P(a, m) P(m, b)`, `T(a, b) = T(a, m) P(m, b) + T(m, b)`,

and `!n = P(0, n) + T(0, n)`.  Splitting at the midpoint keeps every multiplication balanced,
for a total cost of `O(M(n log n) log n)`; the sum `T` is carried as an `AzInt`.
-/

namespace Azurite.AzNat

/-- Binary splitting on `(a, b]`: `(P(a, b), T(a, b))` with `P(a, b) = (a+1)⋯b` and
`T(a, b) = Σ_{k=a+1}^{b} (−1)^k (k+1)⋯b`.  `fuel ≥ b − a` suffices (each half is shorter by at
least one). -/
def subfactorialSplit : Nat → Nat → Nat → AzNat × AzInt
  | 0, _, _ => (1, 0)
  | fuel + 1, a, b =>
    if b ≤ a then (1, 0)
    else if b = a + 1 then (ofNat b, if b % 2 = 0 then 1 else -1)
    else
      let m := (a + b) / 2
      let l := subfactorialSplit fuel a m
      let r := subfactorialSplit fuel m b
      (l.1 * r.1, l.2 * r.1.toAzInt + r.2)

/-- **Subfactorial** `!n`, the number of derangements of `n` objects. -/
def subfactorial (n : Nat) : AzNat :=
  let r := subfactorialSplit n 0 n
  (r.1.toAzInt + r.2).natAbs

end Azurite.AzNat

/-! ### Tests -/
