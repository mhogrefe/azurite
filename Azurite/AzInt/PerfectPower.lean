/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.Add
public import Azurite.AzInt.Conversion
public import Azurite.AzNat.PerfectPower
public import Azurite.AzNat.Pow

@[expose] public section

/-!
# Perfect powers of integers

Malachite's `IsPower` and `ExpressAsPower` for `Integer`, on top of
`AzNat.expressAsPower`/`AzNat.isPerfectPower` (the 2-adic search is not repeated).

* `expressAsPower z`: for `z ≥ 0` the natural decomposition (`(0, 2)`, `(1, 2)` for `0`,
  `1`); `(-1, 3)` for `-1`; for `z ≤ -2`, with `|z| = b ^ K` (`b` not a perfect power) and
  `K = 2 ^ v o`, `o` odd: `none` when `o = 1` (every exponent of `|z|` divides `K`, so
  none is odd), else `(-(b ^ 2 ^ v), o)`, `o` the largest odd exponent (`-512 ↦ (-2, 9)`).
* `isPerfectPower z`: the natural test for `z ≥ 0`, else whether `expressAsPower` succeeds.

Correctness: `Equiv/PerfectPower.lean`.
-/

namespace Azurite.AzInt

/-- `(v, o)` with `2 ^ v * o = K` and `o` odd (for `0 < K ≤ fuel`). -/
def twoAdicSplit : ℕ → ℕ → ℕ × ℕ
  | 0, K => (0, K)
  | fuel + 1, K =>
    if K % 2 = 0 ∧ 0 < K then
      let r := twoAdicSplit fuel (K / 2)
      (r.1 + 1, r.2)
    else (0, K)

/-- **Perfect-power decomposition of an integer**: `some (x, k)` with `x ^ k = z`, `k > 1`,
`k` odd when `z < 0`, and `k` the largest such exponent for `|z| ≥ 2`; `none` if `z` is
not a perfect power. -/
def expressAsPower (z : AzInt) : Option (AzInt × ℕ) :=
  if z.sign then (AzNat.expressAsPower z.abs).map fun (b, k) => (b.toAzInt, k)
  else if z.abs.beqUInt64 1 then some (-1, 3)
  else
    match AzNat.expressAsPower z.abs with
    | none => none
    | some (b, K) =>
      let vo := twoAdicSplit K K
      if vo.2 = 1 then none else some (-(b.pow (2 ^ vo.1)).toAzInt, vo.2)

/-- **Perfect-power test for integers**: `z = x ^ k` for an integer `x` and some `k > 1`. -/
def isPerfectPower (z : AzInt) : Bool :=
  if z.sign then AzNat.isPerfectPower z.abs else (expressAsPower z).isSome

end Azurite.AzInt
