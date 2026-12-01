/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Compare
public import Azurite.AzNat.Pow
public import Azurite.AzNat.ShiftRight
public import Azurite.AzNat.Size
public import Azurite.AzNat.Sub
public import Azurite.AzNat.TrailingZeros
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Logarithms of naturals in a general base

`floorLogBase b n`, `ceilingLogBase b n` and `checkedLogBase b n` are `⌊log_b n⌋`, `⌈log_b n⌉`
and the exact exponent when `n = b^e` (`none` for `b ≤ 1` or `n = 0`; the checked one is
`none` when `n` is not a power of `b`).

The floor is found by a binary search on the exponent (`floorLogSearch`, maintaining
`b^lo ≤ n < b^hi`), which only ever compares a power `b.pow e` with `n`.  A `Float` estimate of
`log₂ n / log₂ b` from the bit lengths and the top 64 bits of each (`approxLog2`) proposes a
bracket of width three around the estimate; the bracket is verified by two power comparisons
and used if valid, so a wrong estimate costs only the fallback to the bracket `[0, size n)`,
never correctness.  The ceiling and the checked logarithm are the floor plus one exactness test.
-/

namespace Azurite.AzNat

/-- A `Float` approximation of `log₂ m` for `m ≠ 0`: the top 64 bits as a `Float`, plus the
number of bits below them. -/
def approxLog2 (m : AzNat) : Float :=
  if m.size ≤ 64 then Float.log2 (m.limbs.getD 0 0).toFloat
  else Float.log2 ((m >>> (m.size - 64)).limbs.getD 0 0).toFloat + (m.size - 64).toFloat

/-- A `Float` estimate of `⌊log_b n⌋` (any value is acceptable: the bracket built from it is
verified before use). -/
def estimateLogBase (b n : AzNat) : Nat :=
  (approxLog2 n / approxLog2 b).toUInt64.toNat

/-- Binary search for `⌊log_b n⌋` inside `[lo, hi)`, maintaining `b^lo ≤ n < b^hi`. -/
def floorLogSearch (b n : AzNat) (lo hi : Nat) : Nat :=
  if _h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if b.pow mid ≤ n then floorLogSearch b n mid hi else floorLogSearch b n lo mid
  else lo
  termination_by hi - lo
  decreasing_by all_goals omega

/-- `⌊log_b n⌋` (`none` for `b ≤ 1` or `n = 0`). -/
def floorLogBase (b n : AzNat) : Option Nat :=
  if b.size ≤ 1 ∨ n = 0 then none
  else
    let e := estimateLogBase b n
    let lo := e - 1
    let hi := e + 2
    if b.pow lo ≤ n ∧ n < b.pow hi then some (floorLogSearch b n lo hi)
    else some (floorLogSearch b n 0 n.size)

/-- `⌈log_b n⌉` (`none` for `b ≤ 1` or `n = 0`). -/
def ceilingLogBase (b n : AzNat) : Option Nat :=
  (floorLogBase b n).map fun e => if b.pow e = n then e else e + 1

/-- `some e` if `n = b^e`, `none` otherwise (and for `b ≤ 1`), by the floor and one exactness
test. -/
def checkedLogBaseCore (b n : AzNat) : Option Nat :=
  (floorLogBase b n).bind fun e => if b.pow e = n then some e else none

/-- A cheap sufficient test that `n` is not a power of `b` from the 2-adic valuations
`tb = v₂(b)`, `tn = v₂(n)` and the bit lengths: if `n = b^e` then `tn = e · tb` and
`(size b − 1) e < size n ≤ size b · e + 1`.  It catches `n = m 2^t` with a huge `t` (an odd
base, or an even base whose power with that many factors `2` would be much longer). -/
def valuationGuard (b n : AzNat) : Bool :=
  let tb := b.trailingZeros.getD 0
  let tn := n.trailingZeros.getD 0
  if tb = 0 then decide (tn ≠ 0)
  else
    decide (tn % tb ≠ 0 ∨
      ¬ ((b.size - 1) * (tn / tb) < n.size ∧ n.size ≤ b.size * (tn / tb) + 1))

/-- A cheap sufficient test that `n` is not a power of `b`: `v₂(n − 1) + 3 > 2 size b +
size (size n)`, or `valuationGuard`.  (If `n = b^e` then `v₂(b^e − 1) + 3 ≤ 2 size b + size e`
by lifting the exponent, and `e < size n`.)  It catches `n = m 2^t + 1` and `n = m 2^t` with a
huge `t`, where computing a power of `b` of the size of `n` would be very expensive. -/
def notPowGuard (b n : AzNat) : Bool :=
  valuationGuard b n || decide (2 * b.size + n.size.size < (n - 1).trailingZeros.getD 0 + 3)

/-- `some e` if `n = b^e`, `none` otherwise (and for `b ≤ 1`). -/
def checkedLogBase (b n : AzNat) : Option Nat :=
  if notPowGuard b n then none else checkedLogBaseCore b n

end Azurite.AzNat
