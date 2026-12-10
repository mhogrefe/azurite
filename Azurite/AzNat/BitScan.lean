/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.UInt64.TrailingZeros

@[expose] public section

/-!
# Bit scanning

* `indexOfNextTrueBit n i`: the least index `k ≥ i` with bit `k` of `n` set, or `none` if there
  is none (Malachite's `index_of_next_true_bit`).
* `indexOfNextFalseBit n i`: the least index `k ≥ i` with bit `k` of `n` clear; it always exists
  (Malachite's `index_of_next_false_bit`, which returns an `Option` that is always `some`).

Both scan a limb at a time with `UInt64.trailingZeros`.
-/

namespace Azurite.AzNat

/-- The limb `a[j]`, complemented when `flip`. -/
def scanLimb (a : Array UInt64) (flip : Bool) (j : Nat) (h : j < a.size) : UInt64 :=
  if flip then ~~~a[j] else a[j]

/-- The least bit index `k ≥ 64 j` within the limbs of `a` at which the bit of `a` differs from
`flip` (the first set bit when `flip = false`, the first clear bit when `flip = true`), or `none`
if all those bits equal `flip`. -/
def scanLimbs (a : Array UInt64) (flip : Bool) (j : Nat) : Option Nat :=
  if h : j < a.size then
    let x := scanLimb a flip j h
    if x ≠ 0 then some (j * 64 + x.trailingZeros) else scanLimbs a flip (j + 1)
  else none
  termination_by a.size - j

/-- The least index `k ≥ i` such that bit `k` of `n` is `true`, or `none` if there is none. -/
def indexOfNextTrueBit (n : AzNat) (i : Nat) : Option Nat :=
  if h : i / 64 < n.limbs.size then
    let x := n.limbs[i / 64] >>> UInt64.ofNat (i % 64)
    if x ≠ 0 then some (i + x.trailingZeros) else scanLimbs n.limbs false (i / 64 + 1)
  else none

/-- The least index `k ≥ i` such that bit `k` of `n` is `false`. -/
def indexOfNextFalseBit (n : AzNat) (i : Nat) : Nat :=
  if h : i / 64 < n.limbs.size then
    let x := (~~~n.limbs[i / 64]) >>> UInt64.ofNat (i % 64)
    if x ≠ 0 then i + x.trailingZeros
    else (scanLimbs n.limbs true (i / 64 + 1)).getD (n.limbs.size * 64)
  else i

end Azurite.AzNat
