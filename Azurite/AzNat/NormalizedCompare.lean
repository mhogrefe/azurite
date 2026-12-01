/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.GetBits
public import Azurite.AzNat.Size
public import Azurite.AzNat.Compare
public import Azurite.AzNat.Equiv.GetBits
public import Azurite.AzNat.Equiv.Size
public import Azurite.AzNat.Equiv.Compare
public import Mathlib.Data.Nat.Size
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Normalized comparison (allocation-free `AzNat`)

`normalizedCompare x y` compares `x` and `y` as if their bit encodings were left-aligned to a
common length — equivalently, for positive inputs, it compares the reals `x / 2^(size x)` and
`y / 2^(size y)`, both in `[1/2, 1)`.

The implementation is **allocation-free**: instead of materialising a shifted copy of an operand,
it reads the `k`-th limb of `x · 2^shift` directly from `x`'s limbs via `getBitsAsLimb` (one
`UInt64`), comparing top-down against `y`'s limbs.

Correctness (`normalizedCompare_eq_cross`, in `Equiv/NormalizedCompare.lean`) is proved by
reducing the loop to the radix-`2^64` comparison of `x.toNat · 2^shift` and `y.toNat`, giving the
cross-multiplication form `compare (x.toNat · 2^(size y)) (y.toNat · 2^(size x))`.
-/

namespace Azurite.AzNat

/-! ### Implementation -/

/-- The `k`-th 64-bit limb of `a · 2^shift` (with `shift = 64·q + r`, `r < 64`), read directly from
`a`'s limbs without materialising the shifted value. Equals `a.toNat · 2^shift / 2^(64k) % 2^64`. -/
def shiftedLimb (a : AzNat) (q r k : Nat) (hr : r < 64) : UInt64 :=
  if k < q then 0
  else if k = q then (a.getBitsAsLimb 0 (64 - r) (by omega)) <<< UInt64.ofNat r
  else a.getBitsAsLimb (64 * (k - q) - r) (64 * (k - q) - r + 64) (by omega)

/-- Compare `a · 2^shift` against `b` (with `shift = 64·q + r`) by reading `a`'s shifted limbs on
the fly and `b`'s limbs via `getBitsAsLimb`, lexicographically from limb `k-1` down to `0`. -/
def cmpShiftedLimbs (a b : AzNat) (q r : Nat) (hr : r < 64) (k : Nat) : Ordering :=
  match k with
  | 0 => Ordering.eq
  | k + 1 =>
    match Ord.compare (shiftedLimb a q r k hr) (b.getBitsAsLimb (64 * k) (64 * k + 64) (by omega)) with
    | Ordering.eq => cmpShiftedLimbs a b q r hr k
    | o => o

/-- `normalizedCompare x y` compares `x` and `y` with their most-significant bits aligned.
Allocation-free: the size difference is absorbed by reading shifted limbs on the fly. -/
def normalizedCompare (x y : AzNat) : Ordering :=
  if x = 0 then
    if y = 0 then Ordering.eq else Ordering.lt
  else if y = 0 then
    Ordering.gt
  else
    let sx := x.size
    let sy := y.size
    if sx = sy then
      compare x y
    else if sx < sy then
      let shift := sy - sx
      cmpShiftedLimbs x y (shift / 64) (shift % 64) (Nat.mod_lt _ (by decide)) y.limbs.size
    else
      let shift := sx - sy
      (cmpShiftedLimbs y x (shift / 64) (shift % 64) (Nat.mod_lt _ (by decide)) x.limbs.size).swap

end Azurite.AzNat
