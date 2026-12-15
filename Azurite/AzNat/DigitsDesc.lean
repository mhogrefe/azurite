/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.LimbDigits
public import Azurite.AzNat.OfLimbDigits
public import Azurite.AzNat.LimbDigitsPow2
public import Azurite.AzNat.OfLimbDigitsPow2
public import Azurite.AzNat.NarrowDigits
public import Azurite.AzNat.OfLimbs

@[expose] public section

/-!
# Descending digit orders and checked digit constructors

Malachite has a `_desc` form of every `_asc` digit function, and its `from_digits` functions return
`None` when a digit is not below the base. For each limb width (`UInt64` limbs, `UInt32`,
`UInt16`, `UInt8`, `USize`):

* `…Desc`: the digits most significant first (`limbDigitsDesc`, `digitsUInt8Desc`, …,
  `limbDigitsPow2Desc`, `digitsPow2UInt8Desc`, …);
* `…?`: the constructor with the digits checked, `none` unless the base is at least 2 (for
  `2^k`: `1 ≤ k ≤` the width) and every digit is below it (`ofLimbDigits?`, `ofDigitsUInt8?`, …,
  `ofLimbDigitsPow2?`, `ofDigitsPow2UInt8?`, …), and its descending form `…Desc?`;
* `limbsDesc n`, `ofLimbsDesc ls`: the limbs most significant first.

Correctness: `Azurite/AzNat/Equiv/DigitsDesc.lean`.
-/

namespace Azurite.AzNat

/-- `limbDigits`, most significant digit first. -/
def limbDigitsDesc (b : UInt64) (n : AzNat) : Array UInt64 := (n.limbDigits b).reverse

/-- `ofLimbDigits` with the digits checked: `none` unless `2 ≤ b` and every digit is below `b`. -/
def ofLimbDigits? (b : UInt64) (ds : Array UInt64) : Option AzNat :=
  if 2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true then some (ofLimbDigits b ds) else none

/-- `ofLimbDigits?`, most significant digit first. -/
def ofLimbDigitsDesc? (b : UInt64) (ds : Array UInt64) : Option AzNat := ofLimbDigits? b ds.reverse

/-- `limbDigitsPow2`, most significant digit first. -/
def limbDigitsPow2Desc (k : Nat) (n : AzNat) : Array UInt64 := (n.limbDigitsPow2 k).reverse

/-- `ofLimbDigitsPow2` with the digits checked: `none` unless `1 ≤ k ≤ 64` and every digit is below
`2^k`. -/
def ofLimbDigitsPow2? (k : Nat) (ds : Array UInt64) : Option AzNat :=
  if 1 ≤ k ∧ k ≤ 64 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true then
    some (ofLimbDigitsPow2 k ds)
  else none

/-- `ofLimbDigitsPow2?`, most significant digit first. -/
def ofLimbDigitsPow2Desc? (k : Nat) (ds : Array UInt64) : Option AzNat := ofLimbDigitsPow2? k ds.reverse

/-- `digitsUInt32`, most significant digit first. -/
def digitsUInt32Desc (b : UInt32) (n : AzNat) : Array UInt32 := (n.digitsUInt32 b).reverse

/-- `ofDigitsUInt32` with the digits checked: `none` unless `2 ≤ b` and every digit is below `b`. -/
def ofDigitsUInt32? (b : UInt32) (ds : Array UInt32) : Option AzNat :=
  if 2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true then some (ofDigitsUInt32 b ds) else none

/-- `ofDigitsUInt32?`, most significant digit first. -/
def ofDigitsUInt32Desc? (b : UInt32) (ds : Array UInt32) : Option AzNat := ofDigitsUInt32? b ds.reverse

/-- `digitsPow2UInt32`, most significant digit first. -/
def digitsPow2UInt32Desc (k : Nat) (n : AzNat) : Array UInt32 := (n.digitsPow2UInt32 k).reverse

/-- `ofDigitsPow2UInt32` with the digits checked: `none` unless `1 ≤ k ≤ 32` and every digit is below
`2^k`. -/
def ofDigitsPow2UInt32? (k : Nat) (ds : Array UInt32) : Option AzNat :=
  if 1 ≤ k ∧ k ≤ 32 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true then
    some (ofDigitsPow2UInt32 k ds)
  else none

/-- `ofDigitsPow2UInt32?`, most significant digit first. -/
def ofDigitsPow2UInt32Desc? (k : Nat) (ds : Array UInt32) : Option AzNat := ofDigitsPow2UInt32? k ds.reverse

/-- `digitsUInt16`, most significant digit first. -/
def digitsUInt16Desc (b : UInt16) (n : AzNat) : Array UInt16 := (n.digitsUInt16 b).reverse

/-- `ofDigitsUInt16` with the digits checked: `none` unless `2 ≤ b` and every digit is below `b`. -/
def ofDigitsUInt16? (b : UInt16) (ds : Array UInt16) : Option AzNat :=
  if 2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true then some (ofDigitsUInt16 b ds) else none

/-- `ofDigitsUInt16?`, most significant digit first. -/
def ofDigitsUInt16Desc? (b : UInt16) (ds : Array UInt16) : Option AzNat := ofDigitsUInt16? b ds.reverse

/-- `digitsPow2UInt16`, most significant digit first. -/
def digitsPow2UInt16Desc (k : Nat) (n : AzNat) : Array UInt16 := (n.digitsPow2UInt16 k).reverse

/-- `ofDigitsPow2UInt16` with the digits checked: `none` unless `1 ≤ k ≤ 16` and every digit is below
`2^k`. -/
def ofDigitsPow2UInt16? (k : Nat) (ds : Array UInt16) : Option AzNat :=
  if 1 ≤ k ∧ k ≤ 16 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true then
    some (ofDigitsPow2UInt16 k ds)
  else none

/-- `ofDigitsPow2UInt16?`, most significant digit first. -/
def ofDigitsPow2UInt16Desc? (k : Nat) (ds : Array UInt16) : Option AzNat := ofDigitsPow2UInt16? k ds.reverse

/-- `digitsUInt8`, most significant digit first. -/
def digitsUInt8Desc (b : UInt8) (n : AzNat) : Array UInt8 := (n.digitsUInt8 b).reverse

/-- `ofDigitsUInt8` with the digits checked: `none` unless `2 ≤ b` and every digit is below `b`. -/
def ofDigitsUInt8? (b : UInt8) (ds : Array UInt8) : Option AzNat :=
  if 2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true then some (ofDigitsUInt8 b ds) else none

/-- `ofDigitsUInt8?`, most significant digit first. -/
def ofDigitsUInt8Desc? (b : UInt8) (ds : Array UInt8) : Option AzNat := ofDigitsUInt8? b ds.reverse

/-- `digitsPow2UInt8`, most significant digit first. -/
def digitsPow2UInt8Desc (k : Nat) (n : AzNat) : Array UInt8 := (n.digitsPow2UInt8 k).reverse

/-- `ofDigitsPow2UInt8` with the digits checked: `none` unless `1 ≤ k ≤ 8` and every digit is below
`2^k`. -/
def ofDigitsPow2UInt8? (k : Nat) (ds : Array UInt8) : Option AzNat :=
  if 1 ≤ k ∧ k ≤ 8 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true then
    some (ofDigitsPow2UInt8 k ds)
  else none

/-- `ofDigitsPow2UInt8?`, most significant digit first. -/
def ofDigitsPow2UInt8Desc? (k : Nat) (ds : Array UInt8) : Option AzNat := ofDigitsPow2UInt8? k ds.reverse

/-- `digitsUSize`, most significant digit first. -/
def digitsUSizeDesc (b : USize) (n : AzNat) : Array USize := (n.digitsUSize b).reverse

/-- `ofDigitsUSize` with the digits checked: `none` unless `2 ≤ b` and every digit is below `b`. -/
def ofDigitsUSize? (b : USize) (ds : Array USize) : Option AzNat :=
  if 2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true then some (ofDigitsUSize b ds) else none

/-- `ofDigitsUSize?`, most significant digit first. -/
def ofDigitsUSizeDesc? (b : USize) (ds : Array USize) : Option AzNat := ofDigitsUSize? b ds.reverse

/-- `digitsPow2USize`, most significant digit first. -/
def digitsPow2USizeDesc (k : Nat) (n : AzNat) : Array USize := (n.digitsPow2USize k).reverse

/-- `ofDigitsPow2USize` with the digits checked: `none` unless `1 ≤ k ≤ System.Platform.numBits` and every digit is below
`2^k`. -/
def ofDigitsPow2USize? (k : Nat) (ds : Array USize) : Option AzNat :=
  if 1 ≤ k ∧ k ≤ System.Platform.numBits ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true then
    some (ofDigitsPow2USize k ds)
  else none

/-- `ofDigitsPow2USize?`, most significant digit first. -/
def ofDigitsPow2USizeDesc? (k : Nat) (ds : Array USize) : Option AzNat := ofDigitsPow2USize? k ds.reverse

/-- The limbs of `n`, most significant first (Malachite's `to_limbs_desc`). -/
def limbsDesc (n : AzNat) : Array UInt64 := n.limbs.reverse

/-- The natural with limbs `ls`, most significant first (Malachite's `from_limbs_desc`); leading
zero limbs are allowed. -/
def ofLimbsDesc (ls : Array UInt64) : AzNat := ofLimbs ls.reverse

end Azurite.AzNat
