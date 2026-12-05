/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.AzNat.Compare
public import Azurite.Algorithm.Named

@[expose] public section

namespace Azurite

structure AzInt where
  sign : Bool
  abs : AzNat
  zero_sign : abs = 0 → sign = true
  deriving DecidableEq

/-- Malachite's `Named`. -/
instance : Named AzInt := ⟨"AzInt"⟩

instance : OfNat AzInt 0 := ⟨{ sign := true, abs := 0, zero_sign := fun _ => rfl}⟩
instance : OfNat AzInt 1 := ⟨{ sign := true, abs := 1, zero_sign := by intro h; contradiction}⟩

instance : Zero AzInt := ⟨0⟩
instance : One AzInt := ⟨1⟩

instance : Inhabited AzInt := ⟨0⟩

def AzInt.beqUInt64 (z : AzInt) (u : UInt64) : Bool :=
  z.sign && z.abs.beqUInt64 u

def AzInt.beqInt64 (z : AzInt) (i : Int64) : Bool :=
  if i ≥ 0 then
    z.sign && z.abs.beqUInt64 i.toUInt64
  else
    (!z.sign) && z.abs.beqUInt64 (-i).toUInt64

def AzInt.beqAzNat (z : AzInt) (a : AzNat) : Bool :=
  z.sign && (z.abs == a)

def AzInt.compareUInt64 (z : AzInt) (u : UInt64) : Ordering :=
  if z.sign then z.abs.compareUInt64 u else .lt

def AzInt.compareInt64 (z : AzInt) (i : Int64) : Ordering :=
  if z.sign then
    if i < 0 then .gt else z.abs.compareUInt64 i.toUInt64
  else
    if i < 0 then (z.abs.compareUInt64 (-i).toUInt64).swap
    else .lt

def AzInt.compareAzNat (z : AzInt) (a : AzNat) : Ordering :=
  if z.sign then Ord.compare z.abs a else .lt


/-! ### Narrower machine integers, by widening to 64 bits -/

/-- `z` equals `u` (Malachite's `PartialEq<u32>`); widens `u` to a `UInt64`. -/
def AzInt.beqUInt32 (z : AzInt) (u : UInt32) : Bool := z.beqUInt64 u.toUInt64

/-- `z` equals `u` (Malachite's `PartialEq<u16>`); widens `u` to a `UInt64`. -/
def AzInt.beqUInt16 (z : AzInt) (u : UInt16) : Bool := z.beqUInt64 u.toUInt64

/-- `z` equals `u` (Malachite's `PartialEq<u8>`); widens `u` to a `UInt64`. -/
def AzInt.beqUInt8 (z : AzInt) (u : UInt8) : Bool := z.beqUInt64 u.toUInt64

/-- `z` equals `u` (Malachite's `PartialEq<usize>`); widens `u` to a `UInt64`. -/
def AzInt.beqUSize (z : AzInt) (u : USize) : Bool := z.beqUInt64 u.toUInt64

/-- `z` equals `i` (Malachite's `PartialEq<i32>`); widens `i` to an `Int64`. -/
def AzInt.beqInt32 (z : AzInt) (i : Int32) : Bool := z.beqInt64 i.toInt64

/-- `z` equals `i` (Malachite's `PartialEq<i16>`); widens `i` to an `Int64`. -/
def AzInt.beqInt16 (z : AzInt) (i : Int16) : Bool := z.beqInt64 i.toInt64

/-- `z` equals `i` (Malachite's `PartialEq<i8>`); widens `i` to an `Int64`. -/
def AzInt.beqInt8 (z : AzInt) (i : Int8) : Bool := z.beqInt64 i.toInt64

/-- `z` equals `i` (Malachite's `PartialEq<isize>`); widens `i` to an `Int64`. -/
def AzInt.beqISize (z : AzInt) (i : ISize) : Bool := z.beqInt64 i.toInt64

/-- `z` compared with `u` (Malachite's `PartialOrd<u32>`); widens `u` to a `UInt64`. -/
def AzInt.compareUInt32 (z : AzInt) (u : UInt32) : Ordering :=
  z.compareUInt64 u.toUInt64

/-- `z` compared with `u` (Malachite's `PartialOrd<u16>`); widens `u` to a `UInt64`. -/
def AzInt.compareUInt16 (z : AzInt) (u : UInt16) : Ordering :=
  z.compareUInt64 u.toUInt64

/-- `z` compared with `u` (Malachite's `PartialOrd<u8>`); widens `u` to a `UInt64`. -/
def AzInt.compareUInt8 (z : AzInt) (u : UInt8) : Ordering :=
  z.compareUInt64 u.toUInt64

/-- `z` compared with `u` (Malachite's `PartialOrd<usize>`); widens `u` to a `UInt64`. -/
def AzInt.compareUSize (z : AzInt) (u : USize) : Ordering :=
  z.compareUInt64 u.toUInt64

/-- `z` compared with `i` (Malachite's `PartialOrd<i32>`); widens `i` to an `Int64`. -/
def AzInt.compareInt32 (z : AzInt) (i : Int32) : Ordering :=
  z.compareInt64 i.toInt64

/-- `z` compared with `i` (Malachite's `PartialOrd<i16>`); widens `i` to an `Int64`. -/
def AzInt.compareInt16 (z : AzInt) (i : Int16) : Ordering :=
  z.compareInt64 i.toInt64

/-- `z` compared with `i` (Malachite's `PartialOrd<i8>`); widens `i` to an `Int64`. -/
def AzInt.compareInt8 (z : AzInt) (i : Int8) : Ordering :=
  z.compareInt64 i.toInt64

/-- `z` compared with `i` (Malachite's `PartialOrd<isize>`); widens `i` to an `Int64`. -/
def AzInt.compareISize (z : AzInt) (i : ISize) : Ordering :=
  z.compareInt64 i.toInt64

end Azurite
