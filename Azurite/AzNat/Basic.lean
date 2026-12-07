/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
public import Azurite.Algorithm.Named
@[expose] public section

namespace Azurite

structure AzNat where
  limbs : Array UInt64
  last_ne_zero : limbs.back? ≠ some 0
  deriving DecidableEq

/-- Malachite's `Named`. -/
instance : Named AzNat := ⟨"AzNat"⟩

instance : OfNat AzNat 0 := ⟨⟨#[], by simp⟩⟩
instance : OfNat AzNat 1 := ⟨⟨#[1], by decide⟩⟩

instance : Zero AzNat := ⟨0⟩
instance : One AzNat := ⟨1⟩

instance : Inhabited AzNat := ⟨0⟩

def AzNat.beqUInt64 (a : AzNat) (u : UInt64) : Bool :=
  match a.limbs.size with
  | 0 => u == 0
  | 1 => a.limbs.back? == some u
  | _ => false

def AzNat.beqInt64 (a : AzNat) (i : Int64) : Bool :=
  (i ≥ 0) && a.beqUInt64 i.toUInt64

def AzNat.compareUInt64 (a : AzNat) (u : UInt64) : Ordering :=
  match h : a.limbs.size with
  | 0 => if u == 0 then .eq else .lt
  | 1 => Ord.compare a.limbs[0] u
  | _ + 2 => .gt

def AzNat.compareInt64 (a : AzNat) (i : Int64) : Ordering :=
  if i < 0 then .gt else a.compareUInt64 i.toUInt64

/-- `|i|` as a `UInt64`, exact for every `Int64` (`|−2^63| = 2^63`; Rust's `unsigned_abs`). -/
def AzNat.unsignedAbsInt64 (i : Int64) : UInt64 :=
  if i < 0 then 0 - i.toUInt64 else i.toUInt64

/-- Whether `a = |u|`: Malachite's `eq_abs` against an unsigned primitive integer (`|u| = u`). -/
def AzNat.eqAbsUInt64 (a : AzNat) (u : UInt64) : Bool := a.beqUInt64 u

/-- Whether `a = |i|`: Malachite's `eq_abs` against a signed primitive integer. -/
def AzNat.eqAbsInt64 (a : AzNat) (i : Int64) : Bool := a.beqUInt64 (AzNat.unsignedAbsInt64 i)

/-- `a` compared with `|u|`: Malachite's `partial_cmp_abs` against an unsigned primitive integer
(always defined for a `Natural`, so an `Ordering` rather than an `Option Ordering`). -/
def AzNat.compareAbsUInt64 (a : AzNat) (u : UInt64) : Ordering := a.compareUInt64 u

/-- `a` compared with `|i|`: Malachite's `partial_cmp_abs` against a signed primitive integer. -/
def AzNat.compareAbsInt64 (a : AzNat) (i : Int64) : Ordering :=
  a.compareUInt64 (AzNat.unsignedAbsInt64 i)


/-! ### Narrower machine integers, by widening to 64 bits -/

/-- `a` equals `u` (Malachite's `PartialEq<u32>`); widens `u` to a `UInt64`. -/
def AzNat.beqUInt32 (a : AzNat) (u : UInt32) : Bool := a.beqUInt64 u.toUInt64

/-- `a` equals `u` (Malachite's `PartialEq<u16>`); widens `u` to a `UInt64`. -/
def AzNat.beqUInt16 (a : AzNat) (u : UInt16) : Bool := a.beqUInt64 u.toUInt64

/-- `a` equals `u` (Malachite's `PartialEq<u8>`); widens `u` to a `UInt64`. -/
def AzNat.beqUInt8 (a : AzNat) (u : UInt8) : Bool := a.beqUInt64 u.toUInt64

/-- `a` equals `u` (Malachite's `PartialEq<usize>`); widens `u` to a `UInt64`. -/
def AzNat.beqUSize (a : AzNat) (u : USize) : Bool := a.beqUInt64 u.toUInt64

/-- `a` equals `i` (Malachite's `PartialEq<i32>`); widens `i` to an `Int64`. -/
def AzNat.beqInt32 (a : AzNat) (i : Int32) : Bool := a.beqInt64 i.toInt64

/-- `a` equals `i` (Malachite's `PartialEq<i16>`); widens `i` to an `Int64`. -/
def AzNat.beqInt16 (a : AzNat) (i : Int16) : Bool := a.beqInt64 i.toInt64

/-- `a` equals `i` (Malachite's `PartialEq<i8>`); widens `i` to an `Int64`. -/
def AzNat.beqInt8 (a : AzNat) (i : Int8) : Bool := a.beqInt64 i.toInt64

/-- `a` equals `i` (Malachite's `PartialEq<isize>`); widens `i` to an `Int64`. -/
def AzNat.beqISize (a : AzNat) (i : ISize) : Bool := a.beqInt64 i.toInt64

/-- `a` compared with `u` (Malachite's `PartialOrd<u32>`); widens `u` to a `UInt64`. -/
def AzNat.compareUInt32 (a : AzNat) (u : UInt32) : Ordering :=
  a.compareUInt64 u.toUInt64

/-- `a` compared with `u` (Malachite's `PartialOrd<u16>`); widens `u` to a `UInt64`. -/
def AzNat.compareUInt16 (a : AzNat) (u : UInt16) : Ordering :=
  a.compareUInt64 u.toUInt64

/-- `a` compared with `u` (Malachite's `PartialOrd<u8>`); widens `u` to a `UInt64`. -/
def AzNat.compareUInt8 (a : AzNat) (u : UInt8) : Ordering :=
  a.compareUInt64 u.toUInt64

/-- `a` compared with `u` (Malachite's `PartialOrd<usize>`); widens `u` to a `UInt64`. -/
def AzNat.compareUSize (a : AzNat) (u : USize) : Ordering :=
  a.compareUInt64 u.toUInt64

/-- `a` compared with `i` (Malachite's `PartialOrd<i32>`); widens `i` to an `Int64`. -/
def AzNat.compareInt32 (a : AzNat) (i : Int32) : Ordering :=
  a.compareInt64 i.toInt64

/-- `a` compared with `i` (Malachite's `PartialOrd<i16>`); widens `i` to an `Int64`. -/
def AzNat.compareInt16 (a : AzNat) (i : Int16) : Ordering :=
  a.compareInt64 i.toInt64

/-- `a` compared with `i` (Malachite's `PartialOrd<i8>`); widens `i` to an `Int64`. -/
def AzNat.compareInt8 (a : AzNat) (i : Int8) : Ordering :=
  a.compareInt64 i.toInt64

/-- `a` compared with `i` (Malachite's `PartialOrd<isize>`); widens `i` to an `Int64`. -/
def AzNat.compareISize (a : AzNat) (i : ISize) : Ordering :=
  a.compareInt64 i.toInt64

/-! ### `eq_abs` and `partial_cmp_abs` against narrower machine integers, by widening -/

/-- Whether `a = |u|` (Malachite's `eq_abs` against a `u32`); widens `u` to a `UInt64`. -/
def AzNat.eqAbsUInt32 (a : AzNat) (u : UInt32) : Bool := a.eqAbsUInt64 u.toUInt64

/-- Whether `a = |u|` (Malachite's `eq_abs` against a `u16`); widens `u` to a `UInt64`. -/
def AzNat.eqAbsUInt16 (a : AzNat) (u : UInt16) : Bool := a.eqAbsUInt64 u.toUInt64

/-- Whether `a = |u|` (Malachite's `eq_abs` against a `u8`); widens `u` to a `UInt64`. -/
def AzNat.eqAbsUInt8 (a : AzNat) (u : UInt8) : Bool := a.eqAbsUInt64 u.toUInt64

/-- Whether `a = |u|` (Malachite's `eq_abs` against a `usize`); widens `u` to a `UInt64`. -/
def AzNat.eqAbsUSize (a : AzNat) (u : USize) : Bool := a.eqAbsUInt64 u.toUInt64

/-- Whether `a = |i|` (Malachite's `eq_abs` against an `i32`); widens `i` to an `Int64`. -/
def AzNat.eqAbsInt32 (a : AzNat) (i : Int32) : Bool := a.eqAbsInt64 i.toInt64

/-- Whether `a = |i|` (Malachite's `eq_abs` against an `i16`); widens `i` to an `Int64`. -/
def AzNat.eqAbsInt16 (a : AzNat) (i : Int16) : Bool := a.eqAbsInt64 i.toInt64

/-- Whether `a = |i|` (Malachite's `eq_abs` against an `i8`); widens `i` to an `Int64`. -/
def AzNat.eqAbsInt8 (a : AzNat) (i : Int8) : Bool := a.eqAbsInt64 i.toInt64

/-- Whether `a = |i|` (Malachite's `eq_abs` against an `isize`); widens `i` to an `Int64`. -/
def AzNat.eqAbsISize (a : AzNat) (i : ISize) : Bool := a.eqAbsInt64 i.toInt64

/-- `a` compared with `|u|` (Malachite's `partial_cmp_abs` against a `u32`); widens `u` to a
`UInt64`. -/
def AzNat.compareAbsUInt32 (a : AzNat) (u : UInt32) : Ordering := a.compareAbsUInt64 u.toUInt64

/-- `a` compared with `|u|` (Malachite's `partial_cmp_abs` against a `u16`); widens `u` to a
`UInt64`. -/
def AzNat.compareAbsUInt16 (a : AzNat) (u : UInt16) : Ordering := a.compareAbsUInt64 u.toUInt64

/-- `a` compared with `|u|` (Malachite's `partial_cmp_abs` against a `u8`); widens `u` to a
`UInt64`. -/
def AzNat.compareAbsUInt8 (a : AzNat) (u : UInt8) : Ordering := a.compareAbsUInt64 u.toUInt64

/-- `a` compared with `|u|` (Malachite's `partial_cmp_abs` against a `usize`); widens `u` to a
`UInt64`. -/
def AzNat.compareAbsUSize (a : AzNat) (u : USize) : Ordering := a.compareAbsUInt64 u.toUInt64

/-- `a` compared with `|i|` (Malachite's `partial_cmp_abs` against an `i32`); widens `i` to an
`Int64`. -/
def AzNat.compareAbsInt32 (a : AzNat) (i : Int32) : Ordering := a.compareAbsInt64 i.toInt64

/-- `a` compared with `|i|` (Malachite's `partial_cmp_abs` against an `i16`); widens `i` to an
`Int64`. -/
def AzNat.compareAbsInt16 (a : AzNat) (i : Int16) : Ordering := a.compareAbsInt64 i.toInt64

/-- `a` compared with `|i|` (Malachite's `partial_cmp_abs` against an `i8`); widens `i` to an
`Int64`. -/
def AzNat.compareAbsInt8 (a : AzNat) (i : Int8) : Ordering := a.compareAbsInt64 i.toInt64

/-- `a` compared with `|i|` (Malachite's `partial_cmp_abs` against an `isize`); widens `i` to an
`Int64`. -/
def AzNat.compareAbsISize (a : AzNat) (i : ISize) : Ordering := a.compareAbsInt64 i.toInt64

end Azurite
