/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Basic
public import Azurite.AzNat.OfLimbs

@[expose] public section

def UInt64.toAzNat (u : UInt64) : Azurite.AzNat :=
  if h : u = 0 then
    ⟨#[], by simp⟩
  else
    ⟨#[u], by
      intro hc
      have h1 : #[u].back? = some u := rfl
      rw [h1] at hc
      simp at hc
      contradiction⟩

def UInt32.toAzNat (u : UInt32) : Azurite.AzNat := u.toUInt64.toAzNat
def UInt16.toAzNat (u : UInt16) : Azurite.AzNat := u.toUInt64.toAzNat
def UInt8.toAzNat (u : UInt8) : Azurite.AzNat := u.toUInt64.toAzNat
def USize.toAzNat (u : USize) : Azurite.AzNat := u.toUInt64.toAzNat

def Int64.toAzNatClampNeg (i : Int64) : Azurite.AzNat :=
  if i < 0 then
    ⟨#[], by simp⟩
  else
    i.toUInt64.toAzNat

def Int32.toAzNatClampNeg (i : Int32) : Azurite.AzNat := i.toInt64.toAzNatClampNeg
def Int16.toAzNatClampNeg (i : Int16) : Azurite.AzNat := i.toInt64.toAzNatClampNeg
def Int8.toAzNatClampNeg (i : Int8) : Azurite.AzNat := i.toInt64.toAzNatClampNeg
def ISize.toAzNatClampNeg (i : ISize) : Azurite.AzNat := i.toInt64.toAzNatClampNeg

/-! Fallible conversions from the signed types (Malachite's `TryFrom<i8>`, …,
`TryFrom<isize>` for `Natural`): `none` for a negative value. -/

/-- `some i` for `i ≥ 0`, `none` for a negative `i`. -/
def Int64.toAzNat? (i : Int64) : Option Azurite.AzNat :=
  if i < 0 then none else some i.toAzNatClampNeg
def Int32.toAzNat? (i : Int32) : Option Azurite.AzNat := i.toInt64.toAzNat?
def Int16.toAzNat? (i : Int16) : Option Azurite.AzNat := i.toInt64.toAzNat?
def Int8.toAzNat? (i : Int8) : Option Azurite.AzNat := i.toInt64.toAzNat?
def ISize.toAzNat? (i : ISize) : Option Azurite.AzNat := i.toInt64.toAzNat?

/-! Whether the value is an `AzNat` (Malachite's `ConvertibleFrom<i8>`, …, `ConvertibleFrom<isize>`
for `Natural`): `i ≥ 0`. -/

/-- `true` exactly when `i ≥ 0`, that is when `toAzNat?` succeeds. -/
def Int64.convertibleToAzNat (i : Int64) : Bool := !decide (i < 0)
def Int32.convertibleToAzNat (i : Int32) : Bool := i.toInt64.convertibleToAzNat
def Int16.convertibleToAzNat (i : Int16) : Bool := i.toInt64.convertibleToAzNat
def Int8.convertibleToAzNat (i : Int8) : Bool := i.toInt64.convertibleToAzNat
def ISize.convertibleToAzNat (i : ISize) : Bool := i.toInt64.convertibleToAzNat

namespace Azurite.AzNat

def toUInt64 (n : AzNat) : UInt64 :=
  if h : n.limbs.size > 0 then n.limbs[0] else 0

def toUInt32 (n : AzNat) : UInt32 := n.toUInt64.toUInt32
def toUInt16 (n : AzNat) : UInt16 := n.toUInt64.toUInt16
def toUInt8 (n : AzNat) : UInt8 := n.toUInt64.toUInt8
def toUSize (n : AzNat) : USize := n.toUInt64.toUSize

def toInt64 (n : AzNat) : Int64 := n.toUInt64.toInt64
def toInt32 (n : AzNat) : Int32 := n.toUInt64.toUInt32.toInt32
def toInt16 (n : AzNat) : Int16 := n.toUInt64.toUInt16.toInt16
def toInt8 (n : AzNat) : Int8 := n.toUInt64.toUInt8.toInt8
def toISize (n : AzNat) : ISize := n.toUInt64.toUSize.toISize

end Azurite.AzNat
