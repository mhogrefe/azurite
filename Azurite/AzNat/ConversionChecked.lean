/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Conversion
public import Azurite.AzNat.Size

@[expose] public section

/-!
# Checked conversions to the primitive integer types

`n.toUInt64?`, …, `n.toISize?`: `some` of the value when it fits the type, `none` otherwise
(Malachite's `TryFrom<Natural>` for every primitive integer), and the saturating and
overflowing conversions and the convertibility tests (`SaturatingFrom`, `OverflowingFrom`,
`ConvertibleFrom`).  A value fits when its bit length
`size` is at most the width of an unsigned type, or one less than the width of a signed one;
then the wrapping conversion (`toUInt64`, …, `toISize`) is exact.  The values are in
`Equiv/ConversionChecked.lean`.
-/

namespace Azurite.AzNat

/-- `some n` if `n < 2^(64)`, else `none`. -/
def toUInt64? (n : AzNat) : Option UInt64 := if n.size ≤ 64 then some n.toUInt64 else none

/-- `some n` if `n < 2^(32)`, else `none`. -/
def toUInt32? (n : AzNat) : Option UInt32 := if n.size ≤ 32 then some n.toUInt32 else none

/-- `some n` if `n < 2^(16)`, else `none`. -/
def toUInt16? (n : AzNat) : Option UInt16 := if n.size ≤ 16 then some n.toUInt16 else none

/-- `some n` if `n < 2^(8)`, else `none`. -/
def toUInt8? (n : AzNat) : Option UInt8 := if n.size ≤ 8 then some n.toUInt8 else none

/-- `some n` if `n < 2^(System.Platform.numBits)`, else `none`. -/
def toUSize? (n : AzNat) : Option USize :=
  if n.size ≤ System.Platform.numBits then some n.toUSize else none

/-- `some n` if `n < 2^(63)`, else `none`. -/
def toInt64? (n : AzNat) : Option Int64 := if n.size ≤ 63 then some n.toInt64 else none

/-- `some n` if `n < 2^(31)`, else `none`. -/
def toInt32? (n : AzNat) : Option Int32 := if n.size ≤ 31 then some n.toInt32 else none

/-- `some n` if `n < 2^(15)`, else `none`. -/
def toInt16? (n : AzNat) : Option Int16 := if n.size ≤ 15 then some n.toInt16 else none

/-- `some n` if `n < 2^(7)`, else `none`. -/
def toInt8? (n : AzNat) : Option Int8 := if n.size ≤ 7 then some n.toInt8 else none

/-- `some n` if `n < 2^(System.Platform.numBits - 1)`, else `none`. -/
def toISize? (n : AzNat) : Option ISize :=
  if n.size ≤ System.Platform.numBits - 1 then some n.toISize else none

/-! ### Saturating, overflowing and convertibility tests

Malachite's `SaturatingFrom<&Natural>`, `OverflowingFrom<&Natural>` and
`ConvertibleFrom<&Natural>` for every primitive integer: `toTSaturating` clamps to the largest
value of the type, `toTOverflowing` is the wrapping conversion `toT` with a flag set when the
value does not fit, and `convertibleToT` says whether it fits. -/

/-- `n` if it fits, else the largest `UInt64`, `2^(64) − 1`. -/
def toUInt64Saturating (n : AzNat) : UInt64 :=
  if n.size ≤ 64 then n.toUInt64 else UInt64.ofNat (2 ^ (64) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toUInt64Overflowing (n : AzNat) : UInt64 × Bool := (n.toUInt64, !decide (n.size ≤ 64))

/-- Whether `n` fits in a `UInt64`. -/
def convertibleToUInt64 (n : AzNat) : Bool := decide (n.size ≤ 64)

/-- `n` if it fits, else the largest `UInt32`, `2^(32) − 1`. -/
def toUInt32Saturating (n : AzNat) : UInt32 :=
  if n.size ≤ 32 then n.toUInt32 else UInt32.ofNat (2 ^ (32) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toUInt32Overflowing (n : AzNat) : UInt32 × Bool := (n.toUInt32, !decide (n.size ≤ 32))

/-- Whether `n` fits in a `UInt32`. -/
def convertibleToUInt32 (n : AzNat) : Bool := decide (n.size ≤ 32)

/-- `n` if it fits, else the largest `UInt16`, `2^(16) − 1`. -/
def toUInt16Saturating (n : AzNat) : UInt16 :=
  if n.size ≤ 16 then n.toUInt16 else UInt16.ofNat (2 ^ (16) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toUInt16Overflowing (n : AzNat) : UInt16 × Bool := (n.toUInt16, !decide (n.size ≤ 16))

/-- Whether `n` fits in a `UInt16`. -/
def convertibleToUInt16 (n : AzNat) : Bool := decide (n.size ≤ 16)

/-- `n` if it fits, else the largest `UInt8`, `2^(8) − 1`. -/
def toUInt8Saturating (n : AzNat) : UInt8 :=
  if n.size ≤ 8 then n.toUInt8 else UInt8.ofNat (2 ^ (8) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toUInt8Overflowing (n : AzNat) : UInt8 × Bool := (n.toUInt8, !decide (n.size ≤ 8))

/-- Whether `n` fits in a `UInt8`. -/
def convertibleToUInt8 (n : AzNat) : Bool := decide (n.size ≤ 8)

/-- `n` if it fits, else the largest `USize`, `2^(System.Platform.numBits) − 1`. -/
def toUSizeSaturating (n : AzNat) : USize :=
  if n.size ≤ System.Platform.numBits then n.toUSize
    else USize.ofNat (2 ^ (System.Platform.numBits) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toUSizeOverflowing (n : AzNat) : USize × Bool :=
  (n.toUSize, !decide (n.size ≤ System.Platform.numBits))

/-- Whether `n` fits in a `USize`. -/
def convertibleToUSize (n : AzNat) : Bool := decide (n.size ≤ System.Platform.numBits)

/-- `n` if it fits, else the largest `Int64`, `2^(63) − 1`. -/
def toInt64Saturating (n : AzNat) : Int64 :=
  if n.size ≤ 63 then n.toInt64 else Int64.ofNat (2 ^ (63) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toInt64Overflowing (n : AzNat) : Int64 × Bool := (n.toInt64, !decide (n.size ≤ 63))

/-- Whether `n` fits in a `Int64`. -/
def convertibleToInt64 (n : AzNat) : Bool := decide (n.size ≤ 63)

/-- `n` if it fits, else the largest `Int32`, `2^(31) − 1`. -/
def toInt32Saturating (n : AzNat) : Int32 :=
  if n.size ≤ 31 then n.toInt32 else Int32.ofNat (2 ^ (31) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toInt32Overflowing (n : AzNat) : Int32 × Bool := (n.toInt32, !decide (n.size ≤ 31))

/-- Whether `n` fits in a `Int32`. -/
def convertibleToInt32 (n : AzNat) : Bool := decide (n.size ≤ 31)

/-- `n` if it fits, else the largest `Int16`, `2^(15) − 1`. -/
def toInt16Saturating (n : AzNat) : Int16 :=
  if n.size ≤ 15 then n.toInt16 else Int16.ofNat (2 ^ (15) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toInt16Overflowing (n : AzNat) : Int16 × Bool := (n.toInt16, !decide (n.size ≤ 15))

/-- Whether `n` fits in a `Int16`. -/
def convertibleToInt16 (n : AzNat) : Bool := decide (n.size ≤ 15)

/-- `n` if it fits, else the largest `Int8`, `2^(7) − 1`. -/
def toInt8Saturating (n : AzNat) : Int8 :=
  if n.size ≤ 7 then n.toInt8 else Int8.ofNat (2 ^ (7) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toInt8Overflowing (n : AzNat) : Int8 × Bool := (n.toInt8, !decide (n.size ≤ 7))

/-- Whether `n` fits in a `Int8`. -/
def convertibleToInt8 (n : AzNat) : Bool := decide (n.size ≤ 7)

/-- `n` if it fits, else the largest `ISize`, `2^(System.Platform.numBits - 1) − 1`. -/
def toISizeSaturating (n : AzNat) : ISize :=
  if n.size ≤ System.Platform.numBits - 1 then n.toISize
    else ISize.ofNat (2 ^ (System.Platform.numBits - 1) - 1)

/-- The wrapping conversion, and whether `n` did not fit. -/
def toISizeOverflowing (n : AzNat) : ISize × Bool :=
  (n.toISize, !decide (n.size ≤ System.Platform.numBits - 1))

/-- Whether `n` fits in a `ISize`. -/
def convertibleToISize (n : AzNat) : Bool := decide (n.size ≤ System.Platform.numBits - 1)

end Azurite.AzNat

/-- `false ↦ 0`, `true ↦ 1` (Malachite's `From<bool>` for `Natural`). -/
def Bool.toAzNat (b : Bool) : Azurite.AzNat := if b then 1 else 0
