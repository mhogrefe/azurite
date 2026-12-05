/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.LimbDigits
public import Azurite.AzNat.OfLimbDigits

@[expose] public section

/-!
# Digits as narrower machine words

Malachite's `Digits<T>` and `PowerOf2Digits<T>` for `Natural` take the digit type `T` as a
parameter; `AzNat.limbDigits` and friends are the case `T = u64`. The functions here are the cases
`u32`, `u16`, `u8`, and `usize`: the base fits in `T`, so every digit does too, and each function
runs the `UInt64` version and narrows (or widens) the digits. For `USize` the width is
`System.Platform.numBits` (32 or 64).
-/

namespace Azurite

/-- The base-`b` digits of `n`, least significant first, with no high zero digit, as
`UInt32`s (Malachite's `Digits<u32>::to_digits_asc`). Intended for `2 ≤ b`; `#[]` for `b < 2`. -/
def AzNat.digitsUInt32 (b : UInt32) (n : AzNat) : Array UInt32 :=
  (n.limbDigits b.toUInt64).map UInt64.toUInt32

/-- The number with base-`b` digits `digits`, least significant first (Malachite's
`Digits<u32>::from_digits_asc`). Intended for `2 ≤ b` and every digit `< b`; `0` for `b < 2`. -/
def AzNat.ofDigitsUInt32 (b : UInt32) (digits : Array UInt32) : AzNat :=
  AzNat.ofLimbDigits b.toUInt64 (digits.map UInt32.toUInt64)

/-- The base-`2^k` digits of `n`, least significant first, with no high zero digit, as
`UInt32`s (Malachite's `PowerOf2Digits<u32>::to_power_of_2_digits_asc`). Intended for
`1 ≤ k ≤ 32`; `#[]` for larger `k`. -/
def AzNat.digitsPow2UInt32 (k : Nat) (n : AzNat) : Array UInt32 :=
  if k ≤ 32 then (n.limbDigitsPow2 k).map UInt64.toUInt32 else #[]

/-- The number with base-`2^k` digits `digits`, least significant first (Malachite's
`PowerOf2Digits<u32>::from_power_of_2_digits_asc`). Intended for `1 ≤ k ≤ 32` and
every digit `< 2^k`; `0` for larger `k`. -/
def AzNat.ofDigitsPow2UInt32 (k : Nat) (digits : Array UInt32) : AzNat :=
  if k ≤ 32 then AzNat.ofLimbDigitsPow2 k (digits.map UInt32.toUInt64) else 0

/-- The base-`b` digits of `n`, least significant first, with no high zero digit, as
`UInt16`s (Malachite's `Digits<u16>::to_digits_asc`). Intended for `2 ≤ b`; `#[]` for `b < 2`. -/
def AzNat.digitsUInt16 (b : UInt16) (n : AzNat) : Array UInt16 :=
  (n.limbDigits b.toUInt64).map UInt64.toUInt16

/-- The number with base-`b` digits `digits`, least significant first (Malachite's
`Digits<u16>::from_digits_asc`). Intended for `2 ≤ b` and every digit `< b`; `0` for `b < 2`. -/
def AzNat.ofDigitsUInt16 (b : UInt16) (digits : Array UInt16) : AzNat :=
  AzNat.ofLimbDigits b.toUInt64 (digits.map UInt16.toUInt64)

/-- The base-`2^k` digits of `n`, least significant first, with no high zero digit, as
`UInt16`s (Malachite's `PowerOf2Digits<u16>::to_power_of_2_digits_asc`). Intended for
`1 ≤ k ≤ 16`; `#[]` for larger `k`. -/
def AzNat.digitsPow2UInt16 (k : Nat) (n : AzNat) : Array UInt16 :=
  if k ≤ 16 then (n.limbDigitsPow2 k).map UInt64.toUInt16 else #[]

/-- The number with base-`2^k` digits `digits`, least significant first (Malachite's
`PowerOf2Digits<u16>::from_power_of_2_digits_asc`). Intended for `1 ≤ k ≤ 16` and
every digit `< 2^k`; `0` for larger `k`. -/
def AzNat.ofDigitsPow2UInt16 (k : Nat) (digits : Array UInt16) : AzNat :=
  if k ≤ 16 then AzNat.ofLimbDigitsPow2 k (digits.map UInt16.toUInt64) else 0

/-- The base-`b` digits of `n`, least significant first, with no high zero digit, as
`UInt8`s (Malachite's `Digits<u8>::to_digits_asc`). Intended for `2 ≤ b`; `#[]` for `b < 2`. -/
def AzNat.digitsUInt8 (b : UInt8) (n : AzNat) : Array UInt8 :=
  (n.limbDigits b.toUInt64).map UInt64.toUInt8

/-- The number with base-`b` digits `digits`, least significant first (Malachite's
`Digits<u8>::from_digits_asc`). Intended for `2 ≤ b` and every digit `< b`; `0` for `b < 2`. -/
def AzNat.ofDigitsUInt8 (b : UInt8) (digits : Array UInt8) : AzNat :=
  AzNat.ofLimbDigits b.toUInt64 (digits.map UInt8.toUInt64)

/-- The base-`2^k` digits of `n`, least significant first, with no high zero digit, as
`UInt8`s (Malachite's `PowerOf2Digits<u8>::to_power_of_2_digits_asc`). Intended for
`1 ≤ k ≤ 8`; `#[]` for larger `k`. -/
def AzNat.digitsPow2UInt8 (k : Nat) (n : AzNat) : Array UInt8 :=
  if k ≤ 8 then (n.limbDigitsPow2 k).map UInt64.toUInt8 else #[]

/-- The number with base-`2^k` digits `digits`, least significant first (Malachite's
`PowerOf2Digits<u8>::from_power_of_2_digits_asc`). Intended for `1 ≤ k ≤ 8` and
every digit `< 2^k`; `0` for larger `k`. -/
def AzNat.ofDigitsPow2UInt8 (k : Nat) (digits : Array UInt8) : AzNat :=
  if k ≤ 8 then AzNat.ofLimbDigitsPow2 k (digits.map UInt8.toUInt64) else 0

/-- The base-`b` digits of `n`, least significant first, with no high zero digit, as
`USize`s (Malachite's `Digits<usize>::to_digits_asc`). Intended for `2 ≤ b`; `#[]` for `b < 2`. -/
def AzNat.digitsUSize (b : USize) (n : AzNat) : Array USize :=
  (n.limbDigits b.toUInt64).map UInt64.toUSize

/-- The number with base-`b` digits `digits`, least significant first (Malachite's
`Digits<usize>::from_digits_asc`). Intended for `2 ≤ b` and every digit `< b`; `0` for `b < 2`. -/
def AzNat.ofDigitsUSize (b : USize) (digits : Array USize) : AzNat :=
  AzNat.ofLimbDigits b.toUInt64 (digits.map USize.toUInt64)

/-- The base-`2^k` digits of `n`, least significant first, with no high zero digit, as
`USize`s (Malachite's `PowerOf2Digits<usize>::to_power_of_2_digits_asc`). Intended for
`1 ≤ k ≤ System.Platform.numBits`; `#[]` for larger `k`. -/
def AzNat.digitsPow2USize (k : Nat) (n : AzNat) : Array USize :=
  if k ≤ System.Platform.numBits then (n.limbDigitsPow2 k).map UInt64.toUSize else #[]

/-- The number with base-`2^k` digits `digits`, least significant first (Malachite's
`PowerOf2Digits<usize>::from_power_of_2_digits_asc`). Intended for
`1 ≤ k ≤ System.Platform.numBits` and every digit `< 2^k`; `0` for larger `k`. -/
def AzNat.ofDigitsPow2USize (k : Nat) (digits : Array USize) : AzNat :=
  if k ≤ System.Platform.numBits then AzNat.ofLimbDigitsPow2 k (digits.map USize.toUInt64) else 0

end Azurite
