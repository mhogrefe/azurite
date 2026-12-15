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
public import Azurite.AzNat.ConversionChecked
public import Azurite.AzNat.GetBits
public import Azurite.AzNat.Div
public import Azurite.AzNat.ModPow2
public import Azurite.AzNat.Pow2
public import Azurite.AzNat.MantissaExponent
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.ShiftRight

@[expose] public section

/-!
# Digits in an `AzNat` base, and power-of-2 digits as `AzNat`s

Malachite's `Digits<Natural>` and `PowerOf2Digits<Natural>` for `Natural`:

* `toDigitsAsc b n`, `toDigitsDesc b n`: the base-`b` digits of `n` with no high zero digit
  (empty for `n = 0`), least or most significant first. `limbDigits` when the base fits in a limb,
  repeated division otherwise.
* `ofDigitsAsc b ds`, `ofDigitsDesc b ds`: the natural with those digits, `none` if a digit is not
  below the base. Leading zeros are allowed.
* `toPowerOf2DigitsAsc k n`, `toPowerOf2DigitsDesc`, `ofPowerOf2DigitsAsc k ds`,
  `ofPowerOf2DigitsDesc`: the same in base `2^k`.
* `getDigitPow2 k i n`: the `i`-th base-`2^k` digit (Malachite's `power_of_2_digits(k)` iterator's
  `get_digit(i)`).
* `ofIntegerMantissaAndExponent m e = m · 2^e`, the inverse of `integerMantissaAndExponent`.

Malachite panics for a base below 2 or `k = 0`; here the digit lists are empty and the
constructors return `none`. Correctness (`Nat.digits`, `Nat.ofDigits`):
`Azurite/AzNat/Equiv/Digits.lean`.
-/

namespace Azurite.AzNat

/-- The base-`b` digits of `m` by repeated division, with `fuel` steps. -/
def digitsByDivAux (b : AzNat) : Nat → AzNat → List AzNat
  | 0, _ => []
  | fuel + 1, m =>
    if m.limbs.size = 0 then []
    else
      let qr := divMod m b
      qr.2 :: digitsByDivAux b fuel qr.1

/-- **The base-`b` digits of `n`**, least significant first, with no high zero digit (`[]` for
`n = 0`). Empty for `b < 2`. -/
def toDigitsAsc (b n : AzNat) : List AzNat :=
  if b.size ≤ 1 then []
  else match b.toUInt64? with
    | some b64 => ((limbDigits b64 n).map UInt64.toAzNat).toList
    | none => digitsByDivAux b (n.size + 1) n

/-- **The base-`b` digits of `n`**, most significant first. -/
def toDigitsDesc (b n : AzNat) : List AzNat := (toDigitsAsc b n).reverse

/-- **The natural with base-`b` digits `ds`**, least significant first: `none` for `b < 2` or if
a digit is not below `b`. -/
def ofDigitsAsc (b : AzNat) (ds : List AzNat) : Option AzNat :=
  if b.size ≤ 1 then none
  else if ds.all (fun d => compare d b = .lt) then
    match b.toUInt64? with
    | some b64 => some (ofLimbDigits b64 (ds.map toUInt64).toArray)
    | none => some (ds.foldr (fun d acc => acc * b + d) 0)
  else none

/-- **The natural with base-`b` digits `ds`**, most significant first. -/
def ofDigitsDesc (b : AzNat) (ds : List AzNat) : Option AzNat := ofDigitsAsc b ds.reverse

/-- The base-`2^k` digits of `m` by masking and shifting, with `fuel` steps. -/
def pow2DigitsAux (k : Nat) : Nat → AzNat → List AzNat
  | 0, _ => []
  | fuel + 1, m =>
    if m.limbs.size = 0 then []
    else m.modPow2 k :: pow2DigitsAux k fuel (m >>> k)

/-- **The base-`2^k` digits of `n`**, least significant first, with no high zero digit. Empty for
`k = 0`. -/
def toPowerOf2DigitsAsc (k : Nat) (n : AzNat) : List AzNat :=
  if k = 0 then []
  else if k ≤ 64 then ((limbDigitsPow2 k n).map UInt64.toAzNat).toList
  else pow2DigitsAux k (n.size + 1) n

/-- **The base-`2^k` digits of `n`**, most significant first. -/
def toPowerOf2DigitsDesc (k : Nat) (n : AzNat) : List AzNat := (toPowerOf2DigitsAsc k n).reverse

/-- **The natural with base-`2^k` digits `ds`**, least significant first: `none` for `k = 0` or
if a digit is not below `2^k`. -/
def ofPowerOf2DigitsAsc (k : Nat) (ds : List AzNat) : Option AzNat :=
  if k = 0 then none
  else if ds.all (fun d => compare d (pow2 k) = .lt) then
    if k ≤ 64 then some (ofLimbDigitsPow2 k (ds.map toUInt64).toArray)
    else some (ds.foldr (fun d acc => (acc <<< k) + d) 0)
  else none

/-- **The natural with base-`2^k` digits `ds`**, most significant first. -/
def ofPowerOf2DigitsDesc (k : Nat) (ds : List AzNat) : Option AzNat :=
  ofPowerOf2DigitsAsc k ds.reverse

/-- **The `i`-th base-`2^k` digit of `n`**: bits `[ik, (i+1)k)`. -/
def getDigitPow2 (k i : Nat) (n : AzNat) : AzNat := n.getBits (i * k) ((i + 1) * k)

/-- **`m · 2^e`**: the inverse of `integerMantissaAndExponent`. -/
def ofIntegerMantissaAndExponent (m : AzNat) (e : Nat) : AzNat := m <<< e

end Azurite.AzNat
