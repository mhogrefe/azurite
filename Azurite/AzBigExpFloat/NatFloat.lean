/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Float64
public import Azurite.AzBigExpFloat.Float32
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzNat.ShiftRightRound
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# `AzNat` ↔ `Float` / `Float32` with a rounding mode, and scientific mantissas

Malachite's `rounding_from`, `try_from`/`exact_from`, `convertible_from` between `Natural` and
the primitive floats, and its `SciMantissaAndExponent<f32/f64, u64>` implementation for
`Natural`. Malachite's `Exact` rounding mode is the `?`/`Exact` forms here (`RoundingMode` has
no `Exact`), and its panics are `none`.

* `toFloatRound n mode`: `n` rounded to binary64 — to 53 bits, overflowing to `+∞` or to the
  largest finite value as `overflowToInfinity` says (so `Nearest` gives `∞` from halfway between
  the largest finite value and `2^1024` up) — with how the result compares with `n`.
  `toFloat? n` is the exact conversion and `convertibleToFloat n` tests it.
* `ofFloatRound f mode`: a `Float` rounded to a natural: `none` for `NaN`, `+∞`, and negative
  inputs (including `−∞`) under `Floor`/`Up`; negative inputs give `0` (`gt`) under the other
  modes. `ofFloat? f` is `some` exactly for nonnegative integers; `Float.convertibleToAzNat`.
* `sciMantissaAndExponentRound n mode`: `n = m · 2^e` with `m ∈ [1, 2)` a `Float` (the 53-bit
  rounding), `none` for `n = 0`; `…Exact`, `sciMantissaAndExponent`, `sciMantissa`,
  `sciExponent` (`Nearest`). `ofSciMantissaAndExponentRound m e mode`: `m · 2^e` rounded to a
  natural, `none` unless `m ∈ [1, 2)`.
* The same for `Float32` (suffix `32`).

Correctness: `Azurite/AzBigExpFloat/Equiv/NatFloat.lean`.
-/

namespace Azurite.AzNat

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

/-! ### Shared helpers on unpacked floats -/

/-- How the value of an unpacked float compares with a natural (`NaN` gives `eq`; unused). -/
def compareUnpacked (u : UnpackedFloat) (n : AzNat) : Ordering :=
  match u with
  | .notANumber => .eq
  | .infinity s => if s = .positive then .gt else .lt
  | .zero _ => compare 0 n
  | .finite s m e _ =>
    if s = .positive then
      if 0 ≤ e then compare (ofNat m <<< e.toNat) n
      else compare (ofNat m) (n <<< (-e).toNat)
    else .lt

/-- A nonnegative value `m · 2^e` rounded to a natural. -/
def roundMulPow2 (m : Nat) (e : Int) (mode : RoundingMode) : AzNat × Ordering :=
  if 0 ≤ e then (ofNat m <<< e.toNat, .eq) else (ofNat m).shiftRightRound mode (-e).toNat

/-- The result for a negative input: `0` (`gt`) under `Ceiling`, `Down`, `Nearest`; `none` (a
panic in Malachite) under `Floor` and `Up`. -/
def negativeToNat : RoundingMode → Option (AzNat × Ordering)
  | .Ceiling | .Down | .Nearest => some (0, .gt)
  | .Floor | .Up => none

/-- An unpacked float rounded to a natural. -/
def ofUnpackedRound (u : UnpackedFloat) (mode : RoundingMode) : Option (AzNat × Ordering) :=
  match u with
  | .notANumber => none
  | .infinity s => if s = .positive then none else negativeToNat mode
  | .zero _ => some (0, .eq)
  | .finite s m e _ => if s = .positive then some (roundMulPow2 m e mode) else negativeToNat mode

/-- An unpacked float as a natural, exactly: `some` for nonnegative integers. -/
def ofUnpacked? (u : UnpackedFloat) : Option AzNat :=
  match ofUnpackedRound u .Down with
  | some (n, .eq) => some n
  | _ => none

/-- `n = m · 2^e` with `m` the `p`-bit rounding of the significand: returns `m` (with
`2^(p−1) ≤ m < 2^p` for `n ≠ 0`), `e = ⌊log₂⌋` of the rounded value, and how the rounded value
compares with `n`. -/
def sciRoundCore (n : AzNat) (p : Nat) (mode : RoundingMode) : AzNat × Nat × Ordering :=
  let s := n.size
  let r := if s ≤ p then (n <<< (p - s), Ordering.eq) else n.shiftRightRound mode (s - p)
  if r.1.size = p + 1 then (r.1 >>> 1, s, r.2) else (r.1, s - 1, r.2)

/-- The unpacked float `m · 2^-(p−1)` for a significand `m`. -/
def sciUnpacked (m : AzNat) (p : Nat) : UnpackedFloat :=
  let k := AzBigExpFloat.smallToNat m
  if h : 0 < k then .finite .positive k (-((p : Int) - 1)) h else .zero .positive

/-- `m · 2^E` rounded to a natural, for an unpacked `m` in `[1, 2)`; `none` otherwise. -/
def ofSciUnpackedRound (u : UnpackedFloat) (E : Nat) (mode : RoundingMode) :
    Option (AzNat × Ordering) :=
  match u with
  | .finite s m e _ =>
    if s = .positive ∧ ((ofNat m).size : Int) + e = 1 then some (roundMulPow2 m (e + E) mode)
    else none
  | _ => none

/-! ### `Float` (binary64) -/

/-- `n` rounded to binary64, unpacked. -/
def toUnpacked64 (n : AzNat) (mode : RoundingMode) : UnpackedFloat :=
  AzBigExpFloat.toUnpacked (AzBigExpFloat.ofAzNat n) mode

/-- **`n` rounded to a `Float`** in `mode`, with how the result compares with `n`. -/
def toFloatRound (n : AzNat) (mode : RoundingMode) : Float × Ordering :=
  let u := toUnpacked64 n mode
  (Float.ofModel (Float.Model.pack u), compareUnpacked u n)

/-- **`n` as a `Float`, exactly**, or `none`. -/
def toFloat? (n : AzNat) : Option Float :=
  let r := toFloatRound n .Nearest
  if r.2 = .eq then some r.1 else none

/-- Is `n` exactly a `Float`? -/
def convertibleToFloat (n : AzNat) : Bool := (toFloat? n).isSome

/-- **A `Float` rounded to a natural** in `mode`, with how the result compares with the float;
`none` where Malachite panics. -/
def ofFloatRound (f : Float) (mode : RoundingMode) : Option (AzNat × Ordering) :=
  ofUnpackedRound f.toModel.unpack mode

/-- **A `Float` as a natural, exactly**: `some` exactly for nonnegative integers. -/
def ofFloat? (f : Float) : Option AzNat := ofUnpacked? f.toModel.unpack

/-- **`n = m · 2^e`** with `m ∈ [1, 2)` a `Float`: the 53-bit rounding of `n` in `mode`, and how
`m · 2^e` compares with `n`; `none` for `n = 0`. -/
def sciMantissaAndExponentRound (n : AzNat) (mode : RoundingMode) :
    Option (Float × Nat × Ordering) :=
  if n.limbs.size = 0 then none
  else
    let c := sciRoundCore n 53 mode
    some (Float.ofModel (Float.Model.pack (sciUnpacked c.1 53)), c.2.1, c.2.2)

/-- `sciMantissaAndExponentRound` with Malachite's `Exact`: `none` unless exact. -/
def sciMantissaAndExponentExact (n : AzNat) : Option (Float × Nat) :=
  match sciMantissaAndExponentRound n .Nearest with
  | some (m, e, .eq) => some (m, e)
  | _ => none

/-- `sciMantissaAndExponentRound` with `Nearest`, without the ordering. -/
def sciMantissaAndExponent (n : AzNat) : Option (Float × Nat) :=
  (sciMantissaAndExponentRound n .Nearest).map fun r => (r.1, r.2.1)

/-- The scientific mantissa (`Nearest`). -/
def sciMantissa (n : AzNat) : Option Float := (sciMantissaAndExponent n).map (·.1)

/-- The scientific exponent (`Nearest`): `⌊log₂ n⌋`, or one more when the mantissa rounds up
to `2`. -/
def sciExponent (n : AzNat) : Option Nat := (sciMantissaAndExponent n).map (·.2)

/-- **`m · 2^e` rounded to a natural**, for a `Float` `m ∈ [1, 2)`; `none` otherwise. -/
def ofSciMantissaAndExponentRound (m : Float) (e : Nat) (mode : RoundingMode) :
    Option (AzNat × Ordering) :=
  ofSciUnpackedRound m.toModel.unpack e mode

/-- `ofSciMantissaAndExponentRound` with Malachite's `Exact`: `none` unless exact. -/
def ofSciMantissaAndExponentExact (m : Float) (e : Nat) : Option AzNat :=
  match ofSciMantissaAndExponentRound m e .Nearest with
  | some (n, .eq) => some n
  | _ => none

/-- `ofSciMantissaAndExponentRound` with `Nearest`. -/
def ofSciMantissaAndExponent (m : Float) (e : Nat) : Option AzNat :=
  (ofSciMantissaAndExponentRound m e .Nearest).map (·.1)

/-! ### `Float32` (binary32) -/

/-- `n` rounded to binary32, unpacked. -/
def toUnpacked32 (n : AzNat) (mode : RoundingMode) : UnpackedFloat :=
  AzBigExpFloat.toUnpacked32 (AzBigExpFloat.ofAzNat n) mode

/-- **`n` rounded to a `Float32`** in `mode`, with how the result compares with `n`. -/
def toFloat32Round (n : AzNat) (mode : RoundingMode) : Float32 × Ordering :=
  let u := toUnpacked32 n mode
  (Float32.ofModel (Float32.Model.pack u), compareUnpacked u n)

/-- **`n` as a `Float32`, exactly**, or `none`. -/
def toFloat32? (n : AzNat) : Option Float32 :=
  let r := toFloat32Round n .Nearest
  if r.2 = .eq then some r.1 else none

/-- Is `n` exactly a `Float32`? -/
def convertibleToFloat32 (n : AzNat) : Bool := (toFloat32? n).isSome

/-- **A `Float32` rounded to a natural** in `mode`. -/
def ofFloat32Round (f : Float32) (mode : RoundingMode) : Option (AzNat × Ordering) :=
  ofUnpackedRound f.toModel.unpack mode

/-- **A `Float32` as a natural, exactly**. -/
def ofFloat32? (f : Float32) : Option AzNat := ofUnpacked? f.toModel.unpack

/-- **`n = m · 2^e`** with `m ∈ [1, 2)` a `Float32` (the 24-bit rounding of `n`). -/
def sciMantissaAndExponentRound32 (n : AzNat) (mode : RoundingMode) :
    Option (Float32 × Nat × Ordering) :=
  if n.limbs.size = 0 then none
  else
    let c := sciRoundCore n 24 mode
    some (Float32.ofModel (Float32.Model.pack (sciUnpacked c.1 24)), c.2.1, c.2.2)

/-- `sciMantissaAndExponentRound32` with Malachite's `Exact`. -/
def sciMantissaAndExponentExact32 (n : AzNat) : Option (Float32 × Nat) :=
  match sciMantissaAndExponentRound32 n .Nearest with
  | some (m, e, .eq) => some (m, e)
  | _ => none

/-- `sciMantissaAndExponentRound32` with `Nearest`, without the ordering. -/
def sciMantissaAndExponent32 (n : AzNat) : Option (Float32 × Nat) :=
  (sciMantissaAndExponentRound32 n .Nearest).map fun r => (r.1, r.2.1)

/-- The binary32 scientific mantissa (`Nearest`). -/
def sciMantissa32 (n : AzNat) : Option Float32 := (sciMantissaAndExponent32 n).map (·.1)

/-- The binary32 scientific exponent (`Nearest`). -/
def sciExponent32 (n : AzNat) : Option Nat := (sciMantissaAndExponent32 n).map (·.2)

/-- **`m · 2^e` rounded to a natural**, for a `Float32` `m ∈ [1, 2)`. -/
def ofSciMantissaAndExponentRound32 (m : Float32) (e : Nat) (mode : RoundingMode) :
    Option (AzNat × Ordering) :=
  ofSciUnpackedRound m.toModel.unpack e mode

/-- `ofSciMantissaAndExponentRound32` with Malachite's `Exact`. -/
def ofSciMantissaAndExponentExact32 (m : Float32) (e : Nat) : Option AzNat :=
  match ofSciMantissaAndExponentRound32 m e .Nearest with
  | some (n, .eq) => some n
  | _ => none

/-- `ofSciMantissaAndExponentRound32` with `Nearest`. -/
def ofSciMantissaAndExponent32 (m : Float32) (e : Nat) : Option AzNat :=
  (ofSciMantissaAndExponentRound32 m e .Nearest).map (·.1)

end Azurite.AzNat

/-- **Is a `Float` a nonnegative integer** (Malachite's `Natural::convertible_from`)? -/
def Float.convertibleToAzNat (f : Float) : Bool := (Azurite.AzNat.ofFloat? f).isSome

/-- **Is a `Float32` a nonnegative integer**? -/
def Float32.convertibleToAzNat (f : Float32) : Bool := (Azurite.AzNat.ofFloat32? f).isSome
