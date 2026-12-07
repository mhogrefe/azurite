/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Float64
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Conversions with Lean's `Float32` (IEEE binary32)

The binary32 counterparts of `AzBigExpFloat/Float64`, sharing its format-independent helpers
(`azIntOfInt`, `smallToNat`, `signOfBool`, `overflowToInfinity`).

Lean's `Float32` is a wrapper around its logical model `Float32.Model`, a valid binary32 bit
pattern, which unpacks (`Float32.Model.unpack`) into `UnpackedFloat`: `NaN`, a signed infinity, a
signed zero, or `± m · 2^e` with `0 < m`.  Both directions go through that unpacked form, so
everything but the opaque `Float32` operations themselves is ordinary computable code.

* `ofFloat32 f` is exact: a finite `Float32` becomes a precision-24 float of the same value (both
  signed zeros become `zero`).
* `toFloat32 x mode` rounds `x` to binary32 in `mode`: to 24 bits in the normal range
  `[2^-126, 2^128)`, to a multiple of `2^-149` below it (subnormals and zero), and on overflow
  to `±∞` or to the largest finite value, following IEEE 754 (`Nearest`, `Up`, and the directed
  mode pointing away from zero give `±∞`; the others the largest finite value).  The rounding is
  done with the proven `AzInt.shiftRightRound`, and the result is packed with the model's `pack`.
-/

namespace Azurite.AzBigExpFloat

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

/-- An unpacked binary32 value as a float, exactly, at precision 24 (or the mantissa's bit
length if larger). -/
def ofUnpacked32 : UnpackedFloat → AzBigExpFloat
  | .notANumber => nan
  | .infinity s => infinity (decide (s = .positive))
  | .zero _ => zero
  | .finite s m e _ =>
    let M := AzNat.ofNat m
    mkFinite (decide (s = .positive)) (azIntOfInt e + (AzNat.ofNat M.size).toAzInt) 24 M

/-- A `Float32` as a float, exactly. -/
def ofFloat32 (f : Float32) : AzBigExpFloat := ofUnpacked32 f.toModel.unpack

/-- The largest finite binary32 value, `(2^24 − 1) · 2^104`. -/
def maxFinite32 (sign : Sign) : UnpackedFloat :=
  .finite sign (2 ^ 24 - 1) 104 (by decide)

/-- Assemble the unpacked result from the rounded integer `r` (`|r| ≤ 2^24`) at exponent `t`:
a carry to `2^24` is halved, an exponent above `104` overflows. -/
def finishUnpacked32 (s : Bool) (r : AzInt) (t : AzInt) (mode : RoundingMode) : UnpackedFloat :=
  let sign := signOfBool s
  if r.abs = 0 then .zero sign
  else
    let carry := r.abs.size = 25
    let M := if carry then r.abs.shiftRight 1 else r.abs
    let t' := if carry then t + 1 else t
    if azIntOfInt 104 < t' then
      if overflowToInfinity s mode then .infinity sign else maxFinite32 sign
    else
      let n := smallToNat M
      if h : 0 < n then .finite sign n t'.toInt h else .zero sign

/-- `x` rounded to a binary32 value in `mode`, unpacked. -/
def toUnpacked32 (x : AzBigExpFloat) (mode : RoundingMode) : UnpackedFloat :=
  match x with
  | nan => .notANumber
  | infinity s => .infinity (signOfBool s)
  | zero => .zero .positive
  | finite s e p m _ =>
    -- `x = ±core · 2^(e − p)` with `2^(e−1) ≤ |x| < 2^e`; the IEEE target exponent is
    -- `t = max (e − 24) (−149)`, and `x / 2^t = ±core · 2^k`
    let core := coreSignificand p m
    let t : AzInt := max (e - (AzNat.ofNat 24).toAzInt) (azIntOfInt (-149))
    let k : AzInt := e - (AzNat.ofNat p).toAzInt - t
    let r : AzInt :=
      if k.sign then (AzInt.mkNorm s core).shiftLeft k.abs.toNat
      else (AzInt.shiftRightRound (AzInt.mkNorm s core) mode k.abs.toNat).1
    finishUnpacked32 s r t mode

/-- `x` rounded to a `Float32` in `mode`. -/
def toFloat32 (x : AzBigExpFloat) (mode : RoundingMode := .Nearest) : Float32 :=
  Float32.ofModel (Float32.Model.pack (toUnpacked32 x mode))

end Azurite.AzBigExpFloat
