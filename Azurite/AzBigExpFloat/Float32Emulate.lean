/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Float32
public import Azurite.AzNat.ShiftRightNearestTernary

@[expose] public section

/-!
# Correctly rounded `Float32` functions through `AzBigExpFloat`

Every `AzBigExpFloat` operation `fPrecRound x p mode` returns its result together with a ternary,
the comparison of the result with the exact value.  Computing at precision 24 in round-to-nearest
and converting the result to a `Float32` with `toFloat32` would be correct in the normal range of
binary32, but below it the conversion rounds a second time (to a multiple of `2^-149`), and the
double rounding can be off by one unit in the last place.  The ternary repairs this: an exact tie
seen by the second rounding was not a tie of the exact value unless the ternary is `.eq`, and the
ternary says on which side the exact value lies.

* `toUnpackedTernary32 x o` is `toUnpacked32 x .Nearest` with the subnormal shift resolved by the
  ternary `o` (`AzInt.shiftRightNearestTernary`).
* `emulateFinish32 (x, o)` packs that into a `Float32`; `emulate32`, `emulate32₂`, `emulate32₃`,
  `emulate32₄`, `emulate32₂Rat`, `emulate32₃Rat`, `emulate32Rat` and `emulate32List` wrap a 24-bit
  round-to-nearest computation of an `AzBigExpFloat` function between `ofFloat32` and
  `emulateFinish32`.
* Each emulated function lives next to the `AzBigExpFloat` operation it wraps (`sumFloat32` in
  `AzBigExpFloat/Sum`, say); this file holds only the shared machinery.

A result that is exactly zero becomes `+0.0`: `AzBigExpFloat` has a single zero, so the IEEE sign of
an exact zero result (`−0.0` for `(−0.0) + (−0.0)`, say) is not reproduced.  Everything else,
including subnormal results, overflow to `±∞`, and `NaN`, follows IEEE 754 round-to-nearest
ties-to-even, as the specification `roundBinary32` in `Equiv/Float32Emulate` states.
-/

namespace Azurite.AzBigExpFloat

open Float.Model (UnpackedFloat)

/-- `x` rounded to a binary32 value (nearest, ties to even) and unpacked, where `x` is itself
the 24-bit nearest rounding of an exact value and `o` compares `x` with that value.  In the
normal range `x` is already representable; below it the shift to a multiple of `2^-149` is
resolved by `o`, so the result is the binary32 rounding of the exact value. -/
def toUnpackedTernary32 (x : AzBigExpFloat) (o : Ordering) : UnpackedFloat :=
  match x with
  | nan => .notANumber
  | infinity s => .infinity (signOfBool s)
  | zero => .zero .positive
  | finite s e p m _ =>
    let core := coreSignificand p m
    let t : AzInt := max (e - (AzNat.ofNat 24).toAzInt) (azIntOfInt (-149))
    let k : AzInt := e - (AzNat.ofNat p).toAzInt - t
    let r : AzInt :=
      if k.sign then (AzInt.mkNorm s core).shiftLeft k.abs.toNat
      else AzInt.shiftRightNearestTernary (AzInt.mkNorm s core) o k.abs.toNat
    finishUnpacked32 s r t .Nearest

/-- The `Float32` of a 24-bit round-to-nearest result with its ternary. -/
def emulateFinish32 (r : AzBigExpFloat × Ordering) : Float32 :=
  Float32.ofModel (Float32.Model.pack (toUnpackedTernary32 r.1 r.2))

/-! ### Signed zeros

An `AzBigExpFloat` has a single zero, so `emulateFinish32` gives `+0` for an exact zero result.
`emulateFinishZ32 neg r` gives `−0` there when `neg`, for the zero-sign rules Malachite documents
(the binary32 sum or product of the zeros' signs); a result that underflows to zero keeps the
sign of the exact value either way. -/

/-- The sign bit of a `Float32`: `true` for a negative one, `−0` and `−∞` included, `false` for
`NaN`. -/
def signNeg32 (f : Float32) : Bool :=
  match f.toModel.unpack with
  | .zero s | .infinity s | .finite s _ _ _ => decide (s = .negative)
  | .notANumber => false

/-- A zero `Float32`, of either sign. -/
def isZero32 (f : Float32) : Bool :=
  match f.toModel.unpack with
  | .zero _ => true
  | _ => false

/-- `−0`. -/
def isNegZero32 (f : Float32) : Bool := isZero32 f && signNeg32 f

/-- `emulateFinish32`, with `−0` for an exact zero result when `neg`. -/
def emulateFinishZ32 (neg : Bool) (r : AzBigExpFloat × Ordering) : Float32 :=
  match r.1 with
  | zero => Float32.ofModel (Float32.Model.pack (.zero (signOfBool !neg)))
  | _ => emulateFinish32 r

/-- A correctly rounded `Float32` function from an `AzBigExpFloat` operation on one argument. -/
def emulate32 (f : AzBigExpFloat → Nat → RoundingMode → AzBigExpFloat × Ordering) (x : Float32) :
    Float32 :=
  emulateFinish32 (f (ofFloat32 x) 24 .Nearest)

/-- A correctly rounded `Float32` function from an `AzBigExpFloat` operation on two arguments. -/
def emulate32₂ (f : AzBigExpFloat → AzBigExpFloat → Nat → RoundingMode → AzBigExpFloat × Ordering)
    (x y : Float32) : Float32 :=
  emulateFinish32 (f (ofFloat32 x) (ofFloat32 y) 24 .Nearest)

/-- A correctly rounded `Float32` function from an `AzBigExpFloat` operation on three arguments. -/
def emulate32₃
    (f : AzBigExpFloat → AzBigExpFloat → AzBigExpFloat → Nat → RoundingMode →
      AzBigExpFloat × Ordering)
    (x y z : Float32) : Float32 :=
  emulateFinish32 (f (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) 24 .Nearest)

/-- A correctly rounded `Float32` function from an `AzBigExpFloat` operation on four arguments. -/
def emulate32₄
    (f : AzBigExpFloat → AzBigExpFloat → AzBigExpFloat → AzBigExpFloat → Nat → RoundingMode →
      AzBigExpFloat × Ordering)
    (x y z w : Float32) : Float32 :=
  emulateFinish32 (f (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) (ofFloat32 w) 24 .Nearest)

/-- A correctly rounded `Float32` function from an `AzBigExpFloat` operation on two floats and a
rational. -/
def emulate32₂Rat
    (f : AzBigExpFloat → AzBigExpFloat → AzRat → Nat → RoundingMode → AzBigExpFloat × Ordering)
    (x y : Float32) (z : AzRat) : Float32 :=
  emulateFinish32 (f (ofFloat32 x) (ofFloat32 y) z 24 .Nearest)

/-- A correctly rounded `Float32` function from an `AzBigExpFloat` operation on three floats and a
rational. -/
def emulate32₃Rat
    (f : AzBigExpFloat → AzBigExpFloat → AzBigExpFloat → AzRat → Nat → RoundingMode →
      AzBigExpFloat × Ordering)
    (x y z : Float32) (w : AzRat) : Float32 :=
  emulateFinish32 (f (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) w 24 .Nearest)

/-- A correctly rounded `Float32` from an `AzBigExpFloat` operation on a rational argument. -/
def emulate32Rat (f : AzRat → Nat → RoundingMode → AzBigExpFloat × Ordering) (q : AzRat) :
    Float32 :=
  emulateFinish32 (f q 24 .Nearest)

/-- A correctly rounded `Float32` function from an `AzBigExpFloat` operation on a list. -/
def emulate32List (f : List AzBigExpFloat → Nat → RoundingMode → AzBigExpFloat × Ordering)
    (xs : List Float32) : Float32 :=
  emulateFinish32 (f (xs.map ofFloat32) 24 .Nearest)

end Azurite.AzBigExpFloat
