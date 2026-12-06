/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Compare
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzBigExpFloat.Float64

@[expose] public section

/-!
# Comparing a natural number with a primitive float

Malachite's `partial_eq`, `partial_cmp`, `eq_abs` and `partial_cmp_abs` between a `Natural` and
a primitive float, for Lean's `Float` (binary64) and `Float32` (binary32).  Both floats are
read through their logical model (`toModel.unpack`), whose value the conversion `ofUnpacked`
represents exactly as an `AzBigExpFloat`, and `n` is compared with that `AzBigExpFloat` by
`AzBigExpFloat.partialCompare`, which compares exponents before significands.  The comparisons are
`none` exactly when the float is `NaN`; both signed zeros equal `0`, and `±∞` compare as
expected.  Correctness: `Equiv/NatPrimitiveFloat.lean`.
-/

namespace Azurite.AzNat

open Float.Model (UnpackedFloat)

/-- `n` compared with the value of an unpacked float; `none` for `NaN`. -/
def partialCompareUnpacked (n : AzNat) (u : UnpackedFloat) : Option Ordering :=
  AzBigExpFloat.partialCompare (AzBigExpFloat.ofAzNat n) (AzBigExpFloat.ofUnpacked u)

/-- `n` compared with `|u|` for an unpacked float `u`; `none` for `NaN`. -/
def partialCompareAbsUnpacked (n : AzNat) (u : UnpackedFloat) : Option Ordering :=
  AzBigExpFloat.partialCompare (AzBigExpFloat.ofAzNat n) (AzBigExpFloat.ofUnpacked u).abs

/-- `n` compared with a `Float`; `none` if it is `NaN` (Malachite's `partial_cmp`). -/
def partialCompareFloat (n : AzNat) (f : Float) : Option Ordering :=
  n.partialCompareUnpacked f.toModel.unpack

/-- `n` compared with a `Float32`; `none` if it is `NaN` (Malachite's `partial_cmp`). -/
def partialCompareFloat32 (n : AzNat) (f : Float32) : Option Ordering :=
  n.partialCompareUnpacked f.toModel.unpack

/-- Whether `n` equals the `Float` `f` (Malachite's `partial_eq`; `false` for `NaN`). -/
def beqFloat (n : AzNat) (f : Float) : Bool := n.partialCompareFloat f == some .eq

/-- Whether `n` equals the `Float32` `f` (Malachite's `partial_eq`; `false` for `NaN`). -/
def beqFloat32 (n : AzNat) (f : Float32) : Bool := n.partialCompareFloat32 f == some .eq

/-- `n` compared with `|f|`; `none` if `f` is `NaN` (Malachite's `partial_cmp_abs`). -/
def partialCompareAbsFloat (n : AzNat) (f : Float) : Option Ordering :=
  n.partialCompareAbsUnpacked f.toModel.unpack

/-- `n` compared with `|f|`; `none` if `f` is `NaN` (Malachite's `partial_cmp_abs`). -/
def partialCompareAbsFloat32 (n : AzNat) (f : Float32) : Option Ordering :=
  n.partialCompareAbsUnpacked f.toModel.unpack

/-- Whether `n = |f|` (Malachite's `eq_abs`; `false` for `NaN`). -/
def eqAbsFloat (n : AzNat) (f : Float) : Bool := n.partialCompareAbsFloat f == some .eq

/-- Whether `n = |f|` (Malachite's `eq_abs`; `false` for `NaN`). -/
def eqAbsFloat32 (n : AzNat) (f : Float32) : Bool := n.partialCompareAbsFloat32 f == some .eq

end Azurite.AzNat
