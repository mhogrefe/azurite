/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Basic
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzBigExpFloat.Compare
public import Azurite.AzBigExpFloat.ToString
public import Azurite.AzBigExpFloat.OfString

@[expose] public section

/-!
# Conversions, comparisons and decimal strings for `AzFloat`

Conversions round through `AzBigExpFloat` and then `fitRange`. Comparisons are by value, so
`+0` and `−0` compare equal (Malachite's `PartialEq`/`PartialOrd`); the derived `DecidableEq` is
structural and tells them apart, like Malachite's `ComparableFloat`. `−0` prints as `-0.0`.
-/

namespace Azurite.AzFloat

/-- Clamp an `AzBigExpFloat` into range (`Nearest`: overflow to `±∞`, underflow to `±0`). -/
def ofBig (x : AzBigExpFloat) : AzFloat := (fitRange (x, .eq) (x.precision?.getD 1) .Nearest true).1

/-- A natural number, exactly (at the least precision), or `+∞` beyond the exponent range. -/
def ofAzNat (n : AzNat) : AzFloat := ofBig (AzBigExpFloat.ofAzNat n)

/-- An integer, exactly (at the least precision), or `±∞` beyond the exponent range. -/
def ofAzInt (z : AzInt) : AzFloat := ofBig (AzBigExpFloat.ofAzInt z)

/-- A rational rounded to precision `p` with `mode` (Malachite's
`from_rational_prec_round`). -/
def ofAzRatRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ofAzRatRound q p mode) p mode true

/-- The exact rational value of a finite float (`±0 ↦ 0`); `none` for `NaN` and `±∞`. -/
def toAzRat? (x : AzFloat) : Option AzRat := x.big.toAzRat?

/-- Compare by value; `none` if either is `NaN` (Malachite's `partial_cmp`). -/
def partialCompare (x y : AzFloat) : Option Ordering := x.big.partialCompare y.big

/-- Equality by value: `NaN ≠ NaN`, `+0 = −0` (Malachite's `PartialEq`). -/
def eqIEEE (x y : AzFloat) : Bool := x.big.eqIEEE y.big

/-- `x < y` by value. -/
def lt (x y : AzFloat) : Bool := x.big.lt y.big

/-- `x ≤ y` by value. -/
def le (x y : AzFloat) : Bool := x.big.le y.big

/-- The shortest decimal that reads back to `x`; `−0` is `-0.0`. Malachite's `Display` differs: it
writes `1 + ⌈p log₁₀ 2⌉` significant digits for precision `p`, keeping trailing zeros. -/
def toDecimalString (x : AzFloat) : String :=
  if x.negZero then "-0.0" else x.big.toDecimalString

instance : ToString AzFloat := ⟨toDecimalString⟩

/-- Read a decimal, rounding to precision `p` with `mode`; `-0.0` (or any negative literal
that is zero) gives `−0`. -/
def ofDecimalStringRound (s : String) (p : Nat) (mode : RoundingMode) :
    Option (AzFloat × Ordering) :=
  (AzBigExpFloat.ofDecimalStringRound s p mode).map fun r =>
    fitRange r p mode (!s.startsWith "-")

/-- Read a decimal, rounding to nearest at precision `p`. -/
def ofDecimalString (s : String) (p : Nat) : Option AzFloat :=
  (ofDecimalStringRound s p .Nearest).map (·.1)

end Azurite.AzFloat
