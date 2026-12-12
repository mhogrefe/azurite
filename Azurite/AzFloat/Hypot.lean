/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Arith
public import Azurite.AzBigExpFloat.Hypot
public import Azurite.AzBigExpFloat.HypotRat

@[expose] public section

/-!
# Hypotenuse on `AzFloat`

`√(x² + y²)`: the `AzBigExpFloat` result followed by `fitRange`; a zero result is `+0`. The
variants `hypotRat`, `hypotFloatRat` and `hypotRatFloat` take one or two `AzRat` arguments.
-/

namespace Azurite.AzFloat

/-- `√(x² + y²)` rounded to precision `p` with `mode`, with the comparison of the result against
the exact value; `NaN` if either operand is `NaN`, else `+∞` if either is infinite. -/
def hypotPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.hypotPrecRound x.big y.big p mode) p mode true

/-- `√(x² + y²)` at the larger of the two precisions, rounded to nearest. -/
def hypot (x y : AzFloat) : AzFloat :=
  (hypotPrecRound x y (combinedPrecision x y) .Nearest).1

/-- `√(a² + b²)` for rationals `a`, `b`, rounded to precision `p` with `mode`. -/
def hypotRatPrecRound (a b : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.hypotRatPrecRound a b p mode) p mode true

/-- `√(x² + q²)` for a float `x` and a rational `q`, rounded to precision `p` with `mode`. -/
def hypotFloatRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  fitRange (AzBigExpFloat.hypotFloatRatPrecRound x.big q p mode) p mode true

/-- `√(q² + x²)` for a rational `q` and a float `x`, rounded to precision `p` with `mode`. -/
def hypotRatFloatPrecRound (q : AzRat) (x : AzFloat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  fitRange (AzBigExpFloat.hypotRatFloatPrecRound q x.big p mode) p mode true

end Azurite.AzFloat
