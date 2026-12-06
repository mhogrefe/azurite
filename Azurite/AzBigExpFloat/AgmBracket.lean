/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Add
public import Azurite.AzBigExpFloat.AddSubRat
public import Azurite.AzBigExpFloat.Compare
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzBigExpFloat.Mul
public import Azurite.AzBigExpFloat.Precision
public import Azurite.AzBigExpFloat.Shift
public import Azurite.AzBigExpFloat.Sqrt
public import Azurite.AzBigExpFloat.Ziv
public import Azurite.AzRat.Compare

@[expose] public section

/-!
## The arithmetic–geometric mean: the bracket

The bracket of `AGM(x, y)` (MCA §4.8) for the functions `agmPrecRound`, `agmRatPrecRound`,
`agmFloatRatPrecRound` of `AzBigExpFloat/Agm.lean`.  The iteration
`(a, b) ↦ ((a + b)/2, √(ab))` is run at a working precision `w` as an **interval iteration**:
lower bounds are rounded down and upper bounds up at every operation, so `aLo ≤ a_n ≤ aHi` and
`bLo ≤ b_n ≤ bHi` hold exactly (the step is monotone in both arguments).  Since
`b_n ≤ AGM(x, y) ≤ a_n` for `n ≥ 1`, `[bLo, aHi]` brackets the AGM, and Ziv's loop raises `w`
until the rounding is determined.  The iteration stops once the bracket is
relatively narrow (`agmConverged`, a cheap test that only affects speed, not correctness): the
bracket then has relative width about `2^(8−w)`, so with `w = p + 64` an attempt fails only when
`AGM(x, y)` lies within about `2^(−p−55)` of a `(p+1)`-bit boundary — probability `≈ 2^(−55)` for
a "random" value — and the fuel is exhausted only within `≈ 2^(−15p−1000)` of a boundary.

Two more brackets share the engine: `agmRatApprox` (two `AzRat`s) and `agmFloatRatApprox` (an
`AzBigExpFloat` and an `AzRat`), seeding the interval iteration with the floor and ceiling of the
rational at the working precision (`ratBounds`).

`agmFuel p` is the fuel of the first, structurally recursive loop: four doublings of the working
precision (brackets of width `2^(−16(p + 64))`).
-/

namespace Azurite.AzBigExpFloat

/-- Lower and upper bounds for the current AGM pair `(a_n, b_n)`. -/
structure AgmBounds where
  aLo : AzBigExpFloat
  aHi : AzBigExpFloat
  bLo : AzBigExpFloat
  bHi : AzBigExpFloat

/-- One AGM step on the bounds at working precision `w`: lower bounds rounded down, upper bounds
rounded up (the halving is exact). -/
def agmStep (w : Nat) (s : AgmBounds) : AgmBounds :=
  { aLo := (addPrecRound s.aLo s.bLo w .Floor).1 >>> (1 : Nat)
    aHi := (addPrecRound s.aHi s.bHi w .Ceiling).1 >>> (1 : Nat)
    bLo := (sqrtPrecRound (mulPrecRound s.aLo s.bLo w .Floor).1 w .Floor).1
    bHi := (sqrtPrecRound (mulPrecRound s.aHi s.bHi w .Ceiling).1 w .Ceiling).1 }

/-- One AGM step on a single pair `(a, b)`, every operation rounded **down** at precision `w`
(the halving is exact).  Used with an a priori error bound instead of the interval iteration:
rounding down keeps `a ≤ a_n`, `b ≤ b_n`, and the relative error below the exact iterates grows
only additively, by `8 · 2^(−w)` per step (`relLower_agmStepLo`), because the step is monotone
and homogeneous.  Half the work of `agmStep`. -/
def agmStepLo (w : Nat) (s : AzBigExpFloat × AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  ((addPrecRound s.1 s.2 w .Floor).1 >>> (1 : Nat),
    (sqrtPrecRound (mulPrecRound s.1 s.2 w .Floor).1 w .Floor).1)

/-- The rounded-down step iterated a fixed number of times. -/
def agmIterLoN (w : Nat) : Nat → AzBigExpFloat × AzBigExpFloat → AzBigExpFloat × AzBigExpFloat
  | 0, s => s
  | n + 1, s => agmIterLoN w n (agmStepLo w s)

/-- Stop once `aHi − bLo ≤ aHi · 2^(8−w)` (speed only; any number of steps is correct).  The
rounding noise alone keeps the bracket about `8` ulps wide at precision `w`, so the threshold
must be well above one ulp; `256` ulps is reached as soon as the exact gap `a_n − b_n` has
become negligible. -/
def agmConverged (w : Nat) (s : AgmBounds) : Bool :=
  le (addPrecRound s.aHi (-s.bLo) w .Ceiling).1 (s.aHi >>> (w - 8))

/-- Iterate until converged, at most `fuel` steps. -/
def agmIter (w : Nat) : Nat → AgmBounds → AgmBounds
  | 0, s => s
  | fuel + 1, s => if agmConverged w s then s else agmIter w fuel (agmStep w s)

/-- The exponent magnitude in bits (`0` for non-finite values). -/
def expBits : AzBigExpFloat → Nat
  | finite _ e _ _ _ => e.abs.size
  | _ => 0

/-- Steps allowed at working precision `w`: `lg` of the exponent gap to reach the quadratic
regime, then `lg w` more; `w + |e_x| + |e_y| + 2` is far more than enough. -/
def agmIterFuel (x y : AzBigExpFloat) (w : Nat) : Nat := w + expBits x + expBits y + 2

/-- The bracket of the AGM from initial bounds `s₀` at working precision `w`: at least one step,
then iterate (at most `fuel` more steps); the ends `bLo ≤ AGM ≤ aHi`, given by their rounding
procedures. -/
def agmApproxFrom (s₀ : AgmBounds) (fuel w : Nat) : Roundable × Roundable :=
  let s := agmIter w fuel (agmStep w s₀)
  (fun p mode => setPrecRound s.bLo p mode, fun p mode => setPrecRound s.aHi p mode)

/-- The bracket of `AGM(x, y)` for exact floats `x, y`. -/
def agmApprox (x y : AzBigExpFloat) (w : Nat) : Roundable × Roundable :=
  agmApproxFrom ⟨x, x, y, y⟩ (agmIterFuel x y w) w

/-- The floats below and above a rational at working precision `w`. -/
def ratBounds (q : AzRat) (w : Nat) : AzBigExpFloat × AzBigExpFloat :=
  ((ofAzRatRound q w .Floor).1, (ofAzRatRound q w .Ceiling).1)

/-- A bit-length proxy for the magnitude of a rational, for the step fuel. -/
def ratExpBits (q : AzRat) : Nat := q.num.size + q.den.size

/-- The bracket of `AGM(q₁, q₂)` for rationals: both seeded by their floor/ceiling at `w`. -/
def agmRatApprox (q₁ q₂ : AzRat) (w : Nat) : Roundable × Roundable :=
  let b₁ := ratBounds q₁ w
  let b₂ := ratBounds q₂ w
  agmApproxFrom ⟨b₁.1, b₁.2, b₂.1, b₂.2⟩ (w + ratExpBits q₁ + ratExpBits q₂ + 2) w

/-- The bracket of `AGM(x, q)` for a float `x` and a rational `q`. -/
def agmFloatRatApprox (x : AzBigExpFloat) (q : AzRat) (w : Nat) : Roundable × Roundable :=
  let b := ratBounds q w
  agmApproxFrom ⟨x, x, b.1, b.2⟩ (w + expBits x + ratExpBits q + 2) w

/-- Four doublings of the working precision from `p + 64`. -/
def agmFuel (p : Nat) : Nat := zivDefaultFuel p

end Azurite.AzBigExpFloat
