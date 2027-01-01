/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.BetaGap
public import Azurite.AzBigExpFloat.Beta

@[expose] public section

/-!
# The complex Beta function on `AzComplexBigExpFloat`

`betaPrecRound a b pRe pIm mRe mIm` is `B(a, b) = Γ(a) Γ(b) / Γ(a + b)` with the real part rounded to `(pRe, mRe)` and the imaginary
part to `(pIm, mIm)`, each once.

**Method.**  Ziv's loop (`boxLoop`) on the parts of the enclosure `cbetaBox` of `BetaBracket.lean`, the product of enclosures of
`Γ(a)`, `Γ(b)` and `1/Γ(a + b)`; the sum `a + b` is formed exactly.  Where a part is known exactly it is rounded directly
(`BetaExact.lean`): a part that is `0` because of a symmetry (`betaZeroPart`: `b = conj a`, `a + b = 1`, or `a` real and
`a + 2 Re b = 1`), and both parts where an argument is a positive integer at most `64` (`betaExact?`), where `B` is a rational function
of the other one.

**Fuel.**  No fuel is involved where an argument is a positive integer (there the loop hands over to the exact value, a rational
function: `betaIntRound`) or where both arguments are real (`AzBigExpFloat.betaPrecRound_eq`): `betaPrecRound_eq_of_int`.  Elsewhere it
is not known whether a part of `B(a, b)` can be a rounding boundary, so the loops have fuel: `betaPrecRoundFuel` takes the numbers of
doublings of the working precision for the two parts, and `betaPrecRound` uses `zivDefaultFuel`.  A part is the correctly rounded
value, or `NaN` if the fuel runs out; enough fuel gives the correctly rounded value unless a part of the exact value is a rounding
boundary (`Equiv/Beta.lean`).

**Special values.**

* A part that is `NaN` or infinite gives `NaN + NaN i` (the real function has `B(+∞, b) = 0` for `b > 0`; the complex one has no
  values at infinity).
* `a` or `b` at a pole `0, −1, −2, …` of `Γ`: `NaN + NaN i`.
* Two real arguments: the real function `AzBigExpFloat.betaPrecRound` with the imaginary part `0`.
* `a + b` at a pole of `Γ`, neither `a` nor `b` at one: `B(a, b) = 0`, exactly.

**A limitation.**  The sum `a + b` is an exact float, so its precision is the distance between the exponents of the parts of `a` and
`b`: arguments whose exponents differ by millions cost that many bits in every operation on the sum.
-/

namespace Azurite.AzBigExpFloat

/-- The bracket of a part of the number that the complex enclosures `box w` hold, at the working precision `w`. -/
def boxApprox (im : Bool) (box : ℕ → Option CEncl) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => (box w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

/-- **Ziv's loop on a part of a family of complex enclosures.** -/
def boxLoop (im : Bool) (box : ℕ → Option CEncl) (fuel p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoop (boxApprox im box p mode) p mode fuel (p + zivGuardBits)

/-- Is the finite float `x` a pole of `Γ`: `0` or a negative integer? -/
def isPoleF (x : AzBigExpFloat) : Bool := !lt zero x && isInteger x

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `B(a, b)`** with the fuel of its loop. -/
def betaPart (im : Bool) (fuel : ℕ) (a b : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if !(a.isFinite && b.isFinite) then (.nan, .eq)
  else if (a.im.isZero && isPoleF a.re) || (b.im.isZero && isPoleF b.re) then (.nan, .eq)
  else if a.im.isZero && b.im.isZero then
    if im then (.zero, .eq) else AzBigExpFloat.betaPrecRoundFuel fuel a.re b.re p mode
  else tryOr (betaGap? im a.re a.im b.re b.im p mode) fun _ =>
    if isZeroSum [a.im, b.im] && isPoleSum a.re b.re then (.zero, .eq)
    else if betaZeroPart im a.re a.im b.re b.im then (.zero, .eq)
    else
      match betaExact? im a.re a.im b.re b.im p mode with
      | some r => r
      | none =>
        match betaTay? im a.re a.im b.re b.im p mode with
        | some r => r
        | none =>
          if betaIntArg a.re a.im b.re b.im then
            nanOrElse (boxLoop im (cbetaBox a.re a.im b.re b.im) (min fuel (betaIntLevels a.re a.im b.re b.im p)) p mode)
              fun _ => betaIntRound im a.re a.im b.re b.im p mode
          else boxLoop im (cbetaBox a.re a.im b.re b.im) fuel p mode

/-- `B(a, b)` with the fuel of the loops of the two parts explicit. -/
def betaPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (betaPart false fuel.1 a b pRe mRe) (betaPart true fuel.2 a b pIm mIm)

/-- **`B(a, b)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision, or in a part
whose fuel runs out). -/
def betaPrecRound (a b : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  betaPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) a b pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
