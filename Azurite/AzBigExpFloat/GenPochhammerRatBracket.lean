/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GenPochhammerBracket
public import Azurite.AzBigExpFloat.PochhammerRatBracket
public import Azurite.AzBigExpFloat.BetaRatBracket
public import Azurite.AzBigExpFloat.GammaRatBracket
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The brackets of the generalized Pochhammer symbol of two rationals

The pieces of `genPochhammerRatPrecRound` (`AzBigExpFloat/GenPochhammerRat.lean`) that its Ziv
certificate (`Equiv/GenPochhammerRatCertificate.lean`) is about: the pole test and the
bracket of the reciprocal branch, the bracket of the quotient, and the test for the arguments at
which the value is known to be irrational (`genPochRatKnown`).
-/

namespace Azurite.AzBigExpFloat

/-- Is `x` an integer with `1 ≤ x ≤ n`? -/
def genPochRatPole (x : AzRat) (n : Nat) : Bool :=
  decide (x.den = 1) && x.sign && decide (x.num ≠ 0)
    && !(AzNat.compare x.num (AzNat.ofNat n) == .gt)

/-- The bracket of `1/((x − n)ₙ)` as a pair of `Roundable`s (`s = x − n`). -/
def recipPochRatApprox (s : AzRat) (n w : Nat) : Roundable × Roundable :=
  gammaApproxOf
    (recipPochCoreOf (lnGammaRatEncl s) (pochRatSplit s n) n
      (gammaLnBits (expOf (addPrecRound (ofAzRatRound s.abs 64 .Ceiling).1
        (ofAzNat (AzNat.ofNat n)) 64 .Ceiling).1)) w) w

/-- The bracket of `Γ(s)/Γ(x)` as a pair of `Roundable`s (`s = x + y`). -/
def genPochRatApprox (x s : AzRat) (w : Nat) : Roundable × Roundable :=
  gammaApproxOf
    (gammaQuotEnclOf (lnGammaRatEncl x) (lnGammaRatEncl s) (gammaRatExp x) (gammaRatExp s)
      (gammaRatFrac x) (gammaRatFrac s) w) w

/-- Is `x` one of `0, −1, −2, …`? -/
def isNonposIntRat (x : AzRat) : Bool :=
  decide (x.den = 1) && (decide (x.num = 0) || !x.sign)

/-- Is `y` not an integer, but `x` or `s = x + y` one, away from the poles?  Then `Γ(s)/Γ(x)` is
irrational, as in `genPochKnown`. -/
def genPochRatKnown (x y s : AzRat) : Bool :=
  decide (y.den ≠ 1) && !isNonposIntRat x && !isNonposIntRat s
    && (decide (x.den = 1) || decide (s.den = 1))

end Azurite.AzBigExpFloat
