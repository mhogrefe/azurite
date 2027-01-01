/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.BetaBracket
public import Azurite.AzBigExpFloat.GammaRatBracket
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The bracket of the Beta function of two rationals

The bracket of `B(a, b)` for `AzRat`s is that of the float function (`betaEnclOf`,
`AzBigExpFloat/BetaBracket.lean`) with the arguments entering by the enclosures `lnGammaRatEncl` and
the distances to the nearest integer `gammaRatFrac`; `betaRatSpecial` recognizes the arguments
where `B(a, b)` is known to be irrational (`a`, `b` not integers).  The functions are in
`AzBigExpFloat/BetaRat.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The integer `k` nearest to `q`, the sign of `q − k` (`true`: negative) and a positive
enclosure of `|q − k|`; `none` when `q` is an integer. -/
def gammaRatFrac (q : AzRat) (W : Nat) : Option (Bool × AzInt × Encl) :=
  let k := (q.round .Nearest).1
  let d := q - k.toAzRat
  if d.num = 0 then none
  else some (!d.sign, k, lnGammaRatEncl (if d.sign then d else -d) W)

/-- The bracket of `B(a, b)` as a pair of `Roundable`s (`s = a + b`), strict on both sides; the
dummy bracket `[−1, 1]` when the pieces give nothing. -/
def betaRatApprox (a b s : AzRat) (w : Nat) : Roundable × Roundable :=
  gammaApproxOf
    (betaEnclOf (lnGammaRatEncl a) (lnGammaRatEncl b) (lnGammaRatEncl s) (gammaRatExp a)
      (gammaRatExp b) (gammaRatExp s) (gammaRatFrac a) (gammaRatFrac b) (gammaRatFrac s) w) w

/-- Is `q` a negative integer? -/
def betaRatPole (q : AzRat) : Bool :=
  decide (q.num ≠ 0) && decide (q.den = 1) && !q.sign

/-- **Is `B(a, b)` computed as a rational number?**  For a positive integer `b = n ≤ 64`, and an
`a` whose numerator and denominator have at most `2p + 1024` bits together; for `n = 1`, where
the value `1/a` is one division, any `a`. -/
def betaRatIsSmallInt (a b : AzRat) (p : Nat) : Bool :=
  decide (b.den = 1 ∧ b.sign = true ∧ b.num ≠ 0 ∧ b.num ≤ AzNat.ofNat 64
    ∧ (b.num = 1 ∨ a.num.size + a.den.size ≤ 2 * p + 1024))

/-- Arguments where `B(a, b)` is known to be irrational: `a` and `b` are not integers.  If
`a + b` is an integer, `B(a, b)` is a rational multiple of `π / sin (π a)`; otherwise it is
transcendental by Schneider's theorem (`Azurite.Fermat.transcendental_beta`).  To be used off
the zeros of `B`, where `a + b` is a non-positive integer.  (Where `a` or `b` is an integer the
value is rational, and Ziv's loop needs no fuel either: `betaRatApprox_cert`,
`Equiv/BetaRatCertificate.lean`.) -/
def betaRatSpecial (a b : AzRat) : Bool :=
  decide (a.den ≠ 1) && decide (b.den ≠ 1)

end Azurite.AzBigExpFloat
