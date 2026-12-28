/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Exp
public import Azurite.AzComplexBigExpFloat.WrightOmega
public import Azurite.AzBigExpFloat.CosRat

@[expose] public section

/-!
# The complex Wright `ω` function on `AzComplexFloat`

`wrightOmegaPrecRound z` is `ω(z)` of DLMF §4.13, the solution `w` of `w + ln w = z`.  The parts are those of
`AzComplexBigExpFloat/WrightOmega.lean`, each rounded once and fitted into the exponent range.  `ω(conj z) = conj ω(z)` for all `z`, also with
signed zeros, and `ω` has no jump on the real axis.

**Special values** for `z = a + bi`, where `t` is the sign of `b`, also for zeros:

| `z` | `ω(z)` |
|---|---|
| `a ± 0i` | `ω(a) + t0 i`, with `ω(−∞) = +0`, `ω(∞) = ∞`; `NaN + t0 i` if `a` is `NaN` |
| `+∞ + bi`, finite `b` | `+∞ + bi` |
| `−∞ + bi`, `−π < b < π` | `±0 + t0 i` with the sign of `cos b` |
| `−∞ + bi`, any other finite `b` | `−∞ + (b − tπ) i` |
| `+∞ ± ∞i` | `+∞ + t∞ i` |
| `a ± ∞i`, finite `a` or `a = −∞` | `−∞ + t∞ i` |
| `NaN ± ∞i` | `NaN + t∞ i` |
| `+∞ + NaN i` | `+∞ + NaN i` |

and `NaN + NaN i` for any other `z` with a `NaN` part.  These are limits, except for `+∞ ± ∞i`, where the real part of `ω` tends to `∞` only if
`b` grows more slowly than `e^a`.

**Very negative real parts.**  For `a < −2^41` and `|b| < π` the value is about `e^z` and far below the smallest positive number, so that only the
signs of its parts matter: those of `cos b` and `sin b`.  Then nothing else is computed (`omegaIsTiny`).

`wrightOmegaGaussianRatPrecRound` is the same for a Gaussian rational, where exact zeros are `+0`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (wrightOmegaPart wrightOmegaRatPart belowPi)

/-- What a number of the sign `s` far below the smallest positive one is fitted to. -/
def omegaTiny (s : Bool) (p : ℕ) (mode : RoundingMode) : AzFloat × Ordering :=
  let c := AzBigExpFloat.powerOf2 (AzInt.ofInt (-1073741826))
  AzFloat.fitRange (AzBigExpFloat.setPrecRound (if s then c else -c) p mode) p mode true

/-- Are the parts of `ω(z)` far below the smallest positive number, with the signs of `cos b` and `sin b`?  `c` is the rounded cosine. -/
def omegaIsTiny (low : Bool) (b : AzBigExpFloat) (c : Unit → AzBigExpFloat) : Bool :=
  low && (if hb : b.isFinite = true then belowPi b hb else false) &&
    AzBigExpFloat.lt (.powerOf2 (AzInt.ofInt (-1099511627776))) (c ()).abs

/-- `cos b` with two bits. -/
def cosTwo (b : AzBigExpFloat) : AzBigExpFloat := (AzBigExpFloat.cosPrecRound b 2 .Nearest).1

/-- The sign of an exact zero of the real part, which occurs for `−∞ + bi` with `|b| < π`: that of `cos b`. -/
def omegaReSign (z : AzComplexFloat) : Bool :=
  if hb : z.im.big.isFinite = true then !(belowPi z.im.big hb) || (cosTwo z.im.big).isPositive else true

/-- **`ω(z)`**, each part rounded once (`NaN` for a zero precision). -/
def wrightOmegaPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.re.big.isFinite && omegaIsTiny (AzBigExpFloat.lt z.re.big (-expClamp)) z.im.big (fun _ => cosTwo z.im.big) then
      pair (omegaTiny (cosTwo z.im.big).isPositive pRe mRe)
        (if z.im.isZero then (.zero z.im.signBit, .eq) else omegaTiny z.im.signBit pIm mIm)
    else
      pair (AzFloat.fitRange (wrightOmegaPart false z.re.big z.im.big pRe mRe) pRe mRe (omegaReSign z))
        (AzFloat.fitRange (wrightOmegaPart true z.re.big z.im.big pIm mIm) pIm mIm z.im.signBit)

/-- `ω(z)` at the larger precision of the parts, to nearest. -/
def wrightOmega (z : AzComplexFloat) : AzComplexFloat :=
  (wrightOmegaPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- **`ω(w)`** for a Gaussian rational `w`, each part rounded once. -/
def wrightOmegaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    let c := fun _ : Unit => (AzBigExpFloat.cosRatPrecRound w.im 2 .Nearest).1
    -- a float next to the imaginary part decides whether it is well below `π`
    let b := (AzBigExpFloat.ofAzRatRound w.im.abs 64 .Ceiling).1
    if omegaIsTiny (decide (w.re < -expClampRat)) b c then
      pair (omegaTiny (c ()).isPositive pRe mRe) (if w.im.num = 0 then (.posZero, .eq) else omegaTiny w.im.sign pIm mIm)
    else fitC (AzComplexBigExpFloat.wrightOmegaGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
