/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.BetaBracket
public import Azurite.AzBigExpFloat.BetaNear
public import Azurite.AzBigExpFloat.Equiv.BetaCertificate
public import Azurite.AzBigExpFloat.RoundToInteger
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzNat.Combinatorics.Factorial
public import Azurite.AzRat.Instances
public import Azurite.AzRat.Div
public import Azurite.AzInt.Pow
public import Azurite.AzInt.SumProduct
public import Azurite.AzInt.Instances
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The Beta function `B(a, b) = Γ(a) Γ(b) / Γ(a + b)`

`betaPrecRound a b p mode` is `B(a, b)` (DLMF §5.12) for floats `a`, `b`, rounded to precision
`p` in `mode`, with the comparison against the exact value; `beta a b` rounds to nearest at
the larger of the two precisions.

* **Special values**, following those of `Γ` (`AzBigExpFloat/Gamma.lean`).  `NaN` when `a` or `b` is
  `NaN`, `−∞`, or a negative integer (a pole of `Γ` where the sign is not determined).
  `B(+∞, b) = 0` for `b > 0` (and for `b = +∞`), `NaN` otherwise.  `B(0, b)`
  is `NaN`, as `Γ(0)`.
  **`B(a, b) = 0` exactly when `a + b` is a non-positive integer** and neither `a` nor `b` is
  one (`1/Γ` vanishes there) — decided exactly by `sumIsNonposInt`.
* **Exact values**: `B(a, 1) = 1/a` and `B(1, b) = 1/b` are divisions; `B(a, n)` for a
  positive integer `n ≤ 64` and a short `a` is the rational number
  `(n − 1)! / (a (a + 1) ⋯ (a + n − 1))`, rounded directly (`betaSmallInt?`).
* **Rounding.**  Ziv's loop on `betaCore` (`AzBigExpFloat/BetaBracket.lean`), whose bracket
  converges (`Equiv/BetaWidth.lean`).
* **Next to an integer** `a` or `b`, `B` is close to an elementary function that is often a short
  number (`1/a − (ψ(b) + γ) + O(a)` for a tiny `a`); one test that knows the side answers, at a cost
  that does not grow with the distance (`betaNear?`, `AzBigExpFloat/BetaNear.lean`).
* **No fuel.**  Every loop is backed by a certified one (`betaApprox_cert`,
  `Equiv/BetaCertificate.lean`), so `betaPrecRound` is correctly rounded at every argument
  (`betaPrecRound_eq`):
  * when `a` and `b` are not integers (`betaSpecial`), `B(a, b)` is a rational multiple of
    `π / sin (π a)` if `a + b` is an integer, and transcendental by Schneider's theorem
    (`Azurite.Fermat.transcendental_beta`) otherwise;
  * when one of them is an integer, `B(a, b)` is rational but not dyadic, except on the lines
    `a = 1`, `b = 1` and at `B(−1/2, 2) = −4` (`not_isDyadic_beta_int`), which are computed
    directly whatever the precisions of `a` and `b`.
* **At a zero argument**, where `B(a, b) ≈ 1/a` has the one-sided limits `±∞`,
  `betaPrecRound` is `NaN` (Malachite's `BigExponentFloat` rule: there is no negative zero to
  pick a side); `betaLimPrecRound` gives `+∞`, the limit from the right, which `AzFloat` signs
  by the zero.
-/

namespace Azurite.AzBigExpFloat

/-- The integer `∏_{j<n} (N + j D)`: the rising product of `N/D` times `D^n`, by a balanced
tree of pairwise products (`AzInt.product`). -/
def risingInt (N D : AzInt) (n : Nat) : AzInt :=
  AzInt.product ((List.range n).map fun (j : Nat) => N + (j : AzInt) * D)

/-- `B(N/D, n) = (n − 1)! Dⁿ / ∏_{j<n} (N + j D)` for a positive integer `n`, as one correctly
rounded division of two exact floats (a rational would cost a gcd of two long numbers). -/
def betaIntQuot (N D : AzInt) (n p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  divPrecRound (ofAzInt ((AzNat.factorial (n - 1)).toAzInt * D.pow n))
    (ofAzInt (risingInt N D n)) p mode

/-- Is `a` short enough for the exact path: its precision and the size of its exponent
together at most `2p + 1024` bits? -/
def betaIntModerate (a : AzBigExpFloat) (p : Nat) : Bool :=
  match a with
  | finite _ e q _ _ => decide (q + e.abs.toNat ≤ 2 * p + 1024)
  | _ => false

/-- `B(a, n)` for a positive integer `b = n ≤ 64` as one rounded division, when `g` holds. -/
def betaIntIf? (g : Bool) (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  if isInteger b && lt zero b && le b (ofAzNat (AzNat.ofNat 64)) && g then
    a.toAzRat?.map fun q =>
      let n := (truncToAzInt b).abs.toNat
      betaIntQuot (AzInt.mkNorm q.sign q.num) q.den.toAzInt n p mode
  else none

/-- **`B(a, n)` for a positive integer `n ≤ 64`** and a short `a`: the rational number
`(n − 1)! / (a (a + 1) ⋯ (a + n − 1))`, rounded directly — no `Γ`, and no doubt left when the
value is a float.  With `a = N/D`, `D` a power of two, it is `betaIntQuot N D n`: the product
is taken on integers.  `none` when `b` is not such an
integer or `a` is not short. -/
def betaSmallInt? (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  betaIntIf? (betaIntModerate a p) a b p mode

/-- The same for a long `a` next to an integer, where Ziv's loop can need as many bits as `a` has (up to
`2^20` bits). -/
def betaLongInt? (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  betaIntIf? ((nearSplit? a p).isSome && betaIntModerate a (2 ^ 19)) a b p mode

/-- `B(a, b)` for finite `a`, `b` (zero included), with the fuel of the Ziv loop explicit.
The loop is backed by a certified one (`betaApprox_cert`), so the result does not depend on the
fuel (`betaRealFuel_eq`). -/
def betaRealFuel (fuel : Nat) (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if hf : (a.isFinite && b.isFinite) = true then
    if hn : (isNegInt a || isNegInt b) = true then (nan, .eq)
    else if hz : (isZeroVal a || isZeroVal b) = true then (infinity true, .eq)
    else if hp : p = 0 then (nan, .eq)
    else if hb : isOneVal b = true then divPrecRound one a p mode
    else if ha : isOneVal a = true then divPrecRound one b p mode
    else if h4 : (betaIsNegFour a b || betaIsNegFour b a) = true then
      setPrecRound (ofAzInt (AzInt.ofInt (-4))) p mode
    else
      match betaSmallInt? a b p mode with
      | some r => r
      | none =>
        match betaSmallInt? b a p mode with
        | some r => r
        | none =>
          if hs : sumIsNonposInt a b = true then (zero, .eq)
          else
            match orTry (betaNear? a b p mode) fun _ =>
                orTry (betaLongInt? a b p mode) fun _ => betaLongInt? b a p mode with
            | some r => r
            | none =>
              haveI : NeZero p := ⟨hp⟩
              zivLoopBacked (betaApprox a b) p mode fuel (max 64 (p + 32))
                (betaApprox_cert hf hn hz hb ha h4 hs p mode _ (by omega))
  else (nan, .eq)

/-- `B(a, b)` for finite `a`, `b` (zero included). -/
def betaReal (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  betaRealFuel (gammaFuel p) a b p mode

/-- `B(+∞, y)`: `0` for `y > 0`, `NaN` otherwise. -/
def betaInfinite (y : AzBigExpFloat) : AzBigExpFloat × Ordering :=
  if lt zero y then (zero, .eq) else (nan, .eq)

/-- **`B(a, b)` rounded to precision `p` with `mode`, with the fuel of the Ziv loop
explicit**, and the comparison with the exact value.  The specification is
`betaLimPrecRoundFuel_zivSpec` (`Equiv/Beta.lean`). -/
def betaLimPrecRoundFuel (fuel : Nat) (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match a, b with
  | nan, _ => (nan, .eq)
  | _, nan => (nan, .eq)
  | infinity s, b => if s then betaInfinite b else (nan, .eq)
  | a, infinity s => if s then betaInfinite a else (nan, .eq)
  | a, b => betaRealFuel fuel a b p mode

/-- `B(a, b)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` at a negative integer, and for `p = 0` unless the value is `0` or `+∞`):
`betaLimPrecRoundFuel` at the fuel `gammaFuel p`, on which the result does not depend
(`betaLimPrecRound_eq`). -/
def betaLimPrecRound (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  betaLimPrecRoundFuel (gammaFuel p) a b p mode

/-- `betaPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits `±∞`
differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`betaLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the value
`AzFloat` uses at `+0`).  The specification is `betaPrecRoundFuel_zivSpec`. -/
def betaPrecRoundFuel (fuel : Nat) (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if (a.isZero || b.isZero) = true then (nan, .eq) else betaLimPrecRoundFuel fuel a b p mode

/-- `betaLimPrecRound` with `NaN` when `a` or `b` is `0` (`betaPrecRoundFuel` at the same fuel);
the specification is `betaPrecRound_eq`. -/
def betaPrecRound (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  betaPrecRoundFuel (gammaFuel p) a b p mode

/-- `B(a, b)` rounded to nearest at the larger of the precisions of `a` and `b`. -/
def beta (a b : AzBigExpFloat) : AzBigExpFloat :=
  (betaPrecRound a b (max (a.precision?.getD 1) (b.precision?.getD 1)) .Nearest).1

end Azurite.AzBigExpFloat
