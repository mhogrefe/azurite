/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.QGamma
public import Azurite.AzBigExpFloat.Beta
public import Azurite.AzBigExpFloat.BetaRat
public import Azurite.AzBigExpFloat.BetaFloatRat
public import Azurite.AzRat.Add
public import Azurite.AzRat.Mul

@[expose] public section

/-!
## The `q`-beta function

`B_q(a, b) = Γ_q(a) Γ_q(b) / Γ_q(a + b)` (DLMF 5.18.11) for a base `q > 0` and real `a`, `b`,
rounded to precision `p` in `mode` with the comparison against the exact value; `Γ_q` is the
`q`-gamma function of `AzBigExpFloat/QGamma.lean` (`Γ` at `q = 1`, continued to `q > 1`).

**Six functions**: the base a float or a rational, and the two arguments — in which the
function is symmetric — two floats, a float and a rational, or two rationals:

| base | arguments | function |
|---|---|---|
| `AzBigExpFloat` | `AzBigExpFloat`, `AzBigExpFloat` | `qBetaPrecRound q a b p mode`, `qBeta q a b` |
| `AzBigExpFloat` | `AzBigExpFloat`, `AzRat` | `qBetaFloatFloatRatPrecRound`, `qBetaFloatFloatRat` |
| `AzBigExpFloat` | `AzRat`, `AzRat` | `qBetaFloatRatRatPrecRound`, `qBetaFloatRatRat` |
| `AzRat` | `AzBigExpFloat`, `AzBigExpFloat` | `qBetaRatFloatFloatPrecRound`, `qBetaRatFloatFloat` |
| `AzRat` | `AzBigExpFloat`, `AzRat` | `qBetaRatFloatRatPrecRound`, `qBetaRatFloatRat` |
| `AzRat` | `AzRat`, `AzRat` | `qBetaRatPrecRound`, `qBetaRat` |

each with a `…Fuel` variant that has the fuel of the Ziv loop as an argument.

* **The base.**  `NaN` for a base that is `NaN`, `≤ 0` or `+∞`; at the base `1` the function
  is `B` (`betaPrecRoundFuel`, `betaFloatRatPrecRoundFuel`, `betaRatPrecRoundFuel`).
* **Special values**, as for `B` (`AzBigExpFloat/Beta.lean`).  `NaN` when `a` or `b` is `NaN`,
  `−∞`, `0` or a negative integer; **`0` exactly when `a + b` is a
  non-positive integer** and neither `a` nor `b` is one.  At `+∞`: for `q > 1`,
  `B_q(+∞, b) = 0` for `b > 0` as for `B`; **for `q < 1` the limit is not `0`** —
  `B_q(a, b) → Γ_q(b) (1 − q)^b` as `a → +∞` — and the function answers `NaN` there.
* **Exact values**: at positive integers `m`, `n` the value is the rational number
  `Γ_q(m) Γ_q(n) / Γ_q(m + n)`, formed and rounded when the three `q`-factorials are
  (`qGammaExact?`).
* **Rounding.**  Everywhere else Ziv's loop with fuel (`qGammaFuel`) on the bracket
  `qBetaApproxOf`: the three enclosures of `ln |Γ_q|` (`qGammaLnEnclOf`,
  `AzBigExpFloat/QGammaBracket.lean`) at `a`, `b` and `a + b`, added, and the exponential.  The
  specifications are the six `…_zivSpec` (`Equiv/QBeta.lean`).
* **A float and a rational argument**: the float is taken as the rational it is
  (`toAzRat?`), as for `betaFloatRat`; an argument below `2^(−10⁸)` in absolute value is a
  long rational and slow.
* **Cost**: three `Γ_q`.  A bracket of its own — one product
  `∏ (1 − p^(k+1)) (1 − p^(a+b+k)) / ((1 − p^(a+k)) (1 − p^(b+k)))`, in which the powers of
  `1 − p` cancel — would be about twice as fast; not done.
* **Values that are rounding boundaries off the integers** exist and end only with the fuel:
  `B_q(1, b) = (1 − q)/(1 − q^b)` is `3/2` at `q = 1/4`, `b = 1/2`.
* **At a zero argument**, where `B_q(a, b) ≈ 1/a` has the one-sided limits `±∞`, the six
  functions are `NaN` (Malachite's `BigExponentFloat` rule, as `B`); the `…LimPrecRound` versions
  give `+∞`, the limit from the right, which `AzFloat` signs by the zero.
-/

namespace Azurite.AzBigExpFloat

/-- Is the class a pole `−1, −2, …`? -/
def QArgKind.isPole : QArgKind → Bool
  | .pole => true
  | _ => false

/-- Is the class `0`? -/
def QArgKind.isZero : QArgKind → Bool
  | .zero => true
  | _ => false

/-- The enclosure of `ln |B_q(a, b)|` with the sign of `B_q(a, b)`, from the three
enclosures of `ln |Γ_q|`. -/
def qBetaLnEnclOf (A B C : QGammaIn) (w : Nat) : Option (Bool × Encl) :=
  (qGammaLnEnclOf A w).bind fun ra =>
    (qGammaLnEnclOf B w).bind fun rb =>
      (qGammaLnEnclOf C w).map fun rc =>
        ((ra.1 != rb.1) != rc.1, Encl.sub (w + 64) (Encl.add (w + 64) ra.2 rb.2) rc.2)

/-- The sign of a value and a positive enclosure of its absolute value at Ziv level `w`, from
an enclosure of the logarithm of the absolute value with the sign. -/
def lnCoreExp (l : Nat → Option (Bool × Encl)) (w : Nat) : Option (Bool × Encl) :=
  (l w).bind fun r => (gammaExpEncl false r.2 w).map fun g => (r.1, g)

/-- The bracket of `B_q(a, b)` as a pair of `Roundable`s. -/
def qBetaApproxOf (Q : QBase) (Sa Sb Ss : QArg) (w : Nat) : Roundable × Roundable :=
  gammaApproxOf (lnCoreExp
    (qBetaLnEnclOf (qGammaInOf Q Sa) (qGammaInOf Q Sb) (qGammaInOf Q Ss)) w) w

/-- The exact value `B_q(m, n)` at positive integers, when it is formed at precision `p`. -/
def qBetaExact? (Q : QBase) (ka kb : QArgKind) (p : Nat) : Option AzRat :=
  match ka, kb with
  | .posInt m, .posInt n =>
    (qGammaExact? Q m p).bind fun ra =>
      (qGammaExact? Q n p).bind fun rb =>
        (qGammaExact? Q (m + n) p).map fun rc => ra * rb / rc
  | _, _ => none

/-- **`B_q(a, b)` for a base, two arguments and their sum given by their data**, with the
fuel of the Ziv loop explicit. -/
def qBetaOf (Q : QBase) (Sa Sb Ss : QArg) (fuel p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if Sa.kind.isPole || Sb.kind.isPole then (nan, .eq)
  else if Sa.kind.isZero || Sb.kind.isZero then (infinity true, .eq)
  else if p = 0 then (nan, .eq)
  else if Ss.kind.isZero || Ss.kind.isPole then (zero, .eq)
  else
    match qBetaExact? Q Sa.kind Sb.kind p with
    | some r => ofAzRatRound r p mode
    | none => zivLoop (qBetaApproxOf Q Sa Sb Ss) p mode fuel (max 64 (p + 32))

/-- The sum of two finite floats as an argument: its enclosures by the rounded sums, and the
class `zero` exactly when the sum is a non-positive integer (`sumIsNonposInt`). -/
def qArgSumFloat (a b : AzBigExpFloat) : QArg where
  X := fun V => Encl.add V (Encl.exact a) (Encl.exact b)
  absX := fun V =>
    let s := Encl.add V (Encl.exact a) (Encl.exact b)
    if le (-a) b then (clampNonneg s.1, s.2)
    else (clampNonneg (Encl.neg s).1, (Encl.neg s).2)
  shift := (qArgFloat a).shift + (qArgFloat b).shift
  eb := (qArgFloat a).eb + (qArgFloat b).eb + 2
  kind := if sumIsNonposInt a b then .zero else .general

/-- `B_q(+∞, y)` for a float `y`: `0` for a base `q > 1` and `y > 0`, `NaN` otherwise. -/
def qBetaInfinite (inv : Bool) (y : AzBigExpFloat) : AzBigExpFloat × Ordering :=
  if inv && lt zero y then (zero, .eq) else (nan, .eq)

/-- `B_q(a, b)` on a base given by its data and two floats. -/
def qBetaFloatArgs (Q : QBase) (fuel : Nat) (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match a, b with
  | nan, _ => (nan, .eq)
  | _, nan => (nan, .eq)
  | infinity s, b => if s then qBetaInfinite Q.inv b else (nan, .eq)
  | a, infinity s => if s then qBetaInfinite Q.inv a else (nan, .eq)
  | a, b => qBetaOf Q (qArgFloat a) (qArgFloat b) (qArgSumFloat a b) fuel p mode

/-- `B_q(a, b)` on a base given by its data and two rationals. -/
def qBetaRatArgs (Q : QBase) (fuel : Nat) (a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaOf Q (qArgRat a) (qArgRat b) (qArgRat (a + b)) fuel p mode

/-- `B_q(a, b)` on a base given by its data, a float and a rational: the float as the
rational it is. -/
def qBetaMixedArgs (Q : QBase) (fuel : Nat) (a : AzBigExpFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match a.toAzRat? with
  | some r => qBetaRatArgs Q fuel r b p mode
  | none =>
    match a with
    | infinity true => if Q.inv && ratIsPos b then (zero, .eq) else (nan, .eq)
    | _ => (nan, .eq)

/-! ### A float base -/

/-- **`B_q(a, b)` for floats `q`, `a`, `b`, rounded to precision `p` with `mode`, with the
fuel of the Ziv loop explicit**, and the comparison with the exact value.  The specification
is `qBetaLimPrecRoundFuel_zivSpec` (`Equiv/QBeta.lean`). -/
def qBetaLimPrecRoundFuel (fuel : Nat) (q a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if q.isFinite && lt zero q then
    if le q one && le one q then betaLimPrecRoundFuel fuel a b p mode
    else qBetaFloatArgs (qBaseFloat q) fuel a b p mode
  else (nan, .eq)

/-- `B_q(a, b)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for a base that is not positive and finite, at the poles, for `p = 0` unless
the value is `0` or `+∞`, or if the fuel runs out). -/
def qBetaLimPrecRound (q a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaLimPrecRoundFuel (qGammaFuel (lt a zero || lt b zero) p) q a b p mode

/-- `qBetaPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits `±∞`
differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`qBetaLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the value
`AzFloat` uses at `+0`).  The specification is `qBetaPrecRoundFuel_zivSpec`. -/
def qBetaPrecRoundFuel (fuel : Nat) (q a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if (a.isZero || b.isZero) = true then (nan, .eq) else qBetaLimPrecRoundFuel fuel q a b p mode

/-- `qBetaLimPrecRound` with `NaN` when `a` or `b` is `0` (`qBetaPrecRoundFuel` at the same fuel);
the specification is `qBetaPrecRound_eq_or`. -/
def qBetaPrecRound (q a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaPrecRoundFuel (qGammaFuel (lt a zero || lt b zero) p) q a b p mode

/-- `B_q(a, b)` rounded to nearest at the largest of the precisions of `q`, `a` and `b`. -/
def qBeta (q a b : AzBigExpFloat) : AzBigExpFloat :=
  (qBetaPrecRound q a b
    (max (q.precision?.getD 1) (max (a.precision?.getD 1) (b.precision?.getD 1))) .Nearest).1

/-- **`B_q(a, b)` for a float `q`, a float `a` and a rational `b`**, with the fuel of the Ziv
loop explicit.  The specification is `qBetaFloatFloatRatLimPrecRoundFuel_zivSpec`. -/
def qBetaFloatFloatRatLimPrecRoundFuel (fuel : Nat) (q a : AzBigExpFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if q.isFinite && lt zero q then
    if le q one && le one q then betaFloatRatLimPrecRoundFuel fuel a b p mode
    else qBetaMixedArgs (qBaseFloat q) fuel a b p mode
  else (nan, .eq)

/-- `B_q(a, b)` for a float `q`, a float `a` and a rational `b`, rounded to precision `p` with
`mode`. -/
def qBetaFloatFloatRatLimPrecRound (q a : AzBigExpFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  qBetaFloatFloatRatLimPrecRoundFuel (qGammaFuel (lt a zero || !b.sign) p) q a b p mode

/-- `qBetaFloatFloatRatPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits
`±∞` differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`qBetaFloatFloatRatLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the
value `AzFloat` uses at `+0`).  The specification is `qBetaFloatFloatRatPrecRoundFuel_zivSpec`. -/
def qBetaFloatFloatRatPrecRoundFuel (fuel : Nat) (q a : AzBigExpFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (a.isZero || b.num == 0) = true then (nan, .eq)
  else qBetaFloatFloatRatLimPrecRoundFuel fuel q a b p mode

/-- `qBetaFloatFloatRatLimPrecRound` with `NaN` when `a` or `b` is `0`
(`qBetaFloatFloatRatPrecRoundFuel` at the same fuel); the specification is
`qBetaFloatFloatRatPrecRound_eq_or`. -/
def qBetaFloatFloatRatPrecRound (q a : AzBigExpFloat) (b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaFloatFloatRatPrecRoundFuel (qGammaFuel (lt a zero || !b.sign) p) q a b p mode

/-- `B_q(a, b)` for a float `q`, a float `a` and a rational `b`, rounded to nearest at
precision `p`. -/
def qBetaFloatFloatRat (q a : AzBigExpFloat) (b : AzRat) (p : Nat) : AzBigExpFloat :=
  (qBetaFloatFloatRatPrecRound q a b p .Nearest).1

/-- **`B_q(a, b)` for a float `q` and rationals `a`, `b`**, with the fuel of the Ziv loop
explicit.  The specification is `qBetaFloatRatRatLimPrecRoundFuel_zivSpec`. -/
def qBetaFloatRatRatLimPrecRoundFuel (fuel : Nat) (q : AzBigExpFloat) (a b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if q.isFinite && lt zero q then
    if le q one && le one q then betaRatLimPrecRoundFuel fuel a b p mode
    else qBetaRatArgs (qBaseFloat q) fuel a b p mode
  else (nan, .eq)

/-- `B_q(a, b)` for a float `q` and rationals `a`, `b`, rounded to precision `p` with
`mode`. -/
def qBetaFloatRatRatLimPrecRound (q : AzBigExpFloat) (a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaFloatRatRatLimPrecRoundFuel (qGammaFuel (!a.sign || !b.sign) p) q a b p mode

/-- `qBetaFloatRatRatPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits
`±∞` differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`qBetaFloatRatRatLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the value
`AzFloat` uses at `+0`).  The specification is `qBetaFloatRatRatPrecRoundFuel_zivSpec`. -/
def qBetaFloatRatRatPrecRoundFuel (fuel : Nat) (q : AzBigExpFloat) (a b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (a.num == 0 || b.num == 0) = true then (nan, .eq)
  else qBetaFloatRatRatLimPrecRoundFuel fuel q a b p mode

/-- `qBetaFloatRatRatLimPrecRound` with `NaN` when `a` or `b` is `0`
(`qBetaFloatRatRatPrecRoundFuel` at the same fuel); the specification is
`qBetaFloatRatRatPrecRound_eq_or`. -/
def qBetaFloatRatRatPrecRound (q : AzBigExpFloat) (a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaFloatRatRatPrecRoundFuel (qGammaFuel (!a.sign || !b.sign) p) q a b p mode

/-- `B_q(a, b)` for a float `q` and rationals `a`, `b`, rounded to nearest at precision
`p`. -/
def qBetaFloatRatRat (q : AzBigExpFloat) (a b : AzRat) (p : Nat) : AzBigExpFloat :=
  (qBetaFloatRatRatPrecRound q a b p .Nearest).1

/-! ### A rational base -/

/-- **`B_q(a, b)` for a rational `q` and floats `a`, `b`**, with the fuel of the Ziv loop
explicit.  The specification is `qBetaRatFloatFloatLimPrecRoundFuel_zivSpec`. -/
def qBetaRatFloatFloatLimPrecRoundFuel (fuel : Nat) (q : AzRat) (a b : AzBigExpFloat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if q.sign = true ∧ q.num ≠ 0 then
    if q.num = q.den then betaLimPrecRoundFuel fuel a b p mode
    else qBetaFloatArgs (qBaseRat q) fuel a b p mode
  else (nan, .eq)

/-- `B_q(a, b)` for a rational `q` and floats `a`, `b`, rounded to precision `p` with
`mode`. -/
def qBetaRatFloatFloatLimPrecRound (q : AzRat) (a b : AzBigExpFloat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  qBetaRatFloatFloatLimPrecRoundFuel (qGammaFuel (lt a zero || lt b zero) p) q a b p mode

/-- `qBetaRatFloatFloatPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits
`±∞` differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`qBetaRatFloatFloatLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the
value `AzFloat` uses at `+0`).  The specification is `qBetaRatFloatFloatPrecRoundFuel_zivSpec`. -/
def qBetaRatFloatFloatPrecRoundFuel (fuel : Nat) (q : AzRat) (a b : AzBigExpFloat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (a.isZero || b.isZero) = true then (nan, .eq)
  else qBetaRatFloatFloatLimPrecRoundFuel fuel q a b p mode

/-- `qBetaRatFloatFloatLimPrecRound` with `NaN` when `a` or `b` is `0`
(`qBetaRatFloatFloatPrecRoundFuel` at the same fuel); the specification is
`qBetaRatFloatFloatPrecRound_eq_or`. -/
def qBetaRatFloatFloatPrecRound (q : AzRat) (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaRatFloatFloatPrecRoundFuel (qGammaFuel (lt a zero || lt b zero) p) q a b p mode

/-- `B_q(a, b)` for a rational `q` and floats `a`, `b`, rounded to nearest at precision
`p`. -/
def qBetaRatFloatFloat (q : AzRat) (a b : AzBigExpFloat) (p : Nat) : AzBigExpFloat :=
  (qBetaRatFloatFloatPrecRound q a b p .Nearest).1

/-- **`B_q(a, b)` for a rational `q`, a float `a` and a rational `b`**, with the fuel of the
Ziv loop explicit.  The specification is `qBetaRatFloatRatLimPrecRoundFuel_zivSpec`. -/
def qBetaRatFloatRatLimPrecRoundFuel (fuel : Nat) (q : AzRat) (a : AzBigExpFloat) (b : AzRat)
    (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if q.sign = true ∧ q.num ≠ 0 then
    if q.num = q.den then betaFloatRatLimPrecRoundFuel fuel a b p mode
    else qBetaMixedArgs (qBaseRat q) fuel a b p mode
  else (nan, .eq)

/-- `B_q(a, b)` for a rational `q`, a float `a` and a rational `b`, rounded to precision `p`
with `mode`. -/
def qBetaRatFloatRatLimPrecRound (q : AzRat) (a : AzBigExpFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  qBetaRatFloatRatLimPrecRoundFuel (qGammaFuel (lt a zero || !b.sign) p) q a b p mode

/-- `qBetaRatFloatRatPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits
`±∞` differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`qBetaRatFloatRatLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the value
`AzFloat` uses at `+0`).  The specification is `qBetaRatFloatRatPrecRoundFuel_zivSpec`. -/
def qBetaRatFloatRatPrecRoundFuel (fuel : Nat) (q : AzRat) (a : AzBigExpFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (a.isZero || b.num == 0) = true then (nan, .eq)
  else qBetaRatFloatRatLimPrecRoundFuel fuel q a b p mode

/-- `qBetaRatFloatRatLimPrecRound` with `NaN` when `a` or `b` is `0`
(`qBetaRatFloatRatPrecRoundFuel` at the same fuel); the specification is
`qBetaRatFloatRatPrecRound_eq_or`. -/
def qBetaRatFloatRatPrecRound (q : AzRat) (a : AzBigExpFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  qBetaRatFloatRatPrecRoundFuel (qGammaFuel (lt a zero || !b.sign) p) q a b p mode

/-- `B_q(a, b)` for a rational `q`, a float `a` and a rational `b`, rounded to nearest at
precision `p`. -/
def qBetaRatFloatRat (q : AzRat) (a : AzBigExpFloat) (b : AzRat) (p : Nat) : AzBigExpFloat :=
  (qBetaRatFloatRatPrecRound q a b p .Nearest).1

/-- **`B_q(a, b)` for rationals `q`, `a`, `b`**, with the fuel of the Ziv loop explicit.  The
specification is `qBetaRatLimPrecRoundFuel_zivSpec`. -/
def qBetaRatLimPrecRoundFuel (fuel : Nat) (q a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if q.sign = true ∧ q.num ≠ 0 then
    if q.num = q.den then betaRatLimPrecRoundFuel fuel a b p mode
    else qBetaRatArgs (qBaseRat q) fuel a b p mode
  else (nan, .eq)

/-- `B_q(a, b)` for rationals `q`, `a`, `b`, rounded to precision `p` with `mode`. -/
def qBetaRatLimPrecRound (q a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  qBetaRatLimPrecRoundFuel (qGammaFuel (!a.sign || !b.sign) p) q a b p mode

/-- `qBetaRatPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits `±∞`
differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`qBetaRatLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the value
`AzFloat` uses at `+0`).  The specification is `qBetaRatPrecRoundFuel_zivSpec`. -/
def qBetaRatPrecRoundFuel (fuel : Nat) (q a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if (a.num == 0 || b.num == 0) = true then (nan, .eq)
  else qBetaRatLimPrecRoundFuel fuel q a b p mode

/-- `qBetaRatLimPrecRound` with `NaN` when `a` or `b` is `0` (`qBetaRatPrecRoundFuel` at the same
fuel); the specification is `qBetaRatPrecRound_eq_or`. -/
def qBetaRatPrecRound (q a b : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  qBetaRatPrecRoundFuel (qGammaFuel (!a.sign || !b.sign) p) q a b p mode

/-- `B_q(a, b)` for rationals `q`, `a`, `b`, rounded to nearest at precision `p`. -/
def qBetaRat (q a b : AzRat) (p : Nat) : AzBigExpFloat := (qBetaRatPrecRound q a b p .Nearest).1

end Azurite.AzBigExpFloat
