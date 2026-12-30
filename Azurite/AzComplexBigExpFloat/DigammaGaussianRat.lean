/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Digamma
public import Azurite.AzComplexBigExpFloat.LnGammaGaussianRat
public import Azurite.AzBigExpFloat.DigammaRat
public import Azurite.AzBigExpFloat.PolygammaRatBracket
public import Azurite.AzBigExpFloat.Conversion

@[expose] public section

/-!
# The complex digamma function of a Gaussian rational

`digammaGaussianRatPrecRound w pRe pIm mRe mIm` is `ψ(w)` for a Gaussian rational `w`, with the real part rounded to `(pRe, mRe)` and
the imaginary part to `(pIm, mIm)`, each once.  The argument is not rounded first.

**Method.**  As for `Γ` (`GammaGaussianRat.lean`): off the real axis the imaginary part is taken positive by conjugation, and each part
is rounded by Ziv's loop on the enclosure `cpsiBoxE` of `DigammaBracket.lean` at the roundings of the rational parts; for
`Re w < 1/2` the distance `d` to the integer of the reflection formula is exact, from the floor of the real part.

**The real axis.**  The real part is the real function `ψ` of a rational number (`AzBigExpFloat.digammaRatPrecRound`) and the
imaginary part is `0`; `NaN + NaN i` at the poles `0, −1, −2, …`.

**Fuel.**  As for floats the loops have fuel, and a part whose fuel runs out is `NaN`.  The brackets next to the real axis (`cpsiNearRat?`) and next to
the pole at `0` (`cpsiTinyRat?`) are those of the floats (`DigammaNear.lean`), with exact rational ends at `0`.
-/

namespace Azurite.AzBigExpFloat

/-- **The enclosure of `ψ(n/d + ib)`** for an integer `n`, a natural number `d ≠ 0` and a rational `b > 0`, at the working precision
`w`; `none` if a test fails. -/
def cpsiBoxRat (n : AzInt) (d : AzNat) (b : AzRat) (w : ℕ) : Option CEncl :=
  let a := AzRat.ofAzInts n d.toAzInt
  let V := cgamRatPrec a b w
  if halfQ ≤ a then cpsiBoxE V w false (ratEncl a V) (ratEncl b V) false (ptEncl zero) (ptEncl zero)
  else
    let t := n.ediv d.toAzInt
    let f := a - t.toAzRat
    let up := decide (halfQ < f)
    let D := if up then 1 - f else f
    cpsiBoxE V w true (ratEncl (1 - a) V) (ratEncl b V) up (ratEncl D V) (ratEncl (halfQ - D) V)

/-! ### Next to the real axis -/

/-- A lower bound for the distances from `n/d` to the poles of `ψ`: `n/d` itself if it is at least `1/2`, else its distance to the
nearest integer. -/
def cpsiNearRatD (n : AzInt) (d : AzNat) : AzRat :=
  let a := AzRat.ofAzInts n d.toAzInt
  if halfQ ≤ a then a
  else
    let f := a - (n.ediv d.toAzInt).toAzRat
    if halfQ < f then 1 - f else f

/-- The enclosure of a part of `ψ(a + ib)` next to the real axis, from those of `ψ′(a)` and `ψ(a)` and the distance `D`; `none` if
one of them fails. -/
def cpsiNearRatE (im : Bool) (a b D : AzRat) (W : ℕ) : Option Encl :=
  match polygammaRatEncl 1 a (decide (0 < a)) W with
  | none => none
  | some P =>
    if im then
      some ((enclMulAny W (enclMulAny W (lnGammaRatEncl b W) P) (Encl.sub W (ptEncl one)
          (enclMulAny W (Encl.divPos W (lnGammaRatEncl b W) (lnGammaRatEncl D W))
            (Encl.divPos W (lnGammaRatEncl b W) (lnGammaRatEncl D W))))).1,
        (enclMulAny W (lnGammaRatEncl b W) P).2)
    else
      match digammaRatEncl a (gammaRatExp a) (decide (0 < a)) W with
      | none => none
      | some G =>
        some ((Encl.sub W G (enclMulAny W (enclMulAny W (lnGammaRatEncl b W)
            (Encl.divPos W (lnGammaRatEncl b W) (lnGammaRatEncl D W))) P)).1,
          (Encl.add W G (enclMulAny W (enclMulAny W (lnGammaRatEncl b W)
            (Encl.divPos W (lnGammaRatEncl b W) (lnGammaRatEncl D W))) P)).2)

/-- **The bracket of a part of `ψ(n/d + ib)` next to the real axis**, used for `b 2^(w/2+4) ≤ D`. -/
def cpsiNearRat? (im : Bool) (n : AzInt) (d : AzNat) (b : AzRat) (w : ℕ) : Option (Roundable × Roundable) :=
  let D := cpsiNearRatD n d
  if decide (0 < D) && decide (b <<< (w / 2 + 4) ≤ D) && lt zero (lnGammaRatEncl D (w + 64)).1 then
    (cpsiNearRatE im (AzRat.ofAzInts n d.toAzInt) b D (w + 64)).map fun E => listApprox [] (fun _ => E) w
  else none

/-! ### Next to the pole at `0` -/

/-- `2^(−17)`. -/
def tinyQ : AzRat := AzRat.ofAzInts (AzInt.ofInt 1) (AzInt.ofInt 131072)

/-- **The bracket of a part of `ψ(a + ib)` next to the pole at `0`**, for `|a|, b < 2^(−17)`: the exact rational ends
`−a/|z|² − γ ∓ 5 (|a| + b)` (at the ends of an enclosure of `γ`) and `b/|z|² + b/2`, `b/|z|² + 2b`. -/
def cpsiTinyRat? (im : Bool) (a b : AzRat) (w : ℕ) : Option (Roundable × Roundable) :=
  if a.abs < tinyQ ∧ b < tinyQ then
    let N := a * a + b * b
    if im then some (fun P M => ofAzRatRound (b / N + b * halfQ) P M, fun P M => ofAzRatRound (b / N + (b + b)) P M)
    else
      match (eulerGammaBracket w).1.toAzRat?, (eulerGammaBracket w).2.toAzRat? with
      | some l, some h =>
        let t := ((5 : ℕ) : AzRat) * (a.abs + b)
        some (fun P M => ofAzRatRound (-a / N - h - t) P M, fun P M => ofAzRatRound (-a / N - l + t) P M)
      | _, _ => none
  else none

/-! ### Next to a pole `−n`, and a large real part -/

/-- **The bracket of a part of `ψ(n/d + ib)` next to a pole `−m`**, for `u = n/d + m` and `b` below `2^(−17)` in absolute value: the
exact rational ends `−u/|t|² + ψ(m + 1) ∓ 8 (|u| + b)` (at the ends of an enclosure of the real `ψ(m + 1)`) and `b/|t|² + b/2`,
`b/|t|² + 5b`. -/
def cpsiPoleRat? (im : Bool) (n : AzInt) (d : AzNat) (b : AzRat) (w : ℕ) : Option (Roundable × Roundable) :=
  let a := AzRat.ofAzInts n d.toAzInt
  let k := if halfQ < a - (n.ediv d.toAzInt).toAzRat then n.ediv d.toAzInt + 1 else n.ediv d.toAzInt
  let u := a - k.toAzRat
  if a < halfQ ∧ u.abs < tinyQ ∧ b < tinyQ then
    if im then
      some (fun P M => ofAzRatRound (b / (u * u + b * b) + b * halfQ) P M,
        fun P M => ofAzRatRound (b / (u * u + b * b) + ((5 : ℕ) : AzRat) * b) P M)
    else
      match digammaRatEncl (1 - k.toAzRat) (gammaRatExp (1 - k.toAzRat)) true (w + 64) with
      | some G =>
        match G.1.toAzRat?, G.2.toAzRat? with
        | some l, some h =>
          some (fun P M => ofAzRatRound (-u / (u * u + b * b) + (l - ((8 : ℕ) : AzRat) * (u.abs + b))) P M,
            fun P M => ofAzRatRound (-u / (u * u + b * b) + (h + ((8 : ℕ) : AzRat) * (u.abs + b))) P M)
        | _, _ => none
      | none => none
  else none

/-- **The bracket of `Im ψ(a + ib)` for `a ≥ 4` and `5b² ≤ a`**: the exact rational ends `b/a + b/(8a²)` and
`b/a + b/(2a²) + b/(5a³)`. -/
def cpsiLargeImRat? (im : Bool) (a b : AzRat) : Option (Roundable × Roundable) :=
  if im = true ∧ ((4 : ℕ) : AzRat) ≤ a ∧ ((5 : ℕ) : AzRat) * (b * b) ≤ a then
    some (fun P M => ofAzRatRound (b / a + b / (((8 : ℕ) : AzRat) * (a * a))) P M,
      fun P M => ofAzRatRound (b / a + b / (((2 : ℕ) : AzRat) * (a * a)) + b / (((5 : ℕ) : AzRat) * (a * a * a))) P M)
  else none

/-- The bracket of a part of `ψ(n/d + ib)`, `b > 0`, for Ziv's loop: the first that decides the rounding among the one next to the
pole at `0`, the one next to a pole `−m`, the one of the imaginary part for a large real part, the one next to the real axis and
that of the enclosure `cpsiBoxRat`. -/
def cpsiRatApprox (im : Bool) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => cpsiTinyRat? im (AzRat.ofAzInts n d.toAzInt) b w, fun _ => cpsiPoleRat? im n d b w,
    fun _ => cpsiLargeImRat? im (AzRat.ofAzInts n d.toAzInt) b, fun _ => cpsiNearRat? im n d b w,
    fun _ => (cpsiBoxRat n d b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `ψ(n/d + ib)` for a rational `b > 0`**: Ziv's loop on `cpsiRatApprox`. -/
def digammaRatUpper (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoop (cpsiRatApprox im n d b p mode) p mode fuel (p + zivGuardBits)

/-- **A part of `ψ(w)`** for a Gaussian rational `w`, with the fuel of its loop. -/
def digammaGaussianRatPart (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if w.im.num = 0 then
    if w.re.num = 0 ∨ (w.re.den = 1 ∧ w.re.sign = false) then (.nan, .eq)
    else if im then (.zero, .eq) else AzBigExpFloat.digammaRatPrecRoundFuel fuel w.re p mode
  else if w.im.sign then digammaRatUpper im fuel w.num.re w.den w.im p mode
  else if im then negRounded (digammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
  else digammaRatUpper false fuel w.num.re w.den (-w.im) p mode

/-- `ψ(w)` for a Gaussian rational `w`, with the fuel of the loops of the two parts explicit. -/
def digammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (digammaGaussianRatPart false fuel.1 w pRe mRe) (digammaGaussianRatPart true fuel.2 w pIm mIm)

/-- **`ψ(w)`** for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a
zero precision, or in a part whose fuel runs out). -/
def digammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  digammaGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) w pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
