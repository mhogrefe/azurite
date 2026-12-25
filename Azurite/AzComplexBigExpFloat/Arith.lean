/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Basic
public import Azurite.AzBigExpFloat.MulAddMul
public import Azurite.AzBigExpFloat.Div
public import Azurite.AzBigExpFloat.Sum
public import Azurite.AzBigExpFloat.Shift
public import Azurite.AzBigExpFloat.SinCos

@[expose] public section

/-!
# Rounded arithmetic on `AzComplexBigExpFloat`

Every function rounds the real part to precision `pRe` with the mode `mRe` and the imaginary
part to precision `pIm` with the mode `mIm`, independently, and returns the two comparisons (real
part, imaginary part) with the exact value.  `Equiv/Arith.lean` proves each one equal to the lift
(`liftC`, `liftC₂`) of its specification, for all operands.

* `addPrecRound`, `subPrecRound`, `mulFloatPrecRound`, `divFloatPrecRound`: componentwise.
* `mulPrecRound`: `ac − bd` and `ad + bc`, one rounding each.  Infinities follow Annex G of the C99
  standard, as in Malachite: when the formula makes both parts `NaN` although a factor is an
  infinity, every infinite part of a factor is replaced by `±1`, every finite or `NaN` part of an
  infinite factor and every `NaN` part of the other one by `0`, and the parts of the result are `∞`
  times those of the product of the replacements (`NaN` for `∞ · 0`).
* `sqrPrecRound`: `a² − b²` and `2ab`, with the same treatment of infinities.
* `divPrecRound`: for finite operands and a nonzero divisor, the exact numerators `ac + bd`,
  `bc − ad` and the exact denominator `c² + d²` are formed and each quotient is rounded once.  (The
  exact sums cost a precision that grows with the gap between the exponents of the terms.)  An
  infinity divided by a finite nonzero number is an infinity, and a finite number divided by an
  infinity is `0`.  Division by zero gives `NaN` in both parts, since the zeros have no sign.
* `absSquaredPrecRound`: `a² + b²`, one rounding; `+∞` for an infinity.
* `cisPrecRound`: `cos x + i sin x` for a real float `x`.
-/

namespace Azurite.AzComplexBigExpFloat

/-- The result of a rounded complex operation: the value and the comparisons of its real and
imaginary parts with the exact ones. -/
abbrev Rounded : Type := AzComplexBigExpFloat × Ordering × Ordering

/-- Pair two rounded real results into a rounded complex one. -/
def pair (r i : AzBigExpFloat × Ordering) : Rounded := (⟨r.1, i.1⟩, r.2, i.2)

/-- `z + w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def addPrecRound (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.addPrecRound z.re w.re pRe mRe) (AzBigExpFloat.addPrecRound z.im w.im pIm mIm)

/-- `z − w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def subPrecRound (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.subPrecRound z.re w.re pRe mRe) (AzBigExpFloat.subPrecRound z.im w.im pIm mIm)

/-- `±∞` with the sign of `u − v`, `NaN` when `u = v`: the product of `∞` and `u − v`. -/
def infDiff (u v : AzBigExpFloat) : AzBigExpFloat × Ordering :=
  match AzBigExpFloat.partialCompare u v with
  | some .gt => (.infinity true, .eq)
  | some .lt => (.infinity false, .eq)
  | _ => (.nan, .eq)

/-- The replacement of a part of an infinite number: `±1` for `±∞`, `0` otherwise. -/
def boxInf : AzBigExpFloat → AzBigExpFloat
  | .infinity true => .one
  | .infinity false => -.one
  | _ => .zero

/-- `0` for `NaN`. -/
def nanToZero : AzBigExpFloat → AzBigExpFloat
  | .nan => .zero
  | x => x

/-- The replacement of a complex number in Annex G's treatment of infinities: `±1` and `0` for the
infinite and the other parts of an infinity, and `0` for the `NaN` parts of any other number. -/
def annexG (z : AzComplexBigExpFloat) : AzComplexBigExpFloat :=
  if z.isInfinite then ⟨boxInf z.re, boxInf z.im⟩ else ⟨nanToZero z.re, nanToZero z.im⟩

/-- `∞ · (z · w)`, part by part, for finite `z` and `w`. -/
def infMul (z w : AzComplexBigExpFloat) : Rounded :=
  pair (infDiff (AzBigExpFloat.exactMul z.re w.re) (AzBigExpFloat.exactMul z.im w.im))
    (infDiff (AzBigExpFloat.exactMul z.re w.im) (-AzBigExpFloat.exactMul z.im w.re))

/-- `z · w`: `ac − bd` and `ad + bc`, rounded once to `(pRe, mRe)` and `(pIm, mIm)`; infinities follow
Annex G. -/
def mulPrecRound (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  let r := pair (AzBigExpFloat.mulSubMulPrecRound z.re w.re z.im w.im pRe mRe)
    (AzBigExpFloat.mulAddMulPrecRound z.re w.im z.im w.re pIm mIm)
  if (z.isInfinite || w.isInfinite) && r.1.re.isNaN && r.1.im.isNaN then
    infMul z.annexG w.annexG
  else r

/-- `z²`: `a² − b²` and `2ab`, rounded once to `(pRe, mRe)` and `(pIm, mIm)`; `z · z` for the others. -/
def sqrPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if z.isFinite then
    pair (AzBigExpFloat.mulSubMulPrecRound z.re z.re z.im z.im pRe mRe)
      (AzBigExpFloat.mulPrecRound (z.re <<< AzInt.ofInt 1) z.im pIm mIm)
  else mulPrecRound z z pRe pIm mRe mIm

/-- `z · x` for a real float `x`, the real part rounded to `(pRe, mRe)`, the imaginary
part to `(pIm, mIm)`. -/
def mulFloatPrecRound (z : AzComplexBigExpFloat) (x : AzBigExpFloat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.mulPrecRound z.re x pRe mRe) (AzBigExpFloat.mulPrecRound z.im x pIm mIm)

/-- `z / x` for a real float `x`, the real part rounded to `(pRe, mRe)`, the imaginary
part to `(pIm, mIm)`. -/
def divFloatPrecRound (z : AzComplexBigExpFloat) (x : AzBigExpFloat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.divPrecRound z.re x pRe mRe) (AzBigExpFloat.divPrecRound z.im x pIm mIm)

/-- `|z|² = a² + b²`, rounded once to precision `p` with `mode`; `+∞` for an infinity. -/
def absSquaredPrecRound (z : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if z.isInfinite then (.infinity true, .eq)
  else AzBigExpFloat.mulAddMulPrecRound z.re z.re z.im z.im p mode

/-- `z / w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`; infinities
follow Annex G, and division by zero gives `NaN` in both parts. -/
def divPrecRound (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if w.isZero then (nan, .eq, .eq)
  else if z.isFinite && w.isFinite then
    let den := AzBigExpFloat.exactAdd (AzBigExpFloat.exactMul w.re w.re)
      (AzBigExpFloat.exactMul w.im w.im)
    let nr := AzBigExpFloat.exactAdd (AzBigExpFloat.exactMul z.re w.re)
      (AzBigExpFloat.exactMul z.im w.im)
    let ni := AzBigExpFloat.exactSub (AzBigExpFloat.exactMul z.im w.re)
      (AzBigExpFloat.exactMul z.re w.im)
    pair (AzBigExpFloat.divPrecRound nr den pRe mRe) (AzBigExpFloat.divPrecRound ni den pIm mIm)
  else if z.isInfinite && w.isFinite then infMul z.annexG w.conj
  else if z.isFinite && w.isInfinite then (zero, .eq, .eq)
  else (nan, .eq, .eq)

/-- `e^(ix) = cos x + i sin x` for a real float `x`: the cosine rounded to `(pRe, mRe)`, the
sine to `(pIm, mIm)` (one computation when precisions and modes agree). -/
def cisPrecRound (x : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = pIm ∧ mRe = mIm then
    let sc := AzBigExpFloat.sinCosPrecRound x pRe mRe
    pair sc.2 sc.1
  else pair (AzBigExpFloat.cosPrecRound x pRe mRe) (AzBigExpFloat.sinPrecRound x pIm mIm)

end Azurite.AzComplexBigExpFloat
