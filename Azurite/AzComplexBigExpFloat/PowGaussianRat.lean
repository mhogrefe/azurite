/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowRatPart
public import Azurite.AzComplexBigExpFloat.Pow

@[expose] public section

/-!
# `z ^ w` for Gaussian rationals `z` and `w`

`gaussianRatPowGaussianRatPrecRound z w` is the principal value `e^(w ln z)`, each part rounded once, independently.  For
`z ≠ 0` the parts are computed by `powRatPart`.  For `z = 0` only the signs of the parts of `w` matter, and the result is that of
`powPrecRound`: `0 ^ 0 = 1`, `0 ^ w = 0` for `Re w > 0`, and otherwise both parts are `NaN`.

`Equiv/PowGaussianRat.lean` proves the results correctly rounded.
-/

namespace Azurite.AzComplexBigExpFloat

/-- The signs of the parts of `w`, as a Gaussian integer. -/
def signParts (w : AzGaussianRat) : AzGaussianInt :=
  let s (a : AzInt) : AzInt := if a.abs = 0 then 0 else if a.sign then 1 else -1
  ⟨s w.num.re, s w.num.im⟩

/-- `z ^ w` for Gaussian rationals, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a
zero precision). -/
def gaussianRatPowGaussianRatPrecRound (z w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if h0 : z = 0 then gaussianIntPowGaussianIntPrecRound 0 (signParts w) pRe pIm mRe mIm
    else
      have h0' : z.toComplex ≠ 0 := (toComplex_eq_zero_iff z).not.mpr h0
      pair (powRatPart false z w h0' pRe mRe) (powRatPart true z w h0' pIm mIm)

end Azurite.AzComplexBigExpFloat
