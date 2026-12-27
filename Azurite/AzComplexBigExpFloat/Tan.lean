/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.TanhParts
public import Azurite.AzComplexBigExpFloat.Exp
public import Azurite.AzBigExpFloat.Tan
public import Azurite.AzBigExpFloat.Tanh

@[expose] public section

/-!
# `tan z` and `tanh z`

For `z = a + ib` and `D = sinh² a + cos² b`,

  `tanh z = sinh a cosh a / D + i sin b cos b / D`,  `tan (a + ib) = y + ix` where `x + iy = tanh (b + ia)`.

`tanhPrecRound z pRe pIm mRe mIm` and `tanPrecRound z pRe pIm mRe mIm` round the two parts independently, each once, with the
comparisons with the exact values.  The parts are `tanhRe` and `tanhIm`: a real function if `a = 0` or `b = 0`, and
`tanhPartRound` (`TanhParts.lean`) for other finite numbers.  `cos b ≠ 0` for a float `b`, so there are no poles.

Special values of `tanh` (Malachite's, without the signs of zeros); those of `tan` follow.

| `a` | `b` | `tanh (a + ib)` |
|---|---|---|
| `0` | infinite or `NaN` | `0 + NaN i` |
| `±∞` | anything | `±1 + 0i`, exact |
| `NaN` | `0` | `NaN + 0i` |
| finite, not `0` | infinite or `NaN` | `NaN + NaN i` |
| `NaN` | not `0` | `NaN + NaN i` |

`Equiv/Tan.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- The real part of `tanh (a + ib)`, rounded. -/
def tanhRe (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if a.isZero || b.isZero || a.isInfinite then AzBigExpFloat.tanhPrecRound a p mode
  else if h : a.isNormal = true ∧ b.isNormal = true then tanhPartRound false a b h.1 h.2 p mode
  else (.nan, .eq)

/-- The imaginary part of `tanh (a + ib)`, rounded. -/
def tanhIm (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if b.isZero || a.isInfinite then (.zero, .eq)
  else if a.isZero then AzBigExpFloat.tanPrecRound b p mode
  else if h : a.isNormal = true ∧ b.isNormal = true then tanhPartRound true a b h.1 h.2 p mode
  else (.nan, .eq)

/-- `tanh z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def tanhPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (tanhRe z.re z.im pRe mRe) (tanhIm z.re z.im pIm mIm)

/-- `tan z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def tanPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (tanhIm z.im z.re pRe mRe) (tanhRe z.im z.re pIm mIm)

end Azurite.AzComplexBigExpFloat
