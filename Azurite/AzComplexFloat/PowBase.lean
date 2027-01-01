/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Exp
public import Azurite.AzComplexFloat.GaussianRatPow
public import Azurite.AzComplexFloat.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.PowBase

@[expose] public section

/-!
# `u^z` and `u^z − 1` for a natural base `u`, on `AzComplexFloat`

The functions of `AzComplexBigExpFloat/PowBase.lean`, each part rounded once and fitted into the exponent range: `powBasePrecRound u z`, `pow2PrecRound z` and
`pow10PrecRound z`; the same with `M1` for `u^z − 1`; and with `GaussianRat` for a Gaussian rational `z`.  For a real part beyond `±2^41` the part is first
computed there, which usually decides the overflow or underflow (`fitExp`), so that no power with a huge exponent is computed.

**Signs of zeros and special values** of `u^z`, for `z = a + bi`: those of the power `u ^ z` of `GaussianRatPow.lean`.  For `u ≥ 2`:

| `z` | `u^z` | `u^z − 1` |
|---|---|---|
| `a ± 0i`, `a` finite | `u^a ± 0i` | `(u^a − 1) ± 0i`; `±0` for `a = ±0` |
| `−∞ + bi`, `b` finite | `0`, with the signs of `cos (b ln u)` and `sin (b ln u)` | `−1`, with the same imaginary part |
| `−∞ + bi`, `b` infinite or `NaN` | `0 + 0i` | `−1 + 0i` |
| `+∞ ± 0i` | `+∞ ± 0i` | `+∞ ± 0i` |
| `+∞ + bi`, `b` finite, not zero | infinite, with the signs of `cos (b ln u)` and `sin (b ln u)` | the same |
| `+∞ + bi`, `b` infinite or `NaN` | `+∞ + NaN i` | `+∞ + NaN i` |
| `NaN ± 0i` | `NaN ± 0i` | `NaN ± 0i` |
| any other `z` | `NaN + NaN i` | `NaN + NaN i` |

`1^z = 1 + 0i` and `1^z − 1 = 0 + 0i` for every `z`.  The powers of `0` are those of the Gaussian integer `0`, which
counts as `+0`: `0^(−1) = +∞` and `0^(−1) − 1 = +∞`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (baseRat baseRat_ne_zero powM1Round powM1Float powM1Float_valid powM1Rat powM1Rat_valid powBaseM1Re
  powBaseM1RatRe exactM1)
open AzBigExpFloat (isNormal_iff_isFinite_ne_zero)

/-! ### `u^z` -/

/-- **`u^z`**, each part rounded once (`NaN` for a zero precision). -/
def powBasePrecRound (u : UInt64) (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if hz : 2 ≤ u.toNat ∧ z.re.big.isFinite = true ∧ z.im.big.isNormal = true then
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    have hb := ((isNormal_iff_isFinite_ne_zero _).mp hz.2.2).1
    pair (fitExp true (fun a ha => ratPowFloatPart false (baseRat u) (baseRat_ne_zero hz.1) a z.im.big ha hb pRe mRe) z.re.big hz.2.1 pRe mRe)
      (fitExp true (fun a ha => ratPowFloatPart true (baseRat u) (baseRat_ne_zero hz.1) a z.im.big ha hb pIm mIm) z.re.big hz.2.1 pIm mIm)
  else if hz : 2 ≤ u.toNat ∧ z.re.big.isFinite = true ∧ z.im.big.isZero = true then
    pair (fitExp true (fun a _ => AzBigExpFloat.powBasePrecRound u a pRe mRe) z.re.big hz.2.1 pRe mRe) (.zero z.im.signBit, .eq)
  else gaussianRatPowPrecRound (baseRat u) z pRe pIm mRe mIm

/-- **`u^w`** for a Gaussian rational `w`. -/
def powBaseGaussianRatPrecRound (u : UInt64) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if hu : 2 ≤ u.toNat then
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if w.im.num = 0 then pair (fitExpRat true (fun a => AzBigExpFloat.powBaseRatPrecRound u a pRe mRe) w.re pRe mRe) (.posZero, .eq)
    else pair (fitExpRat true (fun a => powRatPart false (baseRat u) (.ofParts a w.im) (baseRat_ne_zero hu) pRe mRe) w.re pRe mRe)
      (fitExpRat true (fun a => powRatPart true (baseRat u) (.ofParts a w.im) (baseRat_ne_zero hu) pIm mIm) w.re pIm mIm)
  else gaussianRatPowGaussianRatPrecRound (baseRat u) w pRe pIm mRe mIm

/-! ### `u^z − 1` -/

/-- **`u^z − 1`**, each part rounded once (`NaN` for a zero precision). -/
def powBaseM1PrecRound (u : UInt64) (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if hz : 2 ≤ u.toNat ∧ z.re.big.isFinite = true ∧ z.im.big.isNormal = true then
      have hb := ((isNormal_iff_isFinite_ne_zero _).mp hz.2.2).1
      pair (fitExp false (fun a ha => powM1Round (powM1Float u hz.1 a z.im.big ha hb) ⟨_, _, powM1Float_valid hz.1 ha hz.2.2⟩ pRe mRe) z.re.big hz.2.1 pRe mRe)
        (fitExp true (fun a ha => ratPowFloatPart true (baseRat u) (baseRat_ne_zero hz.1) a z.im.big ha hb pIm mIm) z.re.big hz.2.1 pIm mIm)
    else if hz : 2 ≤ u.toNat ∧ z.re.big.isFinite = true ∧ z.im.big.isZero = true then
      pair (if z.re.big.isZero then (.zero z.re.signBit, .eq)
        else fitExp false (fun a _ => AzBigExpFloat.powBaseM1LimPrecRound u a pRe mRe) z.re.big hz.2.1 pRe mRe) (.zero z.im.signBit, .eq)
    else
      let r := gaussianRatPowPrecRound (baseRat u) z 2 pIm .Nearest mIm
      pair (AzFloat.fitRange (if u.toNat = 0 then exactM1 r.1.re.big pRe mRe else powBaseM1Re u z.toBig pRe mRe) pRe mRe true) (r.1.im, r.2.2)

/-- **`u^w − 1`** for a Gaussian rational `w`. -/
def powBaseM1GaussianRatPrecRound (u : UInt64) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if hu : 2 ≤ u.toNat then
      if hb : w.im.num = 0 then pair (fitExpRat false (fun a => AzBigExpFloat.powBaseM1RatLimPrecRound u a pRe mRe) w.re pRe mRe) (.posZero, .eq)
      else pair (fitExpRat false (fun a => powM1Round (powM1Rat u hu a w.im) ⟨_, _, powM1Rat_valid hu hb⟩ pRe mRe) w.re pRe mRe)
        (fitExpRat true (fun a => powRatPart true (baseRat u) (.ofParts a w.im) (baseRat_ne_zero hu) pIm mIm) w.re pIm mIm)
    else
      let r := gaussianRatPowGaussianRatPrecRound (baseRat u) w 2 pIm .Nearest mIm
      pair (AzFloat.fitRange (if u.toNat = 0 then exactM1 r.1.re.big pRe mRe else powBaseM1RatRe u w pRe mRe) pRe mRe true) (r.1.im, r.2.2)

/-! ### The bases `2` and `10` -/

/-- `2^z`, each part rounded once. -/
def pow2PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBasePrecRound 2 z pRe pIm mRe mIm

/-- `10^z`, each part rounded once. -/
def pow10PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBasePrecRound 10 z pRe pIm mRe mIm

/-- `2^z − 1`, each part rounded once. -/
def pow2M1PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseM1PrecRound 2 z pRe pIm mRe mIm

/-- `10^z − 1`, each part rounded once. -/
def pow10M1PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseM1PrecRound 10 z pRe pIm mRe mIm

/-- `2^w` for a Gaussian rational `w`. -/
def pow2GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseGaussianRatPrecRound 2 w pRe pIm mRe mIm

/-- `10^w` for a Gaussian rational `w`. -/
def pow10GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseGaussianRatPrecRound 10 w pRe pIm mRe mIm

/-- `2^w − 1` for a Gaussian rational `w`. -/
def pow2M1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  powBaseM1GaussianRatPrecRound 2 w pRe pIm mRe mIm

/-- `10^w − 1` for a Gaussian rational `w`. -/
def pow10M1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  powBaseM1GaussianRatPrecRound 10 w pRe pIm mRe mIm

end Azurite.AzComplexFloat
