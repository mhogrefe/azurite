/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowRatFloat
public import Azurite.AzComplexBigExpFloat.Pow

@[expose] public section

/-!
# `z ^ w` for a Gaussian rational `z` and a complex float `w`

`gaussianRatPowPrecRound z w` is the principal value `e^(w ln z)`, each part rounded once, independently; `z` is not rounded
first.  For `z ≠ 0` and a finite `w` the parts are computed by `ratPowFloatPart`.  The other values follow the rule of
`Pow.lean`, with the kinds of `ln |z|` and `arg z` read off from `z`; `0 ^ w` is that of `powPrecRound`.

`Equiv/GaussianRatPow.lean` proves the results correctly rounded.  The cost grows with the size of the exponent of a large
part of `w`.
-/

namespace Azurite.AzComplexBigExpFloat

/-- The kind of `ln |z|` for `z ≠ 0`. -/
def ratLnCls (z : AzGaussianRat) : Cls :=
  if z.absSquared = 1 then .zero else .fin (decide (1 < z.absSquared))

/-- The kind of `arg z` for `z ≠ 0`. -/
def ratArgCls (z : AzGaussianRat) : Cls :=
  if isPosReal z then .zero else .fin (decide (0 ≤ z.num.im.toInt))

/-- The kinds of `uL − vθ` and `uθ + vL`. -/
def ratPowKinds (z : AzGaussianRat) (w : AzComplexBigExpFloat) : SumCls × SumCls :=
  let L := ratLnCls z
  let θ := ratArgCls z
  let u := cls w.re
  let v := cls w.im
  ((u.mul L).add (v.mul θ).neg, (u.mul θ).add (v.mul L))

theorem finiteOrZero_isFinite (x : AzBigExpFloat) : (finiteOrZero x).isFinite = true := by
  unfold finiteOrZero
  split_ifs with h
  · exact h
  · rfl

/-- A part of `z ^ w` for `z ≠ 0`. -/
def ratPowPart (sn : Bool) (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (w : AzComplexBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hw : w.re.isFinite = true ∧ w.im.isFinite = true then ratPowFloatPart sn z h0 w.re w.im hw.1 hw.2 p mode
  else if z = 1 then (if sn then (.zero, .eq) else AzBigExpFloat.setPrecRound .one p mode)
  else (powSpecialOf sn (fun _ => (ratPowFloatPart sn z h0 (finiteOrZero w.re) (finiteOrZero w.im)
    (finiteOrZero_isFinite _) (finiteOrZero_isFinite _) 2 .Nearest).1) (ratPowKinds z w), .eq)

/-- `z ^ w` for a Gaussian rational `z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for
a zero precision). -/
def gaussianRatPowPrecRound (z : AzGaussianRat) (w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if h0 : z = 0 then powPrecRound ⟨.zero, .zero⟩ w pRe pIm mRe mIm
    else
      have h0' : z.toComplex ≠ 0 := (toComplex_eq_zero_iff z).not.mpr h0
      pair (ratPowPart false z h0' w pRe mRe) (ratPowPart true z h0' w pIm mIm)

end Azurite.AzComplexBigExpFloat
