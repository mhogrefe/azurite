/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
module

public import Azurite.AzComplexBigExpFloat.PowFloatRat

@[expose] public section

/-!
# `z ^ w` for a complex float `z` and a Gaussian rational `w`

`powGaussianRatPrecRound z w` is the principal value `e^(w ln z)`, each part rounded once, independently; `w` is not rounded
first.  For a finite `z ≠ 0` the parts are computed by `floatPowRatPart`.  The other values follow the rule of `Pow.lean`:
the kinds of the two sums are those for the numerators of the parts of `w`, which have the same signs (`numFloat`), and the
direction of an infinite `z` is exact: the angle is a rational multiple of `π` (`floatRatDirPart`), so
`(−∞ + ∞i) ^ (2/3)` has the real part `0`.

`Equiv/PowFloatGaussianRat.lean` proves the results correctly rounded.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- The complex float whose parts are the numerators of the parts of `w`: they have the same signs. -/
def numFloat (w : AzGaussianRat) : AzComplexBigExpFloat := ⟨.ofAzInt w.num.re, .ofAzInt w.num.im⟩

theorem parts_ne_zero {z : AzComplexBigExpFloat} (h : toComplex z ≠ 0) : fval z.re ≠ 0 ∨ fval z.im ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact h (Complex.ext hc.1 hc.2)

/-- A float with the sign of `cos (u θ)`, or of `sin (u θ)` for `sn`, where `θ` is the argument of an infinite or zero `z`
and `u` is the real part of `w`. -/
def floatRatDirPart (zn sn : Bool) (z : AzComplexBigExpFloat) (w : AzGaussianRat) : AzBigExpFloat :=
  let r := (floatPowRatPart sn (powDirBase zn z).1.re (powDirBase zn z).1.im
    ((isFinite_iff _).mp (powDirBase_spec zn z).1).1 ((isFinite_iff _).mp (powDirBase_spec zn z).1).2
    (parts_ne_zero (powDirBase_spec zn z).2.1) (AzGaussianRat.ofParts w.re 0) 2 .Nearest).1
  if (powDirBase zn z).2 && sn then -r else r

theorem finite_parts_ne_zero {z : AzComplexBigExpFloat} (h : z.isFinite = true ∧ z.isZero = false) :
    fval z.re ≠ 0 ∨ fval z.im ≠ 0 :=
  parts_ne_zero fun h0 => by
    rw [(toComplex_eq_zero h.1).mp h0] at h
    exact Bool.false_ne_true h.2.symm

/-- A part of `z ^ w` for a complex float `z` and a Gaussian rational `w`, by the rule. -/
def powGaussianRatPart (zn sn : Bool) (z : AzComplexBigExpFloat) (w : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if decide (w = 0) || isOne z then (if sn then (.zero, .eq) else AzBigExpFloat.setPrecRound .one p mode)
  else if h : z.isFinite = true ∧ z.isZero = false then
    floatPowRatPart sn z.re z.im ((isFinite_iff z).mp h.1).1 ((isFinite_iff z).mp h.1).2 (finite_parts_ne_zero h) w p mode
  else (powSpecialOf sn (fun _ => floatRatDirPart zn sn z w) (powKinds zn z (numFloat w)), .eq)

/-- `z ^ w` by the rule, with the argument `π` for a zero if `zn`. -/
def powGaussianRatRulePrecRound (zn : Bool) (z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (powGaussianRatPart zn false z w pRe mRe) (powGaussianRatPart zn true z w pIm mIm)

/-- `z ^ w` for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for
a zero precision, and for `0 ^ w` with `Re w < 0`). -/
def powGaussianRatPrecRound (z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  if z.isZero && decide (AzInt.compare w.num.re 0 = .lt) then (nan, .eq, .eq)
  else powGaussianRatRulePrecRound false z w pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
