/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.WrightOmegaLoop
public import Azurite.AzComplexBigExpFloat.WrightOmegaSolve
public import Azurite.AzComplexBigExpFloat.LambertW
public import Azurite.AzBigExpFloat.WrightOmega

@[expose] public section

/-!
# The complex Wright `ω` function

`wrightOmegaPrecRound z` is `ω(z)` of DLMF §4.13: the solution `w` of `w + ln w = z`, which is `W_k(e^z)` for the branch `k` with
`−π < Im z − 2πk ≤ π`.  `wrightOmegaGaussianRatPrecRound` is the same for a Gaussian rational.  The two parts are rounded independently, each
once, with the comparisons with the exact values.

**Computation.**  `ω(conj z) = conj ω(z)`, `ω` is real on the real axis, where it is the real function, and for `Im z > 0` the parts come from
`WrightOmegaLoop.lean`.  Neither `e^z` nor `ln z` is needed, except for approximations.

`ω` jumps on the lines `Im z = ±π`, for `Re z ≤ −1`.  No float or rational is on them, so no convention is needed.

**Special values** for `z = a + bi`:

| `z` | `ω(z)` |
|---|---|
| `a + 0i` | `ω(a) + 0i`, with `ω(−∞) = 0`, `ω(∞) = ∞`; `NaN + 0i` if `a` is `NaN` |
| `+∞ + bi`, finite `b` | `+∞ + bi` |
| `−∞ + bi`, `−π < b < π` | `0 + 0i` |
| `−∞ + bi`, any other finite `b` | `−∞ + (b ∓ π) i` |
| `+∞ ± ∞i` | `+∞ ± ∞i` |
| `a ± ∞i`, finite `a` or `a = −∞` | `−∞ ± ∞i` |
| `NaN ± ∞i` | `NaN ± ∞i` |
| `+∞ + NaN i` | `+∞ + NaN i` |

and `NaN + NaN i` for any other `z` with a `NaN` part.  These are limits, except for `+∞ ± ∞i`, where the real part of `ω` tends to `∞` only if
`|b|` grows more slowly than `e^a`.

For a very negative `a` and `|b| < π` the value is about `e^z`, whose exponent has as many bits as `a` has integer bits.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### `b − π` -/

theorem subPi_eCv {b d : AzBigExpFloat} {β D : ℝ} (hb : b.toVal = some ((D * β : ℝ) : EReal)) (hd : d.toVal = some (D : EReal))
    (hD : 0 < D) : ECv (linEncl b (-d) d (fun _ => (AzBigExpFloat.one, AzBigExpFloat.one)) piBracket) (β - Real.pi) := by
  have := ECv.lin hb (toVal_neg_of_coe hd) hd hD (ECv.exact toVal_one') piBracket_eCv
  have e : β - Real.pi = (D * β * 1 + -D * Real.pi) / D := by field_simp; ring
  rw [e]; exact this

/-- `b` and `d > 0` have the values `dβ` and `d`, for a rational `β`. -/
def SubPiArgs (b d : AzBigExpFloat) : Prop := ∃ (q : ℚ) (D : ℝ), b.toVal = some ((D * q : ℝ) : EReal) ∧ d.toVal = some (D : EReal) ∧ 0 < D

theorem irrational_sub_pi (q : ℚ) : Irrational ((q : ℝ) - Real.pi) := irrational_pi.ratCast_sub q

/-- The bracket of `b − π` with the exact term `b`, for `d = 1`: for a huge `b` next to a short float, such as a power of two, the other bracket
would need `π` to as many bits as `b` has integer bits. -/
def subPiFar (b d : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) := omImFar b d (piBracket W) W

/-- `b/d − π`. -/
def subPiRound (b d : AzBigExpFloat) (h : SubPiArgs b d) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  altLoop (linEncl b (-d) d (fun _ => (AzBigExpFloat.one, AzBigExpFloat.one)) piBracket) (subPiFar b d) p mode
    (h.elim fun q h => h.elim fun _ h => altLoop_exists (subPi_eCv h.1 h.2.1 h.2.2) (irrational_sub_pi q) _ p mode)

theorem subPiArgs_float {b : AzBigExpFloat} (hb : b.isFinite = true) : SubPiArgs b AzBigExpFloat.one := by
  obtain ⟨q, hq⟩ := exists_rat_fval hb
  exact ⟨q, 1, by rw [one_mul, ← hq]; exact toVal_of_isFinite hb, toVal_one', one_pos⟩

/-- Is `|b| < π`? -/
def belowPi (b : AzBigExpFloat) (hb : b.isFinite = true) : Bool :=
  (subPiRound b.abs AzBigExpFloat.one (subPiArgs_float (isFinite_of_toVal_coe (toVal_abs_of_isFinite hb))) 2 .Nearest).1.isNegative

/-! ### Finite numbers -/

/-- `a`, `b` and `d` belong to a number `A + βi = (a + bi)/d` with rational parts and `β > 0`. -/
def OmInput (a b d : AzBigExpFloat) (q r : ℚ) (D : ℝ) : Prop :=
  0 < D ∧ a.toVal = some ((D * q : ℝ) : EReal) ∧ b.toVal = some ((D * r : ℝ) : EReal) ∧ d.toVal = some (D : EReal) ∧ 0 < r

theorem OmInput.args {a b d : AzBigExpFloat} {q r : ℚ} {D : ℝ} (h : OmInput a b d q r D) :
    OmArgs a b d q r D (DLMF.wrightOmega ⟨q, r⟩) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, lamPt_wrightOmega (by exact_mod_cast h5) (irrational_pi.ne_rat r).symm⟩

/-- A part of `ω((a + bi)/d)` for `b > 0`. -/
def omUpperRound (im : Bool) (a b d : AzBigExpFloat) (h : ∃ q r D, OmInput a b d q r D) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  omPartRound im a b d (omPropose a b d)
    (h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => ⟨_, _, _, _, h.args⟩) p mode

/-- A part of `ω((a + bi)/d)` for `b ≠ 0`, where `b' = |b|`. -/
def omPart (im neg : Bool) (a b' d : AzBigExpFloat) (h : ∃ q r D, OmInput a b' d q r D) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  signedBy (im && neg) (omUpperRound im a b' d h p) mode

theorem omInput_float {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isNormal = true) :
    ∃ q r D, OmInput a b.abs AzBigExpFloat.one q r D := by
  obtain ⟨hbf, -⟩ := (isNormal_iff_isFinite_ne_zero b).mp hb
  obtain ⟨q, hq⟩ := exists_rat_fval ha
  obtain ⟨r, hr⟩ := exists_rat_fval hbf
  refine ⟨q, |r|, 1, one_pos, by rw [one_mul, ← hq]; exact toVal_of_isFinite ha, ?_, toVal_one', ?_⟩
  · rw [one_mul, Rat.cast_abs, ← hr]; exact toVal_abs_of_isFinite hbf
  · rw [abs_pos]
    rintro rfl
    exact fval_normal_ne_zero hb (by rw [hr, Rat.cast_zero])

/-- A part of `ω(a + bi)`. -/
def wrightOmegaPart (im : Bool) (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if b.isZero then if im then (.zero, .eq) else AzBigExpFloat.wrightOmegaPrecRound a p mode
  else if h : a.isFinite = true ∧ b.isNormal = true then
    omPart im b.isNegative a b.abs AzBigExpFloat.one (omInput_float h.1 h.2) p mode
  else if b.isInfinite then
    if im then (.infinity (!b.isNegative), .eq)
    else if a.isNaN then (.nan, .eq) else (.infinity (a.isInfinite && !a.isNegative), .eq)
  else if a.isInfinite && !a.isNegative then if im then AzBigExpFloat.setPrecRound b p mode else (.infinity true, .eq)
  else if hb : a.isInfinite = true ∧ b.isFinite = true then
    if belowPi b hb.2 then (.zero, .eq)
    else if im then
      signedBy b.isNegative (subPiRound b.abs AzBigExpFloat.one
        (subPiArgs_float (isFinite_of_toVal_coe (toVal_abs_of_isFinite hb.2))) p) mode
    else (.infinity false, .eq)
  else (.nan, .eq)

/-- **`ω(z)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def wrightOmegaPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (wrightOmegaPart false z.re z.im pRe mRe) (wrightOmegaPart true z.re z.im pIm mIm)

/-! ### Gaussian rationals -/

theorem omInput_rat {w : AzGaussianRat} (hb : w.im.num ≠ 0) :
    ∃ q r D, OmInput (lamRatArgs w).1 (lamRatArgs w).2.1.abs (lamRatArgs w).2.2 q r D := by
  obtain ⟨D, h⟩ := lamRatArgs_spec w
  have hD := h.h0
  refine ⟨AzRat.toRat w.re, |AzRat.toRat w.im|, D, hD, h.ha, ?_, h.hd, ?_⟩
  · have := toVal_abs_of_isFinite (isFinite_of_toVal_coe h.hb)
    rw [fval_of_toVal_coe h.hb, abs_mul, abs_of_pos hD] at this
    rw [this, Rat.cast_abs]
    rfl
  · exact abs_pos.mpr (toRat_ne_zero hb)

/-- A part of `ω(w)`. -/
def wrightOmegaRatPart (im : Bool) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hb : w.im.num = 0 then if im then (.zero, .eq) else AzBigExpFloat.wrightOmegaRatPrecRound w.re p mode
  else omPart im (!w.im.sign) (lamRatArgs w).1 (lamRatArgs w).2.1.abs (lamRatArgs w).2.2 (omInput_rat hb) p mode

/-- **`ω(w)`** for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision). -/
def wrightOmegaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (wrightOmegaRatPart false w pRe mRe) (wrightOmegaRatPart true w pIm mIm)

end Azurite.AzComplexBigExpFloat
