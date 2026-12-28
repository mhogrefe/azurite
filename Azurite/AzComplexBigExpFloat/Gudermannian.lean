/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GudermannianParts
public import Azurite.AzBigExpFloat.CosRat

@[expose] public section

/-!
# The complex Gudermannian function and its inverse

`gdPrecRound z` is `gd z = 2 arctan (tanh (z/2))` and `gdInvPrecRound z` is `gd⁻¹ z = 2 arctanh (tan (z/2))`, with the principal values of
`arctan` and `arctanh`, as in `InvTrig.lean` and `InvHyp.lean`; `gdGaussianRatPrecRound` and `gdInvGaussianRatPrecRound` are the same for a
Gaussian rational, which is not rounded first.  The parts are rounded independently, each once and without fuel.  For `z = x + yi`

`gd z = arg (cos y + i sinh x) + i artanh (sin y/cosh x)`, `gd⁻¹ z = artanh (sin x/cosh y) + i arg (cos x + i sinh y)`,

so `gd` extends the real function, and `gd⁻¹` the real one on `(−π/2, π/2)`.  `gd` has the period `2πi` and `gd⁻¹` the period `2π`, and
`gd⁻¹ (gd z) = z` for `|Im z| < π/2`.

**Branch cuts.**  Zeros have no signs here.

* `gd` has the cuts `iy` with `cos y < 0`, which go with the right side: `gd (2i) = π + i artanh (sin 2)`.
* `gd⁻¹` has as cuts the real numbers `x` with `cos x < 0`, which go with the upper side: `gd⁻¹ 2 = artanh (sin 2) + πi`.  (The real function
  is `NaN` there.)

The branch points `±πi/2 + 2πik` and `±π/2 + 2πk` are no floats.

**Special values**, "any" includes `NaN`:

| `z` | `gd z` | | `z` | `gd⁻¹ z` |
|---|---|---|---|---|
| `±∞`, any | `±π/2 + 0i` | | any, `±∞` | `0 ± (π/2) i` |
| `NaN`, `0` | `NaN + 0i` | | `0`, `NaN` | `0 + NaN i` |
| finite, `±∞` or `NaN` | `NaN + NaN i` | | `±∞` or `NaN`, finite | `NaN + NaN i` |

and `NaN + NaN i` for any other `z` with a `NaN` part.

**Huge numbers.**  The imaginary part of `gd (x + yi)` is about `2 sin y e^(−|x|)`, so for a number like `x = 2^(10^22)` its exponent does not fit
into the memory.  The real part, about `±π/2`, is no problem.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### Floats -/

/-- Is `cos y < 0`, for a finite `y`? -/
def cosNeg (y : AzBigExpFloat) : Bool := y.isNormal && (AzBigExpFloat.cosPrecRound y 2 .Nearest).1.isNegative

/-- The enclosures of `cos y`. -/
def gdCos (y : AzBigExpFloat) : ℕ → Encl := if y.isZero then fun _ => ptEncl AzBigExpFloat.one else sinCosEncl false y

theorem gdCos_eCv {y : AzBigExpFloat} (hy : y.isFinite = true) : ECv (gdCos y) (Real.cos (fval y)) := by
  unfold gdCos
  split_ifs with h
  · rw [fval_isZero h, fval_zero', Real.cos_zero]; exact ECv.exact toVal_one'
  · have := sinCosEncl_eCv false (isNormal_of_finite hy (by simpa using h))
    simpa only [Bool.false_eq_true, ↓reduceIte] using this

theorem gdArgData_float {x y : AzBigExpFloat} (hx : x.isNormal = true) (hy : y.isFinite = true) :
    ∃ q r : ℚ, GdArgData (hypEncl true x.abs) (gdCos y) x.abs (some (x.abs, y)) q r ∧ |fval x| = q ∧ fval y = r := by
  obtain ⟨hxf, -⟩ := (isNormal_iff_isFinite_ne_zero x).mp hx
  obtain ⟨q, hq⟩ := exists_rat_fval hxf
  obtain ⟨r, hr⟩ := exists_rat_fval hy
  have hx0 := fval_normal_ne_zero hx
  have ha := toVal_abs_of_isFinite hxf
  have haf := isFinite_of_toVal_coe ha
  have e : |fval x| = ((|q| : ℚ) : ℝ) := by rw [hq, Rat.cast_abs]
  have hfa := fval_of_toVal_coe ha
  refine ⟨|q|, r, ⟨abs_pos.mpr (by rintro rfl; exact hx0 (by rw [hq, Rat.cast_zero])), ?_, ?_, ⟨_, ha, by rw [e]⟩, ?_⟩, e, hr⟩
  · have := hypEncl_eCv true haf
    rw [hfa, e] at this
    simpa only [↓reduceIte] using this
  · rw [← hr]; exact gdCos_eCv hy
  · intro s hs
    obtain rfl := Option.some.inj hs
    refine ⟨isNormal_of_finite haf ?_, hy, hfa.trans e, hr⟩
    by_contra hz
    rw [Bool.not_eq_false] at hz
    have h0 : fval x.abs = 0 := (congrArg fval (fval_isZero hz)).trans fval_zero'
    exact hx0 (abs_eq_zero.mp (hfa.symm.trans h0))

theorem gdLogData_float {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isNormal = true) :
    ∃ q r : ℚ, GdLogData (hypEncl false x) (sinEncl y) (some (x, y)) q r ∧ fval x = q ∧ fval y = r := by
  obtain ⟨q, hq⟩ := exists_rat_fval hx
  obtain ⟨r, hr⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero y).mp hy).1
  refine ⟨q, r, ⟨by rintro rfl; exact fval_normal_ne_zero hy (by rw [hr, Rat.cast_zero]), ?_, ?_, ?_⟩, hq, hr⟩
  · have := hypEncl_eCv false hx
    rw [hq] at this
    simpa only [Bool.false_eq_true, ↓reduceIte] using this
  · rw [← hr]; exact sinEncl_eCv hy
  · intro s hs
    obtain rfl := Option.some.inj hs
    exact ⟨hx, hy, hq, hr⟩

/-- `arg (cos y + i sinh x)`, the real part of `gd (x + yi)`. -/
def gdArgPart (x y : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if x.isInfinite then signedRound (!x.isNegative) piDiv2PrecRound p mode
  else if h : x.isNormal = true ∧ y.isFinite = true then
    signedBy x.isNegative (gdArgRound (hypEncl true x.abs) (gdCos y) x.abs (some (x.abs, y))
      (let ⟨q, r, h, _⟩ := gdArgData_float h.1 h.2; ⟨q, r, h⟩) p) mode
  else if x.isZero && y.isFinite then if cosNeg y then piPrecRound p mode else (.zero, .eq)
  else (.nan, .eq)

/-- `artanh (sin y/cosh x)`, the imaginary part of `gd (x + yi)`. -/
def gdLogPart (x y : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if y.isZero || x.isInfinite then (.zero, .eq)
  else if h : x.isFinite = true ∧ y.isNormal = true then
    gdLogRound (hypEncl false x) (sinEncl y) (some (x, y)) (let ⟨q, r, h, _⟩ := gdLogData_float h.1 h.2; ⟨q, r, h⟩) p mode
  else (.nan, .eq)

/-- **`gd z`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def gdPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (gdArgPart z.re z.im pRe mRe) (gdLogPart z.re z.im pIm mIm)

/-- **`gd⁻¹ z`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def gdInvPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (gdLogPart z.im z.re pRe mRe) (gdArgPart z.im z.re pIm mIm)

/-! ### Gaussian rationals -/

/-- The enclosures of `sinh x` (`sh`) or `cosh x`; those for floats if `x` is a float. -/
def gdRatHyp (sh : Bool) (x : AzRat) : ℕ → Encl := if isDyadic x then hypEncl sh (dyadicFloat x) else hypRatEncl sh x

/-- The enclosures of `sin y`. -/
def gdRatSin (y : AzRat) : ℕ → Encl := if isDyadic y then sinEncl (dyadicFloat y) else sinRatEncl y

/-- The enclosures of `cos y`. -/
def gdRatCos (y : AzRat) : ℕ → Encl := if isDyadic y then gdCos (dyadicFloat y) else cosRatBracket y

/-- `x` and `y` as floats, if they are. -/
def gdRatFloats (x y : AzRat) : Option (AzBigExpFloat × AzBigExpFloat) :=
  if isDyadic x && isDyadic y then some (dyadicFloat x, dyadicFloat y) else none

theorem isFinite_dyadicFloat {x : AzRat} (h : isDyadic x = true) : (dyadicFloat x).isFinite = true := isFinite_of_toVal_coe (dyadicFloat_spec h)

theorem gdRatHyp_eCv (sh : Bool) (x : AzRat) :
    ECv (gdRatHyp sh x) (if sh then Real.sinh (AzRat.toRat x : ℝ) else Real.cosh (AzRat.toRat x : ℝ)) := by
  unfold gdRatHyp
  by_cases h : isDyadic x = true
  · rw [ite_eq_left h, ← fval_dyadicFloat h]; exact hypEncl_eCv sh (isFinite_dyadicFloat h)
  · rw [ite_eq_right h]; exact hypRatEncl_eCv sh x

theorem gdRatSin_eCv {y : AzRat} (h0 : y.num ≠ 0) : ECv (gdRatSin y) (Real.sin (AzRat.toRat y : ℝ)) := by
  unfold gdRatSin
  split_ifs with h
  · rw [← fval_dyadicFloat h]; exact sinEncl_eCv (isNormal_dyadicFloat h h0)
  · exact sinRatEncl_eCv h0

theorem gdRatCos_eCv (y : AzRat) : ECv (gdRatCos y) (Real.cos (AzRat.toRat y : ℝ)) := by
  unfold gdRatCos
  split_ifs with h
  · rw [← fval_dyadicFloat h]; exact gdCos_eCv (isFinite_dyadicFloat h)
  · exact cosRatEncl_eCv y

theorem gdArgData_rat {x : AzRat} (y : AzRat) (hx : x.num ≠ 0) :
    GdArgData (gdRatHyp true x.abs) (gdRatCos y) (ofAzRatRound x.abs 64 .Floor).1 (gdRatFloats x.abs y) |AzRat.toRat x| (AzRat.toRat y) := by
  have e := AzRat.toRat_abs x
  have h0 : AzRat.toRat x ≠ 0 := toRat_ne_zero hx
  refine ⟨abs_pos.mpr h0, ?_, gdRatCos_eCv y, ?_, ?_⟩
  · have := gdRatHyp_eCv true x.abs
    rw [e] at this
    simpa only [↓reduceIte] using this
  · obtain ⟨l, hl, h1, -⟩ := roundVal_floor_abs 64 ((AzRat.toRat x.abs : ℚ) : ℝ)
    rw [← ofAzRatRound_eq_roundVal] at hl
    exact ⟨l, hl, by rwa [e] at h1⟩
  · intro s hs
    unfold gdRatFloats at hs
    split_ifs at hs with hd
    obtain rfl := Option.some.inj hs
    rw [Bool.and_eq_true] at hd
    have hn : x.abs.num ≠ 0 := fun h => by
      have := toRat_num_zero h
      rw [e] at this
      exact h0 (abs_eq_zero.mp (by exact_mod_cast this))
    exact ⟨isNormal_dyadicFloat hd.1 hn, isFinite_dyadicFloat hd.2, by rw [fval_dyadicFloat hd.1, e], fval_dyadicFloat hd.2⟩

theorem gdLogData_rat (x : AzRat) {y : AzRat} (hy : y.num ≠ 0) :
    GdLogData (gdRatHyp false x) (gdRatSin y) (gdRatFloats x y) (AzRat.toRat x) (AzRat.toRat y) := by
  refine ⟨toRat_ne_zero hy, ?_, gdRatSin_eCv hy, ?_⟩
  · have := gdRatHyp_eCv false x
    simpa only [Bool.false_eq_true, ↓reduceIte] using this
  · intro s hs
    unfold gdRatFloats at hs
    split_ifs at hs with hd
    obtain rfl := Option.some.inj hs
    rw [Bool.and_eq_true] at hd
    exact ⟨isFinite_dyadicFloat hd.1, isNormal_dyadicFloat hd.2 hy, fval_dyadicFloat hd.1, fval_dyadicFloat hd.2⟩

/-- `arg (cos y + i sinh x)` for rational `x` and `y`. -/
def gdArgRatPart (x y : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hx : x.num = 0 then if (AzBigExpFloat.cosRatPrecRound y 2 .Nearest).1.isNegative then piPrecRound p mode else (.zero, .eq)
  else signedBy (!x.sign) (gdArgRound (gdRatHyp true x.abs) (gdRatCos y) (ofAzRatRound x.abs 64 .Floor).1 (gdRatFloats x.abs y)
    ⟨_, _, gdArgData_rat y hx⟩ p) mode

/-- `artanh (sin y/cosh x)` for rational `x` and `y`. -/
def gdLogRatPart (x y : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hy : y.num = 0 then (.zero, .eq)
  else gdLogRound (gdRatHyp false x) (gdRatSin y) (gdRatFloats x y) ⟨_, _, gdLogData_rat x hy⟩ p mode

/-- **`gd w`** for a Gaussian rational, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision). -/
def gdGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (gdArgRatPart w.re w.im pRe mRe) (gdLogRatPart w.re w.im pIm mIm)

/-- **`gd⁻¹ w`** for a Gaussian rational, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision). -/
def gdInvGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (gdLogRatPart w.im w.re pRe mRe) (gdArgRatPart w.im w.re pIm mIm)

end Azurite.AzComplexBigExpFloat
