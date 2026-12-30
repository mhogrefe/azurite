/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LogBaseParts
public import Azurite.AzComplexBigExpFloat.Ln

@[expose] public section

/-!
# Complex logarithms in a base `β`

`log_β z = ln z/ln β` and `log_β (1 + z)` with the principal logarithm, for a real base `β > 0`, `β ≠ 1`, of the four kinds of the real functions:

| base | `log_β z` | `log_β (1 + z)` |
|---|---|---|
| `2`, `10` | `log2PrecRound z`, `log10PrecRound z` | `log2P1PrecRound z`, `log10P1PrecRound z` |
| `b : UInt64` | `logBasePrecRound z b` | `logBaseP1PrecRound z b` |
| `2^k` | `logBasePow2PrecRound z k` | `logBasePow2P1PrecRound z k` |
| a float `b` | `logBaseFloatPrecRound z b` | `logBaseFloatP1PrecRound z b` |
| a rational `b` | `logBaseRatBasePrecRound z b` | `logBaseRatBaseP1PrecRound z b` |

and `log2GaussianRatPrecRound w`, `log2P1GaussianRatPrecRound w`, … for a Gaussian rational `w`.  The parts are `log_β |z|` and `arg z/ln β`, each rounded
once, independently and without fuel (`LogBaseParts.lean`), all through `logIn` and `logInRat` for a `LogBaseKind`.

**Special values**: those of `ln z` (`Ln.lean`), divided by `ln β`.  So the real part is infinite for an infinite `z` and for `z = 0`, with the sign of
`ln β` or its opposite, and the numbers on the negative axis have the imaginary part `π/ln β`.  For `β = 0` and `β = ∞` a number that is neither `0` nor
infinite has the logarithm `0`, and the real part is `NaN` for the others, as for the real functions.  For `β = 1`, `β < 0` and `β = NaN` the result is
`NaN + NaN i`.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The angles -/

/-- `arg z`, or `arg (1 + z)` for `plus`. -/
def argFn (plus : Bool) (z : AzComplexBigExpFloat) : Roundable := fun p mode =>
  if h : p = 0 then (.nan, .eq)
  else
    haveI : NeZero p := ⟨h⟩
    if plus then argOnePlusPrecRound z p mode else AzBigExpFloat.atan2PrecRound z.im z.re p mode

/-- The angles at infinity are multiples of `π/4`. -/
theorem isAlgebraic_exp_quarter {θ : ℝ} {k : ℤ} (h : θ = k * (Real.pi / 4)) : IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) := by
  refine IsAlgebraic.of_pow (n := 8) (by norm_num) ?_
  have e : Complex.exp (θ * Complex.I) ^ 8 = 1 := by
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by rw [h]; push_cast; ring⟩
  rw [e]; exact isAlgebraic_one

theorem atan2_angle {y x : AzBigExpFloat} {b a : EReal} (hy : y.toVal = some b) (hx : x.toVal = some a) :
    ∃ θ : ℝ, Spec.atan2 b a = some (θ : EReal) ∧ IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) := by
  have rat : ∀ {x : AzBigExpFloat} {a : EReal}, x.toVal = some a → a = ⊤ ∨ a = ⊥ ∨ ∃ q : ℚ, a = ((q : ℝ) : EReal) := fun {x a} hx => by
    induction a with
    | top => exact Or.inl rfl
    | bot => exact Or.inr (Or.inl rfl)
    | coe v =>
      obtain ⟨q, hq⟩ := exists_rat_fval (isFinite_of_toVal_coe hx)
      exact Or.inr (Or.inr ⟨q, by rw [← hq, fval_of_toVal_coe hx]⟩)
  unfold Spec.atan2
  rcases rat hy with rfl | rfl | ⟨r, rfl⟩
  · rcases rat hx with rfl | rfl | ⟨q, rfl⟩
    · exact ⟨Real.pi / 4, by simp, isAlgebraic_exp_quarter (k := 1) (by push_cast; ring)⟩
    · exact ⟨3 * Real.pi / 4, by simp, isAlgebraic_exp_quarter (k := 3) (by push_cast; ring)⟩
    · exact ⟨Real.pi / 2, by simp, isAlgebraic_exp_quarter (k := 2) (by push_cast; ring)⟩
  · rcases rat hx with rfl | rfl | ⟨q, rfl⟩
    · exact ⟨-(Real.pi / 4), by simp, isAlgebraic_exp_quarter (k := -1) (by push_cast; ring)⟩
    · exact ⟨-(3 * Real.pi / 4), by simp, isAlgebraic_exp_quarter (k := -3) (by push_cast; ring)⟩
    · exact ⟨-(Real.pi / 2), by simp, isAlgebraic_exp_quarter (k := -2) (by push_cast; ring)⟩
  · rcases rat hx with rfl | rfl | ⟨q, rfl⟩
    · exact ⟨0, by simp, isAlgebraic_exp_quarter (k := 0) (by push_cast; ring)⟩
    · by_cases h : (r : ℝ) < 0
      · exact ⟨-Real.pi, by simp [h], isAlgebraic_exp_quarter (k := -4) (by push_cast; ring)⟩
      · exact ⟨Real.pi, by simp [h], isAlgebraic_exp_quarter (k := 4) (by push_cast; ring)⟩
    · exact ⟨Complex.arg ⟨q, r⟩, by simp, isAlgebraic_exp_arg_rat q r⟩

/-- The value of `argFn`. -/
noncomputable def argVal (plus : Bool) (v : CVal) : Option EReal := if plus then (CSpec.lnP1 v).2 else (CSpec.ln v).2

theorem argFn_eq (plus : Bool) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    argFn plus z p mode = roundVal p mode (argVal plus (toCVal z)) := by
  unfold argFn argVal
  rw [dite_eq_right (NeZero.ne p)]
  cases plus
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [atan2PrecRound_eq_liftVal₂]; rfl
  · simp only [↓reduceIte]
    exact argOnePlusPrecRound_eq p mode z

theorem argVal_angle (plus : Bool) (z : AzComplexBigExpFloat) :
    (∃ θ : ℝ, argVal plus (toCVal z) = some (θ : EReal) ∧ IsAlgebraic ℚ (Complex.exp (θ * Complex.I))) ∨ argVal plus (toCVal z) = none := by
  have at2 : (∃ θ : ℝ, CSpec.bind₂ Spec.atan2 z.im.toVal z.re.toVal = some (θ : EReal) ∧ IsAlgebraic ℚ (Complex.exp (θ * Complex.I))) ∨
      CSpec.bind₂ Spec.atan2 z.im.toVal z.re.toVal = none := by
    unfold CSpec.bind₂
    cases hy : z.im.toVal with
    | none => exact Or.inr rfl
    | some b =>
      cases hx : z.re.toVal with
      | none => exact Or.inr rfl
      | some a => exact Or.inl (atan2_angle hy hx)
  unfold argVal
  cases plus
  · exact at2
  · simp only [↓reduceIte]
    unfold CSpec.lnP1
    dsimp only
    by_cases hf : z.isFinite = true
    · obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hf
      obtain ⟨q, hq⟩ := exists_rat_fval h1
      obtain ⟨r, hr⟩ := exists_rat_fval h2
      rw [ite_eq_left ((isFin_toCVal z).mpr hf), toCVal_of_isFinite hf, CSpec.val_ofComplex]
      refine Or.inl ⟨_, rfl, ?_⟩
      have e : 1 + toComplex z = ⟨((1 + q : ℚ) : ℝ), (r : ℝ)⟩ := by
        apply Complex.ext
        · rw [Complex.add_re, Complex.one_re, toComplex_re, hq]; push_cast; rfl
        · rw [Complex.add_im, Complex.one_im, toComplex_im, hr, zero_add]
      rw [e]
      exact isAlgebraic_exp_arg_rat _ _
    · rw [ite_eq_right (fun h => hf ((isFin_toCVal z).mp h))]
      exact at2

theorem argData_argFn (plus : Bool) (z : AzComplexBigExpFloat) : ArgData (argFn plus z) := by
  rcases argVal_angle plus z with ⟨θ, h, ha⟩ | h
  · exact Or.inl ⟨θ, fun p _ mode => by rw [argFn_eq, h], ha⟩
  · exact Or.inr fun p _ mode => by rw [argFn_eq, h, roundVal_none]

theorem argData_rat (w : AzGaussianRat) : ArgData (fun p mode => AzBigExpFloat.atan2RatPrecRound w.im w.re p mode) :=
  Or.inl ⟨Complex.arg w.toComplex, fun p _ mode => by
    show AzBigExpFloat.atan2RatPrecRound w.im w.re p mode = _
    rw [atan2RatPrecRound_eq, Spec.atan2_coe_coe]; rfl, isAlgebraic_exp_arg_rat _ _⟩

/-! ### All bases -/

/-- The real part of `log_β z`, or of `log_β (1 + z)` for `plus`. -/
def logInRe (B : LogBaseKind) (plus : Bool) (z : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if B.ok then
    if z.isInfinite then (.infinity (!B.below), .eq)
    else if z.isFinite then logAbsRound B (lnTerms plus z.re z.im) p mode
    else (.nan, .eq)
  else if B.limit && z.isFinite && !(sumPrecRound (lnTerms plus z.re z.im) 2 .Nearest).1.isZero then (.zero, .eq)
  else (.nan, .eq)

/-- The imaginary part of `log_β z`, or of `log_β (1 + z)` for `plus`. -/
def logInIm (B : LogBaseKind) (plus : Bool) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : B.ok = true then logArgRound B h (argFn plus z) (argData_argFn plus z) p mode
  else if B.limit && !z.re.isNaN && !z.im.isNaN then (.zero, .eq)
  else (.nan, .eq)

/-- `log_β z`, or `log_β (1 + z)` for `plus`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision). -/
def logIn (B : LogBaseKind) (plus : Bool) (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (logInRe B plus z pRe mRe) (logInIm B plus z pIm mIm)

/-- `log_β w` for a Gaussian rational `w`; the real part is half the logarithm of the exact rational number `|w|²`. -/
def logInRat (B : LogBaseKind) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if hB : B.ok = true then
      pair (if w.absSquared.num = 0 then (.infinity B.below, .eq) else halfR (B.ofRat w.absSquared pRe mRe)) (logArgRound B hB _ (argData_rat w) pIm mIm)
    else if B.limit then ((if w.absSquared.num = 0 then ⟨.nan, .zero⟩ else ⟨.zero, .zero⟩), .eq, .eq)
    else (nan, .eq, .eq)

/-! ### The functions -/

/-- `log₂` of `z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def log2PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 1) false z pRe pIm mRe mIm

/-- `log₂` of `1 + z`; `1 + z` is not rounded first. -/
def log2P1PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 1) true z pRe pIm mRe mIm

/-- `log₂` of a Gaussian rational `w`. -/
def log2GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logInRat (.pow2 1) w pRe pIm mRe mIm

/-- `log₂` of `1 + w` for a Gaussian rational `w`. -/
def log2P1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  logInRat (.pow2 1) (1 + w) pRe pIm mRe mIm

/-- `log₁₀` of `z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def log10PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat 10) false z pRe pIm mRe mIm

/-- `log₁₀` of `1 + z`; `1 + z` is not rounded first. -/
def log10P1PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat 10) true z pRe pIm mRe mIm

/-- `log₁₀` of a Gaussian rational `w`. -/
def log10GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logInRat (.nat 10) w pRe pIm mRe mIm

/-- `log₁₀` of `1 + w` for a Gaussian rational `w`. -/
def log10P1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  logInRat (.nat 10) (1 + w) pRe pIm mRe mIm

/-- `log_b` for a natural base `b` of `z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def logBasePrecRound (z : AzComplexBigExpFloat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat b) false z pRe pIm mRe mIm

/-- `log_b` for a natural base `b` of `1 + z`; `1 + z` is not rounded first. -/
def logBaseP1PrecRound (z : AzComplexBigExpFloat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat b) true z pRe pIm mRe mIm

/-- `log_b` for a natural base `b` of a Gaussian rational `w`. -/
def logBaseGaussianRatPrecRound (w : AzGaussianRat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logInRat (.nat b) w pRe pIm mRe mIm

/-- `log_b` for a natural base `b` of `1 + w` for a Gaussian rational `w`. -/
def logBaseP1GaussianRatPrecRound (w : AzGaussianRat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  logInRat (.nat b) (1 + w) pRe pIm mRe mIm

/-- `log_{2^k}` of `z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def logBasePow2PrecRound (z : AzComplexBigExpFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 k) false z pRe pIm mRe mIm

/-- `log_{2^k}` of `1 + z`; `1 + z` is not rounded first. -/
def logBasePow2P1PrecRound (z : AzComplexBigExpFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 k) true z pRe pIm mRe mIm

/-- `log_{2^k}` of a Gaussian rational `w`. -/
def logBasePow2GaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logInRat (.pow2 k) w pRe pIm mRe mIm

/-- `log_{2^k}` of `1 + w` for a Gaussian rational `w`. -/
def logBasePow2P1GaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  logInRat (.pow2 k) (1 + w) pRe pIm mRe mIm

/-- `log_b` for a float base `b` of `z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def logBaseFloatPrecRound (z : AzComplexBigExpFloat) (b : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.float b) false z pRe pIm mRe mIm

/-- `log_b` for a float base `b` of `1 + z`; `1 + z` is not rounded first. -/
def logBaseFloatP1PrecRound (z : AzComplexBigExpFloat) (b : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.float b) true z pRe pIm mRe mIm

/-- `log_b` for a float base `b` of a Gaussian rational `w`. -/
def logBaseFloatGaussianRatPrecRound (w : AzGaussianRat) (b : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logInRat (.float b) w pRe pIm mRe mIm

/-- `log_b` for a float base `b` of `1 + w` for a Gaussian rational `w`. -/
def logBaseFloatP1GaussianRatPrecRound (w : AzGaussianRat) (b : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  logInRat (.float b) (1 + w) pRe pIm mRe mIm

/-- `log_b` for a rational base `b` of `z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def logBaseRatBasePrecRound (z : AzComplexBigExpFloat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.rat b) false z pRe pIm mRe mIm

/-- `log_b` for a rational base `b` of `1 + z`; `1 + z` is not rounded first. -/
def logBaseRatBaseP1PrecRound (z : AzComplexBigExpFloat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.rat b) true z pRe pIm mRe mIm

/-- `log_b` for a rational base `b` of a Gaussian rational `w`. -/
def logBaseRatBaseGaussianRatPrecRound (w : AzGaussianRat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logInRat (.rat b) w pRe pIm mRe mIm

/-- `log_b` for a rational base `b` of `1 + w` for a Gaussian rational `w`. -/
def logBaseRatBaseP1GaussianRatPrecRound (w : AzGaussianRat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  logInRat (.rat b) (1 + w) pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
