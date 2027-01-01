/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Sqrt
public import Azurite.AzComplexBigExpFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzBigExpFloat.Equiv.SqrtParts
public import Azurite.AzBigExpFloat.Equiv.Atan2
public import Azurite.AzBigExpFloat.Equiv.SqrtRat
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

/-!
# Correct rounding of the square root

* `csqrt_eq`: the formula for the parts gives the principal square root `c ^ (1/2)`.
* `sqrtPrecRound_eq_liftC`: for **all** operands the function is the lift of `CSpec.sqrt`.
* `sqrtPrecRound_eq_roundC`: for a finite `z` the result is `z ^ (1/2)` with the two parts correctly
  rounded, independently, in every pair of precisions and modes.
* `sqrtGaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- The principal square root of `x + iy`, by its parts. -/
noncomputable def csqrt (x y : ℝ) : ℂ :=
  if y = 0 then (if x < 0 then ⟨0, √(-x)⟩ else ⟨√x, 0⟩)
  else ⟨if x < 0 then sqrtPart false x y else sqrtPart true x y,
    (if y < 0 then -1 else 1) * (if x < 0 then sqrtPart true x y else sqrtPart false x y)⟩

theorem csqrt_sq (x y : ℝ) : csqrt x y ^ 2 = ⟨x, y⟩ := by
  unfold csqrt
  split_ifs with h1 h2 h2 h3 h3
  · apply Complex.ext <;> simp [pow_two, h1, Real.mul_self_sqrt (by linarith : 0 ≤ -x)]
  · apply Complex.ext <;> simp [pow_two, h1, Real.mul_self_sqrt (not_lt.mp h2)]
  all_goals
    have p := sqrtPart_sq true (x := x) h1
    have m := sqrtPart_sq false (x := x) h1
    have q := sqrtPart_mul (x := x) h1
    simp only [↓reduceIte, Bool.false_eq_true] at p m
  · rw [abs_of_neg h2] at p m
    rw [abs_of_neg h3] at q
    apply Complex.ext <;> simp only [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
  · rw [abs_of_neg h2] at p m
    rw [abs_of_nonneg (not_lt.mp h3)] at q
    apply Complex.ext <;> simp only [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
  · rw [abs_of_nonneg (not_lt.mp h2)] at p m
    rw [abs_of_neg h3] at q
    apply Complex.ext <;> simp only [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
  · rw [abs_of_nonneg (not_lt.mp h2)] at p m
    rw [abs_of_nonneg (not_lt.mp h3)] at q
    apply Complex.ext <;> simp only [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- The argument of the root lies in `(−π/2, π/2]`. -/
theorem arg_csqrt (x y : ℝ) :
    -(Real.pi / ((2 : ℕ) : ℝ)) < (csqrt x y).arg ∧ (csqrt x y).arg ≤ Real.pi / ((2 : ℕ) : ℝ) := by
  have key : (0 < (csqrt x y).re ∨ csqrt x y = 0) ∨ ((csqrt x y).re = 0 ∧ 0 < (csqrt x y).im) := by
    unfold csqrt
    split_ifs with h1 h2 h2
    · exact Or.inr ⟨rfl, Real.sqrt_pos.mpr (by linarith)⟩
    · rcases (not_lt.mp h2).eq_or_lt with h | h
      · exact Or.inl (Or.inr (Complex.ext (by simp [← h]) rfl))
      · exact Or.inl (Or.inl (Real.sqrt_pos.mpr h))
    all_goals exact Or.inl (Or.inl (sqrtPart_pos _ h1))
  have hpi := Real.pi_pos
  rw [Nat.cast_ofNat]
  rcases key with h | ⟨h1, h2⟩
  · have := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr h)
    exact ⟨by linarith [this.1], this.2.le⟩
  · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨h1, h2⟩]
    exact ⟨by linarith, le_rfl⟩

/-- The parts are those of the principal square root. -/
theorem csqrt_eq (x y : ℝ) : csqrt x y = (⟨x, y⟩ : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹ := by
  obtain ⟨h1, h2⟩ := arg_csqrt x y
  rw [← csqrt_sq x y]
  exact (Complex.pow_cpow_nat_inv h1 h2).symm

/-- `√(d² c) = d √c` for `d > 0`. -/
theorem sqrt_sq_mul {d : ℝ} (hd : 0 < d) (c : ℂ) :
    (((d ^ 2 : ℝ) : ℂ) * c) ^ ((2 : ℕ) : ℂ)⁻¹ = (d : ℂ) * c ^ ((2 : ℕ) : ℂ)⁻¹ := by
  obtain ⟨h1, h2⟩ := arg_csqrt c.re c.im
  have h3 := csqrt_sq c.re c.im
  have h4 := csqrt_eq c.re c.im
  rw [show (⟨c.re, c.im⟩ : ℂ) = c from rfl] at h3 h4
  rw [← h4]
  have h5 : ((d ^ 2 : ℝ) : ℂ) * c = ((d : ℂ) * csqrt c.re c.im) ^ 2 := by
    rw [mul_pow, h3]; push_cast; ring
  rw [h5]
  refine Complex.pow_cpow_nat_inv ?_ ?_ <;> rw [Complex.arg_ofReal_mul hd _] <;> assumption

namespace CSpec

open Classical in
/-- `√v`. -/
noncomputable def sqrt (v : CVal) : CVal :=
  if v.2 = some ⊤ ∨ v.2 = some ⊥ then (some ⊤, v.2)
  else if v.1 = some ⊤ then (some ⊤, if v.2 = none then none else some 0)
  else if v.1 = some ⊥ then
    (if v.2 = none then (none, some ⊤) else (some 0, some (if v.2.getD 0 < 0 then ⊥ else ⊤)))
  else if IsFin v then CVal.ofComplex (val v ^ ((2 : ℕ) : ℂ)⁻¹)
  else (none, none)

end CSpec

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem isNegative_iff {x : AzBigExpFloat} {v : EReal} (hx : x.toVal = some v) :
    x.isNegative = true ↔ v < 0 := by
  cases x with
  | nan => simp at hx
  | infinity s =>
    cases s
    · have : v = ⊥ := (Option.some.inj hx).symm
      subst this; simp [isNegative]
    · have : v = ⊤ := (Option.some.inj hx).symm
      subst this; simp [isNegative]
  | zero =>
    rw [toVal_zero, Option.some.injEq] at hx
    subst hx; simp [isNegative]
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq] at hx
    subst hx
    have h := finiteVal_true_pos e hv
    rw [show (isNegative (finite s e q m hv) = true) = (s = false) by cases s <;> simp [isNegative],
      EReal.coe_neg']
    cases s
    · simp [finiteVal_false, h]
    · simp [h.le]

/-- **`√(a + ib) / d`** for `b ≠ 0`. -/
theorem sqrtDivPrecRound_eq {a b d : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hb0 : fval b ≠ 0) (hd : d.isFinite = true) (hd0 : 0 < fval d) :
    sqrtDivPrecRound a b d pRe pIm mRe mIm = roundC pRe pIm mRe mIm
      ((⟨fval a, fval b⟩ : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹ / ((fval d : ℝ) : ℂ)) := by
  have hna : a.isNegative = true ↔ fval a < 0 := by
    rw [isNegative_iff (toVal_of_isFinite ha), EReal.coe_neg']
  have hnb : b.isNegative = true ↔ fval b < 0 := by
    rw [isNegative_iff (toVal_of_isFinite hb), EReal.coe_neg']
  unfold sqrtDivPrecRound
  rw [sqrtPartPrecRound_eq _ ha hb hb0 hd hd0, signedRound_eq (v := sqrtPart a.isNegative (fval a) (fval b)
    / fval d) (fun p _ mode => by rw [sqrtPartPrecRound_eq _ ha hb hb0 hd hd0]; rfl), ← csqrt_eq, roundC_eq,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  unfold csqrt
  rw [ite_eq_right hb0]
  dsimp only
  cases h1 : a.isNegative <;> cases h2 : b.isNegative <;>
    simp only [h1, h2, Bool.false_eq_true, false_iff, true_iff] at hna hnb <;>
    simp [hna, hnb, neg_div]

variable (z : AzComplexBigExpFloat)

theorem isNaN_iff (x : AzBigExpFloat) : x.isNaN = true ↔ x.toVal = none := by
  cases x with
  | infinity s => cases s <;> simp [AzBigExpFloat.isNaN]
  | _ => simp [AzBigExpFloat.isNaN]

/-- **`√z`** is correctly rounded for a finite `z`. -/
theorem sqrtPrecRound_eq_roundC (hz : z.isFinite = true) : sqrtPrecRound z pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (toComplex z ^ ((2 : ℕ) : ℂ)⁻¹) := by
  obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
  have v1 := toVal_of_isFinite hz1
  have v2 := toVal_of_isFinite hz2
  have hni : ¬ z.im.isInfinite = true := fun h => by
    rcases (isInfinite_iff _).mp h with h | h <;> rw [v2] at h <;> simp at h
  have hnt : ∀ s, z.re ≠ .infinity s := fun s h => by
    rw [h] at hz1; exact absurd hz1 (by simp [AzBigExpFloat.isFinite])
  have e : toComplex z = ⟨fval z.re, fval z.im⟩ := rfl
  unfold sqrtPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right hni, ite_eq_right (hnt _),
    ite_eq_right (hnt _), hz, Bool.not_true, ite_eq_right Bool.false_ne_true]
  by_cases h0 : z.im = .zero
  · have hv0 : fval z.im = 0 := by rw [h0]; rfl
    have hn := isNegative_iff v1
    rw [EReal.coe_neg'] at hn
    rw [ite_eq_left h0, e, ← csqrt_eq, roundC_eq]
    unfold csqrt
    rw [ite_eq_left hv0]
    split_ifs with h1 h2 h2
    · rw [sqrtPrecRound_eq_liftVal, liftVal, toVal_neg_of_coe v1, Option.bind_some,
        Spec.sqrt_coe _ (by linarith), EReal.coe_zero, roundVal_zero]
    · exact absurd (hn.mp h1) h2
    · exact absurd (hn.mpr h2) h1
    · rw [sqrtPrecRound_eq_liftVal, liftVal, v1, Option.bind_some, Spec.sqrt_coe _ (not_lt.mp h2),
        EReal.coe_zero, roundVal_zero]
  · have hb0 : fval z.im ≠ 0 :=
      fval_normal_ne_zero ((isNormal_iff_isFinite_ne_zero _).mpr ⟨hz2, h0⟩)
    have h1 := toVal_one'
    rw [ite_eq_right h0, sqrtDivPrecRound_eq pRe pIm mRe mIm hz1 hz2 hb0 (isFinite_of_toVal_coe h1)
      (by rw [fval_of_toVal_coe h1]; norm_num), fval_of_toVal_coe h1, Complex.ofReal_one, div_one]
    rfl

/-- **`√z`** is the lift of `CSpec.sqrt`, for all operands. -/
theorem sqrtPrecRound_eq_liftC :
    sqrtPrecRound z pRe pIm mRe mIm = liftC CSpec.sqrt z pRe pIm mRe mIm := by
  have h1 : (toCVal z).1 = z.re.toVal := rfl
  have h2 : (toCVal z).2 = z.im.toVal := rfl
  have rt : ∀ (p : ℕ) [NeZero p] (m : RoundingMode), roundVal p m (some ⊤) = (infinity true, .eq) :=
    fun p _ m => roundVal_inf p m true
  have rb : ∀ (p : ℕ) [NeZero p] (m : RoundingMode), roundVal p m (some ⊥) = (infinity false, .eq) :=
    fun p _ m => roundVal_inf p m false
  by_cases hf : z.isFinite = true
  · rw [sqrtPrecRound_eq_roundC _ _ _ _ _ hf, liftC, toCVal_of_isFinite hf, CSpec.sqrt,
      ite_eq_right (by simp [CVal.ofComplex]), ite_eq_right (by simp [CVal.ofComplex]),
      ite_eq_right (by simp [CVal.ofComplex]), ite_eq_left (CSpec.isFin_ofComplex _),
      CSpec.val_ofComplex]
    rfl
  unfold sqrtPrecRound liftC CSpec.sqrt
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h1, h2]
  by_cases c1 : z.im.isInfinite = true
  · have c1' := (isInfinite_iff _).mp c1
    rw [ite_eq_left c1, ite_eq_left c1']
    rcases c1' with h | h
    · rw [(toVal_eq_top_iff _).mp h, toVal_infinity]
      simp only [roundCVal, pair, ↓reduceIte, rt]
    · rw [(toVal_eq_bot_iff _).mp h, toVal_infinity]
      simp only [roundCVal, pair, Bool.false_eq_true, ↓reduceIte, rt, rb]
  rw [ite_eq_right c1, ite_eq_right (fun h => c1 ((isInfinite_iff _).mpr h))]
  by_cases c2 : z.re = .infinity true
  · rw [ite_eq_left c2, ite_eq_left ((toVal_eq_top_iff _).mpr c2)]
    by_cases hn : z.im.isNaN = true
    · rw [ite_eq_left hn, ite_eq_left ((isNaN_iff _).mp hn)]
      simp only [roundCVal, pair, rt, roundVal_none]
    · rw [ite_eq_right hn, ite_eq_right (fun h => hn ((isNaN_iff _).mpr h))]
      simp only [roundCVal, pair, rt, roundVal_zero]
  rw [ite_eq_right c2, ite_eq_right (fun h => c2 ((toVal_eq_top_iff _).mp h))]
  by_cases c3 : z.re = .infinity false
  · rw [ite_eq_left c3, ite_eq_left ((toVal_eq_bot_iff _).mpr c3)]
    by_cases hn : z.im.isNaN = true
    · rw [ite_eq_left hn, ite_eq_left ((isNaN_iff _).mp hn)]
      simp only [roundCVal, pair, rt, roundVal_none]
    · have hnone := fun h => hn ((isNaN_iff _).mpr h)
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hnone
      have hneg := isNegative_iff hv
      rw [ite_eq_right hn, ite_eq_right hnone, hv, Option.getD_some]
      by_cases hlt : v < 0
      · rw [hneg.mpr hlt, ite_eq_left hlt]
        simp only [roundCVal, pair, rb, roundVal_zero, Bool.not_true]
      · rw [Bool.eq_false_iff.mpr (fun h => hlt (hneg.mp h)), ite_eq_right hlt]
        simp only [roundCVal, pair, rt, roundVal_zero, Bool.not_false]
  rw [ite_eq_right c3, ite_eq_right (fun h => c3 ((toVal_eq_bot_iff _).mp h)), Bool.eq_false_iff.mpr hf,
    Bool.not_false, ite_eq_left rfl, ite_eq_right (fun h => hf ((isFin_toCVal z).mp h))]
  rfl

/-! ### Gaussian rationals -/

variable (w : AzGaussianRat)

/-- **`√w`** is correctly rounded for a Gaussian rational `w`. -/
theorem sqrtGaussianRatPrecRound_eq_roundC : sqrtGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (w.toComplex ^ ((2 : ℕ) : ℂ)⁻¹) := by
  have hd := den_pos w
  unfold sqrtGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  have him0 : w.num.im.abs = 0 ↔ w.num.im.toInt = 0 := by
    constructor
    · intro h
      have := AzInt.toNat_abs w.num.im
      rw [h, AzNat.toNat_zero] at this
      omega
    · intro h
      apply AzNat.toNat_injective
      have := AzInt.toNat_abs w.num.im
      rw [AzNat.toNat_zero]
      omega
  by_cases h0 : w.num.im.abs = 0
  · have hi : w.toComplex.im = 0 := by rw [toComplex_im_eq, him0.mp h0]; simp
    have hc : w.toComplex = ⟨((AzRat.toRat w.re : ℚ) : ℝ), 0⟩ := Complex.ext rfl hi
    have hs : w.re.sign = true ↔ 0 ≤ AzRat.toRat w.re := by
      by_cases hq : w.re.num = 0
      · have h1 := (AzRat.toRat_eq_zero_iff w.re).mpr hq
        have h2 : AzRat.toRat w.re = 0 := by exact_mod_cast h1
        rw [h2]
        exact ⟨fun _ => le_rfl, fun _ => w.re.zero_sign hq⟩
      · have h1 := toRat_sign_iff w.re hq
        have h2 : (AzRat.toRat w.re : ℝ) ≠ 0 := fun h => hq ((AzRat.toRat_eq_zero_iff _).mp h)
        rw [h1]
        constructor
        · intro h; exact_mod_cast h.le
        · intro h
          exact lt_of_le_of_ne (by exact_mod_cast h) (Ne.symm h2)
    rw [ite_eq_left h0, hc, ← csqrt_eq, roundC_eq]
    unfold csqrt
    rw [ite_eq_left rfl]
    split_ifs with h1 h2 h2
    · exact absurd (hs.mp h1) (not_le.mpr (by exact_mod_cast h2))
    · rw [sqrtRatPrecRound_eq, Spec.sqrt_coe _ (not_lt.mp h2), EReal.coe_zero, roundVal_zero]
    · rw [sqrtRatPrecRound_eq, AzRat.toRat_neg]
      push_cast
      rw [← EReal.coe_neg, Spec.sqrt_coe _ (by linarith), roundVal_zero]
    · exact absurd (hs.mpr (by exact_mod_cast not_lt.mp h2)) h1
  · have hiv : (w.num.im.toInt : ℝ) ≠ 0 := by exact_mod_cast fun h => h0 (him0.mpr h)
    have hdv := toVal_ofAzNat w.den
    have k : ∀ n : AzInt, fval (ofAzInt (n * w.den.toAzInt)) = (n.toInt : ℝ) * w.den.toNat := fun n => by
      rw [fval_ofAzInt, AzInt.toInt_mul, AzBigExpFloat.toInt_toAzInt]; push_cast; rfl
    rw [ite_eq_right h0]
    dsimp only
    rw [sqrtDivPrecRound_eq pRe pIm mRe mIm (isFinite_ofAzInt _) (isFinite_ofAzInt _)
      (by rw [k]; exact mul_ne_zero hiv hd.ne') (isFinite_of_toVal_coe hdv)
      (by rw [fval_of_toVal_coe hdv]; exact hd), k, k, fval_of_toVal_coe hdv]
    congr 1
    -- `√(d² w) / d = √w`
    set d : ℝ := (w.den.toNat : ℝ) with hdd
    have h2 : (⟨w.num.re.toInt * d, w.num.im.toInt * d⟩ : ℂ) = ((d ^ 2 : ℝ) : ℂ) * w.toComplex := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, toComplex_re_eq, ← hdd]; field_simp
      · rw [Complex.im_ofReal_mul, toComplex_im_eq, ← hdd]; field_simp
    have hdc : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [h2, sqrt_sq_mul hd, mul_div_cancel_left₀ _ hdc]

end

end Azurite.AzComplexBigExpFloat
