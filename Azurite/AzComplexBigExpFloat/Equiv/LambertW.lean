/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LambertW
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrig
public import Azurite.AzComplexBigExpFloat.Equiv.Ln

@[expose] public section

/-!
# The complex Lambert `W` function is correctly rounded

`CSpec.lambertW k` extends the branch `W_k` of DLMF §4.13 (`DLMF.lambertW`, for all solutions of `w e^w = z`) to the special values.

* `lambertWPrecRound_eq_liftC`: `lambertWPrecRound z k` is the correct rounding of it, for all `z` and all integers `k`;
* `lambertWPrecRound_eq_roundC`: that of `DLMF.lambertW k z` for a finite `z ≠ 0`;
* `lambertWGaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational `w ≠ 0`.
-/

namespace Azurite

open Complex DLMF
open scoped Real ComplexConjugate

/-- The number `w` of `LamPt` is determined by the other arguments. -/
theorem LamPt.unique {x y b : ℝ} {w w' : ℂ} (h : LamPt x y b w) (h' : LamPt x y b w') : w = w' := by
  have hi : w.im = w'.im := by
    have := (strictAntiOn_omegaG b).injOn h.omegaG_eq.1 h'.omegaG_eq.1 (h.omegaG_eq.2.trans h'.omegaG_eq.2.symm)
    linarith
  exact Complex.ext (by rw [h.re_eq, h'.re_eq, hi]) hi

namespace AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The parts for finite numbers -/

section

variable {a b d : AzBigExpFloat} {x y D : ℝ} {k : AzInt} (im : Bool) (p : ℕ) [NeZero p] (mode : RoundingMode)

theorem lamUpperRound_eq (h : LamArgs a b d x y D) (hz : (⟨x, y⟩ : ℂ) ≠ 0) (hu : LamUpper a b d k) :
    lamUpperRound im a b d k hu p mode = roundVal p mode (some ((lamVal im (lambertW k.toInt ⟨x, y⟩) : ℝ) : EReal)) := by
  -- the arguments are determined by the floats
  obtain ⟨x', y', D', h1, h2, h3, h4⟩ := id hu
  have eD : D = D' := by
    have := h.hd.symm.trans h1.hd
    rwa [Option.some.injEq, EReal.coe_eq_coe_iff] at this
  subst eD
  have ex : x' = x := by
    have := h.ha.symm.trans h1.ha
    rw [Option.some.injEq, EReal.coe_eq_coe_iff] at this
    exact (mul_left_cancel₀ h.h0.ne' this).symm
  have ey : y' = y := by
    have := h.hb.symm.trans h1.hb
    rw [Option.some.injEq, EReal.coe_eq_coe_iff] at this
    exact (mul_left_cancel₀ h.h0.ne' this).symm
  subst ex ey
  have hd : LamData a b d (lamB a b k) x' y' D _ (lambertW k.toInt ⟨x', y'⟩) :=
    ⟨h, lamPt_lambertW hz k.toInt h3 h4, lamB_eCv h hz k⟩
  refine lamPartRound_eq im _ hd (fun W _ q hq => ?_) p mode
  split_ifs at hq with hc
  rw [Bool.and_eq_true, decide_eq_true_iff] at hc
  obtain ⟨v, v1, v2⟩ := (eqIEEE_iff _ _).mp hc.2
  have e1 : D = 1 := by
    rw [h.hd] at v1; rw [toVal_one', ← v1, Option.some.injEq, EReal.coe_eq_coe_iff] at v2; exact v2.symm
  have ec : cval a b = ⟨x', y'⟩ := by
    unfold cval
    rw [fval_of_toVal_coe h.ha, fval_of_toVal_coe h.hb, e1]
    apply Complex.ext <;> simp
  have := lamSeries?_spec im (isFinite_of_toVal_coe h.ha) (isFinite_of_toVal_coe h.hb) (by rw [ec]; exact hz) hq
  rw [ec] at this
  rw [hc.1, AzInt.toInt_zero]
  exact this

theorem arg_conjBranch {above : Bool} (h : LamInput a b d above x y D) :
    arg ⟨x, -y⟩ + 2 * π * (conjBranch a b k).toInt = -(arg ⟨x, y⟩ + 2 * π * k.toInt) := by
  obtain ⟨-, a2, -⟩ := lam_signs h.1.h0 h.1.ha
  obtain ⟨-, -, b3⟩ := lam_signs h.1.h0 h.1.hb
  have hc : (⟨x, -y⟩ : ℂ) = conj ⟨x, y⟩ := rfl
  unfold conjBranch
  by_cases hs : (b.isZero && a.isNegative) = true
  · rw [ite_eq_left hs]
    rw [Bool.and_eq_true, b3, a2] at hs
    have e1 : arg ⟨x, y⟩ = π := arg_eq_pi_iff.mpr ⟨hs.2, hs.1⟩
    have e2 : arg ⟨x, -y⟩ = π := arg_eq_pi_iff.mpr ⟨hs.2, by simp [hs.1]⟩
    rw [e1, e2, AzInt.toInt_sub, AzInt.toInt_neg, AzInt.toInt_one]
    push_cast; ring
  · rw [ite_eq_right hs]
    rw [Bool.and_eq_true, b3, a2] at hs
    have hne : arg ⟨x, y⟩ ≠ π := fun h' => hs ((arg_eq_pi_iff.mp h').symm)
    rw [hc, arg_conj, ite_eq_right hne, AzInt.toInt_neg]
    push_cast; ring

theorem isLamUpper_conj_iff {above : Bool} (h : LamInput a b d above x y D) (k : AzInt) :
    isLamUpper a (-b) above (conjBranch a b k) = true ↔
      if y = 0 ∧ x < 0 then k.toInt < -1 ∨ k.toInt = -1 ∧ x < -Real.exp (-1) else k.toInt < 0 ∨ k.toInt = 0 ∧ y < 0 := by
  obtain ⟨-, a2, -⟩ := lam_signs h.1.h0 h.1.ha
  obtain ⟨-, -, b3⟩ := lam_signs h.1.h0 h.1.hb
  rw [isLamUpper_iff h.neg]
  have hx : x < -Real.exp (-1) → x < 0 := fun h => h.trans (by linarith [Real.exp_pos (-1)])
  unfold conjBranch
  by_cases hs : y = 0 ∧ x < 0
  · rw [ite_eq_left (by rw [Bool.and_eq_true, b3, a2]; exact hs), ite_eq_left hs, AzInt.toInt_sub, AzInt.toInt_neg, AzInt.toInt_one, hs.1]
    simp only [neg_zero, lt_self_iff_false, true_and, false_or]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h'⟩
  · rw [ite_eq_right (by rw [Bool.and_eq_true, b3, a2]; exact hs), ite_eq_right hs, AzInt.toInt_neg]
    constructor
    · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by linarith⟩
      · exact absurd ⟨by linarith, hx h''⟩ hs
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, Or.inl (by linarith)⟩

/-- **The parts of `W_k(z)`** are correctly rounded, if the real values are. -/
theorem lamPart_eq {above : Bool} (h : LamInput a b d above x y D) {real : Unit → AzBigExpFloat × Ordering}
    (h0 : k.toInt = 0 → -Real.exp (-1) ≤ x → real () = roundVal p mode (some ((DLMF.lambertW0 x : ℝ) : EReal)))
    (h1 : k.toInt = -1 → -Real.exp (-1) ≤ x → x < 0 → real () = roundVal p mode (some ((DLMF.lambertWm1 x : ℝ) : EReal))) :
    lamPart im a b d above k ⟨x, y, D, h⟩ real p mode
      = roundVal p mode (some ((lamVal im (lambertW k.toInt ⟨x, y⟩) : ℝ) : EReal)) := by
  unfold lamPart
  by_cases c1 : isLamUpper a b above k = true
  · rw [dite_eq_left c1]; exact lamUpperRound_eq im p mode h.1 h.2.1 _
  rw [dite_eq_right c1]
  by_cases c2 : isLamUpper a (-b) above (conjBranch a b k) = true
  · rw [dite_eq_left c2]
    have hU : LamUpper a (-b) d (conjBranch a b k) := lamUpper_of ⟨x, -y, D, h.neg⟩ c2
    -- the conjugate
    have e : conj (lambertW k.toInt ⟨x, y⟩) = lambertW (conjBranch a b k).toInt ⟨x, -y⟩ := by
      obtain ⟨x', y', D', g1, g2, g3, g4⟩ := hU
      have eD : D = D' := by
        have := h.1.hd.symm.trans g1.hd
        rwa [Option.some.injEq, EReal.coe_eq_coe_iff] at this
      subst eD
      have ex : x' = x := by
        have := h.1.ha.symm.trans g1.ha
        rw [Option.some.injEq, EReal.coe_eq_coe_iff] at this
        exact (mul_left_cancel₀ h.1.h0.ne' this).symm
      have ey : y' = -y := by
        have := h.neg.1.hb.symm.trans g1.hb
        rw [Option.some.injEq, EReal.coe_eq_coe_iff] at this
        exact (mul_left_cancel₀ h.1.h0.ne' this).symm
      subst ex ey
      have p1 := lamPt_lambertW g2 _ g3 g4
      have hβ := arg_conjBranch (k := k) h
      have hn : ‖(⟨x', -y⟩ : ℂ)‖ = ‖(⟨x', y⟩ : ℂ)‖ := by rw [show (⟨x', -y⟩ : ℂ) = conj ⟨x', y⟩ from rfl, norm_conj]
      rw [hβ] at p1 g3 g4
      rw [hn] at g4
      exact (lamPt_conj_lambertW h.2.1 k.toInt (by linarith) (g4.imp (fun g g' => g (by rw [g', neg_neg])) id)).unique p1
    have hR := fun m => lamUpperRound_eq (k := conjBranch a b k) im p m h.neg.1 h.neg.2.1 hU
    rw [signedBy_eq p mode hR, ← e]
    unfold lamVal
    cases im <;> simp
  rw [dite_eq_right c2]
  -- the real values
  rw [isLamUpper_iff h] at c1
  rw [isLamUpper_conj_iff h] at c2
  push Not at c1
  have key : y = 0 ∧ (k.toInt = 0 ∧ -Real.exp (-1) ≤ x ∨ k.toInt = -1 ∧ -Real.exp (-1) ≤ x ∧ x < 0) := by
    split_ifs at c2 with hs
    · push Not at c2
      refine ⟨hs.1, ?_⟩
      rcases (show k.toInt = 0 ∨ k.toInt = -1 by omega) with hk | hk
      · exact Or.inl ⟨hk, (c1.2 hk).2 hs.1⟩
      · exact Or.inr ⟨hk, c2.2 hk, hs.2⟩
    · push Not at c2
      have hk : k.toInt = 0 := by omega
      have hy : y = 0 := le_antisymm (c1.2 hk).1 (c2.2 hk)
      exact ⟨hy, Or.inl ⟨hk, (c1.2 hk).2 hy⟩⟩
  obtain ⟨hy, hk⟩ := key
  have hxy : (⟨x, y⟩ : ℂ) = ((x : ℝ) : ℂ) := Complex.ext rfl (by simp [hy])
  rcases hk with ⟨hk, hx⟩ | ⟨hk, hx, hx0⟩
  · rw [hk, hxy, lambertW_zero_ofReal hx]
    cases im with
    | true =>
      rw [ite_eq_left rfl]; unfold lamVal; rw [ite_eq_left rfl, ofReal_im, EReal.coe_zero, roundVal_zero]
    | false => rw [ite_eq_right Bool.false_ne_true, h0 hk hx]; unfold lamVal; rw [ite_eq_right Bool.false_ne_true, ofReal_re]
  · rw [hk, hxy, lambertW_neg_one_ofReal hx hx0]
    cases im with
    | true =>
      rw [ite_eq_left rfl]; unfold lamVal; rw [ite_eq_left rfl, ofReal_im, EReal.coe_zero, roundVal_zero]
    | false => rw [ite_eq_right Bool.false_ne_true, h1 hk hx hx0]; unfold lamVal; rw [ite_eq_right Bool.false_ne_true, ofReal_re]

end

/-! ### Special values -/

/-- `Jπ/4`, correctly rounded. -/
theorem quarterPiRound_eq (J : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    quarterPiRound J p mode = roundVal p mode (some ((J.toInt * π / 4 : ℝ) : EReal)) := by
  unfold quarterPiRound
  split_ifs with h
  · rw [h, AzInt.toInt_zero, Int.cast_zero, zero_mul, zero_div, EReal.coe_zero, roundVal_zero]
  · exact altLoop_eq (quarterPi_eCv J) (irrational_quarterPi h) (fun _ _ q hq => by simp at hq) p mode

theorem toInt_lamSgn (k : AzInt) : (lamSgn k).toInt = k.toInt.sign := by
  unfold lamSgn
  split_ifs with h1 h2
  · rw [h1, AzInt.toInt_zero]; rfl
  · rw [AzInt.toInt_one, Int.sign_eq_one_of_pos ((azInt_pos_iff k).mp h2)]
  · rw [azInt_pos_iff] at h2
    rw [azInt_eq_zero_iff] at h1
    rw [AzInt.toInt_neg, AzInt.toInt_one, Int.sign_eq_neg_one_of_neg (by omega)]

theorem toVal_of_flags {t : AzBigExpFloat} (h1 : t.isNaN = false) (h2 : t.isInfinite = false) : t.toVal = some ((fval t : ℝ) : EReal) := by
  cases t with
  | nan => exact absurd h1 (by decide)
  | infinity s => exact absurd h2 (by cases s <;> decide)
  | zero => exact toVal_of_isFinite rfl
  | finite s e q m hv => exact toVal_of_isFinite rfl

theorem exists_infinity {t : AzBigExpFloat} (h : t.isInfinite = true) : ∃ s, t = infinity s := by
  cases t with
  | nan => exact absurd h (by decide)
  | infinity s => exact ⟨s, rfl⟩
  | zero => exact absurd h (by decide)
  | finite s e q m hv => exact absurd h Bool.false_ne_true

theorem toVal_of_isNaN {t : AzBigExpFloat} (h : t.isNaN = true) : t.toVal = none := by
  cases t with
  | nan => rfl
  | infinity s => exact absurd h Bool.false_ne_true
  | zero => exact absurd h Bool.false_ne_true
  | finite s e q m hv => exact absurd h Bool.false_ne_true

/-- The argument of an infinite number. -/
theorem atan2_octant {a b : AzBigExpFloat} (hi : a.isInfinite = true ∨ b.isInfinite = true) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ∃ α β : EReal, a.toVal = some α ∧ b.toVal = some β ∧ Spec.atan2 β α = some (((octant a b).toInt * π / 4 : ℝ) : EReal) := by
  have hq : ∀ (t : ℝ) (j : ℤ), t = j * π / 4 → (some ((t : ℝ) : EReal) : Option EReal) = some (((AzInt.ofInt j).toInt * π / 4 : ℝ) : EReal) :=
    fun t j h => by rw [AzInt.toInt_ofInt, h]
  by_cases h2 : b.isInfinite = true
  · obtain ⟨s, rfl⟩ := exists_infinity h2
    by_cases h1 : a.isInfinite = true
    · obtain ⟨t, rfl⟩ := exists_infinity h1
      refine ⟨_, _, toVal_infinity t, toVal_infinity s, ?_⟩
      cases s <;> cases t
      · exact (Spec.atan2_bot_bot).trans (hq _ (-3) (by push_cast; ring))
      · exact (Spec.atan2_bot_top).trans (hq _ (-1) (by push_cast; ring))
      · exact (Spec.atan2_top_bot).trans (hq _ 3 (by push_cast; ring))
      · exact (Spec.atan2_top_top).trans (hq _ 1 (by push_cast; ring))
    · refine ⟨_, _, toVal_of_flags ha (by simpa using h1), toVal_infinity s, ?_⟩
      have e : octant a (infinity s) = AzInt.ofInt (if (infinity s).isNegative then -2 else 2) := by
        unfold octant
        rw [ite_eq_left h2, ite_eq_right h1]
      rw [e]
      cases s
      · exact (Spec.atan2_bot_coe _).trans (hq _ (-2) (by push_cast; ring))
      · exact (Spec.atan2_top_coe _).trans (hq _ 2 (by push_cast; ring))
  · have h1 : a.isInfinite = true := hi.resolve_right h2
    obtain ⟨t, rfl⟩ := exists_infinity h1
    have hbv := toVal_of_flags hb (by simpa using h2)
    refine ⟨_, _, toVal_infinity t, hbv, ?_⟩
    have hs := toVal_sign_of_isNegative hbv
    unfold octant
    rw [ite_eq_right h2]
    cases t
    · rw [ite_eq_left (show (infinity false).isNegative = true from rfl)]
      refine (Spec.atan2_coe_bot _).trans ?_
      by_cases hn : b.isNegative = true
      · rw [ite_eq_left (hs.1 hn), ite_eq_left hn]; exact hq _ (-4) (by push_cast; ring)
      · rw [ite_eq_right (not_lt.mpr (hs.2 (by simpa using hn))), ite_eq_right hn]; exact hq _ 4 (by push_cast; ring)
    · rw [ite_eq_right (show ¬(infinity true).isNegative = true by decide)]
      refine (Spec.atan2_coe_top _).trans ?_
      rw [AzInt.toInt_zero, Int.cast_zero, zero_mul, zero_div]

namespace CSpec

open Classical in
/-- **`W_k` on the special values**: `+∞ + (arg v + 2πk) i` for an infinite `v`, and `−∞ + (2k − sgn k)π i` at `0` for `k ≠ 0`. -/
noncomputable def lambertW (k : ℤ) (v : CVal) : CVal :=
  if IsInf v then (some ⊤, (bind₂ Spec.atan2 v.2 v.1).map fun t => t + ((2 * π * k : ℝ) : EReal))
  else if IsFin v then
    if val v = 0 ∧ k ≠ 0 then (some ⊥, some (((2 * k - k.sign) * π : ℝ) : EReal)) else CVal.ofComplex (DLMF.lambertW k (val v))
  else (none, none)

end CSpec

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem special_im (k : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    quarterPiRound (AzInt.ofInt 8 * k - AzInt.ofInt 4 * lamSgn k) p mode
      = roundVal p mode (some (((2 * k.toInt - k.toInt.sign) * π : ℝ) : EReal)) := by
  rw [quarterPiRound_eq, AzInt.toInt_sub, AzInt.toInt_mul, AzInt.toInt_mul, AzInt.toInt_ofInt, AzInt.toInt_ofInt, toInt_lamSgn]
  congr 3
  push_cast
  ring

theorem lambertWPart_eq (im : Bool) (z : AzComplexBigExpFloat) (k : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lambertWPart im z.re z.im k p mode
      = roundVal p mode (if im then (CSpec.lambertW k.toInt (toCVal z)).2 else (CSpec.lambertW k.toInt (toCVal z)).1) := by
  unfold lambertWPart CSpec.lambertW
  by_cases hf : z.re.isFinite = true ∧ z.im.isFinite = true
  · have hzf := (isFinite_iff z).mpr hf
    rw [dite_eq_left hf, toCVal_of_isFinite hzf, ite_eq_right (CSpec.not_isInf_ofComplex _), ite_eq_left (CSpec.isFin_ofComplex _),
      CSpec.val_ofComplex]
    by_cases h0 : (z.re.isZero && z.im.isZero) = false
    · have hin := lamInput_float hf.1 hf.2 h0
      have hne : ¬(toComplex z = 0 ∧ k.toInt ≠ 0) := fun h => hin.2.1 h.1
      rw [dite_eq_left h0, ite_eq_right hne]
      have h1 := toVal_of_isFinite hf.1
      rw [lamPart_eq im p mode hin (fun hk hx => ?_) (fun hk hx hx0 => ?_)]
      · cases im <;> rfl
      · rw [ite_eq_left ((azInt_eq_zero_iff k).mpr hk), lambertW0PrecRound_eq, liftVal, h1, Option.bind_some, Spec.lambertW0_coe_of_le hx]
      · rw [ite_eq_right (fun h => by rw [azInt_eq_zero_iff] at h; omega), lambertWm1PrecRound_eq, liftVal, h1, Option.bind_some,
          Spec.lambertWm1_coe_of_mem hx hx0]
    · rw [dite_eq_right h0]
      rw [Bool.not_eq_false, Bool.and_eq_true] at h0
      have hz0 : toComplex z = 0 := by
        have e1 := (lam_signs one_pos (by rw [one_mul]; exact toVal_of_isFinite hf.1)).2.2.mp h0.1
        have e2 := (lam_signs one_pos (by rw [one_mul]; exact toVal_of_isFinite hf.2)).2.2.mp h0.2
        exact Complex.ext e1 e2
      rw [hz0]
      by_cases hk : k = 0
      · have hk' := (azInt_eq_zero_iff k).mp hk
        rw [ite_eq_left hk, ite_eq_right (show ¬((0 : ℂ) = 0 ∧ k.toInt ≠ 0) from fun h => h.2 hk'), lambertW_zero_arg]
        have : (if im = true then (CVal.ofComplex 0).2 else (CVal.ofComplex 0).1) = some ((0 : ℝ) : EReal) := by cases im <;> rfl
        rw [this, EReal.coe_zero, roundVal_zero]
      · have hk' := fun h => hk ((azInt_eq_zero_iff k).mpr h)
        rw [ite_eq_right hk, ite_eq_left (show (0 : ℂ) = 0 ∧ k.toInt ≠ 0 from ⟨rfl, hk'⟩)]
        cases im with
        | true => rw [ite_eq_left rfl, ite_eq_left rfl]; exact special_im k p mode
        | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, roundVal_bot]
  · have hnf : ¬CSpec.IsFin (toCVal z) := fun h => hf ((isFinite_iff z).mp ((isFin_toCVal z).mp h))
    rw [dite_eq_right hf]
    have hinf : (z.re.isInfinite || z.im.isInfinite) = true ↔ CSpec.IsInf (toCVal z) := (isInf_toCVal z).symm
    by_cases hi : (z.re.isInfinite || z.im.isInfinite) = true
    · rw [ite_eq_left hi, ite_eq_left (hinf.mp hi)]
      cases im with
      | false => simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, roundVal_top]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hn : (z.re.isNaN || z.im.isNaN) = true
        · rw [ite_eq_left hn]
          have : CSpec.bind₂ Spec.atan2 (toCVal z).2 (toCVal z).1 = none := by
            unfold toCVal CSpec.bind₂
            rcases Bool.or_eq_true _ _ ▸ hn with h | h
            · rw [toVal_of_isNaN h]; cases z.im.toVal <;> rfl
            · rw [toVal_of_isNaN h]; rfl
          rw [this, Option.map_none, roundVal_none]
        · rw [ite_eq_right hn]
          rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at hn
          obtain ⟨α, β, e1, e2, e3⟩ := atan2_octant (Bool.or_eq_true _ _ ▸ hi) hn.1 hn.2
          have : CSpec.bind₂ Spec.atan2 (toCVal z).2 (toCVal z).1 = some (((octant z.re z.im).toInt * π / 4 : ℝ) : EReal) := by
            unfold toCVal CSpec.bind₂
            rw [e1, e2]
            exact e3
          rw [this, Option.map_some, quarterPiRound_eq, ← EReal.coe_add, AzInt.toInt_add, AzInt.toInt_mul, AzInt.toInt_ofInt]
          congr 3
          push_cast
          ring
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hinf.mpr h)), ite_eq_right hnf]
      cases im <;> simp only [↓reduceIte, Bool.false_eq_true, roundVal_none]

/-- **`W_k(z)`** is the correct rounding of `CSpec.lambertW k`, for all `z` and all integers `k`. -/
theorem lambertWPrecRound_eq_liftC (z : AzComplexBigExpFloat) (k : AzInt) :
    lambertWPrecRound z k pRe pIm mRe mIm = liftC (CSpec.lambertW k.toInt) z pRe pIm mRe mIm := by
  unfold lambertWPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), lambertWPart_eq, lambertWPart_eq]
  rfl

theorem lambertW_ofComplex {c : ℂ} (hc : c ≠ 0) (k : ℤ) : CSpec.lambertW k (CVal.ofComplex c) = CVal.ofComplex (DLMF.lambertW k c) := by
  unfold CSpec.lambertW
  rw [ite_eq_right (CSpec.not_isInf_ofComplex c), ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex, ite_eq_right (fun h => hc h.1)]

/-- **`W_k(z)` is correctly rounded** for a finite `z ≠ 0`. -/
theorem lambertWPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) (k : AzInt) :
    lambertWPrecRound z k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (DLMF.lambertW k.toInt (toComplex z)) := by
  rw [lambertWPrecRound_eq_liftC, liftC_finite (g := DLMF.lambertW k.toInt) hz (lambertW_ofComplex h0 _)]

/-! ### Gaussian rationals -/

/-- **`W_k(w)`** is the correct rounding of `CSpec.lambertW k`, for every Gaussian rational `w`. -/
theorem lambertWGaussianRatPrecRound_eq (w : AzGaussianRat) (k : AzInt) : lambertWGaussianRatPrecRound w k pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.lambertW k.toInt (CVal.ofComplex w.toComplex)) := by
  have key : ∀ (im : Bool) (p : ℕ) [NeZero p] (mode : RoundingMode), lambertWRatPart im w k p mode = roundVal p mode
      (if im then (CSpec.lambertW k.toInt (CVal.ofComplex w.toComplex)).2 else (CSpec.lambertW k.toInt (CVal.ofComplex w.toComplex)).1) :=
    fun im p _ mode => by
      unfold lambertWRatPart
      by_cases h0 : w = 0
      · have hw := (toComplex_eq_zero_iff w).mpr h0
        rw [dite_eq_left h0, hw]
        unfold CSpec.lambertW
        rw [ite_eq_right (CSpec.not_isInf_ofComplex _), ite_eq_left (CSpec.isFin_ofComplex _), CSpec.val_ofComplex]
        by_cases hk : k = 0
        · have hk' := (azInt_eq_zero_iff k).mp hk
          rw [ite_eq_left hk, ite_eq_right (show ¬((0 : ℂ) = 0 ∧ k.toInt ≠ 0) from fun h => h.2 hk'), lambertW_zero_arg]
          have : (if im = true then (CVal.ofComplex 0).2 else (CVal.ofComplex 0).1) = some ((0 : ℝ) : EReal) := by cases im <;> rfl
          rw [this, EReal.coe_zero, roundVal_zero]
        · have hk' := fun h => hk ((azInt_eq_zero_iff k).mpr h)
          rw [ite_eq_right hk, ite_eq_left (show (0 : ℂ) = 0 ∧ k.toInt ≠ 0 from ⟨rfl, hk'⟩)]
          cases im with
          | true => rw [ite_eq_left rfl, ite_eq_left rfl]; exact special_im k p mode
          | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, roundVal_bot]
      · have hw : w.toComplex ≠ 0 := fun h => h0 ((toComplex_eq_zero_iff w).mp h)
        rw [dite_eq_right h0, lambertW_ofComplex hw]
        obtain ⟨D, hD⟩ := lamRatArgs_spec w
        have hin : LamInput (lamRatArgs w).1 (lamRatArgs w).2.1 (lamRatArgs w).2.2 (aboveBranchRat w) w.toComplex.re w.toComplex.im D :=
          ⟨hD, hw, fun hy _ => aboveBranchRat_iff hy⟩
        rw [lamPart_eq im p mode hin (fun hk hx => ?_) (fun hk hx hx0 => ?_)]
        · cases im <;> rfl
        · rw [ite_eq_left ((azInt_eq_zero_iff k).mpr hk), lambertW0RatPrecRound_eq]
          exact congrArg _ (Spec.lambertW0_coe_of_le hx)
        · rw [ite_eq_right (fun h => by rw [azInt_eq_zero_iff] at h; omega), lambertWm1RatPrecRound_eq]
          exact congrArg _ (Spec.lambertWm1_coe_of_mem hx hx0)
  unfold lambertWGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), key, key]
  rfl

/-- **`W_k(w)` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem lambertWGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) (k : AzInt) :
    lambertWGaussianRatPrecRound w k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (DLMF.lambertW k.toInt w.toComplex) := by
  rw [lambertWGaussianRatPrecRound_eq, lambertW_ofComplex (fun h => h0 ((toComplex_eq_zero_iff w).mp h)), roundC]

end

end AzComplexBigExpFloat

end Azurite
