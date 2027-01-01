/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.WrightOmega
public import Azurite.AzComplexBigExpFloat.Equiv.LambertW
public import Azurite.AzComplexBigExpFloat.Equiv.ExpGaussianRat
public import Azurite.AzBigExpFloat.Equiv.WrightOmega

@[expose] public section

/-!
# The complex Wright `ω` function is correctly rounded

`CSpec.wrightOmega` extends the function `ω` of DLMF 4.13.1_2 (`DLMF.wrightOmega`) to the special values.

* `wrightOmegaPrecRound_eq_liftC`: `wrightOmegaPrecRound z` is the correct rounding of it, for all `z`;
* `wrightOmegaPrecRound_eq_roundC`: that of `DLMF.wrightOmega z` for a finite `z`;
* `wrightOmegaGaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat Complex
open scoped Real ComplexConjugate

/-! ### `b − π` -/

theorem subPiFar_spec {b d : AzBigExpFloat} {β D : ℝ} (hb : b.toVal = some ((D * β : ℝ) : EReal)) (hd : d.toVal = some (D : EReal))
    {W : ℕ} (hW : 64 ≤ W) {r : Roundable × Roundable} (hr : subPiFar b d W = some r) : IsBracket r (β - π) := by
  unfold subPiFar omImFar at hr
  split_ifs at hr with h1
  obtain rfl := Option.some.inj hr
  have hD : D = 1 := by
    obtain ⟨v, v1, v2⟩ := (eqIEEE_iff _ _).mp h1
    rw [hd] at v1; rw [toVal_one', ← v1, Option.some.injEq, EReal.coe_eq_coe_iff] at v2; exact v2.symm
  refine isBracket_listApprox_encl (isFinite_of_toVal_coe hb) ?_ hW
  rw [fval_of_toVal_coe hb, hD, one_mul, sub_sub_cancel_left]
  exact isEncl_neg (isEncl_of_eCv piBracket_eCv hW)

theorem subPiRound_eq {b d : AzBigExpFloat} {q : ℚ} {D : ℝ} (hb : b.toVal = some ((D * q : ℝ) : EReal)) (hd : d.toVal = some (D : EReal))
    (hD : 0 < D) (h : SubPiArgs b d) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    subPiRound b d h p mode = roundVal p mode (some ((q - π : ℝ) : EReal)) :=
  altLoop_eq (subPi_eCv hb hd hD) (irrational_sub_pi q) (fun _ hW _ hr => subPiFar_spec hb hd hW hr) p mode

theorem belowPi_iff {b : AzBigExpFloat} (hb : b.isFinite = true) : belowPi b hb = true ↔ |fval b| < π := by
  obtain ⟨q, hq⟩ := exists_rat_fval hb
  have h1 : b.abs.toVal = some ((1 * (|q| : ℚ) : ℝ) : EReal) := by rw [one_mul, Rat.cast_abs, ← hq]; exact toVal_abs_of_isFinite hb
  unfold belowPi
  rw [subPiRound_eq h1 toVal_one' one_pos, Rat.cast_abs, ← hq]
  obtain ⟨v, hv, e⟩ := roundVal_nearest_abs 2 (|fval b| - π)
  have hs := toVal_sign_of_isNegative hv
  have hne : |fval b| - π ≠ 0 := by rw [hq, ← Rat.cast_abs]; exact (irrational_sub_pi _).ne_zero
  obtain ⟨e1, e2⟩ := abs_le.mp e
  norm_num at e1 e2
  rcases lt_or_gt_of_ne hne with g | g
  · rw [abs_of_neg g] at e1 e2
    refine ⟨fun _ => by linarith, fun _ => ?_⟩
    by_contra hc
    linarith [hs.2 (by simpa using hc)]
  · rw [abs_of_pos g] at e1 e2
    refine ⟨fun hc => ?_, fun hc => by linarith⟩
    linarith [hs.1 hc]

/-! ### Finite numbers -/

section

variable (im : Bool) (p : ℕ) [NeZero p] (mode : RoundingMode)

theorem omUpperRound_eq {a b d : AzBigExpFloat} {q r : ℚ} {D : ℝ} (h : OmInput a b d q r D) (h' : ∃ q r D, OmInput a b d q r D) :
    omUpperRound im a b d h' p mode = roundVal p mode (some ((lamVal im (DLMF.wrightOmega ⟨q, r⟩) : ℝ) : EReal)) :=
  omPartRound_eq im _ h.args p mode

/-- **The parts of `ω(q + ri)`**, `r ≠ 0`, are correctly rounded. -/
theorem omPart_eq {a b' d : AzBigExpFloat} {q r : ℚ} {D : ℝ} {neg : Bool} (hr : r ≠ 0) (hn : neg = true ↔ r < 0)
    (h : OmInput a b' d q |r| D) (h' : ∃ q r D, OmInput a b' d q r D) :
    omPart im neg a b' d h' p mode = roundVal p mode (some ((lamVal im (DLMF.wrightOmega ⟨q, r⟩) : ℝ) : EReal)) := by
  unfold omPart
  rw [signedBy_eq p mode (fun m => omUpperRound_eq im p m h h')]
  congr 3
  cases hneg : neg with
  | true =>
    have hr0 := hn.mp hneg
    have hpos : (0 : ℝ) < ((|r| : ℚ) : ℝ) := by exact_mod_cast abs_pos.mpr hr
    have e : (⟨(q : ℝ), (r : ℝ)⟩ : ℂ) = ⟨q, -((|r| : ℚ) : ℝ)⟩ := by rw [abs_of_neg hr0]; push_cast; rw [neg_neg]
    rw [e, wrightOmega_conj hpos (irrational_pi.ne_rat _).symm]
    unfold lamVal
    cases im <;> simp
  | false =>
    have hr0 : 0 ≤ r := by
      by_contra hc
      rw [hn.mpr (not_le.mp hc)] at hneg
      exact absurd hneg (by decide)
    rw [abs_of_nonneg hr0, Bool.and_false, ite_eq_right Bool.false_ne_true]

theorem wrightOmega_real (x : ℝ) : DLMF.wrightOmega ⟨x, 0⟩ = ((DLMF.wrightOmegaReal x : ℝ) : ℂ) := DLMF.wrightOmega_ofReal x

end

/-! ### All values -/

namespace CSpec

open Classical in
/-- **`ω` on the special values.** -/
noncomputable def wrightOmega (v : CVal) : CVal :=
  if v.2 = some 0 then (v.1.bind Spec.wrightOmega, some 0)
  else if v.2 = some ⊤ ∨ v.2 = some ⊥ then (v.1.map fun a => if a = ⊤ then ⊤ else ⊥, v.2)
  else if v.1 = some ⊤ then (some ⊤, v.2)
  else if v.1 = some ⊥ ∧ v.2 ≠ none then
    if |(v.2.getD 0).toReal| < π then (some 0, some 0)
    else (some ⊥, some (((v.2.getD 0).toReal - (if (v.2.getD 0).toReal < 0 then -π else π) : ℝ) : EReal))
  else if IsFin v then CVal.ofComplex (DLMF.wrightOmega (val v)) else (none, none)

end CSpec

theorem wrightOmega_ofComplex (c : ℂ) : CSpec.wrightOmega (CVal.ofComplex c) = CVal.ofComplex (DLMF.wrightOmega c) := by
  unfold CSpec.wrightOmega
  by_cases h0 : c.im = 0
  · have hc : c = ⟨c.re, 0⟩ := Complex.ext rfl h0
    have h1 : (CVal.ofComplex c).2 = some 0 := by unfold CVal.ofComplex; rw [h0]; rfl
    rw [ite_eq_left h1]
    unfold CVal.ofComplex
    rw [Option.bind_some, Spec.wrightOmega_coe, hc, wrightOmega_real]
    rfl
  · have k0 : ¬(CVal.ofComplex c).2 = some 0 := fun h => h0 (by
      unfold CVal.ofComplex at h
      exact EReal.coe_eq_zero.mp (Option.some.inj h))
    have k1 : ¬((CVal.ofComplex c).2 = some ⊤ ∨ (CVal.ofComplex c).2 = some ⊥) := by unfold CVal.ofComplex; simp
    have k2 : ¬(CVal.ofComplex c).1 = some ⊤ := by unfold CVal.ofComplex; simp
    have k3 : ¬((CVal.ofComplex c).1 = some ⊥ ∧ (CVal.ofComplex c).2 ≠ none) := by unfold CVal.ofComplex; simp
    rw [ite_eq_right k0, ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- The parts for floats, the imaginary part being finite and not `0`. -/
theorem wrightOmegaPart_finite (im : Bool) {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : omPart im b.isNegative a b.abs AzBigExpFloat.one (omInput_float ha hb) p mode
      = roundVal p mode (some ((lamVal im (DLMF.wrightOmega ⟨fval a, fval b⟩) : ℝ) : EReal)) := by
  obtain ⟨hbf, -⟩ := (isNormal_iff_isFinite_ne_zero b).mp hb
  obtain ⟨q, hq⟩ := exists_rat_fval ha
  obtain ⟨r, hr⟩ := exists_rat_fval hbf
  have hr0 : r ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hr, Rat.cast_zero])
  have hin : OmInput a b.abs AzBigExpFloat.one q |r| 1 :=
    ⟨one_pos, by rw [one_mul, ← hq]; exact toVal_of_isFinite ha, by rw [one_mul, Rat.cast_abs, ← hr]; exact toVal_abs_of_isFinite hbf,
      toVal_one', abs_pos.mpr hr0⟩
  rw [omPart_eq im p mode hr0 (by rw [fval_neg_iff_isNegative hb, hr]; exact_mod_cast Iff.rfl) hin, hq, hr]

theorem wrightOmegaPart_eq (im : Bool) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    wrightOmegaPart im z.re z.im p mode
      = roundVal p mode (if im then (CSpec.wrightOmega (toCVal z)).2 else (CSpec.wrightOmega (toCVal z)).1) := by
  obtain ⟨a, b⟩ := z
  show wrightOmegaPart im a b p mode = _
  have hcv : toCVal ⟨a, b⟩ = (a.toVal, b.toVal) := rfl
  -- finite numbers
  by_cases hfin : a.isFinite = true ∧ b.isNormal = true
  · have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hfin.2).1
    have hz : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true := (isFinite_iff _).mpr ⟨hfin.1, hbf⟩
    have hb0 : ¬b.isZero = true := fun h => by cases b <;> simp_all [AzBigExpFloat.isZero, AzBigExpFloat.isNormal]
    unfold wrightOmegaPart
    rw [ite_eq_right hb0, dite_eq_left hfin, wrightOmegaPart_finite im hfin.1 hfin.2, toCVal_of_isFinite hz, wrightOmega_ofComplex]
    cases im <;> rfl
  unfold wrightOmegaPart
  rw [dite_eq_right hfin, hcv]
  cases hb : b with
  | zero =>
    rw [ite_eq_left (show AzBigExpFloat.zero.isZero = true from rfl)]
    unfold CSpec.wrightOmega
    rw [ite_eq_left (show (a.toVal, AzBigExpFloat.zero.toVal).2 = some 0 from toVal_zero)]
    cases im with
    | true => rw [ite_eq_left rfl, ite_eq_left rfl, roundVal_zero]
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, AzBigExpFloat.wrightOmegaPrecRound_eq]
      rfl
  | nan =>
    have k : ∀ t : EReal, ¬(AzBigExpFloat.nan.toVal = some t) := fun t h => by simp at h
    have e : CSpec.wrightOmega (a.toVal, AzBigExpFloat.nan.toVal) = if a.toVal = some ⊤ then (some ⊤, none) else (none, none) := by
      unfold CSpec.wrightOmega
      dsimp only
      rw [ite_eq_right (k 0), ite_eq_right (not_or.mpr ⟨k _, k _⟩)]
      have k3 : ¬(a.toVal = some ⊥ ∧ AzBigExpFloat.nan.toVal ≠ none) := fun h => h.2 toVal_nan
      have k4 : ¬CSpec.IsFin (a.toVal, AzBigExpFloat.nan.toVal) := fun ⟨c, hc⟩ => by
        have := congrArg Prod.snd hc; simp [CVal.ofComplex] at this
      rw [ite_eq_right k3, ite_eq_right k4, toVal_nan]
    rw [e, ite_eq_right (show ¬AzBigExpFloat.nan.isZero = true from Bool.false_ne_true),
      ite_eq_right (show ¬AzBigExpFloat.nan.isInfinite = true from Bool.false_ne_true)]
    have hnf : ¬(a.isInfinite = true ∧ AzBigExpFloat.nan.isFinite = true) := fun h => Bool.false_ne_true h.2
    rw [dite_eq_right hnf]
    by_cases ht : a.toVal = some ⊤
    · have ha : (a.isInfinite && !a.isNegative) = true := by
        cases a with
        | infinity s => cases s <;> first | rfl | (simp at ht)
        | _ => simp at ht
      rw [ite_eq_left ha, ite_eq_left ht]
      cases im with
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl, roundVal_none]
        unfold setPrecRound
        rw [ite_eq_right (NeZero.ne p)]
      | false => exact (roundVal_top p mode).symm
    · have ha : ¬(a.isInfinite && !a.isNegative) = true := by
        cases a with
        | infinity s =>
          cases s
          · exact Bool.false_ne_true
          · exact absurd (show (infinity true).toVal = some ⊤ by simp) ht
        | _ => exact Bool.false_ne_true
      rw [ite_eq_right ha, ite_eq_right ht]
      cases im <;> exact (roundVal_none p mode).symm
  | infinity s =>
    have h0 : ¬(infinity s).toVal = some 0 := by cases s <;> simp
    have h1 : (infinity s).toVal = some ⊤ ∨ (infinity s).toVal = some ⊥ := by cases s <;> simp
    unfold CSpec.wrightOmega
    dsimp only
    rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (show ¬(infinity s).isZero = true from Bool.false_ne_true),
      ite_eq_left (show (infinity s).isInfinite = true from rfl)]
    cases im with
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases s
      · exact (roundVal_bot p mode).symm
      · exact (roundVal_top p mode).symm
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      cases a with
      | nan => exact (roundVal_none p mode).symm
      | infinity t =>
        cases t
        · have : ((infinity false).toVal.map fun a : EReal => if a = ⊤ then (⊤ : EReal) else ⊥) = some ⊥ := by simp
          rw [this]; exact (roundVal_bot p mode).symm
        · have : ((infinity true).toVal.map fun a : EReal => if a = ⊤ then (⊤ : EReal) else ⊥) = some ⊤ := by simp
          rw [this]; exact (roundVal_top p mode).symm
      | zero =>
        have : (AzBigExpFloat.zero.toVal.map fun a : EReal => if a = ⊤ then (⊤ : EReal) else ⊥) = some ⊥ := by simp
        rw [this]; exact (roundVal_bot p mode).symm
      | finite s e q m hv =>
        have : ((finite s e q m hv).toVal.map fun a : EReal => if a = ⊤ then (⊤ : EReal) else ⊥) = some ⊥ := by simp
        rw [this]; exact (roundVal_bot p mode).symm
  | finite s e q m hv =>
    rw [← hb]
    have hbn : b.isNormal = true := by rw [hb]; rfl
    have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hbn).1
    have haf : ¬a.isFinite = true := fun h => hfin ⟨h, hbn⟩
    have hbv := toVal_of_isFinite hbf
    have hb1 : ¬b.isZero = true := by rw [hb]; exact Bool.false_ne_true
    have hb2 : ¬b.isInfinite = true := by rw [hb]; exact Bool.false_ne_true
    have k0 : ¬b.toVal = some 0 := by rw [hbv]; exact fun h => fval_normal_ne_zero hbn (EReal.coe_eq_zero.mp (Option.some.inj h))
    have k1 : ¬(b.toVal = some ⊤ ∨ b.toVal = some ⊥) := by rw [hbv]; simp
    unfold CSpec.wrightOmega
    dsimp only
    rw [ite_eq_right hb1, ite_eq_right hb2, ite_eq_right k0, ite_eq_right k1]
    cases a with
    | zero => exact absurd rfl haf
    | finite s e q m hv => exact absurd rfl haf
    | nan =>
      have k4 : ¬CSpec.IsFin (AzBigExpFloat.nan.toVal, b.toVal) := fun ⟨c, hc⟩ => by
        have := congrArg Prod.fst hc; simp [CVal.ofComplex] at this
      rw [ite_eq_right (show ¬(AzBigExpFloat.nan.isInfinite && !AzBigExpFloat.nan.isNegative) = true from Bool.false_ne_true),
        dite_eq_right (fun h => Bool.false_ne_true h.1), ite_eq_right (show ¬AzBigExpFloat.nan.toVal = some ⊤ by simp),
        ite_eq_right (show ¬(AzBigExpFloat.nan.toVal = some ⊥ ∧ b.toVal ≠ none) by simp), ite_eq_right k4]
      cases im <;> exact (roundVal_none p mode).symm
    | infinity t =>
      cases t with
      | true =>
        rw [ite_eq_left (show ((infinity true).isInfinite && !(infinity true).isNegative) = true from rfl),
          ite_eq_left (show (infinity true).toVal = some ⊤ by simp)]
        cases im with
        | true => rw [ite_eq_left rfl, ite_eq_left rfl, hbv]; exact setPrecRound_eq_roundVal hbv p mode
        | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact (roundVal_top p mode).symm
      | false =>
        have hd : (infinity false).isInfinite = true ∧ b.isFinite = true := ⟨rfl, hbf⟩
        rw [ite_eq_right (show ¬((infinity false).isInfinite && !(infinity false).isNegative) = true from Bool.false_ne_true),
          dite_eq_left hd, ite_eq_right (show ¬(infinity false).toVal = some ⊤ by simp),
          ite_eq_left (show (infinity false).toVal = some ⊥ ∧ b.toVal ≠ none by rw [hbv]; simp), hbv, Option.getD_some, EReal.toReal_coe]
        by_cases hπ : |fval b| < π
        · rw [ite_eq_left ((belowPi_iff hbf).mpr hπ), ite_eq_left hπ]
          cases im <;> exact (roundVal_zero p mode).symm
        · rw [ite_eq_right (fun h => hπ ((belowPi_iff hbf).mp h)), ite_eq_right hπ]
          cases im with
          | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact (roundVal_bot p mode).symm
          | true =>
            rw [ite_eq_left rfl, ite_eq_left rfl]
            obtain ⟨r, hr⟩ := exists_rat_fval hbf
            have h1 : b.abs.toVal = some ((1 * (|r| : ℚ) : ℝ) : EReal) := by
              rw [one_mul, Rat.cast_abs, ← hr]; exact toVal_abs_of_isFinite hbf
            rw [signedBy_eq p mode (fun m => subPiRound_eq h1 toVal_one' one_pos _ p m), Rat.cast_abs, ← hr]
            congr 3
            by_cases hn : b.isNegative = true
            · have := (fval_neg_iff_isNegative hbn).mp hn
              rw [ite_eq_left hn, ite_eq_left this, abs_of_neg this]; ring
            · have := fun h => hn ((fval_neg_iff_isNegative hbn).mpr h)
              rw [ite_eq_right hn, ite_eq_right this, abs_of_nonneg (not_lt.mp this)]

/-- **`ω(z)`** is the correct rounding of `CSpec.wrightOmega`, for all `z`. -/
theorem wrightOmegaPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    wrightOmegaPrecRound z pRe pIm mRe mIm = liftC CSpec.wrightOmega z pRe pIm mRe mIm := by
  unfold wrightOmegaPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), wrightOmegaPart_eq, wrightOmegaPart_eq]
  rfl

/-- **`ω(z)` is correctly rounded** for every finite `z`. -/
theorem wrightOmegaPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    wrightOmegaPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (DLMF.wrightOmega (toComplex z)) := by
  rw [wrightOmegaPrecRound_eq_liftC, liftC_finite (g := DLMF.wrightOmega) hz (wrightOmega_ofComplex _)]

theorem wrightOmegaRatPart_eq (im : Bool) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    wrightOmegaRatPart im w p mode = roundVal p mode (some ((lamVal im (DLMF.wrightOmega w.toComplex) : ℝ) : EReal)) := by
  have hw : w.toComplex = ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩ := rfl
  unfold wrightOmegaRatPart
  split_ifs with hb hi
  · have : w.toComplex.im = 0 := toComplex_im_of_num_eq_zero w hb
    rw [show w.toComplex = ⟨w.toComplex.re, 0⟩ from Complex.ext rfl this, wrightOmega_real, hi]
    unfold lamVal
    rw [ite_eq_left rfl, Complex.ofReal_im, EReal.coe_zero, roundVal_zero]
  · have : w.toComplex.im = 0 := toComplex_im_of_num_eq_zero w hb
    rw [show w.toComplex = ⟨w.toComplex.re, 0⟩ from Complex.ext rfl this, wrightOmega_real, AzBigExpFloat.wrightOmegaRatPrecRound_eq,
      Spec.wrightOmega_coe]
    unfold lamVal
    rw [ite_eq_right hi]
    rfl
  · have hr0 := toRat_ne_zero hb
    obtain ⟨D, h⟩ := lamRatArgs_spec w
    have hD := h.h0
    have hin : OmInput (lamRatArgs w).1 (lamRatArgs w).2.1.abs (lamRatArgs w).2.2 (AzRat.toRat w.re) |AzRat.toRat w.im| D := by
      refine ⟨hD, h.ha, ?_, h.hd, abs_pos.mpr hr0⟩
      have := toVal_abs_of_isFinite (isFinite_of_toVal_coe h.hb)
      rw [fval_of_toVal_coe h.hb, abs_mul, abs_of_pos hD] at this
      rw [this, Rat.cast_abs]
      rfl
    rw [hw]
    refine omPart_eq im p mode hr0 ?_ hin _
    rw [Bool.not_eq_true', ← not_le, ← Bool.not_eq_true, not_iff_not]
    have := toRat_sign_iff w.im hb
    rw [this]
    have h1 : (0 : ℝ) < ((AzRat.toRat w.im : ℚ) : ℝ) ↔ 0 < AzRat.toRat w.im := by exact_mod_cast Iff.rfl
    rw [h1]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hr0.symm⟩

/-- **`ω(w)` is correctly rounded** for every Gaussian rational `w`. -/
theorem wrightOmegaGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) :
    wrightOmegaGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (DLMF.wrightOmega w.toComplex) := by
  unfold wrightOmegaGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), wrightOmegaRatPart_eq, wrightOmegaRatPart_eq]
  rfl

end

end Azurite.AzComplexBigExpFloat
