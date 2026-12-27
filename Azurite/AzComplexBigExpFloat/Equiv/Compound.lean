/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Compound
public import Azurite.AzComplexBigExpFloat.Equiv.Pow
public import Azurite.AzComplexBigExpFloat.Equiv.PowGaussianRat

@[expose] public section

/-!
# Correct rounding of `(1 + z)^n`

* `compoundPrecRound_eq`: for **all** `z` and `n` the result is the rounded value of the specification `CSpec.compound`, the power
  `CSpec.pow` at the base `1 + z`.
* `compoundPrecRound_eq_roundC`: for a finite `z ≠ −1` it is `(1 + z)^n` in `ℂ` with the two parts correctly rounded, independently.
* `compoundGaussianRatPrecRound_eq`, `compoundGaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `1 + v`. -/
noncomputable def onePlus (v : CVal) : CVal := (v.1.map fun x => 1 + x, v.2)

/-- `(1 + v)^n`. -/
noncomputable def compound (v : CVal) (n : ℤ) : CVal := pow (onePlus v) (CVal.ofComplex n)

theorem onePlus_ofComplex (c : ℂ) : onePlus (CVal.ofComplex c) = CVal.ofComplex (1 + c) := by
  unfold onePlus CVal.ofComplex
  simp

end CSpec

theorem one_add_top : (1 + ⊤ : EReal) = ⊤ := EReal.coe_add_top 1

/-- Next to an imaginary part that is not finite, a real part that is a real number does not matter for the power. -/
theorem powRuleAt_congr_re {y : Option EReal} (hy : ∀ r : ℝ, y ≠ some (r : EReal)) (s t : ℝ) (w : CVal) :
    CSpec.powRuleAt false (some (s : EReal), y) w = CSpec.powRuleAt false (some (t : EReal), y) w := by
  have hnf : ∀ r : ℝ, ¬ CSpec.IsFin (some (r : EReal), y) := fun r ⟨c, hc⟩ => hy c.im (congrArg Prod.snd hc)
  have hL : CSpec.lnAbs false (some (s : EReal), y) = CSpec.lnAbs false (some (t : EReal), y) := by
    unfold CSpec.lnAbs
    rw [ite_eq_right (hnf s), ite_eq_right (hnf t)]
    congr 1
    simp [CSpec.IsInf]
  have hA : CSpec.powArg false (some (s : EReal), y) = CSpec.powArg false (some (t : EReal), y) := by
    unfold CSpec.powArg
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    cases y with
    | none => rfl
    | some y =>
      induction y with
      | top => simp [CSpec.bind₂, Spec.atan2]
      | bot => simp [CSpec.bind₂, Spec.atan2]
      | coe r => exact absurd rfl (hy r)
  unfold CSpec.powRuleAt
  rw [hL, hA]

theorem eq_neg_one_iff {x : AzBigExpFloat} (hx : x.isFinite = true) : eqIEEE x (-AzBigExpFloat.one) = true ↔ fval x = -1 := by
  rw [eqIEEE_iff, toVal_of_isFinite hx, toVal_neg_of_coe toVal_one']
  constructor
  · rintro ⟨v, h1, h2⟩
    exact_mod_cast (Option.some.inj h1).trans (Option.some.inj h2).symm
  · intro h; exact ⟨_, rfl, by rw [h]⟩

theorem isZero_iff_fval {x : AzBigExpFloat} (hx : x.isFinite = true) : x.isZero = true ↔ fval x = 0 := by
  rw [isZero_iff_toVal, toVal_of_isFinite hx]; norm_cast; simp

/-- A finite `z` is `−1`, or `1 + z ≠ 0`. -/
theorem one_add_eq_zero_iff {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    1 + toComplex z = 0 ↔ z.im.isZero = true ∧ eqIEEE z.re (-AzBigExpFloat.one) = true := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hz
  rw [isZero_iff_fval h2, eq_neg_one_iff h1]
  constructor
  · intro h
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp at e1 e2
    exact ⟨e2, by linarith⟩
  · rintro ⟨e2, e1⟩
    apply Complex.ext <;> simp [e1, e2]

theorem toCVal_intFloat (n : AzInt) : toCVal ⟨.ofAzInt n, .zero⟩ = CVal.ofComplex (n.toInt : ℂ) := by
  unfold toCVal CVal.ofComplex
  dsimp only
  rw [toVal_ofAzInt, toVal_zero]
  simp

theorem ofComplex_zero : (some (0 : EReal), some (0 : EReal)) = CVal.ofComplex 0 := by simp [CVal.ofComplex]

/-- **Every part follows the rule**, for all operands. -/
theorem compoundRulePart_eq (sn : Bool) (z : AzComplexBigExpFloat) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    compoundRulePart sn z n p mode = roundVal p mode
      (CSpec.part sn (CSpec.powRuleAt false (CSpec.onePlus (toCVal z)) (CVal.ofComplex (n.toInt : ℂ)))) := by
  unfold compoundRulePart
  by_cases h : n ≠ 0 ∧ compoundFinite z
  · rw [ite_eq_left h]
    obtain ⟨-, h1, h2, h3⟩ := h
    have hz := (isFinite_iff z).mpr ⟨h1, h2⟩
    have h0 : 1 + toComplex z ≠ 0 := fun hc => h3 ((one_add_eq_zero_iff hz).mp hc)
    have e : toComplex z = cval z.re z.im := toComplex_mk z.re z.im
    rw [toCVal_of_isFinite hz, CSpec.onePlus_ofComplex, powRuleAt_ofComplex false h0, part_ofComplex, e,
      compoundPart_eq sn h1 h2 (e ▸ h0), Complex.cpow_intCast]
  rw [ite_eq_right h, powPart_eq, toCVal_intFloat]
  by_cases hn : n = 0
  · rw [hn, AzInt.toInt_zero, Int.cast_zero, powRuleAt_zero, powRuleAt_zero]
  congr 2
  have hc : ¬ compoundFinite z := fun hc => h ⟨hn, hc⟩
  unfold compoundFinite at hc
  by_cases h1 : z.re.isFinite = true
  · have hb : toCVal (specialBase z) = (some ((0 : ℝ) : EReal), z.im.toVal) := by
      unfold specialBase toCVal
      rw [ite_eq_left h1, toVal_zero, EReal.coe_zero]
    have ho : CSpec.onePlus (toCVal z) = (some ((1 + fval z.re : ℝ) : EReal), z.im.toVal) := by
      unfold CSpec.onePlus toCVal
      dsimp only
      rw [toVal_of_isFinite h1]
      simp
    by_cases h2 : z.im.isFinite = true
    · have h3 : z.im.isZero = true ∧ eqIEEE z.re (-AzBigExpFloat.one) = true := by
        by_contra h3; exact hc ⟨h1, h2, h3⟩
      rw [hb, ho, (eq_neg_one_iff h1).mp h3.2]
      norm_num
    · rw [hb, ho]
      exact powRuleAt_congr_re (fun r hr => h2 (isFinite_of_toVal_coe hr)) _ _ _
  · have hb : toCVal (specialBase z) = toCVal z := by
      unfold specialBase; rw [ite_eq_right h1]
    have ho : CSpec.onePlus (toCVal z) = toCVal z := by
      unfold CSpec.onePlus toCVal
      refine Prod.ext ?_ rfl
      dsimp only
      cases hx : z.re with
      | nan => rfl
      | infinity s =>
        cases s
        · simp
        · exact congrArg some one_add_top
      | zero => rw [hx] at h1; exact absurd rfl h1
      | finite s e q m hv => rw [hx] at h1; exact absurd rfl h1
    rw [hb, ho]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem compoundRulePrecRound_eq (z : AzComplexBigExpFloat) (n : AzInt) : compoundRulePrecRound z n pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.powRuleAt false (CSpec.onePlus (toCVal z)) (CVal.ofComplex (n.toInt : ℂ))) := by
  unfold compoundRulePrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), compoundRulePart_eq, compoundRulePart_eq]
  rfl

theorem onePlus_eq_zero_iff (z : AzComplexBigExpFloat) :
    CSpec.onePlus (toCVal z) = CVal.ofComplex 0 ↔ z.im.isZero = true ∧ eqIEEE z.re (-AzBigExpFloat.one) = true := by
  constructor
  · intro h
    have h2 : z.im.toVal = some ((0 : ℝ) : EReal) := congrArg Prod.snd h
    have h1 : z.re.toVal.map (fun x => 1 + x) = some ((0 : ℝ) : EReal) := congrArg Prod.fst h
    have hf : z.re.isFinite = true := by
      cases hx : z.re with
      | nan => rw [hx] at h1; simp at h1
      | infinity s =>
        rw [hx] at h1
        have h3 := Option.some.inj h1
        cases s
        · exact absurd h3 (by simp)
        · exact absurd h3 (by
            show ¬ (1 + ⊤ : EReal) = ((0 : ℝ) : EReal)
            rw [one_add_top]; simp)
      | zero => rfl
      | finite s e q m hv => rfl
    have hz := (isFinite_iff z).mpr ⟨hf, isFinite_of_toVal_coe h2⟩
    rw [toCVal_of_isFinite hz, CSpec.onePlus_ofComplex] at h
    exact (one_add_eq_zero_iff hz).mp (CSpec.ofComplex_injective h)
  · rintro ⟨h1, h2⟩
    have hf : z.re.isFinite = true := by
      obtain ⟨v, e1, e2⟩ := (eqIEEE_iff _ _).mp h2
      rw [toVal_neg_of_coe toVal_one', Option.some.injEq] at e2
      rw [← e2] at e1
      exact isFinite_of_toVal_coe e1
    have hi : z.im.isFinite = true := by
      cases hx : z.im <;> rw [hx] at h1 <;> simp [AzBigExpFloat.isZero] at h1
      rfl
    have hz := (isFinite_iff z).mpr ⟨hf, hi⟩
    rw [toCVal_of_isFinite hz, CSpec.onePlus_ofComplex, (one_add_eq_zero_iff hz).mpr ⟨h1, h2⟩]

/-- **`(1 + z)^n`** for all `z` and `n`. -/
theorem compoundPrecRound_eq (z : AzComplexBigExpFloat) (n : AzInt) : compoundPrecRound z n pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.compound (toCVal z) n.toInt) := by
  have hn : n < 0 ↔ ∃ a : EReal, (CVal.ofComplex (n.toInt : ℂ)).1 = some a ∧ a < 0 := by
    rw [AzInt.lt_iff_toInt_lt, AzInt.toInt_zero]
    unfold CVal.ofComplex
    simp
  unfold compoundPrecRound CSpec.compound CSpec.pow
  by_cases h : (z.im.isZero = true ∧ eqIEEE z.re (-AzBigExpFloat.one) = true) ∧ n < 0
  · rw [ite_eq_left (by simpa using h), ite_eq_left ⟨(onePlus_eq_zero_iff z).mpr h.1, hn.mp h.2⟩]
    rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right (fun hc => h ⟨(onePlus_eq_zero_iff z).mp hc.1, hn.mpr hc.2⟩)]
    exact compoundRulePrecRound_eq pRe pIm mRe mIm z n

theorem compound_ofComplex {c : ℂ} (hc : 1 + c ≠ 0) (n : ℤ) :
    CSpec.compound (CVal.ofComplex c) n = CVal.ofComplex ((1 + c) ^ n) := by
  unfold CSpec.compound CSpec.pow
  rw [CSpec.onePlus_ofComplex, ite_eq_right (fun h => hc (CSpec.ofComplex_injective h.1)), powRuleAt_ofComplex false hc,
    Complex.cpow_intCast]

/-- **`(1 + z)^n` is correctly rounded** for a finite `z ≠ −1`. -/
theorem compoundPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0)
    (n : AzInt) : compoundPrecRound z n pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((1 + toComplex z) ^ n.toInt) := by
  rw [compoundPrecRound_eq, toCVal_of_isFinite hz, compound_ofComplex h0]
  rfl

theorem toComplex_intExponent (n : AzInt) : (AzGaussianRat.ofParts n.toAzRat 0).toComplex = (n.toInt : ℂ) := by
  rw [AzGaussianRat.toComplex_ofParts, AzRat.toRat_toAzRat_int, AzRat.toRat_zero]
  apply Complex.ext <;> simp

/-- **`(1 + w)^n`** for all Gaussian rationals `w`. -/
theorem compoundGaussianRatPrecRound_eq (w : AzGaussianRat) (n : AzInt) : compoundGaussianRatPrecRound w n pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.compound (CVal.ofComplex w.toComplex) n.toInt) := by
  rw [compoundGaussianRatPrecRound, gaussianRatPowGaussianRatPrecRound_eq, toComplex_one_add, toComplex_intExponent]
  unfold CSpec.compound
  rw [CSpec.onePlus_ofComplex]

/-- **`(1 + w)^n` is correctly rounded** for a Gaussian rational `w ≠ −1`. -/
theorem compoundGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : 1 + w.toComplex ≠ 0) (n : AzInt) :
    compoundGaussianRatPrecRound w n pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((1 + w.toComplex) ^ n.toInt) := by
  rw [compoundGaussianRatPrecRound_eq, compound_ofComplex h0]
  rfl

end

end Azurite.AzComplexBigExpFloat
