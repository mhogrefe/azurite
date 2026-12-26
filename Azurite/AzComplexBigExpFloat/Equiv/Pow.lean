/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.PowRule

@[expose] public section

/-!
# Correct rounding of `z ^ w`

* `powPrecRound_eq_liftC₂`: for **all** operands `powPrecRound` is the lift of the specification `CSpec.pow`, the rule
  `e^(uL − vθ) (cos (uθ + vL) + i sin (uθ + vL))` in extended real numbers, where a product with a zero factor is `0`.
* `powPrecRound_eq_roundC`: for finite `z ≠ 0` and `w` the result is `z ^ w` in `ℂ` with the two parts correctly rounded,
  independently, in every pair of precisions and modes.
* `powGaussianIntPrecRound_eq_roundC`, `gaussianIntPowPrecRound_eq_roundC`,
  `gaussianIntPowGaussianIntPrecRound_eq_roundC`: the same with Gaussian integers.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The rule -/

theorem angle_coe (φ : ℝ) : CSpec.angle none (some (φ : EReal)) = some φ := by
  simp [CSpec.angle, CSpec.toRadians]

theorem angle_of_ne_fin {a : Option EReal} (h : sumClsE a ≠ .fin) : CSpec.angle none a = none := by
  cases a with
  | none => rfl
  | some a =>
    induction a with
    | top => simp [CSpec.angle]
    | bot => simp [CSpec.angle]
    | coe r => exact absurd (sumClsE_coe r) h

theorem lnAbs_ofComplex {c : ℂ} (hc : c ≠ 0) :
    CSpec.lnAbs false (CVal.ofComplex c) = some ((Real.log ‖c‖ : ℝ) : EReal) := by
  rw [← Complex.log_re]
  exact congrArg Prod.fst (ln_ofComplex hc)

theorem powArg_ofComplex (zn : Bool) {c : ℂ} (hc : c ≠ 0) :
    CSpec.powArg zn (CVal.ofComplex c) = some ((Complex.arg c : ℝ) : EReal) := by
  unfold CSpec.powArg
  rw [ite_eq_right (fun h => hc (CSpec.ofComplex_injective h.2))]
  simp only [CSpec.bind₂, CVal.ofComplex, Option.bind_some, Spec.atan2_coe_coe]

/-- **The rule is the power** for complex numbers `c ≠ 0` and `d`. -/
theorem powRuleAt_ofComplex (zn : Bool) {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    CSpec.powRuleAt zn (CVal.ofComplex c) (CVal.ofComplex d) = CVal.ofComplex (c ^ d) := by
  unfold CSpec.powRuleAt CSpec.powRule
  rw [lnAbs_ofComplex hc, powArg_ofComplex zn hc]
  simp only [CVal.ofComplex, CSpec.mulZ_coe]
  rw [bind₂_sub]
  simp only [CSpec.bind₂, Option.map_some, Option.bind_some, ← EReal.coe_neg, Spec.add_coe_coe, Spec.exp_coe,
    angle_coe]
  unfold CSpec.fromPolar
  simp only [mulTrig_coe]
  have h1 := partOf_cpow false hc d.re d.im
  have h2 := partOf_cpow true hc d.re d.im
  simp only [partOf, cosSin, Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [show (⟨d.re, d.im⟩ : ℂ) = d from rfl] at h1 h2
  rw [h1, h2, sub_eq_add_neg]

theorem fromPolar_one_zero : CSpec.fromPolar ((some (0 : EReal)).bind Spec.exp) (CSpec.angle none (some 0))
    = CVal.ofComplex 1 := by
  have h := Spec.exp_coe 0
  rw [EReal.coe_zero, Real.exp_zero] at h
  have h2 := angle_coe 0
  rw [EReal.coe_zero] at h2
  rw [Option.bind_some, h, h2]
  unfold CSpec.fromPolar
  simp only [mulTrig_coe, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  rfl

theorem add_zero_zero : CSpec.bind₂ Spec.add (some 0) (some 0) = some 0 := Spec.add_zero_left 0

theorem sub_zero_zero : CSpec.bind₂ Spec.sub (some 0) (some 0) = some 0 := by
  rw [bind₂_sub, Option.map_some, neg_zero, add_zero_zero]

/-- `z ^ 0 = 1` for every `z`. -/
theorem powRuleAt_zero (zn : Bool) (z : CVal) :
    CSpec.powRuleAt zn z (CVal.ofComplex 0) = CVal.ofComplex 1 := by
  unfold CSpec.powRuleAt CSpec.powRule
  simp only [CVal.ofComplex, Complex.zero_re, Complex.zero_im, EReal.coe_zero, CSpec.mulZ_zero_left,
    add_zero_zero, sub_zero_zero]
  exact fromPolar_one_zero

/-- `1 ^ w = 1` for every `w`. -/
theorem powRuleAt_one (zn : Bool) (w : CVal) :
    CSpec.powRuleAt zn (CVal.ofComplex 1) w = CVal.ofComplex 1 := by
  unfold CSpec.powRuleAt CSpec.powRule
  rw [lnAbs_ofComplex one_ne_zero, powArg_ofComplex zn one_ne_zero, norm_one, Real.log_one, Complex.arg_one,
    EReal.coe_zero]
  simp only [CSpec.mulZ_zero_right, add_zero_zero, sub_zero_zero]
  exact fromPolar_one_zero

theorem isOne_iff (z : AzComplexBigExpFloat) : isOne z = true ↔ toCVal z = CVal.ofComplex 1 := by
  unfold isOne
  rw [Bool.and_eq_true, eqIEEE_iff]
  constructor
  · rintro ⟨⟨v, h1, h2⟩, h3⟩
    rw [toVal_one'] at h2
    refine Prod.ext (by rw [toCVal, h1, ← h2]; rfl) ?_
    cases hb : z.im <;> rw [hb] at h3 <;> simp [AzBigExpFloat.isZero] at h3
    show z.im.toVal = _
    rw [hb, toVal_zero]; rfl
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine ⟨⟨_, h1, toVal_one'⟩, ?_⟩
    have : clsE z.im.toVal = .zero := by
      rw [show z.im.toVal = _ from h2]
      simp only [CVal.ofComplex, Complex.one_im, EReal.coe_zero, clsE_zero]
    rw [← cls_eq] at this
    cases hb : z.im <;> rw [hb] at this <;> simp [cls] at this
    rfl

theorem clsE_eq_zero {a : Option EReal} (h : clsE a = .zero) : a = some 0 := by
  induction a using kind_cases with
  | h1 => simp [clsE] at h
  | h2 => rw [clsE_top] at h; simp at h
  | h3 => rw [clsE_bot] at h; simp at h
  | h4 => rfl
  | h5 r hr => rw [clsE_pos hr] at h; simp at h
  | h6 r hr => rw [clsE_neg' hr] at h; simp at h

theorem atan2_real (y x : EReal) : ∃ t : ℝ, Spec.atan2 y x = some (t : EReal) := by
  unfold Spec.atan2
  split_ifs <;> exact ⟨_, rfl⟩

theorem powArg_not_inf (zn : Bool) (z : CVal) (s : Bool) : clsE (CSpec.powArg zn z) ≠ .inf s := by
  have k : ∀ t : ℝ, clsE (some (t : EReal)) ≠ .inf s := fun t => by
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [clsE_neg' h]; simp
    · rw [EReal.coe_zero, clsE_zero]; simp
    · rw [clsE_pos h]; simp
  unfold CSpec.powArg
  split_ifs
  · exact k _
  · obtain ⟨z1, z2⟩ := z
    cases z2 with
    | none => simp [CSpec.bind₂, clsE]
    | some y =>
      cases z1 with
      | none => simp [CSpec.bind₂, clsE]
      | some x =>
        obtain ⟨t, ht⟩ := atan2_real y x
        simp only [CSpec.bind₂, Option.bind_some, ht]
        exact k t

theorem powKinds_eq (zn : Bool) (z w : AzComplexBigExpFloat) : powKinds zn z w
    = (sumClsE (CSpec.bind₂ Spec.sub (CSpec.mulZ w.re.toVal (CSpec.lnAbs false (toCVal z)))
        (CSpec.mulZ w.im.toVal (CSpec.powArg zn (toCVal z)))),
      sumClsE (CSpec.bind₂ Spec.add (CSpec.mulZ w.re.toVal (CSpec.powArg zn (toCVal z)))
        (CSpec.mulZ w.im.toVal (CSpec.lnAbs false (toCVal z))))) := by
  have hθ : (if (zn && z.isZero) = true then Cls.fin true
      else cls (AzBigExpFloat.atan2PrecRound z.im z.re 2 .Nearest).1) = clsE (CSpec.powArg zn (toCVal z)) := by
    unfold CSpec.powArg
    by_cases h : zn = true ∧ z.isZero = true
    · rw [ite_eq_left (by simpa using h), ite_eq_left ⟨h.1, (isZero_iff z).mp h.2⟩, clsE_pos Real.pi_pos]
    · rw [ite_eq_right (by simpa using h), ite_eq_right (fun h' => h ⟨h'.1, (isZero_iff z).mpr h'.2⟩),
        atan2PrecRound_eq_liftVal₂]
      exact cls_roundVal _
  unfold powKinds
  dsimp only
  rw [hθ, lnAbsPrecRound_eq, cls_roundVal, cls_eq, cls_eq, bind₂_sub, sumClsE_add, sumClsE_add, clsE_map_neg]
  simp only [clsE_mulZ]

theorem nonfinite_cls {x : AzBigExpFloat} (h : ¬ x.isFinite = true) :
    clsE x.toVal = .nan ∨ ∃ s, clsE x.toVal = .inf s := by
  rw [← cls_eq]
  cases x with
  | nan => exact Or.inl rfl
  | infinity s => exact Or.inr ⟨s, rfl⟩
  | zero => exact absurd rfl h
  | finite => exact absurd rfl h

/-- **The special parts** follow the rule, given the kinds of the logarithm and of the exponent and a direction. -/
theorem powSpecialOf_eq (sn : Bool) {L θ u v : Option EReal} {d : AzBigExpFloat}
    (k1 : ¬ (clsE L = .zero ∧ clsE θ = .zero)) (k2 : ¬ (clsE u = .zero ∧ clsE v = .zero))
    (k3 : clsE L = .nan → clsE θ = .nan) (hθi : ∀ s, clsE θ ≠ .inf s)
    (k5 : (clsE L = .nan ∨ ∃ s, clsE L = .inf s) ∨ (clsE u = .nan ∨ ∃ s, clsE u = .inf s) ∨
      (clsE v = .nan ∨ ∃ s, clsE v = .inf s))
    (hdir' : ∀ φ : ℝ, CSpec.bind₂ Spec.add (CSpec.mulZ u θ) (CSpec.mulZ v L) = some (φ : EReal) →
      ∃ ρ : ℝ, 0 < ρ ∧ d = (roundVal 2 .Nearest (some ((ρ * cosSin sn φ : ℝ) : EReal))).1)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ((powSpecialOf sn (fun _ => d) (sumClsE (CSpec.bind₂ Spec.sub (CSpec.mulZ u L) (CSpec.mulZ v θ)),
        sumClsE (CSpec.bind₂ Spec.add (CSpec.mulZ u θ) (CSpec.mulZ v L))), .eq) : AzBigExpFloat × Ordering)
      = roundVal p mode (CSpec.part sn (CSpec.powRule L θ u v)) := by
  have hnf := kinds_not_fin _ _ _ _ k1 k2 k3 hθi k5
  rw [← clsE_mulZ, ← clsE_mulZ, ← clsE_map_neg, ← sumClsE_add, ← bind₂_sub, ← clsE_mulZ, ← clsE_mulZ,
    ← sumClsE_add] at hnf
  -- the direction
  have hdir : ∀ (n : AzBigExpFloat) (φ : ℝ), n = .infinity true ∨ n = .nan →
      CSpec.bind₂ Spec.add (CSpec.mulZ u (θ))
        (CSpec.mulZ v (L)) = some (φ : EReal) →
      ((polarSpecial n (d), .eq) : AzBigExpFloat × Ordering)
        = roundVal p mode (CSpec.part sn (CSpec.fromPolar n.toVal (some φ))) := fun n φ hn hφ => by
    obtain ⟨ρ, hρ, hd⟩ := hdir' φ hφ
    rw [polarSpecial_eq (by rcases hn with rfl | rfl <;> rfl) hd p mode,
      mulTrig_pos_mul (by rcases hn with rfl | rfl <;> simp) hρ]
    cases sn <;> rfl
  have hinf : roundVal p mode (some ⊤) = (.infinity true, .eq) := roundVal_inf p mode true
  unfold CSpec.powRule
  generalize CSpec.bind₂ Spec.sub (CSpec.mulZ u (L))
    (CSpec.mulZ v (θ)) = A at hnf ⊢
  generalize hΦ : CSpec.bind₂ Spec.add (CSpec.mulZ u (θ))
    (CSpec.mulZ v (L)) = Φ at hnf hdir ⊢
  have nanCase : ∀ r : Option EReal, r ≠ some 0 → r ≠ some ⊤ → r ≠ some ⊥ →
      ((AzBigExpFloat.nan, .eq) : AzBigExpFloat × Ordering)
        = roundVal p mode (CSpec.part sn (CSpec.fromPolar r none)) := fun r h2 h3 h4 => by
    unfold CSpec.fromPolar CSpec.part
    simp only [h2, h3, h4, ↓reduceIte, or_self, ite_self]
    rfl
  cases A with
  | none =>
    rw [show sumClsE none = .nan from rfl, Option.bind_none]
    by_cases hφ : sumClsE Φ = .fin
    · have e := eq_coe_of_sumClsE hφ
      rw [hφ]
      conv_rhs => rw [e, angle_coe]
      exact hdir .nan _ (Or.inr rfl) e
    · rw [angle_of_ne_fin hφ]
      have : ∀ c : SumCls, c ≠ .fin → powSpecialOf sn (fun _ => d) (SumCls.nan, c)
          = AzBigExpFloat.nan := fun c hc => by cases c <;> first | rfl | exact absurd rfl hc
      rw [this _ hφ]
      exact nanCase none (by simp) (by simp) (by simp)
  | some A =>
    induction A with
    | bot =>
      rw [sumClsE_bot, Option.bind_some, show Spec.exp ⊥ = some 0 by simp [Spec.exp]]
      have : CSpec.part sn (CSpec.fromPolar (some 0) (CSpec.angle none Φ)) = some 0 := by
        unfold CSpec.fromPolar CSpec.part CSpec.mulTrig
        cases CSpec.angle none Φ <;> cases sn <;> simp
      rw [this, roundVal_zero]
      rfl
    | top =>
      rw [sumClsE_top, Option.bind_some, show Spec.exp ⊤ = some ⊤ by simp [Spec.exp]]
      by_cases hφ : sumClsE Φ = .fin
      · have e := eq_coe_of_sumClsE hφ
        rw [hφ]
        conv_rhs => rw [e, angle_coe]
        exact hdir (.infinity true) _ (Or.inl rfl) e
      · rw [angle_of_ne_fin hφ]
        have : ∀ c : SumCls, c ≠ .fin → powSpecialOf sn (fun _ => d) (SumCls.inf true, c)
            = if sn then AzBigExpFloat.nan else .infinity true := fun c hc => by
          cases c <;> first | rfl | exact absurd rfl hc
        rw [this _ hφ]
        unfold CSpec.fromPolar CSpec.part
        cases sn
        · simp [hinf]
        · simp
    | coe a =>
      have hφ := hnf (sumClsE_coe a)
      rw [sumClsE_coe, Option.bind_some, Spec.exp_coe, angle_of_ne_fin hφ]
      have : ∀ c : SumCls, c ≠ .fin → powSpecialOf sn (fun _ => d) (SumCls.fin, c)
          = AzBigExpFloat.nan := fun c hc => by cases c <;> first | rfl | exact absurd rfl hc
      rw [this _ hφ]
      refine nanCase _ ?_ (by simp) (by simp)
      rw [Ne, Option.some.injEq, EReal.coe_eq_zero]
      exact (Real.exp_pos a).ne'

/-- **The special parts** follow the rule. -/
theorem powSpecialPart_eq (zn sn : Bool) {z w : AzComplexBigExpFloat} (hw : w.isZero = false)
    (h1 : isOne z = false) (hs : ¬ (z.isFinite = true ∧ z.isZero = false ∧ w.isFinite = true)) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : ((powSpecialPart zn sn z w, .eq) : AzBigExpFloat × Ordering)
      = roundVal p mode (CSpec.part sn (CSpec.powRuleAt zn (toCVal z) (toCVal w))) := by
  have hθi := powArg_not_inf zn (toCVal z)
  -- the kinds of the logarithm
  have hL : z.isFinite = false → clsE (CSpec.lnAbs false (toCVal z)) = .nan ∨
      ∃ s, clsE (CSpec.lnAbs false (toCVal z)) = .inf s := fun h => by
    unfold CSpec.lnAbs
    split_ifs with h' h''
    · exact Or.inr ⟨true, clsE_top⟩
    · rw [(isFin_toCVal z).mp h''] at h; exact absurd h (by simp)
    · exact Or.inl rfl
  have k1 : ¬ (clsE (CSpec.lnAbs false (toCVal z)) = .zero ∧ clsE (CSpec.powArg zn (toCVal z)) = .zero) := by
    rintro ⟨h2, h3⟩
    have hf : z.isFinite = true := by
      by_contra hc
      rcases hL (by simpa using hc) with h | ⟨s, h⟩ <;> rw [h] at h2 <;> simp at h2
    have h0 : toComplex z ≠ 0 := fun h => by
      rw [toCVal_of_isFinite hf, h] at h2
      have := clsE_eq_zero h2
      unfold CSpec.lnAbs at this
      rw [ite_eq_right (CSpec.not_isInf_ofComplex 0), ite_eq_left (CSpec.isFin_ofComplex 0),
        CSpec.val_ofComplex] at this
      simp [CSpec.halfLog, lnS] at this
    rw [toCVal_of_isFinite hf] at h2 h3
    rw [lnAbs_ofComplex h0] at h2
    rw [powArg_ofComplex zn h0] at h3
    have e1 := clsE_eq_zero h2
    have e2 := clsE_eq_zero h3
    rw [Option.some.injEq, EReal.coe_eq_zero] at e1 e2
    have e : Complex.log (toComplex z) = 0 :=
      Complex.ext (by rw [Complex.log_re, e1]; rfl) (by rw [Complex.log_im, e2]; rfl)
    have : toComplex z = 1 := by rw [← Complex.exp_log h0, e, Complex.exp_zero]
    rw [(isOne_iff z).mpr (by rw [toCVal_of_isFinite hf, this])] at h1
    exact Bool.false_ne_true h1.symm
  have k2 : ¬ (clsE w.re.toVal = .zero ∧ clsE w.im.toVal = .zero) := by
    rintro ⟨h2, h3⟩
    rw [(isZero_iff w).mpr (Prod.ext (clsE_eq_zero h2) (clsE_eq_zero h3))] at hw
    exact Bool.false_ne_true hw.symm
  have k3 : clsE (CSpec.lnAbs false (toCVal z)) = .nan → clsE (CSpec.powArg zn (toCVal z)) = .nan := by
    intro h
    have hz : z.isZero = false := by
      by_contra hc
      have hc' : z.isZero = true := by simpa using hc
      rw [(isZero_iff z).mp hc'] at h
      unfold CSpec.lnAbs at h
      rw [ite_eq_right (CSpec.not_isInf_ofComplex 0), ite_eq_left (CSpec.isFin_ofComplex 0),
        CSpec.val_ofComplex] at h
      simp [CSpec.halfLog, lnS, clsE_bot] at h
    have hi : ¬ z.isInfinite = true := fun hc => by
      unfold CSpec.lnAbs at h
      rw [ite_eq_left ((isInf_toCVal z).mpr hc), clsE_top] at h
      simp at h
    have hf : ¬ z.isFinite = true := fun hc => by
      have h0 : toComplex z ≠ 0 := fun h' => by rw [(toComplex_eq_zero hc).mp h'] at hz; simp at hz
      rw [toCVal_of_isFinite hc, lnAbs_ofComplex h0] at h
      simp [clsE] at h
      split_ifs at h
    rw [powArg_of_not_isZero zn hz]
    unfold isInfinite at hi
    unfold isFinite at hf
    cases hre : z.re <;> cases him : z.im <;> rw [hre, him] at hi hf <;>
      simp_all [AzBigExpFloat.isInfinite, AzBigExpFloat.isFinite, CSpec.bind₂, clsE]
  have k5 : (clsE (CSpec.lnAbs false (toCVal z)) = .nan ∨ ∃ s, clsE (CSpec.lnAbs false (toCVal z)) = .inf s) ∨
      (clsE w.re.toVal = .nan ∨ ∃ s, clsE w.re.toVal = .inf s) ∨
      (clsE w.im.toVal = .nan ∨ ∃ s, clsE w.im.toVal = .inf s) := by
    by_cases hf : z.isFinite = true
    · by_cases h0 : z.isZero = true
      · refine Or.inl (Or.inr ⟨false, ?_⟩)
        rw [(isZero_iff z).mp h0]
        unfold CSpec.lnAbs
        rw [ite_eq_right (CSpec.not_isInf_ofComplex 0), ite_eq_left (CSpec.isFin_ofComplex 0),
          CSpec.val_ofComplex]
        simp [CSpec.halfLog, lnS, clsE_bot]
      · have hwf : ¬ w.isFinite = true := fun h => hs ⟨hf, by simpa using h0, h⟩
        rw [isFinite_iff, not_and_or] at hwf
        exact Or.inr (hwf.imp nonfinite_cls nonfinite_cls)
    · exact Or.inl (hL (by simpa using hf))
  unfold powSpecialPart
  rw [powKinds_eq]
  exact powSpecialOf_eq sn k1 k2 k3 hθi k5 (fun φ hφ => powDirPart_spec zn sn z w hφ hθi) p mode

/-! ### The functions -/

theorem part_ofComplex (sn : Bool) (c : ℂ) :
    CSpec.part sn (CVal.ofComplex c) = some ((partOf sn c : ℝ) : EReal) := by
  cases sn <;> rfl

theorem isZero_false_iff {z : AzComplexBigExpFloat} (hz : z.isFinite = true) : z.isZero = false ↔ toComplex z ≠ 0 := by
  rw [Ne, toComplex_eq_zero hz, Bool.not_eq_true]

/-- **Every part follows the rule**, for all operands. -/
theorem powPart_eq (zn sn : Bool) (z w : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powPart zn sn z w p mode
      = roundVal p mode (CSpec.part sn (CSpec.powRuleAt zn (toCVal z) (toCVal w))) := by
  have hone : (if sn then (.zero, .eq) else AzBigExpFloat.setPrecRound .one p mode)
      = roundVal p mode (CSpec.part sn (CVal.ofComplex 1)) := by
    cases sn
    · exact setPrecRound_eq_roundVal toVal_one' p mode
    · show (AzBigExpFloat.zero, Ordering.eq) = roundVal p mode (some ((0 : ℝ) : EReal))
      rw [EReal.coe_zero, roundVal_zero]
  unfold powPart
  split_ifs with h h2 h3
  · rw [ite_eq_left h2] at hone
    rw [hone]
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · rw [(isZero_iff w).mp h, powRuleAt_zero]
    · rw [(isOne_iff z).mp h, powRuleAt_one]
  · rw [ite_eq_right h2] at hone
    rw [hone]
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · rw [(isZero_iff w).mp h, powRuleAt_zero]
    · rw [(isOne_iff z).mp h, powRuleAt_one]
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    have h0 := (isZero_false_iff h3.1.1).mp h3.1.2
    rw [powFinitePart_eq sn h3.1.1 h0 h3.2, toCVal_of_isFinite h3.1.1, toCVal_of_isFinite h3.2,
      powRuleAt_ofComplex zn h0, part_ofComplex]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    exact powSpecialPart_eq zn sn h.1 h.2 (fun hc => h3 (by rw [hc.1, hc.2.1, hc.2.2]; rfl)) p mode

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem powRulePrecRound_eq (zn : Bool) (z w : AzComplexBigExpFloat) : powRulePrecRound zn z w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.powRuleAt zn (toCVal z) (toCVal w)) := by
  unfold powRulePrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), powPart_eq, powPart_eq]
  rfl

theorem isNegative_iff_toVal (x : AzBigExpFloat) : x.isNegative = true ↔ ∃ a, x.toVal = some a ∧ a < 0 := by
  have h := cls_eq x
  constructor
  · intro hx
    cases x with
    | nan => simp [AzBigExpFloat.isNegative] at hx
    | infinity s =>
      cases s
      · exact ⟨⊥, rfl, EReal.bot_lt_zero⟩
      · simp [AzBigExpFloat.isNegative] at hx
    | zero => simp [AzBigExpFloat.isNegative] at hx
    | finite s e q m hv =>
      have hf := toVal_of_isFinite (x := .finite s e q m hv) rfl
      exact ⟨_, hf, by exact_mod_cast (toVal_sign_of_isNegative hf).1 hx⟩
  · rintro ⟨a, h1, h2⟩
    by_contra hx
    cases x with
    | nan => simp at h1
    | infinity s =>
      cases s
      · simp [AzBigExpFloat.isNegative] at hx
      · simp only [toVal_infinity, ↓reduceIte, Option.some.injEq] at h1
        rw [← h1] at h2; exact absurd h2 (by simp)
    | zero => rw [toVal_zero, Option.some.injEq] at h1; rw [← h1] at h2; exact lt_irrefl _ h2
    | finite s e q m hv =>
      have hf := toVal_of_isFinite (x := .finite s e q m hv) rfl
      have := (toVal_sign_of_isNegative hf).2 (by simpa using hx)
      rw [hf, Option.some.injEq] at h1
      rw [← h1] at h2
      exact absurd h2 (not_lt.mpr (by exact_mod_cast this))

/-- **`z ^ w`** is the lift of `CSpec.pow`, for all operands. -/
theorem powPrecRound_eq_liftC₂ (z w : AzComplexBigExpFloat) :
    powPrecRound z w pRe pIm mRe mIm = liftC₂ CSpec.pow z w pRe pIm mRe mIm := by
  unfold powPrecRound liftC₂ CSpec.pow
  by_cases h : z.isZero = true ∧ w.re.isNegative = true
  · rw [ite_eq_left (by simpa using h), ite_eq_left ⟨(isZero_iff z).mp h.1, (isNegative_iff_toVal _).mp h.2⟩]
    rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right (fun h' => h ⟨(isZero_iff z).mpr h'.1, (isNegative_iff_toVal _).mpr h'.2⟩)]
    exact powRulePrecRound_eq pRe pIm mRe mIm false z w

/-- **`z ^ w` is correctly rounded.** -/
theorem powPrecRound_eq_roundC {z w : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0)
    (hw : w.isFinite = true) :
    powPrecRound z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z ^ toComplex w) := by
  rw [powPrecRound_eq_liftC₂]
  refine liftC₂_finite (g := fun a b => a ^ b) hz hw ?_ pRe pIm mRe mIm
  unfold CSpec.pow
  rw [ite_eq_right (fun h => h0 (CSpec.ofComplex_injective h.1)), powRuleAt_ofComplex false h0]

/-! ### Gaussian integers -/

theorem ofAzGaussianInt_spec (n : AzGaussianInt) : (ofAzGaussianInt n).isFinite = true ∧
    toComplex (ofAzGaussianInt n) = ⟨n.re.toInt, n.im.toInt⟩ :=
  ⟨(isFinite_iff _).mpr ⟨isFinite_of_toVal_coe (toVal_ofAzInt n.re), isFinite_of_toVal_coe (toVal_ofAzInt n.im)⟩,
    Complex.ext (fval_of_toVal_coe (toVal_ofAzInt n.re)) (fval_of_toVal_coe (toVal_ofAzInt n.im))⟩

/-- **`z ^ n` is correctly rounded** for a Gaussian integer `n`. -/
theorem powGaussianIntPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true)
    (h0 : toComplex z ≠ 0) (n : AzGaussianInt) : powGaussianIntPrecRound z n pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z ^ (⟨n.re.toInt, n.im.toInt⟩ : ℂ)) := by
  unfold powGaussianIntPrecRound
  rw [powPrecRound_eq_roundC _ _ _ _ hz h0 (ofAzGaussianInt_spec n).1, (ofAzGaussianInt_spec n).2]

/-- **`n ^ w` is correctly rounded** for a Gaussian integer `n ≠ 0`. -/
theorem gaussianIntPowPrecRound_eq_roundC {n : AzGaussianInt} (h0 : (⟨n.re.toInt, n.im.toInt⟩ : ℂ) ≠ 0)
    {w : AzComplexBigExpFloat} (hw : w.isFinite = true) : gaussianIntPowPrecRound n w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm ((⟨n.re.toInt, n.im.toInt⟩ : ℂ) ^ toComplex w) := by
  unfold gaussianIntPowPrecRound
  rw [powPrecRound_eq_roundC _ _ _ _ (ofAzGaussianInt_spec n).1 (by rw [(ofAzGaussianInt_spec n).2]; exact h0) hw,
    (ofAzGaussianInt_spec n).2]

/-- **`m ^ n` is correctly rounded** for Gaussian integers `m ≠ 0` and `n`. -/
theorem gaussianIntPowGaussianIntPrecRound_eq_roundC {m : AzGaussianInt}
    (h0 : (⟨m.re.toInt, m.im.toInt⟩ : ℂ) ≠ 0) (n : AzGaussianInt) :
    gaussianIntPowGaussianIntPrecRound m n pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm ((⟨m.re.toInt, m.im.toInt⟩ : ℂ) ^ (⟨n.re.toInt, n.im.toInt⟩ : ℂ)) :=
  (gaussianIntPowPrecRound_eq_roundC pRe pIm mRe mIm h0 (ofAzGaussianInt_spec n).1).trans
    (by rw [(ofAzGaussianInt_spec n).2])

end

end Azurite.AzComplexBigExpFloat
