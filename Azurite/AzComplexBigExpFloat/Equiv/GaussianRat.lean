/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Arith
public import Azurite.AzBigExpFloat.Equiv.SumDiv
public import Azurite.AzBigExpFloat.Equiv.AddSubRat
public import Azurite.AzBigExpFloat.Equiv.DirectedRounding
public import Azurite.AzBigExpFloat.Equiv.SqrtRat
public import Azurite.AzBigExpFloat.Equiv.Atan2Rat
public import Azurite.AzGaussianRat.Equiv.Arith
public import Azurite.AzGaussianRat.Equiv.Parts
public import Azurite.AzGaussianRat.Equiv.Unary
public import Azurite.AzNat.Equiv.LogBase2

@[expose] public section

/-!
# Correctness of the operations of complex floats with Gaussian rationals

`AzGaussianRat.toComplex w` is the value of `w` in `ℂ`.  For **all** `z` (infinities and `NaN`s
included) each operation is the lift of the specification of the corresponding operation of two
complex floats, at the exact value of `w`: `addGaussianRatPrecRound_eq_liftC`,
`subGaussianRatPrecRound_eq_liftC`, `mulGaussianRatPrecRound_eq_liftC`,
`divGaussianRatPrecRound_eq_liftC`, `gaussianRatDivPrecRound_eq_liftC`,
`addMulGaussianRatPrecRound_eq_liftC₂`, `subMulGaussianRatPrecRound_eq_liftC₂`.  For finite operands
this is the correct rounding of the operation of `ℂ` (`…_eq_roundC`).
-/

namespace Azurite

/-- The value of a Gaussian rational in `ℂ`. -/
noncomputable def AzGaussianRat.toComplex (w : AzGaussianRat) : ℂ :=
  ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩

namespace AzComplexBigExpFloat

open AzBigExpFloat

/-! ### Specifications of the fused operations, and scaling -/

namespace CSpec

/-- `u + v·w`, part by part; infinite products are not recovered. -/
noncomputable def addMul (u v w : CVal) : CVal :=
  (bind₂ Spec.add u.1 (bind₄ Spec.mulSubMul v.1 w.1 v.2 w.2),
    bind₂ Spec.add u.2 (bind₄ Spec.mulAddMul v.1 w.2 v.2 w.1))

/-- `u − v·w`, part by part; infinite products are not recovered. -/
noncomputable def subMul (u v w : CVal) : CVal :=
  (bind₂ Spec.sub u.1 (bind₄ Spec.mulSubMul v.1 w.1 v.2 w.2),
    bind₂ Spec.sub u.2 (bind₄ Spec.mulAddMul v.1 w.2 v.2 w.1))

theorem infReal_mul_pos (x : ℝ) {d : ℝ} (hd : 0 < d) : infReal (x * d) = infReal x := by
  unfold infReal
  simp only [mul_pos_iff_of_pos_right hd, mul_neg_iff, hd, hd.not_gt, and_true, and_false,
    false_or]

theorem infMul_mul_pos (c : ℂ) {d : ℝ} (hd : 0 < d) : infMul (c * (d : ℂ)) = infMul c := by
  unfold infMul
  rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_zero,
    sub_zero, zero_add, infReal_mul_pos _ hd, infReal_mul_pos _ hd]

open Classical in
/-- The quotient of a value that is not finite by a nonzero complex number. -/
theorem div_of_not_isFin {v : CVal} (hv : ¬ IsFin v) {c : ℂ} (hc : c ≠ 0) :
    div v (CVal.ofComplex c)
      = if IsInf v then mul v (CVal.ofComplex ((starRingEnd ℂ) c)) else (none, none) := by
  unfold div
  rw [ite_eq_right (fun h => hc (ofComplex_injective h)), ite_eq_right (fun h => hv h.1),
    val_ofComplex]
  by_cases hi : IsInf v
  · rw [ite_eq_left ⟨hi, isFin_ofComplex c⟩, ite_eq_left hi]
  · rw [ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hv h.1), ite_eq_right hi]

open Classical in
/-- The quotient of a complex number by a value that is not finite. -/
theorem div_ofComplex_of_not_isFin (c : ℂ) {v : CVal} (hv : ¬ IsFin v) :
    div (CVal.ofComplex c) v = if IsInf v then CVal.ofComplex 0 else (none, none) := by
  unfold div
  rw [ite_eq_right (fun h => hv ⟨0, h⟩), ite_eq_right (fun h => hv h.2),
    ite_eq_right (fun h => hv h.2)]
  by_cases hi : IsInf v
  · rw [ite_eq_left ⟨isFin_ofComplex c, hi⟩, ite_eq_left hi]
  · rw [ite_eq_right (fun h => hi h.2), ite_eq_right hi]

theorem annexG_ofComplex (c : ℂ) : annexG (CVal.ofComplex c) = c := by
  rw [annexG, ite_eq_right (not_isInf_ofComplex c), val_ofComplex]

end CSpec

section Scaling

variable {d : ℝ} (hd : 0 < d)
include hd

theorem div_pos_eq (a : EReal) : Spec.div a (d : EReal) = some (a / (d : EReal)) := by
  unfold Spec.div
  rw [ite_eq_right (by simp [hd.ne'])]

theorem ereal_top_div : (⊤ : EReal) / (d : EReal) = ⊤ :=
  EReal.top_div_of_pos_ne_top (by exact_mod_cast hd) (EReal.coe_ne_top d)

theorem ereal_bot_div : (⊥ : EReal) / (d : EReal) = ⊥ :=
  EReal.bot_div_of_pos_ne_top (by exact_mod_cast hd) (EReal.coe_ne_top d)

theorem spec_add_div (a b : EReal) : (Spec.add a b).bind (fun s => Spec.div s (d : EReal))
    = Spec.add (a / (d : EReal)) (b / (d : EReal)) := by
  have ht := ereal_top_div hd
  have hb := ereal_bot_div hd
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp only [ht, hb, ← EReal.coe_div, Spec.add_top_top, Spec.add_bot_bot, Spec.add_top_bot,
      Spec.add_bot_top, Spec.add_top_coe, Spec.add_coe_top, Spec.add_bot_coe, Spec.add_coe_bot,
      Spec.add_coe_coe, Option.bind_some, Option.bind_none, div_pos_eq hd, add_div]

theorem spec_mul_div (a : EReal) (n : ℝ) :
    (Spec.mul a (n : EReal)).bind (fun s => Spec.div s (d : EReal))
      = Spec.mul a ((n / d : ℝ) : EReal) := by
  have ht := ereal_top_div hd
  have hb := ereal_bot_div hd
  have key : ∀ s : Bool, (Spec.mul (if s then ⊤ else ⊥) (n : EReal)).bind
      (fun s => Spec.div s (d : EReal)) = Spec.mul (if s then ⊤ else ⊥) ((n / d : ℝ) : EReal) := by
    intro s
    by_cases hn : n = 0
    · subst hn
      rw [zero_div]
      cases s <;> simp [Spec.mul]
    · rw [Spec.mul_inf_coe s n hn, Spec.mul_inf_coe s _ (div_ne_zero hn hd.ne'), Option.bind_some,
        div_pos_eq hd]
      simp only [div_pos_iff_of_pos_right hd]
      split_ifs <;> simp only [ht, hb]
  induction a using EReal.rec with
  | bot => exact key false
  | top => exact key true
  | coe r =>
    rw [Spec.mul_coe_coe, Spec.mul_coe_coe, Option.bind_some, div_pos_eq hd, ← EReal.coe_div,
      mul_div_assoc]

theorem bind_add_div (P Q : Option EReal) :
    (P.bind fun x => Q.bind fun y => Spec.add x y).bind (fun s => Spec.div s (d : EReal))
      = (P.bind fun s => Spec.div s (d : EReal)).bind fun x =>
        (Q.bind fun s => Spec.div s (d : EReal)).bind fun y => Spec.add x y := by
  cases P with
  | none => rfl
  | some a =>
    cases Q with
    | none => simp [div_pos_eq hd]
    | some b =>
      simp only [Option.bind_some, spec_add_div hd]
      simp only [div_pos_eq hd, Option.bind_some]

theorem map_neg_div (Q : Option EReal) :
    (Q.map fun y => -y).bind (fun s => Spec.div s (d : EReal))
      = (Q.bind fun s => Spec.div s (d : EReal)).map fun y => -y := by
  cases Q with
  | none => rfl
  | some b => simp [div_pos_eq hd, div_eq_mul_inv]

theorem mul_div_self (P : Option EReal) :
    (P.bind fun a => Spec.mul a (d : EReal)).bind (fun s => Spec.div s (d : EReal)) = P := by
  cases P with
  | none => rfl
  | some a =>
    rw [Option.bind_some, spec_mul_div hd, div_self hd.ne']
    unfold Spec.mul
    rw [EReal.coe_one, mul_one, ite_eq_right]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h.elim (EReal.coe_ne_top 1) (EReal.coe_ne_bot 1)
    · exact one_ne_zero h

end Scaling

theorem bind_add_neg (P Q : Option EReal) :
    (P.bind fun x => (Q.map fun y => -y).bind fun y => Spec.add x y)
      = P.bind fun x => Q.bind fun y => Spec.sub x y := by
  cases P <;> cases Q <;> rfl

theorem spec_add_neg_neg (a b : EReal) :
    Spec.add (-a) (-b) = (Spec.add a b).map fun y => -y := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp only [EReal.neg_top, EReal.neg_bot, ← EReal.coe_neg, Spec.add_top_top, Spec.add_bot_bot,
      Spec.add_top_bot, Spec.add_bot_top, Spec.add_top_coe, Spec.add_coe_top, Spec.add_bot_coe,
      Spec.add_coe_bot, Spec.add_coe_coe, Option.map_some, Option.map_none, neg_add]

theorem bind_neg_add_neg (P Q : Option EReal) :
    ((P.map fun y => -y).bind fun x => (Q.map fun y => -y).bind fun y => Spec.add x y)
      = (P.bind fun x => Q.bind fun y => Spec.add x y).map fun y => -y := by
  cases P <;> cases Q <;> simp [spec_add_neg_neg]

theorem bind_neg_add (P Q : Option EReal) :
    ((P.map fun y => -y).bind fun x => Q.bind fun y => Spec.add x y)
      = (P.bind fun x => Q.bind fun y => Spec.sub x y).map fun y => -y := by
  cases P with
  | none => rfl
  | some a =>
    cases Q with
    | none => rfl
    | some b =>
      have := spec_add_neg_neg a (-b)
      rw [neg_neg] at this
      simpa [Spec.sub] using this

theorem spec_sum_cons (x : AzBigExpFloat) (l : List AzBigExpFloat) :
    Spec.sum (x :: l) = x.toVal.bind fun a => (Spec.sum l).bind fun b => Spec.add a b := rfl

theorem spec_sum_singleton (x : AzBigExpFloat) : Spec.sum [x] = x.toVal := by
  rw [spec_sum_cons]
  cases x.toVal <;> simp [Spec.sum, Spec.add_zero_right]

/-! ### The value of a Gaussian rational -/

theorem isFinite_ofAzInt (n : AzInt) : (ofAzInt n).isFinite = true :=
  isFinite_of_toVal_coe (toVal_ofAzInt n)

theorem fval_ofAzInt (n : AzInt) : fval (ofAzInt n) = n.toInt :=
  fval_of_toVal_coe (toVal_ofAzInt n)

theorem isFinite_ofAzGaussianInt (n : AzGaussianInt) : (ofAzGaussianInt n).isFinite = true :=
  (isFinite_iff _).mpr ⟨isFinite_ofAzInt _, isFinite_ofAzInt _⟩

/-- **The conversion of a Gaussian integer is exact.** -/
theorem toComplex_ofAzGaussianInt (n : AzGaussianInt) :
    toComplex (ofAzGaussianInt n) = ⟨(n.re.toInt : ℝ), (n.im.toInt : ℝ)⟩ :=
  Complex.ext (fval_ofAzInt _) (fval_ofAzInt _)

variable (w : AzGaussianRat)

theorem den_pos : (0 : ℝ) < w.den.toNat := by
  exact_mod_cast Nat.pos_of_ne_zero w.den_toNat_ne_zero

theorem toComplex_re_eq : w.toComplex.re = (w.num.re.toInt : ℝ) / w.den.toNat := by
  show ((AzRat.toRat w.re : ℚ) : ℝ) = _
  rw [AzGaussianRat.toRat_re, AzGaussianRat.toGaussianRat_re]
  push_cast; rfl

theorem toComplex_im_eq : w.toComplex.im = (w.num.im.toInt : ℝ) / w.den.toNat := by
  show ((AzRat.toRat w.im : ℚ) : ℝ) = _
  rw [AzGaussianRat.toRat_im, AzGaussianRat.toGaussianRat_im]
  push_cast; rfl

theorem toComplex_num : toComplex (ofAzGaussianInt w.num) = w.toComplex * ((w.den.toNat : ℝ) : ℂ) := by
  have hd := (den_pos w).ne'
  rw [toComplex_ofAzGaussianInt]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, toComplex_re_eq,
      div_mul_cancel₀ _ hd]
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, toComplex_im_eq,
      div_mul_cancel₀ _ hd]

theorem toComplex_eq_zero_iff : w.toComplex = 0 ↔ w = 0 := by
  constructor
  · intro h
    apply AzGaussianRat.ext_iff_parts.mpr
    have h1 : ((AzRat.toRat w.re : ℚ) : ℝ) = 0 := congrArg Complex.re h
    have h2 : ((AzRat.toRat w.im : ℚ) : ℝ) = 0 := congrArg Complex.im h
    constructor <;> apply AzRat.toRat_injective
    · rw [AzGaussianRat.toRat_re 0, AzGaussianRat.toGaussianRat_zero]; exact_mod_cast h1
    · rw [AzGaussianRat.toRat_im 0, AzGaussianRat.toGaussianRat_zero]; exact_mod_cast h2
  · rintro rfl
    apply Complex.ext
    · show ((AzRat.toRat (AzGaussianRat.re 0) : ℚ) : ℝ) = 0
      rw [AzGaussianRat.toRat_re, AzGaussianRat.toGaussianRat_zero]; simp
    · show ((AzRat.toRat (AzGaussianRat.im 0) : ℚ) : ℝ) = 0
      rw [AzGaussianRat.toRat_im, AzGaussianRat.toGaussianRat_zero]; simp

theorem toComplex_inv : (w⁻¹).toComplex = w.toComplex⁻¹ := by
  have hre : (w⁻¹).toComplex.re = (((w.toGaussianRat)⁻¹).re : ℝ) := by
    show ((AzRat.toRat (w⁻¹).re : ℚ) : ℝ) = _
    rw [AzGaussianRat.toRat_re, AzGaussianRat.toGaussianRat_inv]
  have him : (w⁻¹).toComplex.im = (((w.toGaussianRat)⁻¹).im : ℝ) := by
    show ((AzRat.toRat (w⁻¹).im : ℚ) : ℝ) = _
    rw [AzGaussianRat.toRat_im, AzGaussianRat.toGaussianRat_inv]
  by_cases h0 : w = 0
  · subst h0
    rw [(toComplex_eq_zero_iff 0).mpr rfl, inv_zero]
    apply Complex.ext
    · rw [hre, AzGaussianRat.toGaussianRat_zero, inv_zero]; simp
    · rw [him, AzGaussianRat.toGaussianRat_zero, inv_zero]; simp
  · have hg : w.toGaussianRat ≠ 0 := fun h => h0 (AzGaussianRat.toGaussianRat_injective
      (h.trans AzGaussianRat.toGaussianRat_zero.symm))
    have h1 := mul_inv_cancel₀ hg
    have hx : w.toComplex.re = (w.toGaussianRat.re : ℝ) := by
      show ((AzRat.toRat w.re : ℚ) : ℝ) = _
      rw [AzGaussianRat.toRat_re]
    have hy : w.toComplex.im = (w.toGaussianRat.im : ℝ) := by
      show ((AzRat.toRat w.im : ℚ) : ℝ) = _
      rw [AzGaussianRat.toRat_im]
    refine eq_inv_of_mul_eq_one_right (Complex.ext ?_ ?_)
    · rw [Complex.mul_re, hx, hy, hre, him]
      have := congrArg QuadraticAlgebra.re h1
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one] at this
      rw [Complex.one_re]
      have h2 : ((w.toGaussianRat.re * (w.toGaussianRat⁻¹).re
        + -1 * w.toGaussianRat.im * (w.toGaussianRat⁻¹).im : ℚ) : ℝ) = ((1 : ℚ) : ℝ) :=
        congrArg _ this
      push_cast at h2
      linarith
    · rw [Complex.mul_im, hx, hy, hre, him]
      have := congrArg QuadraticAlgebra.im h1
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one] at this
      rw [Complex.one_im]
      have h2 := congrArg (fun q : ℚ => (q : ℝ)) this
      push_cast at h2
      linarith

theorem toComplex_conj : w.conj.toComplex = (starRingEnd ℂ) w.toComplex := by
  apply Complex.ext
  · rw [Complex.conj_re, toComplex_re_eq, toComplex_re_eq]; rfl
  · rw [Complex.conj_im, toComplex_im_eq, toComplex_im_eq, neg_div',
      show w.conj.num.im = -w.num.im from rfl, AzInt.toInt_neg, Int.cast_neg]
    rfl

/-! ### Sums and differences -/

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)
  (x z : AzComplexBigExpFloat)

/-- **`z + w`** is correctly rounded. -/
theorem addGaussianRatPrecRound_eq_liftC : addGaussianRatPrecRound z w pRe pIm mRe mIm
    = liftC (fun v => CSpec.add v (CVal.ofComplex w.toComplex)) z pRe pIm mRe mIm := by
  unfold addGaussianRatPrecRound
  rw [addRatPrecRound_eq_liftVal, addRatPrecRound_eq_liftVal]
  rfl

/-- **`z − w`** is correctly rounded. -/
theorem subGaussianRatPrecRound_eq_liftC : subGaussianRatPrecRound z w pRe pIm mRe mIm
    = liftC (fun v => CSpec.sub v (CVal.ofComplex w.toComplex)) z pRe pIm mRe mIm := by
  unfold subGaussianRatPrecRound
  rw [subRatPrecRound_eq_liftVal, subRatPrecRound_eq_liftVal]
  rfl

/-! ### Products -/

theorem toVal_exactMul_ofAzInt (a : AzBigExpFloat) (n : AzInt) :
    (exactMul a (ofAzInt n)).toVal = a.toVal.bind fun a => Spec.mul a ((n.toInt : ℝ) : EReal) := by
  rw [toVal_exactMul, toVal_ofAzInt]
  rfl

theorem toVal_exactMul_ofAzNat (a : AzBigExpFloat) (n : AzNat) :
    (exactMul a (ofAzNat n)).toVal = a.toVal.bind fun a => Spec.mul a ((n.toNat : ℝ) : EReal) := by
  rw [toVal_exactMul, toVal_ofAzNat]
  rfl

theorem exactMul_div {d : ℝ} (hd : 0 < d) (a : AzBigExpFloat) (n : AzInt) :
    ((exactMul a (ofAzInt n)).toVal.bind fun s => Spec.div s (d : EReal))
      = a.toVal.bind fun a => Spec.mul a ((n.toInt / d : ℝ) : EReal) := by
  rw [toVal_exactMul_ofAzInt]
  cases a.toVal with
  | none => rfl
  | some a => exact spec_mul_div hd a _

theorem bind₄_mulSubMul (a b : Option EReal) (c e : ℝ) :
    ((a.bind fun a => Spec.mul a (c : EReal)).bind fun x =>
      (b.bind fun b => Spec.mul b (e : EReal)).bind fun y => Spec.sub x y)
      = CSpec.bind₄ Spec.mulSubMul a (some (c : EReal)) b (some (e : EReal)) := by
  cases a <;> cases b <;> simp [CSpec.bind₄, Spec.mulSubMul]

theorem bind₄_mulAddMul (a b : Option EReal) (c e : ℝ) :
    ((a.bind fun a => Spec.mul a (c : EReal)).bind fun x =>
      (b.bind fun b => Spec.mul b (e : EReal)).bind fun y => Spec.add x y)
      = CSpec.bind₄ Spec.mulAddMul a (some (c : EReal)) b (some (e : EReal)) := by
  cases a <;> cases b <;> simp [CSpec.bind₄, Spec.mulAddMul]

theorem sum_sub_div {d : ℝ} (hd : 0 < d) (a b : AzBigExpFloat) (n m : AzInt) :
    ((Spec.sum [exactMul a (ofAzInt n), -exactMul b (ofAzInt m)]).bind
      fun s => Spec.div s (d : EReal))
      = CSpec.bind₄ Spec.mulSubMul a.toVal (some ((n.toInt / d : ℝ) : EReal)) b.toVal
        (some ((m.toInt / d : ℝ) : EReal)) := by
  rw [spec_sum_cons, spec_sum_singleton, bind_add_div hd, toVal_neg, map_neg_div hd,
    exactMul_div hd, exactMul_div hd, bind_add_neg, bind₄_mulSubMul]

theorem sum_add_div {d : ℝ} (hd : 0 < d) (a b : AzBigExpFloat) (n m : AzInt) :
    ((Spec.sum [exactMul a (ofAzInt n), exactMul b (ofAzInt m)]).bind
      fun s => Spec.div s (d : EReal))
      = CSpec.bind₄ Spec.mulAddMul a.toVal (some ((n.toInt / d : ℝ) : EReal)) b.toVal
        (some ((m.toInt / d : ℝ) : EReal)) := by
  rw [spec_sum_cons, spec_sum_singleton, bind_add_div hd, exactMul_div hd, exactMul_div hd,
    bind₄_mulAddMul]

theorem sumDiv_den (xs : List AzBigExpFloat) :
    sumDivPrecRound xs (ofAzNat w.den) p mode
      = roundVal p mode ((Spec.sum xs).bind fun s => Spec.div s ((w.den.toNat : ℝ) : EReal)) := by
  have h := toVal_ofAzNat w.den
  have hv := fval_of_toVal_coe h
  rw [sumDivPrecRound_eq xs (isFinite_of_toVal_coe h) (by rw [hv]; exact den_pos w), hv]

theorem ofComplex_toComplex : CVal.ofComplex w.toComplex
    = (some ((w.num.re.toInt / w.den.toNat : ℝ) : EReal),
      some ((w.num.im.toInt / w.den.toNat : ℝ) : EReal)) := by
  rw [CVal.ofComplex, toComplex_re_eq, toComplex_im_eq]

/-- **`z · w`** is the lift of the product, for all `z`. -/
theorem mulGaussianRatPrecRound_eq_liftC : mulGaussianRatPrecRound z w pRe pIm mRe mIm
    = liftC (fun v => CSpec.mul v (CVal.ofComplex w.toComplex)) z pRe pIm mRe mIm := by
  have hd := den_pos w
  unfold mulGaussianRatPrecRound liftC CSpec.mul
  dsimp only
  have hr : pair (sumDivPrecRound [exactMul z.re (ofAzGaussianInt w.num).re,
        -exactMul z.im (ofAzGaussianInt w.num).im] (ofAzNat w.den) pRe mRe)
      (sumDivPrecRound [exactMul z.re (ofAzGaussianInt w.num).im,
        exactMul z.im (ofAzGaussianInt w.num).re] (ofAzNat w.den) pIm mIm)
      = roundCVal pRe pIm mRe mIm
        (CSpec.bind₄ Spec.mulSubMul (toCVal z).1 (CVal.ofComplex w.toComplex).1 (toCVal z).2
            (CVal.ofComplex w.toComplex).2,
          CSpec.bind₄ Spec.mulAddMul (toCVal z).1 (CVal.ofComplex w.toComplex).2 (toCVal z).2
            (CVal.ofComplex w.toComplex).1) := by
    rw [sumDiv_den, sumDiv_den, ofComplex_toComplex]
    simp only [ofAzGaussianInt, sum_sub_div hd, sum_add_div hd]
    rfl
  rw [hr]
  generalize (CSpec.bind₄ Spec.mulSubMul (toCVal z).1 (CVal.ofComplex w.toComplex).1 (toCVal z).2
            (CVal.ofComplex w.toComplex).2,
          CSpec.bind₄ Spec.mulAddMul (toCVal z).1 (CVal.ofComplex w.toComplex).2 (toCVal z).2
            (CVal.ofComplex w.toComplex).1) = v
  have hc : (z.isInfinite && (roundCVal pRe pIm mRe mIm v).1.re.isNaN &&
      (roundCVal pRe pIm mRe mIm v).1.im.isNaN) = true ↔
      (CSpec.IsInf (toCVal z) ∨ CSpec.IsInf (CVal.ofComplex w.toComplex)) ∧ v = (none, none) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, isInf_toCVal, and_assoc,
      or_iff_left (CSpec.not_isInf_ofComplex _)]
    refine and_congr_right fun _ => ?_
    rw [show (roundCVal pRe pIm mRe mIm v).1.re = (roundVal pRe mRe v.1).1 from rfl,
      show (roundCVal pRe pIm mRe mIm v).1.im = (roundVal pIm mIm v.2).1 from rfl,
      isNaN_roundVal, isNaN_roundVal, Prod.ext_iff]
  by_cases h : (CSpec.IsInf (toCVal z) ∨ CSpec.IsInf (CVal.ofComplex w.toComplex)) ∧
      v = (none, none)
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h, infMul_eq (annexG_spec z).1
      (isFinite_ofAzGaussianInt _) pRe pIm mRe mIm, (annexG_spec z).2, toComplex_num, ← mul_assoc,
      CSpec.infMul_mul_pos _ hd, CSpec.annexG_ofComplex]
  · rw [ite_eq_right (fun h' => h (hc.mp h')), ite_eq_right h]

/-- **`z · w`** is correctly rounded. -/
theorem mulGaussianRatPrecRound_eq_roundC (hz : z.isFinite = true) :
    mulGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z * w.toComplex) := by
  rw [mulGaussianRatPrecRound_eq_liftC,
    liftC_finite (g := (· * w.toComplex)) hz (mul_ofComplex _ _)]

/-- **`z / w`** is the lift of the quotient, for all `z`. -/
theorem divGaussianRatPrecRound_eq_liftC : divGaussianRatPrecRound z w pRe pIm mRe mIm
    = liftC (fun v => CSpec.div v (CVal.ofComplex w.toComplex)) z pRe pIm mRe mIm := by
  have hd := den_pos w
  unfold divGaussianRatPrecRound
  by_cases h0 : w = 0
  · rw [ite_eq_left h0, liftC, CSpec.div,
      ite_eq_left (by rw [(toComplex_eq_zero_iff w).mpr h0])]
    rfl
  have hw : w.toComplex ≠ 0 := fun h => h0 ((toComplex_eq_zero_iff w).mp h)
  rw [ite_eq_right h0]
  by_cases hz : z.isFinite = true
  · rw [ite_eq_left hz, mulGaussianRatPrecRound_eq_roundC _ _ _ _ _ _ hz, toComplex_inv,
      liftC_finite (g := (· / w.toComplex)) hz (div_ofComplex _ hw), div_eq_mul_inv]
  · have hzf : ¬ CSpec.IsFin (toCVal z) := fun h => hz ((isFin_toCVal z).mp h)
    rw [ite_eq_right hz]
    unfold liftC
    beta_reduce
    rw [CSpec.div_of_not_isFin hzf hw]
    by_cases hi : z.isInfinite = true
    · rw [ite_eq_left hi, ite_eq_left ((isInf_toCVal z).mpr hi), mulGaussianRatPrecRound_eq_liftC,
        toComplex_conj]
      rfl
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi ((isInf_toCVal z).mp h))]
      rfl

/-- **`z / w`** is correctly rounded, for `w ≠ 0`. -/
theorem divGaussianRatPrecRound_eq_roundC (hz : z.isFinite = true) (hw : w ≠ 0) :
    divGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z / w.toComplex) := by
  rw [divGaussianRatPrecRound_eq_liftC, liftC_finite (g := (· / w.toComplex)) hz
    (div_ofComplex _ fun h => hw ((toComplex_eq_zero_iff w).mp h))]

/-- **`w / z`** is the lift of the quotient, for all `z`. -/
theorem gaussianRatDivPrecRound_eq_liftC : gaussianRatDivPrecRound w z pRe pIm mRe mIm
    = liftC (fun v => CSpec.div (CVal.ofComplex w.toComplex) v) z pRe pIm mRe mIm := by
  have hd := den_pos w
  have hdc : ((w.den.toNat : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold gaussianRatDivPrecRound
  dsimp only
  rw [divPrecRound_eq_liftC₂]
  unfold liftC₂ liftC
  rw [toCVal_of_isFinite (isFinite_ofAzGaussianInt _)]
  by_cases hz : z.isFinite = true
  · rw [ite_eq_left hz]
    obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
    have hdv := toVal_ofAzNat w.den
    have hdf := isFinite_of_toVal_coe hdv
    have hs : toCVal ⟨exactMul z.re (ofAzNat w.den), exactMul z.im (ofAzNat w.den)⟩
        = CVal.ofComplex (toComplex z * ((w.den.toNat : ℝ) : ℂ)) := by
      unfold toCVal CVal.ofComplex
      rw [toVal_exactMul_finite hz1 hdf, toVal_exactMul_finite hz2 hdf, fval_of_toVal_coe hdv]
      simp
    rw [hs, toCVal_of_isFinite hz, toComplex_num]
    by_cases h0 : toComplex z = 0
    · rw [h0, zero_mul]
      have e : ∀ c : ℂ, CSpec.div (CVal.ofComplex c) (CVal.ofComplex 0) = (none, none) :=
        fun c => by rw [CSpec.div, ite_eq_left rfl]
      beta_reduce
      rw [e, e]
    · beta_reduce
      rw [div_ofComplex _ (mul_ne_zero h0 hdc), div_ofComplex _ h0, mul_div_mul_right _ _ hdc]
  · rw [ite_eq_right hz]
    have hzf : ¬ CSpec.IsFin (toCVal z) := fun h => hz ((isFin_toCVal z).mp h)
    beta_reduce
    rw [CSpec.div_ofComplex_of_not_isFin _ hzf, CSpec.div_ofComplex_of_not_isFin _ hzf]

/-- **`w / z`** is correctly rounded, for a finite `z ≠ 0`. -/
theorem gaussianRatDivPrecRound_eq_roundC (hz : z.isFinite = true) (hz0 : toComplex z ≠ 0) :
    gaussianRatDivPrecRound w z pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (w.toComplex / toComplex z) := by
  rw [gaussianRatDivPrecRound_eq_liftC,
    liftC_finite (g := (w.toComplex / ·)) hz (div_ofComplex _ hz0)]

/-! ### Fused operations -/

theorem toVal_exactMul_den_div (a : AzBigExpFloat) :
    ((exactMul a (ofAzNat w.den)).toVal.bind fun s => Spec.div s ((w.den.toNat : ℝ) : EReal))
      = a.toVal := by
  rw [toVal_exactMul_ofAzNat, mul_div_self (den_pos w)]

theorem neg_sum_div {d : ℝ} (hd : 0 < d) (a b : AzBigExpFloat) (n m : AzInt) :
    ((Spec.sum [-exactMul a (ofAzInt n), exactMul b (ofAzInt m)]).bind
      fun s => Spec.div s (d : EReal))
      = (CSpec.bind₄ Spec.mulSubMul a.toVal (some ((n.toInt / d : ℝ) : EReal)) b.toVal
        (some ((m.toInt / d : ℝ) : EReal))).map fun y => -y := by
  rw [spec_sum_cons, spec_sum_singleton, bind_add_div hd, toVal_neg, map_neg_div hd,
    exactMul_div hd, exactMul_div hd, bind_neg_add, bind₄_mulSubMul]

theorem neg_sum_neg_div {d : ℝ} (hd : 0 < d) (a b : AzBigExpFloat) (n m : AzInt) :
    ((Spec.sum [-exactMul a (ofAzInt n), -exactMul b (ofAzInt m)]).bind
      fun s => Spec.div s (d : EReal))
      = (CSpec.bind₄ Spec.mulAddMul a.toVal (some ((n.toInt / d : ℝ) : EReal)) b.toVal
        (some ((m.toInt / d : ℝ) : EReal))).map fun y => -y := by
  rw [spec_sum_cons, spec_sum_singleton, bind_add_div hd, toVal_neg, toVal_neg, map_neg_div hd,
    map_neg_div hd, exactMul_div hd, exactMul_div hd, bind_neg_add_neg, bind₄_mulAddMul]

/-- **`x + z · w`** is correctly rounded, for all `x` and `z`. -/
theorem addMulGaussianRatPrecRound_eq_liftC₂ : addMulGaussianRatPrecRound x z w pRe pIm mRe mIm
    = liftC₂ (fun u v => CSpec.addMul u v (CVal.ofComplex w.toComplex)) x z pRe pIm mRe mIm := by
  have hd := den_pos w
  unfold addMulGaussianRatPrecRound liftC₂ CSpec.addMul
  dsimp only
  rw [sumDiv_den, sumDiv_den, ofComplex_toComplex, spec_sum_cons (exactMul x.re _),
    spec_sum_cons (exactMul x.im _), bind_add_div hd, bind_add_div hd, toVal_exactMul_den_div,
    toVal_exactMul_den_div]
  simp only [ofAzGaussianInt, sum_sub_div hd, sum_add_div hd]
  rfl

/-- **`x − z · w`** is correctly rounded, for all `x` and `z`. -/
theorem subMulGaussianRatPrecRound_eq_liftC₂ : subMulGaussianRatPrecRound x z w pRe pIm mRe mIm
    = liftC₂ (fun u v => CSpec.subMul u v (CVal.ofComplex w.toComplex)) x z pRe pIm mRe mIm := by
  have hd := den_pos w
  unfold subMulGaussianRatPrecRound liftC₂ CSpec.subMul
  dsimp only
  rw [sumDiv_den, sumDiv_den, ofComplex_toComplex, spec_sum_cons (exactMul x.re _),
    spec_sum_cons (exactMul x.im _), bind_add_div hd, bind_add_div hd, toVal_exactMul_den_div,
    toVal_exactMul_den_div]
  simp only [ofAzGaussianInt, neg_sum_div hd, neg_sum_neg_div hd, bind_add_neg]
  rfl

theorem addMul_ofComplex (a b c : ℂ) :
    CSpec.addMul (CVal.ofComplex a) (CVal.ofComplex b) (CVal.ofComplex c)
      = CVal.ofComplex (a + b * c) := by
  simp only [CSpec.addMul, CSpec.bind₂, CSpec.bind₄, CVal.ofComplex, Option.bind_some,
    mulSubMul_coe, mulAddMul_coe, Spec.add_coe_coe, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]

theorem subMul_ofComplex (a b c : ℂ) :
    CSpec.subMul (CVal.ofComplex a) (CVal.ofComplex b) (CVal.ofComplex c)
      = CVal.ofComplex (a - b * c) := by
  simp only [CSpec.subMul, CSpec.bind₂, CSpec.bind₄, CVal.ofComplex, Option.bind_some,
    mulSubMul_coe, mulAddMul_coe, sub_coe_coe, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im]

/-- **`x + z · w`** is correctly rounded. -/
theorem addMulGaussianRatPrecRound_eq_roundC (hx : x.isFinite = true) (hz : z.isFinite = true) :
    addMulGaussianRatPrecRound x z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex x + toComplex z * w.toComplex) := by
  rw [addMulGaussianRatPrecRound_eq_liftC₂,
    liftC₂_finite (g := fun a b => a + b * w.toComplex) hx hz (addMul_ofComplex _ _ _)]

/-- **`x − z · w`** is correctly rounded. -/
theorem subMulGaussianRatPrecRound_eq_roundC (hx : x.isFinite = true) (hz : z.isFinite = true) :
    subMulGaussianRatPrecRound x z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex x - toComplex z * w.toComplex) := by
  rw [subMulGaussianRatPrecRound_eq_liftC₂,
    liftC₂_finite (g := fun a b => a - b * w.toComplex) hx hz (subMul_ofComplex _ _ _)]

/-- **`z + w`** is correctly rounded. -/
theorem addGaussianRatPrecRound_eq_roundC (hz : z.isFinite = true) :
    addGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z + w.toComplex) := by
  rw [addGaussianRatPrecRound_eq_liftC,
    liftC_finite (g := (· + w.toComplex)) hz (add_ofComplex _ _)]

/-- **`z − w`** is correctly rounded. -/
theorem subGaussianRatPrecRound_eq_roundC (hz : z.isFinite = true) :
    subGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z - w.toComplex) := by
  rw [subGaussianRatPrecRound_eq_liftC,
    liftC_finite (g := (· - w.toComplex)) hz (sub_ofComplex _ _)]

/-! ### Conversions -/

/-- **The conversion of a Gaussian rational** is correctly rounded. -/
theorem ofAzGaussianRatRound_eq_roundC :
    ofAzGaussianRatRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm w.toComplex := by
  unfold ofAzGaussianRatRound
  rw [ofAzRatRound_eq_roundVal, ofAzRatRound_eq_roundVal]
  rfl

/-- **The conversion of a Gaussian integer** is correctly rounded. -/
theorem ofAzGaussianIntRound_eq_roundC (n : AzGaussianInt) :
    ofAzGaussianIntRound n pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm ⟨(n.re.toInt : ℝ), (n.im.toInt : ℝ)⟩ := by
  unfold ofAzGaussianIntRound
  rw [setPrecRound_eq_roundVal (toVal_ofAzInt _), setPrecRound_eq_roundVal (toVal_ofAzInt _)]
  rfl

/-! ### Absolute value and argument -/

/-- **`|w|`** is correctly rounded. -/
theorem absGaussianRatPrecRound_eq : absGaussianRatPrecRound w p mode
    = roundVal p mode (some ((‖w.toComplex‖ : ℝ) : EReal)) := by
  unfold absGaussianRatPrecRound
  have h : ((AzRat.toRat w.absSquared : ℚ) : ℝ) = Complex.normSq w.toComplex := by
    rw [AzGaussianRat.toRat_absSquared, QuadraticAlgebra.norm_def, Complex.normSq_apply]
    show _ = ((AzRat.toRat w.re : ℚ) : ℝ) * ((AzRat.toRat w.re : ℚ) : ℝ)
      + ((AzRat.toRat w.im : ℚ) : ℝ) * ((AzRat.toRat w.im : ℚ) : ℝ)
    rw [AzGaussianRat.toRat_re, AzGaussianRat.toRat_im]
    push_cast
    ring
  rw [sqrtRatPrecRound_eq, h, Spec.sqrt_coe _ (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- **The argument of `w`** is correctly rounded. -/
theorem argGaussianRatPrecRound_eq : argGaussianRatPrecRound w p mode
    = roundVal p mode (some ((Complex.arg w.toComplex : ℝ) : EReal)) := by
  unfold argGaussianRatPrecRound
  rw [atan2RatPrecRound_eq, Spec.atan2_coe_coe]
  rfl

/-- **The polar form of `w`** is correctly rounded. -/
theorem polarFormGaussianRatPrecRound_eq (pAbs pArg : ℕ) [NeZero pAbs] [NeZero pArg]
    (mAbs mArg : RoundingMode) : polarFormGaussianRatPrecRound w pAbs pArg mAbs mArg
      = ((roundVal pAbs mAbs (some ((‖w.toComplex‖ : ℝ) : EReal))).1,
        (roundVal pArg mArg (some ((Complex.arg w.toComplex : ℝ) : EReal))).1,
        (roundVal pAbs mAbs (some ((‖w.toComplex‖ : ℝ) : EReal))).2,
        (roundVal pArg mArg (some ((Complex.arg w.toComplex : ℝ) : EReal))).2) := by
  unfold polarFormGaussianRatPrecRound
  rw [absGaussianRatPrecRound_eq, argGaussianRatPrecRound_eq]

end

/-! ### Exact conversions -/

/-- `ofAzGaussianRat?` is exact, and fails only when the denominator is not a power of two. -/
theorem ofAzGaussianRat?_eq_some {z : AzComplexBigExpFloat} (h : ofAzGaussianRat? w = some z) :
    toCVal z = CVal.ofComplex w.toComplex := by
  unfold ofAzGaussianRat? at h
  split_ifs at h with hp
  have hk : w.den.toNat = 2 ^ (w.den.size - 1) :=
    (AzNat.checkedLogBase2_eq_some_iff _ _).mp (by unfold AzNat.checkedLogBase2; rw [ite_eq_left hp])
  dsimp only at h
  rw [Option.some.injEq] at h
  subst h
  have key : ∀ n : AzInt, (ofAzInt n >>> (AzNat.ofNat (w.den.size - 1)).toAzInt).toVal
      = some ((n.toInt / w.den.toNat : ℝ) : EReal) := fun n => by
    show (shiftRight _ _).toVal = _
    rw [toVal_shiftRight, toVal_ofAzInt, Option.map_some, ← EReal.coe_mul,
      AzBigExpFloat.toInt_toAzInt, AzNat.toNat_ofNat, hk, zpow_neg, zpow_natCast]
    push_cast
    rfl
  rw [ofComplex_toComplex]
  exact Prod.ext (key _) (key _)

theorem ofAzGaussianRat?_isSome : (ofAzGaussianRat? w).isSome = w.den.isPowerOfTwo := by
  unfold ofAzGaussianRat?
  split_ifs with h <;> simp [h]

/-- `toAzGaussianRat?` is exact. -/
theorem toAzGaussianRat?_eq_some {z : AzComplexBigExpFloat} (h : toAzGaussianRat? z = some w) :
    toCVal z = CVal.ofComplex w.toComplex := by
  unfold toAzGaussianRat? at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
  subst h
  have h1 := toVal_of_toAzRat? _ _ hx
  have h2 := toVal_of_toAzRat? _ _ hy
  unfold toCVal CVal.ofComplex AzGaussianRat.toComplex
  rw [h1, h2, AzGaussianRat.re_ofParts, AzGaussianRat.im_ofParts]

theorem toAzGaussianRat?_isSome (z : AzComplexBigExpFloat) :
    (toAzGaussianRat? z).isSome = z.isFinite := by
  unfold toAzGaussianRat? isFinite
  rw [← isSome_toAzRat?, ← isSome_toAzRat?]
  cases z.re.toAzRat? <;> cases z.im.toAzRat? <;> rfl

/-! ### Comparisons -/

/-- **Equality** with a Gaussian rational. -/
theorem eqGaussianRat_iff (z : AzComplexBigExpFloat) :
    eqGaussianRat z w = true ↔ toCVal z = CVal.ofComplex w.toComplex := by
  have hd := den_pos w
  have key : ∀ (a : AzBigExpFloat) (n : AzInt),
      eqIEEE (exactMul a (ofAzNat w.den)) (ofAzInt n) = true
        ↔ a.toVal = some ((n.toInt / w.den.toNat : ℝ) : EReal) := fun a n => by
    rw [eqIEEE_iff, toVal_ofAzInt]
    constructor
    · rintro ⟨v, h1, h2⟩
      have := toVal_exactMul_den_div w a
      rw [h1, ← h2, Option.bind_some, Spec.div_coe_coe _ _ hd.ne'] at this
      exact this.symm
    · intro h
      refine ⟨_, ?_, rfl⟩
      rw [toVal_exactMul_ofAzNat, h, Option.bind_some, Spec.mul_coe_coe, div_mul_cancel₀ _ hd.ne']
  unfold eqGaussianRat
  dsimp only [ofAzGaussianInt]
  rw [Bool.and_eq_true, key, key, ofComplex_toComplex, Prod.ext_iff]
  rfl

/-- Rounding down to two bits keeps the sign. -/
theorem partialCompare_roundVal_zero (r : ℝ) :
    partialCompare (roundVal 2 .Floor (some (r : EReal))).1 .zero = some (compare r 0) := by
  obtain ⟨v, hv, h1, h2⟩ := roundVal_floor_abs 2 r
  rw [partialCompare_eq, hv, toVal_zero]
  dsimp only
  congr 1
  rcases lt_trichotomy r 0 with h | h | h
  · rw [compare_lt_iff_lt.mpr h]
    exact compare_lt_iff_lt.mpr (by exact_mod_cast h1.trans_lt h)
  · subst h
    have hv0 : v = 0 := le_antisymm h1 (by simpa using h2)
    subst hv0
    rw [compare_eq_iff_eq.mpr rfl]
    exact compare_eq_iff_eq.mpr rfl
  · rw [compare_gt_iff_gt.mpr h]
    rw [abs_of_pos h] at h2
    have hv0 : 0 < v := by norm_num at h2; linarith
    exact compare_gt_iff_gt.mpr (by exact_mod_cast hv0)

/-- **Comparison of absolute values** with a Gaussian rational: for a finite `z`, it compares `|z|`
with `|w|`. -/
theorem partialCompareAbsGaussianRat_eq {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    partialCompareAbsGaussianRat z w = some (compare ‖toComplex z‖ ‖w.toComplex‖) := by
  have hd := den_pos w
  obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
  have hni : ¬ z.isInfinite = true := fun h => by
    have := (isInf_toCVal z).mpr h
    rw [toCVal_of_isFinite hz] at this
    exact CSpec.not_isInf_ofComplex _ this
  have hdv := toVal_ofAzNat w.den
  have hdf := isFinite_of_toVal_coe hdv
  have ha := isFinite_exactMul hz1 hdf
  have hb := isFinite_exactMul hz2 hdf
  have hn := isFinite_ofAzInt w.num.re
  have hm := isFinite_ofAzInt w.num.im
  have hre : (w.num.re.toInt : ℝ) = w.toComplex.re * w.den.toNat := by
    rw [toComplex_re_eq, div_mul_cancel₀ _ hd.ne']
  have him : (w.num.im.toInt : ℝ) = w.toComplex.im * w.den.toNat := by
    rw [toComplex_im_eq, div_mul_cancel₀ _ hd.ne']
  unfold partialCompareAbsGaussianRat
  rw [ite_eq_right hni]
  dsimp only [ofAzGaussianInt]
  have hs : Spec.sum [exactMul (exactMul z.re (ofAzNat w.den)) (exactMul z.re (ofAzNat w.den)),
      exactMul (exactMul z.im (ofAzNat w.den)) (exactMul z.im (ofAzNat w.den)),
      -exactMul (ofAzInt w.num.re) (ofAzInt w.num.re), -exactMul (ofAzInt w.num.im)
        (ofAzInt w.num.im)]
      = some ((((‖toComplex z‖ ^ 2 - ‖w.toComplex‖ ^ 2) * (w.den.toNat : ℝ) ^ 2 : ℝ)) : EReal) := by
    rw [spec_sum_cons, spec_sum_cons, spec_sum_cons, spec_sum_singleton,
      toVal_exactMul_finite ha ha, toVal_exactMul_finite hb hb,
      toVal_neg_finite (isFinite_exactMul hn hn), toVal_neg_finite (isFinite_exactMul hm hm),
      fval_exactMul hn hn, fval_exactMul hm hm, fval_exactMul hz1 hdf, fval_exactMul hz2 hdf,
      fval_ofAzInt, fval_ofAzInt, fval_of_toVal_coe hdv]
    simp only [Option.bind_some, Spec.add_coe_coe]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, hre, him, toComplex_re, toComplex_im]
    congr 2
    ring
  rw [sumPrecRound_eq, hs, partialCompare_roundVal_zero]
  congr 1
  have h1 := norm_nonneg (toComplex z)
  have h2 := norm_nonneg w.toComplex
  have hd2 : (0 : ℝ) < (w.den.toNat : ℝ) ^ 2 := by positivity
  rcases lt_trichotomy ‖toComplex z‖ ‖w.toComplex‖ with h | h | h
  · rw [compare_lt_iff_lt.mpr h]
    exact compare_lt_iff_lt.mpr (mul_neg_of_neg_of_pos (by nlinarith) hd2)
  · rw [compare_eq_iff_eq.mpr h]
    exact compare_eq_iff_eq.mpr (by rw [h, sub_self, zero_mul])
  · rw [compare_gt_iff_gt.mpr h]
    exact compare_gt_iff_gt.mpr (mul_pos (by nlinarith) hd2)

/-- **Equality of absolute values** with a Gaussian rational. -/
theorem eqAbsGaussianRat_iff {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    eqAbsGaussianRat z w = true ↔ ‖toComplex z‖ = ‖w.toComplex‖ := by
  unfold eqAbsGaussianRat
  rw [partialCompareAbsGaussianRat_eq w hz, beq_iff_eq, Option.some.injEq, compare_eq_iff_eq]

theorem partialCompareAbsGaussianRat_of_isInfinite {z : AzComplexBigExpFloat}
    (hz : z.isInfinite = true) : partialCompareAbsGaussianRat z w = some .gt := by
  unfold partialCompareAbsGaussianRat
  rw [ite_eq_left hz]

end AzComplexBigExpFloat

end Azurite
