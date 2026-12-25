/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.Lift
public import Azurite.AzBigExpFloat.Equiv.Shift
public import Azurite.AzBigExpFloat.Equiv.SinCos
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Correct rounding of the arithmetic on `AzComplexBigExpFloat`

Every operation of `AzComplexBigExpFloat/Arith.lean` is the lift of its specification, **for all
operands**, `NaN` and infinities included: `addPrecRound_eq_liftC₂`, `subPrecRound_eq_liftC₂`,
`mulPrecRound_eq_liftC₂`, `sqrPrecRound_eq_liftC`, `divPrecRound_eq_liftC₂`,
`absSquaredPrecRound_eq_liftCR`, `cisPrecRound_eq_liftRC`, and `mulFloatPrecRound_eq`,
`divFloatPrecRound_eq`.  The specifications (`CSpec`) are functions of pairs of extended reals; those
of the product and the quotient treat infinities as Annex G of the C99 standard does.

For finite operands the specifications are the operations of `ℂ`, so each result **equals** the
rounding of the exact complex value: `addPrecRound_eq_roundC`, `subPrecRound_eq_roundC`,
`mulPrecRound_eq_roundC`, `sqrPrecRound_eq_roundC`, `mulFloatPrecRound_eq_roundC`,
`divFloatPrecRound_eq_roundC` (real divisor `≠ 0`), `divPrecRound_eq_roundC` (divisor `≠ 0`),
`absSquaredPrecRound_eq_roundVal` (`Complex.normSq`), `cisPrecRound_eq_roundC`
(`Complex.exp (x · I)`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### Specifications -/

namespace CSpec

/-- A binary real specification on possibly undefined values. -/
noncomputable def bind₂ (f : EReal → EReal → Option EReal) (a b : Option EReal) : Option EReal :=
  a.bind fun a => b.bind fun b => f a b

/-- A specification of four values on possibly undefined values. -/
noncomputable def bind₄ (f : EReal → EReal → EReal → EReal → Option EReal)
    (a b c d : Option EReal) : Option EReal :=
  a.bind fun a => b.bind fun b => c.bind fun c => d.bind fun d => f a b c d

/-- Addition, part by part. -/
noncomputable def add (v w : CVal) : CVal := (bind₂ Spec.add v.1 w.1, bind₂ Spec.add v.2 w.2)

/-- Subtraction, part by part. -/
noncomputable def sub (v w : CVal) : CVal := (bind₂ Spec.sub v.1 w.1, bind₂ Spec.sub v.2 w.2)

/-- A value with an infinite part is an infinity, even if its other part is undefined. -/
def IsInf (v : CVal) : Prop :=
  (v.1 = some ⊤ ∨ v.1 = some ⊥) ∨ (v.2 = some ⊤ ∨ v.2 = some ⊥)

/-- Both parts are real. -/
def IsFin (v : CVal) : Prop := ∃ c : ℂ, v = CVal.ofComplex c

/-- The complex number with the real parts of `v`, and `0` for the undefined ones. -/
noncomputable def val (v : CVal) : ℂ := ⟨(v.1.getD 0).toReal, (v.2.getD 0).toReal⟩

open Classical in
/-- `±1` for `±∞`, `0` otherwise. -/
noncomputable def box (a : Option EReal) : ℝ := if a = some ⊤ then 1 else if a = some ⊥ then -1 else 0

open Classical in
/-- Annex G's replacement of an operand: `±1` and `0` for the infinite and the other parts of an
infinity, `0` for the undefined parts of any other value. -/
noncomputable def annexG (v : CVal) : ℂ := if IsInf v then ⟨box v.1, box v.2⟩ else val v

open Classical in
/-- `∞ · x`: `±∞`, undefined for `x = 0`. -/
noncomputable def infReal (x : ℝ) : Option EReal :=
  if 0 < x then some ⊤ else if x < 0 then some ⊥ else none

/-- `∞ · c`, part by part. -/
noncomputable def infMul (c : ℂ) : CVal := (infReal c.re, infReal c.im)

open Classical in
/-- Multiplication: `ac − bd` and `ad + bc`; when an operand is an infinity and both parts of this
are undefined, `∞` times the product of the replacements `annexG` of the operands. -/
noncomputable def mul (v w : CVal) : CVal :=
  let r := (bind₄ Spec.mulSubMul v.1 w.1 v.2 w.2, bind₄ Spec.mulAddMul v.1 w.2 v.2 w.1)
  if (IsInf v ∨ IsInf w) ∧ r = (none, none) then infMul (annexG v * annexG w) else r

/-- The square: the product with itself. -/
noncomputable def sqr (v : CVal) : CVal := mul v v

open Classical in
/-- Division: undefined for the divisor `0`; the complex quotient for finite operands; for an infinity
and a finite divisor `w`, `∞` times the product of `annexG v` and the conjugate of `w`; `0` for a finite
dividend and an infinity; undefined otherwise. -/
noncomputable def div (v w : CVal) : CVal :=
  if w = CVal.ofComplex 0 then (none, none)
  else if IsFin v ∧ IsFin w then CVal.ofComplex (val v / val w)
  else if IsInf v ∧ IsFin w then infMul (annexG v * (starRingEnd ℂ) (val w))
  else if IsFin v ∧ IsInf w then CVal.ofComplex 0
  else (none, none)

open Classical in
/-- `|v|²`: `+∞` for an infinity. -/
noncomputable def absSquared (v : CVal) : Option EReal :=
  if IsInf v then some ⊤ else bind₄ Spec.mulAddMul v.1 v.1 v.2 v.2

/-- `e^(ia)`, undefined for `a = ±∞`. -/
noncomputable def cis (a : EReal) : CVal := (Spec.cos a, Spec.sin a)

theorem val_ofComplex (c : ℂ) : val (CVal.ofComplex c) = c := by
  apply Complex.ext <;> simp [val, CVal.ofComplex]

theorem not_isInf_ofComplex (c : ℂ) : ¬ IsInf (CVal.ofComplex c) := by
  simp [IsInf, CVal.ofComplex]

theorem isFin_ofComplex (c : ℂ) : IsFin (CVal.ofComplex c) := ⟨c, rfl⟩

theorem ofComplex_injective : Function.Injective CVal.ofComplex := fun a b h => by
  rw [← val_ofComplex a, ← val_ofComplex b, h]

end CSpec

/-! ### The special-value helpers -/

theorem isInfinite_iff (x : AzBigExpFloat) :
    x.isInfinite = true ↔ x.toVal = some ⊤ ∨ x.toVal = some ⊥ := by
  cases x with
  | infinity s => cases s <;> simp [AzBigExpFloat.isInfinite, toVal]
  | _ => simp [AzBigExpFloat.isInfinite, toVal]

theorem isInf_toCVal (z : AzComplexBigExpFloat) : CSpec.IsInf (toCVal z) ↔ z.isInfinite = true := by
  rw [isInfinite, Bool.or_eq_true, isInfinite_iff, isInfinite_iff]
  rfl

theorem isFin_toCVal (z : AzComplexBigExpFloat) : CSpec.IsFin (toCVal z) ↔ z.isFinite = true := by
  constructor
  · rintro ⟨c, h⟩
    have h1 : z.re.toVal = some ((c.re : ℝ) : EReal) := congrArg Prod.fst h
    have h2 : z.im.toVal = some ((c.im : ℝ) : EReal) := congrArg Prod.snd h
    exact (isFinite_iff z).mpr ⟨isFinite_of_toVal_coe h1, isFinite_of_toVal_coe h2⟩
  · exact fun h => ⟨_, toCVal_of_isFinite h⟩

theorem toVal_boxInf (x : AzBigExpFloat) :
    (boxInf x).toVal = some ((CSpec.box x.toVal : ℝ) : EReal) := by
  cases x with
  | infinity s =>
    cases s
    · have h : (-AzBigExpFloat.one).toVal = some ((-1 : ℝ) : EReal) := by
        rw [toVal_neg, toVal_one', Option.map_some, EReal.coe_neg]
      simpa [boxInf, CSpec.box, toVal] using h
    · simpa [boxInf, CSpec.box, toVal] using toVal_one'
  | _ => simp [boxInf, CSpec.box, toVal]

theorem toVal_nanToZero {x : AzBigExpFloat} (hx : x.isInfinite = false) :
    (nanToZero x).toVal = some (((x.toVal.getD 0).toReal : ℝ) : EReal) := by
  cases x with
  | infinity s => simp [AzBigExpFloat.isInfinite] at hx
  | _ => simp [nanToZero, toVal]

theorem annexG_spec (z : AzComplexBigExpFloat) :
    z.annexG.isFinite = true ∧ toComplex z.annexG = CSpec.annexG (toCVal z) := by
  have key : toCVal z.annexG = CVal.ofComplex (CSpec.annexG (toCVal z)) := by
    unfold annexG CSpec.annexG
    by_cases h : z.isInfinite = true
    · rw [ite_eq_left h, ite_eq_left ((isInf_toCVal z).mpr h)]
      exact Prod.ext (toVal_boxInf _) (toVal_boxInf _)
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isInf_toCVal z).mp h'))]
      rw [isInfinite, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at h
      exact Prod.ext (toVal_nanToZero h.1) (toVal_nanToZero h.2)
  have hf := (isFin_toCVal z.annexG).mp ⟨_, key⟩
  exact ⟨hf, CSpec.ofComplex_injective ((toCVal_of_isFinite hf).symm.trans key)⟩

theorem toVal_exactMul_finite {x y : AzBigExpFloat} (hx : x.isFinite = true)
    (hy : y.isFinite = true) :
    (exactMul x y).toVal = some ((fval x * fval y : ℝ) : EReal) := by
  rw [toVal_exactMul, toVal_of_isFinite hx, toVal_of_isFinite hy, Option.bind_some,
    Option.bind_some, Spec.mul_coe_coe]

theorem isFinite_exactMul {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (exactMul x y).isFinite = true :=
  isFinite_of_toVal_coe (toVal_exactMul_finite hx hy)

theorem fval_exactMul {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    fval (exactMul x y) = fval x * fval y :=
  fval_of_toVal_coe (toVal_exactMul_finite hx hy)

theorem toVal_neg_finite {x : AzBigExpFloat} (hx : x.isFinite = true) :
    (-x).toVal = some ((-fval x : ℝ) : EReal) := by
  rw [toVal_neg, toVal_of_isFinite hx, Option.map_some, EReal.coe_neg]

theorem toComplex_eq_zero_of_isZero (h : w.isZero = true) : toComplex w = 0 := by
  unfold isZero at h
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  apply Complex.ext
  · rw [toComplex_re, h1]; rfl
  · rw [toComplex_im, h2]; rfl


theorem infDiff_eq {u v : AzBigExpFloat} {a b : ℝ} (hu : u.toVal = some (a : EReal))
    (hv : v.toVal = some (b : EReal)) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    infDiff u v = roundVal p mode (CSpec.infReal (a - b)) := by
  unfold infDiff CSpec.infReal
  rw [partialCompare_eq, hu, hv]
  rcases lt_trichotomy a b with h | h | h
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have : compare (a : EReal) (b : EReal) = .lt := compare_lt_iff_lt.mpr (by exact_mod_cast h)
    simp only [this]
    exact (roundVal_of_toVal p mode (infinity false) ⊥ (Or.inr rfl) rfl).symm
  · subst h
    rw [sub_self, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    have : compare (a : EReal) (a : EReal) = .eq := compare_eq_iff_eq.mpr rfl
    simp only [this]
    rfl
  · rw [ite_eq_left (by linarith)]
    have : compare (a : EReal) (b : EReal) = .gt := compare_gt_iff_gt.mpr (by exact_mod_cast h)
    simp only [this]
    exact (roundVal_of_toVal p mode (infinity true) ⊤ (Or.inr rfl) rfl).symm

theorem infMul_eq {z w : AzComplexBigExpFloat} (hz : z.isFinite = true) (hw : w.isFinite = true)
    (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) :
    infMul z w = roundCVal pRe pIm mRe mIm (CSpec.infMul (toComplex z * toComplex w)) := by
  obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
  obtain ⟨hw1, hw2⟩ := (isFinite_iff w).mp hw
  have h2 : (-exactMul z.im w.re).toVal = some ((-(fval z.im * fval w.re) : ℝ) : EReal) := by
    rw [toVal_neg_finite (isFinite_exactMul hz2 hw1), fval_exactMul hz2 hw1]
  unfold infMul roundCVal CSpec.infMul
  rw [infDiff_eq (toVal_exactMul_finite hz1 hw1) (toVal_exactMul_finite hz2 hw2) pRe mRe,
    infDiff_eq (toVal_exactMul_finite hz1 hw2) h2 pIm mIm, Complex.mul_re, Complex.mul_im,
    sub_neg_eq_add]
  rfl

theorem isNaN_roundVal (p : ℕ) [NeZero p] (mode : RoundingMode) (v : Option EReal) :
    (roundVal p mode v).1.isNaN = true ↔ v = none := by
  cases v with
  | none => simp [AzBigExpFloat.isNaN]
  | some a =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (roundVal p mode (some a)).1.toVal = none := by
      cases hx : (roundVal p mode (some a)).1 <;> simp_all [AzBigExpFloat.isNaN, toVal]
    induction a using EReal.rec with
    | bot => rw [show (some ⊥ : Option EReal) = some (if false then ⊤ else ⊥) from rfl,
        roundVal_inf] at h1; simp [toVal] at h1
    | top => rw [show (some ⊤ : Option EReal) = some (if true then ⊤ else ⊥) from rfl,
        roundVal_inf] at h1; simp [toVal] at h1
    | coe r => rw [fst_roundVal, ofVal, (ofEReal_spec p mode r).2] at h1; simp at h1

/-! ### All operands -/

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

/-- **Addition** is the lift of `CSpec.add`. -/
theorem addPrecRound_eq_liftC₂ (z w : AzComplexBigExpFloat) :
    addPrecRound z w pRe pIm mRe mIm = liftC₂ CSpec.add z w pRe pIm mRe mIm := by
  unfold addPrecRound
  rw [addPrecRound_eq_liftVal₂, addPrecRound_eq_liftVal₂]
  rfl

/-- **Subtraction** is the lift of `CSpec.sub`. -/
theorem subPrecRound_eq_liftC₂ (z w : AzComplexBigExpFloat) :
    subPrecRound z w pRe pIm mRe mIm = liftC₂ CSpec.sub z w pRe pIm mRe mIm := by
  unfold subPrecRound
  rw [subPrecRound_eq_liftVal₂, subPrecRound_eq_liftVal₂]
  rfl

/-- **Multiplication** is the lift of `CSpec.mul`. -/
theorem mulPrecRound_eq_liftC₂ (z w : AzComplexBigExpFloat) :
    mulPrecRound z w pRe pIm mRe mIm = liftC₂ CSpec.mul z w pRe pIm mRe mIm := by
  unfold mulPrecRound liftC₂ CSpec.mul
  rw [mulSubMulPrecRound_eq_liftVal₄, mulAddMulPrecRound_eq_liftVal₄]
  have hr : pair (liftVal₄ Spec.mulSubMul z.re w.re z.im w.im pRe mRe)
      (liftVal₄ Spec.mulAddMul z.re w.im z.im w.re pIm mIm)
      = roundCVal pRe pIm mRe mIm
        (CSpec.bind₄ Spec.mulSubMul (toCVal z).1 (toCVal w).1 (toCVal z).2 (toCVal w).2,
          CSpec.bind₄ Spec.mulAddMul (toCVal z).1 (toCVal w).2 (toCVal z).2 (toCVal w).1) := rfl
  simp only [hr]
  generalize hv : (CSpec.bind₄ Spec.mulSubMul (toCVal z).1 (toCVal w).1 (toCVal z).2 (toCVal w).2,
    CSpec.bind₄ Spec.mulAddMul (toCVal z).1 (toCVal w).2 (toCVal z).2 (toCVal w).1) = v
  have hc : ((z.isInfinite || w.isInfinite) && (roundCVal pRe pIm mRe mIm v).1.re.isNaN &&
      (roundCVal pRe pIm mRe mIm v).1.im.isNaN) = true ↔
      (CSpec.IsInf (toCVal z) ∨ CSpec.IsInf (toCVal w)) ∧ v = (none, none) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, isInf_toCVal, isInf_toCVal, and_assoc]
    refine and_congr_right fun _ => ?_
    rw [show (roundCVal pRe pIm mRe mIm v).1.re = (roundVal pRe mRe v.1).1 from rfl,
      show (roundCVal pRe pIm mRe mIm v).1.im = (roundVal pIm mIm v.2).1 from rfl,
      isNaN_roundVal, isNaN_roundVal, Prod.ext_iff]
  by_cases h : (CSpec.IsInf (toCVal z) ∨ CSpec.IsInf (toCVal w)) ∧ v = (none, none)
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h, infMul_eq (annexG_spec z).1 (annexG_spec w).1 pRe pIm mRe
      mIm, (annexG_spec z).2, (annexG_spec w).2]
  · rw [ite_eq_right (fun h' => h (hc.mp h')), ite_eq_right h]

theorem mulFloatPrecRound_eq (z : AzComplexBigExpFloat) (x : AzBigExpFloat) :
    mulFloatPrecRound z x pRe pIm mRe mIm
      = pair (liftVal₂ Spec.mul z.re x pRe mRe) (liftVal₂ Spec.mul z.im x pIm mIm) := by
  unfold mulFloatPrecRound
  rw [mulPrecRound_eq_liftVal₂, mulPrecRound_eq_liftVal₂]

theorem divFloatPrecRound_eq (z : AzComplexBigExpFloat) (x : AzBigExpFloat) :
    divFloatPrecRound z x pRe pIm mRe mIm
      = pair (liftVal₂ Spec.div z.re x pRe mRe) (liftVal₂ Spec.div z.im x pIm mIm) := by
  unfold divFloatPrecRound
  rw [divPrecRound_eq_liftVal₂, divPrecRound_eq_liftVal₂]

/-- **`|z|²`** is the lift of `CSpec.absSquared`. -/
theorem absSquaredPrecRound_eq_liftCR (z : AzComplexBigExpFloat) :
    absSquaredPrecRound z p mode = liftCR CSpec.absSquared z p mode := by
  unfold absSquaredPrecRound liftCR CSpec.absSquared
  by_cases h : z.isInfinite = true
  · rw [ite_eq_left h, ite_eq_left ((isInf_toCVal z).mpr h)]
    exact (roundVal_of_toVal p mode (infinity true) ⊤ (Or.inr rfl) rfl).symm
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isInf_toCVal z).mp h')),
      mulAddMulPrecRound_eq_liftVal₄]
    rfl

/-- **`e^(ix)`** is the lift of `CSpec.cis`. -/
theorem cisPrecRound_eq_liftRC (x : AzBigExpFloat) :
    cisPrecRound x pRe pIm mRe mIm = liftRC CSpec.cis x pRe pIm mRe mIm := by
  have h : cisPrecRound x pRe pIm mRe mIm
      = pair (liftVal Spec.cos x pRe mRe) (liftVal Spec.sin x pIm mIm) := by
    unfold cisPrecRound
    split
    · next h =>
      obtain ⟨h1, h2⟩ := h
      subst h1
      subst h2
      rw [sinCosPrecRound_eq_liftVal]
    · rw [cosPrecRound_eq_liftVal, sinPrecRound_eq_liftVal]
  rw [h]
  unfold liftVal liftRC
  cases x.toVal <;> rfl

end

/-! ### Finite operands: liftings at real values -/

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

theorem liftVal₂_finite {f : EReal → EReal → Option EReal} {g : ℝ → ℝ → ℝ}
    (hf : ∀ a b : ℝ, f a b = some ((g a b : ℝ) : EReal)) {x y : AzBigExpFloat}
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    liftVal₂ f x y p mode = roundVal p mode (some ((g (fval x) (fval y) : ℝ) : EReal)) := by
  unfold liftVal₂
  rw [toVal_of_isFinite hx, toVal_of_isFinite hy, Option.bind_some, Option.bind_some, hf]

theorem liftVal₄_finite {f : EReal → EReal → EReal → EReal → Option EReal}
    {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ a b c d : ℝ, f a b c d = some ((g a b c d : ℝ) : EReal)) {x y z w : AzBigExpFloat}
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true)
    (hw : w.isFinite = true) :
    liftVal₄ f x y z w p mode
      = roundVal p mode (some ((g (fval x) (fval y) (fval z) (fval w) : ℝ) : EReal)) := by
  unfold liftVal₄
  rw [toVal_of_isFinite hx, toVal_of_isFinite hy, toVal_of_isFinite hz, toVal_of_isFinite hw,
    Option.bind_some, Option.bind_some, Option.bind_some, Option.bind_some, hf]

theorem sub_coe_coe (a b : ℝ) : Spec.sub (a : EReal) (b : EReal) = some ((a - b : ℝ) : EReal) := by
  unfold Spec.sub
  rw [← EReal.coe_neg, Spec.add_coe_coe, sub_eq_add_neg]

theorem mulAddMul_coe (a b c d : ℝ) :
    Spec.mulAddMul (a : EReal) b c d = some ((a * b + c * d : ℝ) : EReal) := by
  unfold Spec.mulAddMul
  rw [Spec.mul_coe_coe, Spec.mul_coe_coe, Option.bind_some, Option.bind_some, Spec.add_coe_coe]

theorem mulSubMul_coe (a b c d : ℝ) :
    Spec.mulSubMul (a : EReal) b c d = some ((a * b - c * d : ℝ) : EReal) := by
  unfold Spec.mulSubMul
  rw [Spec.mul_coe_coe, Spec.mul_coe_coe, Option.bind_some, Option.bind_some, sub_coe_coe]

/-! ### The specifications at complex numbers -/

theorem add_ofComplex (a b : ℂ) :
    CSpec.add (CVal.ofComplex a) (CVal.ofComplex b) = CVal.ofComplex (a + b) := by
  simp only [CSpec.add, CSpec.bind₂, CVal.ofComplex, Option.bind_some, Spec.add_coe_coe,
    Complex.add_re, Complex.add_im]

theorem sub_ofComplex (a b : ℂ) :
    CSpec.sub (CVal.ofComplex a) (CVal.ofComplex b) = CVal.ofComplex (a - b) := by
  simp only [CSpec.sub, CSpec.bind₂, CVal.ofComplex, Option.bind_some, sub_coe_coe, Complex.sub_re,
    Complex.sub_im]

theorem mul_ofComplex (a b : ℂ) :
    CSpec.mul (CVal.ofComplex a) (CVal.ofComplex b) = CVal.ofComplex (a * b) := by
  unfold CSpec.mul
  rw [ite_eq_right (fun h => h.1.elim (CSpec.not_isInf_ofComplex a) (CSpec.not_isInf_ofComplex b))]
  simp only [CSpec.bind₄, CVal.ofComplex, Option.bind_some, mulSubMul_coe, mulAddMul_coe,
    Complex.mul_re, Complex.mul_im]

theorem div_ofComplex (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    CSpec.div (CVal.ofComplex a) (CVal.ofComplex b) = CVal.ofComplex (a / b) := by
  unfold CSpec.div
  rw [ite_eq_right (fun h => hb (CSpec.ofComplex_injective h)),
    ite_eq_left ⟨CSpec.isFin_ofComplex a, CSpec.isFin_ofComplex b⟩, CSpec.val_ofComplex,
    CSpec.val_ofComplex]

/-! ### Finite operands: the operations -/

variable {z w : AzComplexBigExpFloat}

/-- **Addition is correctly rounded.** -/
theorem addPrecRound_eq_roundC (hz : z.isFinite = true) (hw : w.isFinite = true) :
    addPrecRound z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z + toComplex w) := by
  rw [addPrecRound_eq_liftC₂, liftC₂_finite (g := (· + ·)) hz hw (add_ofComplex _ _)]

/-- **Subtraction is correctly rounded.** -/
theorem subPrecRound_eq_roundC (hz : z.isFinite = true) (hw : w.isFinite = true) :
    subPrecRound z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z - toComplex w) := by
  rw [subPrecRound_eq_liftC₂, liftC₂_finite (g := (· - ·)) hz hw (sub_ofComplex _ _)]

/-- **Multiplication is correctly rounded.** -/
theorem mulPrecRound_eq_roundC (hz : z.isFinite = true) (hw : w.isFinite = true) :
    mulPrecRound z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z * toComplex w) := by
  rw [mulPrecRound_eq_liftC₂, liftC₂_finite (g := (· * ·)) hz hw (mul_ofComplex _ _)]

/-- **Squaring is correctly rounded.** -/
theorem sqrPrecRound_eq_roundC (hz : z.isFinite = true) :
    sqrPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z ^ 2) := by
  obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
  unfold sqrPrecRound
  rw [ite_eq_left hz]
  have hsh : (z.re <<< AzInt.ofInt 1).toVal = some ((2 * fval z.re : ℝ) : EReal) := by
    show (shiftLeft z.re (AzInt.ofInt 1)).toVal = _
    rw [toVal_shiftLeft, toVal_of_isFinite hz1, Option.map_some, AzInt.toInt_ofInt,
      ← EReal.coe_mul]
    norm_num [mul_comm]
  rw [mulSubMulPrecRound_eq_liftVal₄, liftVal₄_finite pRe mRe mulSubMul_coe hz1 hz1 hz2 hz2,
    mulPrecRound_eq_liftVal₂]
  rw [roundC_eq]
  unfold liftVal₂
  rw [hsh, toVal_of_isFinite hz2, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]
  have h1 : (toComplex z ^ 2).re = fval z.re * fval z.re - fval z.im * fval z.im := by
    rw [pow_two, Complex.mul_re]; rfl
  have h2 : (toComplex z ^ 2).im = 2 * fval z.re * fval z.im := by
    rw [pow_two, Complex.mul_im]; simp only [toComplex_re, toComplex_im]; ring
  rw [h1, h2]

/-- **Multiplication by a real float is correctly rounded.** -/
theorem mulFloatPrecRound_eq_roundC (hz : z.isFinite = true) {x : AzBigExpFloat}
    (hx : x.isFinite = true) :
    mulFloatPrecRound z x pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z * (fval x : ℂ)) := by
  obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
  rw [mulFloatPrecRound_eq, liftVal₂_finite pRe mRe Spec.mul_coe_coe hz1 hx,
    liftVal₂_finite pIm mIm Spec.mul_coe_coe hz2 hx]
  rw [roundC_eq]
  rw [Complex.mul_re, Complex.mul_im]
  simp

/-- **Division by a nonzero real float is correctly rounded.** -/
theorem divFloatPrecRound_eq_roundC (hz : z.isFinite = true) {x : AzBigExpFloat}
    (hx : x.isFinite = true) (hx0 : fval x ≠ 0) :
    divFloatPrecRound z x pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z / (fval x : ℂ)) := by
  obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
  rw [divFloatPrecRound_eq]
  rw [roundC_eq]
  unfold liftVal₂
  rw [toVal_of_isFinite hz1, toVal_of_isFinite hz2, toVal_of_isFinite hx, Option.bind_some,
    Option.bind_some, Option.bind_some, Option.bind_some, Spec.div_coe_coe _ _ hx0,
    Spec.div_coe_coe _ _ hx0,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  rfl

/-- **`|z|²` is correctly rounded.** -/
theorem absSquaredPrecRound_eq_roundVal (hz : z.isFinite = true) :
    absSquaredPrecRound z p mode
      = roundVal p mode (some ((Complex.normSq (toComplex z) : ℝ) : EReal)) := by
  rw [absSquaredPrecRound_eq_liftCR, liftCR, toCVal_of_isFinite hz, CSpec.absSquared,
    ite_eq_right (CSpec.not_isInf_ofComplex _)]
  simp only [CSpec.bind₄, CVal.ofComplex, Option.bind_some, mulAddMul_coe, Complex.normSq_apply]

/-- **`e^(ix)` is correctly rounded.** -/
theorem cisPrecRound_eq_roundC {x : AzBigExpFloat} (hx : x.isFinite = true) :
    cisPrecRound x pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.exp ((fval x : ℂ) * Complex.I)) := by
  rw [cisPrecRound_eq_liftRC, liftRC, toVal_of_isFinite hx, roundC]
  simp only [CSpec.cis, Spec.cos_coe, Spec.sin_coe, CVal.ofComplex, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **The square** is the lift of `CSpec.sqr`. -/
theorem sqrPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    sqrPrecRound z pRe pIm mRe mIm = liftC CSpec.sqr z pRe pIm mRe mIm := by
  by_cases hz : z.isFinite = true
  · rw [sqrPrecRound_eq_roundC pRe pIm mRe mIm hz, liftC_finite (g := (· ^ 2)) hz]
    rw [CSpec.sqr, mul_ofComplex, pow_two]
  · unfold sqrPrecRound
    rw [ite_eq_right hz, mulPrecRound_eq_liftC₂]
    rfl

/-! ### Division -/

theorem isZero_iff (w : AzComplexBigExpFloat) :
    w.isZero = true ↔ toCVal w = CVal.ofComplex 0 := by
  have key : ∀ x : AzBigExpFloat, x = .zero ↔ x.toVal = some (((0 : ℝ)) : EReal) := fun x => by
    constructor
    · rintro rfl; rw [toVal_zero, EReal.coe_zero]
    · intro h
      cases x with
      | finite s e q m hv =>
        rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at h
        exact absurd h (finiteVal_ne_zero s e hv)
      | infinity s => cases s <;> simp [toVal] at h
      | nan => simp [toVal] at h
      | zero => rfl
  unfold isZero
  rw [decide_eq_true_iff, key, key, Prod.ext_iff]
  rfl

/-- **Division** is the lift of `CSpec.div`. -/
theorem divPrecRound_eq_liftC₂ (z w : AzComplexBigExpFloat) :
    divPrecRound z w pRe pIm mRe mIm = liftC₂ CSpec.div z w pRe pIm mRe mIm := by
  unfold divPrecRound liftC₂ CSpec.div
  by_cases hw0 : w.isZero = true
  · rw [ite_eq_left hw0, ite_eq_left ((isZero_iff w).mp hw0)]; rfl
  rw [ite_eq_right hw0, ite_eq_right (fun h => hw0 ((isZero_iff w).mpr h))]
  by_cases h1 : z.isFinite = true ∧ w.isFinite = true
  · obtain ⟨hz, hw⟩ := h1
    rw [ite_eq_left (by rw [hz, hw]; rfl),
      ite_eq_left ⟨(isFin_toCVal z).mpr hz, (isFin_toCVal w).mpr hw⟩, toCVal_of_isFinite hz,
      toCVal_of_isFinite hw, CSpec.val_ofComplex, CSpec.val_ofComplex]
    have hw0 : toComplex w ≠ 0 := fun h => hw0 ((isZero_iff w).mpr (by rw [toCVal_of_isFinite hw, h]))
    obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hz
    obtain ⟨hw1, hw2⟩ := (isFinite_iff w).mp hw
    show _ = roundC pRe pIm mRe mIm (toComplex z / toComplex w)
    rw [roundC_eq]
    have hD : fval w.re * fval w.re + fval w.im * fval w.im ≠ 0 := by
      intro h
      obtain ⟨h1, h2⟩ := mul_self_add_mul_self_eq_zero.mp h
      exact hw0 (Complex.ext h1 h2)
    have hden : (exactAdd (exactMul w.re w.re) (exactMul w.im w.im)).toVal
        = some ((fval w.re * fval w.re + fval w.im * fval w.im : ℝ) : EReal) := by
      rw [toVal_exactAdd (isFinite_exactMul hw1 hw1) (isFinite_exactMul hw2 hw2),
        fval_exactMul hw1 hw1, fval_exactMul hw2 hw2]
    have hnr : (exactAdd (exactMul z.re w.re) (exactMul z.im w.im)).toVal
        = some ((fval z.re * fval w.re + fval z.im * fval w.im : ℝ) : EReal) := by
      rw [toVal_exactAdd (isFinite_exactMul hz1 hw1) (isFinite_exactMul hz2 hw2),
        fval_exactMul hz1 hw1, fval_exactMul hz2 hw2]
    have hni : (exactSub (exactMul z.im w.re) (exactMul z.re w.im)).toVal
        = some ((fval z.im * fval w.re - fval z.re * fval w.im : ℝ) : EReal) := by
      unfold exactSub
      have hf : (-(exactMul z.re w.im)).isFinite = true :=
        isFinite_of_toVal_coe (toVal_neg_finite (isFinite_exactMul hz1 hw2))
      rw [toVal_exactAdd (isFinite_exactMul hz2 hw1) hf, fval_exactMul hz2 hw1,
        fval_of_toVal_coe (toVal_neg_finite (isFinite_exactMul hz1 hw2)), fval_exactMul hz1 hw2,
        sub_eq_add_neg]
    dsimp only
    rw [divPrecRound_eq_liftVal₂, divPrecRound_eq_liftVal₂]
    unfold liftVal₂
    rw [hden, hnr, hni, Option.bind_some, Option.bind_some, Option.bind_some, Option.bind_some,
      Spec.div_coe_coe _ _ hD, Spec.div_coe_coe _ _ hD]
    have h1 : (toComplex z / toComplex w).re
        = (fval z.re * fval w.re + fval z.im * fval w.im)
          / (fval w.re * fval w.re + fval w.im * fval w.im) := by
      rw [Complex.div_re, Complex.normSq_apply]
      simp only [toComplex_re, toComplex_im]
      field_simp
    have h2 : (toComplex z / toComplex w).im
        = (fval z.im * fval w.re - fval z.re * fval w.im)
          / (fval w.re * fval w.re + fval w.im * fval w.im) := by
      rw [Complex.div_im, Complex.normSq_apply]
      simp only [toComplex_re, toComplex_im]
      field_simp
    rw [h1, h2]
  have l1 : (z.isFinite && w.isFinite) = false := by rw [← Bool.not_eq_true, Bool.and_eq_true]; exact h1
  have r1 : ¬ (CSpec.IsFin (toCVal z) ∧ CSpec.IsFin (toCVal w)) := by
    rw [isFin_toCVal, isFin_toCVal]; exact h1
  rw [l1, ite_eq_right Bool.false_ne_true, ite_eq_right r1]
  by_cases h2 : z.isInfinite = true ∧ w.isFinite = true
  · obtain ⟨hz, hw⟩ := h2
    rw [hz, hw, Bool.and_self, ite_eq_left rfl,
      ite_eq_left ⟨(isInf_toCVal z).mpr hz, (isFin_toCVal w).mpr hw⟩]
    obtain ⟨hw1, hw2⟩ := (isFinite_iff w).mp hw
    have hc : w.conj.isFinite = true := (isFinite_iff _).mpr
      ⟨hw1, isFinite_of_toVal_coe (toVal_neg_finite hw2)⟩
    have hv : toComplex w.conj = (starRingEnd ℂ) (toComplex w) := by
      apply Complex.ext
      · rfl
      · rw [Complex.conj_im]; exact fval_of_toVal_coe (toVal_neg_finite hw2)
    rw [infMul_eq (annexG_spec z).1 hc pRe pIm mRe mIm, (annexG_spec z).2, hv, toCVal_of_isFinite hw,
      CSpec.val_ofComplex]
  have l2 : (z.isInfinite && w.isFinite) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true]; exact h2
  have r2 : ¬ (CSpec.IsInf (toCVal z) ∧ CSpec.IsFin (toCVal w)) := by
    rw [isInf_toCVal, isFin_toCVal]; exact h2
  rw [l2, ite_eq_right Bool.false_ne_true, ite_eq_right r2]
  by_cases h3 : z.isFinite = true ∧ w.isInfinite = true
  · obtain ⟨hz, hw⟩ := h3
    rw [hz, hw, Bool.and_self, ite_eq_left rfl,
      ite_eq_left ⟨(isFin_toCVal z).mpr hz, (isInf_toCVal w).mpr hw⟩]
    simp only [roundCVal, CVal.ofComplex, Complex.zero_re, Complex.zero_im, EReal.coe_zero,
      roundVal_zero]
    rfl
  have l3 : (z.isFinite && w.isInfinite) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true]; exact h3
  have r3 : ¬ (CSpec.IsFin (toCVal z) ∧ CSpec.IsInf (toCVal w)) := by
    rw [isFin_toCVal, isInf_toCVal]; exact h3
  rw [l3, ite_eq_right Bool.false_ne_true, ite_eq_right r3]
  rfl

/-- **Division is correctly rounded**, for finite operands and a nonzero divisor. -/
theorem divPrecRound_eq_roundC (hz : z.isFinite = true) (hw : w.isFinite = true)
    (hw0 : toComplex w ≠ 0) :
    divPrecRound z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z / toComplex w) := by
  rw [divPrecRound_eq_liftC₂, liftC₂_finite (g := (· / ·)) hz hw (div_ofComplex _ hw0)]

end

end Azurite.AzComplexBigExpFloat
