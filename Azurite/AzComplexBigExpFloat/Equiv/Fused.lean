/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Fused
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat

@[expose] public section

/-!
# Correct rounding of fused operations and sums

For **all** operands the results are the correct roundings of `CSpec.addMul`, `CSpec.subMul`, `CSpec.mulAddMul`, `CSpec.mulSubMul`, `CSpec.sum` and `CSpec.dot`, which are sums and
differences part by part of the products `CSpec.mulRaw`; for finite operands these are the operations of `ℂ` (`…_eq_roundC`).
-/

namespace Azurite

namespace AzBigExpFloat.Spec

theorem add_assoc_opt (a b c : EReal) : ((add a b).bind fun s => add s c) = (add b c).bind fun s => add a s := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> induction c using EReal.rec <;>
    simp only [Option.bind_some, Option.bind_none, add_top_top, add_bot_bot, add_top_bot, add_bot_top, add_top_coe, add_coe_top, add_bot_coe, add_coe_bot, add_coe_coe, _root_.add_assoc]

end AzBigExpFloat.Spec

namespace AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `v·w` by the formula, part by part; infinite products are not recovered. -/
noncomputable def mulRaw (v w : CVal) : CVal := (bind₄ Spec.mulSubMul v.1 w.1 v.2 w.2, bind₄ Spec.mulAddMul v.1 w.2 v.2 w.1)

/-- `u·v + w·t`. -/
noncomputable def mulAddMul (u v w t : CVal) : CVal := add (mulRaw u v) (mulRaw w t)

/-- `u·v − w·t`. -/
noncomputable def mulSubMul (u v w t : CVal) : CVal := sub (mulRaw u v) (mulRaw w t)

/-- The sum of a list, part by part. -/
noncomputable def sum (vs : List CVal) : CVal := vs.foldr add (CVal.ofComplex 0)

/-- The dot product of two lists. -/
noncomputable def dot (vs ws : List CVal) : CVal := sum (List.zipWith mulRaw vs ws)

theorem mulRaw_ofComplex (a b : ℂ) : mulRaw (CVal.ofComplex a) (CVal.ofComplex b) = CVal.ofComplex (a * b) := by
  simp only [mulRaw, bind₄, CVal.ofComplex, Option.bind_some, mulSubMul_coe, mulAddMul_coe, Complex.mul_re, Complex.mul_im]

theorem mulAddMul_ofComplex (a b c d : ℂ) : mulAddMul (CVal.ofComplex a) (CVal.ofComplex b) (CVal.ofComplex c) (CVal.ofComplex d)
    = CVal.ofComplex (a * b + c * d) := by
  unfold mulAddMul
  rw [mulRaw_ofComplex, mulRaw_ofComplex, add_ofComplex]

theorem mulSubMul_ofComplex (a b c d : ℂ) : mulSubMul (CVal.ofComplex a) (CVal.ofComplex b) (CVal.ofComplex c) (CVal.ofComplex d)
    = CVal.ofComplex (a * b - c * d) := by
  unfold mulSubMul
  rw [mulRaw_ofComplex, mulRaw_ofComplex, sub_ofComplex]

theorem sum_ofComplex (cs : List ℂ) : sum (cs.map CVal.ofComplex) = CVal.ofComplex cs.sum := by
  induction cs with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, sum, List.foldr_cons, ← sum, ih, add_ofComplex, List.sum_cons]

end CSpec

theorem CSpec.dot_ofComplex (cs ds : List ℂ) : CSpec.dot (cs.map CVal.ofComplex) (ds.map CVal.ofComplex) = CVal.ofComplex (List.zipWith (· * ·) cs ds).sum := by
  unfold CSpec.dot
  rw [← CSpec.sum_ofComplex, List.zipWith_map, List.map_zipWith]
  simp only [CSpec.mulRaw_ofComplex]

/-! ### The terms -/

theorem bind₂_add_assoc (a b c : Option EReal) : CSpec.bind₂ Spec.add (CSpec.bind₂ Spec.add a b) c = CSpec.bind₂ Spec.add a (CSpec.bind₂ Spec.add b c) := by
  cases a <;> cases b <;> cases c <;> simp only [CSpec.bind₂, Option.bind_some, Option.bind_none, Option.bind_fun_none]
  exact Spec.add_assoc_opt _ _ _

theorem spec_sum_append (l m : List AzBigExpFloat) : Spec.sum (l ++ m) = CSpec.bind₂ Spec.add (Spec.sum l) (Spec.sum m) := by
  induction l with
  | nil =>
    rw [List.nil_append]
    cases h : Spec.sum m <;> simp [Spec.sum, CSpec.bind₂, Spec.add_zero_left]
  | cons x l ih =>
    rw [List.cons_append, spec_sum_cons, spec_sum_cons, ih]
    exact (bind₂_add_assoc _ _ _).symm

/-- A part of a value. -/
noncomputable def partV (sn : Bool) (v : CVal) : Option EReal := if sn then v.2 else v.1

theorem spec_sum_mulTerms (sn : Bool) (z w : AzComplexBigExpFloat) : Spec.sum (mulTerms sn z w) = partV sn (CSpec.mulRaw (toCVal z) (toCVal w)) := by
  unfold mulTerms partV CSpec.mulRaw
  cases sn <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [spec_sum_cons, spec_sum_singleton, toVal_neg, bind_add_neg, toVal_exactMul, toVal_exactMul, bind_products Spec.sub]; rfl
  · rw [spec_sum_cons, spec_sum_singleton, toVal_exactMul, toVal_exactMul, bind_products Spec.add]; rfl

theorem spec_sum_negMulTerms (sn : Bool) (z w : AzComplexBigExpFloat) :
    Spec.sum (negMulTerms sn z w) = (partV sn (CSpec.mulRaw (toCVal z) (toCVal w))).map fun x => -x := by
  unfold negMulTerms partV CSpec.mulRaw
  cases sn <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [spec_sum_cons, spec_sum_singleton, toVal_neg, bind_neg_add, toVal_exactMul, toVal_exactMul, bind_products Spec.sub]; rfl
  · rw [spec_sum_cons, spec_sum_singleton, toVal_neg, toVal_neg, bind_neg_add_neg, toVal_exactMul, toVal_exactMul, bind_products Spec.add]; rfl

theorem bind₂_add_neg (a b : Option EReal) : CSpec.bind₂ Spec.add a (b.map fun x => -x) = CSpec.bind₂ Spec.sub a b := bind_add_neg a b

/-- The terms with a common denominator. -/
theorem spec_sum_map_div (w : AzGaussianRat) (l : List AzBigExpFloat) :
    ((Spec.sum (l.map (exactMul · (ofAzNat w.den)))).bind fun s => Spec.div s ((w.den.toNat : ℝ) : EReal)) = Spec.sum l := by
  have hd := den_pos w
  induction l with
  | nil =>
    show Spec.div ((0 : ℝ) : EReal) _ = some ((0 : ℝ) : EReal)
    rw [Spec.div_coe_coe _ _ hd.ne', zero_div]
  | cons x l ih => rw [List.map_cons, spec_sum_cons, spec_sum_cons, bind_add_div hd, toVal_exactMul_den_div, ih]

theorem spec_sum_append_div (w : AzGaussianRat) (l m : List AzBigExpFloat) :
    ((Spec.sum (l.map (exactMul · (ofAzNat w.den)) ++ m)).bind fun s => Spec.div s ((w.den.toNat : ℝ) : EReal))
      = CSpec.bind₂ Spec.add (Spec.sum l) ((Spec.sum m).bind fun s => Spec.div s ((w.den.toNat : ℝ) : EReal)) := by
  rw [spec_sum_append]
  unfold CSpec.bind₂
  rw [bind_add_div (den_pos w), spec_sum_map_div]

theorem spec_sum_mulTerms_div (sn : Bool) (z : AzComplexBigExpFloat) (w : AzGaussianRat) :
    ((Spec.sum (mulTerms sn z (ofAzGaussianInt w.num))).bind fun s => Spec.div s ((w.den.toNat : ℝ) : EReal))
      = partV sn (CSpec.mulRaw (toCVal z) (CVal.ofComplex w.toComplex)) := by
  rw [ofComplex_toComplex]
  cases sn
  · exact sum_sub_div (den_pos w) _ _ _ _
  · exact sum_add_div (den_pos w) _ _ _ _

theorem spec_sum_negMulTerms_div (sn : Bool) (z : AzComplexBigExpFloat) (w : AzGaussianRat) :
    ((Spec.sum (negMulTerms sn z (ofAzGaussianInt w.num))).bind fun s => Spec.div s ((w.den.toNat : ℝ) : EReal))
      = (partV sn (CSpec.mulRaw (toCVal z) (CVal.ofComplex w.toComplex))).map fun x => -x := by
  rw [ofComplex_toComplex]
  cases sn
  · exact neg_sum_div (den_pos w) _ _ _ _
  · exact neg_sum_neg_div (den_pos w) _ _ _ _

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) (x y z w : AzComplexBigExpFloat) (q : AzGaussianRat)

/-! ### All operands -/

/-- **`x + y·z`**. -/
theorem addMulPrecRound_eq : addMulPrecRound x y z pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.addMul (toCVal x) (toCVal y) (toCVal z)) := by
  unfold addMulPrecRound
  rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_cons, spec_sum_cons, spec_sum_mulTerms, spec_sum_mulTerms]
  rfl

/-- **`x − y·z`**. -/
theorem subMulPrecRound_eq : subMulPrecRound x y z pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.subMul (toCVal x) (toCVal y) (toCVal z)) := by
  unfold subMulPrecRound
  rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_cons, spec_sum_cons, spec_sum_negMulTerms, spec_sum_negMulTerms, bind_add_neg, bind_add_neg]
  rfl

/-- **`x·y + z·w`**. -/
theorem mulAddMulPrecRound_eq : mulAddMulPrecRound x y z w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.mulAddMul (toCVal x) (toCVal y) (toCVal z) (toCVal w)) := by
  unfold mulAddMulPrecRound
  rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_append, spec_sum_append]
  simp only [spec_sum_mulTerms]
  rfl

/-- **`x·y − z·w`**. -/
theorem mulSubMulPrecRound_eq : mulSubMulPrecRound x y z w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.mulSubMul (toCVal x) (toCVal y) (toCVal z) (toCVal w)) := by
  unfold mulSubMulPrecRound
  rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_append, spec_sum_append]
  simp only [spec_sum_mulTerms, spec_sum_negMulTerms, bind₂_add_neg]
  rfl

/-- **`x·y + z·q`** for a Gaussian rational `q`. -/
theorem mulAddMulGaussianRatPrecRound_eq : mulAddMulGaussianRatPrecRound x y z q pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.mulAddMul (toCVal x) (toCVal y) (toCVal z) (CVal.ofComplex q.toComplex)) := by
  unfold mulAddMulGaussianRatPrecRound
  dsimp only
  rw [sumDiv_den, sumDiv_den, spec_sum_append_div, spec_sum_append_div, spec_sum_mulTerms_div, spec_sum_mulTerms_div, spec_sum_mulTerms, spec_sum_mulTerms]
  rfl

/-- **`x·y − z·q`** for a Gaussian rational `q`. -/
theorem mulSubMulGaussianRatPrecRound_eq : mulSubMulGaussianRatPrecRound x y z q pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.mulSubMul (toCVal x) (toCVal y) (toCVal z) (CVal.ofComplex q.toComplex)) := by
  unfold mulSubMulGaussianRatPrecRound
  dsimp only
  rw [sumDiv_den, sumDiv_den, spec_sum_append_div, spec_sum_append_div]
  simp only [spec_sum_negMulTerms_div, spec_sum_mulTerms, bind₂_add_neg]
  rfl

theorem spec_sum_map (xs : List AzComplexBigExpFloat) :
    (Spec.sum (xs.map re), Spec.sum (xs.map im)) = CSpec.sum (xs.map toCVal) := by
  induction xs with
  | nil => exact Prod.ext (by simp [Spec.sum, CSpec.sum, CVal.ofComplex]) (by simp [Spec.sum, CSpec.sum, CVal.ofComplex])
  | cons x l ih =>
    have e : CSpec.sum ((x :: l).map toCVal) = CSpec.add (toCVal x) (CSpec.sum (l.map toCVal)) := rfl
    rw [e, ← ih]
    rfl

/-- **The sum of a list.** -/
theorem sumPrecRound_eq_roundCVal (xs : List AzComplexBigExpFloat) : sumPrecRound xs pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.sum (xs.map toCVal)) := by
  unfold sumPrecRound
  rw [AzBigExpFloat.sumPrecRound_eq, AzBigExpFloat.sumPrecRound_eq, ← spec_sum_map]
  rfl

theorem spec_sum_dot (sn : Bool) (zs ws : List AzComplexBigExpFloat) :
    Spec.sum (List.zipWith (mulTerms sn) zs ws).flatten = partV sn (CSpec.dot (zs.map toCVal) (ws.map toCVal)) := by
  have h0 : Spec.sum [] = partV sn (CSpec.dot [] []) := by cases sn <;> simp [Spec.sum, partV, CSpec.dot, CSpec.sum, CVal.ofComplex]
  induction zs generalizing ws with
  | nil => exact h0
  | cons z zs ih =>
    cases ws with
    | nil => exact h0
    | cons w ws =>
      rw [List.zipWith_cons_cons, List.flatten_cons, spec_sum_append, ih, spec_sum_mulTerms]
      cases sn <;> rfl

/-- **The dot product.** -/
theorem dotPrecRound_eq (zs ws : List AzComplexBigExpFloat) : dotPrecRound zs ws pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.dot (zs.map toCVal) (ws.map toCVal)) := by
  unfold dotPrecRound
  rw [AzBigExpFloat.sumPrecRound_eq, AzBigExpFloat.sumPrecRound_eq, spec_sum_dot, spec_sum_dot]
  rfl

/-! ### Finite operands -/

variable {x y z w}

/-- **`x + y·z` is correctly rounded.** -/
theorem addMulPrecRound_eq_roundC (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true) :
    addMulPrecRound x y z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex x + toComplex y * toComplex z) := by
  rw [addMulPrecRound_eq, toCVal_of_isFinite hx, toCVal_of_isFinite hy, toCVal_of_isFinite hz, addMul_ofComplex, roundC]

/-- **`x − y·z` is correctly rounded.** -/
theorem subMulPrecRound_eq_roundC (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true) :
    subMulPrecRound x y z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex x - toComplex y * toComplex z) := by
  rw [subMulPrecRound_eq, toCVal_of_isFinite hx, toCVal_of_isFinite hy, toCVal_of_isFinite hz, subMul_ofComplex, roundC]

/-- **`x·y + z·w` is correctly rounded.** -/
theorem mulAddMulPrecRound_eq_roundC (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true) (hw : w.isFinite = true) :
    mulAddMulPrecRound x y z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex x * toComplex y + toComplex z * toComplex w) := by
  rw [mulAddMulPrecRound_eq, toCVal_of_isFinite hx, toCVal_of_isFinite hy, toCVal_of_isFinite hz, toCVal_of_isFinite hw, CSpec.mulAddMul_ofComplex, roundC]

/-- **`x·y − z·w` is correctly rounded.** -/
theorem mulSubMulPrecRound_eq_roundC (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true) (hw : w.isFinite = true) :
    mulSubMulPrecRound x y z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex x * toComplex y - toComplex z * toComplex w) := by
  rw [mulSubMulPrecRound_eq, toCVal_of_isFinite hx, toCVal_of_isFinite hy, toCVal_of_isFinite hz, toCVal_of_isFinite hw, CSpec.mulSubMul_ofComplex, roundC]

/-- **`x·y + z·q` is correctly rounded.** -/
theorem mulAddMulGaussianRatPrecRound_eq_roundC (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true) :
    mulAddMulGaussianRatPrecRound x y z q pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex x * toComplex y + toComplex z * q.toComplex) := by
  rw [mulAddMulGaussianRatPrecRound_eq, toCVal_of_isFinite hx, toCVal_of_isFinite hy, toCVal_of_isFinite hz, CSpec.mulAddMul_ofComplex, roundC]

/-- **`x·y − z·q` is correctly rounded.** -/
theorem mulSubMulGaussianRatPrecRound_eq_roundC (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true) :
    mulSubMulGaussianRatPrecRound x y z q pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex x * toComplex y - toComplex z * q.toComplex) := by
  rw [mulSubMulGaussianRatPrecRound_eq, toCVal_of_isFinite hx, toCVal_of_isFinite hy, toCVal_of_isFinite hz, CSpec.mulSubMul_ofComplex, roundC]

/-- **The sum of a list is correctly rounded.** -/
theorem sumPrecRound_eq_roundC {xs : List AzComplexBigExpFloat} (h : ∀ x ∈ xs, x.isFinite = true) :
    sumPrecRound xs pRe pIm mRe mIm = roundC pRe pIm mRe mIm (xs.map toComplex).sum := by
  rw [sumPrecRound_eq_roundCVal, List.map_congr_left (g := CVal.ofComplex ∘ toComplex) (fun x hx => toCVal_of_isFinite (h x hx)), ← List.map_map,
    CSpec.sum_ofComplex, roundC]

/-- **The dot product is correctly rounded.** -/
theorem dotPrecRound_eq_roundC {zs ws : List AzComplexBigExpFloat} (hz : ∀ z ∈ zs, z.isFinite = true) (hw : ∀ w ∈ ws, w.isFinite = true) :
    dotPrecRound zs ws pRe pIm mRe mIm = roundC pRe pIm mRe mIm (List.zipWith (fun z w => toComplex z * toComplex w) zs ws).sum := by
  have key : ∀ {l : List AzComplexBigExpFloat}, (∀ z ∈ l, z.isFinite = true) → l.map toCVal = (l.map toComplex).map CVal.ofComplex := fun h => by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => toCVal_of_isFinite (h x hx)
  rw [dotPrecRound_eq, key hz, key hw, CSpec.dot_ofComplex, List.zipWith_map, roundC]

end

end AzComplexBigExpFloat

end Azurite
