/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Fused
public import Azurite.AzComplexFloat.Product
public import Azurite.AzComplexFloat.Equiv.Arith
public import Azurite.AzComplexBigExpFloat.Equiv.Product

@[expose] public section

/-!
# Correctness of fused operations, sums and products on `AzComplexFloat`

For **all** operands each part is the fitted correct rounding of the specification of `AzComplexBigExpFloat/Equiv/Fused.lean` or `Equiv/Product.lean`.  The signs of exact zeros are
explicit in the statements; for products they are `productZeroSigns`, which is a definition.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (CVal roundCVal toCVal roundC toComplex)
open AzComplexBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) (x y z w : AzComplexFloat) (q : AzGaussianRat)

/-- **`x + y·z`**. -/
theorem addMulPrecRound_eq : addMulPrecRound x y z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.addMul x.toCVal y.toCVal z.toCVal)) pRe pIm mRe mIm
      (termsZeroSign ((x.re.isZero, x.re.signBit) :: mulSignTerms false y z) mRe)
      (termsZeroSign ((x.im.isZero, x.im.signBit) :: mulSignTerms true y z) mIm) := by
  rw [addMulPrecRound, AzComplexBigExpFloat.addMulPrecRound_eq]
  rfl

/-- **`x − y·z`**. -/
theorem subMulPrecRound_eq : subMulPrecRound x y z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.subMul x.toCVal y.toCVal z.toCVal)) pRe pIm mRe mIm
      (termsZeroSign ((x.re.isZero, x.re.signBit) :: negMulSignTerms false y z) mRe)
      (termsZeroSign ((x.im.isZero, x.im.signBit) :: negMulSignTerms true y z) mIm) := by
  rw [subMulPrecRound, AzComplexBigExpFloat.subMulPrecRound_eq]
  rfl

/-- **`x·y + z·w`**. -/
theorem mulAddMulPrecRound_eq : mulAddMulPrecRound x y z w pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.mulAddMul x.toCVal y.toCVal z.toCVal w.toCVal)) pRe pIm mRe mIm
      (termsZeroSign (mulSignTerms false x y ++ mulSignTerms false z w) mRe) (termsZeroSign (mulSignTerms true x y ++ mulSignTerms true z w) mIm) := by
  rw [mulAddMulPrecRound, AzComplexBigExpFloat.mulAddMulPrecRound_eq]
  rfl

/-- **`x·y − z·w`**. -/
theorem mulSubMulPrecRound_eq : mulSubMulPrecRound x y z w pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.mulSubMul x.toCVal y.toCVal z.toCVal w.toCVal)) pRe pIm mRe mIm
      (termsZeroSign (mulSignTerms false x y ++ negMulSignTerms false z w) mRe)
      (termsZeroSign (mulSignTerms true x y ++ negMulSignTerms true z w) mIm) := by
  rw [mulSubMulPrecRound, AzComplexBigExpFloat.mulSubMulPrecRound_eq]
  rfl

/-- **`x·y + z·q`** for a Gaussian rational `q`. -/
theorem mulAddMulGaussianRatPrecRound_eq : mulAddMulGaussianRatPrecRound x y z q pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.mulAddMul x.toCVal y.toCVal z.toCVal (CVal.ofComplex q.toComplex))) pRe pIm mRe mIm
      (termsZeroSign (mulSignTerms false x y ++ mulRatSignTerms false z q) mRe)
      (termsZeroSign (mulSignTerms true x y ++ mulRatSignTerms true z q) mIm) := by
  rw [mulAddMulGaussianRatPrecRound, AzComplexBigExpFloat.mulAddMulGaussianRatPrecRound_eq]
  rfl

/-- **`x·y − z·q`** for a Gaussian rational `q`. -/
theorem mulSubMulGaussianRatPrecRound_eq : mulSubMulGaussianRatPrecRound x y z q pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.mulSubMul x.toCVal y.toCVal z.toCVal (CVal.ofComplex q.toComplex))) pRe pIm mRe mIm
      (termsZeroSign (mulSignTerms false x y ++ negMulRatSignTerms false z q) mRe)
      (termsZeroSign (mulSignTerms true x y ++ negMulRatSignTerms true z q) mIm) := by
  rw [mulSubMulGaussianRatPrecRound, AzComplexBigExpFloat.mulSubMulGaussianRatPrecRound_eq]
  rfl

/-- **The sum of a list.** -/
theorem sumPrecRound_eq (xs : List AzComplexFloat) : sumPrecRound xs pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.sum (xs.map fun x => x.toCVal))) pRe pIm mRe mIm
      (termsZeroSign (xs.map fun x => (x.re.isZero, x.re.signBit)) mRe) (termsZeroSign (xs.map fun x => (x.im.isZero, x.im.signBit)) mIm) := by
  rw [sumPrecRound, AzComplexBigExpFloat.sumPrecRound_eq_roundCVal, List.map_map]
  rfl

/-- **The dot product.** -/
theorem dotPrecRound_eq (zs ws : List AzComplexFloat) : dotPrecRound zs ws pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.dot (zs.map fun x => x.toCVal) (ws.map fun x => x.toCVal))) pRe pIm mRe mIm
      (termsZeroSign (List.zipWith (mulSignTerms false) zs ws).flatten mRe) (termsZeroSign (List.zipWith (mulSignTerms true) zs ws).flatten mIm) := by
  rw [dotPrecRound, AzComplexBigExpFloat.dotPrecRound_eq, List.map_map, List.map_map]
  rfl

omit [NeZero pRe] [NeZero pIm] in
theorem fitC_congr_sign {r : AzComplexBigExpFloat.Rounded} {s t s' t' : Bool} (h1 : r.1.re.isZero = true → s = s') (h2 : r.1.im.isZero = true → t = t') :
    fitC r pRe pIm mRe mIm s t = fitC r pRe pIm mRe mIm s' t' := by
  have key : ∀ (x : AzBigExpFloat) (o : Ordering) (p : ℕ) (m : RoundingMode) (a b : Bool), (x.isZero = true → a = b) →
      AzFloat.fitRange (x, o) p m a = AzFloat.fitRange (x, o) p m b := fun x o p m a b h => by
    cases x with
    | zero => rw [h rfl]
    | _ => rfl
  unfold fitC
  rw [key _ _ _ _ _ _ h1, key _ _ _ _ _ _ h2]

/-- **The product of a list.** -/
theorem productPrecRound_eq (xs : List AzComplexFloat) : productPrecRound xs pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.product (xs.map fun x => x.toCVal))) pRe pIm mRe mIm
      (productZeroSigns mRe mIm xs).1 (productZeroSigns mRe mIm xs).2 := by
  have e : AzComplexBigExpFloat.productPrecRound (xs.map toBig) pRe pIm mRe mIm
      = roundCVal pRe pIm mRe mIm (CSpec.product (xs.map fun x => x.toCVal)) := by
    rw [AzComplexBigExpFloat.productPrecRound_eq, List.map_map]; rfl
  unfold productPrecRound
  rw [e]
  dsimp only
  refine fitC_congr_sign _ _ _ _ (fun h => ?_) (fun h => ?_) <;> rw [h] <;> simp

/-- **The product is correctly rounded** for finite factors. -/
theorem productPrecRound_eq_roundC {xs : List AzComplexFloat} (h : ∀ x ∈ xs, x.toBig.isFinite = true) : productPrecRound xs pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (xs.map fun x => toComplex x.toBig).prod) pRe pIm mRe mIm
      (productZeroSigns mRe mIm xs).1 (productZeroSigns mRe mIm xs).2 := by
  rw [productPrecRound_eq, show (xs.map fun x => x.toCVal) = (xs.map fun x => toComplex x.toBig).map CVal.ofComplex by
    rw [List.map_map]; exact List.map_congr_left fun x hx => AzComplexBigExpFloat.toCVal_of_isFinite (h x hx), CSpec.product_ofComplex, roundC]

end Azurite.AzComplexFloat
