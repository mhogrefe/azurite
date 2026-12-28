/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowSeries

@[expose] public section

/-!
# The parts of a product of many complex floats

A product `∏ (aₖ + bₖ i)` of finite floats has up to `2^(n−1)` terms in each part, whose exponents can be extremely different: the real part of
`(1 + 2^(−10^22) i)(1 + 2^(−10^23) i)` is `1 − 2^(−11·10^22)`.  So a part is a sum of floats that are not added (`Sparse`), except for terms with close
exponents (`mergeClose`); normally there is only one such float, the exact part.

If there are many of them, only the largest are kept, and the others are replaced by a bound for their sum (`trim`).  `sparseProd (some m)` keeps at most `m` in each
part of each intermediate product; if the rounding cannot be decided from that (`finProductPart`), more of them are kept, and at last all of them
(`sparseProd none`), which is exact.  So the cost is that of a product tree, times a factor that depends on how many terms are needed.
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat

/-! ### Sums of floats -/

/-- Add neighbours with close exponents. -/
def mergeClose : List AzBigExpFloat → List AzBigExpFloat
  | [] => []
  | x :: l => match mergeClose l with
    | [] => [x]
    | y :: m =>
      if (expOf x - expOf y).abs ≤ AzNat.ofNat (x.precision?.getD 0 + y.precision?.getD 0 + 64) then exactAdd x y :: m else x :: y :: m

/-- The terms without zeros, the largest first, those with close exponents added. -/
def normTerms (l : List AzBigExpFloat) : List AzBigExpFloat :=
  (mergeClose ((l.filter fun x => !x.isZero).mergeSort fun x y => decide (expOf y ≤ expOf x))).filter fun x => !x.isZero

/-- An upper bound for the sum of the absolute values. -/
def absSum (l : List AzBigExpFloat) : AzBigExpFloat := l.foldr (fun x s => upAdd x.abs s) .zero

/-- The largest `m` terms, and a bound for the sum of the others. -/
def trim (m : Option ℕ) (l : List AzBigExpFloat) : List AzBigExpFloat × AzBigExpFloat :=
  match m with
  | none => (normTerms l, .zero)
  | some m => let l := normTerms l; (l.take m, absSum (l.drop m))

/-- The parts of a complex number: each is the sum of the terms, up to an error of at most the bound. -/
structure Sparse where
  /-- The terms of the real part and a bound for the rest. -/
  re : List AzBigExpFloat × AzBigExpFloat
  /-- The terms of the imaginary part and a bound for the rest. -/
  im : List AzBigExpFloat × AzBigExpFloat

/-- A bound for the error of the product of two sums. -/
def restMul (x y : List AzBigExpFloat × AzBigExpFloat) : AzBigExpFloat :=
  upAdd (upMul (absSum x.1) y.2) (upMul x.2 (upAdd (absSum y.1) y.2))

/-- The products of the terms. -/
def mulLists (l m : List AzBigExpFloat) : List AzBigExpFloat := l.flatMap fun x => m.map (exactMul x)

/-- The product of two numbers. -/
def Sparse.mul (m : Option ℕ) (z w : Sparse) : Sparse :=
  let r := trim m (mulLists z.re.1 w.re.1 ++ (mulLists z.im.1 w.im.1).map fun x => -x)
  let i := trim m (mulLists z.re.1 w.im.1 ++ mulLists z.im.1 w.re.1)
  ⟨(r.1, upAdd r.2 (upAdd (restMul z.re w.re) (restMul z.im w.im))), (i.1, upAdd i.2 (upAdd (restMul z.re w.im) (restMul z.im w.re)))⟩

/-- A complex float. -/
def Sparse.ofComplex (z : AzComplexBigExpFloat) : Sparse := ⟨([z.re], .zero), ([z.im], .zero)⟩

/-- The product of a list, as a tree of the depth `d`. -/
def sparseTree (m : Option ℕ) : ℕ → List AzComplexBigExpFloat → Sparse
  | _, [] => ⟨([.one], .zero), ([.zero], .zero)⟩
  | _, [z] => .ofComplex z
  | 0, z :: l => (Sparse.ofComplex z).mul m (sparseTree m 0 l)
  | d + 1, l => (sparseTree m d (l.take (l.length / 2))).mul m (sparseTree m d (l.drop (l.length / 2)))

/-- The product of a list. -/
def sparseProd (m : Option ℕ) (l : List AzComplexBigExpFloat) : Sparse := sparseTree m (Nat.log2 l.length + 1) l

/-! ### Correctness -/

/-- A sum of terms with a bound for the rest describes `x`. -/
def IsSum (l : List AzBigExpFloat × AzBigExpFloat) (x : ℝ) : Prop := AllFinite l.1 ∧ AtLeast l.2 |x - realSum l.1|

def Sparse.IsFor (z : Sparse) (c : ℂ) : Prop := IsSum z.re c.re ∧ IsSum z.im c.im

theorem AllFinite.append {l m : List AzBigExpFloat} (hl : AllFinite l) (hm : AllFinite m) : AllFinite (l ++ m) :=
  fun x hx => (List.mem_append.mp hx).elim (hl x) (hm x)

theorem filter_nonzero_spec {l : List AzBigExpFloat} (hl : AllFinite l) :
    AllFinite (l.filter fun x => !x.isZero) ∧ realSum (l.filter fun x => !x.isZero) = realSum l := by
  refine ⟨fun x hx => hl x (List.mem_filter.mp hx).1, ?_⟩
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [List.filter_cons]
    split_ifs with h
    · rw [realSum_cons, realSum_cons, ih]
    · have h0 : x.isZero = true := by simpa using h
      rw [ih, realSum_cons, (by cases x <;> simp_all [isZero] : x = .zero), show fval .zero = 0 from rfl, zero_add]

theorem mergeClose_spec {l : List AzBigExpFloat} (hl : AllFinite l) : AllFinite (mergeClose l) ∧ realSum (mergeClose l) = realSum l := by
  induction l with
  | nil => exact ⟨hl, rfl⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    unfold mergeClose
    split
    · next h =>
      rw [h] at h2
      refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, ?_⟩
      rw [realSum_cons, realSum_cons, ← h2]
    · next y m h =>
      rw [h] at h1 h2
      have hy := h1 y List.mem_cons_self
      have hm : AllFinite m := fun z hz => h1 z (List.mem_cons_of_mem _ hz)
      rw [realSum_cons] at h2
      split_ifs
      · refine ⟨fun z hz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact isFinite_exactAdd hx hy
          · exact hm z hz
        · rw [realSum_cons, realSum_cons, fval_exactAdd hx hy, ← h2]; ring
      · refine ⟨fun z hz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact hx
          · exact h1 z hz
        · rw [realSum_cons, realSum_cons, realSum_cons, ← h2]

theorem normTerms_spec {l : List AzBigExpFloat} (hl : AllFinite l) : AllFinite (normTerms l) ∧ realSum (normTerms l) = realSum l := by
  obtain ⟨h1, h2⟩ := filter_nonzero_spec hl
  have hp := List.mergeSort_perm (l.filter fun x => !x.isZero) fun x y => decide (expOf y ≤ expOf x)
  obtain ⟨h3, h4⟩ := mergeClose_spec (l := (l.filter fun x => !x.isZero).mergeSort fun x y => decide (expOf y ≤ expOf x))
    fun x hx => h1 x (hp.mem_iff.mp hx)
  obtain ⟨h5, h6⟩ := filter_nonzero_spec h3
  exact ⟨h5, h6.trans (h4.trans (((hp.map fval).sum_eq).trans h2))⟩

theorem atLeast_zero : AtLeast .zero 0 := ⟨0, by rw [toVal_zero, EReal.coe_zero], le_rfl, le_rfl⟩

theorem absSum_spec {l : List AzBigExpFloat} (hl : AllFinite l) : AtLeast (absSum l) |realSum l| := by
  induction l with
  | nil => rw [realSum_nil, abs_zero]; exact atLeast_zero
  | cons x l ih =>
    rw [realSum_cons]
    exact ((atLeast_abs (hl x List.mem_cons_self)).add (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))).mono (abs_nonneg _) (abs_add_le _ _)

theorem trim_spec (m : Option ℕ) {l : List AzBigExpFloat} (hl : AllFinite l) : IsSum (trim m l) (realSum l) := by
  obtain ⟨h1, h2⟩ := normTerms_spec hl
  cases m with
  | none => exact ⟨h1, by rw [show (trim none l).1 = normTerms l from rfl, h2, sub_self, abs_zero]; exact atLeast_zero⟩
  | some m =>
    refine ⟨fun x hx => h1 x (List.mem_of_mem_take hx), ?_⟩
    have h3 : realSum (normTerms l) = realSum ((normTerms l).take m) + realSum ((normTerms l).drop m) := by
      rw [← realSum_append_list, List.take_append_drop]
    show AtLeast (absSum ((normTerms l).drop m)) |realSum l - realSum ((normTerms l).take m)|
    rw [← h2, h3, add_sub_cancel_left]
    exact absSum_spec fun x hx => h1 x (List.mem_of_mem_drop hx)

theorem mulLists_spec {l m : List AzBigExpFloat} (hl : AllFinite l) (hm : AllFinite m) :
    AllFinite (mulLists l m) ∧ realSum (mulLists l m) = realSum l * realSum m := by
  induction l with
  | nil => exact ⟨fun x hx => by simp [mulLists] at hx, by simp [mulLists]⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    have e : mulLists (x :: l) m = m.map (exactMul x) ++ mulLists l m := rfl
    have h3 : AllFinite (m.map (exactMul x)) ∧ realSum (m.map (exactMul x)) = fval x * realSum m := by
      clear h1 h2 ih e
      induction m with
      | nil => exact ⟨fun x hx => by simp at hx, by simp⟩
      | cons y m ih =>
        obtain ⟨h1, h2⟩ := ih fun z hz => hm z (List.mem_cons_of_mem _ hz)
        have hy := hm y List.mem_cons_self
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact isFinite_exactMul hx hy
          · exact h1 z hz
        · rw [List.map_cons, realSum_cons, realSum_cons, fval_exactMul hx hy, h2]; ring
    rw [e]
    exact ⟨h3.1.append h1, by rw [realSum_append_list, h3.2, h2, realSum_cons]; ring⟩

theorem negList_spec {l : List AzBigExpFloat} (hl : AllFinite l) :
    AllFinite (l.map fun x => -x) ∧ realSum (l.map fun x => -x) = -realSum l := by
  induction l with
  | nil => exact ⟨fun x hx => by simp at hx, by simp⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact isFinite_neg hx
      · exact h1 z hz
    · rw [List.map_cons, realSum_cons, realSum_cons, fval_neg hx, h2]; ring

theorem restMul_spec {x y : List AzBigExpFloat × AzBigExpFloat} {a b : ℝ} (hx : IsSum x a) (hy : IsSum y b) :
    AtLeast (restMul x y) |a * b - realSum x.1 * realSum y.1| := by
  refine (((absSum_spec hx.1).mul hy.2).add (hx.2.mul ((absSum_spec hy.1).add hy.2))).mono (abs_nonneg _) ?_
  set A := realSum x.1
  set B := realSum y.1
  have e : a * b - A * B = A * (b - B) + (a - A) * (B + (b - B)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  exact abs_add_le _ _

theorem isSum_combine {l : List AzBigExpFloat × AzBigExpFloat} {s x : ℝ} {t : AzBigExpFloat} (h : IsSum l s) (ht : AtLeast t |x - s|) :
    IsSum (l.1, upAdd l.2 t) x := by
  refine ⟨h.1, (h.2.add ht).mono (abs_nonneg _) ?_⟩
  have e : x - realSum l.1 = (s - realSum l.1) + (x - s) := by ring
  show |x - realSum l.1| ≤ _
  rw [e]
  exact abs_add_le _ _

theorem Sparse.mul_isFor (m : Option ℕ) {z w : Sparse} {c d : ℂ} (hz : z.IsFor c) (hw : w.IsFor d) : (z.mul m w).IsFor (c * d) := by
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨w1, w2⟩ := hw
  constructor
  · obtain ⟨f1, s1⟩ := mulLists_spec z1.1 w1.1
    obtain ⟨f2, s2⟩ := mulLists_spec z2.1 w2.1
    obtain ⟨f3, s3⟩ := negList_spec f2
    refine isSum_combine (trim_spec m (f1.append f3)) (((restMul_spec z1 w1).add (restMul_spec z2 w2)).mono (abs_nonneg _) ?_)
    rw [realSum_append_list, s3, s1, s2, Complex.mul_re,
      show c.re * d.re - c.im * d.im - (realSum z.re.1 * realSum w.re.1 + -(realSum z.im.1 * realSum w.im.1))
        = (c.re * d.re - realSum z.re.1 * realSum w.re.1) - (c.im * d.im - realSum z.im.1 * realSum w.im.1) by ring]
    exact abs_sub _ _
  · obtain ⟨f1, s1⟩ := mulLists_spec z1.1 w2.1
    obtain ⟨f2, s2⟩ := mulLists_spec z2.1 w1.1
    refine isSum_combine (trim_spec m (f1.append f2)) (((restMul_spec z1 w2).add (restMul_spec z2 w1)).mono (abs_nonneg _) ?_)
    rw [realSum_append_list, s1, s2, Complex.mul_im,
      show c.re * d.im + c.im * d.re - (realSum z.re.1 * realSum w.im.1 + realSum z.im.1 * realSum w.re.1)
        = (c.re * d.im - realSum z.re.1 * realSum w.im.1) + (c.im * d.re - realSum z.im.1 * realSum w.re.1) by ring]
    exact abs_add_le _ _

theorem isSum_singleton {x : AzBigExpFloat} (hx : x.isFinite = true) : IsSum ([x], .zero) (fval x) :=
  ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, by
    show AtLeast .zero |fval x - realSum [x]|
    rw [realSum_cons, realSum_nil, add_zero, sub_self, abs_zero]; exact atLeast_zero⟩

theorem ofComplex_isFor {z : AzComplexBigExpFloat} (h1 : z.re.isFinite = true) (h2 : z.im.isFinite = true) : (Sparse.ofComplex z).IsFor (toComplex z) :=
  ⟨isSum_singleton h1, isSum_singleton h2⟩

theorem sparseTree_isFor (m : Option ℕ) (d : ℕ) (l : List AzComplexBigExpFloat) (hl : ∀ z ∈ l, z.isFinite = true) :
    (sparseTree m d l).IsFor (l.map toComplex).prod := by
  induction d, l using sparseTree.induct with
  | case1 d =>
    unfold sparseTree
    exact ⟨by simpa [fval_of_toVal_coe toVal_one'] using isSum_singleton (x := .one) rfl, by simpa [show fval .zero = 0 from rfl] using isSum_singleton (x := .zero) rfl⟩
  | case2 d z =>
    unfold sparseTree
    obtain ⟨h1, h2⟩ := (isFinite_iff z).mp (hl z List.mem_cons_self)
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ofComplex_isFor h1 h2
  | case3 z l hne ih =>
    obtain ⟨h1, h2⟩ := (isFinite_iff z).mp (hl z List.mem_cons_self)
    rw [List.map_cons, List.prod_cons, sparseTree.eq_3 _ _ _ hne]
    exact Sparse.mul_isFor m (ofComplex_isFor h1 h2) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
  | case4 d l h1 h2 ih1 ih2 =>
    rw [sparseTree]
    · have e : (l.map toComplex).prod = ((l.take (l.length / 2)).map toComplex).prod * ((l.drop (l.length / 2)).map toComplex).prod := by
        rw [← List.prod_append, ← List.map_append, List.take_append_drop]
      rw [e]
      exact Sparse.mul_isFor m (ih1 fun z hz => hl z (List.mem_of_mem_take hz)) (ih2 fun z hz => hl z (List.mem_of_mem_drop hz))
    · exact h1
    · exact h2

/-! ### The exact product -/

/-- The terms are the whole number. -/
def Sparse.Exact (z : Sparse) : Prop := z.re.2 = .zero ∧ z.im.2 = .zero

theorem upMul_zero {x : AzBigExpFloat} (hx : x.isFinite = true) : upMul x .zero = .zero ∧ upMul .zero x = .zero := by
  constructor <;> unfold upMul <;> rw [mulPrecRound_eq_liftVal₂] <;> unfold liftVal₂ <;>
    rw [toVal_of_isFinite hx, toVal_zero, ← EReal.coe_zero, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]
  · rw [mul_zero, EReal.coe_zero, roundVal_zero]
  · rw [zero_mul, EReal.coe_zero, roundVal_zero]

theorem upAdd_zero : upAdd .zero .zero = .zero := by
  unfold upAdd
  rw [addPrecRound_eq_liftVal₂]
  unfold liftVal₂
  rw [toVal_zero, ← EReal.coe_zero, Option.bind_some, Option.bind_some, Spec.add_coe_coe, add_zero, EReal.coe_zero, roundVal_zero]

theorem restMul_exact {x y : List AzBigExpFloat × AzBigExpFloat} {a b : ℝ} (hx : IsSum x a) (hy : IsSum y b) (hx0 : x.2 = .zero) (hy0 : y.2 = .zero) :
    restMul x y = .zero := by
  obtain ⟨u, hu, -⟩ := absSum_spec hx.1
  obtain ⟨v, hv, -⟩ := absSum_spec hy.1
  obtain ⟨w, hw, -⟩ := (absSum_spec hy.1).add atLeast_zero
  unfold restMul
  rw [hx0, hy0, (upMul_zero (isFinite_of_toVal_coe hu)).1, (upMul_zero (isFinite_of_toVal_coe hw)).2, upAdd_zero]

theorem Sparse.mul_exact {z w : Sparse} {c d : ℂ} (hz : z.IsFor c) (hw : w.IsFor d) (hz0 : z.Exact) (hw0 : w.Exact) : (z.mul none w).Exact := by
  constructor
  · show upAdd .zero (upAdd (restMul z.re w.re) (restMul z.im w.im)) = .zero
    rw [restMul_exact hz.1 hw.1 hz0.1 hw0.1, restMul_exact hz.2 hw.2 hz0.2 hw0.2, upAdd_zero, upAdd_zero]
  · show upAdd .zero (upAdd (restMul z.re w.im) (restMul z.im w.re)) = .zero
    rw [restMul_exact hz.1 hw.2 hz0.1 hw0.2, restMul_exact hz.2 hw.1 hz0.2 hw0.1, upAdd_zero, upAdd_zero]

theorem sparseTree_exact (d : ℕ) (l : List AzComplexBigExpFloat) (hl : ∀ z ∈ l, z.isFinite = true) : (sparseTree none d l).Exact := by
  induction d, l using sparseTree.induct with
  | case1 d => unfold sparseTree; exact ⟨rfl, rfl⟩
  | case2 d z => unfold sparseTree; exact ⟨rfl, rfl⟩
  | case3 z l hne ih =>
    rw [sparseTree.eq_3 _ _ _ hne]
    obtain ⟨h1, h2⟩ := (isFinite_iff z).mp (hl z List.mem_cons_self)
    have hl' : ∀ y ∈ l, y.isFinite = true := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    exact Sparse.mul_exact (ofComplex_isFor h1 h2) (sparseTree_isFor none 0 l hl') ⟨rfl, rfl⟩ (ih hl')
  | case4 d l h1 h2 ih1 ih2 =>
    have hl1 : ∀ z ∈ l.take (l.length / 2), z.isFinite = true := fun z hz => hl z (List.mem_of_mem_take hz)
    have hl2 : ∀ z ∈ l.drop (l.length / 2), z.isFinite = true := fun z hz => hl z (List.mem_of_mem_drop hz)
    rw [sparseTree]
    · exact Sparse.mul_exact (sparseTree_isFor none d _ hl1) (sparseTree_isFor none d _ hl2) (ih1 hl1) (ih2 hl2)
    · exact h1
    · exact h2

/-! ### Rounding a part -/

/-- A part. -/
def Sparse.part (sn : Bool) (z : Sparse) : List AzBigExpFloat × AzBigExpFloat := if sn then z.im else z.re

/-- The rounded sum, if it does not depend on the rest. -/
def roundSparse (l : List AzBigExpFloat × AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if l.2.isZero then some (sumPrecRound l.1 p mode)
  else
    let t := l.2 <<< AzInt.ofInt 1
    roundingPossible (fun p mode => sumPrecRound (l.1 ++ [-t]) p mode) (fun p mode => sumPrecRound (l.1 ++ [t]) p mode) p mode

theorem roundSparse_spec {l : List AzBigExpFloat × AzBigExpFloat} {x : ℝ} (h : IsSum l x) (p : ℕ) [NeZero p] (mode : RoundingMode)
    {r : AzBigExpFloat × Ordering} (hr : roundSparse l p mode = some r) : r = roundVal p mode (some (x : EReal)) := by
  obtain ⟨h1, v, hv, h0, h2⟩ := h
  unfold roundSparse at hr
  split_ifs at hr with hz
  · obtain rfl := Option.some.inj hr
    have e : l.2 = .zero := by cases hl : l.2 <;> simp_all [isZero]
    rw [e, toVal_zero, ← EReal.coe_zero, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
    rw [← hv] at h2
    have hx : x = realSum l.1 := sub_eq_zero.mp (abs_nonpos_iff.mp h2)
    rw [sumPrecRound_eq, spec_sum_of_finite h1, hx]
  · have hv0 : v ≠ 0 := fun e => hz (by
      rw [e] at hv
      rw [eq_zero_of_toVal_eq_zero hv]; rfl)
    have hvp : 0 < v := lt_of_le_of_ne (h0.trans h2) (Ne.symm hv0)
    have ht := toVal_shiftLeft_of_toVal hv (AzInt.ofInt 1)
    rw [AzInt.toInt_ofInt] at ht
    have key : ∀ {t : AzBigExpFloat} {b : ℝ}, t.toVal = some (b : EReal) → Rounds (fun p mode => sumPrecRound (l.1 ++ [t]) p mode) (realSum l.1 + b) :=
      fun {t b} hb p _ mode => by
        have hf : AllFinite (l.1 ++ [t]) := h1.append fun y hy => by rw [List.mem_singleton.mp hy]; exact isFinite_of_toVal_coe hb
        beta_reduce
        rw [sumPrecRound_eq, spec_sum_of_finite hf, realSum_append_list, realSum_cons, realSum_nil, add_zero, fval_of_toVal_coe hb]
    obtain ⟨a1, a2⟩ := abs_le.mp h2
    refine roundingPossible_eq' p mode (key (toVal_neg_of_coe ht)) (key ht) ?_ ?_ (Or.inl fun e => absurd e ?_) hr
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; intro e; linarith

/-- **A part of the product of finite floats**, given an approximation `z` of the product. -/
def finProductPart (sn : Bool) (l : List AzComplexBigExpFloat) (z : Sparse) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match roundSparse (z.part sn) p mode with
  | some r => r
  | none =>
    match roundSparse ((sparseProd (some 64) l).part sn) p mode with
    | some r => r
    | none =>
      match roundSparse ((sparseProd (some 512) l).part sn) p mode with
      | some r => r
      | none => sumPrecRound ((sparseProd none l).part sn).1 p mode

theorem Sparse.IsFor.part {z : Sparse} {c : ℂ} (h : z.IsFor c) (sn : Bool) : IsSum (z.part sn) (partOf sn c) := by
  cases sn
  · exact h.1
  · exact h.2

/-- **The parts are correctly rounded.** -/
theorem finProductPart_eq (sn : Bool) {l : List AzComplexBigExpFloat} (hl : ∀ z ∈ l, z.isFinite = true) {z : Sparse}
    (hz : z.IsFor (l.map toComplex).prod) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    finProductPart sn l z p mode = roundVal p mode (some ((partOf sn (l.map toComplex).prod : ℝ) : EReal)) := by
  unfold finProductPart
  split
  · next r hr => exact roundSparse_spec (hz.part sn) p mode hr
  split
  · next r hr => exact roundSparse_spec ((sparseTree_isFor _ _ l hl).part sn) p mode hr
  split
  · next r hr => exact roundSparse_spec ((sparseTree_isFor _ _ l hl).part sn) p mode hr
  have h0 : ((sparseProd none l).part sn).2 = .zero := by
    have := sparseTree_exact (Nat.log2 l.length + 1) l hl
    cases sn
    · exact this.1
    · exact this.2
  exact roundSparse_spec (l := (sparseProd none l).part sn) ((sparseTree_isFor _ _ l hl).part sn) p mode (by unfold roundSparse; rw [h0]; rfl)

end Azurite.AzBigExpFloat
