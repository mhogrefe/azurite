/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.LnSeries
public import Azurite.AzComplexBigExpFloat.ExpParts
public import Azurite.AzBigExpFloat.SumQuot
public import Azurite.AzBigExpFloat.Equiv.SumQuot
public import Azurite.AzBigExpFloat.Equiv.LnEncl
public import Azurite.AzBigExpFloat.Equiv.Atan2Bracket
public import Azurite.AzBigExpFloat.Equiv.Compare

@[expose] public section

/-!
# The parts of `ln z` and `ln(1 + z)` for finite `z = a + ib`

Two correctly rounded real functions of two floats, by certified Ziv loops (no fuel):

* `lnAbsPrecRound plus a b`: `ln |w|`, where `w = a + ib`, or `w = 1 + a + ib` when `plus`;
* `argOnePlusPrecRound a b`: the argument of `1 + a + ib`, for `b ≠ 0` and `a ≠ −1`.

**The trap.**  Such a value can be extremely close to a number `t` with few bits: for `b = 2^(−10^22)`,
`ln |1 + ib| = b²/2 − b⁴/4 + …`.  An enclosure of the value would need `10^22` bits to separate it from
`t`; so where this can happen `t` is computed first and the *difference* is enclosed.

**`ln |w|`.**  `S = |w|²` is a sum of exact floats (`lnTerms`), and `ln |w| = ln S / 2`.

* If `w` is extremely close to one of `±1`, `±i`, say to `c`, then `|w| = |1 + ζ|` with `ζ = w/c − 1`, whose
  parts are exact and no longer than the input (`lnOffsets`).  The series of `ln |1 + ζ| − t`
  (`LnSeries.lean`) is used, with `t` a `(p + 1)`-bit approximation.
* Otherwise `S` is rounded down and up and `lnOfEncl` applied.  Here `S` is either `1`, when the result
  is `0`, or no closer to `1` than the length of the input allows.

**The argument `θ` of `1 + a + ib`.**  Let `r = b/(1 + a)`.

* If `1 + a > 0` and `r` is tiny, `t` is `r` rounded to `p + 1` bits, and `θ − t = (r − t) + (arctan r − r)`.
  The numerator of `r − t = (b − t − ta)/(1 + a)` is a sum of three exact floats, and
  `r³/3 · (1 − r²) ≤ |arctan r − r| ≤ r³/3`.
* Otherwise `1 + a` is rounded to `w` bits and `atan2Bracket` applied; a relative error `d` of `1 + a`
  changes the angle by at most `d`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### `|w|²` and the offsets from the units -/

/-- `|w|²`. -/
noncomputable def lnS (plus : Bool) (a b : ℝ) : ℝ :=
  if plus then (1 + a) ^ 2 + b ^ 2 else a ^ 2 + b ^ 2

/-- Exact floats with the sum `|w|²`. -/
def lnTerms (plus : Bool) (a b : AzBigExpFloat) : List AzBigExpFloat :=
  if plus then [one, a <<< (1 : Nat), exactMul a a, exactMul b b] else [exactMul a a, exactMul b b]

/-- Is `1/2 ≤ |x| < 2`? -/
def nearOne (x : AzBigExpFloat) : Bool :=
  x.isNormal && (expOf x == 0 || expOf x == 1)

/-- The offsets `(x, y)`, `|w| = |1 + x + iy|`, from those of the units `±1`, `±i` that `w` can be close
to. -/
def lnOffsets (plus : Bool) (a b : AzBigExpFloat) : List (AzBigExpFloat × AzBigExpFloat) :=
  if plus then
    (a, b) ::
      ((if a.isNegative && (expOf a == 1 || expOf a == 2) then [(exactSub (-a) two, b)] else []) ++
        (if a.isNegative && nearOne a && nearOne b then [(exactSub b.abs one, exactAdd one a)] else []))
  else
    (if nearOne a then [(exactSub a.abs one, b)] else []) ++
      (if nearOne b then [(exactSub b.abs one, a)] else [])

/-- An exponent `g` with `|x + iy| ≤ 2^g`, for finite `x` and `y`. -/
def offsetExp (x y : AzBigExpFloat) : AzInt :=
  (if x.isZero then expOf y else if y.isZero then expOf x else max (expOf x) (expOf y)) + 1

/-- Is the offset so small, for the precision `p`, that the series is used? -/
def offsetIsSmall (p : ℕ) (o : AzBigExpFloat × AzBigExpFloat) : Bool :=
  decide (offsetExp o.1 o.2 ≤ AzInt.ofInt (-(((p + zivGuardBits) / 8 + 1 : ℕ) : ℤ)))

/-- A `(p + 1)`-bit approximation of `ln |1 + x + iy|`. -/
def lnBoundary (x y : AzBigExpFloat) (p : ℕ) : AzBigExpFloat :=
  (setPrecRound (lnSeriesEnclC x y (offsetExp x y) zero (p + zivGuardBits)).1 (p + 1) .Nearest).1

/-- The bracket of `ln |w|`: a float and an enclosure whose sum contains it. -/
def lnAbsData (plus : Bool) (a b : AzBigExpFloat) (p : ℕ) : AzBigExpFloat × (ℕ → Encl) :=
  match (lnOffsets plus a b).find? (offsetIsSmall p) with
  | some o =>
    let t := lnBoundary o.1 o.2 p
    (t, lnSeriesEnclC o.1 o.2 (offsetExp o.1 o.2) t)
  | none => (zero, fun w => Encl.half (lnOfEncl ((sumPrecRound (lnTerms plus a b) w .Floor).1,
      (sumPrecRound (lnTerms plus a b) w .Ceiling).1) w))

/-! ### The values -/

theorem toVal_two' : two.toVal = some ((2 : ℝ) : EReal) := by
  rw [two, toVal_powerOf2]; simp

variable {a b : AzBigExpFloat}

theorem fval_abs' {x : AzBigExpFloat} (hx : x.isFinite = true) :
    x.abs.isFinite = true ∧ fval x.abs = |fval x| := by
  cases x with
  | nan => simp [isFinite] at hx
  | infinity s => simp [isFinite] at hx
  | zero => exact ⟨rfl, by simp [AzBigExpFloat.abs, fval]⟩
  | finite s e q m hv =>
    refine ⟨rfl, ?_⟩
    show finiteVal true e m = |finiteVal s e m|
    have := finiteVal_true_pos e hv
    cases s
    · rw [finiteVal_false, abs_neg, abs_of_pos this]
    · rw [abs_of_pos this]

theorem lnTerms_spec (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) :
    AllFinite (lnTerms plus a b) ∧ realSum (lnTerms plus a b) = lnS plus (fval a) (fval b) := by
  have h2 := toVal_shiftLeft_nat ha 1
  have haa := toVal_exactMul_coe (toVal_of_isFinite ha) (toVal_of_isFinite ha)
  have hbb := toVal_exactMul_coe (toVal_of_isFinite hb) (toVal_of_isFinite hb)
  unfold lnTerms lnS
  cases plus
  · constructor
    · intro x hx
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact isFinite_of_toVal_coe haa
      · exact isFinite_of_toVal_coe hbb
    · simp only [Bool.false_eq_true, ↓reduceIte, realSum_cons, realSum_nil, fval_of_toVal_coe haa,
        fval_of_toVal_coe hbb]
      ring
  · constructor
    · intro x hx
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact isFinite_of_toVal_coe toVal_one'
      · exact isFinite_of_toVal_coe h2
      · exact isFinite_of_toVal_coe haa
      · exact isFinite_of_toVal_coe hbb
    · simp only [↓reduceIte, realSum_cons, realSum_nil, fval_of_toVal_coe haa, fval_of_toVal_coe hbb,
        fval_of_toVal_coe h2, fval_of_toVal_coe toVal_one']
      norm_num
      ring

theorem isFinite_of_nearOne {x : AzBigExpFloat} (h : nearOne x = true) : x.isFinite = true := by
  unfold nearOne at h
  rw [Bool.and_eq_true] at h
  exact ((isNormal_iff_isFinite_ne_zero x).mp h.1).1

/-- Every offset has finite parts and the right absolute value. -/
theorem lnOffsets_spec (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    {o : AzBigExpFloat × AzBigExpFloat} (ho : o ∈ lnOffsets plus a b) :
    o.1.isFinite = true ∧ o.2.isFinite = true ∧
      (1 + fval o.1) ^ 2 + fval o.2 ^ 2 = lnS plus (fval a) (fval b) := by
  have h1f := isFinite_of_toVal_coe toVal_one'
  have h1 := fval_of_toVal_coe toVal_one'
  have hsub : ∀ {x : AzBigExpFloat}, x.isFinite = true →
      (exactSub x.abs one).isFinite = true ∧ fval (exactSub x.abs one) = |fval x| - 1 := fun hx => by
    have h := toVal_exactSub (fval_abs' hx).1 h1f
    rw [(fval_abs' hx).2, h1] at h
    exact ⟨isFinite_of_toVal_coe h, fval_of_toVal_coe h⟩
  unfold lnOffsets at ho
  unfold lnS
  cases plus
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at ho ⊢
    rcases ho with ho | ho <;> split_ifs at ho with hn <;>
      simp only [List.mem_singleton, List.not_mem_nil] at ho <;> subst ho
    · obtain ⟨h2, h3⟩ := hsub ha
      refine ⟨h2, hb, ?_⟩
      rw [h3, add_sub_cancel, sq_abs]
    · obtain ⟨h2, h3⟩ := hsub hb
      refine ⟨h2, ha, ?_⟩
      rw [h3, add_sub_cancel, sq_abs]; ring
  · simp only [↓reduceIte, List.mem_cons, List.mem_append] at ho ⊢
    rcases ho with rfl | ho | ho
    · exact ⟨ha, hb, rfl⟩
    · split_ifs at ho with hn <;> simp only [List.mem_singleton, List.not_mem_nil] at ho
      subst ho
      have h2 := toVal_exactSub (isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha)))
        (isFinite_of_toVal_coe toVal_two')
      rw [fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha)),
        fval_of_toVal_coe toVal_two'] at h2
      refine ⟨isFinite_of_toVal_coe h2, hb, ?_⟩
      dsimp only
      rw [fval_of_toVal_coe h2]; ring
    · split_ifs at ho with hn <;> simp only [List.mem_singleton, List.not_mem_nil] at ho
      subst ho
      obtain ⟨h2, h3⟩ := hsub hb
      refine ⟨h2, isFinite_exactAdd h1f ha, ?_⟩
      dsimp only
      rw [h3, fval_exactAdd h1f ha, h1, add_sub_cancel, sq_abs]; ring

/-! ### The series -/

theorem norm_le_offsetExp {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    ‖(fval x : ℂ) + fval y * Complex.I‖ ≤ (2 : ℝ) ^ (offsetExp x y).toInt := by
  have h1 : ‖(fval x : ℂ) + fval y * Complex.I‖ ≤ |fval x| + |fval y| := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have key : ∀ {z : AzBigExpFloat}, z.isFinite = true → z.isZero = false →
      |fval z| < (2 : ℝ) ^ (expOf z).toInt := fun {z} hz h0 =>
    (abs_fval_bounds (by cases z <;> simp_all [isZero, isFinite, isNormal])).2
  have hz : ∀ {z : AzBigExpFloat}, z.isZero = true → |fval z| = 0 := fun {z} h => by
    have : z = zero := by cases z <;> simp_all [isZero]
    rw [this, show fval zero = 0 from rfl, abs_zero]
  have hp : ∀ n : ℤ, (0 : ℝ) < 2 ^ n := fun n => zpow_pos (by norm_num) _
  refine h1.trans ?_
  unfold offsetExp
  rw [AzInt.toInt_add, AzInt.toInt_one, zpow_add₀ (by norm_num), zpow_one]
  cases hxz : x.isZero
  · cases hyz : y.isZero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have m1 : (2 : ℝ) ^ (expOf x).toInt ≤ (2 : ℝ) ^ (max (expOf x) (expOf y)).toInt :=
        zpow_le_zpow_right₀ (by norm_num) (azInt_toInt_mono (le_max_left _ _))
      have m2 : (2 : ℝ) ^ (expOf y).toInt ≤ (2 : ℝ) ^ (max (expOf x) (expOf y)).toInt :=
        zpow_le_zpow_right₀ (by norm_num) (azInt_toInt_mono (le_max_right _ _))
      linarith [key hx hxz, key hy hyz]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [key hx hxz, hz hyz, hp (expOf x).toInt]
  · simp only [↓reduceIte]
    cases hyz : y.isZero
    · linarith [key hy hyz, hz hxz, hp (expOf y).toInt]
    · linarith [hz hyz, hz hxz, hp (expOf y).toInt]

theorem offsetExp_le_of_small {p : ℕ} {o : AzBigExpFloat × AzBigExpFloat}
    (h : offsetIsSmall p o = true) : (offsetExp o.1 o.2).toInt ≤ -1 := by
  have h1 := azInt_toInt_mono (of_decide_eq_true h)
  rw [AzInt.toInt_ofInt] at h1
  omega

theorem lnSeries_eCv {o : AzBigExpFloat × AzBigExpFloat} (hx : o.1.isFinite = true)
    (hy : o.2.isFinite = true) {p : ℕ} (hs : offsetIsSmall p o = true) {t : AzBigExpFloat}
    (ht : t.isFinite = true) :
    ECv (lnSeriesEnclC o.1 o.2 (offsetExp o.1 o.2) t)
      (Real.log ‖1 + ((fval o.1 : ℂ) + fval o.2 * Complex.I)‖ - fval t) := by
  refine ⟨fun w => (60 * |Real.log ‖1 + ((fval o.1 : ℂ) + fval o.2 * Complex.I)‖ - fval t| + 64)
    * (1 / 2 : ℝ) ^ w, ?_, fun w hw => lnSeriesEnclC_spec hx hy (offsetExp_le_of_small hs)
      (norm_le_offsetExp hx hy) ht (by omega)⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul
      (60 * |Real.log ‖1 + ((fval o.1 : ℂ) + fval o.2 * Complex.I)‖ - fval t| + 64)
  rwa [mul_zero] at h

theorem isFinite_lnBoundary {o : AzBigExpFloat × AzBigExpFloat} (hx : o.1.isFinite = true)
    (hy : o.2.isFinite = true) {p : ℕ} (hs : offsetIsSmall p o = true) :
    (lnBoundary o.1 o.2 p).isFinite = true := by
  obtain ⟨l, -, hl, -⟩ := lnSeriesEnclC_spec hx hy (offsetExp_le_of_small hs)
    (norm_le_offsetExp hx hy) (t := zero) rfl (w := p + zivGuardBits) (by unfold zivGuardBits; omega)
  have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
  unfold lnBoundary
  rw [setPrecRound_eq_roundVal hl]
  obtain ⟨v, hv, -⟩ := roundVal_nearest_abs (p + 1) l
  exact isFinite_of_toVal_coe hv

theorem log_norm_offset (x y : ℝ) :
    Real.log ‖1 + ((x : ℂ) + y * Complex.I)‖ = Real.log ((1 + x) ^ 2 + y ^ 2) / 2 := by
  have h : ‖1 + ((x : ℂ) + y * Complex.I)‖ ^ 2 = (1 + x) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, show 1 + ((x : ℂ) + y * Complex.I) = ((1 + x : ℝ) : ℂ) + (y : ℝ) * Complex.I by
      push_cast; ring, Complex.normSq_add_mul_I]
  rw [← h, Real.log_pow]
  push_cast
  ring

/-! ### The logarithm of the rounded `|w|²` -/

theorem lnSum_eCv {l : List AzBigExpFloat} (hl : AllFinite l) (h0 : 0 < realSum l) :
    ECv (fun w => Encl.half (lnOfEncl ((sumPrecRound l w .Floor).1, (sumPrecRound l w .Ceiling).1) w))
      (Real.log (realSum l) / 2) := by
  set v := realSum l with hv
  set E : ℤ := |Int.log 2 v| + 2 with hE
  set δ : ℕ → ℝ := fun w => lnEps E w + 2 * (8 * (1 / 2 : ℝ) ^ w)
    + 2 * (|Real.log v| + 1 + lnEps E w + 2 * (8 * (1 / 2 : ℝ) ^ w)) * (1 / 2 : ℝ) ^ w with hδ
  have hu : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ w) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have h1 := (tendsto_lnEps E).add ((hu.const_mul 8).const_mul 2)
    have h2 := (((tendsto_lnEps E).const_add (|Real.log v| + 1)).add
      ((hu.const_mul 8).const_mul 2)).const_mul 2 |>.mul hu
    simpa [hδ] using h1.add h2
  refine ⟨fun w => δ w / 2, by simpa using hlim.div_const 2, fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ w := by positivity
  have hu1 : (1 / 2 : ℝ) ^ w ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  beta_reduce
  rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_of_finite hl, ← hv]
  obtain ⟨lo, hlo, l1, l2⟩ := roundVal_floor_abs w v
  obtain ⟨hi, hhi, h1, h2⟩ := roundVal_ceiling_abs w v
  rw [abs_of_pos h0] at l2 h2
  have hlo2 : v / 2 ≤ lo := by nlinarith
  have hlo0 : 0 < lo := by linarith
  obtain ⟨e, q, m, hm, heq⟩ := exists_finite_true_of_toVal_pos hlo hlo0
  rw [heq, toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hlo
  rw [heq]
  obtain ⟨lv, up, hlv, hup, k1, k2, k3⟩ := lnOfEncl_core hm hhi (hlo ▸ l1) h1 hw
  rw [hlo] at k3
  -- the exponent of `lo`
  have hb := abs_finiteVal_bounds true e hm
  rw [hlo, abs_of_pos hlo0] at hb
  have g1 := Int.zpow_log_le_self (b := 2) (by norm_num) h0
  have g2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) v
  push_cast at g1 g2
  have e1 : e.toInt - 1 < Int.log 2 v + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt (hb.1.trans l1) g2)
  have e2 : Int.log 2 v - 1 < e.toInt := by
    refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt ?_ hb.2)
    rw [zpow_sub₀ (by norm_num), zpow_one]
    linarith
  have heE : |e.toInt| ≤ |E| := by
    have h3 := abs_nonneg (Int.log 2 v)
    have h4 := le_abs_self (Int.log 2 v)
    have h5 := neg_abs_le (Int.log 2 v)
    rw [abs_of_nonneg (by omega : 0 ≤ E), abs_le]
    omega
  have hε := lnEps_mono heE w
  have hε0 : 0 ≤ lnEps e.toInt w := by unfold lnEps; positivity
  have hratio : (hi - lo) / lo ≤ 8 * (1 / 2 : ℝ) ^ w := by
    rw [div_le_iff₀ hlo0]
    nlinarith
  have hratio0 : 0 ≤ (hi - lo) / lo := div_nonneg (by linarith) hlo0.le
  have hlog : |Real.log lo| ≤ |Real.log v| + 1 := by
    have h3 := Real.log_le_log hlo0 l1
    have h4 := Real.log_le_log (by linarith) hlo2
    rw [Real.log_div h0.ne' (by norm_num)] at h4
    have h5 := Real.log_two_lt_d9
    have h6 := le_abs_self (Real.log v)
    have h7 := neg_abs_le (Real.log v)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw2 : up - lv ≤ δ w := by
    refine k3.trans ?_
    rw [hδ]
    dsimp only
    gcongr
  have s1 := toVal_shiftLeft_of_toVal hlv (AzInt.ofInt (-1))
  have s2 := toVal_shiftLeft_of_toVal hup (AzInt.ofInt (-1))
  rw [AzInt.toInt_ofInt, zpow_neg_one, ← div_eq_mul_inv] at s1 s2
  exact ⟨lv / 2, up / 2, s1, s2, by linarith, by linarith, by linarith⟩

theorem lnAbsData_spec (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : 0 < lnS plus (fval a) (fval b)) (p : ℕ) :
    ∃ cv x : ℝ, (lnAbsData plus a b p).1.toVal = some (cv : EReal) ∧ ECv (lnAbsData plus a b p).2 x ∧
      cv + x = Real.log (lnS plus (fval a) (fval b)) / 2 := by
  unfold lnAbsData
  split
  · next o ho =>
    obtain ⟨hx, hy, hS⟩ := lnOffsets_spec plus ha hb (List.mem_of_find?_eq_some ho)
    have hs := List.find?_some ho
    have ht := isFinite_lnBoundary hx hy hs
    dsimp only
    generalize lnBoundary o.1 o.2 p = t at ht
    have h := lnSeries_eCv hx hy hs ht
    rw [log_norm_offset, hS] at h
    exact ⟨fval t, _, toVal_of_isFinite ht, h, by ring⟩
  · obtain ⟨h1, h2⟩ := lnTerms_spec plus ha hb
    have h := lnSum_eCv h1 (by rw [h2]; exact h0)
    rw [h2] at h
    exact ⟨0, _, by rw [toVal_zero, EReal.coe_zero], h, zero_add _⟩

theorem lnS_rat (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) :
    ∃ q : ℚ, lnS plus (fval a) (fval b) = q := by
  obtain ⟨x, hx⟩ := exists_rat_fval ha
  obtain ⟨y, hy⟩ := exists_rat_fval hb
  rw [hx, hy]
  unfold lnS
  cases plus
  · exact ⟨x ^ 2 + y ^ 2, by push_cast; rfl⟩
  · exact ⟨(1 + x) ^ 2 + y ^ 2, by push_cast; rfl⟩

theorem irrational_log_lnS (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : 0 < lnS plus (fval a) (fval b)) (h1 : lnS plus (fval a) (fval b) ≠ 1) :
    Irrational (Real.log (lnS plus (fval a) (fval b)) / 2) := by
  obtain ⟨q, hq⟩ := lnS_rat plus ha hb
  rw [hq] at h0 h1 ⊢
  have h := irrational_log_rat (r := q) (by exact_mod_cast h0) (by exact_mod_cast h1)
  have h2 := h.div_natCast (m := 2) two_ne_zero
  push_cast at h2
  exact h2

/-! ### `ln |w|` -/

/-- The comparison of `|w|²` with `0` and with `1`. -/
def lnCompare (plus : Bool) (a b : AzBigExpFloat) (c : AzBigExpFloat) : Option Ordering :=
  partialCompare (sumPrecRound (-c :: lnTerms plus a b) 2 .Floor).1 zero

theorem lnCompare_eq (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    {c : AzBigExpFloat} {cv : ℝ} (hc : c.toVal = some (cv : EReal)) :
    lnCompare plus a b c = some (compare (lnS plus (fval a) (fval b)) cv) := by
  obtain ⟨h1, h2⟩ := lnTerms_spec plus ha hb
  have hn := toVal_neg_of_coe hc
  have hf : AllFinite (-c :: lnTerms plus a b) := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact isFinite_of_toVal_coe hn
    · exact h1 x hx
  unfold lnCompare
  rw [sumPrecRound_eq, spec_sum_of_finite hf, partialCompare_roundVal_floor_zero, realSum_cons, h2,
    fval_of_toVal_coe hn]
  congr 1
  rcases lt_trichotomy (lnS plus (fval a) (fval b)) cv with h | h | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt]; linarith
  · rw [compare_eq_iff_eq.mpr h, compare_eq_iff_eq]; linarith
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt]; linarith

theorem lnS_nonneg (plus : Bool) (x y : ℝ) : 0 ≤ lnS plus x y := by
  unfold lnS; split_ifs <;> positivity

theorem lnS_conditions (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : lnCompare plus a b zero ≠ some .eq) (h1 : lnCompare plus a b one ≠ some .eq) :
    0 < lnS plus (fval a) (fval b) ∧ lnS plus (fval a) (fval b) ≠ 1 := by
  rw [lnCompare_eq plus ha hb (by rw [toVal_zero, EReal.coe_zero] : zero.toVal = some ((0 : ℝ) : EReal)),
    Ne, Option.some.injEq, compare_eq_iff_eq] at h0
  rw [lnCompare_eq plus ha hb toVal_one', Ne, Option.some.injEq, compare_eq_iff_eq] at h1
  exact ⟨lt_of_le_of_ne (lnS_nonneg _ _ _) (Ne.symm h0), h1⟩

/-- `ln |w|` for finite `a` and `b`, `w = a + ib` or `w = 1 + a + ib` (`plus`), rounded to precision `p`
with `mode`, with the comparison against the exact value; `−∞` for `w = 0`. -/
def lnAbsPrecRound (plus : Bool) (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h0 : lnCompare plus a b zero = some .eq then (infinity false, .eq)
  else if h1 : lnCompare plus a b one = some .eq then (zero, .eq)
  else zivLoopCertified (shiftApprox (lnAbsData plus a b p).1 (lnAbsData plus a b p).2) p mode
    (p + zivGuardBits)
    (by
      obtain ⟨c0, c1⟩ := lnS_conditions plus ha hb h0 h1
      obtain ⟨cv, x, hc, hA, hv⟩ := lnAbsData_spec plus ha hb c0 p
      exact shiftApprox_isSome_exists hc hA (hv ▸ irrational_log_lnS plus ha hb c0 c1) p mode _
        (by unfold zivGuardBits; omega))

/-- **`ln |w|` is correctly rounded.** -/
theorem lnAbsPrecRound_eq (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : lnAbsPrecRound plus a b ha hb p mode
      = roundVal p mode (some (if lnS plus (fval a) (fval b) = 0 then ⊥
        else ((Real.log (lnS plus (fval a) (fval b)) / 2 : ℝ) : EReal))) := by
  unfold lnAbsPrecRound
  have hz := lnCompare_eq plus ha hb
    (by rw [toVal_zero, EReal.coe_zero] : zero.toVal = some ((0 : ℝ) : EReal))
  have ho := lnCompare_eq plus ha hb toVal_one'
  by_cases hS : lnS plus (fval a) (fval b) = 0
  · rw [dite_eq_left (hz.trans (by rw [compare_eq_iff_eq.mpr hS])), ite_eq_left hS]
    rw [show (some ⊥ : Option EReal) = some (if false then ⊤ else ⊥) from rfl, roundVal_inf]
  have h0 : ¬ lnCompare plus a b zero = some .eq := fun h => by
    rw [hz, Option.some.injEq, compare_eq_iff_eq] at h
    exact hS h
  rw [dite_eq_right h0, ite_eq_right hS]
  by_cases h1 : lnCompare plus a b one = some .eq
  · rw [dite_eq_left h1]
    rw [ho, Option.some.injEq, compare_eq_iff_eq] at h1
    rw [h1, Real.log_one, zero_div, EReal.coe_zero, roundVal_zero]
  · obtain ⟨c0, c1⟩ := lnS_conditions plus ha hb h0 h1
    obtain ⟨cv, x, hc, hA, hv⟩ := lnAbsData_spec plus ha hb c0 p
    rw [dite_eq_right h1, shiftApprox_loop_eq hc hA (hv ▸ irrational_log_lnS plus ha hb c0 c1) p mode
      (by unfold zivGuardBits; omega), hv]

/-! ### The argument of `1 + a + ib` -/

/-- `1 + a` rounded toward zero to `w` bits. -/
def onePlus (a : AzBigExpFloat) (w : ℕ) : AzBigExpFloat :=
  (addPrecRound one a w (if lt a (-one) then .Ceiling else .Floor)).1

/-- An enclosure of the argument `θ` of `1 + a + ib`. -/
def argOnePlusEncl (a b : AzBigExpFloat) (w : ℕ) : Encl :=
  let c := onePlus a w
  let E := atan2Bracket b c (expOf b) (expOf c) (!lt a (-one)) w
  let d := powerOf2 (AzInt.ofInt (3 - w))
  let l := (subPrecRound E.1 d (w + 8) .Floor).1
  let h := (addPrecRound E.2 d (w + 8) .Ceiling).1
  if b.isNegative then (-h, -l) else (l, h)

/-- `|b/(1 + a)| < 2^e` for this `e`. -/
def argRatioExp (a b : AzBigExpFloat) : AzInt :=
  expOf b - expOf (onePlus a 64) + AzInt.ofInt 1

/-- Is `1 + a > 0` and `b/(1 + a)` so small, for the precision `p`, that `θ` can be extremely close to a
number with few bits? -/
def argIsSmall (a b : AzBigExpFloat) (p : ℕ) : Bool :=
  !lt a (-one) && decide (argRatioExp a b ≤ AzInt.ofInt (-(((p + zivGuardBits) / 8 + 1 : ℕ) : ℤ)))

/-- An enclosure of `|arctan r − r|` for `r = |b|/(1 + a) < 2^e`: between `r³/3 · (1 − 2^(2e))` and
`r³/3`. -/
def arctanDefect (a b : AzBigExpFloat) (e : AzInt) (w : ℕ) : Encl :=
  let R := sumQuotBounds [b.abs] [one, a] w
  let l := clampNonneg R.1
  let three := ofAzNat (AzNat.ofNat 3)
  let f := (subPrecRound one (powerOf2 (e + e)) w .Floor).1
  ((divPrecRound (exactMul (exactMul (exactMul l l) l) (clampNonneg f)) three w .Floor).1,
    (divPrecRound (exactMul (exactMul R.2 R.2) R.2) three w .Ceiling).1)

/-- An enclosure of `θ − t` for a tiny `b/(1 + a)`: `(b − t − ta)/(1 + a)` plus `arctan r − r` as long as
the error of the latter is small enough for `w`, and `θ` itself minus `t` beyond that. -/
def argDiffEncl (a b t : AzBigExpFloat) (e : AzInt) (w : ℕ) : Encl :=
  if (AzNat.ofNat w).toAzInt ≤ -(e + e) then
    let d := sumQuotBounds [b, -t, -exactMul t a] [one, a] w
    let c := arctanDefect a b e w
    let c := if b.isNegative then c else (-c.2, -c.1)
    ((addPrecRound d.1 c.1 w .Floor).1, (addPrecRound d.2 c.2 w .Ceiling).1)
  else
    let B := argOnePlusEncl a b w
    ((subPrecRound B.1 t w .Floor).1, (subPrecRound B.2 t w .Ceiling).1)

/-- The bracket of `θ`: a float and an enclosure whose sum contains it. -/
def argOnePlusData (a b : AzBigExpFloat) (p : ℕ) : AzBigExpFloat × (ℕ → Encl) :=
  if argIsSmall a b p then
    let t := (divPrecRound b (onePlus a (p + 72)) (p + 1) .Nearest).1
    (t, argDiffEncl a b t (argRatioExp a b))
  else (zero, argOnePlusEncl a b)

/-- `1 + a` rounded toward zero. -/
theorem onePlus_spec (ha : a.isFinite = true) (h1 : 1 + fval a ≠ 0) (w : ℕ) [NeZero w]
    (hu : (1 / 2 : ℝ) ^ w ≤ 1 / 8) :
    ∃ c : ℝ, (onePlus a w).toVal = some (c : EReal) ∧ c ≠ 0 ∧ (0 < c ↔ 0 < 1 + fval a) ∧
      |c| ≤ |1 + fval a| ∧ |1 + fval a| ≤ |c| * (1 + 4 * (1 / 2 : ℝ) ^ w) ∧
      ((!lt a (-one)) = true ↔ 0 < 1 + fval a) := by
  have hv := toVal_of_isFinite ha
  have hs : lt a (-one) = true ↔ fval a < -1 := lt_eq_true_iff hv (toVal_neg_of_coe toVal_one')
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ w := by positivity
  have hs' : ((!lt a (-one)) = true ↔ 0 < 1 + fval a) := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hs, not_lt]
    exact ⟨fun h => lt_of_le_of_ne (by linarith) (Ne.symm h1), fun h => by linarith⟩
  unfold onePlus
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [ite_eq_left (hs.mpr (by linarith))]
    obtain ⟨c, hc, c1, c2⟩ := addCeiling_abs toVal_one' hv w
    rw [abs_of_neg h] at c2
    have hc0 : c < 0 := by nlinarith
    refine ⟨c, hc, hc0.ne, ⟨fun h' => by linarith, fun h' => by linarith⟩, ?_, ?_, hs'⟩
    · rw [abs_of_neg h, abs_of_neg hc0]; linarith
    · rw [abs_of_neg h, abs_of_neg hc0]; nlinarith
  · rw [ite_eq_right (fun h' => by have := hs.mp h'; linarith)]
    obtain ⟨c, hc, c1, c2⟩ := addFloor_abs toVal_one' hv w
    rw [abs_of_pos h] at c2
    have hc0 : 0 < c := by nlinarith
    refine ⟨c, hc, hc0.ne', ⟨fun _ => h, fun _ => hc0⟩, ?_, ?_, hs'⟩
    · rw [abs_of_pos h, abs_of_pos hc0]; linarith
    · rw [abs_of_pos h, abs_of_pos hc0]; nlinarith

/-- A relative error `d` in `X` changes `arctan (β/X)` by at most `d`. -/
theorem arctan_div_error {β c X d : ℝ} (hβ : 0 < β) (hc : 0 < c) (h1 : c ≤ X) (h2 : X ≤ c * (1 + d)) :
    0 ≤ Real.arctan (β / c) - Real.arctan (β / X) ∧
      Real.arctan (β / c) - Real.arctan (β / X) ≤ d := by
  have hX : 0 < X := by linarith
  have hle : β / X ≤ β / c := div_le_div_of_nonneg_left hβ.le hc h1
  refine ⟨sub_nonneg.mpr (Real.arctan_mono hle), ?_⟩
  have hd : (X - c) / c ≤ d := by rw [div_le_iff₀ hc]; linarith
  rcases le_total β X with h | h
  · refine (arctan_sub_arctan_le hle).trans (le_trans ?_ hd)
    rw [div_sub_div _ _ hc.ne' hX.ne', div_le_div_iff₀ (mul_pos hc hX) hc]
    have := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h1)) (sub_nonneg.mpr h)
    nlinarith
  · have e : ∀ {y : ℝ}, 0 < y → Real.arctan (β / y) = Real.pi / 2 - Real.arctan (y / β) := fun hy => by
      rw [← Real.arctan_inv_of_pos (div_pos hy hβ), inv_div]
    rw [e hc, e hX]
    have h3 := arctan_sub_arctan_le (div_le_div_of_nonneg_right h1 hβ.le)
    have h4 : X / β - c / β ≤ (X - c) / c := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_left (by linarith) hc (by linarith)
    linarith

/-- The argument of `1 + a + ib`. -/
noncomputable def argOnePlus (x y : ℝ) : ℝ := Complex.arg ⟨1 + x, y⟩

theorem argOnePlus_eq {x y : ℝ} (hx : 1 + x ≠ 0) (hy : y ≠ 0) {neg xpos : Bool}
    (hneg : neg = true ↔ y < 0) (hxpos : xpos = true ↔ 0 < 1 + x) :
    argOnePlus x y = (if neg then -1 else 1) * atan2Abs |y| |1 + x| xpos :=
  arg_eq_atan2Abs hx hy hneg hxpos

theorem argOnePlusEncl_eCv (ha : a.isFinite = true) (hb : b.isNormal = true) (h1 : 1 + fval a ≠ 0) :
    ECv (argOnePlusEncl a b) (argOnePlus (fval a) (fval b)) := by
  have hu : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ w) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun w => 49 * (1 / 2 : ℝ) ^ w, by simpa using hu.const_mul 49, fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  have : NeZero (w + 8) := ⟨by omega⟩
  set u := (1 / 2 : ℝ) ^ w with hud
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 64 := by
    calc u ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 64 := by norm_num
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hb0 := fval_normal_ne_zero hb
  have hbn := fval_neg_iff_isNegative hb
  obtain ⟨c, hc, hc0, hcs, hc1, hc2, hsg⟩ := onePlus_spec ha h1 w (by linarith)
  have hcn : (onePlus a w).isNormal = true := by
    rw [isNormal_iff_isFinite_ne_zero]
    refine ⟨isFinite_of_toVal_coe hc, fun h => hc0 ?_⟩
    rw [h, toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hc
    exact hc.symm
  have hcb := (abs_fval_bounds hcn).1
  rw [fval_of_toVal_coe hc] at hcb
  obtain ⟨lo, hi, hlo, hhi, l1, l2, l3⟩ := atan2Bracket_spec (toVal_of_isFinite hbf) hc hb0 hc0
    (abs_fval_bounds hb).2 hcb (!lt a (-one)) w
  rw [← hud] at l3
  have hd : (powerOf2 (AzInt.ofInt (3 - w))).toVal = some ((8 * u : ℝ) : EReal) := by
    rw [toVal_powerOf2, AzInt.toInt_ofInt, zpow_sub₀ (by norm_num), zpow_natCast, hud, one_div, inv_pow]
    norm_num
    rfl
  -- the effect of rounding `1 + a`
  have herr : |atan2Abs |fval b| |c| (!lt a (-one)) - atan2Abs |fval b| |1 + fval a| (!lt a (-one))|
      ≤ 4 * u := by
    obtain ⟨e1, e2⟩ := arctan_div_error (abs_pos.mpr hb0) (abs_pos.mpr hc0) hc1 hc2
    unfold atan2Abs
    split_ifs
    · rw [abs_of_nonneg e1]; exact e2
    · rw [abs_le]; constructor <;> linarith
  have hrange : ∀ y s, 0 < y → 0 ≤ atan2Abs |fval b| y s ∧ atan2Abs |fval b| y s ≤ 4 := fun y s hy => by
    have hq : 0 < |fval b| / y := div_pos (abs_pos.mpr hb0) hy
    have p1 := Real.arctan_pos.mpr hq
    have p2 := Real.arctan_lt_pi_div_two (|fval b| / y)
    have p3 := Real.pi_gt_three
    have p4 := Real.pi_lt_d2
    unfold atan2Abs
    split_ifs <;> constructor <;> linarith
  obtain ⟨r1, r2⟩ := hrange |c| (!lt a (-one)) (abs_pos.mpr hc0)
  set θc := atan2Abs |fval b| |c| (!lt a (-one)) with hθc
  set θ := atan2Abs |fval b| |1 + fval a| (!lt a (-one)) with hθ
  obtain ⟨q1, q2⟩ := abs_le.mp herr
  obtain ⟨l, hl, m1, m2⟩ := subFloor_abs hlo hd (w + 8)
  obtain ⟨h, hh, m3, m4⟩ := addCeiling_abs hhi hd (w + 8)
  have hu8 : (1 / 2 : ℝ) ^ (w + 8) = u / 256 := by rw [pow_add, ← hud]; norm_num; ring
  rw [hu8] at m2 m4
  have a1 : |lo - 8 * u| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have a2 : |hi + 8 * u| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have b1 : 2 * |lo - 8 * u| * (u / 256) ≤ u := by nlinarith
  have b2 : 2 * |hi + 8 * u| * (u / 256) ≤ u := by nlinarith
  have k1 : l ≤ θ := by linarith
  have k2 : θ ≤ h := by linarith
  have k3 : h - l ≤ 49 * u := by linarith
  rw [argOnePlus_eq h1 hb0 hbn hsg, ← hθ]
  unfold argOnePlusEncl
  dsimp only
  split_ifs with hs
  · exact ⟨-h, -l, toVal_neg_of_coe hh, toVal_neg_of_coe hl, by linarith, by linarith, by linarith⟩
  · exact ⟨l, h, hl, hh, by linarith, by linarith, by linarith⟩

theorem onePlus_terms (ha : a.isFinite = true) :
    AllFinite [one, a] ∧ realSum [one, a] = 1 + fval a := by
  have h1f := isFinite_of_toVal_coe toVal_one'
  refine ⟨fun x hx => ?_, by
    rw [realSum_cons, realSum_cons, realSum_nil, fval_of_toVal_coe toVal_one', add_zero]⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1f
  · rw [List.mem_singleton.mp hx]; exact ha

/-- `|b/(1 + a)| < 2^e`. -/
theorem lt_argRatioExp (ha : a.isFinite = true) (hb : b.isNormal = true) (h1 : 0 < 1 + fval a) :
    |fval b| / (1 + fval a) < (2 : ℝ) ^ (argRatioExp a b).toInt := by
  have : NeZero 64 := ⟨by norm_num⟩
  obtain ⟨c, hc, hc0, hcs, hc1, -, -⟩ := onePlus_spec ha h1.ne' 64 (by norm_num)
  have hcn : (onePlus a 64).isNormal = true := by
    rw [isNormal_iff_isFinite_ne_zero]
    refine ⟨isFinite_of_toVal_coe hc, fun h => hc0 ?_⟩
    rw [h, toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hc
    exact hc.symm
  have hcb := (abs_fval_bounds hcn).1
  rw [fval_of_toVal_coe hc] at hcb
  rw [abs_of_pos h1] at hc1
  exact div_lt_two_zpow_exp h1 (abs_fval_bounds hb).2 (hcb.trans hc1)

/-- `|arctan r − r|` lies in the enclosure `arctanDefect`. -/
theorem arctanDefect_spec (ha : a.isFinite = true) (hb : b.isNormal = true) (h1 : 0 < 1 + fval a)
    {e : AzInt} (he : |fval b| / (1 + fval a) < (2 : ℝ) ^ e.toInt) (w : ℕ) [NeZero w] :
    ∃ l h : ℝ, (arctanDefect a b e w).1.toVal = some (l : EReal) ∧
      (arctanDefect a b e w).2.toVal = some (h : EReal) ∧
      l ≤ |fval b| / (1 + fval a) - Real.arctan (|fval b| / (1 + fval a)) ∧
      |fval b| / (1 + fval a) - Real.arctan (|fval b| / (1 + fval a)) ≤ h := by
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  obtain ⟨k1, k2⟩ := onePlus_terms ha
  have hbl : AllFinite [b.abs] := fun x hx => by
    rw [List.mem_singleton.mp hx]; exact (fval_abs' hbf).1
  obtain ⟨rl, rh, hrl, hrh, r1, r2⟩ := sumQuotBounds_spec hbl k1 (by rw [k2]; exact h1) w
  rw [k2, realSum_cons, realSum_nil, add_zero, (fval_abs' hbf).2] at r1 r2
  set r := |fval b| / (1 + fval a) with hr
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg _) h1.le
  obtain ⟨l, hl, hl0, hlm, -⟩ := clampNonneg_spec hrl
  have hlr : l ≤ r := hlm.trans (max_le r1 hr0)
  have h3 : (ofAzNat (AzNat.ofNat 3)).toVal = some ((3 : ℝ) : EReal) := by
    rw [toVal_ofAzNat, AzNat.toNat_ofNat]; norm_num
  have hpw : (powerOf2 (e + e)).toVal = some ((((2 : ℝ) ^ e.toInt) ^ 2 : ℝ) : EReal) := by
    rw [toVal_powerOf2, AzInt.toInt_add, zpow_add₀ (by norm_num), sq]
  obtain ⟨f, hf, f1, -⟩ := subFloor_abs toVal_one' hpw w
  obtain ⟨f', hf', f0, fm, -⟩ := clampNonneg_spec hf
  have hq2 : r ^ 2 ≤ ((2 : ℝ) ^ e.toInt) ^ 2 := pow_le_pow_left₀ hr0 he.le 2
  have hcl := toVal_exactMul_coe (toVal_exactMul_coe (toVal_exactMul_coe hl hl) hl) hf'
  have hch := toVal_exactMul_coe (toVal_exactMul_coe hrh hrh) hrh
  obtain ⟨m, hm, m1, -⟩ := divFloor_abs hcl h3 (by norm_num) w
  obtain ⟨n, hn, n1, -⟩ := divCeiling_abs hch h3 (by norm_num) w
  have t1 := sub_cube_div_three_le_arctan hr0
  have t2 := arctan_le_sub_cube_add_fifth hr0
  have t3 := Real.arctan_le_self hr0
  have hr3 : 0 ≤ r ^ 3 := by positivity
  have hlc : l * l * l ≤ r ^ 3 := by
    calc l * l * l = l ^ 3 := by ring
      _ ≤ r ^ 3 := pow_le_pow_left₀ hl0 hlr 3
  have hhc : r ^ 3 ≤ rh * rh * rh := by
    calc r ^ 3 ≤ rh ^ 3 := pow_le_pow_left₀ hr0 r2 3
      _ = rh * rh * rh := by ring
  refine ⟨m, n, hm, hn, ?_, ?_⟩
  · refine m1.trans ?_
    rcases le_or_gt (1 - ((2 : ℝ) ^ e.toInt) ^ 2) 0 with hneg | hpos
    · have : f' = 0 := le_antisymm (fm.trans (max_le (f1.trans hneg) le_rfl)) f0
      rw [this, mul_zero, zero_div]
      linarith
    · have hf2 : f' ≤ 1 - r ^ 2 := by
        refine fm.trans (max_le (f1.trans (by linarith)) (by linarith))
      have h4 : l * l * l * f' ≤ r ^ 3 * (1 - r ^ 2) :=
        mul_le_mul hlc hf2 f0 hr3
      have h5 : r ^ 3 * (1 - r ^ 2) = r ^ 3 - r ^ 5 := by ring
      have h6 : 0 ≤ r ^ 5 := by positivity
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      linarith
  · refine le_trans ?_ n1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith

theorem argDiffEncl_valid (ha : a.isFinite = true) (hb : b.isNormal = true) (h1 : 0 < 1 + fval a)
    {t : AzBigExpFloat} (ht : t.isFinite = true) {e : AzInt}
    (he : |fval b| / (1 + fval a) < (2 : ℝ) ^ e.toInt) {w : ℕ} [NeZero w]
    (hw : (AzNat.ofNat w).toAzInt ≤ -(e + e)) :
    ∃ l h : ℝ, (argDiffEncl a b t e w).1.toVal = some (l : EReal) ∧
      (argDiffEncl a b t e w).2.toVal = some (h : EReal) ∧
      l ≤ argOnePlus (fval a) (fval b) - fval t ∧ argOnePlus (fval a) (fval b) - fval t ≤ h := by
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hb0 := fval_normal_ne_zero hb
  have hbn := fval_neg_iff_isNegative hb
  obtain ⟨k1, k2⟩ := onePlus_terms ha
  have hnt := toVal_neg_of_coe (toVal_of_isFinite ht)
  have hta := toVal_neg_of_coe (toVal_exactMul_coe (toVal_of_isFinite ht) (toVal_of_isFinite ha))
  have hnl : AllFinite [b, -t, -exactMul t a] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hbf
    · exact isFinite_of_toVal_coe hnt
    · exact isFinite_of_toVal_coe hta
  obtain ⟨dl, dh, hdl, hdh, d1, d2⟩ := sumQuotBounds_spec hnl k1 (by rw [k2]; exact h1) w
  have hns : realSum [b, -t, -exactMul t a] / realSum [one, a]
      = fval b / (1 + fval a) - fval t := by
    rw [k2, realSum_cons, realSum_cons, realSum_cons, realSum_nil, fval_of_toVal_coe hnt,
      fval_of_toVal_coe hta]
    field_simp
    ring
  rw [hns] at d1 d2
  obtain ⟨cl, ch, hcl, hch, c1, c2⟩ := arctanDefect_spec ha hb h1 he w
  have hθ := argOnePlus_eq (x := fval a) (y := fval b) h1.ne' hb0 hbn (xpos := true)
    (by simp [h1])
  unfold atan2Abs at hθ
  rw [abs_of_pos h1] at hθ
  simp only [↓reduceIte] at hθ
  unfold argDiffEncl
  rw [ite_eq_left hw]
  dsimp only
  set r := |fval b| / (1 + fval a) with hr
  split_ifs with hs
  · have hbneg := hbn.mp hs
    have hbr : fval b / (1 + fval a) = -r := by rw [hr, abs_of_neg hbneg, neg_div, neg_neg]
    rw [ite_eq_left hs] at hθ
    obtain ⟨l, hl, l1, -⟩ := addFloor_abs hdl hcl w
    obtain ⟨h, hh, h2, -⟩ := addCeiling_abs hdh hch w
    exact ⟨l, h, hl, hh, by linarith, by linarith⟩
  · have hbpos : 0 < fval b := lt_of_le_of_ne (not_lt.mp fun h => hs (hbn.mpr h)) (Ne.symm hb0)
    have hbr : fval b / (1 + fval a) = r := by rw [hr, abs_of_pos hbpos]
    rw [ite_eq_right hs] at hθ
    obtain ⟨l, hl, l1, -⟩ := addFloor_abs hdl (toVal_neg_of_coe hch) w
    obtain ⟨h, hh, h2, -⟩ := addCeiling_abs hdh (toVal_neg_of_coe hcl) w
    exact ⟨l, h, hl, hh, by linarith, by linarith⟩

theorem argDiffEncl_eCv (ha : a.isFinite = true) (hb : b.isNormal = true) (h1 : 0 < 1 + fval a)
    {t : AzBigExpFloat} (ht : t.isFinite = true) {e : AzInt}
    (he : |fval b| / (1 + fval a) < (2 : ℝ) ^ e.toInt) :
    ECv (argDiffEncl a b t e) (argOnePlus (fval a) (fval b) - fval t) := by
  obtain ⟨ε, hε, hE⟩ := argOnePlusEncl_eCv ha hb h1.ne'
  set θ := argOnePlus (fval a) (fval b) with hθ
  set τ := fval t with hτ
  have hu : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ w) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun w => if (AzNat.ofNat w).toAzInt ≤ -(e + e) then
      fval (argDiffEncl a b t e w).2 - fval (argDiffEncl a b t e w).1
    else ε w + 4 * (|θ - τ| + ε w) * (1 / 2 : ℝ) ^ w, ?_, fun w hw => ?_⟩
  · have h := hε.add (((hε.const_add |θ - τ|).const_mul 4).mul hu)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨(-(e + e)).toInt.toNat + 1, fun w hw => ?_⟩
    rw [ite_eq_right]
    intro hc
    have := azInt_toInt_mono hc
    rw [AzNat.toInt_toAzInt, AzNat.toNat_ofNat] at this
    omega
  · have : NeZero w := ⟨by omega⟩
    beta_reduce
    split_ifs with hc
    · obtain ⟨l, h, hl, hh, k1, k2⟩ := argDiffEncl_valid ha hb h1 ht he hc
      exact ⟨l, h, hl, hh, k1, k2, by rw [fval_of_toVal_coe hl, fval_of_toVal_coe hh]⟩
    · obtain ⟨lo, hi, hlo, hhi, k1, k2, k3⟩ := hE w hw
      obtain ⟨l, hl, l1, l2⟩ := subFloor_abs hlo (toVal_of_isFinite ht) w
      obtain ⟨h, hh, m1, m2⟩ := subCeiling_abs hhi (toVal_of_isFinite ht) w
      unfold argDiffEncl
      rw [ite_eq_right hc]
      dsimp only
      have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ w := by positivity
      have q1 := neg_abs_le (θ - τ)
      have q2 := le_abs_self (θ - τ)
      have b1 : |lo - τ| ≤ |θ - τ| + ε w := abs_le.mpr ⟨by linarith, by linarith⟩
      have b2 : |hi - τ| ≤ |θ - τ| + ε w := abs_le.mpr ⟨by linarith, by linarith⟩
      have c1 := mul_le_mul_of_nonneg_right b1 hu0.le
      have c2 := mul_le_mul_of_nonneg_right b2 hu0.le
      rw [← hτ] at l1 l2 m1 m2
      exact ⟨l, h, hl, hh, by linarith, by linarith, by linarith⟩

theorem argOnePlusData_spec (ha : a.isFinite = true) (hb : b.isNormal = true) (h1 : 1 + fval a ≠ 0)
    (p : ℕ) :
    ∃ cv x : ℝ, (argOnePlusData a b p).1.toVal = some (cv : EReal) ∧ ECv (argOnePlusData a b p).2 x ∧
      cv + x = argOnePlus (fval a) (fval b) := by
  unfold argOnePlusData
  split_ifs with hs
  · unfold argIsSmall at hs
    rw [Bool.and_eq_true] at hs
    have : NeZero (p + 72) := ⟨by omega⟩
    have : NeZero (p + 1) := ⟨by omega⟩
    obtain ⟨c, hc, hc0, -, -, -, hsg⟩ := onePlus_spec ha h1 (p + 72) (by
      calc (1 / 2 : ℝ) ^ (p + 72) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num)
    have hpos := hsg.mp hs.1
    have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
    have ht : (divPrecRound b (onePlus a (p + 72)) (p + 1) .Nearest).1.isFinite = true := by
      rw [divPrecRound_coe (toVal_of_isFinite hbf) hc hc0]
      obtain ⟨v, hv, -⟩ := roundVal_nearest_abs (p + 1) (fval b / c)
      exact isFinite_of_toVal_coe hv
    dsimp only
    generalize (divPrecRound b (onePlus a (p + 72)) (p + 1) .Nearest).1 = t at ht
    exact ⟨fval t, _, toVal_of_isFinite ht,
      argDiffEncl_eCv ha hb hpos ht (lt_argRatioExp ha hb hpos), by ring⟩
  · exact ⟨0, _, by rw [toVal_zero, EReal.coe_zero], argOnePlusEncl_eCv ha hb h1, zero_add _⟩

theorem irrational_argOnePlus (ha : a.isFinite = true) (hb : b.isNormal = true) :
    Irrational (argOnePlus (fval a) (fval b)) := by
  obtain ⟨x, hx⟩ := exists_rat_fval ha
  obtain ⟨y, hy⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hy0 : y ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hy, Rat.cast_zero])
  rw [hx, hy]
  have h := irrational_arg_of_rat (x := 1 + x) hy0
  push_cast at h
  exact h

/-- The argument of `1 + a + ib` in `(−π, π]`, for finite `a ≠ −1` and finite nonzero `b`, rounded to
precision `p` with `mode`, with the comparison against the exact value. -/
def argOnePlusPrecRound (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isNormal = true)
    (h1 : 1 + fval a ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (shiftApprox (argOnePlusData a b p).1 (argOnePlusData a b p).2) p mode
    (p + zivGuardBits)
    (by
      obtain ⟨cv, x, hc, hA, hv⟩ := argOnePlusData_spec ha hb h1 p
      exact shiftApprox_isSome_exists hc hA (hv ▸ irrational_argOnePlus ha hb) p mode _
        (by unfold zivGuardBits; omega))

/-- **The argument of `1 + a + ib` is correctly rounded.** -/
theorem argOnePlusPrecRound_eq (ha : a.isFinite = true) (hb : b.isNormal = true)
    (h1 : 1 + fval a ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    argOnePlusPrecRound a b ha hb h1 p mode
      = roundVal p mode (some ((Complex.arg ⟨1 + fval a, fval b⟩ : ℝ) : EReal)) := by
  obtain ⟨cv, x, hc, hA, hv⟩ := argOnePlusData_spec ha hb h1 p
  rw [argOnePlusPrecRound, shiftApprox_loop_eq hc hA (hv ▸ irrational_argOnePlus ha hb) p mode
    (by unfold zivGuardBits; omega), hv]
  rfl

end Azurite.AzBigExpFloat
