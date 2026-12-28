/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Agm
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrig
public import Azurite.AzBigExpFloat.Equiv.Agm
public import Azurite.AzBigExpFloat.Equiv.ZivSpec

@[expose] public section

/-!
# The complex AGM: correctness

`cagm` is the complex AGM of `Theory/ComplexAGM.lean`.

* `agmFinite_sound`: a part is the correctly rounded part of `cagm`, or `NaN` if the fuel runs out;
* `agmFinite_complete`: if the exact part is no rounding boundary, every large enough fuel gives the correctly rounded part;
* `agmFinite_known`: no fuel is involved for `z = 0`, `w = 0`, `z + w = 0`, `w/z > 0`, and the parts that are `0` because of `w = ±conj z`.
* `agmPart_zivSpec`, `agmRatPart_zivSpec`: these statements as `ZivSpec`s of the parts, for floats and for Gaussian rationals.
-/

namespace Azurite

open Filter Topology Complex

namespace AzBigExpFloat

/-! ### Loops with fuel whose attempts may fail -/

/-- The loop with fuel is right if every deciding bracket is valid. -/
theorem zivLoop_sound {approx : ℕ → Roundable × Roundable} {v : ℝ} (p : ℕ) [NeZero p] (mode : RoundingMode) {w₀ : ℕ}
    (h : ∀ w, w₀ ≤ w → (roundingPossible (approx w).1 (approx w).2 p mode).isSome = true → IsBracket (approx w) v) (fuel : ℕ) :
    ∀ w, w₀ ≤ w → zivLoop approx p mode fuel w = roundVal p mode (some (v : EReal)) ∨ zivLoop approx p mode fuel w = (nan, .eq) := by
  have key : ∀ w, w₀ ≤ w → ∀ r, roundingPossible (approx w).1 (approx w).2 p mode = some r → r = roundVal p mode (some (v : EReal)) :=
    fun w hw r hr => by
      obtain ⟨lv, hv, h1, h2, h3, h4⟩ := h w hw (by rw [hr]; rfl)
      exact roundingPossible_eq' p mode h1 h2 h3.le h4 (Or.inl fun h5 => absurd h5 h3.ne) hr
  induction fuel with
  | zero =>
    intro w hw
    unfold zivLoop
    split
    · next r hr => exact Or.inl (key w hw r hr)
    · exact Or.inr rfl
  | succ fuel ih =>
    intro w hw
    unfold zivLoop
    split
    · next r hr => exact Or.inl (key w hw r hr)
    · exact ih _ (by omega)

/-- If an attempt decides, the loop with at least that much fuel is right. -/
theorem zivLoop_complete {approx : ℕ → Roundable × Roundable} {v : ℝ} (p : ℕ) [NeZero p] (mode : RoundingMode) {w₀ : ℕ}
    (h : ∀ w, w₀ ≤ w → (roundingPossible (approx w).1 (approx w).2 p mode).isSome = true → IsBracket (approx w) v) (f : ℕ) :
    ∀ w, w₀ ≤ w → (roundingPossible (approx (w * 2 ^ f)).1 (approx (w * 2 ^ f)).2 p mode).isSome = true → ∀ fuel, f ≤ fuel →
      zivLoop approx p mode fuel w = roundVal p mode (some (v : EReal)) := by
  have key : ∀ w, w₀ ≤ w → ∀ r, roundingPossible (approx w).1 (approx w).2 p mode = some r → r = roundVal p mode (some (v : EReal)) :=
    fun w hw r hr => by
      obtain ⟨lv, hv, h1, h2, h3, h4⟩ := h w hw (by rw [hr]; rfl)
      exact roundingPossible_eq' p mode h1 h2 h3.le h4 (Or.inl fun h5 => absurd h5 h3.ne) hr
  induction f with
  | zero =>
    intro w hw hs fuel _
    rw [pow_zero, mul_one] at hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    unfold zivLoop
    split
    · next r' hr' => exact key w hw r' hr'
    · next hr' => rw [hr] at hr'; simp at hr'
  | succ f ih =>
    intro w hw hs fuel hf
    unfold zivLoop
    split
    · next r hr => exact key w hw r hr
    · obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      exact ih (2 * w) (by omega) (by rwa [show 2 * w * 2 ^ f = w * 2 ^ (f + 1) by rw [pow_succ]; ring]) fuel (by omega)

/-! ### The bracket of a quotient -/

theorem sumDivBracket_spec {l : List AzBigExpFloat} (hl : AllFinite l) {d : AzBigExpFloat} {D : ℝ} (hd : d.toVal = some (D : EReal)) (hD : 0 < D)
    {E : Encl} {x δ : ℝ} {W : ℕ} (hW : 64 ≤ W) (hE : IsEnclW E x δ) : ∃ lv hv : ℝ, Rounds (AzComplexBigExpFloat.sumDivBracket l d E W).1 lv ∧
      Rounds (AzComplexBigExpFloat.sumDivBracket l d E W).2 hv ∧ lv < (realSum l + x) / D ∧ (realSum l + x) / D ≤ hv ∧
        hv - lv ≤ (δ + (5 * (2 * (|x| + δ) + 1)) * (1 / 2 : ℝ) ^ W) / D := by
  obtain ⟨lo, hlo, h1, hi, hhi, h2, h3⟩ := strictLow_spec hE hW
  have key : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) →
      Rounds (fun p mode => sumDivPrecRound (l ++ [y]) d p mode) ((realSum l + r) / D) := fun {y r} hy p _ mode => by
    have hf : AllFinite (l ++ [y]) := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hl x h
      · rw [List.mem_singleton.mp h]; exact isFinite_of_toVal_coe hy
    beta_reduce
    have : realSum (l ++ [y]) = realSum l + r := by
      unfold realSum
      rw [List.map_append, List.sum_append]
      simp [fval_of_toVal_coe hy]
    rw [sumDivPrecRound_eq _ (isFinite_of_toVal_coe hd) (by rw [fval_of_toVal_coe hd]; exact hD), spec_sum_of_finite hf, this,
      fval_of_toVal_coe hd, Option.bind_some, Spec.div_coe_coe _ _ hD.ne']
  refine ⟨_, _, key hlo, key hhi, div_lt_div_of_pos_right (by linarith) hD, div_le_div_of_nonneg_right (by linarith) hD.le, ?_⟩
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hD.le

end AzBigExpFloat

namespace AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The exact tests -/

theorem sumIsPos_iff {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) : sumIsPos l = true ↔ 0 < v := by
  unfold sumIsPos; rw [hl.neg.isNeg, neg_neg_iff_pos]

section Tests

variable {z w : AzComplexBigExpFloat} (hz : z.isFinite = true) (hw : w.isFinite = true)

include hz hw

theorem agmDot_val : ListV (agmDot z w) (toComplex w * (starRingEnd ℂ) (toComplex z)).re := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  obtain ⟨b1, b2⟩ := (isFinite_iff w).mp hw
  have m := fun {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isFinite = true) =>
    toVal_exactMul_coe (toVal_of_isFinite hx) (toVal_of_isFinite hy)
  refine (ListV.cons (m a1 b1) (ListV.single (m a2 b2))).congr ?_
  rw [mul_re, conj_re, conj_im, toComplex_re, toComplex_re, toComplex_im, toComplex_im]; ring

theorem agmCross_val : ListV (agmCross z w) (toComplex w * (starRingEnd ℂ) (toComplex z)).im := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  obtain ⟨b1, b2⟩ := (isFinite_iff w).mp hw
  have m := fun {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isFinite = true) =>
    toVal_exactMul_coe (toVal_of_isFinite hx) (toVal_of_isFinite hy)
  refine (ListV.cons (m a1 b2) (ListV.single (toVal_neg_of_coe (m a2 b1)))).congr ?_
  rw [mul_im, conj_re, conj_im, toComplex_re, toComplex_re, toComplex_im, toComplex_im]; ring

theorem agmNorms_val : ListV (agmNorms z w) (normSq (toComplex z) - normSq (toComplex w)) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  obtain ⟨b1, b2⟩ := (isFinite_iff w).mp hw
  have m := fun {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isFinite = true) =>
    toVal_exactMul_coe (toVal_of_isFinite hx) (toVal_of_isFinite hy)
  refine (ListV.cons (m a1 a1) (ListV.cons (m a2 a2) (ListV.cons (toVal_neg_of_coe (m b1 b1)) (ListV.single (toVal_neg_of_coe (m b2 b2)))))).congr ?_
  rw [normSq_apply, normSq_apply, toComplex_re, toComplex_re, toComplex_im, toComplex_im]; ring

theorem agmSide?_spec : SideOf (toComplex z) (toComplex w) (agmSide? z w) := by
  have h1 := agmCross_val hz hw
  have h2 := agmDot_val hz hw
  have h3 := agmNorms_val hz hw
  intro e he
  unfold agmSide? at he
  split_ifs at he with c1 c2 c3 c4 c5 <;> obtain rfl := Option.some.inj he <;> unfold AgmSide
  · exact Or.inl ⟨by norm_num, Or.inl ((sumIsPos_iff h1).mp c1)⟩
  · exact Or.inr ⟨by norm_num, Or.inl (h1.isNeg.mp c2)⟩
  all_goals
    have h0 : (toComplex w * (starRingEnd ℂ) (toComplex z)).im = 0 :=
      le_antisymm (not_lt.mp fun h => c1 ((sumIsPos_iff h1).mpr h)) (not_lt.mp fun h => c2 (h1.isNeg.mpr h))
  · exact Or.inl ⟨by norm_num, Or.inr ⟨h0, h2.isNeg.mp c3, by linarith [(sumIsPos_iff h3).mp c4]⟩⟩
  · exact Or.inr ⟨by norm_num, Or.inr ⟨h0, h2.isNeg.mp c3, by linarith [h3.isNeg.mp c5]⟩⟩

theorem agmSide?_none (h : agmSide? z w = none) (h0 : toComplex z + toComplex w ≠ 0) : OffCut (toComplex z) (toComplex w) := by
  have h1 := agmCross_val hz hw
  have h2 := agmDot_val hz hw
  have h3 := agmNorms_val hz hw
  intro hi
  by_contra hc
  push Not at hc
  unfold agmSide? at h
  rw [ite_eq_right (fun c => by have := (sumIsPos_iff h1).mp c; linarith), ite_eq_right (fun c => by have := h1.isNeg.mp c; linarith),
    ite_eq_left (h2.isNeg.mpr hc)] at h
  split_ifs at h with c4 c5
  have hn : normSq (toComplex z) = normSq (toComplex w) := by
    have k1 := fun h' => c4 ((sumIsPos_iff h3).mpr h')
    have k2 := fun h' => c5 (h3.isNeg.mpr h')
    linarith [not_lt.mp k1, not_lt.mp k2]
  -- `w = −z`
  refine h0 (normSq_eq_zero.mp ?_)
  have e1 : (toComplex w * (starRingEnd ℂ) (toComplex z)).re ^ 2 = normSq (toComplex z) ^ 2 := by
    have : normSq (toComplex w * (starRingEnd ℂ) (toComplex z)) = normSq (toComplex w) * normSq (toComplex z) := by
      rw [normSq_mul, normSq_conj]
    rw [normSq_apply, hi, ← hn] at this
    linarith
  have e2 : (toComplex w * (starRingEnd ℂ) (toComplex z)).re = -normSq (toComplex z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e1 with e | e
    · linarith [normSq_nonneg (toComplex z)]
    · exact e
  rw [normSq_add, ← hn]
  have e3 : (toComplex z * (starRingEnd ℂ) (toComplex w)).re = (toComplex w * (starRingEnd ℂ) (toComplex z)).re := by
    simp only [mul_re, conj_re, conj_im]; ring
  rw [e3, e2]; ring

theorem agmSameRay_iff : agmSameRay z w = true ↔
    (toComplex w * (starRingEnd ℂ) (toComplex z)).im = 0 ∧ 0 < (toComplex w * (starRingEnd ℂ) (toComplex z)).re := by
  have h1 := agmCross_val hz hw
  have h2 := agmDot_val hz hw
  unfold agmSameRay
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, sumIsPos_iff h1,
    h1.isNeg, sumIsPos_iff h2]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨le_antisymm (not_lt.mp a) (not_lt.mp b), c⟩
  · rintro ⟨a, c⟩; exact ⟨⟨by rw [a]; exact lt_irrefl _, by rw [a]; exact lt_irrefl _⟩, c⟩

theorem agmIsZero_iff : agmIsZero z w = true ↔ toComplex z = 0 ∨ toComplex w = 0 ∨ toComplex z + toComplex w = 0 := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  obtain ⟨b1, b2⟩ := (isFinite_iff w).mp hw
  have k : ∀ {x : AzBigExpFloat}, x.isFinite = true → (x.isZero = true ↔ fval x = 0) := fun {x} hx => by
    rw [isZero_iff_toVal, toVal_of_isFinite hx, Option.some.injEq, EReal.coe_eq_zero]
  have e : ∀ {x y : AzBigExpFloat}, x.isFinite = true → y.isFinite = true → (eqIEEE x (-y) = true ↔ fval x + fval y = 0) := fun {x y} hx hy => by
    rw [eqIEEE_iff, toVal_of_isFinite hx, toVal_neg_of_coe (toVal_of_isFinite hy)]
    constructor
    · rintro ⟨v, h1, h2⟩
      rw [← h2, Option.some.injEq, EReal.coe_eq_coe_iff] at h1; linarith
    · intro h; exact ⟨_, rfl, by rw [show fval x = -fval y by linarith]⟩
  unfold agmIsZero
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, k a1, k a2, k b1, k b2, e a1 b1, e a2 b2, or_assoc]
  simp only [Complex.ext_iff, add_re, add_im, zero_re, zero_im, toComplex_re, toComplex_im]

end Tests

/-! ### The enclosure -/

section Enclosure

variable {z w : AzComplexBigExpFloat} (hz : z.isFinite = true) (hw : w.isFinite = true)

theorem isC_point {z : AzComplexBigExpFloat} (hz : z.isFinite = true) : IsC (ptEncl z.re, ptEncl z.im) (toComplex z) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  exact ⟨ptEncl_spec (toVal_of_isFinite a1), ptEncl_spec (toVal_of_isFinite a2)⟩

theorem evC_point {z : AzComplexBigExpFloat} (hz : z.isFinite = true) : EvC (fun _ => (ptEncl z.re, ptEncl z.im)) (toComplex z) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  exact ⟨(ECv.exact (toVal_of_isFinite a1)).ev, (ECv.exact (toVal_of_isFinite a2)).ev⟩

theorem _root_.Azurite.AzBigExpFloat.ListV.eCv {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) : ECv (sumEncl l) v := by
  have := sumEncl_eCv hl.1; rwa [hl.2] at this

/-- The exact sums at the start. -/
theorem agmStart_lists (hz : z.isFinite = true) (hw : w.isFinite = true) :
    (ListV [z.re, w.re] (toComplex z + toComplex w).re ∧ ListV [z.im, w.im] (toComplex z + toComplex w).im) ∧
    (ListV [exactMul z.re w.re, -exactMul z.im w.im] (toComplex z * toComplex w).re ∧
      ListV [exactMul z.re w.im, exactMul z.im w.re] (toComplex z * toComplex w).im) ∧
    (ListV [exactMul z.re z.re, -exactMul (dbl z.re) w.re, exactMul w.re w.re, -exactMul z.im z.im, exactMul (dbl z.im) w.im, -exactMul w.im w.im]
        ((toComplex z - toComplex w) * (toComplex z - toComplex w)).re ∧
      ListV [exactMul z.re z.im, -exactMul z.re w.im, -exactMul w.re z.im, exactMul w.re w.im]
        (((toComplex z - toComplex w) * (toComplex z - toComplex w)).im / 2)) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  obtain ⟨b1, b2⟩ := (isFinite_iff w).mp hw
  have t1 := toVal_of_isFinite a1
  have t2 := toVal_of_isFinite a2
  have u1 := toVal_of_isFinite b1
  have u2 := toVal_of_isFinite b2
  have m := @toVal_exactMul_coe
  have hd : ∀ {x : AzBigExpFloat} {v : ℝ}, x.toVal = some (v : EReal) → (dbl x).toVal = some ((2 * v : ℝ) : EReal) := fun {x v} hx => by
    have := toVal_shiftLeft_of_toVal hx (AzInt.ofInt 1)
    rwa [AzInt.toInt_ofInt, zpow_one, mul_comm] at this
  have n := @toVal_neg_of_coe
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (ListV.cons t1 (ListV.single u1)).congr rfl
  · exact (ListV.cons t2 (ListV.single u2)).congr rfl
  · exact (ListV.cons (m t1 u1) (ListV.single (n (m t2 u2)))).congr (by rw [mul_re, sub_eq_add_neg]; rfl)
  · exact (ListV.cons (m t1 u2) (ListV.single (m t2 u1))).congr (by rw [mul_im]; rfl)
  · refine (ListV.cons (m t1 t1) (ListV.cons (n (m (hd t1) u1)) (ListV.cons (m u1 u1) (ListV.cons (n (m t2 t2)) (ListV.cons (m (hd t2) u2)
      (ListV.single (n (m u2 u2)))))))).congr ?_
    simp only [mul_re, sub_re, sub_im, toComplex_re, toComplex_im]; ring
  · refine (ListV.cons (m t1 t2) (ListV.cons (n (m t1 u2)) (ListV.cons (n (m u1 t2)) (ListV.single (m u1 u2))))).congr ?_
    simp only [mul_im, sub_re, sub_im, toComplex_re, toComplex_im]; ring

/-- The difference `a₁ − b₁`. -/
theorem agmStart_diff {α β : ℂ} (h1 : α ≠ 0) (h2 : β ≠ 0) (h3 : α + β ≠ 0) :
    (cagmSeq α β 1).1 - (cagmSeq α β 1).2 = (α - β) * (α - β) / 2 / 2 / ((cagmSeq α β 1).1 + (cagmSeq α β 1).2) := by
  have := agm_diff (agmGood_step h1 h2 h3)
  show (α + β) / 2 - agmRoot α β = _
  rw [this]
  congr 1
  ring

theorem half_half_re_im (ζ : ℂ) : (ζ / 2 / 2).re = ζ.re / 2 / 2 ∧ (ζ / 2 / 2).im = ζ.im / 2 / 2 := by
  rw [(half_re_im _).1, (half_re_im _).2, (half_re_im _).1, (half_re_im _).2]; exact ⟨rfl, rfl⟩

theorem agmStart_spec (hz : z.isFinite = true) (hw : w.isFinite = true) (h1 : toComplex z ≠ 0) (h2 : toComplex w ≠ 0)
    (h3 : toComplex z + toComplex w ≠ 0) {W : ℕ} (hW : 64 ≤ W) (h : (agmStart W z w).2 = true) :
    IsAgm (toComplex z) (toComplex w) 1 (agmStart W z w).1 := by
  obtain ⟨⟨s1, s2⟩, ⟨p1, p2⟩, q1, q2⟩ := agmStart_lists hz hw
  have e := fun {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) => isEncl_of_eCv hl.eCv hW
  unfold agmStart at h ⊢
  dsimp only at h ⊢
  rw [Bool.and_eq_true] at h
  have ha : IsC (halfC (sumEncl [z.re, w.re] W, sumEncl [z.im, w.im] W)) (cagmSeq (toComplex z) (toComplex w) 1).1 := halfC_isC ⟨e s1, e s2⟩
  have hr := agmRootEncl_spec (p := (sumEncl [exactMul z.re w.re, -exactMul z.im w.im] W, sumEncl [exactMul z.re w.im, exactMul z.im w.re] W))
    hW (isC_point hz) ⟨e p1, e p2⟩ h1 (agmSide?_spec hz hw) h.1
  have hr' : IsC _ (cagmSeq (toComplex z) (toComplex w) 1).2 := hr
  refine ⟨ha, hr', ?_, ?_⟩
  · dsimp only
    rw [agmStart_diff h1 h2 h3]
    refine divC_isC hW ⟨?_, ?_⟩ (addC_isC hW ha hr') h.2
    · rw [(half_half_re_im _).1]; exact half_isEncl (half_isEncl (e q1))
    · rw [(half_half_re_im _).2]; exact half_isEncl (e q2)
  · dsimp only
    rw [sub_self]
    exact ⟨ptEncl_spec toVal_zero_real, ptEncl_spec toVal_zero_real⟩

theorem agmStart_ev (hz : z.isFinite = true) (hw : w.isFinite = true) (h1 : toComplex z ≠ 0) (h2 : toComplex w ≠ 0)
    (h3 : toComplex z + toComplex w ≠ 0) : (∀ᶠ W in atTop, (agmStart W z w).2 = true) ∧
      EvAgm (toComplex z) (toComplex w) 1 (fun W => (agmStart W z w).1) := by
  obtain ⟨⟨s1, s2⟩, ⟨p1, p2⟩, q1, q2⟩ := agmStart_lists hz hw
  have ha : EvC (fun W => halfC (sumEncl [z.re, w.re] W, sumEncl [z.im, w.im] W)) (cagmSeq (toComplex z) (toComplex w) 1).1 :=
    EvC.halfC (P := fun W => (sumEncl [z.re, w.re] W, sumEncl [z.im, w.im] W)) ⟨s1.eCv.ev, s2.eCv.ev⟩
  obtain ⟨r1, r2⟩ := agmRootEncl_ev (P := fun W => (sumEncl [exactMul z.re w.re, -exactMul z.im w.im] W, sumEncl [exactMul z.re w.im, exactMul z.im w.re] W))
    (evC_point hz) ⟨p1.eCv.ev, p2.eCv.ev⟩ h1 h2 (agmSide?_spec hz hw) (fun h => agmRoot_re_pos h1 h2 (agmSide?_none hz hw h h3))
  have r2' : EvC _ (cagmSeq (toComplex z) (toComplex w) 1).2 := r2
  have hm := ha.addC r2'
  have hg : AgmGood (cagmSeq (toComplex z) (toComplex w) 1).1 (cagmSeq (toComplex z) (toComplex w) 1).2 := agmGood_step h1 h2 h3
  refine ⟨?_, ha, r2', ?_, ?_⟩
  · filter_upwards [r1, hm.normE.lt_zero (normSq_pos.mpr hg.add_ne)] with W c1 c2
    unfold agmStart
    dsimp only
    rw [c1, c2]; rfl
  · rw [agmStart_diff h1 h2 h3]
    refine EvC.divC (P := fun W => (Encl.half (Encl.half (sumEncl _ W)), Encl.half (sumEncl _ W))) ⟨?_, ?_⟩ hm hg.add_ne
    · rw [(half_half_re_im _).1]; exact q1.eCv.ev.half.half
    · rw [(half_half_re_im _).2]; exact q2.eCv.ev.half
  · rw [sub_self]
    exact ⟨(ECv.exact toVal_zero_real).ev, (ECv.exact toVal_zero_real).ev⟩

theorem goodFrom_one {α β : ℂ} (h1 : α ≠ 0) (h2 : β ≠ 0) (h3 : α + β ≠ 0) : GoodFrom α β 1 := fun m hm => by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact agmGood_seq h1 h2 h3 k

/-- **The enclosure is right.** -/
theorem agmEncl_spec (im : Bool) (hz : z.isFinite = true) (hw : w.isFinite = true) (h1 : toComplex z ≠ 0) (h2 : toComplex w ≠ 0)
    (h3 : toComplex z + toComplex w ≠ 0) {W : ℕ} (hW : 64 ≤ W) {E : Encl} (h : agmEncl im z w W = some E) :
    IsEncl E (partC im (cagm (toComplex z) (toComplex w) - (cagmSeq (toComplex z) (toComplex w) 1).1)) := by
  unfold agmEncl at h
  dsimp only at h
  split_ifs at h with hv
  obtain rfl := Option.some.inj h
  have ht := agmStart_spec hz hw h1 h2 h3 hW hv
  exact (agmLoop_sound hW im W (goodFrom_one h1 h2 h3) ht (agmCand_isEncl hW ht im)).1

/-- **The enclosure converges.** -/
theorem agmEncl_ev (im : Bool) (hz : z.isFinite = true) (hw : w.isFinite = true) (h1 : toComplex z ≠ 0) (h2 : toComplex w ≠ 0)
    (h3 : toComplex z + toComplex w ≠ 0) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ W in atTop, ∃ E, agmEncl im z w W = some E ∧
      IsEnclW E (partC im (cagm (toComplex z) (toComplex w) - (cagmSeq (toComplex z) (toComplex w) 1).1)) δ := by
  obtain ⟨s1, s2⟩ := agmStart_ev hz hw h1 h2 h3
  -- a step with a small difference
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ‖toComplex z - toComplex w‖ / 2 ^ (1 + J) ≤ δ / 64 := by
    have t : Tendsto (fun J : ℕ => ‖toComplex z - toComplex w‖ / 2 * (1 / 2 : ℝ) ^ J) atTop (𝓝 0) := by
      simpa using tendsto_half_pow.const_mul (‖toComplex z - toComplex w‖ / 2)
    obtain ⟨J, hJ⟩ := (t.eventually (gt_mem_nhds (show 0 < δ / 64 by linarith))).exists
    refine ⟨J, le_of_eq_of_le ?_ hJ.le⟩
    rw [pow_add, one_div, inv_pow]; field_simp
  have hb : ∀ᶠ W in atTop, IsEncl (agmCand im W (agmStart W z w).1)
      (partC im (cagm (toComplex z) (toComplex w) - (cagmSeq (toComplex z) (toComplex w) 1).1)) := by
    filter_upwards [s2.isAgm, eventually_ge_atTop 64] with W c hW
    exact agmCand_isEncl hW c im
  filter_upwards [s1, agmLoop_width im hδ J (goodFrom_one h1 h2 h3) s2 hb ((norm_cagmSeq_sub_le _ _ _).trans hJ), eventually_gt_atTop J]
    with W c1 c2 hW
  refine ⟨_, ?_, c2 W hW⟩
  unfold agmEncl
  dsimp only
  rw [ite_eq_left c1]

/-- The exact terms are those of `(z + w)/2`. -/
theorem agm_terms (im : Bool) (hz : z.isFinite = true) (hw : w.isFinite = true) :
    ListV [partF im z <<< AzInt.ofInt (-1), partF im w <<< AzInt.ofInt (-1)] (partC im (cagmSeq (toComplex z) (toComplex w) 1).1) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  obtain ⟨b1, b2⟩ := (isFinite_iff w).mp hw
  have hs : ∀ {x : AzBigExpFloat}, x.isFinite = true → (x <<< AzInt.ofInt (-1)).toVal = some ((fval x / 2 : ℝ) : EReal) := fun {x} hx => by
    have := toVal_shiftLeft_of_toVal (toVal_of_isFinite hx) (AzInt.ofInt (-1))
    rwa [AzInt.toInt_ofInt, zpow_neg_one, ← div_eq_mul_inv] at this
  have e : (cagmSeq (toComplex z) (toComplex w) 1).1 = (toComplex z + toComplex w) / 2 := rfl
  rw [e]
  cases im
  · refine (ListV.cons (hs a1) (ListV.single (hs b1))).congr ?_
    show _ = ((toComplex z + toComplex w) / 2).re
    rw [(half_re_im _).1, add_re, toComplex_re, toComplex_re]; ring
  · refine (ListV.cons (hs a2) (ListV.single (hs b2))).congr ?_
    show _ = ((toComplex z + toComplex w) / 2).im
    rw [(half_re_im _).2, add_im, toComplex_im, toComplex_im]; ring

variable {d : AzBigExpFloat} {D : ℝ}

/-- **Every bracket that decides is right.** -/
theorem agmApprox_spec (im : Bool) (hz : z.isFinite = true) (hw : w.isFinite = true) (h1 : toComplex z ≠ 0) (h2 : toComplex w ≠ 0)
    (h3 : toComplex z + toComplex w ≠ 0) (hd : d.toVal = some (D : EReal)) (hD : 0 < D) (p : ℕ) (mode : RoundingMode) {w₀ : ℕ} (hw₀ : 64 ≤ w₀)
    (h : (roundingPossible (agmApprox im z w d w₀).1 (agmApprox im z w d w₀).2 p mode).isSome = true) :
    IsBracket (agmApprox im z w d w₀) (partC im (cagm (toComplex z) (toComplex w)) / D) := by
  have hW : 64 ≤ w₀ + agmExtra z w := by omega
  unfold agmApprox at h ⊢
  dsimp only at h ⊢
  cases hE : agmEncl im z w (w₀ + agmExtra z w) with
  | none => rw [hE] at h; dsimp only at h; rw [roundingPossible_noBracket] at h; exact absurd h (by simp)
  | some E =>
    dsimp only
    obtain ⟨δ, hδ⟩ := isEnclW_of_isEncl (agmEncl_spec im hz hw h1 h2 h3 hW hE)
    have ht := agm_terms im hz hw
    obtain ⟨lv, hv, k1, k2, k3, k4, -⟩ := sumDivBracket_spec ht.1 hd hD hW hδ
    rw [ht.2, partC_sub, add_sub_cancel] at k3 k4
    exact ⟨lv, hv, k1, k2, k3, k4⟩

/-- **Some attempt decides**, unless the value is a rounding boundary. -/
theorem agmApprox_exists (im : Bool) (hz : z.isFinite = true) (hw : w.isFinite = true) (h1 : toComplex z ≠ 0) (h2 : toComplex w ≠ 0)
    (h3 : toComplex z + toComplex w ≠ 0) (hd : d.toVal = some (D : EReal)) (hD : 0 < D) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hv : ((partC im (cagm (toComplex z) (toComplex w)) / D : ℝ) : EReal) ∉ floatSet (p + 1)) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (agmApprox im z w d (w₀ * 2 ^ f)).1 (agmApprox im z w d (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  classical
  set v := partC im (cagm (toComplex z) (toComplex w)) / D with hvdef
  set x := partC im (cagm (toComplex z) (toComplex w) - (cagmSeq (toComplex z) (toComplex w) 1).1) with hx
  have hv0 : v ≠ 0 := fun h => hv (by rw [h]; exact ⟨AzBigExpFloat.zero, Or.inr rfl, by simp⟩)
  -- tight brackets from some precision on
  have tight : ∀ η : ℝ, 0 < η → ∀ᶠ w₀ in atTop, ∃ lv hv' : ℝ, Rounds (agmApprox im z w d w₀).1 lv ∧ Rounds (agmApprox im z w d w₀).2 hv' ∧
      lv ≤ v ∧ v ≤ hv' ∧ hv' - lv ≤ η := fun η hη => by
    set δ := min 1 (η * D / 2) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have t1 : Tendsto (fun W : ℕ => (5 * (2 * (|x| + 1) + 1)) * (1 / 2 : ℝ) ^ W) atTop (𝓝 0) := by
      simpa using tendsto_half_pow.const_mul (5 * (2 * (|x| + 1) + 1))
    have hshift : Tendsto (fun w₀ : ℕ => w₀ + agmExtra z w) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
    filter_upwards [hshift.eventually (agmEncl_ev im hz hw h1 h2 h3 hδ0), eventually_ge_atTop 64,
      hshift.eventually (t1.eventually (gt_mem_nhds (show 0 < η * D / 2 by positivity)))] with w₀ ⟨E, hE, hEw⟩ hw64 h5
    have ht := agm_terms im hz hw
    obtain ⟨lv, hv', k1, k2, k3, k4, k5⟩ := sumDivBracket_spec ht.1 hd hD (by omega : 64 ≤ w₀ + agmExtra z w) hEw
    rw [ht.2, partC_sub, add_sub_cancel] at k3 k4
    have e : agmApprox im z w d w₀
        = sumDivBracket [partF im z <<< AzInt.ofInt (-1), partF im w <<< AzInt.ofInt (-1)] d E (w₀ + agmExtra z w) := by
      unfold agmApprox; dsimp only; rw [hE]
    rw [e]
    refine ⟨lv, hv', k1, k2, k3.le, k4, k5.trans ?_⟩
    rw [div_le_iff₀ hD]
    have h6 : δ ≤ 1 := min_le_left _ _
    have h7 : δ ≤ η * D / 2 := min_le_right _ _
    have h8 : (5 * (2 * (|x| + δ) + 1)) * (1 / 2 : ℝ) ^ (w₀ + agmExtra z w) ≤ (5 * (2 * (|x| + 1) + 1)) * (1 / 2 : ℝ) ^ (w₀ + agmExtra z w) := by
      gcongr
    linarith
  -- the distance to the next boundary
  obtain ⟨bm, bp, hbm, hbp, hbmv, hvbp, hgreatest, hleast, -, -⟩ := adjacent_boundaries p v hv0 hv
  set R := min (v - bm) (bp - v) with hR
  have hR0 : 0 < R := lt_min (by linarith) (by linarith)
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.mp (tight (R / 2) (half_pos hR0))
  refine ⟨W₁, ?_⟩
  obtain ⟨lv, hv', hl, hh, hlo, hhi, hwidth⟩ := hW₁ (w₀ * 2 ^ W₁) (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hw₀))
  apply roundingPossible_isSome_of_no_boundary p mode hl hh (by linarith)
  refine no_boundary_of_dist p v _ _ R hv0 hv hlo hhi ?_ (by linarith)
  intro b hb hbne _
  rcases le_or_gt b v with hble | hbgt
  · have := hgreatest b hb hble
    rw [abs_of_nonneg (by linarith)]
    calc R ≤ v - bm := min_le_left _ _
      _ ≤ v - b := by linarith
  · have := hleast b hb hbgt.le
    rw [abs_of_neg (by linarith)]
    calc R ≤ bp - v := min_le_right _ _
      _ ≤ -(v - b) := by linarith

end Enclosure

/-! ### The real case -/

theorem partC_smul (im : Bool) (r : ℝ) (α : ℂ) : partC im ((r : ℂ) * α) = r * partC im α := by
  cases im
  · exact re_ofReal_mul r α
  · exact im_ofReal_mul r α

/-- If `β/α = t > 0`, the AGM is `α AGM(1, t)`. -/
theorem cagm_sameRay {α β : ℂ} (h0 : (β * (starRingEnd ℂ) α).im = 0) (h1 : 0 < (β * (starRingEnd ℂ) α).re) :
    ∃ t : ℝ, 0 < t ∧ β = (t : ℂ) * α ∧ cagm α β = ((BZ.AGM 1 t : ℝ) : ℂ) * α := by
  have ha : α ≠ 0 := fun h => by rw [h, map_zero, mul_zero, zero_re] at h1; exact lt_irrefl _ h1
  have hn := normSq_pos.mpr ha
  obtain ⟨d1, d2⟩ := div_im_re ha β
  have ht : 0 < (β / α).re := by rw [d1] at h1; exact pos_of_mul_pos_right h1 hn.le
  have hi : (β / α).im = 0 := by rw [d2] at h0; exact (mul_eq_zero.mp h0).resolve_left hn.ne'
  have hb : β = (((β / α).re : ℝ) : ℂ) * α := by
    rw [show (((β / α).re : ℝ) : ℂ) = β / α from Complex.ext rfl (by rw [ofReal_im, hi]), div_mul_cancel₀ _ ha]
  refine ⟨(β / α).re, ht, hb, ?_⟩
  have h2 := cagm_mul α ((1 : ℝ) : ℂ) (((β / α).re : ℝ) : ℂ)
  rw [cagm_ofReal one_pos ht, ofReal_one, mul_one, mul_comm α (((β / α).re : ℝ) : ℂ), ← hb] at h2
  rw [h2, mul_comm]

/-- The parts are signed values of the real function. -/
theorem partC_sameRay (im : Bool) {α β : ℂ} (h0 : (β * (starRingEnd ℂ) α).im = 0) (h1 : 0 < (β * (starRingEnd ℂ) α).re) :
    (partC im α = 0 → partC im β = 0 ∧ partC im (cagm α β) = 0) ∧
    (partC im α ≠ 0 → (0 < partC im α ↔ 0 < partC im β) ∧ partC im β ≠ 0 ∧ partC im (cagm α β)
      = (if partC im α < 0 then -1 else 1) * BZ.AGM |partC im α| |partC im β|) := by
  obtain ⟨t, ht, hb, hc⟩ := cagm_sameRay h0 h1
  have e1 : partC im β = t * partC im α := by nth_rewrite 1 [hb]; exact partC_smul im t α
  have e2 : partC im (cagm α β) = BZ.AGM 1 t * partC im α := by rw [hc]; exact partC_smul im _ α
  refine ⟨fun h => by rw [e1, e2, h, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [e1]; exact (mul_pos_iff_of_pos_left ht).symm
  · rw [e1]; exact mul_ne_zero ht.ne' h
  · have hx : 0 < |partC im α| := abs_pos.mpr h
    have h3 := BZ.AGM_smul hx one_pos ht
    rw [mul_one] at h3
    rw [e2, e1, abs_mul, abs_of_pos ht, mul_comm t, h3]
    split_ifs with hs
    · rw [abs_of_neg hs]; ring
    · rw [abs_of_nonneg (not_lt.mp hs)]; ring

/-- `Spec.agm` for positive numbers. -/
theorem spec_agm_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Spec.agm (x : EReal) (y : EReal) = some ((BZ.AGM x y : ℝ) : EReal) := by
  have h1 : (x : EReal) ≠ 0 := by exact_mod_cast hx.ne'
  have h2 : (y : EReal) ≠ 0 := by exact_mod_cast hy.ne'
  rw [Spec.agm_eq_core (fun h => h.1.elim h1 h2)]
  have h3 : ¬((x : EReal) < 0 ∨ (y : EReal) < 0) := by push Not; exact ⟨by exact_mod_cast hx.le, by exact_mod_cast hy.le⟩
  rw [Spec.agmCore, ite_eq_right h3, ite_eq_right (by push Not; exact ⟨h1, h2⟩),
    ite_eq_right (by push Not; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩), EReal.toReal_coe, EReal.toReal_coe]

theorem partF_val (im : Bool) {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    (partF im z).isFinite = true ∧ (partF im z).toVal = some ((partC im (toComplex z) : ℝ) : EReal) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  cases im
  · exact ⟨a1, toVal_of_isFinite a1⟩
  · exact ⟨a2, toVal_of_isFinite a2⟩

theorem agmSigned_eq (im : Bool) {z w : AzComplexBigExpFloat} (hz : z.isFinite = true) (hw : w.isFinite = true) (h : agmSameRay z w = true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) : agmSigned (partF im z) (partF im w) p mode
      = roundVal p mode (some ((partC im (cagm (toComplex z) (toComplex w)) : ℝ) : EReal)) := by
  obtain ⟨h0, h1⟩ := (agmSameRay_iff hz hw).mp h
  obtain ⟨k1, k2⟩ := partC_sameRay im h0 h1
  obtain ⟨f1, v1⟩ := partF_val im hz
  obtain ⟨f2, v2⟩ := partF_val im hw
  have z1 : (partF im z).isZero = true ↔ partC im (toComplex z) = 0 := by
    rw [isZero_iff_toVal, v1, Option.some.injEq, EReal.coe_eq_zero]
  have z2 : (partF im w).isZero = true ↔ partC im (toComplex w) = 0 := by
    rw [isZero_iff_toVal, v2, Option.some.injEq, EReal.coe_eq_zero]
  unfold agmSigned
  by_cases hx : partC im (toComplex z) = 0
  · obtain ⟨g1, g2⟩ := k1 hx
    rw [ite_eq_left (by rw [Bool.and_eq_true, z1, z2]; exact ⟨hx, g1⟩), g2, EReal.coe_zero, roundVal_zero]
  · obtain ⟨g1, g2, g3⟩ := k2 hx
    rw [ite_eq_right (by rw [Bool.and_eq_true, z1]; exact fun h => hx h.1)]
    have s1 := toVal_sign_of_isNegative v1
    have s2 := toVal_sign_of_isNegative v2
    have hs : ((partF im z).isNegative || (partF im w).isNegative) = decide (partC im (toComplex z) < 0) := by
      by_cases hn : partC im (toComplex z) < 0
      · have : (partF im z).isNegative = true := by by_contra hc; linarith [s1.2 (by simpa using hc)]
        rw [this, decide_eq_true hn]; rfl
      · have hp : 0 < partC im (toComplex z) := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hx)
        have e1 : (partF im z).isNegative = false := by by_contra hc; linarith [s1.1 (by simpa using hc)]
        have e2 : (partF im w).isNegative = false := by by_contra hc; linarith [s2.1 (by simpa using hc), g1.mp hp]
        rw [e1, e2, decide_eq_false hn]; rfl
    have a1 := toVal_abs_of_isFinite f1
    have a2 := toVal_abs_of_isFinite f2
    rw [fval_of_toVal_coe v1] at a1
    rw [fval_of_toVal_coe v2] at a2
    rw [hs, signedBy_eq p mode (v := BZ.AGM |partC im (toComplex z)| |partC im (toComplex w)|) (fun m => by
      rw [AzBigExpFloat.agmPrecRound_eq_liftVal₂, liftVal₂, a1, a2, Option.bind_some, Option.bind_some,
        spec_agm_pos (abs_pos.mpr hx) (abs_pos.mpr g2)]), g3]
    congr 3
    by_cases hn : partC im (toComplex z) < 0
    · rw [ite_eq_left (decide_eq_true hn), ite_eq_left hn]; ring
    · rw [ite_eq_right (by simpa using hn), ite_eq_right hn]; ring

/-! ### The functions for finite numbers -/

section Finite

variable (im : Bool) {z w : AzComplexBigExpFloat} {d : AzBigExpFloat} {D : ℝ} {real : Unit → AzBigExpFloat × Ordering} (p : ℕ) [NeZero p]
  (mode : RoundingMode)

/-- The cases without fuel. -/
def AgmKnown (im : Bool) (α β : ℂ) : Prop :=
  (α = 0 ∨ β = 0 ∨ α + β = 0) ∨ ((β * (starRingEnd ℂ) α).im = 0 ∧ 0 < (β * (starRingEnd ℂ) α).re) ∨
    β = if im then (starRingEnd ℂ) α else -(starRingEnd ℂ) α

theorem agmConjZero_iff (hz : z.isFinite = true) (hw : w.isFinite = true) :
    agmConjZero im z w = true ↔ toComplex w = if im then (starRingEnd ℂ) (toComplex z) else -(starRingEnd ℂ) (toComplex z) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
  obtain ⟨b1, b2⟩ := (isFinite_iff w).mp hw
  have e : ∀ {x y : AzBigExpFloat}, x.isFinite = true → y.isFinite = true → (eqIEEE x y = true ↔ fval x = fval y) := fun {x y} hx hy => by
    rw [eqIEEE_iff, toVal_of_isFinite hx, toVal_of_isFinite hy]
    constructor
    · rintro ⟨v, h1, h2⟩
      rw [← h2, Option.some.injEq, EReal.coe_eq_coe_iff] at h1; exact h1
    · intro h; exact ⟨_, rfl, by rw [h]⟩
  have n : ∀ {x : AzBigExpFloat}, x.isFinite = true → (-x).isFinite = true ∧ fval (-x) = -fval x := fun {x} hx => by
    have := toVal_neg_of_coe (toVal_of_isFinite hx)
    exact ⟨isFinite_of_toVal_coe this, fval_of_toVal_coe this⟩
  unfold agmConjZero
  cases im
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Bool.and_eq_true, e a1 (n b1).1, e a2 b2, (n b1).2, Complex.ext_iff]
    simp only [neg_re, neg_im, conj_re, conj_im, toComplex_re, toComplex_im, neg_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [↓reduceIte]
    rw [Bool.and_eq_true, e a1 b1, e a2 (n b2).1, (n b2).2, Complex.ext_iff]
    simp only [conj_re, conj_im, toComplex_re, toComplex_im]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable (hz : z.isFinite = true) (hw : w.isFinite = true) (hd : d.toVal = some (D : EReal)) (hD : 0 < D)
  (hreal : agmSameRay z w = true → real () = roundVal p mode (some ((partC im (cagm (toComplex z) (toComplex w)) / D : ℝ) : EReal)))

include hz hw hreal

/-- **No fuel is involved** in the known cases. -/
theorem agmFinite_known (h : AgmKnown im (toComplex z) (toComplex w)) (fuel : ℕ) :
    agmFinite im fuel z w d real p mode = roundVal p mode (some ((partC im (cagm (toComplex z) (toComplex w)) / D : ℝ) : EReal)) := by
  unfold agmFinite
  split_ifs with c1 c2 c3
  · rw [cagm_eq_zero ((agmIsZero_iff hz hw).mp c1)]
    have : partC im 0 = 0 := by cases im <;> rfl
    rw [this, zero_div, EReal.coe_zero, roundVal_zero]
  · exact hreal c2
  · have h1 := (agmConjZero_iff im hz hw).mp c3
    have : partC im (cagm (toComplex z) (toComplex w)) = 0 := by
      rw [h1]
      cases im
      · exact cagm_re_of_neg_conj _
      · exact cagm_im_of_conj _
    rw [this, zero_div, EReal.coe_zero, roundVal_zero]
  · exfalso
    rcases h with h | h | h
    · exact c1 ((agmIsZero_iff hz hw).mpr h)
    · exact c2 ((agmSameRay_iff hz hw).mpr h)
    · exact c3 ((agmConjZero_iff im hz hw).mpr h)

include hd hD

/-- **The result is right, or `NaN`** if the fuel runs out. -/
theorem agmFinite_sound (fuel : ℕ) :
    agmFinite im fuel z w d real p mode = roundVal p mode (some ((partC im (cagm (toComplex z) (toComplex w)) / D : ℝ) : EReal)) ∨
      agmFinite im fuel z w d real p mode = (.nan, .eq) := by
  by_cases h : AgmKnown im (toComplex z) (toComplex w)
  · exact Or.inl (agmFinite_known im p mode hz hw hreal h fuel)
  · unfold agmFinite
    rw [ite_eq_right (fun c => h (Or.inl ((agmIsZero_iff hz hw).mp c))), ite_eq_right (fun c => h (Or.inr (Or.inl ((agmSameRay_iff hz hw).mp c)))),
      ite_eq_right (fun c => h (Or.inr (Or.inr ((agmConjZero_iff im hz hw).mp c))))]
    have h0 : ¬(toComplex z = 0 ∨ toComplex w = 0 ∨ toComplex z + toComplex w = 0) := fun c => h (Or.inl c)
    push Not at h0
    exact zivLoop_sound p mode (w₀ := 64) (fun W hW hs => agmApprox_spec im hz hw h0.1 h0.2.1 h0.2.2 hd hD p mode hW hs) fuel _
      (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded value**, unless the exact value is a rounding boundary. -/
theorem agmFinite_complete (hv : ((partC im (cagm (toComplex z) (toComplex w)) / D : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      agmFinite im fuel z w d real p mode = roundVal p mode (some ((partC im (cagm (toComplex z) (toComplex w)) / D : ℝ) : EReal)) := by
  by_cases h : AgmKnown im (toComplex z) (toComplex w)
  · exact ⟨0, fun fuel _ => agmFinite_known im p mode hz hw hreal h fuel⟩
  · have h0 : ¬(toComplex z = 0 ∨ toComplex w = 0 ∨ toComplex z + toComplex w = 0) := fun c => h (Or.inl c)
    push Not at h0
    obtain ⟨f, hf⟩ := agmApprox_exists im hz hw h0.1 h0.2.1 h0.2.2 hd hD p mode hv (p + zivGuardBits) (by unfold zivGuardBits; omega)
    refine ⟨f, fun fuel hfuel => ?_⟩
    unfold agmFinite
    rw [ite_eq_right (fun c => h (Or.inl ((agmIsZero_iff hz hw).mp c))), ite_eq_right (fun c => h (Or.inr (Or.inl ((agmSameRay_iff hz hw).mp c)))),
      ite_eq_right (fun c => h (Or.inr (Or.inr ((agmConjZero_iff im hz hw).mp c))))]
    exact zivLoop_complete p mode (w₀ := 64) (fun W hW hs => agmApprox_spec im hz hw h0.1 h0.2.1 h0.2.2 hd hD p mode hW hs) f _
      (by unfold zivGuardBits; omega) hf fuel hfuel

end Finite

/-! ### The known values -/

/-- The parts known to be `0` or dyadic. -/
def AgmD (im : Bool) (α β : ℂ) : Prop :=
  (α = 0 ∨ β = 0 ∨ α + β = 0) ∨ (β = if im then (starRingEnd ℂ) α else -(starRingEnd ℂ) α) ∨
    (((β * (starRingEnd ℂ) α).im = 0 ∧ 0 < (β * (starRingEnd ℂ) α).re) ∧ (partC im α = 0 ∨ (α = β ∧ IsDyadic (partC im α))))

/-- The parts known not to be dyadic: `β/α > 0`, and the part of `α` is not `0`, and not dyadic if `α = β`. -/
def AgmN (im : Bool) (α β : ℂ) : Prop :=
  ((β * (starRingEnd ℂ) α).im = 0 ∧ 0 < (β * (starRingEnd ℂ) α).re) ∧ partC im α ≠ 0 ∧ (α = β → ¬IsDyadic (partC im α))

theorem agmKnown_of {im : Bool} {α β : ℂ} (h : AgmD im α β ∨ AgmN im α β) : AgmKnown im α β := by
  rcases h with (h | h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inl h.1)

theorem agmD_dyadic {im : Bool} {α β : ℂ} (h : AgmD im α β) : IsDyadic (partC im (cagm α β)) := by
  have z : ∀ {x : ℝ}, x = 0 → IsDyadic x := fun h => h ▸ isDyadic_zero
  rcases h with h | h | ⟨⟨h0, h1⟩, h | ⟨rfl, h⟩⟩
  · rw [cagm_eq_zero h]; exact z (by cases im <;> rfl)
  · rw [h]
    cases im
    · exact z (cagm_re_of_neg_conj _)
    · exact z (cagm_im_of_conj _)
  · exact z ((partC_sameRay im h0 h1).1 h).2
  · rwa [cagm_self]

/-- **Schneider's theorem** for numbers with rational parts. -/
theorem agmN_nondyadic {im : Bool} {α β : ℂ} (h : AgmN im α β) (hα : ∃ q : ℚ, partC im α = q) (hβ : ∃ q : ℚ, partC im β = q) :
    ¬IsDyadic (partC im (cagm α β)) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  by_cases he : α = β
  · have := h3 he
    rw [← he, cagm_self]; exact this
  obtain ⟨k1, k2, k3⟩ := (partC_sameRay im h0 h1).2 h2
  obtain ⟨t, ht, hb, -⟩ := cagm_sameRay h0 h1
  have hne : |partC im α| ≠ |partC im β| := fun hc => he (by
    have e1 : partC im β = t * partC im α := by nth_rewrite 1 [hb]; exact partC_smul im t α
    rw [e1, abs_mul, abs_of_pos ht] at hc
    have : t = 1 := mul_right_cancel₀ (abs_pos.mpr h2).ne' (by rw [one_mul]; exact hc.symm)
    rw [hb, this, ofReal_one, one_mul])
  obtain ⟨q, hq⟩ := hα
  obtain ⟨r, hr⟩ := hβ
  have hirr : Irrational (BZ.AGM |partC im α| |partC im β|) := by
    rw [hq, hr] at hne
    rw [hq] at h2
    rw [hr] at k2
    rw [hq, hr]
    rw [← Rat.cast_abs, ← Rat.cast_abs] at hne ⊢
    exact Schneider.irrational_AGM (abs_pos.mpr (by exact_mod_cast h2)) (abs_pos.mpr (by exact_mod_cast k2)) (by exact_mod_cast hne)
  rw [k3]
  refine not_isDyadic_of_irrational ?_
  split_ifs
  · rw [neg_one_mul]; exact hirr.neg
  · rwa [one_mul]

/-! ### Floats -/

/-- Are both positive, or both negative? -/
def SameHalf (a b : EReal) : Prop := (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)

open Classical in
/-- **The value of a part of `AGM(z, w)`**: `none` for `NaN`. -/
noncomputable def agmVal (im : Bool) (x : AzComplexBigExpFloat × AzComplexBigExpFloat) : Option EReal :=
  match x.1.re.toVal, x.1.im.toVal, x.2.re.toVal, x.2.im.toVal with
  | some a, some b, some c, some d =>
    if x.1.isFinite = true ∧ x.2.isFinite = true then some ((partC im (cagm (toComplex x.1) (toComplex x.2)) : ℝ) : EReal)
    else if (b = 0 ∧ d = 0) ∧ SameHalf a c then some (if im then 0 else if a < 0 then ⊥ else ⊤)
    else if (a = 0 ∧ c = 0) ∧ SameHalf b d then some (if im then (if b < 0 then ⊥ else ⊤) else 0)
    else none
  | _, _, _, _ => none

theorem isPositive_iff_lt {x : AzBigExpFloat} {v : EReal} (hx : x.toVal = some v) : x.isPositive = true ↔ 0 < v := by
  have h1 := AzComplexBigExpFloat.isNegative_iff hx
  have h2 := isZero_iff_toVal x
  rw [hx, Option.some.injEq] at h2
  have h3 : x.isPositive = (!x.isNegative && !x.isZero) := by
    cases x with
    | nan => simp at hx
    | infinity s => cases s <;> rfl
    | zero => rfl
    | finite s _ _ _ _ => cases s <;> rfl
  rw [h3, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, h1, h2, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩

theorem sameHalf_iff {x y : AzBigExpFloat} {a b : EReal} (hx : x.toVal = some a) (hy : y.toVal = some b) :
    (agmSameSign x y = true ∧ (!x.isZero) = true) ∧ (!y.isZero) = true ↔ SameHalf a b := by
  have p1 := isPositive_iff_lt hx
  have p2 := isPositive_iff_lt hy
  have n1 := AzComplexBigExpFloat.isNegative_iff hx
  have n2 := AzComplexBigExpFloat.isNegative_iff hy
  have z1 := isZero_iff_toVal x
  have z2 := isZero_iff_toVal y
  rw [hx, Option.some.injEq] at z1
  rw [hy, Option.some.injEq] at z2
  unfold agmSameSign SameHalf
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true,
    ← Bool.not_eq_true, ← Bool.not_eq_true, Bool.and_eq_true, Bool.and_eq_true, p1, p2, n1, n2, z1, z2]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    rcases lt_or_gt_of_ne h3 with h | h
    · rcases lt_or_gt_of_ne h4 with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact absurd ⟨h, h'⟩ h1
    · rcases lt_or_gt_of_ne h4 with h' | h'
      · exact absurd ⟨h, h'⟩ h2
      · exact Or.inl ⟨h, h'⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨⟨fun h => lt_asymm h.1 h1, fun h => lt_asymm h.2 h2⟩, h1.ne'⟩, h2.ne'⟩
    · exact ⟨⟨⟨fun h => lt_asymm h.2 h2, fun h => lt_asymm h.1 h1⟩, h1.ne⟩, h2.ne⟩

theorem roundVal_infSign (p : ℕ) [NeZero p] (mode : RoundingMode) {x : AzBigExpFloat} {a : EReal} (hx : x.toVal = some a) :
    ((.infinity (!x.isNegative), .eq) : AzBigExpFloat × Ordering) = roundVal p mode (some (if a < 0 then ⊥ else ⊤)) := by
  have n1 := AzComplexBigExpFloat.isNegative_iff hx
  by_cases h : a < 0
  · rw [ite_eq_left h, n1.mpr h]
    exact (roundVal_inf p mode false).symm
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr (fun h' => h (n1.mp h'))]
    exact (roundVal_inf p mode true).symm

theorem agmOnRay_iff {x y u v : AzBigExpFloat} {a b c d : EReal} (hx : x.toVal = some a) (hy : y.toVal = some b) (hu : u.toVal = some c)
    (hv : v.toVal = some d) : agmOnRay x y u v = true ↔ (c = 0 ∧ d = 0) ∧ SameHalf a b := by
  have z3 := isZero_iff_toVal u
  have z4 := isZero_iff_toVal v
  rw [hu, Option.some.injEq] at z3
  rw [hv, Option.some.injEq] at z4
  unfold agmOnRay
  rw [← sameHalf_iff hx hy, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, z3, z4]
  tauto

theorem isNaN_false_iff (z : AzComplexBigExpFloat) : z.isNaN = false ↔ (∃ a, z.re.toVal = some a) ∧ ∃ b, z.im.toVal = some b := by
  unfold AzComplexBigExpFloat.isNaN
  rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, isNaN_iff, isNaN_iff]
  exact and_congr Option.ne_none_iff_exists' Option.ne_none_iff_exists'

/-- The function for numbers that are not both finite. -/
theorem agmPart_infinite (im : Bool) (fuel : ℕ) (x : AzComplexBigExpFloat × AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hf : ¬(x.1.isFinite = true ∧ x.2.isFinite = true)) : agmPart im fuel x.1 x.2 p mode = roundVal p mode (agmVal im x) := by
  have nn : ((AzBigExpFloat.nan, .eq) : AzBigExpFloat × Ordering) = roundVal p mode none := by rw [roundVal_none]
  unfold agmPart
  by_cases hn : (x.1.isNaN || x.2.isNaN) = true
  · rw [ite_eq_left hn, nn]
    unfold agmVal
    split
    · next a b c d ha hb hc hd =>
      rw [Bool.or_eq_true] at hn
      rcases hn with hn | hn
      · rw [(isNaN_false_iff _).mpr ⟨⟨a, ha⟩, b, hb⟩] at hn; exact absurd hn Bool.false_ne_true
      · rw [(isNaN_false_iff _).mpr ⟨⟨c, hc⟩, d, hd⟩] at hn; exact absurd hn Bool.false_ne_true
    · rfl
  · rw [ite_eq_right hn, ite_eq_right (by rw [Bool.and_eq_true]; exact hf)]
    rw [Bool.not_eq_true, Bool.or_eq_false_iff, isNaN_false_iff, isNaN_false_iff] at hn
    obtain ⟨⟨⟨a, ha⟩, b, hb⟩, ⟨c, hc⟩, d, hd⟩ := hn
    unfold agmInfinite agmVal
    rw [ha, hb, hc, hd]
    dsimp only
    rw [ite_eq_right hf]
    have c1 := agmOnRay_iff ha hc hb hd
    have c2 := agmOnRay_iff hb hd ha hc
    by_cases h1 : (b = 0 ∧ d = 0) ∧ SameHalf a c
    · rw [ite_eq_left (c1.mpr h1), ite_eq_left h1]
      cases im
      · exact roundVal_infSign p mode ha
      · exact (roundVal_zero p mode).symm
    · rw [ite_eq_right (fun h => h1 (c1.mp h)), ite_eq_right h1]
      by_cases h2 : (a = 0 ∧ c = 0) ∧ SameHalf b d
      · rw [ite_eq_left (c2.mpr h2), ite_eq_left h2]
        cases im
        · exact (roundVal_zero p mode).symm
        · exact roundVal_infSign p mode hb
      · rw [ite_eq_right (fun h => h2 (c2.mp h)), ite_eq_right h2]; exact nn

theorem agmVal_finite (im : Bool) {x : AzComplexBigExpFloat × AzComplexBigExpFloat} (h1 : x.1.isFinite = true) (h2 : x.2.isFinite = true) :
    agmVal im x = some ((partC im (cagm (toComplex x.1) (toComplex x.2)) : ℝ) : EReal) := by
  obtain ⟨a1, a2⟩ := (isFinite_iff x.1).mp h1
  obtain ⟨b1, b2⟩ := (isFinite_iff x.2).mp h2
  unfold agmVal
  rw [toVal_of_isFinite a1, toVal_of_isFinite a2, toVal_of_isFinite b1, toVal_of_isFinite b2]
  dsimp only
  rw [ite_eq_left ⟨h1, h2⟩]

theorem agmPart_finite (im : Bool) (fuel : ℕ) {x : AzComplexBigExpFloat × AzComplexBigExpFloat} (h1 : x.1.isFinite = true)
    (h2 : x.2.isFinite = true) (p : ℕ) (mode : RoundingMode) : agmPart im fuel x.1 x.2 p mode
      = agmFinite im fuel x.1 x.2 AzBigExpFloat.one (fun _ => agmSigned (partF im x.1) (partF im x.2) p mode) p mode := by
  have n : ∀ {z : AzComplexBigExpFloat}, z.isFinite = true → z.isNaN = false := fun {z} hz => by
    obtain ⟨a1, a2⟩ := (isFinite_iff z).mp hz
    exact (isNaN_false_iff z).mpr ⟨⟨_, toVal_of_isFinite a1⟩, _, toVal_of_isFinite a2⟩
  unfold agmPart
  rw [ite_eq_right (by rw [n h1, n h2]; exact Bool.false_ne_true), ite_eq_left (by rw [h1, h2]; rfl)]

theorem isDyadic_partC (im : Bool) {z : AzComplexBigExpFloat} (hz : z.isFinite = true) : IsDyadic (partC im (toComplex z)) :=
  isDyadic_of_toVal (partF_val im hz).2

theorem IsDyadic.exists_rat {x : ℝ} (h : IsDyadic x) : ∃ q : ℚ, x = q := by
  obtain ⟨m, k, rfl⟩ := h
  exact ⟨m * (2 : ℚ) ^ k, by push_cast; rfl⟩

/-- **The specification of the parts of `AGM(z, w)` for floats.** -/
theorem agmPart_zivSpec (im : Bool) : ZivSpec (agmVal im) (fun fuel x p mode => agmPart im fuel x.1 x.2 p mode)
    {x | (x.1.isFinite = true ∧ x.2.isFinite = true) → AgmD im (toComplex x.1) (toComplex x.2)}
    {x | (x.1.isFinite = true ∧ x.2.isFinite = true) ∧ AgmN im (toComplex x.1) (toComplex x.2)} := by
  have one : AzBigExpFloat.one.toVal = some ((1 : ℝ) : EReal) := toVal_one'
  have hreal : ∀ {x : AzComplexBigExpFloat × AzComplexBigExpFloat}, x.1.isFinite = true → x.2.isFinite = true → ∀ (p : ℕ) [NeZero p]
      (mode : RoundingMode), agmSameRay x.1 x.2 = true → agmSigned (partF im x.1) (partF im x.2) p mode
        = roundVal p mode (some ((partC im (cagm (toComplex x.1) (toComplex x.2)) / 1 : ℝ) : EReal)) := fun h1 h2 p _ mode h => by
    rw [div_one]; exact agmSigned_eq im h1 h2 h p mode
  refine ⟨fun fuel x p _ mode => ?_, fun x p _ mode hv => ?_, fun x hx v hv => ?_, fun x hx => ?_, fun x hx fuel p _ mode => ?_⟩
  · by_cases h : x.1.isFinite = true ∧ x.2.isFinite = true
    · rw [agmPart_finite im fuel h.1 h.2, agmVal_finite im h.1 h.2]
      have := agmFinite_sound im p mode h.1 h.2 one one_pos (real := fun _ => agmSigned (partF im x.1) (partF im x.2) p mode)
        (hreal h.1 h.2 p mode) fuel
      rwa [div_one] at this
    · exact Or.inl (agmPart_infinite im fuel x p mode h)
  · by_cases h : x.1.isFinite = true ∧ x.2.isFinite = true
    · have hv' := hv _ (agmVal_finite im h.1 h.2)
      obtain ⟨F, hF⟩ := agmFinite_complete im p mode h.1 h.2 one one_pos (real := fun _ => agmSigned (partF im x.1) (partF im x.2) p mode)
        (hreal h.1 h.2 p mode) (by rwa [div_one])
      refine ⟨F, fun fuel hf => ?_⟩
      rw [agmPart_finite im fuel h.1 h.2, agmVal_finite im h.1 h.2, hF fuel hf, div_one]
    · exact ⟨0, fun fuel _ => agmPart_infinite im fuel x p mode h⟩
  · by_cases h : x.1.isFinite = true ∧ x.2.isFinite = true
    · rw [agmVal_finite im h.1 h.2, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
      rw [← hv]; exact agmD_dyadic (hx h)
    · have hz : v = 0 := by
        unfold agmVal at hv
        split at hv
        · rw [ite_eq_right h] at hv
          split_ifs at hv <;> first | exact absurd (Option.some.inj hv) (EReal.coe_ne_top _).symm |
            exact absurd (Option.some.inj hv) (EReal.coe_ne_bot _).symm | exact (EReal.coe_eq_zero.mp (Option.some.inj hv).symm)
        · simp at hv
      rw [hz]; exact isDyadic_zero
  · obtain ⟨h, hN⟩ := hx
    exact ⟨_, agmVal_finite im h.1 h.2,
      agmN_nondyadic hN (IsDyadic.exists_rat (isDyadic_partC im h.1)) (IsDyadic.exists_rat (isDyadic_partC im h.2))⟩
  · by_cases h : x.1.isFinite = true ∧ x.2.isFinite = true
    · have hk : AgmKnown im (toComplex x.1) (toComplex x.2) := agmKnown_of (hx.elim (fun h' => Or.inl (h' h)) (fun h' => Or.inr h'.2))
      rw [agmPart_finite im fuel h.1 h.2, agmVal_finite im h.1 h.2, agmFinite_known im p mode h.1 h.2
        (real := fun _ => agmSigned (partF im x.1) (partF im x.2) p mode) (hreal h.1 h.2 p mode) hk fuel, div_one]
    · exact agmPart_infinite im fuel x p mode h

/-! ### Gaussian rationals -/

theorem agmRatSigned_eq (im : Bool) {α β : ℂ} (h0 : (β * (starRingEnd ℂ) α).im = 0) (h1 : 0 < (β * (starRingEnd ℂ) α).re) {x y : AzRat}
    (hx : ((AzRat.toRat x : ℚ) : ℝ) = partC im α) (hy : ((AzRat.toRat y : ℚ) : ℝ) = partC im β) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    agmRatSigned x y p mode = roundVal p mode (some ((partC im (cagm α β) : ℝ) : EReal)) := by
  obtain ⟨k1, k2⟩ := partC_sameRay im h0 h1
  unfold agmRatSigned
  by_cases hz : x.num = 0
  · rw [ite_eq_left hz, (k1 (hx ▸ toRat_num_zero hz)).2, EReal.coe_zero, roundVal_zero]
  · have hx0 : partC im α ≠ 0 := fun h => hz ((AzRat.toRat_eq_zero_iff x).mp (hx.trans h))
    obtain ⟨-, g2, g3⟩ := k2 hx0
    rw [ite_eq_right hz, signedBy_eq p mode (v := BZ.AGM |partC im α| |partC im β|) (fun m => by
      rw [AzBigExpFloat.agmRatPrecRound_eq_liftVal₀, liftVal₀, AzRat.toRat_abs, AzRat.toRat_abs, Rat.cast_abs, Rat.cast_abs, hx, hy,
        spec_agm_pos (abs_pos.mpr hx0) (abs_pos.mpr g2)]), g3]
    have hs := not_sign_iff x
    rw [hx] at hs
    congr 3
    by_cases hn : partC im α < 0
    · rw [ite_eq_left (hs.mpr hn), ite_eq_left hn]; ring
    · rw [ite_eq_right (fun h => hn (hs.mp h)), ite_eq_right hn]; ring

/-- The scaled numbers. -/
theorem agmRatArg_spec (u v : AzGaussianRat) : (agmRatArg u v).isFinite = true ∧
    toComplex (agmRatArg u v) = (((u.den.toNat : ℝ) * v.den.toNat : ℝ) : ℂ) * u.toComplex := by
  have hd : (u.den.toNat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_toNat_ne_zero
  have m1 := toVal_exactMul_coe (toVal_ofAzInt u.num.re) (toVal_ofAzNat v.den)
  have m2 := toVal_exactMul_coe (toVal_ofAzInt u.num.im) (toVal_ofAzNat v.den)
  refine ⟨(isFinite_iff _).mpr ⟨isFinite_of_toVal_coe m1, isFinite_of_toVal_coe m2⟩, ?_⟩
  have e : ∀ n : AzInt, ((AzRat.toRat (AzRat.ofAzInts n u.den.toAzInt) : ℚ) : ℝ) = (n.toInt : ℝ) / u.den.toNat := fun n => by
    rw [AzRat.toRat_ofAzInts, AzNat.toInt_toAzInt]; push_cast; rfl
  apply Complex.ext
  · rw [re_ofReal_mul, toComplex_re]
    show fval (exactMul _ _) = _ * ((AzRat.toRat (AzRat.ofAzInts u.num.re u.den.toAzInt) : ℚ) : ℝ)
    rw [fval_of_toVal_coe m1, e]; field_simp
  · rw [im_ofReal_mul, toComplex_im]
    show fval (exactMul _ _) = _ * ((AzRat.toRat (AzRat.ofAzInts u.num.im u.den.toAzInt) : ℚ) : ℝ)
    rw [fval_of_toVal_coe m2, e]; field_simp

theorem ray_smul {c : ℝ} (hc : 0 < c) (α β : ℂ) :
    ((((c : ℂ) * β) * (starRingEnd ℂ) ((c : ℂ) * α)).im = 0 ∧ 0 < (((c : ℂ) * β) * (starRingEnd ℂ) ((c : ℂ) * α)).re) ↔
      ((β * (starRingEnd ℂ) α).im = 0 ∧ 0 < (β * (starRingEnd ℂ) α).re) := by
  have e : ((c : ℂ) * β) * (starRingEnd ℂ) ((c : ℂ) * α) = ((c * c : ℝ) : ℂ) * (β * (starRingEnd ℂ) α) := by
    rw [map_mul, conj_ofReal]; push_cast; ring
  have h := mul_pos hc hc
  rw [e, re_ofReal_mul, im_ofReal_mul, mul_pos_iff_of_pos_left h, mul_eq_zero, or_iff_right h.ne']

theorem agmKnown_smul {c : ℝ} (hc : 0 < c) {im : Bool} {α β : ℂ} (h : AgmKnown im α β) : AgmKnown im ((c : ℂ) * α) ((c : ℂ) * β) := by
  rcases h with (h | h | h) | h | h
  · exact Or.inl (Or.inl (by rw [h, mul_zero]))
  · exact Or.inl (Or.inr (Or.inl (by rw [h, mul_zero])))
  · exact Or.inl (Or.inr (Or.inr (by rw [← mul_add, h, mul_zero])))
  · exact Or.inr (Or.inl ((ray_smul hc α β).mpr h))
  · refine Or.inr (Or.inr ?_)
    rw [h, map_mul, conj_ofReal]
    cases im
    · simp
    · simp

/-- **The specification of the parts of `AGM(u, v)` for Gaussian rationals.** -/
theorem agmRatPart_zivSpec (im : Bool) : ZivSpec
    (fun x : AzGaussianRat × AzGaussianRat => some ((partC im (cagm x.1.toComplex x.2.toComplex) : ℝ) : EReal))
    (fun fuel x p mode => agmRatPart im fuel x.1 x.2 p mode)
    {x | AgmD im x.1.toComplex x.2.toComplex} {x | AgmN im x.1.toComplex x.2.toComplex} := by
  have pos : ∀ u : AzGaussianRat, (0 : ℝ) < u.den.toNat := fun u =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero u.den_toNat_ne_zero)
  have hd : ∀ u v : AzGaussianRat, (exactMul (.ofAzNat u.den) (.ofAzNat v.den)).toVal = some (((u.den.toNat : ℝ) * v.den.toNat : ℝ) : EReal) :=
    fun u v => toVal_exactMul_coe (toVal_ofAzNat _) (toVal_ofAzNat _)
  -- the value of the scaled problem
  have e : ∀ u v : AzGaussianRat, partC im (cagm (toComplex (agmRatArg u v)) (toComplex (agmRatArg v u))) / ((u.den.toNat : ℝ) * v.den.toNat)
      = partC im (cagm u.toComplex v.toComplex) := fun u v => by
    rw [(agmRatArg_spec u v).2, (agmRatArg_spec v u).2, mul_comm (v.den.toNat : ℝ), cagm_mul, partC_smul,
      mul_div_cancel_left₀ _ (mul_pos (pos u) (pos v)).ne']
  have hreal : ∀ (u v : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode), agmSameRay (agmRatArg u v) (agmRatArg v u) = true →
      (if im then agmRatSigned u.im v.im p mode else agmRatSigned u.re v.re p mode) = roundVal p mode
        (some ((partC im (cagm (toComplex (agmRatArg u v)) (toComplex (agmRatArg v u))) / ((u.den.toNat : ℝ) * v.den.toNat) : ℝ) : EReal)) :=
    fun u v p _ mode h => by
      have h' := (agmSameRay_iff (agmRatArg_spec u v).1 (agmRatArg_spec v u).1).mp h
      rw [(agmRatArg_spec u v).2, (agmRatArg_spec v u).2, mul_comm (v.den.toNat : ℝ), ray_smul (mul_pos (pos u) (pos v))] at h'
      rw [e]
      cases im
      · exact agmRatSigned_eq false h'.1 h'.2 rfl rfl p mode
      · exact agmRatSigned_eq true h'.1 h'.2 rfl rfl p mode
  have rat : ∀ u : AzGaussianRat, ∃ q : ℚ, partC im u.toComplex = q := fun u => by
    cases im
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  refine ⟨fun fuel x p _ mode => ?_, fun x p _ mode hv => ?_, fun x hx v hv => ?_, fun x hx => ?_, fun x hx fuel p _ mode => ?_⟩
  · have := agmFinite_sound im p mode (agmRatArg_spec x.1 x.2).1 (agmRatArg_spec x.2 x.1).1 (hd x.1 x.2) (mul_pos (pos x.1) (pos x.2))
      (real := fun _ => if im then agmRatSigned x.1.im x.2.im p mode else agmRatSigned x.1.re x.2.re p mode) (hreal x.1 x.2 p mode) fuel
    rwa [e] at this
  · obtain ⟨F, hF⟩ := agmFinite_complete im p mode (agmRatArg_spec x.1 x.2).1 (agmRatArg_spec x.2 x.1).1 (hd x.1 x.2)
      (mul_pos (pos x.1) (pos x.2)) (real := fun _ => if im then agmRatSigned x.1.im x.2.im p mode else agmRatSigned x.1.re x.2.re p mode)
      (hreal x.1 x.2 p mode) (by rw [e]; exact hv _ rfl)
    refine ⟨F, fun fuel hf => ?_⟩
    have := hF fuel hf
    rwa [e] at this
  · rw [Option.some.injEq, EReal.coe_eq_coe_iff] at hv
    rw [← hv]; exact agmD_dyadic hx
  · exact ⟨_, rfl, agmN_nondyadic hx (rat x.1) (rat x.2)⟩
  · have hk := agmKnown_smul (mul_pos (pos x.1) (pos x.2)) (agmKnown_of hx)
    have hk' : AgmKnown im (toComplex (agmRatArg x.1 x.2)) (toComplex (agmRatArg x.2 x.1)) := by
      rw [(agmRatArg_spec x.1 x.2).2, (agmRatArg_spec x.2 x.1).2, mul_comm (x.2.den.toNat : ℝ)]; exact hk
    have := agmFinite_known im (d := exactMul (.ofAzNat x.1.den) (.ofAzNat x.2.den)) p mode (agmRatArg_spec x.1 x.2).1 (agmRatArg_spec x.2 x.1).1
      (real := fun _ => if im then agmRatSigned x.1.im x.2.im p mode else agmRatSigned x.1.re x.2.re p mode) (hreal x.1 x.2 p mode) hk' fuel
    rwa [e] at this

/-! ### The functions -/

section Functions

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem agmPrecRoundFuel_eq (fuel : ℕ × ℕ) (z w : AzComplexBigExpFloat) : agmPrecRoundFuel fuel z w pRe pIm mRe mIm
    = pair (agmPart false fuel.1 z w pRe mRe) (agmPart true fuel.2 z w pIm mIm) := by
  unfold agmPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

theorem agmGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (u v : AzGaussianRat) : agmGaussianRatPrecRoundFuel fuel u v pRe pIm mRe mIm
    = pair (agmRatPart false fuel.1 u v pRe mRe) (agmRatPart true fuel.2 u v pIm mIm) := by
  unfold agmGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **For `w/z > 0` the result is correctly rounded**, without fuel. -/
theorem agmPrecRound_eq_roundC_of_sameRay {z w : AzComplexBigExpFloat} (hz : z.isFinite = true) (hw : w.isFinite = true)
    (h : (toComplex w * (starRingEnd ℂ) (toComplex z)).im = 0 ∧ 0 < (toComplex w * (starRingEnd ℂ) (toComplex z)).re) :
    agmPrecRound z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (cagm (toComplex z) (toComplex w)) := by
  have key : ∀ (im : Bool) (fuel p : ℕ) [NeZero p] (mode : RoundingMode), agmPart im fuel z w p mode
      = roundVal p mode (some ((partC im (cagm (toComplex z) (toComplex w)) : ℝ) : EReal)) := fun im fuel p _ mode => by
    rw [agmPart_finite im fuel (x := (z, w)) hz hw, agmFinite_known im (D := 1) p mode hz hw (fun h' => by
      rw [div_one]; exact agmSigned_eq im hz hw h' p mode) (Or.inr (Or.inl h)) fuel, div_one]
  unfold agmPrecRound
  rw [agmPrecRoundFuel_eq, key, key, roundC_eq]
  rfl

end Functions

end AzComplexBigExpFloat

end Azurite
