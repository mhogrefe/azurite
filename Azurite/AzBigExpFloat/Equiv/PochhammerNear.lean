/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PochhammerNear
public import Azurite.AzBigExpFloat.Equiv.NearRound
public import Azurite.AzBigExpFloat.Equiv.Beta
public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.PowBase
public import Azurite.AzNat.Equiv.Combinatorics.Factorial

@[expose] public section

/-!
# Equivalence: `(x)ₙ` near a simple leading term

`pochNear?_eq`, `recipPochNear?_eq`: when the paths of `PochhammerNear.lean` answer, they answer
with the correct rounding.  The bounds of the factors are elementary estimates of finite
products (`prod_one_add_near`, `prod_one_sub_near`, and their reciprocals).
-/

namespace Azurite.AzBigExpFloat

open Finset

/-! ### Products near `1` -/

theorem prod_one_add_near {n : ℕ} {a : ℕ → ℝ} (ha : ∀ j ∈ range n, 0 ≤ a j)
    (h0 : ∃ j ∈ range n, 0 < a j) {δ : ℝ} (hs : 2 * ∑ j ∈ range n, a j ≤ δ) (hδ : δ ≤ 1) :
    1 < ∏ j ∈ range n, (1 + a j) ∧ ∏ j ∈ range n, (1 + a j) ≤ 1 + δ := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range n, a j := ⟨_, rfl⟩
  rw [← hS] at hs
  have hS0 : 0 ≤ S := hS ▸ sum_nonneg ha
  constructor
  · obtain ⟨i, hi, hi0⟩ := h0
    calc (1 : ℝ) < 1 + a i := by linarith
      _ ≤ ∏ j ∈ range n, (1 + a j) := by
        rw [← mul_prod_erase _ _ hi]
        exact le_mul_of_one_le_right (by linarith)
          (one_le_prod₀ fun j hj => by linarith [ha j (mem_of_mem_erase hj)])
  · have h1 : ∏ j ∈ range n, (1 + a j) ≤ Real.exp S := by
      rw [hS, Real.exp_sum]
      exact prod_le_prod₀ (fun j hj => by linarith [ha j hj])
        fun j _ => by linarith [Real.add_one_le_exp (a j)]
    have h2 := Real.abs_exp_sub_one_sub_id_le (x := S) (by rw [abs_of_nonneg hS0]; linarith)
    have h3 := (abs_le.mp h2).2
    nlinarith

theorem prod_one_sub_near {n : ℕ} {a : ℕ → ℝ} (ha : ∀ j ∈ range n, 0 ≤ a j)
    (h0 : ∃ j ∈ range n, 0 < a j) {δ : ℝ} (hs : 2 * ∑ j ∈ range n, a j ≤ δ) (hδ : δ ≤ 1) :
    1 - δ / 2 ≤ ∏ j ∈ range n, (1 - a j) ∧ ∏ j ∈ range n, (1 - a j) < 1 := by
  have hle : ∀ j ∈ range n, a j ≤ 1 / 2 := fun j hj => by
    have := single_le_sum ha hj; linarith
  have key : ∀ s : Finset ℕ, s ⊆ range n → 1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) ∧
      0 ≤ ∏ j ∈ s, (1 - a j) ∧ ∏ j ∈ s, (1 - a j) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert i s hi ih =>
      intro hsub
      obtain ⟨h1, h2, h3⟩ := ih ((subset_insert i s).trans hsub)
      have hi' := hsub (mem_insert_self i s)
      have b1 := ha i hi'
      have b2 := hle i hi'
      rw [sum_insert hi, prod_insert hi]
      exact ⟨by nlinarith, mul_nonneg (by linarith) h2, by nlinarith⟩
  refine ⟨by linarith [(key _ subset_rfl).1], ?_⟩
  obtain ⟨i, hi, hi0⟩ := h0
  obtain ⟨-, h2, h3⟩ := key _ (erase_subset i (range n))
  rw [← mul_prod_erase _ _ hi]
  have := hle i hi
  nlinarith

/-! ### The paths -/

/-- `2^(e − 1) ≤ |x| < 2^e` for the exponent `e` of a nonzero finite float. -/
theorem abs_bounds_expOf {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (h0 : xv ≠ 0) :
    (2 : ℝ) ^ ((expOf x).toInt - 1) ≤ |xv| ∧ |xv| < (2 : ℝ) ^ (expOf x).toInt := by
  refine ⟨?_, abs_lt_two_zpow_expOf hx⟩
  cases x with
  | nan => simp at hx
  | infinity s => cases s <;> simp at hx
  | zero => rw [toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hx; exact absurd hx.symm h0
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
    rw [← hx]
    exact (abs_finiteVal_bounds s e hv).1

theorem toVal_abs_of_coe {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) :
    x.abs.toVal = some ((|xv| : ℝ) : EReal) := by
  rw [toVal_abs, hx, Option.map_some, ← EReal.coe_neg]
  congr 1

/-- `powEncl` encloses the power of a positive base. -/
theorem powEncl_isEncl {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (h0 : 0 < xv) {P : ℕ} (hP : 0 < P) :
    IsEncl (powEncl x y P) (xv ^ yv) := by
  have : NeZero P := ⟨hP.ne'⟩
  have hs : Spec.nanIf (x.toVal = some 0 ∧ ∃ b, y.toVal = some b ∧ Spec.IsNegOddInt b)
      (Spec.pow x.toVal y.toVal) = some ((xv ^ yv : ℝ) : EReal) := by
    have hx0 : ¬ (x.toVal = some 0 ∧ ∃ b, y.toVal = some b ∧ Spec.IsNegOddInt b) := by
      rintro ⟨h, -⟩
      rw [hx, Option.some.injEq, EReal.coe_eq_zero] at h
      exact h0.ne' h
    unfold Spec.nanIf
    rw [ite_eq_right hx0, hx, hy]
    unfold Spec.pow
    by_cases hy0 : yv = 0
    · rw [ite_eq_left (by rw [hy0]; rfl), hy0, Real.rpow_zero]; rfl
    rw [ite_eq_right (by rw [Option.some.injEq, EReal.coe_eq_zero]; exact hy0)]
    by_cases hx1 : xv = 1
    · rw [ite_eq_left (by rw [hx1]; rfl), hx1, Real.one_rpow]; rfl
    rw [ite_eq_right (by
      rw [Option.some.injEq, ← EReal.coe_one, EReal.coe_eq_coe_iff]; exact hx1)]
    show Spec.powVal _ _ = _
    unfold Spec.powVal
    rw [ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _),
      ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _),
      ite_eq_right (by rw [EReal.coe_eq_zero]; exact h0.ne'),
      ite_eq_left (Or.inl (by exact_mod_cast h0)), EReal.toReal_coe, EReal.toReal_coe]
  obtain ⟨l, hl, hl1, -⟩ := roundVal_floor_spec P (xv ^ yv)
  obtain ⟨u, hu, hu1⟩ := roundVal_ceiling_spec P (xv ^ yv)
  refine ⟨l, u, ?_, ?_, hl1, hu1⟩
  · show (powPrecRound x y P .Floor).1.toVal = _
    rw [powPrecRound_eq, hs]; exact hl
  · show (powPrecRound x y P .Ceiling).1.toVal = _
    rw [powPrecRound_eq, hs]; exact hu

/-- The value: `(x)ₙ`, or `1/((x − n)ₙ)` for `recip`. -/
noncomputable def pochNearVal (recip : Bool) (xv : ℝ) (n : ℕ) : ℝ :=
  if recip then (∏ j ∈ range n, (xv - n + j))⁻¹ else ∏ j ∈ range n, (xv + j)

theorem prod_sub_reflect (xv : ℝ) (n : ℕ) :
    ∏ j ∈ range n, (xv - n + j) = ∏ j ∈ range n, (xv - ((j : ℝ) + 1)) := by
  rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have h1 : 1 + j ≤ n := by have := mem_range.mp hj; omega
  rw [show n - 1 - j = n - (1 + j) by omega, Nat.cast_sub h1]; push_cast; ring

theorem neg_one_pow_ite (n : ℕ) : (-1 : ℝ) ^ n = if (n % 2 == 1) = true then -1 else 1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, ite_eq_right (by rw [beq_iff_eq]; have := Nat.even_iff.mp h; omega)]
  · rw [h.neg_one_pow, ite_eq_left (by rw [beq_iff_eq]; exact Nat.odd_iff.mp h)]

theorem prod_const_range' (c : ℝ) (n : ℕ) : ∏ _j ∈ range n, c = c ^ n := by rw [prod_const, card_range]

/-- The size of `n`. -/
theorem lt_two_pow_log2_succ (n : ℕ) : (n : ℝ) < 2 ^ (n.log2 + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact_mod_cast (Nat.log2_lt h.ne').mp (Nat.lt_succ_self _)

theorem pochHuge?_eq {recip : Bool} {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {n : ℕ}
    (hn : 1 ≤ n) (hn2 : recip = false → 2 ≤ n) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : pochHuge? recip x n p mode = some r) :
    r = roundVal p mode (some ((pochNearVal recip xv n : ℝ) : EReal)) := by
  unfold pochHuge? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, he⟩ := hc
  obtain ⟨E, hE⟩ : ∃ E, E = (expOf x).abs.toNat := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = n.log2 + 1 := ⟨_, rfl⟩
  have hnE := lt_two_pow_log2_succ n
  rw [← hs'] at h he hnE
  rw [← hE] at h he
  have hET : (expOf x).toInt = E := by rw [toInt_eq_of_sign, ite_eq_left hs, hE]
  have hx0 : xv ≠ 0 := by
    rintro rfl
    cases x with
    | nan => simp at hx
    | infinity s => cases s <;> simp at hx
    | zero =>
      have h0 : (expOf zero).abs.toNat = 0 := by decide
      rw [h0] at hE; omega
    | finite s e q m hv =>
      rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
      exact finiteVal_ne_zero s e hv hx
  obtain ⟨hlo, -⟩ := abs_bounds_expOf hx hx0
  rw [hET] at hlo
  obtain ⟨X, hX⟩ : ∃ X, X = |xv| := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ abs_pos.mpr hx0
  rw [← hX] at hlo
  -- the sum of the deviations
  have hδ : 2 * ((n : ℝ) ^ 2 / X) ≤ (1 / 2 : ℝ) ^ (E - (2 * s + 2)) := by
    have h1 : (2 : ℝ) ^ ((E : ℤ) - 1) = 2 ^ (2 * s + 1) * 2 ^ (E - (2 * s + 2)) := by
      rw [← pow_add, ← zpow_natCast]; congr 1; omega
    rw [h1] at hlo
    have h2 : (n : ℝ) ^ 2 ≤ 2 ^ (2 * s) := by
      rw [mul_comm 2 s, pow_mul]; exact pow_le_pow_left₀ n.cast_nonneg hnE.le 2
    rw [one_div, inv_pow, ← mul_div_assoc, div_le_iff₀ hX0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc 2 * (n : ℝ) ^ 2 * 2 ^ (E - (2 * s + 2)) ≤ 2 * 2 ^ (2 * s) * 2 ^ (E - (2 * s + 2)) := by gcongr
      _ = 2 ^ (2 * s + 1) * 2 ^ (E - (2 * s + 2)) := by rw [pow_succ]; ring
      _ ≤ X := hlo
  have hδ1 : (1 / 2 : ℝ) ^ (E - (2 * s + 2)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsum (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      2 * ∑ j ∈ range n, ((j : ℝ) + c) / X ≤ (1 / 2 : ℝ) ^ (E - (2 * s + 2)) := by
    refine le_trans ?_ hδ
    rw [← sum_div]
    have : ∑ j ∈ range n, ((j : ℝ) + c) ≤ (n : ℝ) ^ 2 := by
      calc _ ≤ ∑ _j ∈ range n, (n : ℝ) := sum_le_sum fun j hj => by
            have : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hj
            linarith
        _ = (n : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    gcongr
  obtain ⟨hneg1, hneg2⟩ := toVal_sign_of_isNegative hx
  have hab := toVal_abs_of_coe hx
  rw [← hX] at hab
  have hyv := toVal_ofAzNat_ofNat n
  refine firstSome?_eq (fun P hP r hr => ?_) 3 _ (by unfold nearGuard zivGuardBits; omega) r h
  have hsgn : xv = (if x.isNegative = true then -1 else 1) * X := by
    cases hb : x.isNegative with
    | true => rw [hX, abs_of_neg (hneg1 hb)]; simp
    | false => rw [hX, abs_of_nonneg (hneg2 hb)]; simp
  have hpow : xv ^ n = (if (x.isNegative && n % 2 == 1) = true then -1 else 1) * X ^ n := by
    rw [hsgn]
    cases x.isNegative with
    | true => simp only [↓reduceIte, Bool.true_and, mul_pow, neg_one_pow_ite]
    | false => simp
  have hinv (q : Bool) : (if q = true then (-1 : ℝ) else 1)⁻¹ = if q = true then -1 else 1 := by
    cases q <;> norm_num
  cases recip with
  | false =>
    have h2n := hn2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    have hC := powEncl_isEncl hab hyv hX0 hP
    rw [Real.rpow_natCast] at hC
    have ha : ∀ j ∈ range n, 0 ≤ ((j : ℝ) + 0) / X := fun j _ => by positivity
    have h0 : ∃ j ∈ range n, 0 < ((j : ℝ) + 0) / X := ⟨1, mem_range.mpr h2n, by simpa using hX0⟩
    refine nearSigned?_eq hC hP (F := ∏ j ∈ range n, (1 + (if x.isNegative = true then -1 else 1) * (((j : ℝ) + 0) / X)))
      (fun hb => ?_) (fun hb => ?_) ?_ hr
    · rw [Bool.not_eq_true'] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact prod_one_add_near ha h0 (hsum 0 le_rfl zero_le_one) hδ1
    · rw [Bool.not_eq_false'] at hb
      simp only [hb, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
      obtain ⟨b1, b2⟩ := prod_one_sub_near ha h0 (hsum 0 le_rfl zero_le_one) hδ1
      exact ⟨by linarith [show 0 < (1 / 2 : ℝ) ^ (E - (2 * s + 2)) by positivity], b2⟩
    · rw [pochNearVal, ite_eq_right (by simp), ← mul_assoc, ← hpow, ← prod_const_range' xv n, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [hsgn]
      have hX' := hX0.ne'
      cases x.isNegative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring
  | true =>
    simp only [↓reduceIte] at hr
    have hC := powEncl_isEncl hab (toVal_neg_coe hyv) hX0 hP
    rw [Real.rpow_neg hX0.le, Real.rpow_natCast] at hC
    have ha : ∀ j ∈ range n, 0 ≤ ((j : ℝ) + 1) / X := fun j _ => by positivity
    have h0 : ∃ j ∈ range n, 0 < ((j : ℝ) + 1) / X := ⟨0, mem_range.mpr hn, by simpa using hX0⟩
    refine nearSigned?_eq hC hP (F := (∏ j ∈ range n, (1 - (if x.isNegative = true then -1 else 1) * (((j : ℝ) + 1) / X)))⁻¹)
      (fun hb => ?_) (fun hb => ?_) ?_ hr
    · rw [Bool.not_eq_true'] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul]
      obtain ⟨b1, b2⟩ := prod_one_sub_near ha h0 (hsum 1 zero_le_one le_rfl) hδ1
      exact inv_near_up b1 b2 hδ1
    · rw [Bool.not_eq_false'] at hb
      simp only [hb, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
      obtain ⟨b1, b2⟩ := prod_one_add_near ha h0 (hsum 1 zero_le_one le_rfl) hδ1
      exact inv_near_down b1 b2
    · rw [pochNearVal, ite_eq_left rfl, prod_sub_reflect, ← mul_inv, ← hinv, ← mul_inv, ← mul_assoc, ← hpow, ← prod_const_range' xv n, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [hsgn]
      cases x.isNegative with
      | true => simp only [↓reduceIte]; field_simp; ring
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; field_simp

theorem pochTiny?_eq {recip : Bool} {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {n : ℕ}
    (hn : 1 ≤ n) (hn2 : recip = false → 2 ≤ n) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : pochTiny? recip x n p mode = some r) :
    r = roundVal p mode (some ((pochNearVal recip xv n : ℝ) : EReal)) := by
  unfold pochTiny? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    Bool.not_eq_true', Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hs, he⟩, -⟩, hz⟩ := hc
  obtain ⟨E, hE⟩ : ∃ E, E = (expOf x).abs.toNat := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = n.log2 + 1 := ⟨_, rfl⟩
  have hnE := lt_two_pow_log2_succ n
  rw [← hs'] at h he hnE
  rw [← hE] at h he
  have hET : (expOf x).toInt = -(E : ℤ) := by rw [toInt_eq_of_sign, ite_eq_right (by rw [hs]; simp), hE]
  have hx0 : xv ≠ 0 := by
    rintro rfl
    have := (isZero_iff_toVal x).mpr hx
    rw [hz] at this; cases this
  obtain ⟨-, hhi⟩ := abs_bounds_expOf hx hx0
  rw [hET, zpow_neg, zpow_natCast] at hhi
  obtain ⟨X, hX⟩ : ∃ X, X = |xv| := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ abs_pos.mpr hx0
  rw [← hX] at hhi
  obtain ⟨e, he'⟩ : ∃ e, e = E - (s + 1) := ⟨_, rfl⟩
  have hδ : 2 * ((n : ℝ) * X) ≤ (1 / 2 : ℝ) ^ e := by
    have h1 : (1 / 2 : ℝ) ^ e = 2 * 2 ^ s * ((2 : ℝ) ^ E)⁻¹ := by
      have : (2 : ℝ) ^ E = 2 ^ e * (2 * 2 ^ s) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [this, one_div, inv_pow]; field_simp
    rw [h1, mul_assoc]
    have := mul_le_mul hnE.le hhi.le hX0.le (by positivity)
    linarith
  have hδ1 : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsum (m : ℕ) (hm : m ≤ n) : 2 * ∑ j ∈ range m, X / ((j : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ e := by
    refine le_trans ?_ hδ
    have : ∑ j ∈ range m, X / ((j : ℝ) + 1) ≤ (n : ℝ) * X := by
      calc _ ≤ ∑ _j ∈ range m, X := sum_le_sum fun j _ => div_le_self hX0.le (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
        _ = (m : ℝ) * X := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    linarith
  obtain ⟨hneg1, hneg2⟩ := toVal_sign_of_isNegative hx
  have hsgn : xv = (if x.isNegative = true then -1 else 1) * X := by
    cases hb : x.isNegative with
    | true => rw [hX, abs_of_neg (hneg1 hb)]; simp
    | false => rw [hX, abs_of_nonneg (hneg2 hb)]; simp
  have ha (m : ℕ) : ∀ j ∈ range m, 0 ≤ X / ((j : ℝ) + 1) := fun j _ => by positivity
  have h0 {m : ℕ} (hm : 1 ≤ m) : ∃ j ∈ range m, 0 < X / ((j : ℝ) + 1) := ⟨0, mem_range.mpr hm, by positivity⟩
  have hfac (m : ℕ) : ((m.factorial : ℕ) : ℝ) = ∏ j ∈ range m, ((j : ℝ) + 1) := by
    rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
  rw [← he'] at h
  have hepos : 0 < (1 / 2 : ℝ) ^ e := by positivity
  cases recip with
  | false =>
    have h2n := hn2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨P, hPdef⟩ : ∃ P, P = p + nearGuard + (x.precision?.getD 1) + (AzNat.factorial (n - 1)).size := ⟨_, rfl⟩
    rw [← hPdef] at h
    have hP : 0 < P := by rw [hPdef]; unfold nearGuard zivGuardBits; omega
    have : NeZero P := ⟨hP.ne'⟩
    have hab := toVal_abs_of_coe hx
    rw [← hX] at hab
    have hf : (ofAzNat (AzNat.factorial (n - 1))).toVal = some ((((n - 1).factorial : ℕ) : ℝ) : EReal) := by
      rw [toVal_ofAzNat, AzNat.toNat_factorial]
    obtain ⟨l, hl, hl1, -⟩ := mulFloor_spec hab hf P
    obtain ⟨u, hu, hu1⟩ := mulCeiling_spec hab hf P
    refine nearSigned?_eq (c := X * ((n - 1).factorial : ℕ)) ⟨l, u, hl, hu, hl1, hu1⟩ hP
      (F := ∏ j ∈ range (n - 1), (1 + (if x.isNegative = true then -1 else 1) * (X / ((j : ℝ) + 1))))
      (fun hb => ?_) (fun hb => ?_) ?_ h
    · rw [Bool.not_eq_true'] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact prod_one_add_near (ha _) (h0 (by omega)) (hsum _ (by omega)) hδ1
    · rw [Bool.not_eq_false'] at hb
      simp only [hb, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
      obtain ⟨b1, b2⟩ := prod_one_sub_near (ha (n - 1)) (h0 (by omega)) (hsum _ (by omega)) hδ1
      exact ⟨by linarith, b2⟩
    · rw [pochNearVal, ite_eq_right (by simp)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [prod_range_succ', Nat.add_sub_cancel, hfac, Nat.cast_zero, add_zero, mul_assoc X, ← prod_mul_distrib, ← mul_assoc, ← hsgn, mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [hsgn]; push_cast
      have : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
  | true =>
    simp only [↓reduceIte] at h
    have hf : (ofAzNat (AzNat.factorial n)).toVal = some (((n.factorial : ℕ) : ℝ) : EReal) := by
      rw [toVal_ofAzNat, AzNat.toNat_factorial]
    have hf0 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    refine firstSome?_eq (fun P hP r hr => ?_) 1 _ (by unfold nearGuard zivGuardBits; omega) r h
    have : NeZero P := ⟨hP.ne'⟩
    obtain ⟨l, hl, hl1, -⟩ := divFloor_abs toVal_one' hf hf0 P
    obtain ⟨u, hu, hu1, -⟩ := divCeiling_abs toVal_one' hf hf0 P
    refine nearSigned?_eq (c := 1 / (n.factorial : ℕ)) ⟨l, u, hl, hu, hl1, hu1⟩ hP
      (F := (∏ j ∈ range n, (1 - (if x.isNegative = true then -1 else 1) * (X / ((j : ℝ) + 1))))⁻¹)
      (fun hb => ?_) (fun hb => ?_) ?_ hr
    · rw [Bool.not_eq_true'] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul]
      obtain ⟨b1, b2⟩ := prod_one_sub_near (ha n) (h0 hn) (hsum n le_rfl) hδ1
      exact inv_near_up b1 b2 hδ1
    · rw [Bool.not_eq_false'] at hb
      simp only [hb, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
      obtain ⟨b1, b2⟩ := prod_one_add_near (ha n) (h0 hn) (hsum n le_rfl) hδ1
      exact inv_near_down b1 b2
    · have hinv : (if (n % 2 == 1) = true then (-1 : ℝ) else 1)⁻¹ = if (n % 2 == 1) = true then -1 else 1 := by
        cases (n % 2 == 1) <;> norm_num
      rw [pochNearVal, ite_eq_left rfl, prod_sub_reflect, one_div, ← mul_inv, ← hinv, ← mul_inv, ← neg_one_pow_ite, hfac, ← prod_mul_distrib, ← prod_const_range' (-1 : ℝ) n, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [hsgn]
      have : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring

/-- **The near paths are correct.** -/
theorem pochNear?_eq {recip : Bool} {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {n : ℕ}
    (hn : 1 ≤ n) (hn2 : recip = false → 2 ≤ n) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : pochNear? recip x n p mode = some r) :
    r = roundVal p mode (some ((pochNearVal recip xv n : ℝ) : EReal)) := by
  unfold pochNear? at h
  split at h
  · next r' hr' =>
    rw [Option.some.injEq] at h
    rw [← h]; exact pochHuge?_eq hx hn hn2 hr'
  · exact pochTiny?_eq hx hn hn2 h

end Azurite.AzBigExpFloat
