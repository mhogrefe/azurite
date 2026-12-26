/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.SumQuot
public import Azurite.AzBigExpFloat.Equiv.SumDiv
public import Azurite.AzBigExpFloat.Equiv.AddMul
public import Azurite.AzBigExpFloat.Equiv.DirectedRounding

@[expose] public section

/-!
# Correct rounding of the quotient of two sums

`sumQuotPrecRound_eq`: for finite terms and a positive divisor, `sumQuotPrecRound xs ys p mode` is the
rounding of the quotient of the real sums.
-/

namespace Azurite.AzBigExpFloat

/-- All terms are finite. -/
def AllFinite (l : List AzBigExpFloat) : Prop := ∀ x ∈ l, x.isFinite = true

theorem spec_sum_of_finite {l : List AzBigExpFloat} (h : AllFinite l) :
    Spec.sum l = some ((realSum l : ℝ) : EReal) := by
  induction l with
  | nil => simp [Spec.sum]
  | cons x l ih =>
    rw [show Spec.sum (x :: l) = x.toVal.bind fun a => (Spec.sum l).bind fun b => Spec.add a b from rfl,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), toVal_of_isFinite (h x List.mem_cons_self),
      Option.bind_some, Option.bind_some, Spec.add_coe_coe, realSum_cons]

theorem foldl_exactAdd {l : List AzBigExpFloat} (h : AllFinite l) {a : AzBigExpFloat}
    (ha : a.isFinite = true) :
    (l.foldl exactAdd a).isFinite = true ∧ fval (l.foldl exactAdd a) = fval a + realSum l := by
  induction l generalizing a with
  | nil => exact ⟨ha, by simp⟩
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (isFinite_exactAdd ha hx)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, fval_exactAdd ha hx, realSum_cons, add_assoc]

/-- Rounding down to two bits keeps the sign. -/
theorem partialCompare_roundVal_floor_zero (r : ℝ) :
    partialCompare (roundVal 2 .Floor (some (r : EReal))).1 zero = some (compare r 0) := by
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

theorem realSum_append_list (l l' : List AzBigExpFloat) : realSum (l ++ l') = realSum l + realSum l' := by
  simp [realSum]

theorem realSum_neg_exactMul {t : AzBigExpFloat} (ht : t.isFinite = true) {l : List AzBigExpFloat}
    (h : AllFinite l) :
    AllFinite (l.map fun y => -exactMul t y) ∧
      realSum (l.map fun y => -exactMul t y) = -(fval t * realSum l) := by
  have key : ∀ y : AzBigExpFloat, y.isFinite = true →
      (-exactMul t y).toVal = some ((-(fval t * fval y) : ℝ) : EReal) := fun y hy => by
    rw [toVal_neg, toVal_exactMul, toVal_of_isFinite ht, toVal_of_isFinite hy, Option.bind_some,
      Option.bind_some, Spec.mul_coe_coe, Option.map_some, EReal.coe_neg]
  induction l with
  | nil => exact ⟨fun _ h => absurd h (by simp), by simp⟩
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact isFinite_of_toVal_coe (key x hx)
      · exact h1 y hy
    · rw [List.map_cons, realSum_cons, h2, fval_of_toVal_coe (key x hx), realSum_cons]
      ring

variable {xs ys : List AzBigExpFloat}

/-- The divisor stays positive when rounded down. -/
theorem roundVal_floor_pos (w : ℕ) [NeZero w] {r : ℝ} (hr : 0 < r) :
    ∃ v : ℝ, (roundVal w .Floor (some (r : EReal))).1.toVal = some (v : EReal) ∧ 0 < v ∧ v ≤ r := by
  obtain ⟨v, hv, h1, h2⟩ := roundVal_floor_isGreatest w r
  refine ⟨v, hv, ?_, h1⟩
  have h3 := Int.zpow_log_le_self (b := 2) (by norm_num) hr
  push_cast at h3
  have hm := mem_floatSet_mul_zpow w 1 (Int.log 2 r) (by rw [abs_one]; exact one_le_pow₀ (by norm_num))
  rw [Int.cast_one, one_mul] at hm
  exact lt_of_lt_of_le (zpow_pos (by norm_num) _) (h2 _ hm h3)

theorem divPrecRound_coe {x y : AzBigExpFloat} {a b : ℝ} (hx : x.toVal = some (a : EReal))
    (hy : y.toVal = some (b : EReal)) (hb : b ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    divPrecRound x y p mode = roundVal p mode (some ((a / b : ℝ) : EReal)) := by
  rw [divPrecRound_eq_liftVal₂, liftVal₂, hx, hy, Option.bind_some, Option.bind_some,
    Spec.div_coe_coe _ _ hb]

/-- **The bounds** enclose the quotient. -/
theorem sumQuotBounds_spec (hx : AllFinite xs) (hy : AllFinite ys) (h0 : 0 < realSum ys) (w : ℕ)
    [NeZero w] : ∃ l u : ℝ, (sumQuotBounds xs ys w).1.toVal = some (l : EReal) ∧
      (sumQuotBounds xs ys w).2.toVal = some (u : EReal) ∧
      l ≤ realSum xs / realSum ys ∧ realSum xs / realSum ys ≤ u := by
  set N := realSum xs with hN
  set D := realSum ys with hD
  obtain ⟨nl, hnl, hnl1, -⟩ := roundVal_floor_isGreatest w N
  obtain ⟨nh, hnh, hnh1, -, -⟩ := roundVal_ceiling_isLeast w N
  obtain ⟨dl, hdl, hdl0, hdl1⟩ := roundVal_floor_pos w h0
  obtain ⟨dh, hdh, hdh1, -, -⟩ := roundVal_ceiling_isLeast w D
  have hdh0 : 0 < dh := by linarith
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  unfold sumQuotBounds
  dsimp only
  rw [sumPrecRound_eq, sumPrecRound_eq, sumPrecRound_eq, sumPrecRound_eq, spec_sum_of_finite hx,
    spec_sum_of_finite hy, ← hN, ← hD]
  have hlo : ∃ l : ℝ, (divPrecRound (roundVal w .Floor (some (N : EReal))).1
      (if lt (roundVal w .Floor (some (N : EReal))).1 zero then
        (roundVal w .Floor (some (D : EReal))).1 else (roundVal w .Ceiling (some (D : EReal))).1)
      w .Floor).1.toVal = some (l : EReal) ∧ l ≤ N / D := by
    split_ifs with hs
    · have hs' := (lt_eq_true_iff hnl hz).mp hs
      rw [divPrecRound_coe hnl hdl hdl0.ne']
      obtain ⟨l, hl, hl1, -⟩ := roundVal_floor_isGreatest w (nl / dl)
      refine ⟨l, hl, hl1.trans ?_⟩
      rw [div_le_div_iff₀ hdl0 h0]
      nlinarith
    · have hs' : 0 ≤ nl := not_lt.mp fun h => hs ((lt_eq_true_iff hnl hz).mpr h)
      rw [divPrecRound_coe hnl hdh hdh0.ne']
      obtain ⟨l, hl, hl1, -⟩ := roundVal_floor_isGreatest w (nl / dh)
      refine ⟨l, hl, hl1.trans ?_⟩
      rw [div_le_div_iff₀ hdh0 h0]
      nlinarith
  have hhi : ∃ u : ℝ, (divPrecRound (roundVal w .Ceiling (some (N : EReal))).1
      (if lt (roundVal w .Ceiling (some (N : EReal))).1 zero then
        (roundVal w .Ceiling (some (D : EReal))).1 else (roundVal w .Floor (some (D : EReal))).1)
      w .Ceiling).1.toVal = some (u : EReal) ∧ N / D ≤ u := by
    split_ifs with hs
    · have hs' := (lt_eq_true_iff hnh hz).mp hs
      rw [divPrecRound_coe hnh hdh hdh0.ne']
      obtain ⟨u, hu, hu1, -, -⟩ := roundVal_ceiling_isLeast w (nh / dh)
      refine ⟨u, hu, le_trans ?_ hu1⟩
      rw [div_le_div_iff₀ h0 hdh0]
      nlinarith
    · have hs' : 0 ≤ nh := not_lt.mp fun h => hs ((lt_eq_true_iff hnh hz).mpr h)
      rw [divPrecRound_coe hnh hdl hdl0.ne']
      obtain ⟨u, hu, hu1, -, -⟩ := roundVal_ceiling_isLeast w (nh / dl)
      refine ⟨u, hu, le_trans ?_ hu1⟩
      rw [div_le_div_iff₀ h0 hdl0]
      nlinarith
  obtain ⟨l, hl, hl1⟩ := hlo
  obtain ⟨u, hu, hu1⟩ := hhi
  exact ⟨l, u, hl, hu, hl1, hu1⟩

/-- **The quotient of two sums is correctly rounded.** -/
theorem sumQuotPrecRound_eq (hx : AllFinite xs) (hy : AllFinite ys) (h0 : 0 < realSum ys) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : sumQuotPrecRound xs ys p mode
      = roundVal p mode (some ((realSum xs / realSum ys : ℝ) : EReal)) := by
  have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
  have : NeZero (p + 72) := ⟨by omega⟩
  obtain ⟨l, u, hl, hu, hlq, hqu⟩ := sumQuotBounds_spec hx hy h0 (p + 72)
  unfold sumQuotPrecRound
  dsimp only
  generalize sumQuotBounds xs ys (p + 72) = b at hl hu
  rw [setPrecRound_eq_roundVal hu (p + 1) .Floor, setPrecRound_eq_roundVal hl (p + 1) .Ceiling]
  obtain ⟨t, ht, htu, htmax⟩ := roundVal_floor_isGreatest (p + 1) u
  obtain ⟨s, hs, hls, -, hsmin⟩ := roundVal_ceiling_isLeast (p + 1) l
  set T := (roundVal (p + 1) .Floor (some (u : EReal))).1 with hT
  rw [partialCompare_eq, ht, hs]
  dsimp only
  set q := realSum xs / realSum ys with hq
  rcases lt_trichotomy t s with hts | hts | hts
  · rw [show compare (t : EReal) (s : EReal) = .lt from compare_lt_iff_lt.mpr (by exact_mod_cast hts)]
    dsimp only
    rw [setPrecRound_eq_roundVal hl]
    refine roundVal_congr_of_no_boundary p mode _ _ hlq ?_
    rintro c hc ⟨h1, h2⟩
    linarith [hsmin c hc h1, htmax c hc (h2.trans hqu)]
  · subst hts
    rw [show compare (t : EReal) (t : EReal) = .eq from compare_eq_iff_eq.mpr rfl]
    dsimp only
    have hTf := isFinite_of_toVal_coe ht
    obtain ⟨h1, h2⟩ := realSum_neg_exactMul hTf hy
    have hall : AllFinite (xs ++ ys.map fun y => -exactMul T y) := fun y hy' =>
      (List.mem_append.mp hy').elim (hx y) (h1 y)
    have hsum : realSum (xs ++ ys.map fun y => -exactMul T y) = (q - t) * realSum ys := by
      rw [realSum_append_list, h2, fval_of_toVal_coe ht, hq, sub_mul, div_mul_cancel₀ _ h0.ne',
        sub_eq_add_neg]
    rw [sumPrecRound_eq, spec_sum_of_finite hall, hsum, partialCompare_roundVal_floor_zero]
    rcases lt_trichotomy q t with hqt | hqt | hqt
    · rw [show compare ((q - t) * realSum ys) 0 = .lt from
        compare_lt_iff_lt.mpr (mul_neg_of_neg_of_pos (by linarith) h0)]
      dsimp only
      have hm : (exactAdd b.1 T >>> (1 : ℕ)).toVal = some (((l + t) / 2 : ℝ) : EReal) := by
        have hf := isFinite_of_toVal_coe hl
        rw [toVal_shiftRight_one (isFinite_exactAdd hf hTf), fval_exactAdd hf hTf,
          fval_of_toVal_coe hl, fval_of_toVal_coe ht]
      rw [setPrecRound_eq_roundVal hm]
      have key : ∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet (p + 1) → l ≤ c → c < t → False :=
        fun c hc h3 h4 => by linarith [hsmin c hc h3]
      rcases le_total ((l + t) / 2) q with h | h
      · exact roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])
      · exact (roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])).symm
    · rw [show compare ((q - t) * realSum ys) 0 = .eq from
        compare_eq_iff_eq.mpr (by rw [hqt, sub_self, zero_mul])]
      dsimp only
      rw [setPrecRound_eq_roundVal ht, hqt]
    · rw [show compare ((q - t) * realSum ys) 0 = .gt from
        compare_gt_iff_gt.mpr (mul_pos (by linarith) h0)]
      dsimp only
      have hm : (exactAdd T b.2 >>> (1 : ℕ)).toVal = some (((t + u) / 2 : ℝ) : EReal) := by
        have hf := isFinite_of_toVal_coe hu
        rw [toVal_shiftRight_one (isFinite_exactAdd hTf hf), fval_exactAdd hTf hf,
          fval_of_toVal_coe hu, fval_of_toVal_coe ht]
      rw [setPrecRound_eq_roundVal hm]
      have key : ∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet (p + 1) → t < c → c ≤ u → False :=
        fun c hc h3 h4 => by linarith [htmax c hc h4]
      rcases le_total ((t + u) / 2) q with h | h
      · exact roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])
      · exact (roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])).symm
  · rw [show compare (t : EReal) (s : EReal) = .gt from compare_gt_iff_gt.mpr (by exact_mod_cast hts)]
    dsimp only
    have hz0 : fval zero = 0 := rfl
    obtain ⟨a1, a2⟩ := foldl_exactAdd hx (a := zero) rfl
    obtain ⟨b1, b2⟩ := foldl_exactAdd hy (a := zero) rfl
    rw [hz0, zero_add] at a2 b2
    have e1 := toVal_of_isFinite a1
    have e2 := toVal_of_isFinite b1
    rw [a2] at e1
    rw [b2] at e2
    exact divPrecRound_coe e1 e2 h0.ne' p mode

end Azurite.AzBigExpFloat
