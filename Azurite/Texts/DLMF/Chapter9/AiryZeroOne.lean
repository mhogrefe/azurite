/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.SeriesValues
import all Azurite.Texts.DLMF.Chapter9.SeriesValues
public import Azurite.Texts.DLMF.Chapter9.Section9Real

@[expose] public section

/-!
# The first negative zero of `Ai` to ten decimals

`a₁ ∈ (−2.3381074105, −2.3381074104)` (`airyZeroA_one_mem`): signs of `Ai` at rational points from certified enclosures (`aiQ`), and two zeros of `Ai` in `[−5/2, 0]` are more than `0.6` apart
(`airy_zeros_apart`).
-/

open Set

namespace Azurite.DLMF

/-- Two zeros of `Ai` in `[−5/2, 0]` have distance more than `3/5`. -/
theorem airy_zeros_apart {u v : ℝ} (hu : -5 / 2 ≤ u) (huv : u < v) (hv : v ≤ 0) (h0 : Airy.Ai u = 0) (h1 : Airy.Ai v = 0) : 3 / 5 < v - u := by
  by_contra hlt
  have hlt' := not_lt.1 hlt
  have hc : ContinuousOn Airy.Ai (Icc u v) := fun x _ => (Airy.hasDerivAt_Ai x).continuousAt.continuousWithinAt
  -- a maximum of `|Ai|`
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv.le) hc.abs
  have hB (x : ℝ) (hx : x ∈ Icc u v) : |Airy.Ai x| ≤ |Airy.Ai m| := hmax hx
  obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero huv hc (h0.trans h1.symm) fun x _ => Airy.hasDerivAt_Ai x
  have hξ' : ξ ∈ Icc u v := Ioo_subset_Icc_self hξ
  -- `|Ai′| ≤ (5/2)(3/5)|Ai(m)|`
  have hD (x : ℝ) (hx : x ∈ Icc u v) : |Airy.AiD x| ≤ 3 / 2 * |Airy.Ai m| := by
    have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Airy.AiD) (f' := fun x => x * Airy.Ai x) (s := Icc u v) (C := 5 / 2 * |Airy.Ai m|) (x := ξ) (y := x)
      (fun y _ => (Airy.hasDerivAt_AiD y).hasDerivWithinAt) (fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (hB y hy) (abs_nonneg _) (by norm_num)) (convex_Icc u v) hξ' hx
    rw [hξ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 : |x - ξ| ≤ 3 / 5 := abs_le.2 ⟨by linarith [hx.1, hξ.2], by linarith [hx.2, hξ.1]⟩
    refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))
  have h4 {x y : ℝ} := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := x) (y := y) (f := Airy.Ai) (f' := Airy.AiD) (s := Icc u v) (C := 3 / 2 * |Airy.Ai m|)
    (fun y _ => (Airy.hasDerivAt_Ai y).hasDerivWithinAt) (fun y hy => hD y hy) (convex_Icc u v)
  -- the nearer endpoint is at distance `≤ 3/10`... either endpoint at distance `≤ 3/5` suffices since `9/10 < 1`
  have h5 := h4 (left_mem_Icc.2 huv.le) hm
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h5
  have h6 : |m - u| ≤ 3 / 5 := abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h7 : |Airy.Ai m| = 0 := by
    have := h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 3 / 2 * |Airy.Ai m|))
    linarith [abs_nonneg (Airy.Ai m)]
  -- then `Ai = 0` on `[u, v]`, impossible
  have h8 : Airy.Ai ξ = 0 := abs_eq_zero.1 (le_antisymm ((hB ξ hξ').trans h7.le) (abs_nonneg _))
  have := Airy.wronskian_Ai_Bi ξ
  rw [h8, hξ0] at this
  have : (0 : ℝ) < 1 / Real.pi := by positivity
  linarith

theorem aiQ_check : (tailOK (-23381074105) (10 ^ 10) 12 = true ∧ qin (aiQ (-23381074105) (10 ^ 10) 12) (-1) 0 = true) ∧ (tailOK (-23381074104) (10 ^ 10) 12 = true ∧ qin (aiQ (-23381074104) (10 ^ 10) 12) 0 1 = true) ∧
    (tailOK (-6) 10 8 = true ∧ qin (aiQ (-6) 10 8) 0 1 = true) ∧ (tailOK (-12) 10 8 = true ∧ qin (aiQ (-12) 10 8) 0 1 = true) ∧ (tailOK (-18) 10 8 = true ∧ qin (aiQ (-18) 10 8) 0 1 = true) := by
  decide +kernel

/-- `a₁ = −2.33810 74104…`. -/
theorem airyZeroA_one_mem : airyZeroA 1 ∈ Ioo (-2.3381074105 : ℝ) (-2.3381074104) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, e1, e2⟩ := aiQ_check
  have hA := QI.of_qin (mem_aiQ (by norm_num) a1) a2
  have hB := QI.of_qin (mem_aiQ (by norm_num) b1) b2
  have hC := QI.of_qin (mem_aiQ (by norm_num) c1) c2
  have hD := QI.of_qin (mem_aiQ (by norm_num) d1) d2
  have hE := QI.of_qin (mem_aiQ (by norm_num) e1) e2
  have hA' : Airy.Ai (-23381074105 / 10000000000) < 0 := by have := hA.2; norm_num at this ⊢; exact this
  have hB' : 0 < Airy.Ai (-23381074104 / 10000000000) := by have := hB.1; norm_num at this ⊢; exact this
  have hC' : 0 < Airy.Ai (-(3 / 5)) := by have := hC.1; norm_num at this ⊢; exact this
  have hD' : 0 < Airy.Ai (-(6 / 5)) := by have := hD.1; norm_num at this ⊢; exact this
  have hE' : 0 < Airy.Ai (-(9 / 5)) := by have := hE.1; norm_num at this ⊢; exact this
  have hcont : Continuous Airy.Ai := continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Ai x).continuousAt
  have hz1 : Airy.Ai (airyZeroA 1) = 0 := (airyAi_eq_zero_iff _).2 ⟨1, le_rfl, rfl⟩
  have hneg := (airyZeroA_spec (k := 1) le_rfl).1
  have hge {x : ℝ} (hx : Airy.Ai x = 0) : x ≤ airyZeroA 1 := by
    obtain ⟨k, hk, rfl⟩ := (airyAi_eq_zero_iff x).1 hx
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (airyZeroA_lt_succ hk).le.trans (ih ((airyAi_eq_zero_iff _).2 ⟨k, hk, rfl⟩))
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (a := (-23381074105 / 10000000000 : ℝ)) (b := -23381074104 / 10000000000) (by norm_num) hcont.continuousOn (show (0 : ℝ) ∈ _ from ⟨hA', hB'⟩)
  -- a zero in a cell `(p, q)` of length `≤ 3/5` with `Ai(p) > 0`, `Ai > 0` right of it, gives a second zero in the cell
  have cell {p q : ℝ} (hp : -5 / 2 ≤ p) (hq : q ≤ 0) (hpq : q - p ≤ 3 / 5) (hp0 : 0 < Airy.Ai p) (h1 : p < airyZeroA 1) (h2 : airyZeroA 1 < q) : False := by
    -- `Ai < 0` somewhere left of `a₁` in the cell, or `a₁` would be a minimum
    have hd : Airy.AiD (airyZeroA 1) ≠ 0 := fun h => by
      have := Airy.wronskian_Ai_Bi (airyZeroA 1)
      rw [hz1, h] at this
      have : (0 : ℝ) < 1 / Real.pi := by positivity
      linarith
    have noz (x : ℝ) (hx1 : p ≤ x) (hx2 : x < airyZeroA 1) : Airy.Ai x ≠ 0 := fun h => by
      have := airy_zeros_apart (by linarith) hx2 (by linarith) h hz1; linarith
    have hpos (x : ℝ) (hx1 : p ≤ x) (hx2 : x < airyZeroA 1) : 0 < Airy.Ai x := by
      by_contra h
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx1 hcont.continuousOn ⟨not_lt.1 h, hp0.le⟩
      exact noz y hy.1 (hy.2.trans_lt hx2) hy0
    have hpos' (x : ℝ) (hx1 : airyZeroA 1 < x) (hx2 : x ≤ 0) : 0 < Airy.Ai x := by
      by_contra h
      have h00 : 0 < Airy.Ai 0 := by
        have := (airyAi_pos_of_nonneg le_rfl : 0 < Airy.Ai 0)
        exact this
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx2 hcont.continuousOn ⟨not_lt.1 h, h00.le⟩
      linarith [hge hy0, hy.1]
    have hmin : IsLocalMin Airy.Ai (airyZeroA 1) := by
      filter_upwards [Ioo_mem_nhds h1 h2] with x hx
      rw [hz1]
      rcases lt_trichotomy x (airyZeroA 1) with h | h | h
      · exact (hpos x hx.1.le h).le
      · rw [h, hz1]
      · exact (hpos' x h (by linarith [hx.2])).le
    exact hd (hmin.hasDerivAt_eq_zero (Airy.hasDerivAt_Ai _))
  have hle : airyZeroA 1 < -23381074104 / 10000000000 := by
    by_contra h
    have h' := not_lt.1 h
    have ne {p : ℝ} (hp : 0 < Airy.Ai p) : airyZeroA 1 ≠ p := fun h => by rw [← h, hz1] at hp; exact lt_irrefl _ hp
    rcases lt_or_ge (airyZeroA 1) (-(9 / 5)) with g1 | g1
    · exact cell (by norm_num) (by norm_num) (by norm_num) hB' (lt_of_le_of_ne h' (ne hB').symm) g1
    rcases lt_or_ge (airyZeroA 1) (-(6 / 5)) with g2 | g2
    · exact cell (by norm_num) (by norm_num) (by norm_num) hE' (lt_of_le_of_ne g1 (ne hE').symm) g2
    rcases lt_or_ge (airyZeroA 1) (-(3 / 5)) with g3 | g3
    · exact cell (by norm_num) (by norm_num) (by norm_num) hD' (lt_of_le_of_ne g2 (ne hD').symm) g3
    · exact cell (by norm_num) le_rfl (by norm_num) hC' (lt_of_le_of_ne g3 (ne hC').symm) hneg
  have := hge hz0
  constructor <;> norm_num <;> linarith [hz.1]

end Azurite.DLMF
