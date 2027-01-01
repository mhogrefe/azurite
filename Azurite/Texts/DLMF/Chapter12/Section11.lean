/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section3

@[expose] public section

/-!
# DLMF §12.11(i): distribution of the real zeros of `U(a, x)`, `V(a, x)`

For `a < ½` write `U = F cos θ` (12.2.22), `θ(a, 0) = π(½a + ¼)`, `θ` strictly increasing in `x`. For `x ≥ 2√(−a)` there are no zeros (`pcfUr_pos_of_ge`), and
`θ(a, x) ∈ (−½π, ½π)` there (`pcfTheta_mem`): this holds for `a = −½`, and `θ(a, X)` is continuous in `a` (`continuousOn_pcfTheta_param`), while `cos θ(a, X) > 0`.
So the positive zeros are the points where `θ = ½π − jπ`, `j ≥ 1`, and there are `n` of them for `−2n − 3/2 ≤ a < −2n + ½` (`dlmf_12_11_i_count`).
-/

open Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### No zeros for `x²/4 + a ≥ 0`, `x > 0` -/

/-- `U(a, x) > 0` for `x > 0`, `x²/4 + a ≥ 0`. -/
theorem pcfUr_pos_of_ge {a x : ℝ} (hx : 0 < x) (h : 0 ≤ 1 / 4 * x ^ 2 + a) : 0 < pcfUr a x ∧ pcfUDr a x < 0 := by
  obtain ⟨X, hX0, hX⟩ := pcfUr_eventually a
  -- `U·U′` is nondecreasing on `[x, ∞)` and negative far out
  have hm : MonotoneOn (fun y => pcfUr a y * pcfUDr a y) (Ici x) := by
    have hd (y : ℝ) := (hasDerivAt_pcf_real a y).1.1.mul (hasDerivAt_pcf_real a y).1.2
    refine monotoneOn_of_deriv_nonneg (convex_Ici x) (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy' : x < y := hy
    have : deriv (fun y => pcfUr a y * pcfUDr a y) y = _ := (hd y).deriv
    rw [this]
    have hq : 0 ≤ 1 / 4 * y ^ 2 + a := by nlinarith
    nlinarith [sq_nonneg (pcfUDr a y), mul_nonneg hq (sq_nonneg (pcfUr a y))]
  have hneg (y : ℝ) (hy : x ≤ y) : pcfUr a y * pcfUDr a y < 0 := by
    set z := max (X + 1) y
    obtain ⟨-, h1, h2⟩ := hX z (by linarith [le_max_left (X + 1) y])
    exact (hm hy (hy.trans (le_max_right _ _)) (le_max_right _ _)).trans_lt (mul_neg_of_pos_of_neg h1 h2)
  have hc : ContinuousOn (pcfUr a) (Ici x) := fun y _ => (hasDerivAt_pcf_real a y).1.1.continuousAt.continuousWithinAt
  have hpos : 0 < pcfUr a x := by
    by_contra h0
    set z := max (X + 1) x
    have h1 := (hX z (by linarith [le_max_left (X + 1) x])).2.1
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (le_max_right (X + 1) x) (hc.mono Icc_subset_Ici_self) ⟨not_lt.1 h0, h1.le⟩
    have := hneg y hy.1
    rw [hy0, zero_mul] at this; exact lt_irrefl _ this
  exact ⟨hpos, (pos_iff_neg_of_mul_neg (hneg x le_rfl)).1 hpos⟩

/-! ### Joint continuity in `a`, `x` -/

theorem continuous_kummerM_joint {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) : Continuous fun p : ℂ × ℂ => kummerM p.1 b p.2 := by
  have key (r : ℝ) (hr : 0 < r) : ContinuousOn (fun p : ℂ × ℂ => ∑' s, kmC p.1 b s * p.2 ^ s) (Metric.ball 0 r) := by
    refine continuousOn_tsum (u := fun s => ‖kmC r b s‖ * ‖(r : ℂ)‖ ^ s) (fun s => ?_) (kmC_entire r hb ‖(r : ℂ)‖ (norm_nonneg _)) fun s p hp => ?_
    · unfold kmC
      have h1 : Continuous fun p : ℂ × ℂ => (ascPochhammer ℂ s).eval p.1 := (ascPochhammer ℂ s).continuous.comp continuous_fst
      fun_prop
    · have hp' : ‖p‖ < r := mem_ball_zero_iff.1 hp
      have h1 : ‖p.1‖ < r := (norm_fst_le p).trans_lt hp'
      have h2 : ‖p.2‖ ≤ ‖(r : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; exact (norm_snd_le p).trans hp'.le
      rw [norm_mul, norm_pow]
      exact mul_le_mul (norm_kmC_le p.1 b h1.le s) (pow_le_pow_left₀ (norm_nonneg _) h2 s) (by positivity) (by positivity)
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h := (key (‖p‖ + 1) (by positivity)).continuousAt (Metric.isOpen_ball.mem_nhds (by simp : p ∈ Metric.ball 0 (‖p‖ + 1)))
  simpa only [kummerM_eq_pseries, pseries] using h

theorem continuous_pcf_joint : Continuous (fun p : ℝ × ℝ => pcfUr p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => pcfVr p.1 p.2) := by
  have h1 : Continuous fun p : ℝ × ℝ => pcu1 p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => kummerM ((p.1 : ℂ) / 2 + 1 / 4) (1 / 2) (1 / 2 * (p.2 : ℂ) ^ 2) :=
      (continuous_kummerM_joint half_ne_neg_nat).comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ) / 2 + 1 / 4, 1 / 2 * (p.2 : ℂ) ^ 2)) (by fun_prop)
    unfold pcu1; fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => pcu2 p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => kummerM ((p.1 : ℂ) / 2 + 3 / 4) (3 / 2) (1 / 2 * (p.2 : ℂ) ^ 2) :=
      (continuous_kummerM_joint three_half_ne_neg_nat).comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ) / 2 + 3 / 4, 1 / 2 * (p.2 : ℂ) ^ 2)) (by fun_prop)
    unfold pcu2; fun_prop
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := differentiable_pcf_values
  have e {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Continuous fun p : ℝ × ℝ => f p.1 := hf.continuous.comp (Complex.continuous_ofReal.comp continuous_fst)
  exact ⟨Complex.continuous_re.comp (((e c1).mul h1).add ((e c2).mul h2)), Complex.continuous_re.comp (((e c3).mul h1).add ((e c4).mul h2))⟩

theorem continuousOn_pcfTheta_param (X : ℝ) : ContinuousOn (fun a => pcfTheta a X) (Iio (1 / 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨cU, cV⟩ := continuous_pcf_joint
  have hG : Continuous fun a : Iio (1 / 2 : ℝ) => Real.Gamma (1 / 2 - a) := continuous_iff_continuousAt.2 fun a =>
    ContinuousAt.comp (g := Real.Gamma) (f := fun a : Iio (1 / 2 : ℝ) => 1 / 2 - (a : ℝ)) (Real.differentiableAt_Gamma fun m => lt_half_ne a.2 m).continuousAt (by fun_prop)
  have c : Continuous fun p : Iio (1 / 2 : ℝ) × ℝ => √(2 / π) * Real.Gamma (1 / 2 - p.1) / pcfF p.1 p.2 ^ 2 := by
    have hG' : Continuous fun p : Iio (1 / 2 : ℝ) × ℝ => Real.Gamma (1 / 2 - p.1) := hG.comp continuous_fst
    have hU : Continuous fun p : Iio (1 / 2 : ℝ) × ℝ => pcfUr p.1 p.2 := cU.comp (f := fun p : Iio (1 / 2 : ℝ) × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop)
    have hV : Continuous fun p : Iio (1 / 2 : ℝ) × ℝ => pcfVr p.1 p.2 := cV.comp (f := fun p : Iio (1 / 2 : ℝ) × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop)
    have hF : Continuous fun p : Iio (1 / 2 : ℝ) × ℝ => pcfF p.1 p.2 := by unfold pcfF pcfUbar; fun_prop
    exact Continuous.div (by fun_prop) (by fun_prop) fun p => (pow_pos (pcfF_pos (lt_half_ne p.1.2) p.2).1 2).ne'
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun (a : Iio (1 / 2 : ℝ)) (t : ℝ) => √(2 / π) * Real.Gamma (1 / 2 - a) / pcfF a t ^ 2) c 0 X
  have h2 : Continuous fun a : Iio (1 / 2 : ℝ) => π * ((a : ℝ) / 2 + 1 / 4) := by fun_prop
  exact h2.add h

theorem pcfUr_eq_cos {b : ℝ} (hb : b < 1 / 2) (x : ℝ) : pcfUr b x = pcfF b x * Real.cos (pcfTheta b x) := by
  have h := congrArg Complex.re (dlmf_12_2_22 hb x)
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  simpa using h

/-- `θ(a, X) ∈ (−½π, ½π)` for `X > 0`, `X²/4 + a ≥ 0`. -/
theorem pcfTheta_mem {a X : ℝ} (ha : a < 1 / 2) (hX : 0 < X) (h : 0 ≤ 1 / 4 * X ^ 2 + a) : pcfTheta a X ∈ Ioo (-(π / 2)) (π / 2) := by
  have hπ := Real.pi_pos
  have hre {b x : ℝ} (hb : b < 1 / 2) := pcfUr_eq_cos hb x
  have hcos {b : ℝ} (hb : b ∈ Ico (min a (-1 / 2)) (1 / 2)) (hx : 0 ≤ 1 / 4 * X ^ 2 + b ∨ -1 / 2 ≤ b) : Real.cos (pcfTheta b X) ≠ 0 := fun h0 => by
    have h1 := hre (x := X) hb.2
    rw [h0, mul_zero] at h1
    rcases hx with hx | hx
    · exact (pcfUr_pos_of_ge hX hx).1.ne' h1
    · rcases hx.eq_or_lt with rfl | hx
      · have : pcfUr (-1 / 2) X = Real.exp (-(1 / 4 * X ^ 2)) := by
          have h2 := pcfU_neg_half X
          rw [pcfUr, show ((-1 / 2 : ℝ) : ℂ) = -(1 / 2) by push_cast; ring, h2, show -(1 / 4 * (X : ℂ) ^ 2) = ((-(1 / 4 * X ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
        rw [this] at h1; exact (Real.exp_pos _).ne' h1
      · exact (pcfUr_pos hx X).ne' h1
  -- the base point
  have hbase : pcfTheta (-1 / 2) X ∈ Ioo (-(π / 2)) (π / 2) := by
    have h0 : pcfTheta (-1 / 2) 0 = 0 := by rw [pcfTheta, intervalIntegral.integral_same]; ring
    have hm := pcfTheta_strictMono (show (-1 / 2 : ℝ) < 1 / 2 by norm_num)
    refine ⟨by have := hm hX; rw [h0] at this; linarith, ?_⟩
    by_contra h1
    have hc : ContinuousOn (pcfTheta (-1 / 2)) (Icc 0 X) := fun y _ => (hasDerivAt_pcf_phases (by norm_num) y).1.continuousAt.continuousWithinAt
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hX.le hc ⟨by rw [h0]; positivity, not_lt.1 h1⟩
    have h2 := hre (b := -1 / 2) (x := y) (by norm_num)
    have : pcfUr (-1 / 2) y = Real.exp (-(1 / 4 * y ^ 2)) := by
      have h2 := pcfU_neg_half y
      rw [pcfUr, show ((-1 / 2 : ℝ) : ℂ) = -(1 / 2) by push_cast; ring, h2, show -(1 / 4 * (y : ℂ) ^ 2) = ((-(1 / 4 * y ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
    rw [this, hy0, Real.cos_pi_div_two, mul_zero] at h2; exact (Real.exp_pos _).ne' h2
  -- connect `a` with `−½`
  have hsub : uIcc a (-1 / 2) ⊆ Iio (1 / 2) := fun b hb => (hb.2.trans_lt (max_lt ha (by norm_num)) : b < 1 / 2)
  have hcont := (continuousOn_pcfTheta_param X).mono hsub
  have hne (b : ℝ) (hb : b ∈ uIcc a (-1 / 2)) : Real.cos (pcfTheta b X) ≠ 0 := by
    refine hcos ⟨hb.1, hsub hb⟩ ?_
    rcases le_total a (-1 / 2) with h1 | h1
    · left; have := hb.1; rw [min_eq_left h1] at this; linarith
    · right; have := hb.1; rw [min_eq_right h1] at this; exact this
  have himg := intermediate_value_uIcc hcont
  constructor
  · by_contra h1
    obtain ⟨b, hb, hb0⟩ := himg (show -(π / 2) ∈ uIcc _ _ from ⟨(min_le_left _ _).trans (not_lt.1 h1), hbase.1.le.trans (le_max_right _ _)⟩)
    exact hne b hb (by simp only at hb0; rw [hb0, Real.cos_neg, Real.cos_pi_div_two])
  · by_contra h1
    obtain ⟨b, hb, hb0⟩ := himg (show π / 2 ∈ uIcc _ _ from ⟨(min_le_right _ _).trans hbase.2.le, (not_lt.1 h1).trans (le_max_left _ _)⟩)
    exact hne b hb (by simp only at hb0; rw [hb0, Real.cos_pi_div_two])

/-! ### The counts -/

/-- The zero with `θ(a, x) = ½π − jπ`. -/
theorem exists_pcf_zero {a : ℝ} (ha : a < 1 / 2) {j : ℕ} (hj : 1 ≤ j) (h : (j : ℝ) < 1 / 4 - a / 2) : ∃ x, 0 < x ∧ pcfTheta a x = π / 2 - j * π := by
  have hπ := Real.pi_pos
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hX : 0 < 2 * (1 + |a|) := by positivity
  obtain ⟨h1, h2⟩ := pcfTheta_mem ha hX (by have := neg_abs_le a; nlinarith [abs_nonneg a])
  have h0 : pcfTheta a 0 = π * (a / 2 + 1 / 4) := by rw [pcfTheta, intervalIntegral.integral_same, add_zero]
  have hlt : pcfTheta a 0 < π / 2 - j * π := by rw [h0]; nlinarith
  have hc : ContinuousOn (pcfTheta a) (Icc 0 (2 * (1 + |a|))) := fun y _ => (hasDerivAt_pcf_phases ha y).1.continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hX.le hc ⟨hlt.le, by nlinarith⟩
  refine ⟨x, lt_of_le_of_ne hx.1 fun h3 => ?_, hx0⟩
  rw [← h3] at hx0; linarith

theorem pcfUr_eq_zero_iff {a x : ℝ} (ha : a < 1 / 2) (hx : 0 < x) : pcfUr a x = 0 ↔ ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) < 1 / 4 - a / 2 ∧ pcfTheta a x = π / 2 - j * π := by
  have hπ := Real.pi_pos
  have hre := pcfUr_eq_cos ha x
  have hm := pcfTheta_strictMono ha
  constructor
  · intro h
    rw [hre, mul_eq_zero, or_iff_right (pcfF_pos (lt_half_ne ha) x).1.ne', Real.cos_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hX : 0 < x + 2 * (1 + |a|) := by positivity
    obtain ⟨-, h2⟩ := pcfTheta_mem ha hX (by have := neg_abs_le a; nlinarith [abs_nonneg a, mul_nonneg hx.le (abs_nonneg a)])
    have h3 : pcfTheta a x < π / 2 := (hm (show x < x + 2 * (1 + |a|) by have := abs_nonneg a; linarith)).trans h2
    rw [hk] at h3
    have hk0 : (k : ℝ) < 0 := by nlinarith
    have hk1 : k < 0 := by exact_mod_cast hk0
    have h4 : pcfTheta a 0 < pcfTheta a x := hm hx
    rw [pcfTheta, intervalIntegral.integral_same, add_zero, hk] at h4
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -j := ⟨k.natAbs, by omega⟩
    push_cast at h4 hk
    refine ⟨j, by omega, ?_, by rw [hk]; ring⟩
    by_contra h5
    nlinarith [not_lt.1 h5]
  · rintro ⟨j, -, -, h⟩
    rw [hre, h, Real.cos_sub_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]

/-- **DLMF §12.11(i)**: `U(a, x)` has exactly `n` positive zeros for `−2n − 3/2 ≤ a < −2n + ½`, `n = 0, 1, 2, …`. -/
theorem dlmf_12_11_i_count {a : ℝ} {n : ℕ} (h1 : -2 * n - 3 / 2 ≤ a) (h2 : a < -2 * n + 1 / 2) : {x : ℝ | 0 < x ∧ pcfUr a x = 0}.ncard = n ∧ {x : ℝ | 0 < x ∧ pcfUr a x = 0}.Finite := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have ha : a < 1 / 2 := by linarith
  have hj {j : ℕ} : (j : ℝ) < 1 / 4 - a / 2 ↔ j ≤ n := by
    constructor
    · intro h
      have : (j : ℝ) < n + 1 := by linarith
      have : j < n + 1 := by exact_mod_cast this
      omega
    · intro h
      have : (j : ℝ) ≤ n := by exact_mod_cast h
      linarith
  have hex (j : ℕ) (h : j ∈ Finset.Icc 1 n) : ∃ x, 0 < x ∧ pcfTheta a x = π / 2 - j * π := exists_pcf_zero ha (Finset.mem_Icc.1 h).1 (hj.2 (Finset.mem_Icc.1 h).2)
  choose! f hf0 hf using hex
  have hset : {x : ℝ | 0 < x ∧ pcfUr a x = 0} = (Finset.Icc 1 n).image f := by
    ext x
    simp only [mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨j, j1, j2, h3⟩ := (pcfUr_eq_zero_iff ha hx).1 h
      have hm : j ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨j1, hj.1 j2⟩
      exact ⟨j, hm, (pcfTheta_strictMono ha).injective ((hf j hm).trans h3.symm)⟩
    · rintro ⟨j, hm, rfl⟩
      exact ⟨hf0 j hm, (pcfUr_eq_zero_iff ha (hf0 j hm)).2 ⟨j, (Finset.mem_Icc.1 hm).1, hj.2 (Finset.mem_Icc.1 hm).2, hf j hm⟩⟩
  rw [hset]
  refine ⟨?_, Finset.finite_toSet _⟩
  rw [ncard_coe_finset, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro i hi j hj' hij
  have h3 := (hf i hi).symm.trans ((congrArg (pcfTheta a) hij).trans (hf j hj'))
  have h4 : (i : ℝ) = j := by have := Real.pi_pos; nlinarith
  exact_mod_cast h4

/-- **DLMF §12.11(i)**: for `a ≥ −½`, `U(a, x)` has no real zeros. -/
theorem dlmf_12_11_i_ge {a : ℝ} (ha : -1 / 2 ≤ a) (x : ℝ) : 0 < pcfUr a x := by
  rcases ha.eq_or_lt with rfl | ha
  · have h2 := pcfU_neg_half x
    rw [pcfUr, show ((-1 / 2 : ℝ) : ℂ) = -(1 / 2) by push_cast; ring, h2, show -(1 / 4 * (x : ℂ) ^ 2) = ((-(1 / 4 * x ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
    exact Real.exp_pos _
  · exact pcfUr_pos ha x

/-- **DLMF §12.11(i)**: for `−3/2 < a < −½` (also for `a = −3/2`), `U(a, x)` has no positive zeros. -/
theorem dlmf_12_11_i_none {a : ℝ} (h1 : -3 / 2 ≤ a) (h2 : a < -1 / 2) {x : ℝ} (hx : 0 < x) : pcfUr a x ≠ 0 := fun h => by
  obtain ⟨j, j1, j2, -⟩ := (pcfUr_eq_zero_iff (by linarith) hx).1 h
  have : (1 : ℝ) ≤ j := by exact_mod_cast j1
  linarith

/-- **DLMF §12.11(i)**: for `a = −n − ½` the zeros of `U(a, x)` are `n` in number, and they lie in `[−2√(−a), 2√(−a)]` (indeed in the open interval). -/
theorem dlmf_12_11_i_hermite (n : ℕ) : {x : ℝ | pcfUr (-n - 1 / 2) x = 0}.ncard = n ∧ {x : ℝ | pcfUr (-n - 1 / 2) x = 0}.Finite ∧
    ∀ x : ℝ, pcfUr (-n - 1 / 2) x = 0 → x ∈ Ioo (-(2 * √(n + 1 / 2))) (2 * √(n + 1 / 2)) := by
  set a : ℝ := -n - 1 / 2 with ha
  have hrefl (x : ℝ) : pcfUr a (-x) = (-1) ^ n * pcfUr a x := by
    have h := dlmf_12_2_13 n (x : ℂ)
    have e : ((a : ℝ) : ℂ) = -n - 1 / 2 := by rw [ha]; push_cast; ring
    rw [← e, ← Complex.ofReal_neg, (pcf_ofReal a (-x)).1, (pcf_ofReal a x).1] at h
    exact_mod_cast h
  have hz (x : ℝ) : pcfUr a (-x) = 0 ↔ pcfUr a x = 0 := by rw [hrefl]; simp
  have hs : 0 < √((n : ℝ) + 1 / 2) := Real.sqrt_pos.2 (by positivity)
  have hbound (x : ℝ) (hx : 0 ≤ x) (h : pcfUr a x = 0) : x < 2 * √(n + 1 / 2) := by
    by_contra h0
    have h1 := not_lt.1 h0
    have h2 : 0 < x := by linarith
    refine (pcfUr_pos_of_ge h2 ?_).1.ne' h
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
    rw [ha]; linarith
  set P := {x : ℝ | 0 < x ∧ pcfUr a x = 0} with hP
  have hN : (fun x : ℝ => -x) '' P = {x : ℝ | x < 0 ∧ pcfUr a x = 0} := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨by linarith [hy.1], (hz y).2 hy.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, (hz x).2 h2⟩, neg_neg x⟩
  have hNc : {x : ℝ | x < 0 ∧ pcfUr a x = 0}.ncard = P.ncard := by rw [← hN]; exact ncard_image_of_injective _ neg_injective
  have hbd : ∀ x : ℝ, pcfUr a x = 0 → x ∈ Ioo (-(2 * √((n : ℝ) + 1 / 2))) (2 * √(n + 1 / 2)) := fun x h => by
    rcases le_total 0 x with h0 | h0
    · exact ⟨by linarith, hbound x h0 h⟩
    · exact ⟨by linarith [hbound (-x) (by linarith) ((hz x).2 h)], by linarith⟩
  have hdisj : Disjoint {x : ℝ | x < 0 ∧ pcfUr a x = 0} P := disjoint_left.2 fun x h1 h2 => lt_asymm h1.1 h2.1
  -- the value at `0`
  have h0 := (pcf_zero_real a).1
  have hUnion : {x : ℝ | pcfUr a x = 0} = ({x : ℝ | x < 0 ∧ pcfUr a x = 0} ∪ P) ∪ {x | x = 0 ∧ pcfUr a 0 = 0} := by
    ext x; simp only [mem_ofPred_eq, mem_union, hP]
    constructor
    · intro h; rcases lt_trichotomy x 0 with h1 | rfl | h1
      · exact Or.inl (Or.inl ⟨h1, h⟩)
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl (Or.inr ⟨h1, h⟩)
    · rintro ((h | h) | ⟨rfl, h⟩)
      exacts [h.2, h.2, h]
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · obtain ⟨c1, c2⟩ := dlmf_12_11_i_count (a := a) (n := k) (by rw [ha, hk]; push_cast; linarith) (by rw [ha, hk]; push_cast; linarith)
    have hne : pcfUr a 0 ≠ 0 := by
      rw [h0]
      refine div_ne_zero (Real.sqrt_pos.2 Real.pi_pos).ne' (mul_ne_zero (by positivity) (Real.Gamma_ne_zero fun m h => ?_))
      rw [ha, hk] at h; push_cast at h
      have : (2 * m + 1 : ℝ) = 2 * k := by linarith
      have : 2 * m + 1 = 2 * k := by exact_mod_cast this
      omega
    have he : {x : ℝ | x = 0 ∧ pcfUr a 0 = 0} = ∅ := by ext x; simp [hne]
    have hf : {x : ℝ | x < 0 ∧ pcfUr a x = 0}.Finite := by rw [← hN]; exact c2.image _
    rw [he, union_empty] at hUnion
    refine ⟨?_, ?_, hbd⟩
    · rw [hUnion, ncard_union_eq hdisj hf c2, hNc, c1]; omega
    · rw [hUnion]; exact hf.union c2
  · obtain ⟨c1, c2⟩ := dlmf_12_11_i_count (a := a) (n := k) (by rw [ha, hk]; push_cast; linarith) (by rw [ha, hk]; push_cast; linarith)
    have hze : pcfUr a 0 = 0 := by
      have := hrefl 0
      rw [neg_zero, hk, pow_succ, pow_mul] at this; norm_num at this; linarith
    have he : {x : ℝ | x = 0 ∧ pcfUr a 0 = 0} = {0} := by ext x; simp [hze]
    have hf : {x : ℝ | x < 0 ∧ pcfUr a x = 0}.Finite := by rw [← hN]; exact c2.image _
    rw [he] at hUnion
    refine ⟨?_, ?_, hbd⟩
    · rw [hUnion, ncard_union_eq (disjoint_singleton_right.2 (by rintro (h | h); exacts [lt_irrefl _ h.1, lt_irrefl _ h.1])) (hf.union c2) (finite_singleton 0),
        ncard_union_eq hdisj hf c2, hNc, c1, ncard_singleton]; omega
    · rw [hUnion]; exact (hf.union c2).union (finite_singleton 0)

/-- **DLMF §12.11(i)** for `V`: no positive zeros for `a > −½`; and `V(3/2 − 2n, 0) = 0`, `n ∈ ℤ`. -/
theorem dlmf_12_11_i_V : (∀ {a : ℝ}, -1 / 2 < a → ∀ {x : ℝ}, 0 < x → 0 < pcfVr a x) ∧ ∀ n : ℤ, pcfVr (3 / 2 - 2 * n) 0 = 0 := by
  refine ⟨fun ha x hx => pcfVr_pos ha hx, fun n => ?_⟩
  rw [(pcf_zero_real _).2.1]
  rcases le_or_gt n 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    have : Real.Gamma (3 / 4 - (3 / 2 - 2 * ((-(m : ℤ) : ℤ) : ℝ)) / 2) = 0 := by
      rw [show (3 / 4 - (3 / 2 - 2 * ((-(m : ℤ) : ℤ) : ℝ)) / 2) = -(m : ℝ) by push_cast; ring]; exact Real.Gamma_neg_nat_eq_zero m
    rw [this]; simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).natAbs, by omega⟩
    have : Real.Gamma (1 / 4 + (3 / 2 - 2 * (((m : ℤ) + 1 : ℤ) : ℝ)) / 2) = 0 := by
      rw [show (1 / 4 + (3 / 2 - 2 * (((m : ℤ) + 1 : ℤ) : ℝ)) / 2) = -(m : ℝ) by push_cast; ring]; exact Real.Gamma_neg_nat_eq_zero m
    rw [this]; simp

end Azurite.DLMF
