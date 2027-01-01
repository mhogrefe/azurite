/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section9Sectors
public import Azurite.Texts.DLMF.Chapter12.Section2Phase

@[expose] public section

/-!
# DLMF §12.11(ii): the equation for the large complex zeros

With `z = e^{w}`, `w = ¾πi + ½Log(2T)` (`pczW`), so `z² = −2iT`, 12.2.19 and 12.9.1 turn `U(a, z) = 0` for `ℜT > 0`, `|T|` large, into
`T = (2m − ½ + a)π + iL − iaλ(T) − ih(T)`, `λ(T) = Log T − ½πi`, `L = ln(π^{−½}2^{−a−½}Γ(½ + a))`, `m ∈ ℤ` (`pcz_eq_zero_iff`),
with `h` holomorphic and `h(T) = i(4a² + 3)/(8T) + O(T^{−2})` (`exists_pczH_bound`, `exists_pczH_deriv`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `w = ln z` in terms of `T = ½iz²`. -/
noncomputable def pczW (T : ℂ) : ℂ := 3 * π / 4 * I + 1 / 2 * log (2 * T)
/-- The two asymptotic factors. -/
noncomputable def pczP (a : ℝ) (T : ℂ) : ℂ := pcfUN a (pczW T - π * I)
noncomputable def pczQ (a : ℝ) (T : ℂ) : ℂ := pcfUN (-a) (pczW T - π / 2 * I)
noncomputable def pczH (a : ℝ) (T : ℂ) : ℂ := log (pczQ a T / pczP a T)
/-- `λ(T) = Log T − ½πi` (12.11.3). -/
noncomputable def pczLam (T : ℂ) : ℂ := log T - π / 2 * I
/-- `L = ln(π^{−½}2^{−a−½}Γ(½ + a))`. -/
noncomputable def pczL (a : ℝ) : ℝ := Real.log (π ^ (-(1 / 2) : ℝ) * 2 ^ (-a - 1 / 2 : ℝ) * Real.Gamma (1 / 2 + a))

theorem ne_zero_of_re_pos_pcz {T : ℂ} (hT : 0 < T.re) : T ≠ 0 := fun h => by rw [h, zero_re] at hT; exact lt_irrefl _ hT

theorem pczW_sq {T : ℂ} (hT : T ≠ 0) : cexp (pczW T) ^ 2 = -2 * I * T := by
  rw [← exp_natCast_mul, pczW, show ((2 : ℕ) : ℂ) * (3 * π / 4 * I + 1 / 2 * log (2 * T)) = (π * I + π / 2 * I) + log (2 * T) by push_cast; ring, Complex.exp_add,
    exp_log (mul_ne_zero two_ne_zero hT), Complex.exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]; ring

theorem pczW_im {T : ℂ} (hT : 0 < T.re) : π / 2 < (pczW T).im ∧ (pczW T).im < π ∧ Real.exp (2 * (pczW T).re) = 2 * ‖T‖ := by
  have h0 := ne_zero_of_re_pos_pcz hT
  have h2 : 0 < (2 * T).re := by simpa using hT
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))
  have e1 : (pczW T).im = 3 * π / 4 + 1 / 2 * arg (2 * T) := by
    rw [pczW, show (3 * π / 4 * I + 1 / 2 * log (2 * T) : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * log (2 * T) by push_cast; ring, add_im, im_ofReal_mul, im_ofReal_mul, log_im, I_im, mul_one]
  refine ⟨by rw [e1]; linarith, by rw [e1]; linarith, ?_⟩
  have h3 := congrArg norm (pczW_sq h0)
  rw [norm_pow, Complex.norm_exp, ← Real.exp_natCast_mul] at h3
  simpa using h3

theorem pczP_Q_eventually (a : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ T : ℂ, 0 < T.re → R ≤ ‖T‖ →
    ‖pczP a T - (1 - (a + 1 / 2) * (a + 3 / 2) / (2 * (-2 * I * T)))‖ ≤ C / ‖T‖ ^ 2 ∧ ‖pczQ a T - (1 + (1 / 2 - a) * (3 / 2 - a) / (2 * (-2 * I * T)))‖ ≤ C / ‖T‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_pcfUN_bound_shift (a : ℂ) (δ := π / 8) (by positivity) 2
  have hπ := Real.pi_pos
  refine ⟨C, 1, hC, le_rfl, fun T hT hR => ?_⟩
  obtain ⟨i1, i2, i3⟩ := pczW_im hT
  have hre : 0 ≤ (pczW T).re := by
    by_contra h0
    have : Real.exp (2 * (pczW T).re) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  obtain ⟨b1, b2⟩ := h 1 (pczW T) (Or.inl rfl) hre
  have c1 := b1 (abs_le.2 ⟨by linarith, by linarith⟩)
  have c2 := b2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have hE : C * Real.exp (-(2 * (2 : ℕ) * (pczW T).re)) ≤ C / ‖T‖ ^ 2 := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [Real.exp_neg, show (2 * (2 : ℕ) * (pczW T).re : ℝ) = ((2 : ℕ) : ℝ) * (2 * (pczW T).re) by push_cast; ring, Real.exp_natCast_mul, i3]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
  have hz := pczW_sq (ne_zero_of_re_pos_pcz hT)
  have hA : pcfAs a 2 (cexp (pczW T)) = 1 - (a + 1 / 2) * (a + 3 / 2) / (2 * (-2 * I * T)) := by
    rw [pcfAs, Finset.sum_range_succ, Finset.sum_range_one, hz]
    simp [ascPochhammer_succ_eval]; ring
  have hB : pcfBs a 2 (cexp (pczW T)) = 1 + (1 / 2 - a) * (3 / 2 - a) / (2 * (-2 * I * T)) := by
    rw [pcfBs, Finset.sum_range_succ, Finset.sum_range_one, hz]
    simp [ascPochhammer_succ_eval]; ring
  rw [hA] at c2; rw [hB] at c1
  refine ⟨?_, ?_⟩
  · rw [pczP]; convert c2.trans hE using 4; push_cast; ring
  · rw [pczQ]; convert c1.trans hE using 4; push_cast; ring

/-- `h(T) = i(4a² + 3)/(8T) + O(T^{−2})`; `P`, `Q` are close to `1`. -/
theorem exists_pczH_bound (a : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ T : ℂ, 0 < T.re → R ≤ ‖T‖ → pczP a T ≠ 0 ∧ pczQ a T ≠ 0 ∧ pczQ a T / pczP a T ∈ slitPlane ∧
    ‖pczH a T - I * (4 * a ^ 2 + 3) / (8 * T)‖ ≤ C / ‖T‖ ^ 2 ∧ ‖pczH a T‖ ≤ C / ‖T‖ := by
  obtain ⟨C, R, hC, hR, h⟩ := pczP_Q_eventually a
  set A : ℝ := (a + 1 / 2) * (a + 3 / 2) with hA
  set B : ℝ := (1 / 2 - a) * (3 / 2 - a) with hB
  set K := (|A| + |B|) / 4 + C with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨20 * K ^ 2 + 2 * C + 6 * K, R + 8 * K, by positivity, by linarith, fun T hT hRT => ?_⟩
  obtain ⟨h1, h2⟩ := h T hT (by linarith)
  have hT0 := ne_zero_of_re_pos_pcz hT
  have hn : 1 ≤ ‖T‖ := by linarith
  have hn0 : 0 < ‖T‖ := by linarith
  have ex (X : ℝ) : ‖(X : ℂ) / (2 * (-2 * I * T))‖ = |X| / 4 / ‖T‖ := by
    simp only [norm_div, norm_mul, norm_neg, norm_I, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]; field_simp; norm_num
  have hCT : C / ‖T‖ ^ 2 ≤ C / ‖T‖ := div_le_div_of_nonneg_left hC hn0 (by nlinarith)
  have hP : ‖pczP a T - 1‖ ≤ K / ‖T‖ := by
    have e : pczP a T - 1 = (pczP a T - (1 - (a + 1 / 2) * (a + 3 / 2) / (2 * (-2 * I * T)))) - (A : ℂ) / (2 * (-2 * I * T)) := by rw [hA]; push_cast; ring
    rw [e]; refine (norm_sub_le _ _).trans ((add_le_add (h1.trans hCT) (ex A).le).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by rw [hK]; linarith [abs_nonneg B]) hn0.le
  have hQ : ‖pczQ a T - 1‖ ≤ K / ‖T‖ := by
    have e : pczQ a T - 1 = (pczQ a T - (1 + (1 / 2 - a) * (3 / 2 - a) / (2 * (-2 * I * T)))) + (B : ℂ) / (2 * (-2 * I * T)) := by rw [hB]; push_cast; ring
    rw [e]; refine (norm_add_le _ _).trans ((add_le_add (h2.trans hCT) (ex B).le).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by rw [hK]; linarith [abs_nonneg A]) hn0.le
  set k := K / ‖T‖ with hk
  have hk0 : 0 ≤ k := by positivity
  have hk8 : k ≤ 1 / 8 := by rw [hk, div_le_iff₀ hn0]; linarith
  have half {X : ℂ} (hX : ‖X - 1‖ ≤ k) : 1 / 2 ≤ ‖X‖ := by
    have := norm_sub_norm_le (1 : ℂ) X
    rw [norm_one, norm_sub_rev] at this; linarith
  have hP0 : pczP a T ≠ 0 := fun h0 => by have := half hP; rw [h0, norm_zero] at this; linarith
  have hQ0 : pczQ a T ≠ 0 := fun h0 => by have := half hQ; rw [h0, norm_zero] at this; linarith
  have hQP : ‖pczQ a T - pczP a T‖ ≤ 2 * k := by
    have e : pczQ a T - pczP a T = (pczQ a T - 1) - (pczP a T - 1) := by ring
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  set v := (pczQ a T - pczP a T) / pczP a T with hv
  have hinv : ‖pczP a T‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (norm_pos_iff.2 hP0) two_pos]; have := half hP; linarith
  have hv1 : ‖v‖ ≤ 4 * k := by
    rw [hv, norm_div, div_eq_mul_inv]
    exact (mul_le_mul hQP hinv (by positivity) (by positivity)).trans_eq (by ring)
  have hQv : pczQ a T / pczP a T = 1 + v := by rw [hv]; field_simp; ring
  have hv2 : ‖v‖ ≤ 1 / 2 := by linarith
  have hlog : ‖pczH a T - v‖ ≤ ‖v‖ ^ 2 := by
    rw [pczH, hQv]
    refine (norm_log_one_add_sub_self_le (by linarith)).trans ?_
    have : (1 - ‖v‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    nlinarith [sq_nonneg ‖v‖]
  have hv4 : ‖v‖ ^ 2 ≤ 16 * k ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) hv1 2).trans_eq (by ring)
  have hvs : ‖v - (pczQ a T - pczP a T)‖ ≤ 4 * k ^ 2 := by
    have e : v - (pczQ a T - pczP a T) = -((pczQ a T - pczP a T) * (pczP a T - 1) / pczP a T) := by rw [hv]; field_simp; ring
    rw [e, norm_neg, norm_div, norm_mul, div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul hQP hP (norm_nonneg _) (by positivity)) hinv (by positivity) (by positivity)).trans_eq (by ring)
  have hmain : ‖(pczQ a T - pczP a T) - I * (4 * a ^ 2 + 3) / (8 * T)‖ ≤ 2 * C / ‖T‖ ^ 2 := by
    have e : (pczQ a T - pczP a T) - I * (4 * a ^ 2 + 3) / (8 * T) =
        (pczQ a T - (1 + (1 / 2 - a) * (3 / 2 - a) / (2 * (-2 * I * T)))) - (pczP a T - (1 - (a + 1 / 2) * (a + 3 / 2) / (2 * (-2 * I * T)))) := by
      field_simp; ring_nf; simp only [I_sq]; ring
    rw [e]; exact (norm_sub_le _ _).trans ((add_le_add h2 h1).trans_eq (by ring))
  have hk2 : k ^ 2 = K ^ 2 / ‖T‖ ^ 2 := by rw [hk, div_pow]
  refine ⟨hP0, hQ0, ?_, ?_, ?_⟩
  · rw [hQv]; exact mem_slitPlane_of_norm_lt_one (by linarith)
  · have e : pczH a T - I * (4 * a ^ 2 + 3) / (8 * T) = (pczH a T - v) + (v - (pczQ a T - pczP a T)) + ((pczQ a T - pczP a T) - I * (4 * a ^ 2 + 3) / (8 * T)) := by ring
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add (hlog.trans hv4) hvs) hmain).trans ?_)
    rw [hk2, show 16 * (K ^ 2 / ‖T‖ ^ 2) + 4 * (K ^ 2 / ‖T‖ ^ 2) + 2 * C / ‖T‖ ^ 2 = (20 * K ^ 2 + 2 * C) / ‖T‖ ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have e : pczH a T = (pczH a T - v) + v := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (hlog.trans hv4) hv1).trans ?_)
    have : 16 * k ^ 2 + 4 * k ≤ 6 * k := by nlinarith
    refine this.trans ?_
    rw [hk, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg K]) hn0.le

theorem differentiableAt_pczH {a : ℝ} {T : ℂ} (hT : 0 < T.re) (hP : pczP a T ≠ 0) (h : pczQ a T / pczP a T ∈ slitPlane) : DifferentiableAt ℂ (pczH a) T := by
  have hU (b : ℂ) : Differentiable ℂ (pcfUN b) := by
    have := (dlmf_12_2_i_entire b 0 0).1.1
    unfold pcfUN; fun_prop
  have hW : DifferentiableAt ℂ pczW T := by
    have : (2 * T) ∈ slitPlane := Or.inl (by simpa using hT)
    unfold pczW; exact (((differentiableAt_id.const_mul 2).clog this).const_mul _).const_add _
  have hPd : DifferentiableAt ℂ (pczP a) T := (hU a _).comp T (hW.sub_const _)
  have hQd : DifferentiableAt ℂ (pczQ a) T := (hU (-a) _).comp T (hW.sub_const _)
  exact (hQd.div hPd hP).clog h

theorem exists_pczH_deriv (a : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ T : ℂ, R ≤ T.re → DifferentiableAt ℂ (pczH a) T ∧ ‖deriv (pczH a) T‖ ≤ C / T.re := by
  obtain ⟨C, R, hC, hR, h⟩ := exists_pczH_bound a
  refine ⟨4 * C, 2 * R, by positivity, by linarith, fun T hT => ?_⟩
  have hx : 0 < T.re := by linarith
  have hball (T' : ℂ) (h' : T' ∈ Metric.closedBall T (T.re / 2)) : 0 < T'.re ∧ R ≤ ‖T'‖ ∧ T.re / 2 ≤ ‖T'‖ := by
    have h1 : ‖T' - T‖ ≤ T.re / 2 := by simpa [dist_eq_norm] using h'
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).1
    rw [sub_re] at h2
    have h3 := re_le_norm T'
    exact ⟨by linarith, by linarith, by linarith⟩
  have hd (T' : ℂ) (h' : T' ∈ Metric.closedBall T (T.re / 2)) : DifferentiableAt ℂ (pczH a) T' := by
    obtain ⟨h1, h2, -⟩ := hball T' h'
    obtain ⟨k1, -, k3, -⟩ := h T' h1 h2
    exact differentiableAt_pczH h1 k1 k3
  have hT0 : T ∈ Metric.closedBall T (T.re / 2) := Metric.mem_closedBall_self (by positivity)
  refine ⟨hd T hT0, ?_⟩
  have hdc : DiffContOnCl ℂ (pczH a) (Metric.ball T (T.re / 2)) := by
    refine DifferentiableOn.diffContOnCl fun T' h' => (hd T' ?_).differentiableWithinAt
    exact Metric.closure_ball_subset_closedBall h'
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < T.re / 2) hdc (C := 2 * C / T.re) fun T' h' => ?_).trans ?_
  · obtain ⟨h1, h2, h3⟩ := hball T' (Metric.sphere_subset_closedBall h')
    refine (h T' h1 h2).2.2.2.2.trans ?_
    rw [div_le_div_iff₀ (by linarith) hx]; nlinarith
  · rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hx, div_mul_eq_mul_div, div_le_iff₀ hx]; nlinarith

/-- The zero equation. -/
theorem pcz_eq_zero_iff {a : ℝ} (ha : -1 / 2 < a) {T : ℂ} (hT : 0 < T.re) (hP : pczP a T ≠ 0) (hQ : pczQ a T ≠ 0) :
    pcfU a (cexp (pczW T)) = 0 ↔ ∃ m : ℤ, T = (2 * m - 1 / 2 + a) * π + pczL a * I - I * a * pczLam T - I * pczH a T := by
  have hT0 := ne_zero_of_re_pos_pcz hT
  have hΓ : 0 < Real.Gamma (1 / 2 + a) := Real.Gamma_pos_of_pos (by linarith)
  set κ : ℝ := √(2 * π) / Real.Gamma (1 / 2 + a) with hκ
  have hκ0 : 0 < κ := by positivity
  have h2 := pcfU_two_terms (a : ℂ) (pczW T) (σ := 1) (Or.inl rfl)
  have hG : Gamma (1 / 2 + (a : ℂ)) = (Real.Gamma (1 / 2 + a) : ℝ) := by rw [← Gamma_ofReal]; push_cast; rfl
  have e1 : pcfUN a (pczW T - 1 * π * I) = pczP a T := by rw [pczP]; ring_nf
  have e2 : pcfUN (-a) (pczW T - 1 * π / 2 * I) = pczQ a T := by rw [pczQ]; ring_nf
  rw [e1, e2, hG, show ((√(2 * π) : ℝ) : ℂ) / (Real.Gamma (1 / 2 + a) : ℝ) = (κ : ℂ) by rw [hκ]; push_cast; rfl] at h2
  have hz := pczW_sq hT0
  have hlogκ : cexp (Real.log κ : ℝ) = κ := by rw [← ofReal_exp, Real.exp_log hκ0]
  have hL : pczL a = -(Real.log κ + a * Real.log 2) := by
    rw [pczL, ← Real.log_rpow two_pos, ← Real.log_mul hκ0.ne' (by positivity), ← Real.log_inv]
    congr 1
    rw [hκ, Real.sqrt_mul two_pos.le, Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_sub two_pos, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
    have : 0 < (2 : ℝ) ^ a := by positivity
    field_simp
  -- the exponent
  set X : ℂ := -I * T + 2 * a * pczW T + π / 2 * I + (Real.log κ : ℝ) - π * a * I + pczH a T with hX
  have hexp : cexp X = -1 ↔ pcfU a (cexp (pczW T)) = 0 := by
    have hE : cexp X * pczP a T = I * κ * cexp (-(1 * I * π * a)) * cexp (1 / 2 * cexp (pczW T) ^ 2 + 2 * a * pczW T) * pczQ a T := by
      rw [hX, Complex.exp_add _ (pczH a T), pczH, exp_log (div_ne_zero hQ hP), Complex.exp_sub, Complex.exp_add, Complex.exp_add, hlogκ, exp_pi_div_two_mul_I, hz,
        show (1 / 2 * (-2 * I * T) + 2 * a * pczW T : ℂ) = -I * T + 2 * a * pczW T by ring, show -(1 * I * π * a : ℂ) = -(π * a * I) by ring, Complex.exp_neg (π * a * I)]
      field_simp
    have hU : pcfU a (cexp (pczW T)) = cexp (-(1 / 4 * cexp (pczW T) ^ 2)) * cexp (-((a + 1 / 2) * pczW T)) * pczP a T * (1 + cexp X) := by
      have e3 : cexp (1 / 4 * cexp (pczW T) ^ 2) * cexp ((a - 1 / 2) * pczW T) = cexp (-(1 / 4 * cexp (pczW T) ^ 2)) * cexp (-((a + 1 / 2) * pczW T)) * cexp (1 / 2 * cexp (pczW T) ^ 2 + 2 * a * pczW T) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [h2, e3]
      linear_combination (-(cexp (-(1 / 4 * cexp (pczW T) ^ 2)) * cexp (-((a + 1 / 2) * pczW T)))) * hE
    rw [hU, mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) hP)]
    constructor <;> intro h <;> linear_combination h
  rw [← hexp, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
  have hlog : log (2 * T) = Real.log 2 + log T := by
    have := log_ofReal_mul (r := 2) two_pos hT0
    push_cast at this ⊢; exact this
  have hXeq : X = -I * (T - ((-1 / 2 + a) * π + pczL a * I - I * a * pczLam T - I * pczH a T)) + π * I := by
    rw [hX, hL, pczW, hlog, pczLam]; push_cast
    linear_combination (log T * a + Real.log 2 * a + (Real.log κ : ℝ) + pczH a T - 1 / 2 * a * π * I) * I_sq
  rw [hXeq]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    push_cast
    have : -I * (T - ((-1 / 2 + a) * π + pczL a * I - I * a * pczLam T - I * pczH a T)) = n * (2 * π * I) := by linear_combination hn
    linear_combination I * this + (T - ((-1 / 2 + a) * π + pczL a * I - I * a * pczLam T - I * pczH a T) + n * 2 * π) * I_sq
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    push_cast
    linear_combination (-I) * hm

end Azurite.DLMF
