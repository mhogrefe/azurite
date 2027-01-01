/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12TOne

@[expose] public section

/-!
# DLMF §8.12: the odd coefficients of 8.11.12 in terms of `c_k(0)`

Expansions in powers of `1/a` along real `a → ∞` (`HasPowExpansion atTop`):

* `hasPowExpansion_gammaStarR`: `Γ*(a) ∼ ∑ g_k a^{−k}`;
* `hasPowExpansion_Q_self`: `(2πa)^{1/2}(Q(a, a) − ½) ∼ ∑ c_k(0) a^{−k}` (8.12.15);
* `hasPowExpansion_saddle_real`: `a G(ln a) − (2πa)^{1/2} Γ*(a)/2 ∼ ∑ Γ(j + 1) a_{2j+1} a^{−j}`
  (8.11.12, the integer powers);

and, since `a G(ln a) − 1 = (2πa)^{1/2} Γ*(a) Q(a, a)`, uniqueness gives the identity of formal
series `∑ Γ(j+1) a_{2j+1} x^j = 1 + (∑ g_k x^k)(∑ c_k(0) x^k)` (`oddSer_eq`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Expansions and bounds along `atTop` -/

theorem hasPowExpansion_of_bound {y f : ℝ → ℂ} {c : ℕ → ℂ}
    (h : ∀ n : ℕ, ∃ C R : ℝ, ∀ a : ℝ, R ≤ a →
      ‖f a - ∑ j ∈ Finset.range n, c j * y a ^ j‖ ≤ C * ‖y a‖ ^ n) :
    HasPowExpansion atTop y f (PowerSeries.mk c) := fun n => by
  obtain ⟨C, R, hC⟩ := h n
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop R] with a ha
  rw [eval_trunc_eq_sum, norm_pow]
  simpa [PowerSeries.coeff_mk] using hC a ha

theorem HasPowExpansion.exists_bound {y f : ℝ → ℂ} {A : PowerSeries ℂ}
    (h : HasPowExpansion atTop y f A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a : ℝ, R ≤ a →
      ‖f a - ∑ j ∈ Finset.range n, PowerSeries.coeff j A * y a ^ j‖ ≤ C * ‖y a‖ ^ n := by
  obtain ⟨C, hC⟩ := (h n).bound
  obtain ⟨R, hR⟩ := eventually_atTop.mp hC
  refine ⟨C, R, fun a ha => ?_⟩
  have := hR a ha
  rwa [eval_trunc_eq_sum, norm_pow] at this

/-- An expansion in `y` is an expansion in `−y` with the coefficients `(−1)^k a_k`. -/
theorem HasPowExpansion.neg_var {α : Type*} {l : Filter α} {y f : α → ℂ} {A : PowerSeries ℂ}
    (h : HasPowExpansion l y f A) :
    HasPowExpansion l (fun x => -y x) f (PowerSeries.rescale (-1) A) := fun n => by
  have h1 : (fun x => f x - (PowerSeries.trunc n (PowerSeries.rescale (-1) A)).eval (-y x)) =
      fun x => f x - (PowerSeries.trunc n A).eval (y x) := by
    funext x
    rw [eval_trunc_eq_sum, eval_trunc_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_rescale, neg_pow]
    have : ((-1 : ℂ) ^ i) * ((-1 : ℂ) ^ i) = 1 := by rw [← mul_pow]; simp
    linear_combination (PowerSeries.coeff i A * y x ^ i) * this
  rw [h1]
  refine (h n).trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
  rw [norm_pow, norm_pow, norm_neg, one_mul]

/-- `y(a) = 1/a`. -/
noncomputable def invVar (a : ℝ) : ℂ := (a : ℂ)⁻¹

theorem norm_invVar {a : ℝ} (ha : 0 < a) : ‖invVar a‖ = a⁻¹ := by
  rw [invVar, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]

theorem tendsto_invVar : Tendsto invVar atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_inv_atTop_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [norm_invVar ha]

theorem invVar_ne_zero : ∀ᶠ a in atTop, invVar a ≠ 0 := by
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact inv_ne_zero (by exact_mod_cast ha.ne')

/-! ### The series -/

/-- Stirling's series `∑ g_k x^k`. -/
noncomputable def stirlingSer : PowerSeries ℂ := PowerSeries.mk fun k => (BZ.stirlingCoeff k : ℂ)

/-- `∑ c_k(0) x^k`. -/
noncomputable def cZeroSer : PowerSeries ℂ := PowerSeries.mk fun k => etaC k 1

/-- `∑ Γ(j + 1) a_{2j+1} x^j`, the integer powers of 8.11.12. -/
noncomputable def oddSer : PowerSeries ℂ := PowerSeries.mk fun j => (saddleA (2 * j + 1) : ℂ)

theorem constantCoeff_stirlingSer : PowerSeries.constantCoeff stirlingSer = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, stirlingSer, PowerSeries.coeff_mk,
    BZ.stirlingCoeff_zero]
  simp

/-- `(∑ (−1)^k g_k x^k)(∑ g_k x^k) = 1`. -/
theorem rescale_stirlingSer_mul : PowerSeries.rescale (-1) stirlingSer * stirlingSer = 1 := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) stirlingCoeff_mul_alt_rat
  rw [map_mul, map_one] at h
  have hB : PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.mk BZ.stirlingCoeff) = stirlingSer := by
    ext n; simp [stirlingSer, PowerSeries.coeff_map]
  have hB' : PowerSeries.map (algebraMap ℚ ℂ)
      (PowerSeries.rescale (-1 : ℚ) (PowerSeries.mk BZ.stirlingCoeff)) =
      PowerSeries.rescale (-1) stirlingSer := by
    ext n; simp [stirlingSer, PowerSeries.coeff_map, PowerSeries.coeff_rescale]
  rw [hB, hB'] at h
  rw [mul_comm]; exact h

theorem hasPowExpansion_gammaStarR :
    HasPowExpansion atTop invVar (fun a => (gammaStarR a : ℂ)) stirlingSer := by
  refine hasPowExpansion_of_bound fun n => ?_
  obtain ⟨C, R, hR, h⟩ := gammaStarR_expansion n
  refine ⟨C, R, fun a ha => ?_⟩
  rw [norm_invVar (lt_of_lt_of_le hR ha)]
  exact h a ha

theorem hasPowExpansion_Q_self :
    HasPowExpansion atTop invVar
      (fun a => ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * (incGammaQ a a - 1 / 2)) cZeroSer := by
  refine hasPowExpansion_of_bound fun n => ?_
  obtain ⟨C, A, hA, h⟩ := dlmf_8_12_15 n
  refine ⟨C, A, fun a ha => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le hA ha
  have hq : 0 < Real.sqrt (2 * π * a) := by positivity
  have hqC : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [norm_invVar ha0]
  have h1 := h a ha
  have : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * (incGammaQ a a - 1 / 2) -
      ∑ j ∈ Finset.range n, etaC j 1 * invVar a ^ j =
      ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * (incGammaQ a a - 1 / 2 -
        1 / ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * ∑ k ∈ Finset.range n, etaC k 1 * (a : ℂ)⁻¹ ^ k) := by
    simp only [invVar]; field_simp
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  calc Real.sqrt (2 * π * a) * _ ≤ Real.sqrt (2 * π * a) * (C / Real.sqrt (2 * π * a) * a⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left h1 hq.le
    _ = C * a⁻¹ ^ n := by field_simp

/-! ### The saddle expansion along `ℜw = ln a` -/

theorem sqrt_two_pi_mul_le {a : ℝ} (ha : 1 ≤ a) : Real.sqrt (2 * π * a) ≤ 3 * a := by
  rw [show 3 * a = Real.sqrt ((3 * a) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- `a (G(w) − ∑_{s<2n+2}) = O(a^{−n})` on `ℜw = ln a`, `|ℑw| ≤ π`. -/
theorem saddle_err_bound (n : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ a : ℝ, R ≤ a → ∀ w : ℂ, w.re = Real.log a → |w.im| ≤ π →
      ‖(a : ℂ) * (saddleG w - saddleSum (2 * (n + 1)) w)‖ ≤ C * a⁻¹ ^ n := by
  obtain ⟨C, R, h⟩ := saddleG_bound (2 * (n + 1))
  refine ⟨|C|, max (Real.exp R) 1, abs_nonneg _, le_max_right _ _, fun a ha w hre him => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hL : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hR : R ≤ w.re := by
    rw [hre, ← Real.log_exp R]
    exact Real.log_le_log (Real.exp_pos R) (le_trans (le_max_left _ _) ha)
  have h1 := h w him hR
  rw [hre] at h1
  have hexp : Real.exp (-(((2 * (n + 1) + 1 : ℕ) : ℝ) / 2 * Real.log a)) ≤ a⁻¹ ^ (n + 1) := by
    rw [← Real.exp_log (inv_pos.mpr ha0), Real.log_inv, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  calc a * ‖saddleG w - saddleSum (2 * (n + 1)) w‖
      ≤ a * (|C| * a⁻¹ ^ (n + 1)) := by
        apply mul_le_mul_of_nonneg_left _ ha0.le
        exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hexp (abs_nonneg C)))
    _ = |C| * a⁻¹ ^ n := by rw [pow_succ]; field_simp

theorem hasPowExpansion_saddle_real :
    HasPowExpansion atTop invVar
      (fun a => (a : ℂ) * saddleG (Real.log a : ℝ) -
        ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / 2 * (gammaStarR a : ℂ)) oddSer := by
  refine hasPowExpansion_of_bound fun n => ?_
  obtain ⟨C1, R1, hC1, hR1, h1⟩ := saddle_err_bound n
  obtain ⟨C2, R2, hR2, h2⟩ := gammaStarR_expansion (n + 1)
  refine ⟨C1 + 2 * |C2| + ‖(saddleA (2 * n + 1) : ℂ)‖, max R1 R2, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := le_trans hR1 (le_trans (le_max_left _ _) ha)
  have ha0 : 0 < a := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  set w : ℂ := ((Real.log a : ℝ) : ℂ) with hw
  have herr := h1 a (le_trans (le_max_left _ _) ha) w (by simp [hw])
    (by simp [hw, Real.pi_pos.le])
  have hG := h2 a (le_trans (le_max_right _ _) ha)
  have hy : cexp (-w) = invVar a := by
    rw [hw, invVar, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log ha0]
    push_cast; rfl
  have hhalf : cexp (-(w / 2)) = ((Real.sqrt a : ℝ) : ℂ)⁻¹ := by
    rw [hw, show -(((Real.log a : ℝ) : ℂ) / 2) = ((-(Real.log a / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha0]
    push_cast; congr 2; ring
  have hsqC : ((Real.sqrt a : ℝ) : ℂ) * (Real.sqrt a : ℝ) = a := by
    exact_mod_cast Real.mul_self_sqrt ha0.le
  have c1 : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
  have c5 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hsplit := saddleSum_two_mul (n + 1) w
  rw [hy, hhalf] at hsplit
  have hay : (a : ℂ) * invVar a = 1 := by rw [invVar]; exact mul_inv_cancel₀ c5
  have hG' : ‖(gammaStarR a : ℂ) -
      ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * invVar a ^ j‖ ≤
      C2 * a⁻¹ ^ (n + 1) := hG
  have key : (a : ℂ) * saddleG w - ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / 2 * (gammaStarR a : ℂ) -
      ∑ j ∈ Finset.range n, (saddleA (2 * j + 1) : ℂ) * invVar a ^ j =
      (a : ℂ) * (saddleG w - saddleSum (2 * (n + 1)) w) -
      ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / 2 * ((gammaStarR a : ℂ) -
        ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * invVar a ^ j) +
      (saddleA (2 * n + 1) : ℂ) * invVar a ^ n := by
    rw [hsplit, Finset.sum_range_succ (fun j => (saddleA (2 * j + 1) : ℂ) * invVar a ^ j) n,
      sqrt_two_pi_mul]
    generalize ∑ j ∈ Finset.range n, (saddleA (2 * j + 1) : ℂ) * invVar a ^ j = SA
    generalize ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * invVar a ^ j = SG
    generalize invVar a = y at hay ⊢
    push_cast
    field_simp
    linear_combination (2 * ((Real.sqrt a : ℝ) : ℂ) * (SA + y ^ n * (saddleA (2 * n + 1) : ℂ))) * hay -
      (((Real.sqrt (2 * π) : ℝ) : ℂ) * SG) * hsqC
  rw [norm_invVar ha0, key]
  have hq := sqrt_two_pi_mul_le ha1
  have hq0 : 0 ≤ Real.sqrt (2 * π * a) := Real.sqrt_nonneg _
  have hpow : 0 ≤ a⁻¹ ^ n := by positivity
  have t2 : ‖((Real.sqrt (2 * π * a) : ℝ) : ℂ) / 2 * ((gammaStarR a : ℂ) -
      ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * invVar a ^ j)‖ ≤
      2 * |C2| * a⁻¹ ^ n := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    simp only [Complex.norm_ofNat]
    calc Real.sqrt (2 * π * a) / 2 * _ ≤ (3 * a / 2) * (|C2| * a⁻¹ ^ (n + 1)) := by
          apply mul_le_mul (by linarith) (hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self C2)
            (by positivity))) (norm_nonneg _) (by positivity)
      _ = 3 / 2 * |C2| * a⁻¹ ^ n := by rw [pow_succ]; field_simp
      _ ≤ 2 * |C2| * a⁻¹ ^ n := by
          apply mul_le_mul_of_nonneg_right _ hpow
          nlinarith [abs_nonneg C2]
  have t3 : ‖(saddleA (2 * n + 1) : ℂ) * invVar a ^ n‖ =
      ‖(saddleA (2 * n + 1) : ℂ)‖ * a⁻¹ ^ n := by
    rw [norm_mul, norm_pow, norm_invVar ha0]
  calc _ ≤ ‖(a : ℂ) * (saddleG w - saddleSum (2 * (n + 1)) w)‖ + ‖((Real.sqrt (2 * π * a) : ℝ) : ℂ)
          / 2 * ((gammaStarR a : ℂ) - ∑ j ∈ Finset.range (n + 1),
            (BZ.stirlingCoeff j : ℂ) * invVar a ^ j)‖ +
          ‖(saddleA (2 * n + 1) : ℂ) * invVar a ^ n‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ C1 * a⁻¹ ^ n + 2 * |C2| * a⁻¹ ^ n + ‖(saddleA (2 * n + 1) : ℂ)‖ * a⁻¹ ^ n := by
        rw [t3]; exact add_le_add (add_le_add herr t2) le_rfl
    _ = _ := by ring

end Azurite.DLMF
