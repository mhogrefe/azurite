/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Disk

@[expose] public section

/-!
# DLMF 12.10.39, 12.10.40, 12.10.42, 12.10.43, 12.10.46: the variables and coefficients of the Airy expansions

* `pcfζ`, `pcfφ`: `ζ(t)` and `φ(ζ)` for real `t > −1`; they satisfy the relations `LGAiry` for `t ≠ 1` (`lgAiry_real`) and agree with the holomorphic functions `pcfζc`, `pcfφc` near `1`.
* `pcfα`, `pcfβ` (12.10.43) are `(3/2)ᵐuₘ`, `(3/2)ᵐvₘ` of 9.7.2.
* `pcfAfm`, `pcfBfm`, `pcfCfm`, `pcfDfm`: the right-hand sides of 12.10.42, 12.10.46, for `t ≠ 1`; they are the coefficients of `Section10AiryExact` (`pcf_coeff_eq`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `ζ` and `φ` -/

/-- **DLMF 12.10.39**: `⅔ζ^{3/2} = ξ` for `t ≥ 1`, `⅔(−ζ)^{3/2} = η` for `−1 < t ≤ 1`. -/
noncomputable def pcfζ (t : ℝ) : ℝ := if 1 ≤ t then (3 / 2 * pcfξ t) ^ (2 / 3 : ℝ) else -(3 / 2 * pcfη t) ^ (2 / 3 : ℝ)
/-- **DLMF 12.10.40**: `φ(ζ) = (ζ/(t² − 1))^{¼}`, with the limit `2^{−1/6}` at `t = 1`. -/
noncomputable def pcfφ (t : ℝ) : ℝ := if t = 1 then 2 ^ (-(1 / 6) : ℝ) else (pcfζ t / (t ^ 2 - 1)) ^ (1 / 4 : ℝ)

theorem pcfξ_one : pcfξ 1 = 0 := by simp [pcfξ]
theorem pcfη_one : pcfη 1 = 0 := by simp [pcfη]

theorem hasDerivAt_pcfξ {t : ℝ} (ht : 1 < t) : HasDerivAt pcfξ (√(t ^ 2 - 1)) t := by
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  obtain ⟨g1, g2, -⟩ := lgLine_pos (δ := min (t - 1) 1) (lt_min (by linarith) one_pos) (min_le_right _ _) (y := 0) (x₁ := t) (Or.inl (by linarith [min_le_left (t - 1) 1])) t le_rfl
  rw [ofReal_zero, zero_mul, add_zero] at g1 g2
  have h1 := (hasDerivAt_lgξ g1 g2).real_of_complex
  rw [(lg_real_gt ht).1, ofReal_re] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  rw [(lg_real_gt hx).2.2.1, ofReal_re]

theorem hasDerivAt_pcfη {t : ℝ} (h1 : -1 < t) (h2 : t < 1) : HasDerivAt pcfη (-√(1 - t ^ 2)) t := by
  have h0 : 0 < 1 - t ^ 2 := by nlinarith
  have hs := Real.sq_sqrt h0.le
  have hs0 := Real.sqrt_pos.2 h0
  have d1 := Real.hasDerivAt_arccos h1.ne' h2.ne
  have d2 : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-t / √(1 - t ^ 2)) t := by
    refine (((hasDerivAt_pow 2 t).const_sub 1).sqrt h0.ne').congr_deriv ?_
    push_cast; field_simp
  refine ((d1.const_mul (1 / 2)).sub (((hasDerivAt_id t).const_mul (1 / 2)).mul d2)).congr_deriv ?_
  simp only [id]
  field_simp
  linear_combination hs

theorem pcfξ_strictMono : StrictMonoOn pcfξ (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun t ht => ?_
  · unfold pcfξ
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul continuousOn_const (ContinuousOn.log (by fun_prop) fun t ht => ?_))
    have : (1 : ℝ) ≤ t := ht
    have := Real.sqrt_nonneg (t ^ 2 - 1); positivity
  · rw [interior_Ici] at ht
    rw [(hasDerivAt_pcfξ ht).deriv]; exact (lg_sqrt ht).2

theorem pcfη_strictAnti : StrictAntiOn pcfη (Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold pcfη; exact (((Real.continuous_arccos.const_mul _).sub (by fun_prop)).continuousOn)) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_pcfη ht.1 ht.2).deriv]
  exact neg_neg_of_pos (Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2]))

theorem pcfξ_pos {t : ℝ} (ht : 1 < t) : 0 < pcfξ t := by
  have := pcfξ_strictMono (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht; rwa [pcfξ_one] at this
theorem pcfη_pos {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) : 0 < pcfη t := by
  have := pcfη_strictAnti ⟨h1, h2.le⟩ ⟨by norm_num, le_rfl⟩ h2; rwa [pcfη_one] at this

theorem pcfζ_gt {t : ℝ} (ht : 1 < t) : pcfζ t = (3 / 2 * pcfξ t) ^ (2 / 3 : ℝ) ∧ 0 < pcfζ t := by
  have h := pcfξ_pos ht
  have e : pcfζ t = (3 / 2 * pcfξ t) ^ (2 / 3 : ℝ) := by rw [pcfζ]; exact ite_eq_left ht.le
  exact ⟨e, by rw [e]; positivity⟩
theorem pcfζ_lt {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) : pcfζ t = -(3 / 2 * pcfη t) ^ (2 / 3 : ℝ) ∧ pcfζ t < 0 := by
  have h := pcfη_pos h1 h2
  have e : pcfζ t = -(3 / 2 * pcfη t) ^ (2 / 3 : ℝ) := by rw [pcfζ]; exact ite_eq_right (not_le.2 h2)
  exact ⟨e, by rw [e]; exact neg_neg_of_pos (by positivity)⟩
theorem pcfζ_one : pcfζ 1 = 0 := by
  rw [pcfζ, ite_eq_left le_rfl, pcfξ_one, mul_zero, Real.zero_rpow (by norm_num)]

theorem pcfζ_div_pos {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) : 0 < pcfζ t / (t ^ 2 - 1) := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact div_pos_of_neg_of_neg (pcfζ_lt h1.le h).2 (by nlinarith)
  · exact div_pos (pcfζ_gt h).2 (by nlinarith)

theorem pcfφ_ne {t : ℝ} (ht : t ≠ 1) : pcfφ t = (pcfζ t / (t ^ 2 - 1)) ^ (1 / 4 : ℝ) := by rw [pcfφ]; exact ite_eq_right ht
theorem pcfφ_pos {t : ℝ} (h1 : -1 < t) : 0 < pcfφ t := by
  rcases eq_or_ne t 1 with rfl | ht
  · rw [pcfφ, ite_eq_left rfl]; positivity
  · rw [pcfφ_ne ht]; exact Real.rpow_pos_of_pos (pcfζ_div_pos h1 ht) _

/-- `ph ζ = 0` for `t > 1`, `π` for `t < 1`. -/
theorem lgAiry_real {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) : LGAiry t (pcfζ t) (pcfφ t) ∧ (1 < t → arg (pcfζ t : ℂ) = 0) ∧ (t < 1 → arg (pcfζ t : ℂ) = π) := by
  have hφ := pcfφ_pos h1
  have hφc : (pcfφ t : ℂ) ≠ 0 := ofReal_ne_zero.2 hφ.ne'
  rcases lt_or_gt_of_ne ht with h | h
  · obtain ⟨e, hz⟩ := pcfζ_lt h1.le h
    have hη := pcfη_pos h1.le h
    have habs : |t| < 1 := abs_lt.2 ⟨h1, h⟩
    obtain ⟨-, r2, r3⟩ := lg_real_lt habs
    have h0 : 0 < 1 - t ^ 2 := by nlinarith
    have harg : arg (pcfζ t : ℂ) = π := arg_ofReal_of_neg hz
    have hz' : 0 < -pcfζ t := by linarith
    have hlog : log (pcfζ t : ℂ) = Real.log (-pcfζ t) + π * I := by
      rw [log, harg, Complex.norm_real, Real.norm_of_nonpos hz.le]
    have hζ0 : (pcfζ t : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne
    have hρ0 : lgρ 1 t ≠ 0 := by rw [r2]; exact mul_ne_zero (ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0 _).ne') (Complex.exp_ne_zero _)
    refine ⟨⟨hζ0, hφc, hρ0, by rw [harg]; exact Real.pi_pos.le, ?_, ?_⟩, fun h' => absurd h' (not_lt.2 h.le), fun _ => harg⟩
    · have e2 : (-pcfζ t) ^ (3 / 2 : ℝ) = 3 / 2 * pcfη t := by rw [e, neg_neg, ← Real.rpow_mul (by positivity)]; norm_num
      rw [Real.rpow_def_of_pos hz'] at e2
      rw [cpow_def_of_ne_zero hζ0, hlog, add_mul, Complex.exp_add, show (π * I * (3 / 2) : ℂ) = π * I + π / 2 * I by ring, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I,
        show ((Real.log (-pcfζ t) : ℂ) * (3 / 2)) = ((Real.log (-pcfζ t) * (3 / 2) : ℝ) : ℂ) by push_cast; rfl, ← ofReal_exp, e2, r3]
      push_cast; ring
    · have e2 : pcfφ t = (-pcfζ t) ^ (1 / 4 : ℝ) / (1 - t ^ 2) ^ (1 / 4 : ℝ) := by
        rw [pcfφ_ne ht, ← Real.div_rpow hz'.le h0.le]; congr 1; rw [← neg_div_neg_eq]; congr 1; ring
      have h3 := (Real.rpow_pos_of_pos h0 (1 / 4)).ne'
      rw [e2, r2, cpow_def_of_ne_zero hζ0, hlog, add_mul, Complex.exp_add, Real.rpow_def_of_pos hz']
      have h3c : (((1 - t ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h3
      rw [ofReal_div, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ h3c]
      push_cast; congr 2; ring
  · obtain ⟨e, hz⟩ := pcfζ_gt h
    have hξ := pcfξ_pos h
    obtain ⟨-, r2, r3, -⟩ := lg_real_gt h
    have h0 : 0 < t ^ 2 - 1 := by nlinarith
    have harg : arg (pcfζ t : ℂ) = 0 := arg_ofReal_of_nonneg hz.le
    refine ⟨⟨ofReal_ne_zero.2 hz.ne', hφc, by rw [r2]; exact ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0 _).ne', harg.ge, ?_, ?_⟩, fun _ => harg, fun h' => absurd h' (not_lt.2 h.le)⟩
    · rw [r3, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hz.le, e, ← Real.rpow_mul (by positivity)]
      norm_num; ring
    · rw [r2, pcfφ_ne ht, Real.div_rpow hz.le h0.le, ← ofReal_mul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos h0 _).ne', show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hz.le]

/-- `ζ`, `φ` are determined by `LGAiry`. -/
theorem LGAiry.unique {t ζ f ζ' f' : ℂ} (h : LGAiry t ζ f) (h' : LGAiry t ζ' f') : ζ = ζ' ∧ f = f' := by
  have hπ := Real.pi_pos
  have e1 : cexp (log ζ * (3 / 2)) = cexp (log ζ' * (3 / 2)) := by
    have := h.xi.trans h'.xi.symm
    rw [cpow_def_of_ne_zero h.ζ_ne, cpow_def_of_ne_zero h'.ζ_ne] at this
    exact mul_left_cancel₀ (by norm_num) this
  have e2 : log ζ * (3 / 2) = log ζ' * (3 / 2) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
    have h3 := congrArg im hn
    have him (z : ℂ) : (log z * (3 / 2)).im = 3 / 2 * arg z := by rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im, mul_comm]
    have h4 : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by rw [show (n : ℂ) * (2 * π * I) = ((n * (2 * π) : ℝ) : ℂ) * I by push_cast; ring]; simp
    rw [add_im, him, him, h4] at h3
    have a1 := h.arg_nonneg; have a2 := h'.arg_nonneg; have a3 := arg_le_pi ζ; have a4 := arg_le_pi ζ'
    have n0 : n = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h5 | h5
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
    rw [hn, n0]; simp
  have e3 : log ζ = log ζ' := mul_right_cancel₀ (by norm_num) e2
  have e4 : ζ = ζ' := by rw [← Complex.exp_log h.ζ_ne, e3, Complex.exp_log h'.ζ_ne]
  exact ⟨e4, mul_right_cancel₀ h.ρ_ne (by rw [h.rho, h'.rho, e4])⟩

/-- `pcfζc 1 = 0`, `pcfφc 1 = 2^{−1/6}`. -/
theorem pcfζc_one : pcfζc 1 = (pcfζ 1 : ℝ) ∧ pcfφc 1 = (pcfφ 1 : ℝ) := by
  have hK : lgKf 1 = ((2 / 3 * √2 : ℝ) : ℂ) := by
    have h : ∀ v ∈ uIcc (0 : ℝ) 1, 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * ((1 : ℂ) - 1)) ^ (1 / 2 : ℂ) = ((2 * √2 * v ^ 2 : ℝ) : ℂ) := fun v _ => by
      rw [sub_self, mul_zero, add_zero, show (2 : ℂ) ^ (1 / 2 : ℂ) = (√2 : ℝ) by simpa using two_cpow_half_int 1]; push_cast; ring
    rw [lgKf, intervalIntegral.integral_congr h, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, integral_pow]; congr 1; norm_num; ring
  have hκ : lgκf 1 = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [lgκf, hK, show (3 / 2 : ℂ) * ((2 / 3 * √2 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) by push_cast; ring, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]; norm_num
  refine ⟨by rw [pcfζc, sub_self, zero_mul, pcfζ_one, ofReal_zero], ?_⟩
  rw [pcfφc, hκ, pcfφ, ite_eq_left rfl, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_div, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity)]
  congr 1
  nth_rw 2 [← Real.rpow_one 2]
  rw [← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le]; norm_num

/-! ### 12.10.43 -/

/-- **DLMF 12.10.43**: `αₘ = (2m + 1)(2m + 3)⋯(6m − 1)/(m!144ᵐ)`, `βₘ = −((6m + 1)/(6m − 1))αₘ`. -/
noncomputable def pcfα (m : ℕ) : ℝ := (∏ j ∈ Finset.range (2 * m), (2 * (m : ℝ) + 1 + 2 * j)) / (m ! * 144 ^ m)
noncomputable def pcfβ (m : ℕ) : ℝ := -((6 * m + 1) / (6 * m - 1)) * pcfα m

theorem pcfα_eq (m : ℕ) : pcfα m = (3 / 2) ^ m * airyU m ∧ pcfβ m = (3 / 2) ^ m * airyV m := by
  have h1 : pcfα m = (3 / 2) ^ m * airyU m := by
    rcases m with _ | k
    · simp [pcfα, airyU]
    · have hp (a n : ℕ) : (∏ j ∈ Finset.range n, ((a : ℝ) + 2 + 2 * j)) * (a‼ : ℕ) = ((a + 2 * n)‼ : ℕ) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, show a + 2 * (n + 1) = a + 2 * n + 2 by ring, Nat.doubleFactorial_add_two, Nat.cast_mul, ← ih]; push_cast; ring
      have h2 := hp (2 * k + 1) (2 * (k + 1))
      have h3 : ((2 * k + 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
      have h4 : ((k + 1)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      rw [(dlmf_9_7_2 k).1, pcfα, show (6 * k + 5) = 2 * k + 1 + 2 * (2 * (k + 1)) by ring, ← h2, mul_div_cancel_right₀ _ h3]
      have e : ∏ j ∈ Finset.range (2 * (k + 1)), (2 * ((k + 1 : ℕ) : ℝ) + 1 + 2 * j) = ∏ j ∈ Finset.range (2 * (k + 1)), (((2 * k + 1 : ℕ) : ℝ) + 2 + 2 * j) :=
        Finset.prod_congr rfl fun j _ => by push_cast; ring
      rw [e, show (216 : ℝ) = 144 * (3 / 2) by norm_num, mul_pow]
      field_simp
  refine ⟨h1, ?_⟩
  rw [pcfβ, h1, airyV]
  have h2 : (6 * (m : ℝ) - 1) ≠ 0 := fun h => by
    have : (6 * m : ℝ) = 1 := by linarith
    have : 6 * m = 1 := by exact_mod_cast this
    omega
  have h3 : (1 - 6 * (m : ℝ)) ≠ 0 := fun h => h2 (by linarith)
  field_simp; ring

/-! ### 12.10.42, 12.10.46 -/

/-- `∑_{m≤N}cₘφ^{6(N−m)}P_{N−m}(t)`. -/
noncomputable def pcfSfm (c : ℕ → ℝ) (P : ℕ → ℚ[X]) (N : ℕ) (t : ℝ) : ℝ := ∑ m ∈ Finset.range (N + 1), c m * pcfφ t ^ (6 * (N - m)) * aeval t (P (N - m))
/-- **DLMF 12.10.42**: `Aₛ(ζ) = ζ^{−3s}∑_{m=0}^{2s}βₘφ^{6(2s−m)}u_{2s−m}(t)`, `Bₛ(ζ) = −ζ^{−3s−2}∑_{m=0}^{2s+1}αₘφ^{6(2s−m+1)}u_{2s−m+1}(t)`. -/
noncomputable def pcfAfm (s : ℕ) (t : ℝ) : ℝ := (pcfζ t ^ (3 * s))⁻¹ * pcfSfm pcfβ pcfuP (2 * s) t
noncomputable def pcfBfm (s : ℕ) (t : ℝ) : ℝ := -(pcfζ t ^ (3 * s + 2))⁻¹ * pcfSfm pcfα pcfuP (2 * s + 1) t
/-- **DLMF 12.10.46**: `ζCₛ(ζ) = −ζ^{−3s}∑_{m=0}^{2s+1}βₘφ^{6(2s−m+1)}v_{2s−m+1}(t)`, `Dₛ(ζ) = ζ^{−3s}∑_{m=0}^{2s}αₘφ^{6(2s−m)}v_{2s−m}(t)`. -/
noncomputable def pcfCfm (s : ℕ) (t : ℝ) : ℝ := -(pcfζ t ^ (3 * s + 1))⁻¹ * pcfSfm pcfβ pcfvP (2 * s + 1) t
noncomputable def pcfDfm (s : ℕ) (t : ℝ) : ℝ := (pcfζ t ^ (3 * s))⁻¹ * pcfSfm pcfα pcfvP (2 * s) t

/-- The coefficients of `Section10AiryExact` are those of 12.10.42, 12.10.46. -/
theorem pcf_coeff_eq {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) (s : ℕ) : pcfcoA s t = (pcfAfm s t : ℝ) ∧ -pcfcoB s t / (pcfφ t * lgρ 1 t) ^ 2 = (pcfBfm s t : ℝ) ∧
    -(pcfφ t * lgρ 1 t) ^ 2 * pcfcoC s t = (pcfCfm s t : ℝ) ∧ pcfcoD s t = (pcfDfm s t : ℝ) := by
  have hL := (lgAiry_real h1 ht).1
  set w : ℂ := pcfφ t * lgρ 1 t with hw
  have hw0 : w ≠ 0 := mul_ne_zero hL.φ_ne hL.ρ_ne
  have hφ : (pcfφ t : ℂ) = w / lgρ 1 t := by rw [hw, mul_div_cancel_right₀ _ hL.ρ_ne]
  have hζ : (pcfζ t : ℂ) = w ^ 4 := by rw [hw, hL.rho, ← cpow_nat_mul]; norm_num
  have hξ : lgξ 1 t = 2 / 3 * w ^ 6 := by
    rw [← hL.xi, hw, hL.rho, ← cpow_nat_mul]; congr 2; norm_num
  have hr0 : lgr 1 (t : ℂ) ≠ 0 := by rw [← lgρ_sq]; exact pow_ne_zero 2 hL.ρ_ne
  have hr2 : lgr 1 (t : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := lgr_sq 1 t
  have key (c : ℕ → ℝ) (d : ℕ → ℝ) (P : ℕ → ℚ[X]) (Q : ℕ → ℂ) (hc : ∀ m, c m = (3 / 2) ^ m * d m) (hQ : ∀ s, aeval (t : ℂ) (P s) = lgr 1 t ^ (3 * s) * Q s) (N : ℕ) :
      lgConv Q (fun m => (d m : ℂ) / lgξ 1 t ^ m) N = (w ^ (6 * N))⁻¹ * (pcfSfm c P N t : ℝ) := by
    rw [lgConv, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pcfSfm, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm'
    rw [Nat.add_sub_cancel_left]
    simp only [Prod.swap_prod_mk]
    rw [ofReal_mul, ofReal_mul, ofReal_pow, ← aeval_ofReal', hQ k, hc m, hφ, hξ, ← lgρ_sq]
    have := hL.ρ_ne
    push_cast
    rw [show 6 * (m + k) = 6 * m + 6 * k by ring, pow_add w, div_pow, mul_pow (2 / 3 : ℂ), ← pow_mul w, div_pow, ← pow_mul (lgρ 1 (t : ℂ)), show 2 * (3 * k) = 6 * k by ring]
    field_simp
    rw [div_pow]; have := pow_ne_zero (6 * k) hL.ρ_ne; field_simp
  have hu (s : ℕ) : aeval (t : ℂ) (pcfuP s) = lgr 1 t ^ (3 * s) * lgcQ t s := pcfuP_aeval s hr2 hr0
  have hv (s : ℕ) : aeval (t : ℂ) (pcfvP s) = lgr 1 t ^ (3 * s) * lgcV t s := pcfvP_aeval s hr2 hr0
  have k1 := key pcfβ airyV pcfuP (lgcQ t) (fun m => (pcfα_eq m).2) hu (2 * s)
  have k2 := key pcfα airyU pcfuP (lgcQ t) (fun m => (pcfα_eq m).1) hu (2 * s + 1)
  have k3 := key pcfβ airyV pcfvP (lgcV t) (fun m => (pcfα_eq m).2) hv (2 * s + 1)
  have k4 := key pcfα airyU pcfvP (lgcV t) (fun m => (pcfα_eq m).1) hv (2 * s)
  have hpow (j : ℕ) : ((pcfζ t ^ j : ℝ) : ℂ) = w ^ (4 * j) := by rw [ofReal_pow, hζ, pow_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine k1.trans ?_
    rw [pcfAfm, ofReal_mul, ofReal_inv, hpow]; congr 2; ring
  · refine (congrArg (fun z => -z / w ^ 2) k2).trans ?_
    rw [pcfBfm, ofReal_mul, ofReal_neg, ofReal_inv, hpow, show 4 * (3 * s + 2) = 6 * (2 * s + 1) + 2 by ring, pow_add]; field_simp
  · refine (congrArg (fun z => -w ^ 2 * z) k3).trans ?_
    rw [pcfCfm, ofReal_mul, ofReal_neg, ofReal_inv, hpow, show 6 * (2 * s + 1) = 4 * (3 * s + 1) + 2 by ring, pow_add]; field_simp
  · refine k4.trans ?_
    rw [pcfDfm, ofReal_mul, ofReal_inv, hpow]; congr 2; ring

end Azurite.DLMF
