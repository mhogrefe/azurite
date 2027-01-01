/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section11LaplaceAsymp
public import Azurite.Texts.DLMF.Chapter9.Section12Series
public import Azurite.Texts.DLMF.Chapter11.Section11LargeMain

@[expose] public section

/-!
# `𝐀_{−ν}(ν)` and `𝐀_{−ν}′(ν)` for large `ν` (for DLMF 11.11.16, 11.11.17)

`angT0 L = 𝐀_{−ν}(ν)`, `angT1 L = −𝐀_{−ν}′(ν) = (1/π)∫₀^∞ sinh t·e^{−ν(sinh t − t)}dt`, `ν = e^L` on the log surface. Both have expansions in powers of `ν^{−1/3}`,
uniformly for `|ph ν| ≤ 2π − δ` (`angT_expansion`):

* real `ν`: Laplace's method 2.3.15 with `μ = 3` (`angT0_real`, `angT1_real`); the first coefficients are those of `Hi(0)`, `Hi′(0)`, the second ones vanish;
* boundedness on single rays `ph ν = −b`, `0 ≤ b < 2π`, `b ≠ ½π, π`, by polygonal paths with `ℜ(ν(sinh t − t)) ≥ 0` (`exists_transPath`);
* interpolation (`IsLogExp.extend_neg`), five times.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### Taylor expansions -/

theorem taylor_unit_remainder_le {c : ℕ → ℝ} (hc : ∀ m, |c m| ≤ 1) {f u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1 / 2) (hs : HasSum (fun m => c m * u ^ m) f) (N : ℕ) :
    |f - ∑ m ∈ Finset.range N, c m * u ^ m| ≤ 2 * u ^ N := by
  have h2 := (hasSum_nat_add_iff' N).2 hs
  have h3 : HasSum (fun m : ℕ => u ^ N * u ^ m) (u ^ N * (1 - u)⁻¹) := (hasSum_geometric_of_lt_one h0.le (by linarith)).mul_left _
  have h4 := h2.norm_le_of_bounded h3 fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 _), pow_add, mul_comm (u ^ m)]
    exact mul_le_of_le_one_left (by positivity) (hc _)
  rw [Real.norm_eq_abs] at h4
  refine h4.trans ?_
  have h5 : (1 - u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  rw [mul_comm]; gcongr

/-- Taylor coefficients of `sinh`. -/
noncomputable def sinhCoeff (m : ℕ) : ℝ := if m % 2 = 1 then 1 / (m ! : ℝ) else 0
/-- Taylor coefficients of `cosh`. -/
noncomputable def coshCoeff (m : ℕ) : ℝ := if m % 2 = 0 then 1 / (m ! : ℝ) else 0

theorem abs_one_div_factorial_le (m : ℕ) : |1 / (m ! : ℝ)| ≤ 1 := by
  have : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 m.factorial_ne_zero
  rw [abs_of_pos (by positivity), div_le_one (by positivity)]; exact this

theorem abs_sinhCoeff_le (m : ℕ) : |sinhCoeff m| ≤ 1 := by unfold sinhCoeff; split_ifs; exacts [abs_one_div_factorial_le m, by simp]
theorem abs_coshCoeff_le (m : ℕ) : |coshCoeff m| ≤ 1 := by unfold coshCoeff; split_ifs; exacts [abs_one_div_factorial_le m, by simp]

theorem hasSum_sinhCoeff (u : ℝ) : HasSum (fun m => sinhCoeff m * u ^ m) (Real.sinh u) := by
  have hinj : Function.Injective fun n : ℕ => 2 * n + 1 := fun a b h => by simpa using h
  refine (hinj.hasSum_iff fun m hm => ?_).1 ((Real.hasSum_sinh u).congr_fun fun n => ?_)
  · have : ¬ m % 2 = 1 := fun h => hm ⟨m / 2, by simp only; omega⟩
    rw [sinhCoeff, ite_eq_right this, zero_mul]
  · simp only [Function.comp, sinhCoeff]; rw [ite_eq_left (by omega)]; ring

theorem hasSum_coshCoeff (u : ℝ) : HasSum (fun m => coshCoeff m * u ^ m) (Real.cosh u) := by
  have hinj : Function.Injective fun n : ℕ => 2 * n := fun a b h => by simpa using h
  refine (hinj.hasSum_iff fun m hm => ?_).1 ((Real.hasSum_cosh u).congr_fun fun n => ?_)
  · have : ¬ m % 2 = 0 := fun h => hm ⟨m / 2, by simp only; omega⟩
    rw [coshCoeff, ite_eq_right this, zero_mul]
  · simp only [Function.comp, coshCoeff]; rw [ite_eq_left (by omega)]; ring

/-- Real expansions as complex ones. -/
theorem isGenAsymp_ofReal {l : Filter ℝ} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {fs : ℕ → ℝ → ℝ} (h : IsGenAsympExpansionDLMF l g f fs) :
    IsGenAsympExpansionDLMF l (fun s t => ((g s t : ℝ) : ℂ)) (fun t => ((f t : ℝ) : ℂ)) (fun s t => ((fs s t : ℝ) : ℂ)) := by
  refine ⟨fun s => ?_, fun n => ?_⟩
  · have h1 := (Complex.continuous_ofReal.tendsto 0).comp (h.1 s)
    rw [Complex.ofReal_zero] at h1
    refine h1.congr fun t => ?_
    simp only [Function.comp]; push_cast; rfl
  · obtain ⟨C, hC⟩ := h.2 n
    rw [eventually_map] at hC
    refine ⟨C, eventually_map.2 (hC.mono fun t ht => ?_)⟩
    refine le_trans (le_of_eq ?_) ht
    beta_reduce
    rw [← ofReal_sum, ← ofReal_sub, ← ofReal_div, norm_real]

/-! ### Real `ν` -/

/-- `p(t) = sinh t − t = ∑ p_s t^{s+3}`. -/
noncomputable def transPs (s : ℕ) : ℝ := sinhCoeff (s + 3)

theorem transPs_values : transPs 0 = 1 / 6 ∧ transPs 1 = 0 := by
  constructor
  · rw [transPs, sinhCoeff, ite_eq_left (by norm_num)]; norm_num [Nat.factorial]
  · rw [transPs, sinhCoeff, ite_eq_right (by norm_num)]

theorem trans_hp : IsGenAsympExpansionDLMF (𝓝[>] (0 : ℝ)) (fun s t => (t - 0) ^ ((s : ℝ) + 3)) (fun t => (Real.sinh t - t) - (Real.sinh 0 - 0))
    (fun s t => transPs s * (t - 0) ^ ((s : ℝ) + 3)) := by
  refine isGenAsymp_real_of_bound (e := fun s => (s : ℝ) + 3) (fun s => by push_cast; ring) fun n => ⟨2, 1 / 2, by norm_num, fun u h0 h1 => ?_⟩
  have h := taylor_unit_remainder_le abs_sinhCoeff_le h0 h1.le (hasSum_sinhCoeff u) (n + 3)
  have e : ∀ s : ℕ, u ^ ((s : ℝ) + 3) = u ^ (s + 3) := fun s => by rw [← Real.rpow_natCast]; push_cast; rfl
  simp only [e]
  rw [add_comm n 3, Finset.sum_range_add] at h
  have e2 : ∑ m ∈ Finset.range 3, sinhCoeff m * u ^ m = u := by simp [Finset.sum_range_succ, sinhCoeff]
  rw [e2] at h
  simp only [zero_add, Real.sinh_zero, sub_zero]
  rw [show n + 3 = 3 + n by ring, sub_sub]
  convert h using 4
  exact Finset.sum_congr rfl fun s _ => by rw [transPs, add_comm s 3]

theorem trans_hp' : IsGenAsympExpansionDLMF (𝓝[>] (0 : ℝ)) (fun s t => (t - 0) ^ ((s : ℝ) + 3 - 1)) (fun t => Real.cosh t - 1)
    (fun s t => ((s : ℝ) + 3) * transPs s * (t - 0) ^ ((s : ℝ) + 3 - 1)) := by
  refine isGenAsymp_real_of_bound (e := fun s => (s : ℝ) + 3 - 1) (cs := fun s => ((s : ℝ) + 3) * transPs s) (fun s => by push_cast; ring) fun n =>
    ⟨2, 1 / 2, by norm_num, fun u h0 h1 => ?_⟩
  have h := taylor_unit_remainder_le abs_coshCoeff_le h0 h1.le (hasSum_coshCoeff u) (n + 2)
  have e : ∀ s : ℕ, u ^ ((s : ℝ) + 3 - 1) = u ^ (s + 2) := fun s => by rw [← Real.rpow_natCast]; push_cast; congr 1; ring
  simp only [e]
  rw [add_comm n 2, Finset.sum_range_add] at h
  have e2 : ∑ m ∈ Finset.range 2, coshCoeff m * u ^ m = 1 := by simp [Finset.sum_range_succ, coshCoeff]
  rw [e2] at h
  simp only [zero_add]
  rw [show n + 2 = 2 + n by ring, sub_sub]
  convert h using 4
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [transPs, sinhCoeff, coshCoeff, add_comm s 2]
  by_cases hs : s % 2 = 0
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show s + 3 = (2 + s) + 1 by ring, Nat.factorial_succ]
    have : ((2 + s)! : ℝ) ≠ 0 := by positivity
    have : (s : ℝ) + 3 ≠ 0 := by positivity
    push_cast; field_simp; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring

theorem trans_hq_sinh : IsGenAsympExpansionDLMF (𝓝[>] (0 : ℝ)) (fun s t => (((t - 0) ^ ((s : ℝ) + 2 - 1) : ℝ) : ℂ)) (fun t => ((Real.sinh t : ℝ) : ℂ))
    (fun s t => ((sinhCoeff (s + 1) : ℝ) : ℂ) * (((t - 0) ^ ((s : ℝ) + 2 - 1) : ℝ) : ℂ)) := by
  have h : IsGenAsympExpansionDLMF (𝓝[>] (0 : ℝ)) (fun s t => (t - 0) ^ ((s : ℝ) + 2 - 1)) Real.sinh (fun s t => sinhCoeff (s + 1) * (t - 0) ^ ((s : ℝ) + 2 - 1)) := by
    refine isGenAsymp_real_of_bound (e := fun s => (s : ℝ) + 2 - 1) (cs := fun s => sinhCoeff (s + 1)) (fun s => by push_cast; ring) fun n => ⟨2, 1 / 2, by norm_num, fun u h0 h1 => ?_⟩
    have h := taylor_unit_remainder_le abs_sinhCoeff_le h0 h1.le (hasSum_sinhCoeff u) (n + 1)
    have e : ∀ s : ℕ, u ^ ((s : ℝ) + 2 - 1) = u ^ (s + 1) := fun s => by rw [← Real.rpow_natCast]; push_cast; congr 1; ring
    simp only [e, zero_add]
    rwa [Finset.sum_range_succ', sinhCoeff, ite_eq_right (by norm_num), zero_mul, add_zero] at h
  have h2 := isGenAsymp_ofReal h
  simpa only [ofReal_mul] using h2

/-- Laplace's method for `∫₀^∞ q(t)e^{−x(sinh t − t)}dt`. -/
theorem trans_laplace {q : ℝ → ℂ} {qs : ℕ → ℂ} {lam : ℝ} (hlam : 0 < lam) (hqc : Continuous q) (hqb : ∀ t : ℝ, 0 ≤ t → ‖q t‖ ≤ Real.exp t)
    (hq : IsGenAsympExpansionDLMF (𝓝[>] (0 : ℝ)) (fun s t => (((t - 0) ^ ((s : ℝ) + lam - 1) : ℝ) : ℂ)) q (fun s t => qs s * (((t - 0) ^ ((s : ℝ) + lam - 1) : ℝ) : ℂ))) (n : ℕ) :
    ∃ C R : ℝ, ∀ x : ℝ, R ≤ x → 0 < x → ‖(∫ t in Ioi (0 : ℝ), (Real.exp (-(x * (Real.sinh t - t))) : ℂ) * q t) -
      ∑ s ∈ Finset.range n, (Real.Gamma (watsonExp lam 3 s) : ℂ) * laplaceMethodCoeff transPs qs lam 3 s * ((x ^ (-watsonExp lam 3 s) : ℝ) : ℂ)‖ ≤ C * x ^ (-watsonExp lam 3 n) := by
  have h := dlmf_2_3_15 (p := fun t => Real.sinh t - t) (p' := fun t => Real.cosh t - 1) (q := q) (S := Ioi 0) (a := 0) (lam := lam) (μ := 3) (x₀ := 1) (ps := transPs) (qs := qs)
    hlam three_pos (by rw [transPs_values.1]; norm_num) measurableSet_Ioi subset_rfl ⟨1, one_pos, Ioo_subset_Ioi_self⟩
    ⟨1, one_pos, fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t), (by fun_prop : Continuous fun t : ℝ => Real.cosh t - 1).continuousOn, hqc.continuousOn⟩
    (fun δ hδ => ⟨δ ^ 3 / 6, by positivity, fun t ht hδt => by
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      have h1 := sinh_ge_cubic ht0
      have h2 : δ ^ 3 ≤ t ^ 3 := by gcongr; linarith
      simp only [Real.sinh_zero, sub_zero, zero_add]; linarith⟩) trans_hp trans_hp' hq (fun x hx => by
      refine (integrableOn_exp_mul_sub_sinh (x + 1) (by linarith : 0 < x)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ Real.exp (-(x * (Real.sinh t - t))) * Real.exp t := by gcongr; exact hqb t (le_of_lt ht)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring)
  have h2 := h.2 n
  simp only [Real.sinh_zero, sub_zero, mul_zero, neg_zero, Real.exp_zero, ofReal_one, one_mul] at h2
  obtain ⟨C, hC⟩ := h2
  rw [eventually_map] at hC
  obtain ⟨R, hR⟩ := eventually_atTop.1 hC
  refine ⟨C, R, fun x hx hx0 => ?_⟩
  have h3 := hR x hx
  have h4 : 0 < x ^ (-watsonExp lam 3 n) := Real.rpow_pos_of_pos hx0 _
  rwa [norm_div, norm_real, Real.norm_of_nonneg h4.le, div_le_iff₀ h4] at h3

/-- An expansion for large real `ν` of a function of controlled growth. -/
theorem isLogExp_real {h : ℂ → ℂ} {c : ℕ → ℂ} {ξ : ℝ} (hξ : 0 < ξ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ L : ℂ, 0 ≤ L.re → L.im = 0 → ‖h L‖ ≤ A * Real.exp (B * Real.exp L.re))
    (H : ∀ n : ℕ, ∃ C R : ℝ, ∀ x : ℝ, R ≤ x → 0 ≤ x → ‖h x - ∑ k ∈ Finset.range n, c k * cexp (-((k * ξ : ℝ) : ℂ) * x)‖ ≤ C * Real.exp (-(n * ξ) * x)) : IsLogExp h c ξ 0 0 := by
  intro n
  obtain ⟨C, R, hC⟩ := H n
  set σ := ∑ k ∈ Finset.range n, ‖c k‖
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set R' := max R 0
  refine ⟨|C| + (A * Real.exp (B * Real.exp R') + σ) * Real.exp (n * ξ * R'), by positivity, fun L h0 h1 h2 => ?_⟩
  have hL : L = (L.re : ℂ) := Complex.ext (by simp) (by simpa using le_antisymm h2 h1)
  rcases le_total R' L.re with h3 | h3
  · have h4 := hC L.re ((le_max_left _ _).trans h3) h0
    rw [← hL] at h4
    refine h4.trans ?_
    gcongr
    have : 0 ≤ (A * Real.exp (B * Real.exp R') + σ) * Real.exp (n * ξ * R') := by positivity
    linarith [le_abs_self C]
  · have h4 : ‖h L‖ ≤ A * Real.exp (B * Real.exp R') := (hg L h0 (le_antisymm h2 h1)).trans (by gcongr)
    have h5 : ‖∑ k ∈ Finset.range n, c k * cexp (-((k * ξ : ℝ) : ℂ) * L)‖ ≤ σ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_logExp_term]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ k * ξ * L.re := by positivity
      linarith
    refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans ?_)
    have h6 : 1 ≤ Real.exp (n * ξ * R') * Real.exp (-(n * ξ) * L.re) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have : n * ξ * L.re ≤ n * ξ * R' := by gcongr
      linarith
    have h7 : 0 ≤ A * Real.exp (B * Real.exp R') + σ := by positivity
    calc _ ≤ (A * Real.exp (B * Real.exp R') + σ) * (Real.exp (n * ξ * R') * Real.exp (-(n * ξ) * L.re)) := le_mul_of_one_le_right h7 h6
      _ ≤ _ := by have : 0 ≤ |C| * Real.exp (-(n * ξ) * L.re) := by positivity
                  linarith

/-! ### The two functions -/

/-- `𝐀_{−ν}(ν)`, `ν = e^L`. -/
noncomputable def angT0 (L : ℂ) : ℂ := angerAL (-cexp L) L

/-- `½(𝐀_{−ν−1}(ν) − 𝐀_{−ν+1}(ν)) = −𝐀_{−ν}′(ν)`. -/
noncomputable def angT1 (L : ℂ) : ℂ := 1 / 2 * (angerAL (-cexp L - 1) L - angerAL (-cexp L + 1) L)

theorem differentiable_angT0 : Differentiable ℂ angT0 := differentiable_angerAL (by fun_prop) differentiable_id
theorem differentiable_angT1 : Differentiable ℂ angT1 :=
  ((differentiable_angerAL (by fun_prop) differentiable_id).sub (differentiable_angerAL (by fun_prop) differentiable_id)).const_mul _

theorem angT0_conj (L : ℂ) : angT0 (conj L) = conj (angT0 L) := by
  rw [angT0, angT0, ← angerAL_conj, map_neg, Complex.exp_conj]

theorem angT1_conj (L : ℂ) : angT1 (conj L) = conj (angT1 L) := by
  simp only [angT1, map_mul, map_sub, map_div₀, map_one, map_ofNat, ← angerAL_conj, map_neg, map_add, Complex.exp_conj]

theorem exists_angerAL_shift_growth {Y : ℝ} (hY : 0 ≤ Y) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (L : ℂ) (ε : ℝ), |ε| ≤ 1 → 0 ≤ L.re → |L.im| ≤ Y →
    ‖angerAL (-cexp L + ε) L‖ ≤ A * Real.exp (B * Real.exp L.re) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_angerAL_growth (κ₁ := 1 / 2) (κ₂ := 1) (by norm_num) zero_le_one hY
  refine ⟨A, 2 * B, hA, by positivity, fun L ε hε h0 h1 => ?_⟩
  have hE : 1 ≤ Real.exp L.re := Real.one_le_exp h0
  have h2 := h (-cexp L + ε) L (Real.exp L.re + 1) (by linarith) (by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, Complex.norm_exp, norm_real, Real.norm_eq_abs]; linarith) (by linarith) (by linarith) h1
  refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
  nlinarith

theorem exists_angT_growth {Y : ℝ} (hY : 0 ≤ Y) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ L : ℂ, 0 ≤ L.re → |L.im| ≤ Y →
    ‖angT0 L‖ ≤ A * Real.exp (B * Real.exp L.re) ∧ ‖angT1 L‖ ≤ A * Real.exp (B * Real.exp L.re) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_angerAL_shift_growth hY
  refine ⟨A, B, hA, hB, fun L h0 h1 => ⟨?_, ?_⟩⟩
  · have := h L 0 (by simp) h0 h1
    rwa [ofReal_zero, add_zero] at this
  · have a1 := h L 1 (by simp) h0 h1
    have a2 := h L (-1) (by simp) h0 h1
    rw [ofReal_one] at a1
    rw [ofReal_neg, ofReal_one, ← sub_eq_add_neg] at a2
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [angT1, norm_mul, hh]
    linarith [norm_sub_le (angerAL (-cexp L - 1) L) (angerAL (-cexp L + 1) L)]

/-- On the real axis both functions are Laplace integrals. -/
theorem angT_real_eq (x : ℝ) : angT0 x = 1 / π * ∫ t in Ioi (0 : ℝ), (Real.exp (-(Real.exp x * (Real.sinh t - t))) : ℂ) * 1 ∧
    angT1 x = 1 / π * ∫ t in Ioi (0 : ℝ), (Real.exp (-(Real.exp x * (Real.sinh t - t))) : ℂ) * ((Real.sinh t : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have key : ∀ n : ℂ, angerAL n x = 1 / π * ∫ t in Ioi (0 : ℝ), angerInt n (cexp x) t := fun n => by
    obtain ⟨G, hG⟩ := exists_angerPrim n (cexp x)
    have h := angerAL_eq_path hG (p := 0) le_rfl (by simp [hπ])
    rw [sub_self, zero_add] at h
    simp only [zero_add] at h
    rw [← h]; field_simp
  have hI : ∀ n : ℂ, IntegrableOn (fun t : ℝ => angerInt n (cexp x) t) (Ioi 0) := fun n => by
    have := integrableOn_angerInt n (x : ℂ) (p := 0) le_rfl (by simp [hπ])
    simpa only [zero_add] using this
  constructor
  · rw [angT0, key]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [angerInt]; push_cast; rw [mul_one]; congr 1; ring
  · rw [angT1, key, key, ← mul_sub, ← integral_sub (hI _) (hI _), mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [angerInt]; push_cast
    rw [show -((-cexp x - 1) * (t : ℂ)) - cexp x * sinh t = -(cexp x * (sinh t - t)) + t by ring,
      show -((-cexp x + 1) * (t : ℂ)) - cexp x * sinh t = -(cexp x * (sinh t - t)) + -t by ring, Complex.exp_add, Complex.exp_add, Complex.sinh]
    ring

/-- Coefficients of `ν^{−k/3}`: the shift by `λ` of the Laplace coefficients. -/
noncomputable def transLapC (qs : ℕ → ℂ) (m : ℕ) (k : ℕ) : ℂ :=
  if k < m then 0 else 1 / π * ((Real.Gamma (watsonExp m 3 (k - m)) : ℂ) * laplaceMethodCoeff transPs qs m 3 (k - m))

theorem trans_logExp {h : ℂ → ℂ} {q : ℝ → ℂ} {qs : ℕ → ℂ} {m : ℕ} (hm : 0 < m) (hqc : Continuous q) (hqb : ∀ t : ℝ, 0 ≤ t → ‖q t‖ ≤ Real.exp t)
    (hq : IsGenAsympExpansionDLMF (𝓝[>] (0 : ℝ)) (fun s t => (((t - 0) ^ ((s : ℝ) + m - 1) : ℝ) : ℂ)) q (fun s t => qs s * (((t - 0) ^ ((s : ℝ) + m - 1) : ℝ) : ℂ)))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ L : ℂ, 0 ≤ L.re → L.im = 0 → ‖h L‖ ≤ A * Real.exp (B * Real.exp L.re))
    (hh : ∀ x : ℝ, h x = 1 / π * ∫ t in Ioi (0 : ℝ), (Real.exp (-(Real.exp x * (Real.sinh t - t))) : ℂ) * q t) : IsLogExp h (transLapC qs m) (1 / 3) 0 0 := by
  refine isLogExp_real (by norm_num) hA hB hg fun n => ?_
  obtain ⟨C, R, hC⟩ := trans_laplace (by exact_mod_cast hm : (0 : ℝ) < m) hqc hqb hq (n - m)
  refine ⟨|C|, Real.log (max R 1), fun x hx h0 => ?_⟩
  have hxR : R ≤ Real.exp x := by
    refine (le_max_left R 1).trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_right R 1))]; exact Real.exp_le_exp.2 hx
  have h1 := hC (Real.exp x) hxR (Real.exp_pos x)
  have hpow : ∀ s : ℕ, (Real.exp x) ^ (-watsonExp m 3 s) = Real.exp (-(((s + m : ℕ) : ℝ) * (1 / 3)) * x) := fun s => by
    rw [← Real.exp_mul, watsonExp]; congr 1; push_cast; ring
  have hsum : ∑ k ∈ Finset.range n, transLapC qs m k * cexp (-((k * (1 / 3) : ℝ) : ℂ) * x) =
      1 / π * ∑ s ∈ Finset.range (n - m), (Real.Gamma (watsonExp m 3 s) : ℂ) * laplaceMethodCoeff transPs qs m 3 s * (((Real.exp x) ^ (-watsonExp m 3 s) : ℝ) : ℂ) := by
    have hterm : ∀ s : ℕ, transLapC qs m (m + s) * cexp (-(((m + s : ℕ) * (1 / 3) : ℝ) : ℂ) * x) =
        1 / π * ((Real.Gamma (watsonExp m 3 s) : ℂ) * laplaceMethodCoeff transPs qs m 3 s * (((Real.exp x) ^ (-watsonExp m 3 s) : ℝ) : ℂ)) := fun s => by
      rw [transLapC, ite_eq_right (by omega), Nat.add_sub_cancel_left, hpow, add_comm s m]; push_cast; ring
    rcases le_total m n with h2 | h2
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => by rw [transLapC, ite_eq_left (Finset.mem_range.1 hk), zero_mul]), zero_add, Nat.add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => hterm s
    · rw [Nat.sub_eq_zero_of_le h2, Finset.range_zero, Finset.sum_empty, mul_zero]
      exact Finset.sum_eq_zero fun k hk => by rw [transLapC, ite_eq_left (by have := Finset.mem_range.1 hk; omega), zero_mul]
  have hπn : ‖(1 / π : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  rw [hsum, hh, ← mul_sub, norm_mul]
  calc _ ≤ 1 * (C * (Real.exp x) ^ (-watsonExp m 3 (n - m))) := mul_le_mul hπn h1 (norm_nonneg _) zero_le_one
    _ ≤ |C| * Real.exp (-(((n - m + m : ℕ) : ℝ) * (1 / 3)) * x) := by rw [one_mul, hpow]; gcongr; exact le_abs_self C
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
        have : (n : ℝ) ≤ ((n - m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n - m + m)
        nlinarith [mul_le_mul_of_nonneg_right this h0]

theorem angT0_real : IsLogExp angT0 (transLapC laplaceQs 1) (1 / 3) 0 0 := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_angT_growth (Y := 0) le_rfl
  refine trans_logExp one_pos (q := fun _ => 1) continuous_const (fun t ht => by simpa using ht) ?_ hA hB (fun L h0 h1 => (h L h0 (by rw [h1, abs_zero])).1) fun x => (angT_real_eq x).1
  simpa only [Nat.cast_one] using isGenAsymp_one (a := 0)

theorem angT1_real : IsLogExp angT1 (transLapC (fun s => ((sinhCoeff (s + 1) : ℝ) : ℂ)) 2) (1 / 3) 0 0 := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_angT_growth (Y := 0) le_rfl
  refine trans_logExp two_pos (q := fun t => ((Real.sinh t : ℝ) : ℂ)) (by fun_prop) (fun t ht => ?_) ?_ hA hB (fun L h0 h1 => (h L h0 (by rw [h1, abs_zero])).2) fun x => (angT_real_eq x).2
  · rw [norm_real, Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 ht), Real.sinh_eq]
    have := Real.exp_pos t; have := Real.exp_pos (-t); linarith
  · simpa only [Nat.cast_ofNat] using trans_hq_sinh

end Azurite.DLMF
