/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Elem
public import Azurite.Texts.DLMF.Chapter12.Section10Gamma
public import Azurite.Texts.DLMF.Chapter12.Section14Connection

@[expose] public section

/-!
# DLMF §12.14(ix): the function `l(μ)`

`U(±½iμ², μt√2)` is `pcfLG c μ t` with `c = ∓i`. The functions `g(μ)`, `h(μ)` of §12.10(ii) are needed at `μe^{∓πi/4}`.

* `pcfGc c μ = Γ(½ + z)/(√(2π)e^{−z}z^z)`, `z = ½cμ²`, has the expansion 12.10.16 in powers of `1/z` for `c = ±i` too, and the identity between its coefficients and the numbers `Qₛ(1)` is
  the one known from `c = 1` (`lgQ_gamma_identity`). So `½(1 + pcfGc c μ)∑bˢQₛ(1)μ^{−2s} = 1 + O(μ^{−2n})`, `b = 1/c` (`exists_pcfgc_bound`).
* `pcfl μ` is `l(μ)`, **12.14.28** (`dlmf_12_14_28`), with `g(μe^{−πi/4})` the analytic continuation `pcfgC` of `g`; it has the expansion **12.14.29** with real coefficients, **12.14.30**
  (`dlmf_12_14_29`, `dlmf_12_14_30`), and is real up to a relative error `e^{−πμ²}` (`pcfl_conj_bound`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### Coefficients -/

/-- A polynomial that is `O(vⁿ)` as `v ↓ 0` has no terms below `vⁿ`. -/
theorem coeff_zero_of_bound_pos (n : ℕ) : ∀ {c : ℕ → ℝ} {C r : ℝ}, 0 < r → (∀ v : ℝ, 0 < v → v < r → |∑ k ∈ Finset.range n, c k * v ^ k| ≤ C * v ^ n) → ∀ k < n, c k = 0 := by
  induction n with
  | zero => intro c C r _ _ k hk; omega
  | succ n ih =>
    intro c C r hr h
    have hcont : Continuous fun v : ℝ => |∑ k ∈ Finset.range (n + 1), c k * v ^ k| := by fun_prop
    have h1 : Tendsto (fun v : ℝ => |∑ k ∈ Finset.range (n + 1), c k * v ^ k|) (𝓝[>] 0) (𝓝 |c 0|) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ => by simp), zero_add, pow_zero, mul_one] at this
    have h2 : Tendsto (fun v : ℝ => C * v ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun v : ℝ => C * v ^ (n + 1)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
    have h0 : c 0 = 0 := by
      have := le_of_tendsto_of_tendsto h1 h2 (by
        filter_upwards [Ioo_mem_nhdsGT hr] with v hv using h v hv.1 hv.2)
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    intro k hk
    rcases k with _ | k
    · exact h0
    · refine ih (c := fun k => c (k + 1)) (C := C) hr (fun v hv hvr => ?_) k (by omega)
      have h3 := h v hv hvr
      rw [Finset.sum_range_succ', h0, zero_mul, add_zero, show ∑ k ∈ Finset.range n, c (k + 1) * v ^ (k + 1) = v * ∑ k ∈ Finset.range n, c (k + 1) * v ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, abs_mul, abs_of_pos hv, pow_succ, ← mul_assoc, mul_comm _ v] at h3
      exact le_of_mul_le_mul_left h3 hv

/-- The coefficients of `½(1 + pcfGr)` in powers of `μ^{−2}`. -/
noncomputable def pcfgco (s : ℕ) : ℝ := if s = 0 then 1 else 1 / 2 * (2 ^ s * pcfγ s)

theorem pcfgco_sum (b : ℂ) {n : ℕ} (hn : n ≠ 0) (u : ℂ) : ∑ s ∈ Finset.range n, b ^ s * (pcfgco s : ℂ) / u ^ s = 1 / 2 * (1 + ∑ s ∈ Finset.range n, b ^ s * (2 ^ s * (pcfγ s : ℂ)) / u ^ s) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, Finset.sum_range_succ', Finset.sum_range_succ' (fun s => b ^ s * (2 ^ s * (pcfγ s : ℂ)) / u ^ s), dlmf_12_10_17.1]
  have : ∑ s ∈ Finset.range j, b ^ (s + 1) * (pcfgco (s + 1) : ℂ) / u ^ (s + 1) = 1 / 2 * ∑ s ∈ Finset.range j, b ^ (s + 1) * (2 ^ (s + 1) * (pcfγ (s + 1) : ℂ)) / u ^ (s + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pcfgco, ite_eq_right (Nat.succ_ne_zero s)]; push_cast; ring
  rw [this, pcfgco]; push_cast; simp; ring

/-- `∑_{i+j=s}(coefficient i of ½(1 + pcfGr))·Qⱼ(1) = δ_{s0}`. -/
theorem lgQ_gamma_identity (s : ℕ) : ∑ p ∈ Finset.antidiagonal s, pcfgco p.1 * (((lgQ p.2).eval 1 : ℚ) : ℝ) = if s = 0 then 1 else 0 := by
  set n := s + 1 with hn
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := exists_pcfGr_series n
  obtain ⟨C₂, u₂, hC₂, hu₂, h2⟩ := exists_lgG_bound (c := 1) (Or.inl rfl) n
  set A := ∑ i ∈ Finset.range n, ‖(pcfgco i : ℂ)‖
  set B := ∑ i ∈ Finset.range n, ‖(((lgQ i).eval 1 : ℚ) : ℂ)‖
  set d : ℕ → ℝ := fun s => ∑ p ∈ Finset.antidiagonal s, pcfgco p.1 * (((lgQ p.2).eval 1 : ℚ) : ℝ) with hd
  have key := coeff_zero_of_bound_pos n (c := fun k => d k - if k = 0 then 1 else 0) (C := n ^ 2 * (A * B) + 1 / 2 * C₁ * B + C₂) (r := (max u₁ u₂)⁻¹) (inv_pos.2 (by linarith [le_max_left u₁ u₂])) (fun v hv hvr => ?_) s (by omega)
  · exact sub_eq_zero.1 key
  · -- `v = μ^{−2}`
    set μ := √(v⁻¹) with hμ
    have hv' : 0 < v⁻¹ := inv_pos.2 hv
    have hμ0 : 0 < μ := Real.sqrt_pos.2 hv'
    have hμ2 : μ ^ 2 = v⁻¹ := Real.sq_sqrt hv'.le
    have hle : max u₁ u₂ ≤ μ ^ 2 := by rw [hμ2]; exact (le_inv_comm₀ (by linarith [le_max_left u₁ u₂]) hv).2 hvr.le
    have hu1 : 1 ≤ μ ^ 2 := hu₁.trans ((le_max_left _ _).trans hle)
    have k1 := (h1 μ hμ0 ((le_max_left _ _).trans hle)).1
    have k2 := h2 μ hμ0 ((le_max_right _ _).trans hle)
    have hpow (k : ℕ) : 1 / (((μ ^ 2 : ℝ) : ℂ)) ^ k = ((v ^ k : ℝ) : ℂ) := by rw [hμ2]; push_cast; rw [inv_pow, one_div, inv_inv]
    have k3 := trunc_mul_le (fun i => (pcfgco i : ℂ)) (fun i => (((lgQ i).eval 1 : ℚ) : ℂ)) n (A := A) (B := B) hu1
      (fun i hi => Finset.single_le_sum (f := fun i => ‖(pcfgco i : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hi))
      (fun i hi => Finset.single_le_sum (f := fun i => ‖(((lgQ i).eval 1 : ℚ) : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hi))
    set Gs := ∑ i ∈ Finset.range n, (pcfgco i : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ i with hGs
    have hL : ∑ i ∈ Finset.range n, (((lgQ i).eval 1 : ℚ) : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ i = lgL 1 n (μ ^ 2) := by simp [lgL]
    rw [hL] at k3
    have hGe : ‖(pcfgr 1 μ : ℂ) - Gs‖ ≤ 1 / 2 * (C₁ / (μ ^ 2) ^ n) := by
      have h3 := pcfgco_sum 1 (Nat.succ_ne_zero s) ((μ ^ 2 : ℝ) : ℂ)
      simp only [one_pow, one_mul] at h3
      have h4 : ∑ i ∈ Finset.range n, (2 : ℂ) ^ i * (pcfγ i : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ i = ((∑ s ∈ Finset.range n, pcfγ s / (1 / 2 * μ ^ 2) ^ s : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ0.ne'
        rw [mul_pow, one_div, inv_pow]; field_simp
      have h5 : (pcfgr 1 μ : ℂ) - Gs = ((1 / 2 * (pcfGr μ - ∑ s ∈ Finset.range n, pcfγ s / (1 / 2 * μ ^ 2) ^ s) : ℝ) : ℂ) := by
        rw [hGs, hn, h3, ← hn, h4, lgG_one]; push_cast; ring
      rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left k1 (by norm_num)
    have hLB : ‖lgL 1 n (μ ^ 2)‖ ≤ B := norm_lgL_le (by simp) n hu1
    have e1 : ((∑ k ∈ Finset.range n, (d k - if k = 0 then 1 else 0) * v ^ k : ℝ) : ℂ) = ∑ s ∈ Finset.range n, (∑ p ∈ Finset.antidiagonal s, (pcfgco p.1 : ℂ) * (((lgQ p.2).eval 1 : ℚ) : ℂ)) / ((μ ^ 2 : ℝ) : ℂ) ^ s - 1 := by
      have e2 : ∑ k ∈ Finset.range n, (if k = 0 then (1 : ℝ) else 0) * v ^ k = 1 := by
        rw [hn, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]; simp
      simp only [sub_mul, Finset.sum_sub_distrib, e2]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hpow k
      push_cast at this
      rw [div_eq_mul_one_div, this, hd]; push_cast; rfl
    have hfin : ‖((∑ k ∈ Finset.range n, (d k - if k = 0 then 1 else 0) * v ^ k : ℝ) : ℂ)‖ ≤ (n ^ 2 * (A * B) + 1 / 2 * C₁ * B + C₂) * v ^ n := by
      rw [e1]
      set Sg := ∑ s ∈ Finset.range n, (∑ p ∈ Finset.antidiagonal s, (pcfgco p.1 : ℂ) * (((lgQ p.2).eval 1 : ℚ) : ℂ)) / ((μ ^ 2 : ℝ) : ℂ) ^ s with hS
      have e3 : Sg - 1 = -(Gs * lgL 1 n (μ ^ 2) - Sg) - ((pcfgr 1 μ : ℂ) - Gs) * lgL 1 n (μ ^ 2) + ((pcfgr 1 μ : ℂ) * lgL 1 n (μ ^ 2) - 1) := by ring
      have hvn : ((μ ^ 2) ^ n)⁻¹ = v ^ n := by rw [hμ2, inv_pow, inv_inv]
      rw [e3]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_neg _).le.trans k3) ((norm_mul_le _ _).trans (mul_le_mul hGe hLB (norm_nonneg _) (by positivity))))) k2).trans_eq ?_)
      simp only [div_eq_mul_inv, hvn]; ring
    rwa [Complex.norm_real] at hfin

/-! ### `c = ±i` -/

/-- `Γ(½ + z)/(√(2π)e^{−z}z^z)`, `z = ½cμ²`. -/
noncomputable def pcfGc (c : ℂ) (μ : ℝ) : ℂ := Gamma (1 / 2 + c * μ ^ 2 / 2) / (√(2 * π) * cexp (-(c * μ ^ 2 / 2)) * (c * μ ^ 2 / 2) ^ (c * μ ^ 2 / 2))
/-- `g/h` at `μc^{½}`. -/
noncomputable def pcfgc (c : ℂ) (μ : ℝ) : ℂ := (1 + pcfGc c μ) / 2

theorem exists_pcfGc_series {c : ℂ} (hc : c = I ∨ c = -I) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    ‖pcfGc c μ - ∑ s ∈ Finset.range n, (-c) ^ s * (2 ^ s * (pcfγ s : ℂ)) / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ C / (μ ^ 2) ^ n := by
  have hπ := Real.pi_pos
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> simp
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hci : c⁻¹ = -c := by rcases hc with rfl | rfl <;> simp
  have hca : |arg c| ≤ π / 2 := by
    rcases hc with rfl | rfl
    · rw [arg_I, abs_of_pos (by positivity)]
    · rw [arg_neg_I, abs_neg, abs_of_pos (by positivity)]
  have hx : Tendsto (fun x : ℝ => (x : ℂ) * c) atTop (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - π / 2))) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_abs_atTop_atTop.congr fun x => by simp [hcn]
    · filter_upwards [eventually_gt_atTop 0] with x hx
      refine ⟨mul_ne_zero (ofReal_ne_zero.2 hx.ne') hc0, ?_⟩
      rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, arg_ofReal_mul hx]; linarith
  obtain ⟨C, hC⟩ := (((isAsympExpansionDLMF_iff.1 (dlmf_12_10_16 (δ := π / 2) (by positivity) (by linarith))) n).comp_tendsto hx).bound
  obtain ⟨X, hX⟩ := eventually_atTop.1 hC
  refine ⟨|C| * 2 ^ n, max 1 (2 * X), by positivity, le_max_left _ _, fun μ hμ hu => ?_⟩
  have hμ2 : 0 < μ ^ 2 := by positivity
  have h := hX (μ ^ 2 / 2) (by linarith [(le_max_right 1 (2 * X)).trans hu])
  simp only [Function.comp_apply] at h
  rw [eval_trunc_eq_sum] at h
  have ez : ((μ ^ 2 / 2 : ℝ) : ℂ) * c = c * μ ^ 2 / 2 := by push_cast; ring
  rw [ez] at h
  have hz0 : c * (μ : ℂ) ^ 2 / 2 ≠ 0 := by rw [← ez]; exact mul_ne_zero (ofReal_ne_zero.2 (by positivity)) hc0
  have e1 : ∑ s ∈ Finset.range n, PowerSeries.coeff s (PowerSeries.mk fun s => ((pcfγ s : ℝ) : ℂ)) * (c * (μ : ℂ) ^ 2 / 2)⁻¹ ^ s = ∑ s ∈ Finset.range n, (-c) ^ s * (2 ^ s * (pcfγ s : ℂ)) / ((μ ^ 2 : ℝ) : ℂ) ^ s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
    rw [PowerSeries.coeff_mk, inv_pow, ← hci, inv_pow, div_pow, mul_pow]; push_cast; field_simp
  have e2 : ‖(c * (μ : ℂ) ^ 2 / 2)⁻¹ ^ n‖ = 2 ^ n / (μ ^ 2) ^ n := by
    rw [← ez, norm_pow, norm_inv, norm_mul, hcn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, div_pow, inv_div]
  rw [e1, e2] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

/-- `½(1 + pcfGc c μ)∑_{s<n}bˢQₛ(1)μ^{−2s} = 1 + O(μ^{−2n})`, `b = 1/c = −c`. -/
theorem exists_pcfgc_bound {c : ℂ} (hc : c = I ∨ c = -I) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ‖pcfgc c μ * lgL (-c) n (μ ^ 2) - 1‖ ≤ C / (μ ^ 2) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 1, zero_le_one, le_rfl, fun μ _ _ => by simp [lgL]⟩
  have hcn : ‖-c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := exists_pcfGc_series hc n
  set A := ∑ i ∈ Finset.range n, ‖(pcfgco i : ℂ)‖
  set B := ∑ i ∈ Finset.range n, ‖(((lgQ i).eval 1 : ℚ) : ℂ)‖
  refine ⟨n ^ 2 * (A * B) + 1 / 2 * C₁ * B, u₁, by positivity, hu₁, fun μ hμ hu => ?_⟩
  have hu1 : 1 ≤ μ ^ 2 := hu₁.trans hu
  have hb (i : ℕ) (x : ℂ) : ‖(-c) ^ i * x‖ = ‖x‖ := by rw [norm_mul, norm_pow, hcn, one_pow, one_mul]
  have k3 := trunc_mul_le (fun i => (-c) ^ i * (pcfgco i : ℂ)) (fun i => (-c) ^ i * (((lgQ i).eval 1 : ℚ) : ℂ)) n (A := A) (B := B) hu1
    (fun i hi => (hb _ _).le.trans (Finset.single_le_sum (f := fun i => ‖(pcfgco i : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hi)))
    (fun i hi => (hb _ _).le.trans (Finset.single_le_sum (f := fun i => ‖(((lgQ i).eval 1 : ℚ) : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hi)))
  have e1 : ∑ s ∈ Finset.range n, (∑ p ∈ Finset.antidiagonal s, (-c) ^ p.1 * (pcfgco p.1 : ℂ) * ((-c) ^ p.2 * (((lgQ p.2).eval 1 : ℚ) : ℂ))) / ((μ ^ 2 : ℝ) : ℂ) ^ s = 1 := by
    have h2 (s : ℕ) : ∑ p ∈ Finset.antidiagonal s, (-c) ^ p.1 * (pcfgco p.1 : ℂ) * ((-c) ^ p.2 * (((lgQ p.2).eval 1 : ℚ) : ℂ)) = (-c) ^ s * (if s = 0 then 1 else 0) := by
      have h3 := congrArg Complex.ofReal (lgQ_gamma_identity s)
      rw [show (((if s = 0 then 1 else 0 : ℝ)) : ℂ) = if s = 0 then 1 else 0 by split_ifs <;> simp] at h3
      push_cast at h3
      rw [← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mem_antidiagonal.1 hp, pow_add]; ring
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_eq_add_one, Finset.sum_range_succ', Finset.sum_eq_zero fun s _ => by rw [h2]; simp, h2]; simp
  rw [e1] at k3
  have hLB : ‖lgL (-c) n (μ ^ 2)‖ ≤ B := norm_lgL_le hcn n hu1
  set Gs := ∑ i ∈ Finset.range n, (-c) ^ i * (pcfgco i : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ i with hGs
  have hGe : ‖pcfgc c μ - Gs‖ ≤ 1 / 2 * (C₁ / (μ ^ 2) ^ n) := by
    have h5 : pcfgc c μ - Gs = 1 / 2 * (pcfGc c μ - ∑ s ∈ Finset.range n, (-c) ^ s * (2 ^ s * (pcfγ s : ℂ)) / ((μ ^ 2 : ℝ) : ℂ) ^ s) := by
      rw [hGs, pcfgco_sum (-c) hn.ne', pcfgc]; ring
    rw [h5, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (h1 μ hμ hu) (by norm_num)
  have e3 : pcfgc c μ * lgL (-c) n (μ ^ 2) - 1 = (Gs * lgL (-c) n (μ ^ 2) - 1) + (pcfgc c μ - Gs) * lgL (-c) n (μ ^ 2) := by ring
  rw [e3]
  refine (norm_add_le _ _).trans ((add_le_add k3 ((norm_mul_le _ _).trans (mul_le_mul hGe hLB (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

theorem exists_pcfgc_two_sided {c : ℂ} (hc : c = I ∨ c = -I) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → 1 / 2 ≤ ‖pcfgc c μ‖ ∧ ‖pcfgc c μ‖ ≤ 2 := by
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_pcfgc_bound hc 1
  refine ⟨max u₀ (2 * C), hu.trans (le_max_left _ _), fun μ hμ hu' => ?_⟩
  have hu1 : 0 < μ ^ 2 := by positivity
  have h1 := h μ hμ ((le_max_left _ _).trans hu')
  have h2 : C / (μ ^ 2) ^ 1 ≤ 1 / 2 := by rw [pow_one, div_le_iff₀ hu1]; linarith [(le_max_right u₀ (2 * C)).trans hu']
  have e : lgL (-c) 1 (μ ^ 2) = 1 := by simp [lgL, lgQ_zero]
  rw [e, mul_one] at h1
  have h3 := h1.trans h2
  have h4 := norm_sub_norm_le (1 : ℂ) (pcfgc c μ)
  have h5 := norm_sub_norm_le (pcfgc c μ) 1
  rw [norm_sub_rev] at h4
  rw [norm_one] at h4 h5
  constructor <;> linarith

/-! ### `l(μ)` -/

/-- The analytic continuation of `g(μ)`, 12.10.14, principal values. -/
noncomputable def pcfgC (z : ℂ) : ℂ := 2 ^ (-(1 / 4 * z ^ 2) - 1 / 4) * cexp (-(1 / 4 * z ^ 2)) * z ^ (1 / 2 * z ^ 2 - 1 / 2) *
  ((1 + Gamma (1 / 2 + 1 / 2 * z ^ 2) / (√(2 * π) * cexp (-(1 / 2 * z ^ 2)) * (1 / 2 * z ^ 2) ^ (1 / 2 * z ^ 2))) / 2)

theorem pcfgC_ofReal {μ : ℝ} (hμ : 0 < μ) : pcfgC μ = pcfg μ := by
  have hμ2 : 0 ≤ μ ^ 2 / 2 := by positivity
  have e1 : Gamma (1 / 2 + 1 / 2 * (μ : ℂ) ^ 2) = (Real.Gamma (1 / 2 + μ ^ 2 / 2) : ℝ) := by rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  have e2 : (1 / 2 * (μ : ℂ) ^ 2) ^ (1 / 2 * (μ : ℂ) ^ 2) = (((μ ^ 2 / 2) ^ (μ ^ 2 / 2) : ℝ) : ℂ) := by rw [ofReal_cpow hμ2]; push_cast; congr 1 <;> ring
  have e3 : (2 : ℂ) ^ (-(1 / 4 * (μ : ℂ) ^ 2) - 1 / 4) = ((2 ^ (-(1 / 4 * μ ^ 2) - 1 / 4) : ℝ) : ℂ) := by rw [ofReal_cpow two_pos.le]; push_cast; rfl
  have e4 : (μ : ℂ) ^ (1 / 2 * (μ : ℂ) ^ 2 - 1 / 2) = ((μ ^ (1 / 2 * μ ^ 2 - 1 / 2) : ℝ) : ℂ) := by rw [ofReal_cpow hμ.le]; push_cast; rfl
  have e5 : (1 / 2 * (μ : ℂ) ^ 2) = ((μ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [pcfgC, pcfg, pcfh, pcfGr, e1, e2, e3, e4, e5]; push_cast; rfl

/-- **`l(μ)`** in terms of `lgH`: `√2e^{½iφ₂}h(μe^{−πi/4})e^{⅛πμ²−⅛πi}·½(1 + pcfGc)`, `φ₂ = φ₂(½μ²)`. -/
noncomputable def pcfl (μ : ℝ) : ℂ := √2 * cexp (1 / 2 * pcfφ₂ (1 / 2 * μ ^ 2) * I) * (lgH (-I) μ * pcfgc (-I) μ)

/-- **DLMF 12.14.28**: `l(μ) = √2e^{⅛πμ²}e^{i(½φ₂ − ⅛π)}g(μe^{−¼πi})`. -/
theorem dlmf_12_14_28 {μ : ℝ} (hμ : 0 < μ) : pcfl μ = √2 * (Real.exp (1 / 8 * π * μ ^ 2) : ℝ) * cexp (I * (1 / 2 * pcfφ₂ (1 / 2 * μ ^ 2) - 1 / 8 * π)) * pcfgC (μ * cexp (-(1 / 4 * π * I))) := by
  have hω : cexp (-(1 / 4 * π * I)) = pcwω := by rw [pcwω]; congr 1; ring
  have hz2 : ((μ : ℂ) * pcwω) ^ 2 = -I * μ ^ 2 := by rw [mul_pow, pcwω_facts.2.1]; ring
  have hz0 : (μ : ℂ) * pcwω ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hμ.ne') pcwω_facts.1
  have hlog : log ((μ : ℂ) * pcwω) = (Real.log μ : ℝ) - π / 4 * I := by
    rw [log_ofReal_mul hμ pcwω_facts.1, pcwω, Complex.log_exp]
    · ring
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  have hsq2 : Real.log (μ * √2) = Real.log μ + 1 / 2 * Real.log 2 := by rw [Real.log_mul hμ.ne' (by positivity), Real.log_sqrt two_pos.le]; ring
  rw [hω, pcfgC, hz2, pcfl, pcfgc, pcfGc, cpow_def_of_ne_zero hz0, hlog, cpow_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0), lgH, hsq2, show log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) by rw [ofReal_log two_pos.le]; norm_num,
    show (1 / 2 * (-I * (μ : ℂ) ^ 2)) = -I * μ ^ 2 / 2 by ring]
  generalize (1 + Gamma (1 / 2 + -I * (μ : ℂ) ^ 2 / 2) / _) / 2 = G
  rw [ofReal_exp]
  have e : cexp (1 / 2 * pcfφ₂ (1 / 2 * μ ^ 2) * I) * cexp ((-I * (μ : ℂ) ^ 2 / 2 - 1 / 2) * ((Real.log μ + 1 / 2 * Real.log 2 : ℝ) : ℂ) - μ ^ 2 * (-I / 4 + -I / 2 * (Real.log 2 : ℝ))) =
      cexp ((1 / 8 * π * μ ^ 2 : ℝ) : ℂ) * cexp (I * (1 / 2 * pcfφ₂ (1 / 2 * μ ^ 2) - 1 / 8 * π)) * (cexp ((Real.log 2 : ℝ) * (-(1 / 4 * (-I * (μ : ℂ) ^ 2)) - 1 / 4)) * cexp (-(1 / 4 * (-I * (μ : ℂ) ^ 2))) *
        cexp (((Real.log μ : ℝ) - π / 4 * I) * (-I * (μ : ℂ) ^ 2 / 2 - 1 / 2))) := by
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(1 / 8 * π * (μ : ℂ) ^ 2)) * I_sq
  linear_combination (√2 * G : ℂ) * e

/-- `|lgH c μ| = (μ√2)^{−½}` for `c = ±i`. -/
theorem norm_lgH_I {c : ℂ} (hc : c = I ∨ c = -I) {μ : ℝ} (hμ : 0 < μ) : ‖(√2 : ℂ) * lgH c μ‖ = 2 ^ (1 / 4 : ℝ) / √μ := by
  have hre : c.re = 0 := by rcases hc with rfl | rfl <;> simp
  have h1 : ‖lgH c μ‖ = Real.exp (-(1 / 2 * Real.log (μ * √2))) := by
    rw [lgH, Complex.norm_exp]
    congr 1
    have e : (c * (μ : ℂ) ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) - μ ^ 2 * (c / 4 + c / 2 * Real.log 2) = ((μ ^ 2 / 2 * Real.log (μ * √2) - μ ^ 2 * (1 / 4 + 1 / 2 * Real.log 2) : ℝ) : ℂ) * c + ((-(1 / 2 * Real.log (μ * √2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, add_re, re_ofReal_mul, hre, mul_zero, zero_add, ofReal_re]
  have hsq2 : Real.log (μ * √2) = Real.log μ + 1 / 2 * Real.log 2 := by rw [Real.log_mul hμ.ne' (by positivity), Real.log_sqrt two_pos.le]; ring
  rw [norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsq2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hμ, ← Real.exp_sub, ← Real.exp_add]
  congr 1; ring

/-- The phase of `pcfGc (−i) μ`: with `E = e^{½iφ₂}√2h/(2^{¼}μ^{−½})`, `|E| = 1`, `E²pcfGc = R ∈ (0, 1]`, `1 − R ≤ e^{−πμ²}`. -/
theorem pcfl_structure {μ : ℝ} (hμ : 0 < μ) : ∃ (E : ℂ) (R : ℝ), ‖E‖ = 1 ∧ 0 < R ∧ R ≤ 1 ∧ 1 - R ≤ Real.exp (-(π * μ ^ 2)) ∧ pcfl μ = (2 ^ (1 / 4 : ℝ) / √μ : ℝ) * ((E + R * conj E) / 2) ∧
    √2 * cexp (1 / 2 * pcfφ₂ (1 / 2 * μ ^ 2) * I) * lgH (-I) μ = (2 ^ (1 / 4 : ℝ) / √μ : ℝ) * E ∧ E ^ 2 * pcfGc (-I) μ = R ∧
    E = cexp ((1 / 2 * (pcfφ₂ (1 / 2 * μ ^ 2) - (1 / 2 * μ ^ 2 * Real.log (1 / 2 * μ ^ 2) - 1 / 2 * μ ^ 2)) : ℝ) * I) := by
  have hπ := Real.pi_pos
  set a : ℝ := 1 / 2 * μ ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set θ : ℝ := 1 / 2 * pcfφ₂ a - a * Real.log (μ * √2) + a / 2 + a * Real.log 2 with hθ
  have hsq2 : Real.log (μ * √2) = Real.log μ + 1 / 2 * Real.log 2 := by rw [Real.log_mul hμ.ne' (by positivity), Real.log_sqrt two_pos.le]; ring
  have hK : (√2 : ℂ) * cexp (1 / 2 * pcfφ₂ a * I) * lgH (-I) μ = (2 ^ (1 / 4 : ℝ) / √μ : ℝ) * cexp (θ * I) := by
    have e0 : ((2 ^ (1 / 4 : ℝ) / √μ : ℝ) : ℂ) = (√2 : ℝ) * cexp (((-(1 / 2 * Real.log (μ * √2)) : ℝ) : ℂ)) := by
      rw [← ofReal_exp, ← ofReal_mul]; congr 1
      rw [hsq2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hμ, ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    rw [e0, lgH, mul_assoc (√2 : ℂ), mul_assoc ((√2 : ℝ) : ℂ), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    rw [hθ, ha]; push_cast; ring
  obtain ⟨g1, g2⟩ := Gamma_half_polar a
  have g4 := (quarter_gammas a).2.2.2
  set M := ‖Gamma (1 / 2 + I * a)‖ with hM
  set R : ℝ := M * Real.exp (π * a / 2) / √(2 * π) with hR
  have hR0 : 0 < R := by positivity
  have hR2 : R ^ 2 = 1 / (1 + Real.exp (-(2 * π * a))) := by
    have h1 : R ^ 2 = M ^ 2 * Real.exp (π * a) / (2 * π) := by
      rw [hR, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]; congr 3; push_cast; ring
    have h2 : M ^ 2 = π / Real.cosh (π * a) := by rw [eq_div_iff (Real.cosh_pos _).ne', g4]
    have h3 : Real.exp (-(2 * π * a)) = Real.exp (-(π * a)) / Real.exp (π * a) := by rw [← Real.exp_sub]; congr 1; ring
    have h4 := Real.exp_pos (π * a)
    have h5 := Real.exp_pos (-(π * a))
    rw [h1, h2, Real.cosh_eq, h3]
    field_simp
  have hx0 := Real.exp_pos (-(2 * π * a))
  have hR1 : R ^ 2 ≤ 1 := by rw [hR2, div_le_one (by positivity)]; linarith
  have hRle : R ≤ 1 := by nlinarith
  have hRe : 1 - R ≤ Real.exp (-(π * μ ^ 2)) := by
    have h1 : 1 - R ≤ 1 - R ^ 2 := by nlinarith
    have h2 : 1 - R ^ 2 ≤ Real.exp (-(2 * π * a)) := by
      rw [hR2, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; nlinarith
    rw [show π * μ ^ 2 = 2 * π * a by rw [ha]; ring]; exact h1.trans h2
  have hlog2 : Real.log a = 2 * Real.log (μ * √2) - 2 * Real.log 2 := by
    rw [show a = (μ * √2) ^ 2 / 2 ^ 2 by rw [mul_pow, Real.sq_sqrt two_pos.le, ha]; ring, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hG : cexp (θ * I) ^ 2 * pcfGc (-I) μ = R := by
    have ez : -I * (μ : ℂ) ^ 2 / 2 = -(I * a) := by rw [ha]; push_cast; ring
    have hlog : log (-(I * a) : ℂ) = (Real.log a : ℝ) - π / 2 * I := by
      rw [show (-(I * a) : ℂ) = (a : ℂ) * -I by ring, log_ofReal_mul ha0 (neg_ne_zero.2 I_ne_zero), log_neg_I]; ring
    have hz0 : (-(I * a) : ℂ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 ha0.ne'))
    have hc : Gamma (1 / 2 + -(I * a)) = (M : ℝ) * cexp (-(pcfφ₂ a * I)) := by
      have h1 := congrArg conj g1
      rw [← Complex.Gamma_conj, map_mul, conj_ofReal, ← Complex.exp_conj] at h1
      have e1 : conj (1 / 2 + I * (a : ℂ)) = 1 / 2 + -(I * a) := by simp [map_ofNat]
      have e2 : conj ((pcfφ₂ a : ℂ) * I) = -(pcfφ₂ a * I) := by simp
      rw [e1, e2] at h1; exact h1
    have hs : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have eR : (R : ℂ) = (M : ℝ) * cexp ((π * a / 2 : ℝ) : ℂ) / (√(2 * π) : ℝ) := by rw [hR, ofReal_div, ofReal_mul M, ofReal_exp]
    rw [pcfGc, ez, hc, cpow_def_of_ne_zero hz0, hlog, eR, ← Complex.exp_natCast_mul, mul_assoc (√(2 * π) : ℂ), ← Complex.exp_add]
    have hE := Complex.exp_ne_zero (-(-(I * a)) + ((Real.log a : ℝ) - π / 2 * I) * -(I * a))
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hs hE) hs]
    have e : cexp (((2 : ℕ) : ℂ) * (θ * I)) * cexp (-(pcfφ₂ a * I)) = cexp ((π * a / 2 : ℝ) : ℂ) * cexp (-(-(I * a)) + ((Real.log a : ℝ) - π / 2 * I) * -(I * a)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [hlog2, hθ]; push_cast
      linear_combination (-(π * a / 2 : ℂ)) * I_sq
    linear_combination ((M : ℝ) * (√(2 * π) : ℝ) : ℂ) * e
  refine ⟨cexp (θ * I), R, norm_exp_ofReal_mul_I θ, hR0, hRle, hRe, ?_, hK, hG, by rw [hlog2, hθ]; congr 3; ring⟩
  have hcE : conj (cexp (θ * I)) * cexp (θ * I) = 1 := by rw [← Complex.exp_conj, ← Complex.exp_add]; simp
  rw [pcfl, ← mul_assoc, hK, pcfgc]
  linear_combination (2 ^ (1 / 4 : ℝ) / √μ : ℝ) / 2 * (conj (cexp (θ * I))) * hG - (2 ^ (1 / 4 : ℝ) / √μ : ℝ) / 2 * cexp (θ * I) * pcfGc (-I) μ * hcE

/-- `l(μ)` is real up to a relative error `2e^{−πμ²}`·const. -/
theorem pcfl_conj_bound : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → pcfl μ ≠ 0 ∧ ‖conj (pcfl μ) / pcfl μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2)) := by
  obtain ⟨u₀, hu, h⟩ := exists_pcfgc_two_sided (c := -I) (Or.inr rfl)
  refine ⟨u₀, hu, fun μ hμ hu' => ?_⟩
  obtain ⟨E, R, hE, hR0, hR1, hR, e, e2, -⟩ := pcfl_structure hμ
  have hK : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) / √μ := by positivity
  set K : ℝ := 2 ^ (1 / 4 : ℝ) / √μ
  have hg := (h μ hμ hu').1
  have hl : K / 2 ≤ ‖pcfl μ‖ := by
    rw [pcfl, ← mul_assoc, e2, norm_mul, norm_mul, hE, Complex.norm_real, Real.norm_of_nonneg hK.le]; nlinarith
  have hl0 : pcfl μ ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨hl0, ?_⟩
  have e3 : conj (pcfl μ) - pcfl μ = (K : ℝ) * (((1 - R : ℝ) : ℂ) * ((conj E - E) / 2)) := by
    rw [e]; simp only [map_mul, map_div₀, map_add, conj_ofReal, conj_conj, map_ofNat]; push_cast; ring
  have h5 : ‖(conj E - E) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_conj, hE]; norm_num
  rw [div_sub_one hl0, norm_div, div_le_iff₀ (norm_pos_iff.2 hl0), e3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hK.le, Real.norm_of_nonneg (by linarith)]
  have h6 := Real.exp_pos (-(π * μ ^ 2))
  calc K * ((1 - R) * ‖(conj E - E) / 2‖) ≤ K * (Real.exp (-(π * μ ^ 2)) * 1) := by gcongr
    _ = 2 * Real.exp (-(π * μ ^ 2)) * (K / 2) := by ring
    _ ≤ _ := by gcongr

/-! ### The expansion of `l(μ)` -/

/-- `φ₂(a) = a ln a − a + O(1/a)`. -/
theorem pcfφ₂_stirling {a : ℝ} (ha : 0 < a) : |pcfφ₂ a - (a * Real.log a - a)| ≤ 1 / (2 * a) := by
  have hπ := Real.pi_pos
  set z : ℂ := 1 / 2 + I * a with hz
  have hz' : z = ((1 / 2 : ℝ) : ℂ) + (a : ℂ) * I := by rw [hz]; push_cast; ring
  have hre : z.re = 1 / 2 := by rw [hz']; simp
  have hn2 : ‖z‖ ^ 2 = 1 / 4 + a ^ 2 := by rw [hz', Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]; ring
  have hza : a ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have hn0 : 0 < ‖z‖ := by linarith
  have harg : |arg z| ≤ π - π / 2 := by have := abs_arg_le_pi_div_two_iff.2 (show 0 ≤ z.re by rw [hre]; norm_num); linarith
  have hJ := norm_stirlingJ_le (norm_pos_iff.1 hn0) (δ := π / 2) (by positivity) (by linarith) harg
  rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four, div_pow, Real.sq_sqrt two_pos.le] at hJ
  have hJ2 : |(stirlingJ z).im| ≤ 1 / (4 * a) := by
    refine (abs_im_le_norm _).trans (hJ.trans ?_)
    rw [show (1 : ℝ) / 8 / (2 / 2 ^ 2 * ‖z‖) = 1 / (4 * ‖z‖) by field_simp; norm_num]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hl2 : ((1 : ℂ) / 2 * log (2 * π)).im = 0 := by
    rw [show (1 : ℂ) / 2 * log (2 * π) = ((1 / 2 * Real.log (2 * π) : ℝ) : ℂ) by push_cast; rw [ofReal_log (by positivity)]; push_cast; rfl, ofReal_im]
  have him : pcfφ₂ a = a * Real.log ‖z‖ - a + (stirlingJ z).im := by
    rw [pcfφ₂, ← hz, lnGamma, show (z - 1 / 2) * log z = (a : ℂ) * (I * log z) by rw [hz]; ring, add_im, add_im, sub_im, hl2, im_ofReal_mul, I_mul_im, log_re]
    rw [show z.im = a by rw [hz']; simp]; ring
  have hlog : 0 ≤ Real.log ‖z‖ - Real.log a ∧ Real.log ‖z‖ - Real.log a ≤ 1 / (8 * a ^ 2) := by
    refine ⟨sub_nonneg.2 (Real.log_le_log ha hza), ?_⟩
    have h1 : 2 * (Real.log ‖z‖ - Real.log a) = Real.log (1 + 1 / (4 * a ^ 2)) := by
      rw [show 1 + 1 / (4 * a ^ 2) = ‖z‖ ^ 2 / a ^ 2 by rw [hn2]; field_simp; ring, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (4 * a ^ 2) by positivity)
    have h3 : 1 / (8 * a ^ 2) = 1 / 2 * (1 / (4 * a ^ 2)) := by field_simp; norm_num
    rw [h3]; linarith
  have h4 : pcfφ₂ a - (a * Real.log a - a) = a * (Real.log ‖z‖ - Real.log a) + (stirlingJ z).im := by rw [him]; ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos ha, abs_of_nonneg hlog.1]
  have h5 : a * (1 / (8 * a ^ 2)) = 1 / (8 * a) := by field_simp
  have h6 := mul_le_mul_of_nonneg_left hlog.2 ha.le
  have h7 : 1 / (2 * a) = 1 / (8 * a) + 1 / (4 * a) + 1 / (8 * a) := by field_simp; norm_num
  have h8 : 0 < 1 / (8 * a) := by positivity
  rw [h5] at h6; linarith

theorem exp_neg_le_div_pow {u : ℝ} (hu : 0 < u) (n : ℕ) : Real.exp (-u) ≤ n ! / u ^ n := by
  have h := Real.pow_div_factorial_le_exp u hu.le n
  have hf : (0 : ℝ) < n ! := by positivity
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]; exact h

/-- `l(μ)μ^{½}2^{−¼} → 1`. -/
theorem tendsto_pcfl : ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ‖pcfl μ / (2 ^ (1 / 4 : ℝ) / √μ : ℝ) - 1‖ ≤ ε := by
  intro ε hε
  refine ⟨max 1 (2 / ε), le_max_left _ _, fun μ hμ hu => ?_⟩
  have hu1 : 1 ≤ μ ^ 2 := (le_max_left _ _).trans hu
  have hu2 : 2 / ε ≤ μ ^ 2 := (le_max_right _ _).trans hu
  obtain ⟨E, R, hE, hR0, hR1, hR, e, -, -, hEe⟩ := pcfl_structure hμ
  have hK : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) / √μ := by positivity
  rw [e, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hK.ne')]
  have hs := pcfφ₂_stirling (a := 1 / 2 * μ ^ 2) (by positivity)
  rw [show 2 * (1 / 2 * μ ^ 2) = μ ^ 2 by ring] at hs
  have hE1 : ‖E - 1‖ ≤ 1 / 2 * (1 / μ ^ 2) := by
    rw [hEe]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := _)).trans ?_ |> fun h => by rwa [mul_comm] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hE2 : ‖conj E - 1‖ ≤ 1 / 2 * (1 / μ ^ 2) := by rw [← RCLike.norm_conj, map_sub, conj_conj, map_one]; exact hE1
  have hx : Real.exp (-(π * μ ^ 2)) ≤ 1 / μ ^ 2 := by
    have h1 := exp_neg_le_div_pow (u := π * μ ^ 2) (by positivity) 1
    rw [Nat.factorial_one, Nat.cast_one, pow_one] at h1
    exact h1.trans (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])))
  have e3 : (E + R * conj E) / 2 - 1 = ((E - 1) + (R : ℝ) * (conj E - 1) - ((1 - R : ℝ) : ℂ)) / 2 := by push_cast; ring
  rw [e3, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  have h1 : ‖(R : ℂ) * (conj E - 1)‖ ≤ 1 / 2 * (1 / μ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]; exact (mul_le_of_le_one_left (norm_nonneg _) hR1).trans hE2
  have h2 : ‖((1 - R : ℝ) : ℂ)‖ ≤ 1 / μ ^ 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hR.trans hx
  have h3 : 2 * (1 / μ ^ 2) ≤ ε := by
    rw [div_le_iff₀ hε] at hu2
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have := (norm_sub_le ((E - 1) + (R : ℝ) * (conj E - 1)) ((1 - R : ℝ) : ℂ)).trans (add_le_add_left (norm_add_le (E - 1) ((R : ℝ) * (conj E - 1))) _)
  linarith

/-- `lₛ`: the power series `∑lₛwˢ` is the square root of `½(1 + ∑(−4)ᵐγ₂ₘwᵐ)`. -/
noncomputable def pcflco : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1 / 2 * (1 / 2 * ((-4) ^ (m + 1) * pcfγ (2 * (m + 1))) - ∑ i : Fin m, pcflco (i + 1) * pcflco (m - i))
decreasing_by all_goals omega

/-- **DLMF 12.14.30**: `l₀ = 1`, `l₁ = −1/1152`, `l₂ = −16123/39813120`. -/
theorem dlmf_12_14_30 : pcflco 0 = 1 ∧ pcflco 1 = -1 / 1152 ∧ pcflco 2 = -16123 / 39813120 := by
  obtain ⟨-, -, h2, -, h4⟩ := dlmf_12_10_17
  have h1 : pcflco 1 = -1 / 1152 := by rw [pcflco]; simp [h2]; norm_num
  refine ⟨by rw [pcflco], h1, ?_⟩
  rw [pcflco]; simp [h4, h1]; norm_num

/-- The coefficients of `½(1 + ∑(−4)ᵐγ₂ₘwᵐ)`. -/
noncomputable def pcflsq (s : ℕ) : ℝ := if s = 0 then 1 else 1 / 2 * ((-4) ^ s * pcfγ (2 * s))

theorem pcflco_sq (s : ℕ) : ∑ p ∈ Finset.antidiagonal s, pcflco p.1 * pcflco p.2 = pcflsq s := by
  have h0 : pcflco 0 = 1 := by rw [pcflco]
  rcases s with _ | m
  · simp [h0, pcflsq]
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => pcflco i * pcflco j), Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_zero, Nat.sub_self, h0, pcflsq, ite_eq_right (Nat.succ_ne_zero m)]
    have h1 : ∑ k ∈ Finset.range m, pcflco (k + 1) * pcflco (m + 1 - (k + 1)) = ∑ i : Fin m, pcflco (i + 1) * pcflco (m - i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => pcflco (k + 1) * pcflco (m + 1 - (k + 1)))]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]
    rw [h1, pcflco]; ring

/-- **DLMF 12.14.29**: `l(μ) ∼ (2^{¼}/μ^{½})∑lₛ/μ^{4s}`. -/
theorem dlmf_12_14_29 (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ‖pcfl μ / (2 ^ (1 / 4 : ℝ) / √μ : ℝ) - ∑ s ∈ Finset.range n, (pcflco s : ℂ) / (μ : ℂ) ^ (4 * s)‖ ≤ C / μ ^ (4 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨u₀, hu, h⟩ := tendsto_pcfl 1 one_pos
    refine ⟨2, u₀, zero_le_two, hu, fun μ hμ hu' => ?_⟩
    have h1 := h μ hμ hu'
    have h2 := norm_sub_norm_le (pcfl μ / (2 ^ (1 / 4 : ℝ) / √μ : ℝ)) 1
    rw [norm_one] at h2
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero, div_one]; linarith
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := exists_pcfGc_series (c := -I) (Or.inr rfl) (2 * n)
  obtain ⟨u₂, hu₂, h2⟩ := tendsto_pcfl (1 / 4) (by norm_num)
  set A := ∑ i ∈ Finset.range n, ‖(pcflco i : ℂ)‖
  have hA1 : 1 ≤ A := by
    have := Finset.single_le_sum (f := fun i => ‖(pcflco i : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hn)
    have h0 : pcflco 0 = 1 := by rw [pcflco]
    calc (1 : ℝ) = ‖(pcflco 0 : ℂ)‖ := by rw [h0]; simp
      _ ≤ A := this
  refine ⟨n ^ 2 * (A * A) + 1 / 2 * C₁ + 2 * (2 * n)!, max (max u₁ u₂) (4 * A), by positivity, hu₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun μ hμ hu => ?_⟩
  have hu1 : u₁ ≤ μ ^ 2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu2 : u₂ ≤ μ ^ 2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hu3 : 4 * A ≤ μ ^ 2 := (le_max_right _ _).trans hu
  have hm1 : 1 ≤ μ ^ 2 := hu₁.trans hu1
  have hm4 : 1 ≤ μ ^ 4 := by nlinarith
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  obtain ⟨E, R, hE, hR0, hR1, hR, e, -, hG, -⟩ := pcfl_structure hμ
  have hK : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) / √μ := by positivity
  have k2 := h2 μ hμ hu2
  have hx : pcfl μ / (2 ^ (1 / 4 : ℝ) / √μ : ℝ) = (E + R * conj E) / 2 := by rw [e, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hK.ne')]
  rw [hx] at k2 ⊢
  set x := (E + R * conj E) / 2 with hxd
  set T := ∑ s ∈ Finset.range n, (pcflco s : ℂ) / (μ : ℂ) ^ (4 * s) with hT
  set P := ∑ s ∈ Finset.range n, (pcflsq s : ℂ) / (μ : ℂ) ^ (4 * s) with hP
  have hex : Real.exp (-(π * μ ^ 2)) ≤ (2 * n)! / μ ^ (4 * n) := by
    have h3 := exp_neg_le_div_pow (u := μ ^ 2) (by positivity) (2 * n)
    rw [← pow_mul, show 2 * (2 * n) = 4 * n by ring] at h3
    refine le_trans (Real.exp_le_exp.2 ?_) h3
    nlinarith [Real.pi_gt_three]
  have hex1 : Real.exp (-(π * μ ^ 2)) ≤ 1 / 2 := by
    have h3 := exp_neg_le_div_pow (u := π * μ ^ 2) (by positivity) 1
    rw [Nat.factorial_one, Nat.cast_one, pow_one] at h3
    refine h3.trans (one_div_le_one_div_of_le two_pos ?_)
    nlinarith [Real.pi_gt_three]
  -- `x² = ½(1 + ℜG) + O(e^{−πμ²})`
  have hEE : E * conj E = 1 := by rw [mul_conj, normSq_eq_norm_sq, hE]; norm_num
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR0.ne'
  set g := pcfGc (-I) μ with hg
  have hg1 : g = R * conj E ^ 2 := by linear_combination (conj E) ^ 2 * hG - g * (E * conj E + 1) * hEE
  have hgn : ‖g‖ ≤ 1 := by rw [hg1, norm_mul, norm_pow, RCLike.norm_conj, hE, Complex.norm_real, Real.norm_of_nonneg hR0.le]; simpa using hR1
  have hgc : conj g = R * E ^ 2 := by rw [hg1]; simp
  have b1 : ‖x ^ 2 - 1 / 2 * (1 + (g + conj g) / 2)‖ ≤ 2 * Real.exp (-(π * μ ^ 2)) := by
    have h3 : x ^ 2 - 1 / 2 * (1 + (g + conj g) / 2) = ((1 - R : ℝ) : ℂ) * ((E ^ 2 - 2 - g) / 4) := by
      rw [hxd, hgc]; push_cast; linear_combination (R : ℂ) / 2 * hEE - (R : ℂ) / 4 * hg1
    rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h4 : ‖(E ^ 2 - 2 - g) / 4‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
      refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
      rw [norm_pow, hE, Complex.norm_ofNat]; linarith
    have h6 := Real.exp_pos (-(π * μ ^ 2))
    calc (1 - R) * ‖(E ^ 2 - 2 - g) / 4‖ ≤ Real.exp (-(π * μ ^ 2)) * 1 := mul_le_mul hR h4 (norm_nonneg _) h6.le
      _ ≤ _ := by linarith
  -- the series of `ℜG`
  have b2 : ‖1 / 2 * (1 + (g + conj g) / 2) - P‖ ≤ 1 / 2 * (C₁ / μ ^ (4 * n)) := by
    have k1 := h1 μ hμ hu1
    rw [neg_neg, ← pow_mul, show 2 * (2 * n) = 4 * n by ring] at k1
    set Q := ∑ s ∈ Finset.range (2 * n), I ^ s * (2 ^ s * (pcfγ s : ℂ)) / ((μ ^ 2 : ℝ) : ℂ) ^ s with hQ
    have hQQ : 1 / 2 * (1 + (Q + conj Q) / 2) = P := by
      have h3 : (Q + conj Q) / 2 = ∑ s ∈ Finset.range n, (-4) ^ s * (pcfγ (2 * s) : ℂ) / (μ : ℂ) ^ (4 * s) := by
        rw [hQ, pcf_sum_two_mul, map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [map_add, map_mul, map_div₀, map_pow, conj_I, conj_ofReal, map_ofNat]
        rw [pow_succ I, pow_succ (-I), pow_mul I, pow_mul (-I), neg_sq, I_sq, show (-4 : ℂ) ^ s = (-1) ^ s * 2 ^ (2 * s) by rw [pow_mul, ← mul_pow]; norm_num, show 4 * s = 2 * (2 * s) by ring, pow_mul (μ : ℂ) 2]
        push_cast; ring
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [h3, hP, Nat.succ_eq_add_one, Finset.sum_range_succ', Finset.sum_range_succ', pcflsq]
      have h4 : ∑ s ∈ Finset.range j, (pcflsq (s + 1) : ℂ) / (μ : ℂ) ^ (4 * (s + 1)) = 1 / 2 * ∑ s ∈ Finset.range j, (-4) ^ (s + 1) * (pcfγ (2 * (s + 1)) : ℂ) / (μ : ℂ) ^ (4 * (s + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [pcflsq, ite_eq_right (Nat.succ_ne_zero s)]; push_cast; ring
      rw [h4]; simp [dlmf_12_10_17.1]; ring
    rw [← hQQ, show 1 / 2 * (1 + (g + conj g) / 2) - 1 / 2 * (1 + (Q + conj Q) / 2) = 1 / 4 * ((g - Q) + conj (g - Q)) by rw [map_sub]; ring, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have := norm_add_le (g - Q) (conj (g - Q))
    rw [RCLike.norm_conj] at this; linarith
  -- `T² = P + O`
  have b3 : ‖T * T - P‖ ≤ n ^ 2 * (A * A) / μ ^ (4 * n) := by
    have k3 := trunc_mul_le (fun i => (pcflco i : ℂ)) (fun i => (pcflco i : ℂ)) n (A := A) (B := A) hm4
      (fun i hi => Finset.single_le_sum (f := fun i => ‖(pcflco i : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hi))
      (fun i hi => Finset.single_le_sum (f := fun i => ‖(pcflco i : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hi))
    have e1 : ∑ i ∈ Finset.range n, (pcflco i : ℂ) / ((μ ^ 4 : ℝ) : ℂ) ^ i = T := by rw [hT]; exact Finset.sum_congr rfl fun i _ => by push_cast; rw [pow_mul]
    have e2 : ∑ s ∈ Finset.range n, (∑ p ∈ Finset.antidiagonal s, (pcflco p.1 : ℂ) * (pcflco p.2 : ℂ)) / ((μ ^ 4 : ℝ) : ℂ) ^ s = P := by
      rw [hP]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pcflco_sq]; push_cast; rw [pow_mul]
    rw [e1, e2, ← pow_mul] at k3; exact k3
  -- `|x + T| ≥ 1`
  have b4 : ‖T - 1‖ ≤ 1 / 4 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h0 : pcflco 0 = 1 := by rw [pcflco]
    rw [hT, Nat.succ_eq_add_one, Finset.sum_range_succ', h0]
    simp only [ofReal_one, mul_zero, pow_zero, div_one, add_sub_cancel_right]
    have h3 : ∀ s ∈ Finset.range j, ‖(pcflco (s + 1) : ℂ) / (μ : ℂ) ^ (4 * (s + 1))‖ ≤ ‖(pcflco (s + 1) : ℂ)‖ / μ ^ 2 := fun s _ => by
      rw [norm_div, norm_pow, Complex.norm_real μ, Real.norm_of_nonneg hμ.le]
      refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
      rw [show 4 * (s + 1) = 2 * (2 * s + 2) by ring, pow_mul]; exact le_self_pow₀ hm1 (by omega)
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
    have h4 : ∑ s ∈ Finset.range j, ‖(pcflco (s + 1) : ℂ)‖ ≤ A := by
      simp only [A, Nat.succ_eq_add_one]; rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (norm_nonneg _)
    linarith
  have b5 : 1 ≤ ‖x + T‖ := by
    have h3 : x + T = 2 - ((1 - x) + (1 - T)) := by ring
    have h4 := norm_sub_norm_le (2 : ℂ) ((1 - x) + (1 - T))
    have h5 := norm_add_le (1 - x) (1 - T)
    rw [norm_sub_rev 1 x, norm_sub_rev 1 T] at h5
    rw [← h3, Complex.norm_ofNat] at h4; linarith
  have b6 : ‖x - T‖ ≤ ‖x ^ 2 - T * T‖ := by
    rw [show x ^ 2 - T * T = (x - T) * (x + T) by ring, norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) b5
  refine b6.trans ?_
  rw [show x ^ 2 - T * T = (x ^ 2 - 1 / 2 * (1 + (g + conj g) / 2)) + (1 / 2 * (1 + (g + conj g) / 2) - P) - (T * T - P) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (b1.trans (mul_le_mul_of_nonneg_left hex zero_le_two)) b2)) b3).trans_eq ?_)
  ring

end Azurite.DLMF
