/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Reversion of an asymptotic expansion with a parameter (for DLMF 12.11.4, 12.11.7)

* `taylor_param`: a `C^∞` function `H(x, W)` near `(0, 0)` is `∑_{k<n}p_k(x)W^k + O(W^n)` with `C^∞` coefficients `p_k` (`taylorW`).
* `revert_expansion`: let `F_n(x, W, θ)`, `n ≥ 1`, be `C^∞` near `(0, 0, θ₀)` with a simple zero in `θ` there and `F_{n+1} − F_n = O(W^n)`. Then there are functions `P_k(x)`, `C^∞` near `0`,
  such that `F_n(x, W, θ) = O(W^n)` implies `g(x, W, θ) = ∑_{k<n}P_k(x)W^k + O(W^n)`, for every `n`.
-/

open Filter Topology Set
open scoped ContDiff

namespace Azurite.DLMF

/-- `∂H/∂W`. -/
noncomputable def partialW (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ H p (0, 1)
/-- The Taylor coefficients of `H(x, W)` in `W`. -/
noncomputable def taylorW (H : ℝ × ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := (partialW^[k] H) (x, 0) / k.factorial

theorem contDiffAt_partialW {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H (0, 0)) : ContDiffAt ℝ ∞ (partialW H) (0, 0) :=
  (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_partialW_iterate {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H (0, 0)) (k : ℕ) : ContDiffAt ℝ ∞ (partialW^[k] H) (0, 0) := by
  induction k with
  | zero => exact hH
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiffAt_partialW ih

theorem contDiffAt_taylorW {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H (0, 0)) (k : ℕ) : ContDiffAt ℝ ∞ (taylorW H k) 0 := by
  unfold taylorW
  exact (ContDiffAt.comp (0 : ℝ) (f := fun x : ℝ => (x, (0 : ℝ))) (contDiffAt_partialW_iterate hH k) (by fun_prop)).div_const _

theorem taylorW_succ (H : ℝ × ℝ → ℝ) (k : ℕ) (x : ℝ) : taylorW H (k + 1) x = taylorW (partialW H) k x / (k + 1) := by
  rw [taylorW, taylorW, Function.iterate_succ_apply, Nat.factorial_succ, div_div]; push_cast; ring

theorem eventually_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ} {p : E} (hH : ContDiffAt ℝ ∞ H p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ H q :=
  ((hH.of_le (by exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

theorem hasDerivAt_W {H : ℝ × ℝ → ℝ} {x W : ℝ} (h : DifferentiableAt ℝ H (x, W)) : HasDerivAt (fun W => H (x, W)) (partialW H (x, W)) W :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun W : ℝ => (x, W)) W ((hasDerivAt_const W x).prodMk (hasDerivAt_id W))

theorem taylor_param (n : ℕ) : ∀ {H : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ H (0, 0) →
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ x W : ℝ, |x| < r → |W| < r → |H (x, W) - ∑ k ∈ Finset.range n, taylorW H k x * W ^ k| ≤ C * |W| ^ n := by
  induction n with
  | zero =>
    intro H hH
    have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), |H q| ≤ |H (0, 0)| + 1 := (hH.continuousAt.abs.eventually (gt_mem_nhds (by linarith : |H (0, 0)| < |H (0, 0)| + 1))).mono fun _ h => h.le
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨|H (0, 0)| + 1, r, by positivity, hr, fun x W hx hW => ?_⟩
    have := h (y := (x, W)) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; exact ⟨hx, hW⟩)
    simpa using this
  | succ n ih =>
    intro H hH
    obtain ⟨C, r, hC, hr, h⟩ := ih (contDiffAt_partialW hH)
    obtain ⟨r', hr', h'⟩ := Metric.eventually_nhds_iff.1 (eventually_differentiableAt hH)
    refine ⟨C, min r r', hC, lt_min hr hr', fun x W hx hW => ?_⟩
    have hd (V : ℝ) (hV : |V| ≤ |W|) : HasDerivAt (fun V => H (x, V) - ∑ k ∈ Finset.range (n + 1), taylorW H k x * V ^ k) (partialW H (x, V) - ∑ k ∈ Finset.range n, taylorW (partialW H) k x * V ^ k) V := by
      have h1 := hasDerivAt_W (h' (y := (x, V)) (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; exact ⟨hx.trans_le (min_le_right _ _), (hV.trans_lt hW).trans_le (min_le_right _ _)⟩))
      have h2 : HasDerivAt (fun V => ∑ k ∈ Finset.range (n + 1), taylorW H k x * V ^ k) (∑ k ∈ Finset.range n, taylorW (partialW H) k x * V ^ k) V := by
        have h3 := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ => (hasDerivAt_pow k V).const_mul (taylorW H k x)
        refine h3.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [taylorW_succ]; push_cast; field_simp
      exact h1.sub h2
    have h0 : H (x, 0) - ∑ k ∈ Finset.range (n + 1), taylorW H k x * (0 : ℝ) ^ k = 0 := by
      rw [Finset.sum_range_succ']; simp [taylorW]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 W) (C := C * |W| ^ n) (x := 0) (y := W)
      (fun V hV => (hd V (by simpa using abs_sub_left_of_mem_uIcc hV)).hasDerivWithinAt) (fun V hV => ?_) (convex_uIcc 0 W) left_mem_uIcc right_mem_uIcc
    · rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      rw [pow_succ, ← mul_assoc]; exact hmv
    · have hV' : |V| ≤ |W| := by simpa using abs_sub_left_of_mem_uIcc hV
      rw [Real.norm_eq_abs]
      exact (h x V (hx.trans_le (min_le_left _ _)) ((hV'.trans_lt hW).trans_le (min_le_left _ _))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hV' n) hC)

/-- A polynomial of degree `< n` that is `O(W^n)` vanishes. -/
theorem param_coeff_zero_of_bound (n : ℕ) : ∀ {c : ℕ → ℝ} {C r : ℝ}, 0 < r → (∀ W : ℝ, |W| < r → |∑ k ∈ Finset.range n, c k * W ^ k| ≤ C * |W| ^ n) → ∀ k < n, c k = 0 := by
  induction n with
  | zero => intro c C r _ _ k hk; omega
  | succ n ih =>
    intro c C r hr h
    have h0 : c 0 = 0 := by
      have := h 0 (by simpa using hr)
      rw [Finset.sum_range_succ'] at this; simpa using this
    have h1 := ih (c := fun k => c (k + 1)) (C := C) hr fun W hW => by
      rcases eq_or_ne W 0 with rfl | hW0
      · have hlim : Tendsto (fun V : ℝ => C * |V| ^ n - |∑ k ∈ Finset.range n, c (k + 1) * V ^ k|) (𝓝[≠] 0) (𝓝 (C * |(0 : ℝ)| ^ n - |∑ k ∈ Finset.range n, c (k + 1) * (0 : ℝ) ^ k|)) :=
          (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ V : ℝ in 𝓝[≠] 0, 0 ≤ C * |V| ^ n - |∑ k ∈ Finset.range n, c (k + 1) * V ^ k| := by
          have h3 : ∀ᶠ V : ℝ in 𝓝[≠] (0 : ℝ), |V| < r := nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hr))
          filter_upwards [h3, self_mem_nhdsWithin] with V hV hV0
          have h2 := h V hV
          rw [Finset.sum_range_succ', h0, zero_mul, add_zero, show ∑ k ∈ Finset.range n, c (k + 1) * V ^ (k + 1) = (∑ k ∈ Finset.range n, c (k + 1) * V ^ k) * V by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring,
            abs_mul, pow_succ, ← mul_assoc] at h2
          linarith [le_of_mul_le_mul_right h2 (abs_pos.2 hV0)]
        linarith [ge_of_tendsto hlim hev]
      · have h2 := h W hW
        rw [Finset.sum_range_succ', h0, zero_mul, add_zero, show ∑ k ∈ Finset.range n, c (k + 1) * W ^ (k + 1) = (∑ k ∈ Finset.range n, c (k + 1) * W ^ k) * W by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring,
          abs_mul, pow_succ, ← mul_assoc] at h2
        exact le_of_mul_le_mul_right h2 (abs_pos.2 hW0)
    intro k hk
    rcases k with _ | k
    · exact h0
    · exact h1 k (by omega)

/-- One step: the solution `ψ` of `F(x, W, ψ) = 0` and its stability. -/
theorem implicit_stable {F g : (ℝ × ℝ) × ℝ → ℝ} {θ₀ d : ℝ} (hF : ContDiffAt ℝ ∞ F ((0, 0), θ₀)) (h0 : F ((0, 0), θ₀) = 0) (hd : HasDerivAt (fun θ => F ((0, 0), θ)) d θ₀) (hd0 : d ≠ 0)
    (hg : ContDiffAt ℝ ∞ g ((0, 0), θ₀)) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ ψ (0, 0) ∧ ψ (0, 0) = θ₀ ∧ (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), F (q, ψ q) = 0) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |g p - g (p.1, ψ p.1)| ≤ L * |F p| := by
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hS := hF.hasStrictFDerivAt_fderiv hinf
  set f' := fderiv ℝ F ((0, 0), θ₀) with hf'
  have hf'd (x : ℝ) : f' ((0, 0), x) = d * x := by
    have h1 : HasDerivAt (fun θ => F ((0, 0), θ)) (f' ((0, 0), 1)) θ₀ := hS.hasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (((0 : ℝ), (0 : ℝ)), θ)) θ₀ ((hasDerivAt_const θ₀ _).prodMk (hasDerivAt_id θ₀))
    have h2 := h1.unique hd
    have h3 : (((0 : ℝ), (0 : ℝ)), x) = x • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by simp
    rw [h3, map_smul, h2, smul_eq_mul, mul_comm]
  have hinv : (f' ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0), ?_⟩
    have h1 : d = f' (0, 1) := by have h2 := hf'd 1; rw [mul_one] at h2; exact h2.symm
    ext
    simpa using h1
  set ψ := hF.implicitFunction hinf hinv with hψ
  have hψs : ContDiffAt ℝ ∞ ψ (0, 0) := hF.contDiffAt_implicitFunction hinf hinv
  have hψ0 : ψ (0, 0) = θ₀ := hF.implicitFunction_apply_self hinf hinv
  have hψe : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), F (q, ψ q) = 0 := by
    have := hF.eventually_apply_implicitFunction hinf hinv
    rwa [h0] at this
  refine ⟨ψ, hψs, hψ0, hψe, ?_⟩
  -- pairs `(p, (p.1, ψ p.1))`
  have hpair : Tendsto (fun p : (ℝ × ℝ) × ℝ => (p, (p.1, ψ p.1))) (𝓝 ((0, 0), θ₀)) (𝓝 (((0, 0), θ₀), ((0, 0), θ₀))) := by
    have h1 : Tendsto (fun p : (ℝ × ℝ) × ℝ => ψ p.1) (𝓝 ((0, 0), θ₀)) (𝓝 θ₀) := by
      have := ContinuousAt.comp (x := (((0 : ℝ), (0 : ℝ)), θ₀)) (f := Prod.fst) (g := ψ) hψs.continuousAt continuousAt_fst
      have h2 : Tendsto (ψ ∘ Prod.fst) (𝓝 (((0 : ℝ), (0 : ℝ)), θ₀)) (𝓝 (ψ (0, 0))) := this
      rwa [hψ0] at h2
    exact tendsto_id.prodMk_nhds (continuousAt_fst.tendsto.prodMk_nhds h1)
  have b1 := (hS.isLittleO.comp_tendsto hpair).bound (c := |d| / 2) (by positivity)
  obtain ⟨K, hK⟩ := ((hg.hasStrictFDerivAt_fderiv hinf).isBigO_sub.comp_tendsto hpair).bound
  refine ⟨|K| * (2 / |d|), by positivity, ?_⟩
  filter_upwards [b1, hK, continuousAt_fst.eventually hψe] with p k1 k2 k3
  have hdiff : p - (p.1, ψ p.1) = ((0, 0), p.2 - ψ p.1) := by ext <;> simp
  have hnorm : ‖p - (p.1, ψ p.1)‖ = |p.2 - ψ p.1| := by rw [hdiff]; simp [Prod.norm_def]
  simp only [Function.comp_apply] at k1 k2
  rw [hnorm] at k1 k2
  rw [k3, sub_zero, hdiff, hf'd, Real.norm_eq_abs] at k1
  have hdp : 0 < |d| := abs_pos.2 hd0
  have k4 : |d| * |p.2 - ψ p.1| ≤ |F p| + |d| / 2 * |p.2 - ψ p.1| := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub (d * (p.2 - ψ p.1)) (F p)
    rw [abs_sub_comm] at this
    linarith
  have k5 : |p.2 - ψ p.1| ≤ 2 / |d| * |F p| := by rw [div_mul_eq_mul_div, le_div_iff₀ hdp]; linarith
  rw [Real.norm_eq_abs] at k2
  refine (k2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left k5 (abs_nonneg K)

/-- Reversion with coefficients independent of the order. -/
theorem revert_expansion {F : ℕ → (ℝ × ℝ) × ℝ → ℝ} {g : (ℝ × ℝ) × ℝ → ℝ} {θ₀ d : ℝ} (hd0 : d ≠ 0) (hF : ∀ n, 1 ≤ n → ContDiffAt ℝ ∞ (F n) ((0, 0), θ₀) ∧ F n ((0, 0), θ₀) = 0 ∧
      HasDerivAt (fun θ => F n ((0, 0), θ)) d θ₀)
    (hcons : ∀ n, 1 ≤ n → ∃ C : ℝ, ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |F (n + 1) p - F n p| ≤ C * |p.1.2| ^ n) (hg : ContDiffAt ℝ ∞ g ((0, 0), θ₀)) :
    ∃ P : ℕ → ℝ → ℝ, (∀ k, ContDiffAt ℝ ∞ (P k) 0) ∧
      (∀ n, 1 ≤ n → ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |F n p| ≤ B * |p.1.2| ^ n → |g p - ∑ k ∈ Finset.range n, P k p.1.1 * p.1.2 ^ k| ≤ C * |p.1.2| ^ n) ∧
      ∃ ψ : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ ψ (0, 0) ∧ ψ (0, 0) = θ₀ ∧ (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), F 2 (q, ψ q) = 0) ∧
        ∀ᶠ x in 𝓝 (0 : ℝ), P 0 x = g ((x, 0), ψ (x, 0)) ∧ HasDerivAt (fun W => g ((x, W), ψ (x, W))) (P 1 x) 0 := by
  have hex (n : ℕ) : ∃ (ψ : ℝ × ℝ → ℝ) (L : ℝ), 1 ≤ n → ContDiffAt ℝ ∞ ψ (0, 0) ∧ ψ (0, 0) = θ₀ ∧ (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), F n (q, ψ q) = 0) ∧
      0 ≤ L ∧ ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |g p - g (p.1, ψ p.1)| ≤ L * |F n p| := by
    by_cases hn : 1 ≤ n
    · obtain ⟨h1, h2, h3⟩ := hF n hn
      obtain ⟨ψ, a1, a2, a3, L, a4, a5⟩ := implicit_stable h1 h2 h3 hd0 hg
      exact ⟨ψ, L, fun _ => ⟨a1, a2, a3, a4, a5⟩⟩
    · exact ⟨0, 0, fun h => absurd h hn⟩
  choose ψ L hψ using hex
  set H : ℕ → ℝ × ℝ → ℝ := fun n q => g (q, ψ n q) with hH
  have hgraph (n : ℕ) (hn : 1 ≤ n) : Tendsto (fun q : ℝ × ℝ => (q, ψ n q)) (𝓝 (0, 0)) (𝓝 ((0, 0), θ₀)) := by
    have h1 : Tendsto (ψ n) (𝓝 (0, 0)) (𝓝 (ψ n (0, 0))) := (hψ n hn).1.continuousAt
    rw [(hψ n hn).2.1] at h1
    exact tendsto_id.prodMk_nhds h1
  have hHs (n : ℕ) (hn : 1 ≤ n) : ContDiffAt ℝ ∞ (H n) (0, 0) := by
    have h1 : ContDiffAt ℝ ∞ g ((fun q : ℝ × ℝ => (q, ψ n q)) (0, 0)) := by
      show ContDiffAt ℝ ∞ g ((0, 0), ψ n (0, 0)); rw [(hψ n hn).2.1]; exact hg
    exact h1.comp (0, 0) (contDiffAt_id.prodMk (hψ n hn).1)
  -- `H_{n+1} − H_n = O(W^n)`
  have hstep (n : ℕ) (hn : 1 ≤ n) : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ k < n, taylorW (H (n + 1)) k x = taylorW (H n) k x := by
    obtain ⟨C, hC⟩ := hcons n hn
    obtain ⟨-, -, -, hL, hs⟩ := hψ n hn
    have e1 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), |H (n + 1) q - H n q| ≤ L n * |C| * |q.2| ^ n := by
      filter_upwards [(hgraph (n + 1) (by omega)).eventually hC, (hgraph (n + 1) (by omega)).eventually hs, (hψ (n + 1) (by omega)).2.2.1] with q k1 k2 k3
      rw [k3, zero_sub, abs_neg] at k1
      refine k2.trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) hL
    obtain ⟨r₀, hr₀, h0⟩ := Metric.eventually_nhds_iff.1 e1
    obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := taylor_param n (hHs (n + 1) (by omega))
    obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := taylor_param n (hHs n hn)
    set r := min r₀ (min r₁ r₂) with hr
    have hr0 : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr0] with x hx k hk
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hx0 : |x| < r₀ := hx.trans_le (min_le_left _ _)
    have hx1 : |x| < r₁ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx2 : |x| < r₂ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have := param_coeff_zero_of_bound n (c := fun k => taylorW (H (n + 1)) k x - taylorW (H n) k x) (C := C₁ + L n * |C| + C₂) hr0 (fun W hW => ?_) k hk
    · exact sub_eq_zero.1 this
    · have hW0 : |W| < r₀ := hW.trans_le (min_le_left _ _)
      have hW1 : |W| < r₁ := hW.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hW2 : |W| < r₂ := hW.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have a1 := h1 x W hx1 hW1
      have a2 := h2 x W hx2 hW2
      have a3 := h0 (y := (x, W)) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; exact ⟨hx0, hW0⟩)
      have e : ∑ k ∈ Finset.range n, (taylorW (H (n + 1)) k x - taylorW (H n) k x) * W ^ k =
          -(H (n + 1) (x, W) - ∑ k ∈ Finset.range n, taylorW (H (n + 1)) k x * W ^ k) + (H (n + 1) (x, W) - H n (x, W)) + (H n (x, W) - ∑ k ∈ Finset.range n, taylorW (H n) k x * W ^ k) := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le a1) a3)) a2).trans_eq ?_)
      ring
  have hchain (k n : ℕ) (hk : k < n) : ∀ᶠ x in 𝓝 (0 : ℝ), taylorW (H n) k x = taylorW (H (k + 1)) k x := by
    induction n, hk using Nat.le_induction with
    | base => exact Eventually.of_forall fun _ => rfl
    | succ n hn ih =>
      filter_upwards [ih, hstep n (by omega)] with x h1 h2
      rw [h2 k (by omega), h1]
  refine ⟨fun k => taylorW (H (k + 1)) k, fun k => contDiffAt_taylorW (hHs (k + 1) (by omega)) k, fun n hn B => ?_, ψ 2, (hψ 2 (by omega)).1, (hψ 2 (by omega)).2.1, (hψ 2 (by omega)).2.2.1, ?_⟩
  · obtain ⟨-, -, -, hL, hs⟩ := hψ n hn
    obtain ⟨C, r, hC, hr, h⟩ := taylor_param n (hHs n hn)
    have hall : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ k ∈ Finset.range n, taylorW (H n) k x = taylorW (H (k + 1)) k x :=
      (Finset.eventually_all _).2 fun k hk => hchain k n (Finset.mem_range.1 hk)
    have t1 : Tendsto (fun p : (ℝ × ℝ) × ℝ => p.1.1) (𝓝 ((0, 0), θ₀)) (𝓝 0) := (Continuous.tendsto (by fun_prop) ((0, 0), θ₀))
    have t2 : Tendsto (fun p : (ℝ × ℝ) × ℝ => p.1.2) (𝓝 ((0, 0), θ₀)) (𝓝 0) := (Continuous.tendsto (by fun_prop) ((0, 0), θ₀))
    refine ⟨L n * |B| + C, ?_⟩
    filter_upwards [hs, t1.eventually hall, t1.eventually (Metric.ball_mem_nhds 0 hr), t2.eventually (Metric.ball_mem_nhds 0 hr)] with p k1 k2 k3 k4 k5
    rw [Real.dist_eq, sub_zero] at k3 k4
    have k6 := h p.1.1 p.1.2 k3 k4
    rw [Finset.sum_congr rfl fun k hk => by rw [k2 k hk]] at k6
    have e : g p - ∑ k ∈ Finset.range n, taylorW (H (k + 1)) k p.1.1 * p.1.2 ^ k = (g p - g (p.1, ψ n p.1)) + (H n (p.1.1, p.1.2) - ∑ k ∈ Finset.range n, taylorW (H (k + 1)) k p.1.1 * p.1.2 ^ k) := by
      simp only [hH]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (k1.trans (mul_le_mul_of_nonneg_left (k5.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))) hL)) k6).trans_eq ?_)
    ring
  · have t0 : Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) := Continuous.tendsto (by fun_prop) 0
    filter_upwards [hchain 0 2 (by omega), t0.eventually (eventually_differentiableAt (hHs 2 (by omega)))] with x h1 h2
    refine ⟨?_, ?_⟩
    · rw [← h1]; simp [taylorW, hH]
    · have := hasDerivAt_W h2
      simpa [taylorW, hH] using this

end Azurite.DLMF
