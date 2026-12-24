/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Derivs
public import Azurite.Texts.DLMF.Chapter10.Section17Olver
public import Azurite.Texts.DLMF.Chapter10.Section6
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

/-!
# DLMF §10.23(i): the multiplication theorem 10.23.1

`G_ν(t) = t^{−ν/2}𝒞_ν(zt^{1/2})` satisfies `G_ν′ = −½z G_{ν+1}`, so 10.23.1 is its Taylor series at
`t = 1`, on the disk `|t − 1| < 1` (`t = λ²`); the lower signs use `t^{ν/2}𝒞_ν(zt^{1/2})`. The cylinder
function is taken on the logarithmic surface (`cylL`), with the principal values recovered from a
condition on `ph z + ph λ`. For `𝒞 = J` and the upper signs the function of `t` is entire. Cauchy's
estimate also gives `‖𝒞_{ν±k}(z)‖ ≤ Mk!r^k` for `r > 2/|z|` (`exists_cylinderC_growth`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Cylinder functions on the logarithmic surface -/

/-- `𝒞_ν = AJ_ν + BY_ν` in the coordinate `w = ln z`. -/
noncomputable def cylL (A B ν w : ℂ) : ℂ := A * besselJL ν w + B * besselYL ν w

theorem differentiable_cylL (A B ν : ℂ) : Differentiable ℂ (cylL A B ν) :=
  ((differentiable_besselJL ν).const_mul A).add ((differentiable_besselYL ν).const_mul B)

theorem cylL_log (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) : cylL A B ν (log z) = cylinderC A B ν z := by
  rw [cylL, besselJL_log _ hz, besselYL_log _ hz, cylinderC]

theorem cylL_strip (A B ν : ℂ) {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    cylL A B ν w = cylinderC A B ν (cexp w) := by
  rw [← cylL_log A B ν (Complex.exp_ne_zero w), log_exp h1 h2]

theorem hasDerivAt_cylL (A B ν w : ℂ) :
    HasDerivAt (cylL A B ν) (ν * cylL A B ν w - cexp w * cylL A B (ν + 1) w) w := by
  have h := deriv_eq_of_strip (differentiable_cylL A B ν) (differentiable_cylL A B (ν + 1))
    (fun w h1 h2 => cylL_strip A B ν h1 h2.le) (fun w h1 h2 => cylL_strip A B (ν + 1) h1 h2.le)
    (fun z hz => hasDerivAt_cylinderC A B ν hz) w
  rw [← h]
  exact (differentiable_cylL A B ν w).hasDerivAt

theorem cylL_rec (A B ν w : ℂ) :
    cexp w * (cylL A B (ν - 1) w + cylL A B (ν + 1) w) = 2 * ν * cylL A B ν w := by
  refine eq_of_strip (F := fun w => cexp w * (cylL A B (ν - 1) w + cylL A B (ν + 1) w))
    (G := fun w => 2 * ν * cylL A B ν w)
    (Complex.differentiable_exp.mul ((differentiable_cylL A B _).add (differentiable_cylL A B _)))
    ((differentiable_const _).mul (differentiable_cylL A B _)) (fun v h1 h2 => ?_) w
  beta_reduce
  rw [cylL_strip A B _ h1 h2.le, cylL_strip A B _ h1 h2.le, cylL_strip A B _ h1 h2.le,
    cylinderC_rec A B ν (Complex.exp_ne_zero v)]
  have := Complex.exp_ne_zero v
  field_simp

theorem hasDerivAt_cylL_sub (A B ν w : ℂ) :
    HasDerivAt (cylL A B ν) (cexp w * cylL A B (ν - 1) w - ν * cylL A B ν w) w :=
  (hasDerivAt_cylL A B ν w).congr_deriv (by linear_combination -cylL_rec A B ν w)

/-! ### Iterated derivatives of a ladder -/

theorem ladder_iteratedDeriv {F : ℕ → ℂ → ℂ} {c : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ k, ∀ z ∈ U, HasDerivAt (F k) (c * F (k + 1) z) z) (k : ℕ) :
    ∀ z ∈ U, iteratedDeriv k (F 0) z = c ^ k * F k z := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have he : iteratedDeriv k (F 0) =ᶠ[𝓝 z] fun w => c ^ k * F k w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) ih
    rw [iteratedDeriv_succ, he.deriv_eq, ((h k z hz).const_mul (c ^ k)).deriv, pow_succ]; ring

/-- Taylor's series and Cauchy's estimate for a ladder on a disk. -/
theorem ladder_taylor {F : ℕ → ℂ → ℂ} {c z₀ : ℂ} {R : ℝ}
    (h : ∀ k, ∀ z ∈ ball z₀ R, HasDerivAt (F k) (c * F (k + 1) z) z) :
    (∀ z ∈ ball z₀ R, HasSum (fun k : ℕ => (z - z₀) ^ k / (k ! : ℂ) * (c ^ k * F k z₀)) (F 0 z)) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖c ^ k * F k z₀‖ ≤ M * k ! / ρ ^ k := by
  have hd : DifferentiableOn ℂ (F 0) (ball z₀ R) := fun z hz =>
    (h 0 z hz).differentiableAt.differentiableWithinAt
  constructor
  · intro z hz
    have hR : 0 < R := pos_of_mem_ball hz
    have hs := Complex.hasSum_taylorSeries_on_ball hd hz
    refine hs.congr_fun fun k => ?_
    rw [ladder_iteratedDeriv isOpen_ball h k z₀ (mem_ball_self hR), smul_eq_mul, smul_eq_mul]
    ring
  · intro ρ hρ hρR
    have hsub : closedBall z₀ ρ ⊆ ball z₀ R := closedBall_subset_ball hρR
    obtain ⟨M, hM⟩ := (isCompact_sphere z₀ ρ).exists_bound_of_continuousOn
      (hd.continuousOn.mono (sphere_subset_closedBall.trans hsub))
    refine ⟨max M 0, le_max_right _ _, fun k => ?_⟩
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ
      ((hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
      (fun z hz => (hM z hz).trans (le_max_left M 0))
    rw [ladder_iteratedDeriv isOpen_ball h k z₀ (mem_ball_self (hρ.trans hρR))] at h1
    exact h1.trans (le_of_eq (by ring))

/-! ### The two ladders -/

noncomputable def multG (A B ν w₀ t : ℂ) : ℂ := cexp (-(ν * (log t / 2))) * cylL A B ν (w₀ + log t / 2)
noncomputable def multG' (A B ν w₀ t : ℂ) : ℂ := cexp (ν * (log t / 2)) * cylL A B ν (w₀ + log t / 2)

theorem ball_one_slit {t : ℂ} (ht : t ∈ ball (1 : ℂ) 1) : t ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have h := (abs_le.1 (abs_re_le_norm (t - 1))).1
  rw [mem_ball_iff_norm] at ht
  rw [sub_re, one_re] at h; linarith

theorem hasDerivAt_multG (A B ν w₀ : ℂ) {t : ℂ} (ht : t ∈ ball (1 : ℂ) 1) :
    HasDerivAt (multG A B ν w₀) (-(cexp w₀ / 2) * multG A B (ν + 1) w₀ t) t ∧
    HasDerivAt (multG' A B ν w₀) (cexp w₀ / 2 * multG' A B (ν - 1) w₀ t) t := by
  have hs := ball_one_slit ht
  have ht0 := slitPlane_ne_zero hs
  have hl : HasDerivAt (fun t => log t / 2) (t⁻¹ / 2) t := (hasDerivAt_log hs).div_const 2
  have hw : HasDerivAt (fun t => w₀ + log t / 2) (t⁻¹ / 2) t := hl.const_add w₀
  have he : cexp (log t / 2) * cexp (log t / 2) = t := by
    rw [← Complex.exp_add, add_halves, Complex.exp_log ht0]
  have hE := Complex.exp_ne_zero (log t / 2)
  have hk : cexp (log t / 2) * t⁻¹ = (cexp (log t / 2))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    calc _ = cexp (log t / 2) * cexp (log t / 2) * t⁻¹ := by ring
      _ = 1 := by rw [he, mul_inv_cancel₀ ht0]
  have hx : HasDerivAt (fun t => -(ν * (log t / 2))) (-(ν * (t⁻¹ / 2))) t := (hl.const_mul ν).neg
  constructor
  · have e1 : cexp (-((ν + 1) * (log t / 2))) = cexp (-(ν * (log t / 2))) * (cexp (log t / 2))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    refine (hx.cexp.mul ((hasDerivAt_cylL A B ν (w₀ + log t / 2)).comp t hw)).congr_deriv ?_
    simp only [multG, Function.comp_apply]
    rw [e1, Complex.exp_add w₀, ← hk]
    ring
  · have e1 : cexp ((ν - 1) * (log t / 2)) = cexp (ν * (log t / 2)) * (cexp (log t / 2))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    refine ((hl.const_mul ν).cexp.mul
      ((hasDerivAt_cylL_sub A B ν (w₀ + log t / 2)).comp t hw)).congr_deriv ?_
    simp only [multG', Function.comp_apply]
    rw [e1, Complex.exp_add w₀, ← hk]
    ring

theorem multG_ladder (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∀ k : ℕ, ∀ t ∈ ball (1 : ℂ) 1, HasDerivAt (multG A B (ν + k) (log z))
      (-(z / 2) * multG A B (ν + (k + 1 : ℕ)) (log z) t) t) ∧
    ∀ k : ℕ, ∀ t ∈ ball (1 : ℂ) 1, HasDerivAt (multG' A B (ν - k) (log z))
      (z / 2 * multG' A B (ν - (k + 1 : ℕ)) (log z) t) t := by
  constructor
  · intro k t ht
    have h := (hasDerivAt_multG A B (ν + k) (log z) ht).1
    rwa [Complex.exp_log hz, add_assoc, ← Nat.cast_succ] at h
  · intro k t ht
    have h := (hasDerivAt_multG A B (ν - k) (log z) ht).2
    rwa [Complex.exp_log hz, sub_sub, ← Nat.cast_succ] at h

theorem multG_one (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    multG A B ν (log z) 1 = cylinderC A B ν z ∧ multG' A B ν (log z) 1 = cylinderC A B ν z := by
  simp [multG, multG', cylL_log A B ν hz]

theorem multG_sq (A B ν : ℂ) {z lam : ℂ} (hz : z ≠ 0) (hre : 0 < lam.re)
    (harg : arg z + arg lam ∈ Ioc (-π) π) :
    multG A B ν (log z) (lam ^ 2) = lam ^ (-ν) * cylinderC A B ν (lam * z) ∧
    multG' A B ν (log z) (lam ^ 2) = lam ^ ν * cylinderC A B ν (lam * z) := by
  have hl0 : lam ≠ 0 := by intro e; rw [e, zero_re] at hre; exact lt_irrefl _ hre
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have h1 : log (lam ^ 2) = 2 * log lam := by
    rw [sq, Complex.log_mul hl0 hl0 ⟨by linarith, by linarith⟩]; ring
  have h2 : log z + log (lam ^ 2) / 2 = log (lam * z) := by
    rw [h1, mul_div_cancel_left₀ _ two_ne_zero, Complex.log_mul hl0 hz (by rwa [add_comm])]; ring
  have h3 : log (lam ^ 2) / 2 = log lam := by rw [h1, mul_div_cancel_left₀ _ two_ne_zero]
  rw [multG, multG', h2, h3, cylL_log A B ν (mul_ne_zero hl0 hz), cpow_def_of_ne_zero hl0,
    cpow_def_of_ne_zero hl0]
  constructor <;> (congr 2; ring)

/-! ### DLMF 10.23.1 -/

/-- **DLMF 10.23.1**, upper signs (`|λ² − 1| < 1`): `𝒞_ν(λz) = λ^ν∑ (−1)^k(λ²−1)^k(½z)^k/k!·𝒞_{ν+k}(z)`,
for `ℜλ > 0` (the branch with `λ^ν = 1` at `λ = 1`) and `ph z + ph λ ∈ (−π, π]`, where `𝒞_ν(λz)` is the
principal value. -/
theorem dlmf_10_23_1_upper (A B ν : ℂ) {z lam : ℂ} (hz : z ≠ 0) (h : ‖lam ^ 2 - 1‖ < 1)
    (hre : 0 < lam.re) (harg : arg z + arg lam ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => lam ^ ν * ((-1) ^ k * (lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) *
      cylinderC A B (ν + k) z)) (cylinderC A B ν (lam * z)) := by
  have hl0 : lam ≠ 0 := by intro e; rw [e, zero_re] at hre; exact lt_irrefl _ hre
  have hs := (ladder_taylor (F := fun k => multG A B (ν + k) (log z))
    (multG_ladder A B ν hz).1).1 (lam ^ 2) (by rwa [mem_ball_iff_norm])
  simp only [Nat.cast_zero, add_zero, (multG_one A B _ hz).1] at hs
  rw [(multG_sq A B ν hz hre harg).1] at hs
  have h2 := hs.mul_left (lam ^ ν)
  rw [← mul_assoc, ← cpow_add _ _ hl0, add_neg_cancel, cpow_zero, one_mul] at h2
  refine h2.congr_fun fun k => ?_
  rw [show -(z / 2) = -1 * (1 / 2 * z) by ring, mul_pow (-1 : ℂ) (1 / 2 * z) k]; ring

/-- **DLMF 10.23.1**, lower signs: `𝒞_ν(λz) = λ^{−ν}∑ (λ²−1)^k(½z)^k/k!·𝒞_{ν−k}(z)`. -/
theorem dlmf_10_23_1_lower (A B ν : ℂ) {z lam : ℂ} (hz : z ≠ 0) (h : ‖lam ^ 2 - 1‖ < 1)
    (hre : 0 < lam.re) (harg : arg z + arg lam ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => lam ^ (-ν) * ((lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) *
      cylinderC A B (ν - k) z)) (cylinderC A B ν (lam * z)) := by
  have hl0 : lam ≠ 0 := by intro e; rw [e, zero_re] at hre; exact lt_irrefl _ hre
  have hs := (ladder_taylor (F := fun k => multG' A B (ν - k) (log z))
    (multG_ladder A B ν hz).2).1 (lam ^ 2) (by rwa [mem_ball_iff_norm])
  simp only [Nat.cast_zero, sub_zero, (multG_one A B _ hz).2] at hs
  rw [(multG_sq A B ν hz hre harg).2] at hs
  have h2 := hs.mul_left (lam ^ (-ν))
  rw [← mul_assoc, ← cpow_add _ _ hl0, neg_add_cancel, cpow_zero, one_mul] at h2
  refine h2.congr_fun fun k => ?_
  rw [show z / 2 = 1 / 2 * z by ring]; ring

/-- `d/du E(ν; u) = −E(ν+1; u)`, `E(ν; u) = ∑ c_k(ν)u^k`. -/
theorem hasDerivAt_pseries_besselC (ν u : ℂ) :
    HasDerivAt (pseries (besselC ν)) (-pseries (besselC (ν + 1)) u) u := by
  refine ((besselC_entire ν).hasDerivAt u).congr_deriv ?_
  rw [pseries, pseries, ← tsum_neg]
  refine tsum_congr fun k => ?_
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [pshift, besselC, besselC, Nat.factorial_succ, pow_succ,
    show ν + ((k + 1 : ℕ) : ℂ) + 1 = ν + 1 + k + 1 by push_cast; ring]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (-(-1 : ℂ) ^ k * (k ! : ℂ)⁻¹ * (Gamma (ν + 1 + k + 1))⁻¹ * u ^ k) *
    mul_inv_cancel₀ hk

/-- 10.23.1 for `𝒞 = J`, upper signs, with no restriction on `λ`: the multivalued factor `(½z)^ν` is
split off, `λ^{−ν}J_ν(λz) = (½z)^ν∑ c_k(ν)(¼λ²z²)^k`. -/
theorem hasSum_mult_besselJ (ν lam : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * (lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) *
      besselJ (ν + k) z) ((1 / 2 * z) ^ ν * besselE ν (lam * z)) := by
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  set F : ℕ → ℂ → ℂ := fun k t => pseries (besselC (ν + k)) (1 / 4 * z ^ 2 * t) with hF
  have hd : ∀ k, ∀ t ∈ ball (1 : ℂ) (‖lam ^ 2 - 1‖ + 1),
      HasDerivAt (F k) (-(1 / 4 * z ^ 2) * F (k + 1) t) t := fun k t _ => by
    have h1 : HasDerivAt (fun t : ℂ => 1 / 4 * z ^ 2 * t) (1 / 4 * z ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (1 / 4 * z ^ 2)
    refine ((hasDerivAt_pseries_besselC (ν + k) _).comp t h1).congr_deriv ?_
    simp only [hF]; push_cast; rw [add_assoc]; ring
  have hs := ((ladder_taylor hd).1 (lam ^ 2) (by rw [mem_ball_iff_norm]; linarith)).mul_left
    ((1 / 2 * z) ^ ν)
  have e0 : F 0 (lam ^ 2) = besselE ν (lam * z) := by
    simp only [hF, Nat.cast_zero, add_zero, besselE, pseries]
    refine tsum_congr fun k => ?_
    rw [mul_pow lam]; ring
  rw [e0] at hs
  refine hs.congr_fun fun k => ?_
  have e1 : F k 1 = besselE (ν + k) z := by simp only [hF, mul_one, besselE, pseries]
  rw [e1, besselJ_eq_mul_besselE, cpow_add _ _ hz2, cpow_natCast,
    show (-(1 / 4 * z ^ 2)) ^ k = (-1) ^ k * ((1 / 2 * z) ^ k * (1 / 2 * z) ^ k) by
      rw [← mul_pow, ← mul_pow]; congr 1; ring]
  ring

/-- **DLMF 10.23.1**, `𝒞 = J`, upper signs: no restriction on `λ ≠ 0` (principal values when
`ph z + ph λ ∈ (−π, π]`). -/
theorem dlmf_10_23_1_J (ν : ℂ) {z lam : ℂ} (hz : z ≠ 0) (hl : lam ≠ 0)
    (harg : arg z + arg lam ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => lam ^ ν * ((-1) ^ k * (lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) *
      besselJ (ν + k) z)) (besselJ ν (lam * z)) := by
  have h := (hasSum_mult_besselJ ν lam hz).mul_left (lam ^ ν)
  have e : (1 / 2 * (lam * z)) ^ ν = lam ^ ν * (1 / 2 * z) ^ ν := by
    have h2 : (0 : ℝ) < 1 / 2 := by norm_num
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, ofReal_pos_mul_cpow h2, ofReal_pos_mul_cpow h2,
      cpow_def_of_ne_zero (mul_ne_zero hl hz), Complex.log_mul hl hz (by rwa [add_comm]), add_mul,
      Complex.exp_add, ← cpow_def_of_ne_zero hl, ← cpow_def_of_ne_zero hz]
    ring
  rw [← mul_assoc, ← e, ← besselJ_eq_mul_besselE] at h
  exact h

/-! ### Growth in the order -/

/-- `‖𝒞_{ν±k}(z)‖ ≤ Mk!r^k` for every `r > 2/|z|`. -/
theorem exists_cylinderC_growth (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 2 / ‖z‖ < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖cylinderC A B (ν + k) z‖ ≤ M * k ! * r ^ k ∧
      ‖cylinderC A B (ν - k) z‖ ≤ M * k ! * r ^ k := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hr0 : 0 < r := lt_trans (by positivity) hr
  set ρ := 2 / ‖z‖ / r with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hr0]; exact hr
  obtain ⟨M1, h10, h1⟩ := (ladder_taylor (F := fun k => multG A B (ν + k) (log z))
    (multG_ladder A B ν hz).1).2 ρ hρ0 hρ1
  obtain ⟨M2, h20, h2⟩ := (ladder_taylor (F := fun k => multG' A B (ν - k) (log z))
    (multG_ladder A B ν hz).2).2 ρ hρ0 hρ1
  have key : ∀ {c x : ℂ} {M : ℝ} (k : ℕ), 0 ≤ M → ‖c‖ = ‖z‖ / 2 → ‖c ^ k * x‖ ≤ M * k ! / ρ ^ k →
      ‖x‖ ≤ M * k ! * r ^ k := fun {c x M} k hM hc h => by
    rw [norm_mul, norm_pow, hc] at h
    have e : ρ ^ k * (‖z‖ / 2) ^ k * r ^ k = 1 := by
      rw [← mul_pow, ← mul_pow, hρ]; field_simp; exact one_pow k
    have hp : 0 < (‖z‖ / 2) ^ k := by positivity
    calc ‖x‖ = (‖z‖ / 2) ^ k * ‖x‖ * (ρ ^ k * r ^ k) := by linear_combination (-‖x‖) * e
      _ ≤ M * k ! / ρ ^ k * (ρ ^ k * r ^ k) := by gcongr
      _ = _ := by field_simp
  refine ⟨M1 + M2, by positivity, fun k => ⟨?_, ?_⟩⟩
  · have h3 := h1 k
    rw [(multG_one A B _ hz).1] at h3
    refine (key k h10 (by rw [norm_neg, norm_div]; norm_num) h3).trans ?_
    gcongr; linarith
  · have h3 := h2 k
    rw [(multG_one A B _ hz).2] at h3
    refine (key k h20 (by rw [norm_div]; norm_num) h3).trans ?_
    gcongr; linarith

end Azurite.DLMF
