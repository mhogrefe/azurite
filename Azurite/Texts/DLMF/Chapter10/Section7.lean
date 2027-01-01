/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section6
public import Azurite.Texts.DLMF.Chapter10.Section3
public import Azurite.Texts.DLMF.Chapter8.Section2
public import Azurite.Texts.DLMF.Chapter1.Section10Schottky
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# DLMF §10.7: Limiting forms

§10.7(i), `z → 0`: "`∼`" is Mathlib's `IsEquivalent` along `𝓝[≠] 0` (every direction of
approach, the principal branches being defined on all of `ℂ ∖ {0}`). With `w = ½z`,
`J_ν = w^ν G_ν(w²)` and `G_ν(0) = 1/Γ(ν + 1)`, each statement reduces to a limit of
`f(z) · w^{±ν}` (`isEquivalent_of_tendsto_mul`):

* 10.7.3 (`dlmf_10_7_3`) from the continuity of `G_ν`;
* 10.7.4, 10.7.5 for `ν ∉ ℤ` from 10.2.3; for `ν = n ≥ 1` from 10.2.4 with
  `∂J_ν/∂ν = ln w J_ν + w^ν ∑ c_k′(ν) w^{2k}`, the only surviving term being
  `c₀′(−n) = (1/Γ)′(1 − n) = (−1)^{n−1}(n − 1)!` (`hasDerivAt_inv_Gamma_neg_nat`);
* 10.7.1, 10.7.2 with `Y₀ = (2/π)(ln w J₀ + ∑ c_k′(0) w^{2k})` and `|ln z| → ∞`;
* 10.7.6 as an explicit bound: the remainder divided by `e^{|ν ph z|}` tends to `0`;
* 10.7.7 and its companions for `H_{−ν}` (via 10.4.6).

§10.7(ii), `z → ∞` (10.7.8): DEFERRED to §10.17 (Hankel's expansions).
-/

open Complex Filter Topology Set Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Tools -/

theorem tendsto_half_mul_nhdsNE : Tendsto (fun z : ℂ => 1 / 2 * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun z : ℂ => 1 / 2 * z) (𝓝 0) (𝓝 (1 / 2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    exact mul_ne_zero (by norm_num) hz

theorem tendsto_quarter_sq_nhds : Tendsto (fun z : ℂ => 1 / 4 * z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have : Tendsto (fun z : ℂ => 1 / 4 * z ^ 2) (𝓝 0) (𝓝 (1 / 4 * 0 ^ 2)) :=
    (continuous_const.mul (continuous_pow 2)).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

/-- `G(¼z²) → a₀` as `z → 0`. -/
theorem tendsto_qser {a : ℕ → ℂ} (ha : IsEntireCoeff a) :
    Tendsto (fun z => pseries a (1 / 4 * z ^ 2)) (𝓝[≠] 0) (𝓝 (a 0)) := by
  have hc : ContinuousAt (pseries a) 0 := (ha.hasDerivAt 0).continuousAt
  rw [← pseries_zero a]
  exact hc.tendsto.comp tendsto_quarter_sq_nhds

/-- `w^a → 0` as `w → 0` when `ℜa > 0`. -/
theorem tendsto_cpow_nhdsNE {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun w : ℂ => w ^ a) (𝓝[≠] 0) (𝓝 0) := by
  have hn : Tendsto (fun w : ℂ => ‖w‖ ^ a.re * Real.exp (π * |a.im|)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    have h2 := ((Real.continuousAt_rpow_const 0 a.re (Or.inr ha.le)).tendsto.comp this).mul_const
      (Real.exp (π * |a.im|))
    simpa [Real.zero_rpow ha.ne'] using h2
  exact squeeze_zero_norm (fun w => norm_cpow_le_exp w a) hn

/-- `w^a ln w → 0` as `w → 0` when `ℜa > 0`. -/
theorem tendsto_cpow_mul_log_nhdsNE {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun w : ℂ => w ^ a * log w) (𝓝[≠] 0) (𝓝 0) := by
  have hnorm : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  have hr : Tendsto (fun x : ℝ => x ^ a.re * (|Real.log x| + π) * Real.exp (π * |a.im|))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => |Real.log x * x ^ a.re|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero ha).abs
    have h2 : Tendsto (fun x : ℝ => x ^ a.re) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 a.re (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow ha.ne'] using this
    have h3 := (h1.add (h2.mul_const π)).mul_const (Real.exp (π * |a.im|))
    simp only [zero_add, zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]; ring
  refine squeeze_zero_norm (fun w => ?_) (hr.comp hnorm)
  rw [norm_mul]
  calc ‖w ^ a‖ * ‖log w‖ ≤ ‖w‖ ^ a.re * Real.exp (π * |a.im|) * (|Real.log ‖w‖| + π) :=
        mul_le_mul (norm_cpow_le_exp w a) (norm_log_le w) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Function.comp]; ring

/-- `1/ln w → 0` as `w → 0`. -/
theorem tendsto_inv_log_nhdsNE : Tendsto (fun w : ℂ => (log w)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hnorm : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  have h1 : Tendsto (fun x : ℝ => |Real.log x|⁻¹) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop
  refine squeeze_zero_norm' ?_ (h1.comp hnorm)
  filter_upwards [hnorm.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with w hw
  have hlt : Real.log ‖w‖ < 0 := Real.log_neg hw.1 hw.2
  have hle : |Real.log ‖w‖| ≤ ‖log w‖ := by
    rw [← log_re]; exact abs_re_le_norm _
  rw [norm_inv, Function.comp_apply]
  exact inv_anti₀ (abs_pos.2 hlt.ne) hle

/-- If `f · g → c ≠ 0` and `g ≠ 0` eventually, then `f ∼ c/g`. -/
theorem isEquivalent_of_tendsto_mul {f g : ℂ → ℂ} {l : Filter ℂ} {c : ℂ} (hc : c ≠ 0)
    (hg : ∀ᶠ z in l, g z ≠ 0) (h : Tendsto (fun z => f z * g z) l (𝓝 c)) :
    f ~[l] fun z => c * (g z)⁻¹ := by
  refine isEquivalent_of_tendsto_one ?_
  have : Tendsto (fun z => f z * g z / c) l (𝓝 (c / c)) := h.div_const c
  rw [div_self hc] at this
  refine this.congr' ?_
  filter_upwards [hg] with z hz
  simp only [Pi.div_apply]
  field_simp

theorem half_cpow_ne_zero {z : ℂ} (hz : z ≠ 0) (a : ℂ) : (1 / 2 * z) ^ a ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (half_mul_ne_zero hz))

theorem eventually_half_cpow_ne_zero (a : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (1 / 2 * z) ^ a ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0) using half_cpow_ne_zero hz a

theorem besselC_zero_eq (ν : ℂ) : besselC ν 0 = (Gamma (ν + 1))⁻¹ := by
  simp [besselC]

/-! ### `1/Γ` at its zeros -/

theorem inv_Gamma_eq_prod (s : ℂ) (k : ℕ) :
    (Gamma s)⁻¹ = (∏ j ∈ Finset.range k, (s + j)) * (Gamma (s + k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, inv_Gamma_eq_mul_inv_Gamma_add_one (s + k), Finset.prod_range_succ]
    push_cast; ring_nf

theorem prod_sub_nat (m : ℕ) : ∏ j ∈ Finset.range m, ((j : ℂ) - m) = (-1) ^ m * m ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have e : ∏ j ∈ Finset.range m, (((j + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) =
        ∏ j ∈ Finset.range m, ((j : ℂ) - m) :=
      Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [e, ih, Nat.factorial_succ]
    push_cast; ring

/-- `(1/Γ)′(−m) = (−1)^m m!`. -/
theorem hasDerivAt_inv_Gamma_neg_nat (m : ℕ) :
    HasDerivAt (fun s => (Gamma s)⁻¹) ((-1) ^ m * m !) (-(m : ℂ)) := by
  set R : ℂ → ℂ := fun s => (∏ j ∈ Finset.range m, (s + j)) * (Gamma (s + (m + 1 : ℕ)))⁻¹
  have e : (fun s => (Gamma s)⁻¹) = fun s => (s + m) * R s := by
    funext s
    rw [inv_Gamma_eq_prod s (m + 1), Finset.prod_range_succ]
    simp only [R]; ring
  have hR : DifferentiableAt ℂ R (-(m : ℂ)) :=
    (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => ∏ j ∈ Finset.range m, (s + j)) _).mul
      ((differentiable_one_div_Gamma.comp (differentiable_id.add_const _)) _)
  rw [e]
  have := ((hasDerivAt_id (-(m : ℂ))).add_const (m : ℂ)).mul hR.hasDerivAt
  refine this.congr_deriv ?_
  simp only [id, neg_add_cancel, zero_mul, add_zero, one_mul, R]
  have hp : ∏ j ∈ Finset.range m, (-(m : ℂ) + j) = (-1) ^ m * m ! := by
    rw [← prod_sub_nat]; exact Finset.prod_congr rfl fun j _ => by ring
  rw [hp, show -(m : ℂ) + ((m + 1 : ℕ) : ℂ) = 1 by push_cast; ring, Complex.Gamma_one, inv_one,
    mul_one]

/-- `c₀′(−n) = (−1)^{n−1} (n−1)!` for `n ≥ 1`. -/
theorem besselCD_neg_nat_zero (n : ℕ) :
    besselCD (-((n + 1 : ℕ) : ℂ)) 0 = (-1) ^ n * n ! := by
  have h0 := hasDerivAt_inv_Gamma_neg_nat n
  rw [show -(n : ℂ) = -((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring] at h0
  have h := h0.comp_add_const (-((n + 1 : ℕ) : ℂ)) 1
  have e : (fun μ => besselC μ 0) = fun x => (Gamma (x + 1))⁻¹ := funext besselC_zero_eq
  rw [besselCD, e]
  exact h.deriv

/-! ### 10.7.3 -/

theorem tendsto_besselJ_mul (ν : ℂ) :
    Tendsto (fun z => besselJ ν z * ((1 / 2 * z) ^ ν)⁻¹) (𝓝[≠] 0) (𝓝 (Gamma (ν + 1))⁻¹) := by
  rw [← besselC_zero_eq]
  refine (tendsto_qser (besselC_entire ν)).congr' ?_
  filter_upwards [eventually_half_cpow_ne_zero ν] with z hz
  rw [besselJ_eq_G, mul_comm ((1 / 2 * z) ^ ν), mul_assoc, mul_inv_cancel₀ hz, mul_one]

/-- **DLMF 10.7.3**: `J_ν(z) ∼ (½z)^ν/Γ(ν+1)` as `z → 0`, `ν ≠ −1, −2, …`. -/
theorem dlmf_10_7_3 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -((n + 1 : ℕ) : ℂ)) :
    besselJ ν ~[𝓝[≠] 0] fun z => (1 / 2 * z) ^ ν / Gamma (ν + 1) := by
  have hΓ : Gamma (ν + 1) ≠ 0 := Complex.Gamma_ne_zero fun m h => hν m (by
    rw [show ν = ν + 1 - 1 by ring, h]; push_cast; ring)
  have h := isEquivalent_of_tendsto_mul (inv_ne_zero hΓ)
    ((eventually_half_cpow_ne_zero ν).mono fun z hz => inv_ne_zero hz) (tendsto_besselJ_mul ν)
  refine h.congr_right ?_
  filter_upwards with z
  rw [inv_inv, mul_comm, ← div_eq_mul_inv]

/-! ### `Y_ν` for `ν ∉ ℤ` -/

theorem cpow_mul_cpow_neg {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    (1 / 2 * z) ^ a * (1 / 2 * z) ^ (-a) = 1 := by
  rw [cpow_neg, mul_inv_cancel₀ (half_cpow_ne_zero hz a)]

/-- `w^ν Y_ν(z) → −Γ(ν)/π` for `ν ∉ ℤ` with `ℜν > 0` or `cos νπ = 0`. -/
theorem tendsto_besselY_mul_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n)
    (h : 0 < ν.re ∨ cos (ν * π) = 0) :
    Tendsto (fun z => besselY ν z * (1 / 2 * z) ^ ν) (𝓝[≠] 0) (𝓝 (-Gamma ν / π)) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- `Y_ν w^ν = (cos νπ · w^{2ν} G_ν − G_{−ν}) / sin νπ`
  have hA : Tendsto (fun z => cos (ν * π) * ((1 / 2 * z) ^ (2 * ν) *
      pseries (besselC ν) (1 / 4 * z ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
    rcases h with h | h
    · have h1 := (tendsto_cpow_nhdsNE (a := 2 * ν) (by simp; linarith)).comp
        tendsto_half_mul_nhdsNE
      have := (h1.mul (tendsto_qser (besselC_entire ν))).const_mul (cos (ν * π))
      simpa using this
    · simp [h]
  have hB := (tendsto_qser (besselC_entire (-ν)))
  have hlim := (hA.sub hB).div_const (sin (ν * π))
  have hval : (0 - besselC (-ν) 0) / sin (ν * π) = -Gamma ν / π := by
    rw [besselC_zero_eq, show -ν + 1 = 1 - ν by ring]
    have hr := Complex.Gamma_mul_Gamma_one_sub ν
    have hΓ : Gamma ν ≠ 0 := Complex.Gamma_ne_zero fun m hm => hν (-m) (by push_cast; exact hm)
    have hΓ1 : Gamma (1 - ν) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr
      exact (div_ne_zero hπ (by rwa [mul_comm])) hr.symm
    rw [mul_comm (π : ℂ) ν] at hr
    have hr' : Gamma ν * Gamma (1 - ν) * sin (ν * π) = π := by rw [hr, div_mul_cancel₀ _ hs]
    field_simp
    linear_combination hr'
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [dlmf_10_2_3 hν, besselJ_eq_G, besselJ_eq_G (-ν)]
  have h2 : (1 / 2 * z) ^ (2 * ν) = (1 / 2 * z) ^ ν * (1 / 2 * z) ^ ν := by
    rw [two_mul, cpow_add _ _ (half_mul_ne_zero hz)]
  have h3 := cpow_mul_cpow_neg hz ν
  rw [h2]
  generalize (1 / 2 * z) ^ (-ν) = q at h3 ⊢
  generalize (1 / 2 * z) ^ ν = p at h3 ⊢
  generalize pseries (besselC (-ν)) (1 / 4 * z ^ 2) = B
  generalize pseries (besselC ν) (1 / 4 * z ^ 2) = A
  field_simp
  linear_combination B * h3

/-! ### `Y_n` for `n ≥ 1` -/

theorem tendsto_besselY_mul_nat (n : ℕ) :
    Tendsto (fun z => besselY ((n + 1 : ℕ) : ℂ) z * (1 / 2 * z) ^ ((n + 1 : ℕ) : ℂ)) (𝓝[≠] 0)
      (𝓝 (-Gamma ((n + 1 : ℕ) : ℂ) / π)) := by
  set N : ℂ := ((n + 1 : ℕ) : ℂ)
  have hN : 0 < (2 * N).re := by simp [N]; positivity
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hw := tendsto_half_mul_nhdsNE
  -- the four pieces
  have t1 := ((tendsto_cpow_mul_log_nhdsNE hN).comp hw).mul (tendsto_qser (besselC_entire N))
  have t2 := ((tendsto_cpow_nhdsNE hN).comp hw).mul (tendsto_qser (besselCD_entire N))
  have t3 := tendsto_qser (besselCD_entire (-N))
  have hlim := ((t1.add t2).const_mul (1 / (π : ℂ))).add
    ((t1.const_mul ((-1 : ℂ) ^ (n + 1 : ℤ))).add t3 |>.const_mul ((-1 : ℂ) ^ (n + 1 : ℤ) / π))
  have hval : 1 / (π : ℂ) * (0 * besselC N 0 + 0 * besselCD N 0) +
      (-1 : ℂ) ^ (n + 1 : ℤ) / π * ((-1 : ℂ) ^ (n + 1 : ℤ) * (0 * besselC N 0) +
        besselCD (-N) 0) = -Gamma N / π := by
    rw [besselCD_neg_nat_zero, show N = (n : ℂ) + 1 by simp [N],
      Complex.Gamma_nat_eq_factorial]
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
    have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    linear_combination (-(n ! : ℂ)) * hsq
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  have hq := half_mul_ne_zero hz
  simp only [Function.comp]
  have e : N = ((n + 1 : ℤ) : ℂ) := by simp [N]
  rw [e, dlmf_10_2_4, ← e, besselJD_eq _ hz, besselJD_eq _ hz]
  have hJn : besselJ (-N) z = (-1 : ℂ) ^ (n + 1 : ℤ) * besselJ N z := by
    rw [e, besselJ_neg_int]
  rw [hJn, besselJ_eq_G N, qser, qser]
  have h2 : (1 / 2 * z) ^ (2 * N) = (1 / 2 * z) ^ N * (1 / 2 * z) ^ N := by
    rw [two_mul, cpow_add _ _ hq]
  have h3 := cpow_mul_cpow_neg hz N
  rw [h2]
  generalize (1 / 2 * z) ^ (-N) = q at h3 ⊢
  generalize (1 / 2 * z) ^ N = p at h3 ⊢
  linear_combination (-((-1 : ℂ) ^ (n + 1 : ℤ) / π * pseries (besselCD (-N)) (1 / 4 * z ^ 2))) * h3

/-- `w^ν Y_ν(z) → −Γ(ν)/π` when `ℜν > 0`. -/
theorem tendsto_besselY_mul_of_re_pos {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun z => besselY ν z * (1 / 2 * z) ^ ν) (𝓝[≠] 0) (𝓝 (-Gamma ν / π)) := by
  by_cases hi : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hi
    have hn : 0 < n := by simpa using hν
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
    simpa using tendsto_besselY_mul_nat m
  · push Not at hi
    exact tendsto_besselY_mul_of_not_int hi (Or.inl hν)

theorem Gamma_ne_zero_of_re_pos {ν : ℂ} (hν : 0 < ν.re) : Gamma ν ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos hν

/-- **DLMF 10.7.4**: `Y_ν(z) ∼ −(1/π) Γ(ν) (½z)^{−ν}` as `z → 0`, for `ℜν > 0`. -/
theorem dlmf_10_7_4 {ν : ℂ} (hν : 0 < ν.re) :
    besselY ν ~[𝓝[≠] 0] fun z => -(1 / π) * Gamma ν * (1 / 2 * z) ^ (-ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := isEquivalent_of_tendsto_mul (div_ne_zero (neg_ne_zero.2 (Gamma_ne_zero_of_re_pos hν))
    hπ) (eventually_half_cpow_ne_zero ν) (tendsto_besselY_mul_of_re_pos hν)
  refine h.congr_right ?_
  filter_upwards with z
  rw [cpow_neg]; ring

/-- **DLMF 10.7.4** for `ν = −½, −³⁄₂, −⁵⁄₂, …`. -/
theorem dlmf_10_7_4_half {ν : ℂ} (hm : ∃ m : ℕ, ν = -((m : ℂ) + 1 / 2)) :
    besselY ν ~[𝓝[≠] 0] fun z => -(1 / π) * Gamma ν * (1 / 2 * z) ^ (-ν) := by
  obtain ⟨m, hm⟩ := hm
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hc : cos (ν * π) = 0 := by
    rw [Complex.cos_eq_zero_iff]
    exact ⟨-(m : ℤ) - 1, by rw [hm]; push_cast; ring⟩
  have hν : ∀ n : ℤ, ν ≠ n := by
    intro n h
    have := congrArg Complex.re (hm.symm.trans h)
    simp only [neg_re, add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat,
      intCast_re] at this
    have h1 : ((2 * n + 2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have h2 : (2 * n + 2 * m + 1 : ℤ) = 0 := by exact_mod_cast h1
    omega
  have hΓ : Gamma ν ≠ 0 := Complex.Gamma_ne_zero fun k hk => hν (-k) (by push_cast; exact hk)
  have h := isEquivalent_of_tendsto_mul (div_ne_zero (neg_ne_zero.2 hΓ) hπ)
    (eventually_half_cpow_ne_zero ν) (tendsto_besselY_mul_of_not_int hν (Or.inr hc))
  refine h.congr_right ?_
  filter_upwards with z
  rw [cpow_neg]; ring

/-- **DLMF 10.7.5**: `Y_{−ν}(z) ∼ −(1/π) cos(νπ) Γ(ν) (½z)^{−ν}`, `ℜν > 0`, `ν ≠ ½, ³⁄₂, …`. -/
theorem dlmf_10_7_5 {ν : ℂ} (hν : 0 < ν.re) (hh : ∀ m : ℕ, ν ≠ (m : ℂ) + 1 / 2) :
    (fun z => besselY (-ν) z) ~[𝓝[≠] 0]
      fun z => -(1 / π) * cos (ν * π) * Gamma ν * (1 / 2 * z) ^ (-ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hc : cos (ν * π) ≠ 0 := by
    rw [Ne, Complex.cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hk' : ν = (2 * k + 1) / 2 := by field_simp at hk ⊢; linear_combination hk
    have hre : 0 < (2 * (k : ℝ) + 1) / 2 := by
      have := congrArg Complex.re hk'
      simp at this; rw [← this]; exact hν
    have hk0 : 0 ≤ k := by
      by_contra h0; push Not at h0
      have h1 : k + 1 ≤ 0 := Int.lt_iff_add_one_le.1 h0
      have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast h1
      linarith
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    exact hh m (by rw [hk']; push_cast; ring)
  have hΓ := Gamma_ne_zero_of_re_pos hν
  by_cases hi : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hi
    have h4 := dlmf_10_7_4 hν
    have e : (fun z => besselY (-(n : ℂ)) z) = fun z => (-1 : ℂ) ^ n * besselY n z :=
      funext (dlmf_10_4_1_Y n)
    rw [e, cos_int_mul_pi_complex]
    have := (IsEquivalent.refl (u := fun _ : ℂ => (-1 : ℂ) ^ n)).mul h4
    refine this.congr_right ?_
    filter_upwards with z
    simp only [Pi.mul_apply]; ring
  · push Not at hi
    -- `Y_{−ν} w^ν = (w^{2ν} G_ν − cos νπ G_{−ν}) / sin νπ`
    have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hi
    have hA := ((tendsto_cpow_nhdsNE (a := 2 * ν) (by simp; linarith)).comp
      tendsto_half_mul_nhdsNE).mul (tendsto_qser (besselC_entire ν))
    have hB := (tendsto_qser (besselC_entire (-ν))).const_mul (cos (ν * π))
    have hlim := (hA.sub hB).div_const (sin (ν * π))
    have hcne : -(1 / (π : ℂ)) * cos (ν * π) * Gamma ν ≠ 0 := by
      have := neg_ne_zero.2 (one_div_ne_zero hπ); exact mul_ne_zero (mul_ne_zero this hc) hΓ
    have hval : (0 * besselC ν 0 - cos (ν * π) * besselC (-ν) 0) / sin (ν * π) =
        -(1 / π) * cos (ν * π) * Gamma ν := by
      simp only [besselC_zero_eq]
      rw [show -ν + 1 = 1 - ν by ring]
      have hr := Complex.Gamma_mul_Gamma_one_sub ν
      have hΓ1 : Gamma (1 - ν) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr
        exact (div_ne_zero hπ (by rwa [mul_comm])) hr.symm
      rw [mul_comm (π : ℂ) ν] at hr
      have hr' : Gamma ν * Gamma (1 - ν) * sin (ν * π) = π := by rw [hr, div_mul_cancel₀ _ hs]
      field_simp
      linear_combination (cos (ν * π)) * hr'
    rw [hval] at hlim
    have hl : Tendsto (fun z => besselY (-ν) z * (1 / 2 * z) ^ ν) (𝓝[≠] 0)
        (𝓝 (-(1 / π) * cos (ν * π) * Gamma ν)) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      simp only [Function.comp]
      rw [besselY_neg_of_not_int hi, besselJ_eq_G, besselJ_eq_G (-ν)]
      have h2 : (1 / 2 * z) ^ (2 * ν) = (1 / 2 * z) ^ ν * (1 / 2 * z) ^ ν := by
        rw [two_mul, cpow_add _ _ (half_mul_ne_zero hz)]
      have h3 := cpow_mul_cpow_neg hz ν
      rw [h2]
      generalize (1 / 2 * z) ^ (-ν) = q at h3 ⊢
      generalize (1 / 2 * z) ^ ν = p at h3 ⊢
      generalize pseries (besselC (-ν)) (1 / 4 * z ^ 2) = B
      generalize pseries (besselC ν) (1 / 4 * z ^ 2) = A
      field_simp
      linear_combination (cos (ν * π) * B) * h3
    refine (isEquivalent_of_tendsto_mul hcne (eventually_half_cpow_ne_zero ν) hl).congr_right ?_
    filter_upwards with z
    rw [cpow_neg]

/-! ### 10.7.1, 10.7.2 -/

/-- `Y₀ = (2/π)(ln(½z) J₀ + H₀(¼z²))`. -/
theorem besselY_zero_eq {z : ℂ} (hz : z ≠ 0) :
    besselY 0 z = 2 / π * (log (1 / 2 * z) * besselJ 0 z + qser (besselCD 0) z) := by
  have := dlmf_10_2_4 0 z
  simp only [Int.cast_zero, neg_zero, zpow_zero] at this
  rw [this, besselJD_eq _ hz, cpow_zero]; ring

theorem log_half_mul {z : ℂ} (hz : z ≠ 0) : log (1 / 2 * z) = log z + Real.log (1 / 2) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, log_ofReal_mul (by norm_num) hz]
  ring

/-- **DLMF 10.7.1**: `J₀(z) → 1` and `Y₀(z) ∼ (2/π) ln z` as `z → 0`. -/
theorem dlmf_10_7_1 :
    Tendsto (besselJ 0) (𝓝 0) (𝓝 1) ∧ besselY 0 ~[𝓝[≠] 0] fun z => 2 / π * log z := by
  have hc0 : ContinuousAt (besselJ 0) 0 := by
    have := (dlmf_10_2_2_entire_int 0 0).continuousAt; simpa using this
  refine ⟨?_, ?_⟩
  · have := hc0.tendsto
    rwa [dlmf_figure_10_3_1_J0_zero] at this
  · have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    refine isEquivalent_of_tendsto_one ?_
    have hJ : Tendsto (besselJ 0) (𝓝[≠] 0) (𝓝 1) := by
      have := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [dlmf_figure_10_3_1_J0_zero] at this
    have hH := tendsto_qser (besselCD_entire 0)
    have hlim := hJ.add (((hJ.const_mul (Real.log (1 / 2) : ℂ)).add hH).mul
      tendsto_inv_log_nhdsNE)
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, (tendsto_norm_nhdsNE_zero (E := ℂ)).eventually
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with z (hz : z ≠ 0) hz1
    have hl : log z ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [log_re, zero_re] at this
      exact (Real.log_neg hz1.1 hz1.2).ne this
    simp only [Pi.div_apply]
    rw [besselY_zero_eq hz, log_half_mul hz, qser]
    field_simp
    ring

/-- **DLMF 10.7.2**: `H^{(1)}₀(z) ∼ −H^{(2)}₀(z) ∼ (2i/π) ln z` as `z → 0`. -/
theorem dlmf_10_7_2 :
    hankelH1 0 ~[𝓝[≠] 0] (fun z => 2 * I / π * log z) ∧
      (fun z => -hankelH2 0 z) ~[𝓝[≠] 0] fun z => 2 * I / π * log z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hl : ∀ᶠ z in 𝓝[≠] (0 : ℂ), log z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_norm_nhdsNE_zero (E := ℂ)).eventually
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with z (hz : z ≠ 0) hz1 h0
    have := congrArg Complex.re h0
    rw [log_re, zero_re] at this
    exact (Real.log_neg hz1.1 hz1.2).ne this
  have hY := (isEquivalent_iff_tendsto_one (hl.mono fun z hz =>
    mul_ne_zero (div_ne_zero two_ne_zero hπ) hz)).1 dlmf_10_7_1.2
  have hc0 : ContinuousAt (besselJ 0) 0 := by
    have := (dlmf_10_2_2_entire_int 0 0).continuousAt; simpa using this
  have hJ : Tendsto (fun z => besselJ 0 z * (log z)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this.mul tendsto_inv_log_nhdsNE
  constructor
  · refine isEquivalent_of_tendsto_one ?_
    have := (hJ.const_mul (π / (2 * I))).add hY
    simp only [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [hl] with z hz
    simp only [Pi.div_apply, hankelH1]
    field_simp
  · refine isEquivalent_of_tendsto_one ?_
    have := (hJ.const_mul (-(π / (2 * I)))).add hY
    simp only [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [hl] with z hz
    simp only [Pi.div_apply, hankelH2]
    field_simp
    ring

/-! ### 10.7.6 -/

/-- **DLMF 10.7.6**: for real `ν ≠ 0`,
`Y_{iν}(z) = i csch(νπ)/Γ(1−iν) (½z)^{−iν} − i coth(νπ)/Γ(1+iν) (½z)^{iν} + e^{|ν ph z|} o(1)`:
the remainder divided by `e^{|ν ph z|}` tends to `0` as `z → 0`. -/
theorem dlmf_10_7_6 {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto (fun z => ‖besselY (I * ν) z -
        (I * (1 / sinh (ν * π)) / Gamma (1 - I * ν) * (1 / 2 * z) ^ (-(I * ν)) -
          I * (cosh (ν * π) / sinh (ν * π)) / Gamma (1 + I * ν) * (1 / 2 * z) ^ (I * ν))‖ /
        Real.exp (|ν * arg z|)) (𝓝[≠] 0) (𝓝 0) := by
  set μ : ℂ := I * ν
  have hsh : sinh ((ν : ℂ) * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sinh]
    exact ofReal_ne_zero.2 (Real.sinh_ne_zero.2 (mul_ne_zero hν Real.pi_ne_zero))
  have hμ : ∀ n : ℤ, μ ≠ n := by
    intro n h
    have := congrArg Complex.re h
    simp [μ] at this
    have h2 := congrArg Complex.im h
    simp [μ] at h2
    exact hν h2
  have hcos : cos (μ * π) = cosh (ν * π) := by
    rw [show μ * π = (ν * π : ℂ) * I by simp only [μ]; ring, cos_mul_I]
  have hsin : sin (μ * π) = sinh (ν * π) * I := by
    rw [show μ * π = (ν * π : ℂ) * I by simp only [μ]; ring, sin_mul_I]
  -- remainder = (cosh · w^{μ} ΔG_μ − w^{−μ} ΔG_{−μ}) / (i sinh)
  set ΔA : ℂ → ℂ := fun z => pseries (besselC μ) (1 / 4 * z ^ 2) - besselC μ 0
  set ΔB : ℂ → ℂ := fun z => pseries (besselC (-μ)) (1 / 4 * z ^ 2) - besselC (-μ) 0
  have tA : Tendsto ΔA (𝓝[≠] 0) (𝓝 0) := by
    simpa [ΔA] using (tendsto_qser (besselC_entire μ)).sub_const (besselC μ 0)
  have tB : Tendsto ΔB (𝓝[≠] 0) (𝓝 0) := by
    simpa [ΔB] using (tendsto_qser (besselC_entire (-μ))).sub_const (besselC (-μ) 0)
  set K : ℝ := (‖cosh ((ν : ℂ) * π)‖ + 1) / ‖sinh ((ν : ℂ) * π)‖
  have hK := ((tA.norm.add tB.norm).const_mul K)
  simp only [norm_zero, add_zero, mul_zero] at hK
  refine squeeze_zero' (Eventually.of_forall fun z => by positivity) ?_ hK
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  have hq := half_mul_ne_zero hz
  have hexp : ∀ a : ℝ, ‖(1 / 2 * z) ^ (I * (a : ℂ))‖ ≤ Real.exp (|a * arg z|) := by
    intro a
    rw [norm_cpow_of_ne_zero hq]
    simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
      Real.rpow_zero, mul_im, one_mul, zero_add]
    rw [one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    rw [show (1 / 2 * z).arg = z.arg from arg_half_mul z]
    exact (neg_le_abs _).trans (by rw [mul_comm])
  have e : besselY μ z -
      (I * (1 / sinh (ν * π)) / Gamma (1 - I * ν) * (1 / 2 * z) ^ (-(I * ν)) -
        I * (cosh (ν * π) / sinh (ν * π)) / Gamma (1 + I * ν) * (1 / 2 * z) ^ (I * ν)) =
      (cosh (ν * π) * ((1 / 2 * z) ^ μ * ΔA z) - (1 / 2 * z) ^ (-μ) * ΔB z) /
        (sinh (ν * π) * I) := by
    rw [dlmf_10_2_3 hμ, hcos, hsin, besselJ_eq_G, besselJ_eq_G (-μ)]
    simp only [ΔA, ΔB, besselC_zero_eq, μ]
    rw [show -(I * (ν : ℂ)) + 1 = 1 - I * ν by ring, show I * (ν : ℂ) + 1 = 1 + I * ν by ring]
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [e, norm_div, norm_mul, norm_I, mul_one, div_le_iff₀ (Real.exp_pos _)]
  have h1 : ‖(1 / 2 * z) ^ μ‖ ≤ Real.exp (|ν * arg z|) := hexp ν
  have h2 : ‖(1 / 2 * z) ^ (-μ)‖ ≤ Real.exp (|ν * arg z|) := by
    have := hexp (-ν)
    simp only [ofReal_neg, mul_neg, neg_mul, abs_neg] at this
    simpa [μ] using this
  have hsn : 0 < ‖sinh ((ν : ℂ) * π)‖ := norm_pos_iff.2 hsh
  have hE := Real.exp_pos (|ν * arg z|)
  rw [div_le_iff₀ hsn]
  calc ‖cosh ((ν : ℂ) * π) * ((1 / 2 * z) ^ μ * ΔA z) - (1 / 2 * z) ^ (-μ) * ΔB z‖
      ≤ ‖cosh ((ν : ℂ) * π)‖ * (Real.exp (|ν * arg z|) * ‖ΔA z‖) +
          Real.exp (|ν * arg z|) * ‖ΔB z‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ (‖cosh ((ν : ℂ) * π)‖ + 1) * (‖ΔA z‖ + ‖ΔB z‖) * Real.exp (|ν * arg z|) := by
        nlinarith [norm_nonneg (ΔA z), norm_nonneg (ΔB z), norm_nonneg (cosh ((ν : ℂ) * π)),
          mul_nonneg hE.le (norm_nonneg (ΔA z)), mul_nonneg hE.le (norm_nonneg (ΔB z))]
    _ = K * (‖ΔA z‖ + ‖ΔB z‖) * Real.exp (|ν * arg z|) * ‖sinh ((ν : ℂ) * π)‖ := by
        simp only [K]; field_simp

/-! ### 10.7.7 -/

/-- **DLMF 10.7.7**: `H^{(1)}_ν(z) ∼ −H^{(2)}_ν(z) ∼ −(i/π) Γ(ν) (½z)^{−ν}` as `z → 0`,
`ℜν > 0`. -/
theorem dlmf_10_7_7 {ν : ℂ} (hν : 0 < ν.re) :
    hankelH1 ν ~[𝓝[≠] 0] (fun z => -(I / π) * Gamma ν * (1 / 2 * z) ^ (-ν)) ∧
      (fun z => -hankelH2 ν z) ~[𝓝[≠] 0] fun z => -(I / π) * Gamma ν * (1 / 2 * z) ^ (-ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hΓ := Gamma_ne_zero_of_re_pos hν
  have hc : -(I / π) * Gamma ν ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (div_ne_zero I_ne_zero hπ)) hΓ
  have hJ : Tendsto (fun z => besselJ ν z * (1 / 2 * z) ^ ν) (𝓝[≠] 0) (𝓝 0) := by
    have h1 := ((tendsto_cpow_nhdsNE (a := 2 * ν) (by simp; linarith)).comp
      tendsto_half_mul_nhdsNE).mul (tendsto_qser (besselC_entire ν))
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    simp only [Function.comp]
    rw [besselJ_eq_G, two_mul, cpow_add _ _ (half_mul_ne_zero hz)]; ring
  have hY := tendsto_besselY_mul_of_re_pos hν
  have e1 : (0 : ℂ) + I * (-Gamma ν / π) = -(I / π) * Gamma ν := by ring
  have e2 : -(0 : ℂ) + I * (-Gamma ν / π) = -(I / π) * Gamma ν := by ring
  have l1 : Tendsto (fun z => hankelH1 ν z * (1 / 2 * z) ^ ν) (𝓝[≠] 0)
      (𝓝 (-(I / π) * Gamma ν)) := by
    rw [← e1]
    exact (hJ.add (hY.const_mul I)).congr' (Eventually.of_forall fun z => by
      simp only [hankelH1]; ring)
  have l2 : Tendsto (fun z => -hankelH2 ν z * (1 / 2 * z) ^ ν) (𝓝[≠] 0)
      (𝓝 (-(I / π) * Gamma ν)) := by
    rw [← e2]
    exact (hJ.neg.add (hY.const_mul I)).congr' (Eventually.of_forall fun z => by
      simp only [hankelH2]; ring)
  constructor
  · refine (isEquivalent_of_tendsto_mul hc (eventually_half_cpow_ne_zero ν) l1).congr_right ?_
    filter_upwards with z
    rw [cpow_neg]
  · refine (isEquivalent_of_tendsto_mul hc (eventually_half_cpow_ne_zero ν) l2).congr_right ?_
    filter_upwards with z
    rw [cpow_neg]


/-- After 10.7.7, "for `H^{(1)}_{−ν}`, `H^{(2)}_{−ν}` combine 10.4.6 and 10.7.7": for `ℜν > 0`,
`H^{(1)}_{−ν} ∼ −e^{νπi}(i/π) Γ(ν)(½z)^{−ν}` and `H^{(2)}_{−ν} ∼ e^{−νπi}(i/π) Γ(ν)(½z)^{−ν}`. -/
theorem dlmf_10_7_7_neg {ν : ℂ} (hν : 0 < ν.re) :
    (fun z => hankelH1 (-ν) z) ~[𝓝[≠] 0]
        (fun z => exp (ν * π * I) * (-(I / π) * Gamma ν * (1 / 2 * z) ^ (-ν))) ∧
      (fun z => hankelH2 (-ν) z) ~[𝓝[≠] 0]
        fun z => exp (-(ν * π * I)) * ((I / π) * Gamma ν * (1 / 2 * z) ^ (-ν)) := by
  obtain ⟨h1, h2⟩ := dlmf_10_7_7 hν
  constructor
  · have e : (fun z => hankelH1 (-ν) z) = fun z => exp (ν * π * I) * hankelH1 ν z :=
      funext fun z => dlmf_10_4_6_H1 ν z
    rw [e]
    exact (IsEquivalent.refl (u := fun _ : ℂ => exp (ν * π * I))).mul h1
  · have e : (fun z => hankelH2 (-ν) z) = fun z => -exp (-(ν * π * I)) * -hankelH2 ν z :=
      funext fun z => by rw [dlmf_10_4_6_H2]; ring
    rw [e]
    refine ((IsEquivalent.refl (u := fun _ : ℂ => -exp (-(ν * π * I)))).mul h2).congr_right ?_
    filter_upwards with z
    simp only [Pi.mul_apply]; ring

end Azurite.DLMF
