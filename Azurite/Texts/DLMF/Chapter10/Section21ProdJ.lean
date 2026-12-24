/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Prod
public import Azurite.Texts.DLMF.Chapter10.Section21Lommel
public import Azurite.Texts.DLMF.Chapter10.Section17Derivs
public import Azurite.Texts.DLMF.Chapter10.Section18ThetaC

@[expose] public section

/-!
# DLMF 10.21.15: `J_ν(z) = (½z)^ν/Γ(ν+1) ∏_{k≥1}(1 − z²/j_{ν,k}²)`

`E_ν(z) = (½z)^{−ν}J_ν(z)` is even and entire with `E_ν(0) = 1/Γ(ν+1)`, `E_ν′ = −(z/2)E_{ν+1}`, so
`E_ν′/E_ν = −J_{ν+1}/J_ν`. Its zeros are `±j_{ν,k}` (reality: `dlmf_10_21_i_real_J`), simple. On
the circles `|ζ| = R_n = (n + ν/2 + 1/4)π`, where `ω = ζ − νπ/2 − π/4` is `nπ` at the real point,
10.17.3 (one term) gives `√(πζ/2)J_μ(ζ) = cos ω_μ + O(e^{|ℑζ|}/|ζ|)` and `|cos ω| ≥ (2/5)e^{|ℑζ|}`
on the right half (`norm_cos_omega_ge`), so `|J_{ν+1}/J_ν| ≤ 10` there; the left half by oddness.
`θ_ν(R_n) = nπ + o(1)` puts `R_n` between `j_{ν,n}` and `j_{ν,n+1}`. Then `even_entire_product`.
-/

open Filter Topology Set Complex Finset Metric
open scoped Real

namespace Azurite.DLMF

/-! ### `E_ν` -/

section E

variable (ν : ℝ)

theorem pshift_besselC_fun (ν : ℂ) : pshift (besselC ν) = fun k => -besselC (ν + 1) k :=
  funext (pshift_besselC ν)

theorem hasDerivAt_besselE (z : ℂ) :
    HasDerivAt (besselE ν) (-(z / 2) * besselE ((ν + 1 : ℝ) : ℂ) z) z := by
  have h := (besselC_entire (ν : ℂ)).hasDerivAt_qser z
  rw [← besselE_eq_qser] at h
  refine h.congr_deriv ?_
  rw [qser1, pshift_besselC_fun, pseries_neg, besselE_eq_qser, qser]
  push_cast; ring

theorem differentiable_besselE : Differentiable ℂ (besselE ν) := fun z =>
  (hasDerivAt_besselE ν z).differentiableAt

theorem besselE_zero_ne (hν : 0 ≤ ν) : besselE ν 0 ≠ 0 := by
  rw [besselE_zero', show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  exact one_div_ne_zero (ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by linarith)).ne')

/-- `J_{ν+1}/J_ν = (z/2)E_{ν+1}/E_ν`. -/
theorem besselJ_succ_div {z : ℂ} (hz : z ≠ 0) :
    besselJ ((ν + 1 : ℝ) : ℂ) z = (1 / 2 * z) * (1 / 2 * z) ^ (ν : ℂ) *
      besselE ((ν + 1 : ℝ) : ℂ) z := by
  rw [besselJ_eq_mul_besselE, show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring,
    cpow_add _ _ (by simpa using hz), cpow_one]
  ring

end E

/-! ### The asymptotics on the right half-plane -/

theorem norm_sin_cos_omega_le_exp (μ : ℝ) (ζ : ℂ) :
    ‖Complex.sin (hankelOmega μ ζ)‖ ≤ Real.exp |ζ.im| ∧
      ‖Complex.cos (hankelOmega μ ζ)‖ ≤ Real.exp |ζ.im| := by
  obtain ⟨h1, h2⟩ := norm_cexp_I_omega_le (μ : ℂ) ζ
  have e1 : ‖cexp (I * hankelOmega μ ζ)‖ ≤ Real.exp |ζ.im| := by simpa using h1
  have e2 : ‖cexp (-(I * hankelOmega μ ζ))‖ ≤ Real.exp |ζ.im| := by simpa using h2
  constructor
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
    rw [show -hankelOmega μ ζ * I = -(I * hankelOmega μ ζ) by ring,
      show hankelOmega μ ζ * I = I * hankelOmega μ ζ by ring]
    have := norm_sub_le (cexp (-(I * hankelOmega μ ζ))) (cexp (I * hankelOmega μ ζ))
    linarith
  · rw [Complex.cos, norm_div, Complex.norm_two]
    rw [show -hankelOmega μ ζ * I = -(I * hankelOmega μ ζ) by ring,
      show hankelOmega μ ζ * I = I * hankelOmega μ ζ by ring]
    have := norm_add_le (cexp (I * hankelOmega μ ζ)) (cexp (-(I * hankelOmega μ ζ)))
    linarith

/-- `√(πζ/2)J_μ(ζ) = cos ω_μ + O(e^{|ℑζ|}/|ζ|)` for `ℜζ ≥ 0`. -/
theorem besselJ_cos_asymp (μ : ℝ) : ∃ C R₀ : ℝ, 0 ≤ C ∧ 1 ≤ R₀ ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → R₀ ≤ ‖ζ‖ →
    ‖((√(π / 2) : ℝ) : ℂ) * ζ ^ (1 / 2 : ℂ) * besselJ μ ζ - Complex.cos (hankelOmega μ ζ)‖ ≤
      C * Real.exp |ζ.im| / ‖ζ‖ := by
  obtain ⟨C, R, h⟩ := dlmf_10_17_3 (μ : ℂ) (by positivity : (0 : ℝ) < π / 2) le_rfl 1
  refine ⟨max C 0 + ‖hankelA μ 1‖, max R 1, by positivity, le_max_right _ _, fun ζ hre hR => ?_⟩
  have hζ1 : 1 ≤ ‖ζ‖ := (le_max_right _ _).trans hR
  have hζ0 : 0 < ‖ζ‖ := by linarith
  have harg : |arg ζ| ≤ π - π / 2 := by rw [show π - π / 2 = π / 2 by ring]; exact abs_arg_le_pi_div_two_iff.2 hre
  have hb := h ζ harg ((le_max_left _ _).trans hR)
  simp only [evenSum, oddSum, Finset.sum_range_one, pow_zero, one_mul, mul_zero, hankelA_zero,
    div_one, zero_add, pow_one] at hb
  have hs := (norm_sin_cos_omega_le_exp μ ζ).1
  have e : ((√(π / 2) : ℝ) : ℂ) * ζ ^ (1 / 2 : ℂ) * besselJ μ ζ - Complex.cos (hankelOmega μ ζ) =
      (((√(π / 2) : ℝ) : ℂ) * ζ ^ (1 / 2 : ℂ) * besselJ μ ζ -
        (Complex.cos (hankelOmega μ ζ) * 1 - Complex.sin (hankelOmega μ ζ) * (hankelA μ 1 / ζ))) -
        Complex.sin (hankelOmega μ ζ) * (hankelA μ 1 / ζ) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_div]
  have hz2 : ‖ζ‖ ^ (-((2 * 1 : ℕ) : ℤ)) ≤ 1 / ‖ζ‖ := by
    rw [show (-((2 * 1 : ℕ) : ℤ)) = -2 by norm_num, zpow_neg, zpow_two, one_div]
    exact inv_anti₀ hζ0 (le_mul_of_one_le_left hζ0.le hζ1)
  have hE := Real.exp_pos |ζ.im|
  have hx : 0 ≤ ‖ζ‖ ^ (-((2 * 1 : ℕ) : ℤ)) := zpow_nonneg (norm_nonneg _) _
  have t1 : C * Real.exp |ζ.im| * ‖ζ‖ ^ (-((2 * 1 : ℕ) : ℤ)) ≤ max C 0 * Real.exp |ζ.im| * (1 / ‖ζ‖) :=
    calc C * Real.exp |ζ.im| * ‖ζ‖ ^ (-((2 * 1 : ℕ) : ℤ))
        ≤ max C 0 * Real.exp |ζ.im| * ‖ζ‖ ^ (-((2 * 1 : ℕ) : ℤ)) := by
          gcongr; exact le_max_left _ _
      _ ≤ max C 0 * Real.exp |ζ.im| * (1 / ‖ζ‖) := by gcongr
  have t2 : ‖Complex.sin (hankelOmega μ ζ)‖ * (‖hankelA μ 1‖ / ‖ζ‖) ≤
      Real.exp |ζ.im| * (‖hankelA μ 1‖ / ‖ζ‖) := mul_le_mul_of_nonneg_right hs (by positivity)
  have e2 : (max C 0 + ‖hankelA μ 1‖) * Real.exp |ζ.im| / ‖ζ‖ =
      max C 0 * Real.exp |ζ.im| * (1 / ‖ζ‖) + Real.exp |ζ.im| * (‖hankelA μ 1‖ / ‖ζ‖) := by
    field_simp
  rw [e2]
  exact add_le_add (hb.trans t1) t2

theorem norm_sq_ofReal_sub_mul_I (a b : ℝ) : ‖(a : ℂ) - (b : ℂ) * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- `|cos ω| ≥ (2/5)e^{|ℑζ|}` on the right half of `|ζ| = (n + ν/2 + 1/4)π` (`R ≥ 2`). -/
theorem norm_cos_omega_ge (ν : ℝ) (n : ℤ) {ζ : ℂ} (hR : 2 ≤ (n + ν / 2 + 1 / 4) * π)
    (hζ : ‖ζ‖ = (n + ν / 2 + 1 / 4) * π) (hre : 0 ≤ ζ.re) :
    2 / 5 * Real.exp |ζ.im| ≤ ‖Complex.cos (hankelOmega ν ζ)‖ := by
  set R := (n + ν / 2 + 1 / 4) * π
  set x := ζ.re - ν * π / 2 - π / 4
  set y := ζ.im
  have hω : hankelOmega ν ζ = (x : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp [hankelOmega, x, y]
  have key : ‖Complex.cos (hankelOmega ν ζ)‖ ^ 2 =
      (Real.cos x * Real.cosh y) ^ 2 + (Real.sin x * Real.sinh y) ^ 2 := by
    rw [hω, cos_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh, ← ofReal_mul,
      ← ofReal_mul, norm_sq_ofReal_sub_mul_I]
  have hE := Real.exp_pos |y|
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [key]
  rcases le_or_gt 1 |y| with hy | hy
  · -- `|cos ω| ≥ |sinh y| ≥ (2/5)e^{|y|}`
    have he2 : Real.exp (-|y|) ≤ Real.exp |y| / 5 := by
      have h22 : 5 ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have : Real.exp (-|y|) * Real.exp 2 ≤ Real.exp |y| := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      rw [le_div_iff₀ (by norm_num)]; nlinarith [Real.exp_pos (-|y|)]
    have h4 : 2 / 5 * Real.exp |y| ≤ |Real.sinh y| := by
      rw [Real.abs_sinh, Real.sinh_eq]; linarith
    have h5 : (2 / 5 * Real.exp |y|) ^ 2 ≤ Real.sinh y ^ 2 := by
      rw [← sq_abs (Real.sinh y)]; exact pow_le_pow_left₀ (by positivity) h4 2
    have hcs := Real.cos_sq_add_sin_sq x
    have hch : Real.sinh y ^ 2 ≤ Real.cosh y ^ 2 := by rw [Real.cosh_sq]; linarith
    nlinarith [sq_nonneg (Real.cos x), sq_nonneg (Real.sin x)]
  · -- near the real axis: `|cos x| ≥ 7/8`, `cosh y ≥ e^{|y|}/2`
    have hRpos : 0 < R := by linarith
    have hn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hζ] at hn
    have hy2 : y ^ 2 < 1 := by
      have := sq_abs y; nlinarith [abs_nonneg y]
    have hreR : ζ.re ≤ R := by nlinarith
    have hs : 0 ≤ R - ζ.re ∧ R - ζ.re ≤ 1 / 2 := by
      refine ⟨by linarith, ?_⟩
      have h1 : (R - ζ.re) * (R + ζ.re) = y ^ 2 := by nlinarith
      have h2 : (R - ζ.re) * R ≤ (R - ζ.re) * (R + ζ.re) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have hx : x = n * π - (R - ζ.re) := by simp only [x, R]; ring
    have hcx : 7 / 8 ≤ |Real.cos x| := by
      rw [hx, Real.cos_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi, zero_mul, add_zero, abs_mul,
        abs_neg_one_zpow, one_mul]
      have := Real.one_sub_sq_div_two_le_cos (x := R - ζ.re)
      have hc : 0 ≤ Real.cos (R - ζ.re) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,
        hs.1], by linarith [Real.pi_gt_three, hs.2]⟩
      rw [abs_of_nonneg hc]; nlinarith [hs.1, hs.2]
    have hch : Real.exp |y| / 2 ≤ Real.cosh y := by
      rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|y|)]
    have h3 : 2 / 5 * Real.exp |y| ≤ |Real.cos x| * Real.cosh y := by
      nlinarith [mul_le_mul hcx hch (by positivity) (by positivity)]
    have h5 : (2 / 5 * Real.exp |y|) ^ 2 ≤ (Real.cos x * Real.cosh y) ^ 2 := by
      rw [← sq_abs (Real.cos x * Real.cosh y), abs_mul, abs_of_pos (Real.cosh_pos y)]
      exact pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [sq_nonneg (Real.sin x * Real.sinh y)]

/-! ### The bound on the circles -/

section circles

variable {ν : ℝ}

/-- `|J_{ν+1}/J_ν| ≤ 10` on the right half of `|ζ| = (n + ν/2 + 1/4)π`, `n` large. -/
theorem besselJ_ratio_bound (hν : 0 ≤ ν) : ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → ∀ ζ : ℂ,
    ‖ζ‖ = (n + ν / 2 + 1 / 4) * π → 0 ≤ ζ.re →
      besselJ ν ζ ≠ 0 ∧ ‖besselJ ((ν + 1 : ℝ) : ℂ) ζ / besselJ ν ζ‖ ≤ 10 := by
  obtain ⟨C1, R1, hC1, hR1, h1⟩ := besselJ_cos_asymp ν
  obtain ⟨C2, R2, hC2, hR2, h2⟩ := besselJ_cos_asymp (ν + 1)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (max R1 R2) (max 2 (max (5 * C1) C2)) / π)
  refine ⟨M₀, fun n hn ζ hζ hre => ?_⟩
  set R := (n + ν / 2 + 1 / 4) * π
  have hπ := Real.pi_pos
  have hRbig : max (max R1 R2) (max 2 (max (5 * C1) C2)) ≤ R := by
    have : (M₀ : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hπ] at hM₀
    have : (M₀ : ℝ) * π ≤ R := by simp only [R]; nlinarith
    linarith
  have hR1' : R1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRbig
  have hR2' : R2 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRbig
  have hR2 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRbig
  have hC1R : 5 * C1 ≤ R := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hRbig
  have hC2R : C2 ≤ R := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hRbig
  have hRpos : 0 < R := by linarith
  have hE := Real.exp_pos |ζ.im|
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; linarith
  set s := ((√(π / 2) : ℝ) : ℂ) * ζ ^ (1 / 2 : ℂ)
  have hs : s ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
    (by rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h hζ0)
  have b1 := h1 ζ hre (hζ ▸ hR1')
  have b2 := h2 ζ hre (hζ ▸ hR2')
  rw [hζ] at b1 b2
  have hcos := norm_cos_omega_ge ν n (by push_cast; exact hR2) (by push_cast; exact hζ) hre
  have hcos2 := (norm_sin_cos_omega_le_exp (ν + 1) ζ).2
  have e1 : C1 * Real.exp |ζ.im| / R ≤ Real.exp |ζ.im| / 5 := by
    rw [div_le_div_iff₀ hRpos (by norm_num)]; nlinarith
  have e2 : C2 * Real.exp |ζ.im| / R ≤ Real.exp |ζ.im| := by
    rw [div_le_iff₀ hRpos]; nlinarith
  -- lower bound for `sJ_ν`, upper bound for `sJ_{ν+1}`
  have lo : Real.exp |ζ.im| / 5 ≤ ‖s * besselJ ν ζ‖ := by
    have := norm_sub_norm_le (Complex.cos (hankelOmega ν ζ)) (s * besselJ ν ζ)
    rw [norm_sub_rev] at this
    linarith
  have up : ‖s * besselJ ((ν + 1 : ℝ) : ℂ) ζ‖ ≤ 2 * Real.exp |ζ.im| := by
    have := norm_sub_norm_le (s * besselJ ((ν + 1 : ℝ) : ℂ) ζ) (Complex.cos (hankelOmega (ν + 1) ζ))
    push_cast at this b2 hcos2 ⊢
    linarith
  have hJ : besselJ ν ζ ≠ 0 := by
    intro h; rw [h, mul_zero, norm_zero] at lo; linarith
  refine ⟨hJ, ?_⟩
  have e : besselJ ((ν + 1 : ℝ) : ℂ) ζ / besselJ ν ζ =
      (s * besselJ ((ν + 1 : ℝ) : ℂ) ζ) / (s * besselJ ν ζ) := by
    rw [mul_div_mul_left _ _ hs]
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  linarith

/-- `|E_ν′/E_ν| ≤ 10` on the whole circle `|ζ| = (n + ν/2 + 1/4)π`, `n` large. -/
theorem besselE_logDeriv_bound (hν : 0 ≤ ν) : ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → ∀ ζ : ℂ,
    ‖ζ‖ = (n + ν / 2 + 1 / 4) * π →
      besselE ν ζ ≠ 0 ∧ ‖deriv (besselE ν) ζ / besselE ν ζ‖ ≤ 10 := by
  obtain ⟨M₀, h⟩ := besselJ_ratio_bound hν
  refine ⟨M₀ + 1, fun n hn => ?_⟩
  have hR : 0 < (n + ν / 2 + 1 / 4) * π := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := Real.pi_pos; positivity
  -- the right half
  have right : ∀ ζ : ℂ, ‖ζ‖ = (n + ν / 2 + 1 / 4) * π → 0 ≤ ζ.re →
      besselE ν ζ ≠ 0 ∧ ‖deriv (besselE ν) ζ / besselE ν ζ‖ ≤ 10 := by
    intro ζ hζ hre
    have hζ0 : ζ ≠ 0 := fun h' => by rw [h', norm_zero] at hζ; linarith
    obtain ⟨hJ, hb⟩ := h n (by omega) ζ hζ hre
    have hc := half_cpow_ne_zero hζ0 (ν : ℂ)
    have hEz : besselE ν ζ ≠ 0 := by
      intro h'; apply hJ; rw [besselJ_eq_mul_besselE, h', mul_zero]
    refine ⟨hEz, ?_⟩
    rw [(hasDerivAt_besselE ν ζ).deriv]
    have e : -(ζ / 2) * besselE ((ν + 1 : ℝ) : ℂ) ζ / besselE ν ζ =
        -(besselJ ((ν + 1 : ℝ) : ℂ) ζ / besselJ ν ζ) := by
      rw [besselJ_succ_div ν hζ0, besselJ_eq_mul_besselE,
        show 1 / 2 * ζ * (1 / 2 * ζ) ^ (ν : ℂ) * besselE ((ν + 1 : ℝ) : ℂ) ζ =
          (1 / 2 * ζ) ^ (ν : ℂ) * (1 / 2 * ζ * besselE ((ν + 1 : ℝ) : ℂ) ζ) by ring,
        mul_div_mul_left _ _ hc]
      ring
    rw [e, norm_neg]; exact hb
  intro ζ hζ
  rcases le_or_gt 0 ζ.re with hre | hre
  · exact right ζ hζ hre
  · obtain ⟨hE, hb⟩ := right (-ζ) (by rw [norm_neg, hζ]) (by simp; linarith)
    rw [(hasDerivAt_besselE ν (-ζ)).deriv] at hb
    simp only [besselE_neg] at hE hb
    refine ⟨hE, ?_⟩
    rw [(hasDerivAt_besselE ν ζ).deriv]
    have e : -(-ζ / 2) * besselE ((ν + 1 : ℝ) : ℂ) ζ / besselE ν ζ =
        -(-(ζ / 2) * besselE ((ν + 1 : ℝ) : ℂ) ζ / besselE ν ζ) := by ring
    rw [e, norm_neg] at hb; exact hb

/-- The circles `R_{N+1}` separate `j_{ν,N+1}` and `j_{ν,N+2}` eventually. -/
theorem besselJZero_lt_circle (hν : 0 ≤ ν) : ∀ᶠ N : ℕ in atTop,
    besselJZero ν (N + 1) < ((N + 1 : ℕ) + ν / 2 + 1 / 4) * π ∧
      ((N + 1 : ℕ) + ν / 2 + 1 / 4) * π < besselJZero ν (N + 2) := by
  set x : ℕ → ℝ := fun N => ((N + 1 : ℕ) + ν / 2 + 1 / 4) * π
  have hπ := Real.pi_pos
  have hx : Tendsto x atTop atTop := by
    refine Tendsto.atTop_mul_const hπ ?_
    refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ ?_)
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hθ := (tendsto_besselTheta_sub hν).comp hx
  rw [besselThetaC_eq hν] at hθ
  have hθ' : Tendsto (fun N => besselTheta ν (x N) - (N + 1 : ℕ) * π) atTop (𝓝 0) := by
    have := hθ.add_const ((ν / 2 + 1 / 4) * π)
    rw [neg_add_cancel] at this
    refine this.congr fun N => ?_
    simp only [Function.comp, x]; ring
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < x N := hx.eventually (eventually_gt_atTop 0)
  filter_upwards [hθ'.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < π / 2)), hpos]
    with N hN hxN
  rw [Real.dist_eq, sub_zero, abs_lt] at hN
  obtain ⟨hj1, hj1θ⟩ := besselRho_spec hν (show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) by positivity)
  obtain ⟨hj2, hj2θ⟩ := besselRho_spec hν (show (0 : ℝ) < ((N + 2 : ℕ) : ℝ) by positivity)
  have hm := strictMonoOn_besselTheta hν
  constructor
  · refine (hm.lt_iff_lt (mem_Ioi.2 hj1) (mem_Ioi.2 hxN)).1 ?_
    show besselTheta ν (besselRho ν ((N + 1 : ℕ) : ℝ)) < besselTheta ν (x N)
    rw [hj1θ]; push_cast at hN ⊢; linarith
  · refine (hm.lt_iff_lt (mem_Ioi.2 hxN) (mem_Ioi.2 hj2)).1 ?_
    show besselTheta ν (x N) < besselTheta ν (besselRho ν ((N + 2 : ℕ) : ℝ))
    rw [hj2θ]; push_cast at hN ⊢; linarith

end circles

/-! ### The zeros of `E_ν` -/

section zeros

variable {ν : ℝ}

theorem besselE_besselJZero (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) :
    besselE ν (besselJZero ν m) = 0 := by
  obtain ⟨hpos, hJ⟩ := (dlmf_10_21_i_J hν).1 m hm
  rw [besselJ_eq_mul_besselE] at hJ
  exact (mul_eq_zero.1 hJ).resolve_left (half_cpow_ne_zero (ofReal_ne_zero.2 hpos.ne') _)

theorem besselE_eq_zero (hν : 0 ≤ ν) {z : ℂ} (h : besselE ν z = 0) :
    ∃ k : ℕ, z = besselJZero ν (k + 1) ∨ z = -(besselJZero ν (k + 1) : ℂ) := by
  have hz0 : z ≠ 0 := fun h0 => besselE_zero_ne ν hν (h0 ▸ h)
  have hJ : besselJ ν z = 0 := by rw [besselJ_eq_mul_besselE, h, mul_zero]
  have him := dlmf_10_21_i_real_J (by linarith : (-1 : ℝ) ≤ ν) hz0 hJ
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, hz⟩
  have hx0 : x ≠ 0 := fun h0 => hz0 (by rw [h0, ofReal_zero])
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hE : besselE ν ((-x : ℝ) : ℂ) = 0 := by rw [ofReal_neg, besselE_neg, h]
    have hJ' : besselJ ν ((-x : ℝ) : ℂ) = 0 := by rw [besselJ_eq_mul_besselE, hE, mul_zero]
    obtain ⟨m, hm, hmz⟩ := (dlmf_10_21_i_J hν).2.2 _ (by linarith) hJ'
    refine ⟨m - 1, Or.inr ?_⟩
    rw [show m - 1 + 1 = m by omega, ← hmz]; push_cast; ring
  · obtain ⟨m, hm, hmz⟩ := (dlmf_10_21_i_J hν).2.2 _ hpos hJ
    exact ⟨m - 1, Or.inl (by rw [show m - 1 + 1 = m by omega, ← hmz])⟩

theorem deriv_besselE_besselJZero_ne (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) :
    deriv (besselE ν) (besselJZero ν m) ≠ 0 := by
  obtain ⟨hpos, hJ⟩ := (dlmf_10_21_i_J hν).1 m hm
  set j := besselJZero ν m
  have hj0 : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  have hs : (j : ℂ) ∈ slitPlane := ofReal_mem_slitPlane_pos hpos
  -- `J_ν′(j) ≠ 0` and `J_ν′(j) = −J_{ν+1}(j)`
  have hd : deriv (besselJ ν) j ≠ 0 := by
    have h0 : cylinderC 1 0 ν j = 0 := by rw [← cylinderC_besselJ]; exact hJ
    have := cylinderC_deriv_ne_zero (Or.inl one_ne_zero) (ν : ℂ) hs h0
    rwa [show cylinderC 1 0 (ν : ℂ) = besselJ ν from funext fun w => (cylinderC_besselJ _ w).symm]
      at this
  rw [besselJ_deriv_add (ν : ℂ) hs, hJ, mul_zero, zero_sub, neg_ne_zero] at hd
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, besselJ_succ_div ν hj0] at hd
  rw [(hasDerivAt_besselE ν j).deriv]
  refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero hj0 two_ne_zero)) fun h => hd ?_
  rw [h, mul_zero]

end zeros

/-! ### 10.21.15 -/

/-- **DLMF 10.21.15**: for `ν ≥ 0` and all `z`,
`J_ν(z) = (½z)^ν/Γ(ν+1) ∏_{k=1}^∞ (1 − z²/j_{ν,k}²)` (partial products converge). -/
theorem dlmf_10_21_15 {ν : ℝ} (hν : 0 ≤ ν) (z : ℂ) :
    Tendsto (fun N => (1 / 2 * z) ^ (ν : ℂ) / ((Real.Gamma (ν + 1) : ℝ) : ℂ) *
      ∏ k ∈ range N, (1 - z ^ 2 / (besselJZero ν (k + 1) : ℂ) ^ 2)) atTop (𝓝 (besselJ ν z)) := by
  obtain ⟨M₀, hM₀⟩ := besselE_logDeriv_bound hν
  have hpos : ∀ k, 0 < besselJZero ν (k + 1) := fun k => ((dlmf_10_21_i_J hν).1 (k + 1) (by omega)).1
  set R : ℕ → ℝ := fun N => ((N + 1 : ℕ) + ν / 2 + 1 / 4) * π
  have hRinf : Tendsto R atTop atTop := by
    refine Tendsto.atTop_mul_const Real.pi_pos ?_
    refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ ?_)
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hR : ∀ᶠ N in atTop, besselJZero ν (N + 1) < R N ∧ R N < besselJZero ν (N + 1 + 1) ∧
      ∀ ζ : ℂ, ‖ζ‖ = R N → ‖deriv (besselE ν) ζ / besselE ν ζ‖ ≤ 10 := by
    filter_upwards [besselJZero_lt_circle hν, eventually_ge_atTop M₀] with N h1 h2
    exact ⟨h1.1, h1.2, fun ζ hζ => (hM₀ (N + 1) (by omega) ζ hζ).2⟩
  have h := even_entire_product (differentiable_besselE ν) (besselE_neg ν)
    (besselE_zero_ne ν hν) hpos (dlmf_10_21_i_J hν).2.1
    (fun k => besselE_besselJZero hν (by omega)) (fun w hw => besselE_eq_zero hν hw)
    (fun k => deriv_besselE_besselJZero_ne hν (by omega)) hR hRinf z
  have h2 := h.const_mul ((1 / 2 * z) ^ (ν : ℂ))
  rw [← besselJ_eq_mul_besselE] at h2
  refine h2.congr fun N => ?_
  rw [besselE_zero', show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  ring

end Azurite.DLMF
