/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section7Aux
public import Azurite.Texts.DLMF.Chapter10.Section22Log
public import Azurite.Texts.DLMF.Chapter10.Section22MellinY
public import Azurite.Texts.DLMF.Chapter10.Section43
public import Azurite.Texts.DLMF.Chapter11.Section7Laplace
public import Azurite.Texts.DLMF.Chapter11.Section9Integral

@[expose] public section

/-!
# DLMF §11.9 `S_{μ,ν}` for all parameters; §11.9(iii) Asymptotic expansion

* `lommelS_eq_lommelI`: `S_{μ,ν}(z) = ½π∫₀^∞ (z+s)^μ(J_ν(z)Y_ν(z+s) − Y_ν(z)J_ν(z+s))ds` for `ℜμ < −½`, all `ν` and `|ph z| < π`. For real `z` and small `ℜν`
  this is variation of parameters from `0` and the Mellin transforms 10.22.43; the rest is analytic continuation in `ν`, `μ` and `z`.
* `lommelS_eq_sub`: `S_{μ,ν}(z) = z^{μ−1} − ((μ−1)² − ν²)S_{μ−2,ν}(z)`, all `μ, ν`.
* The limiting forms of 11.9.5 exist: `tendsto_lommelS` (in both variables), `tendsto_lommelS_mu`, `tendsto_lommelS_nu`; `S_{μ,ν}(z)` is continuous in `(μ, ν)`
  (`continuous_lommelS`) and entire in `μ` and in `ν` (`differentiable_lommelS_mu`, `differentiable_lommelS_nu`).
* `dlmf_11_9_1_S`: `S_{μ,ν}` solves 11.9.1 for all `μ, ν`.
* 11.9.9: `dlmf_11_9_9`; the expansion terminates and is exact if `μ + ν` or `μ − ν` is an odd positive integer (`dlmf_11_9_9_exact`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Variation of parameters from `0` -/

/-- `x(s′J_ν − sJ_ν′)`, `s = s_{μ,ν}`. -/
noncomputable def lommelPhi (μ ν lam x : ℂ) : ℂ := x * (lommels1 μ ν x * besselJ lam x - lommels μ ν x * deriv (besselJ lam) x)

theorem hasDerivAt_lommelPhi {μ ν lam : ℂ} (h : LommelReg μ ν) (hl : lam ^ 2 = ν ^ 2) {x : ℂ} (hx : x ∈ slitPlane) :
    HasDerivAt (lommelPhi μ ν lam) (x ^ μ * besselJ lam x) x := by
  have hx0 := slitPlane_ne_zero hx
  have hs := (isInhomSolution_lommels h).hasDerivAt isOpen_slitPlane hx
  have hd : deriv (lommels μ ν) =ᶠ[𝓝 x] lommels1 μ ν := by
    filter_upwards [isOpen_slitPlane.mem_nhds hx] with y hy using (hasDerivAt_lommels μ ν hy).deriv
  have hs2 := hs.2.congr_of_eventuallyEq hd.symm
  rw [hd.eq_of_nhds] at hs2
  have hJ := (isODESolution_besselJ lam).hasDerivAt isOpen_slitPlane hx
  refine ((hasDerivAt_id x).mul ((hs2.mul hJ.1).sub ((hasDerivAt_lommels μ ν hx).mul hJ.2))).congr_deriv ?_
  have e : x ^ μ = x * x ^ (μ - 1) := by rw [cpow_sub _ _ hx0, cpow_one]; field_simp
  rw [e, hl]
  simp only [id, Pi.mul_apply, Pi.sub_apply]
  field_simp; ring

theorem tendsto_lommelPhi_zero (μ ν lam : ℂ) (h : 0 < (μ + 1 + lam).re) : Tendsto (fun t : ℝ => lommelPhi μ ν lam t) (𝓝[>] 0) (𝓝 0) := by
  set b : ℝ → ℂ := fun t => ((1 / 2 : ℝ) : ℂ) ^ lam * (((μ + 1) * qser (lommelC μ ν) t + t * qser1 (lommelC μ ν) t) * besselE lam t -
    qser (lommelC μ ν) t * (lam * besselE lam t - t * (1 / 2 * t * besselE (lam + 1) t))) with hb
  have hbc : Continuous b := by
    have c1 : Continuous (qser (lommelC μ ν)) := continuous_iff_continuousAt.2 fun z => ((lommelC_entire μ ν).hasDerivAt_qser z).continuousAt
    have c2 : Continuous (qser1 (lommelC μ ν)) := continuous_iff_continuousAt.2 fun z => ((lommelC_entire μ ν).hasDerivAt_qser1 z).continuousAt
    have c3 := continuous_besselE lam
    have c4 := continuous_besselE (lam + 1)
    unfold b
    fun_prop
  have h1 := (tendsto_ofReal_cpow_zero h).mul ((hbc.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
  have hsl : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane ht'
  have e1 : (1 / 2 * (t : ℂ)) ^ lam = ((1 / 2 : ℝ) : ℂ) ^ lam * (t : ℂ) ^ lam := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num)]
  have e2 : (1 / 2 * (t : ℂ)) ^ (lam + 1) = (1 / 2 * (t : ℂ)) ^ lam * (1 / 2 * t) := by
    rw [cpow_add _ _ (mul_ne_zero (by norm_num) ht0), cpow_one]
  have e3 : (t : ℂ) ^ (μ + 1 + lam) = (t : ℂ) ^ μ * t * (t : ℂ) ^ lam := by rw [cpow_add _ _ ht0, cpow_add _ _ ht0, cpow_one]
  have e4 : (t : ℂ) ^ (μ + 1) = (t : ℂ) ^ μ * t := by rw [cpow_add _ _ ht0, cpow_one]
  rw [lommelPhi, besselJ_deriv_add lam hsl, lommels1, lommels_eq, besselJ_eq_mul_besselE, besselJ_eq_mul_besselE, e2, e1, e3, e4]
  simp only [hb]
  field_simp

/-- `∫₀ˣ t^μJ_λ(t)dt = x(s′J_λ − sJ_λ′)`, `λ = ±ν`. -/
theorem integral_cpow_mul_besselJ_lommel {μ ν lam : ℂ} (h : LommelReg μ ν) (hl : lam ^ 2 = ν ^ 2) (hre : 0 < (μ + 1 + lam).re) (hμ : μ.re < -(1 / 2))
    {x : ℝ} (hx : 0 < x) : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ lam t = lommelPhi μ ν lam x := by
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ μ * besselJ lam t) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact (integrableOn_cpow_mul_besselJ (by simp at hre ⊢; linarith) hμ).mono_set Ioc_subset_Ioi_self
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => lommelPhi μ ν lam t) ((t : ℂ) ^ μ * besselJ lam t) t := fun t ht =>
    (hasDerivAt_lommelPhi h hl (ofReal_mem_slitPlane ht)).comp_ofReal
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun t ht => hd t ht.1) hint (tendsto_lommelPhi_zero μ ν lam hre)
    ((hd x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [this, sub_zero]

/-- `∫₀^∞ t^μJ_λ(t)dt`, 10.22.43, with the reflection formula. -/
theorem integral_Ioi_cpow_mul_besselJ {μ lam : ℂ} (hre : 0 < (μ + 1 + lam).re) (hre' : 0 < (μ + 1 - lam).re) (hμ : μ.re < -(1 / 2)) (hl : -(1 / 2) < lam.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * besselJ lam t = 2 ^ μ * Gamma (1 / 2 * μ + 1 / 2 * lam + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * lam + 1 / 2) *
      cos (1 / 2 * (μ - lam) * π) / π := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : -1 < (μ + lam).re := by simp at hre ⊢; linarith
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_cpow_mul_besselJ h1 hμ) tendsto_id
  have h3 := tendsto_nhds_unique h2 (dlmf_10_22_43 h1 (by linarith))
  set p := 1 / 2 * μ - 1 / 2 * lam + 1 / 2 with hp
  have hp0 : 0 < p.re := by
    have e : p = ((1 / 2 : ℝ) : ℂ) * (μ + 1 - lam) := by rw [hp]; push_cast; ring
    rw [e, re_ofReal_mul]; positivity
  have hp1 : 0 < (1 - p).re := by
    have e : 1 - p = ((1 / 2 : ℝ) : ℂ) * (1 - μ + lam) := by rw [hp]; push_cast; ring
    rw [e, re_ofReal_mul]; simp only [add_re, sub_re, one_re]; linarith
  have g1 := Complex.Gamma_ne_zero_of_re_pos hp0
  have g2 := Complex.Gamma_ne_zero_of_re_pos hp1
  have h4 := Complex.Gamma_mul_Gamma_one_sub p
  have hs : sin (π * p) ≠ 0 := fun e => by rw [e, div_zero] at h4; exact mul_ne_zero g1 g2 h4
  have h5 : sin (π * p) = cos (1 / 2 * (μ - lam) * π) := by
    rw [show (π : ℂ) * p = 1 / 2 * (μ - lam) * π + π / 2 by rw [hp]; ring, Complex.sin_add_pi_div_two]
  rw [h3, show 1 / 2 * lam - 1 / 2 * μ + 1 / 2 = 1 - p by rw [hp]; ring, show 1 / 2 * lam + 1 / 2 * μ + 1 / 2 = 1 / 2 * μ + 1 / 2 * lam + 1 / 2 by ring, ← h5]
  rw [eq_div_iff hs] at h4
  rw [div_eq_div_iff g2 hπ]
  linear_combination (-(2 ^ μ * Gamma (1 / 2 * μ + 1 / 2 * lam + 1 / 2))) * h4

/-- `lommelI` for real `z = x`, in terms of `J_{±ν}`. -/
theorem lommelI_ofReal {μ ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (hμ : μ.re < -1 / 2) {x : ℝ} (hx : 0 < x) : lommelI μ ν x = π / (2 * sin (ν * π)) *
    (besselJ (-ν) x * (∫ t in Ioi x, (t : ℂ) ^ μ * besselJ ν t) - besselJ ν x * ∫ t in Ioi x, (t : ℂ) ^ μ * besselJ (-ν) t) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  have hμ' : μ.re < -(1 / 2) := by linarith
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((integrableOn_Ioi_cpow_mul_besselJ ν hμ' hx).const_mul _)
    ((integrableOn_Ioi_cpow_mul_besselJ (-ν) hμ' hx).const_mul _), lommelI, cylTail, ← integral_const_mul, ← integral_const_mul]
  have h1 := integral_Ioi_comp_add_right_complex (fun t : ℝ => π / (2 * sin (ν * π)) *
    (besselJ (-ν) x * ((t : ℂ) ^ μ * besselJ ν t) - besselJ ν x * ((t : ℂ) ^ μ * besselJ (-ν) t))) 0 x
  rw [zero_add] at h1
  rw [← h1]
  congr 1; funext s
  rw [show ((s + x : ℝ) : ℂ) = (x : ℂ) + s by push_cast; ring, cylinderC, dlmf_10_2_3 hν, dlmf_10_2_3 hν]
  field_simp; ring

/-- `S_{μ,ν}(x) = lommelI μ ν x`, `x > 0`, `|ℜν| < ½`, `−1 + |ℜν| < ℜμ < −½`, `ν ≠ 0`. -/
theorem lommelSF_eq_lommelI_base {μ ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (hν2 : |ν.re| < 1 / 2) (h1 : -1 + |ν.re| < μ.re) (h2 : μ.re < -1 / 2) {x : ℝ} (hx : 0 < x) :
    LommelReg μ ν ∧ lommelSF μ ν x = lommelI μ ν x := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  obtain ⟨a1, a2⟩ := abs_lt.1 hν2
  have b1 := le_abs_self ν.re
  have b2 := neg_le_abs ν.re
  have hR : LommelReg μ ν := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor <;> intro e <;> have h := congrArg re e <;> simp at h <;> linarith
  refine ⟨hR, ?_⟩
  have hμ : μ.re < -(1 / 2) := by linarith
  have r1 : 0 < (μ + 1 + ν).re := by simp only [add_re, one_re]; linarith
  have r2 : 0 < (μ + 1 + -ν).re := by simp only [add_re, one_re, neg_re]; linarith
  have key : ∀ lam : ℂ, lam ^ 2 = ν ^ 2 → 0 < (μ + 1 + lam).re → 0 < (μ + 1 - lam).re → -(1 / 2) < lam.re →
      ∫ t in Ioi x, (t : ℂ) ^ μ * besselJ lam t = 2 ^ μ * Gamma (1 / 2 * μ + 1 / 2 * lam + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * lam + 1 / 2) *
        cos (1 / 2 * (μ - lam) * π) / π - lommelPhi μ ν lam x := fun lam l1 l2 l3 l4 => by
    have h3 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x) (integrableOn_cpow_mul_besselJ (μ := μ) (ν := lam) (by simp at l2 ⊢; linarith) hμ)
      (integrableOn_Ioi_cpow_mul_besselJ lam hμ hx)
    rw [integral_cpow_mul_besselJ_lommel hR l1 l2 hμ hx, integral_Ioi_cpow_mul_besselJ l2 l3 hμ l4] at h3
    rw [← h3]; ring
  have hW := (dlmf_10_5_1 ν (ofReal_mem_slitPlane hx)).2
  rw [wronskian] at hW
  have h2μ : (2 : ℂ) ^ (μ - 1) = 2 ^ μ / 2 := by rw [cpow_sub _ _ two_ne_zero, cpow_one]
  rw [lommelI_ofReal hν h2 hx, key ν rfl r1 (by rwa [sub_eq_add_neg]) (by linarith), key (-ν) (neg_sq ν) r2 (by rwa [sub_neg_eq_add]) (by rw [neg_re]; linarith), lommelSF,
    lommel_bracket_eq hν, h2μ, lommelPhi, lommelPhi, show 1 / 2 * μ + 1 / 2 * -ν + 1 / 2 = 1 / 2 * μ - 1 / 2 * ν + 1 / 2 by ring,
    show 1 / 2 * μ - 1 / 2 * -ν + 1 / 2 = 1 / 2 * μ + 1 / 2 * ν + 1 / 2 by ring, sub_neg_eq_add]
  generalize Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) = G1
  generalize Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2) = G2
  generalize cos (1 / 2 * (μ - ν) * π) = C1
  generalize cos (1 / 2 * (μ + ν) * π) = C2
  generalize deriv (besselJ ν) x = J1 at *
  generalize deriv (besselJ (-ν)) x = J2 at *
  generalize sin (ν * π) = Sn at *
  rw [eq_div_iff (mul_ne_zero hπ hx0)] at hW
  field_simp
  linear_combination (lommels μ ν x) * hW

/-! ### `s_{μ,ν}` as a function of the parameters -/

/-- `∑ (−u)^k/(Γ(p+k+1)Γ(q+k+1))`. -/
noncomputable def lommelB (p q u : ℂ) : ℂ := ∑' k : ℕ, (-u) ^ k * ((Gamma (p + (k + 1 : ℕ)))⁻¹ * (Gamma (q + (k + 1 : ℕ)))⁻¹)

theorem differentiable_lommelB {p q : ℂ → ℂ} (hp : Differentiable ℂ p) (hq : Differentiable ℂ q) (u : ℂ) : Differentiable ℂ fun t => lommelB (p t) (q t) u := by
  intro t₀
  set f : ℕ → ℂ → ℂ := fun k t => (-u) ^ k * ((Gamma (p t + (k + 1 : ℕ)))⁻¹ * (Gamma (q t + (k + 1 : ℕ)))⁻¹) with hf
  have hfd : ∀ k, Differentiable ℂ (f k) := fun k =>
    ((Complex.differentiable_one_div_Gamma.comp (hp.add_const _)).mul (Complex.differentiable_one_div_Gamma.comp (hq.add_const _))).const_mul _
  have hK := isCompact_closedBall t₀ 1
  obtain ⟨P₁, hP₁⟩ := hK.exists_bound_of_continuousOn hp.continuous.continuousOn
  obtain ⟨P₂, hP₂⟩ := hK.exists_bound_of_continuousOn hq.continuous.continuousOn
  choose M hM using fun k => hK.exists_bound_of_continuousOn (hfd k).continuous.continuousOn
  set N := ⌈|P₁| + |P₂| + 2 * ‖u‖⌉₊ with hN
  have hNr : |P₁| + |P₂| + 2 * ‖u‖ ≤ N := Nat.le_ceil _
  have hratio : ∀ k, N ≤ k → ∀ t ∈ Metric.closedBall t₀ 1, ‖f (k + 1) t‖ ≤ 1 / 2 * ‖f k t‖ := fun k hk t ht => by
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have big : ∀ w : ℂ, ∀ P : ℝ, ‖w‖ ≤ P → ((k : ℝ) + 1) - |P| ≤ ‖w + (k + 1 : ℕ)‖ := fun w P hw => by
      have h1 : ‖((k + 1 : ℕ) : ℂ)‖ ≤ ‖w + (k + 1 : ℕ)‖ + ‖w‖ := by
        calc _ = ‖(w + (k + 1 : ℕ)) - w‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      rw [Complex.norm_natCast] at h1; push_cast at h1 ⊢
      linarith [le_abs_self P]
    have n1 := big _ _ (hP₁ t ht)
    have n2 := big _ _ (hP₂ t ht)
    have a1 := abs_nonneg P₁
    have a2 := abs_nonneg P₂
    have a3 := norm_nonneg u
    have e : -u * f k t = (p t + (k + 1 : ℕ)) * (q t + (k + 1 : ℕ)) * f (k + 1) t := by
      simp only [hf]
      rw [inv_Gamma_eq_mul_inv_Gamma_add_one (p t + (k + 1 : ℕ)), inv_Gamma_eq_mul_inv_Gamma_add_one (q t + (k + 1 : ℕ)), pow_succ,
        show p t + ((k + 1 + 1 : ℕ) : ℂ) = p t + (k + 1 : ℕ) + 1 by push_cast; ring, show q t + ((k + 1 + 1 : ℕ) : ℂ) = q t + (k + 1 : ℕ) + 1 by push_cast; ring]
      ring
    have e2 := congrArg norm e
    rw [norm_mul (-u), norm_mul (_ * _), norm_mul (p t + _), norm_neg] at e2
    have h5 : 2 * ‖u‖ + 1 ≤ ‖p t + (k + 1 : ℕ)‖ * ‖q t + (k + 1 : ℕ)‖ := by
      calc 2 * ‖u‖ + 1 ≤ ‖p t + (k + 1 : ℕ)‖ * 1 := by linarith
        _ ≤ _ := by gcongr; linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (f (k + 1) t))
    rw [← e2] at h6
    by_contra h7
    push Not at h7
    have := norm_nonneg (f k t)
    nlinarith [mul_nonneg a3 this, mul_nonneg a3 (norm_nonneg (f (k + 1) t))]
  have hgeo : ∀ j, ∀ t ∈ Metric.closedBall t₀ 1, ‖f (j + N) t‖ ≤ |M N| * (1 / 2) ^ j := fun j t ht => by
    induction j with
    | zero => rw [zero_add, pow_zero, mul_one]; exact (hM N t ht).trans (le_abs_self _)
    | succ j ih =>
      rw [show j + 1 + N = j + N + 1 by ring, pow_succ]
      linarith [hratio (j + N) (by omega) t ht]
  have hgs : Summable fun j : ℕ => |M N| * (1 / 2 : ℝ) ^ j := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hd := differentiableOn_tsum_of_summable_norm (F := fun j => f (j + N)) hgs (fun j => (hfd _).differentiableOn) Metric.isOpen_ball
    (fun j t ht => hgeo j t (Metric.ball_subset_closedBall ht))
  have hB : Metric.ball t₀ 1 ∈ 𝓝 t₀ := Metric.ball_mem_nhds _ one_pos
  have hfin : DifferentiableAt ℂ (fun t => ∑ i ∈ Finset.range N, f i t) t₀ := DifferentiableAt.fun_sum fun i _ => (hfd i).differentiableAt
  refine (hfin.add (hd.differentiableAt hB)).congr_of_eventuallyEq ?_
  filter_upwards [hB] with t ht
  have hsum : Summable fun k => f k t := (summable_nat_add_iff N).1 (Summable.of_norm_bounded hgs fun j => hgeo j t (Metric.ball_subset_closedBall ht))
  exact (hsum.sum_add_tsum_nat_add N).symm

/-- `S_{μ,ν}/(Γ(½μ+½ν+½)Γ(½μ−½ν+½))`, entire in `μ` and in `ν`. -/
noncomputable def lommelD (μ ν z : ℂ) : ℂ := 1 / 4 * z ^ (μ + 1) * lommelB (1 / 2 * μ + 1 / 2 * ν + 1 / 2) (1 / 2 * μ - 1 / 2 * ν + 1 / 2) (1 / 4 * z ^ 2) +
  2 ^ (μ - 1) * (sin (1 / 2 * (μ - ν) * π) * besselJ ν z - cos (1 / 2 * (μ - ν) * π) * besselY ν z)

/-- `Γ(½μ+½ν+½)Γ(½μ−½ν+½)`. -/
noncomputable def lommelG (μ ν : ℂ) : ℂ := Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2)

theorem LommelReg.lommelG_ne_zero {μ ν : ℂ} (h : LommelReg μ ν) : lommelG μ ν ≠ 0 :=
  mul_ne_zero (Complex.Gamma_ne_zero h.gamma_poles.1) (Complex.Gamma_ne_zero h.gamma_poles.2)

theorem lommelSF_eq_mul {μ ν : ℂ} (h : LommelReg μ ν) (z : ℂ) : lommelSF μ ν z = lommelG μ ν * lommelD μ ν z := by
  have e : qser (lommelC μ ν) z = 1 / 4 * lommelG μ ν * lommelB (1 / 2 * μ + 1 / 2 * ν + 1 / 2) (1 / 2 * μ - 1 / 2 * ν + 1 / 2) (1 / 4 * z ^ 2) := by
    rw [qser, pseries, lommelB, ← tsum_mul_left]
    exact tsum_congr fun k => by rw [lommelC_gamma h, lommelG, neg_pow (1 / 4 * z ^ 2)]; ring
  rw [lommelSF, lommels_eq, e, lommelD, lommelG]; ring

theorem differentiable_inv_lommelG_mu (ν : ℂ) : Differentiable ℂ fun μ => (lommelG μ ν)⁻¹ := by
  simp_rw [lommelG, mul_inv]
  exact (Complex.differentiable_one_div_Gamma.comp (by fun_prop)).mul (Complex.differentiable_one_div_Gamma.comp (by fun_prop))

theorem differentiable_inv_lommelG_nu (μ : ℂ) : Differentiable ℂ fun ν => (lommelG μ ν)⁻¹ := by
  simp_rw [lommelG, mul_inv]
  exact (Complex.differentiable_one_div_Gamma.comp (by fun_prop)).mul (Complex.differentiable_one_div_Gamma.comp (by fun_prop))

theorem differentiable_lommelD_mu (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun μ => lommelD μ ν z := by
  have h1 : Differentiable ℂ fun μ : ℂ => z ^ (μ + 1) := (differentiable_const_cpow hz).comp (by fun_prop : Differentiable ℂ fun μ : ℂ => μ + 1)
  have h2 : Differentiable ℂ fun μ : ℂ => (2 : ℂ) ^ (μ - 1) := (differentiable_const_cpow two_ne_zero).comp (by fun_prop : Differentiable ℂ fun μ : ℂ => μ - 1)
  have h3 := differentiable_lommelB (p := fun μ => 1 / 2 * μ + 1 / 2 * ν + 1 / 2) (q := fun μ => 1 / 2 * μ - 1 / 2 * ν + 1 / 2) (by fun_prop) (by fun_prop) (1 / 4 * z ^ 2)
  unfold lommelD
  exact ((h1.const_mul _).mul h3).add (h2.mul (by fun_prop))

theorem differentiable_lommelD_nu (μ : ℂ) {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun ν => lommelD μ ν z := by
  have h3 := differentiable_lommelB (p := fun ν => 1 / 2 * μ + 1 / 2 * ν + 1 / 2) (q := fun ν => 1 / 2 * μ - 1 / 2 * ν + 1 / 2) (by fun_prop) (by fun_prop) (1 / 4 * z ^ 2)
  have h4 := dlmf_10_2_2_entire_nu hz
  have h5 := dlmf_10_2_3_entire_nu hz
  have h6 : Differentiable ℂ fun ν : ℂ => sin (1 / 2 * (μ - ν) * π) := by fun_prop
  have h7 : Differentiable ℂ fun ν : ℂ => cos (1 / 2 * (μ - ν) * π) := by fun_prop
  unfold lommelD
  exact (h3.const_mul _).add (((h6.mul h4).sub (h7.mul h5)).const_mul _)

/-! ### `S_{μ,ν} = lommelI` -/

theorem lommelD_eq_ofReal {μ : ℂ} (hμ : μ.re < -1 / 2) (ν : ℂ) {x : ℝ} (hx : 0 < x) : lommelD μ ν x = (lommelG μ ν)⁻¹ * lommelI μ ν x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsl : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane hx
  -- all `ν`, `−1 < ℜμ < −½`
  have step : ∀ μ : ℂ, -1 < μ.re → μ.re < -1 / 2 → ∀ ν, lommelD μ ν x = (lommelG μ ν)⁻¹ * lommelI μ ν x := fun μ h1 h2 => by
    have hU : IsOpen {ν : ℂ | |ν.re| < 1 / 2 ∧ |ν.re| < 1 + μ.re ∧ 0 < ν.im} :=
      (isOpen_lt (by fun_prop : Continuous fun ν : ℂ => |ν.re|) continuous_const).inter ((isOpen_lt (by fun_prop : Continuous fun ν : ℂ => |ν.re|) continuous_const).inter (isOpen_lt continuous_const continuous_im))
    have hev : (fun ν => lommelD μ ν x) =ᶠ[𝓝 I] fun ν => (lommelG μ ν)⁻¹ * lommelI μ ν x := by
      filter_upwards [hU.mem_nhds ⟨by simp, by simp; linarith, by simp⟩] with ν hν
      obtain ⟨a1, a2, a3⟩ := hν
      obtain ⟨b1, b2⟩ := lommelSF_eq_lommelI_base (μ := μ) (ν := ν) (fun n e => by rw [e] at a3; simp at a3) a1 (by linarith) h2 hx
      rw [← b2, lommelSF_eq_mul b1, inv_mul_cancel_left₀ b1.lommelG_ne_zero]
    have := AnalyticOnNhd.eq_of_eventuallyEq (fun ν _ => (differentiable_lommelD_nu μ hx0).analyticAt ν)
      (fun ν _ => ((differentiable_inv_lommelG_nu μ).mul (differentiable_lommelI_nu h2 hsl)).analyticAt ν) hev
    exact fun ν => congrFun this ν
  have hO : IsOpen {μ : ℂ | μ.re < -1 / 2} := isOpen_lt continuous_re continuous_const
  have hO2 : IsOpen {μ : ℂ | -1 < μ.re ∧ μ.re < -1 / 2} := (isOpen_lt continuous_const continuous_re).inter hO
  have hm : ((-3 / 4 : ℝ) : ℂ) ∈ {μ : ℂ | -1 < μ.re ∧ μ.re < -1 / 2} := by constructor <;> rw [ofReal_re] <;> norm_num
  refine ((differentiable_lommelD_mu ν hx0).differentiableOn.analyticOnNhd hO).eqOn_of_preconnected_of_eventuallyEq
    (((differentiable_inv_lommelG_mu ν).differentiableOn.mul (differentiableOn_lommelI_mu ν hsl)).analyticOnNhd hO) (convex_halfSpace_re_lt _).isPreconnected hm.2 ?_ hμ
  filter_upwards [hO2.mem_nhds hm] with μ h using step μ h.1 h.2 ν

theorem lommelSF_eq_lommelI {μ ν : ℂ} (h : LommelReg μ ν) (hμ : μ.re < -1 / 2) {z : ℂ} (hz : z ∈ slitPlane) : lommelSF μ ν z = lommelI μ ν z := by
  have hd1 : DifferentiableOn ℂ (lommelSF μ ν) slitPlane := by
    have h1 := (dlmf_11_9_1 h).2.1
    exact h1.congr fun z _ => by rw [lommelS, ite_eq_left h]
  have hd2 := (isInhomSolution_lommelI hμ ν).1
  have hsub : {a : ℂ | (0 : ℝ) < a.re} ⊆ slitPlane := fun a ha => mem_slitPlane_iff.2 (Or.inl ha)
  refine eqOn_slitPlane_of_re_pos hd1 hd2 (fun z hz => ?_) hz
  refine eq_of_eq_real (c := 0) (hd1.mono hsub) (hd2.mono hsub) (fun x hx => ?_) hz
  rw [lommelSF_eq_mul h, lommelD_eq_ofReal hμ ν hx, mul_inv_cancel_left₀ h.lommelG_ne_zero]

/-! ### Exceptional values are isolated -/

theorem eventually_ne_sub_two_mul (w μ₀ : ℂ) : ∀ᶠ μ in 𝓝[≠] μ₀, ∀ m : ℕ, μ ≠ w - 2 * m := by
  set N := ⌈‖w - μ₀‖⌉₊ + 1 with hN
  have h1 : ∀ᶠ μ in 𝓝[≠] μ₀, ∀ m ∈ Finset.range N, μ ≠ w - 2 * m := by
    refine (Filter.eventually_all_finset _).2 fun m _ => ?_
    by_cases h : μ₀ = w - 2 * m
    · rw [← h]; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ μ in 𝓝[≠] μ₀, ‖μ - μ₀‖ < 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds μ₀ one_pos] with μ h using by rwa [Metric.mem_ball, dist_eq_norm] at h
  filter_upwards [h1, h2] with μ h1 h2 m e
  by_cases hm : m < N
  · exact h1 m (Finset.mem_range.2 hm) e
  · push Not at hm
    have h3 : ‖w - μ₀‖ + 1 ≤ m := (add_le_add_left (Nat.le_ceil _) _).trans (by exact_mod_cast hm)
    have h4 : ‖((2 * m : ℕ) : ℂ)‖ ≤ ‖w - μ₀‖ + ‖μ - μ₀‖ := by
      calc _ = ‖(w - μ₀) - (μ - μ₀)‖ := by congr 1; rw [e]; push_cast; ring
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_natCast] at h4; push_cast at h4
    linarith [norm_nonneg (w - μ₀)]

theorem eventually_lommelReg_add (c μ₀ ν : ℂ) : ∀ᶠ μ in 𝓝[≠] μ₀, LommelReg (μ + c) ν := by
  filter_upwards [eventually_ne_sub_two_mul (-1 - ν - c) μ₀, eventually_ne_sub_two_mul (-1 + ν - c) μ₀] with μ h1 h2 n
  exact ⟨fun e => h1 n (by linear_combination e), fun e => h2 n (by linear_combination e)⟩

theorem eventually_lommelReg_mu (μ₀ ν : ℂ) : ∀ᶠ μ in 𝓝[≠] μ₀, LommelReg μ ν := by
  filter_upwards [eventually_lommelReg_add 0 μ₀ ν] with μ h; rwa [add_zero] at h

theorem eventually_lommelReg_nu (μ ν₀ : ℂ) : ∀ᶠ ν in 𝓝[≠] ν₀, LommelReg μ ν := by
  have hneg : Tendsto (fun ν : ℂ => -ν) (𝓝[≠] ν₀) (𝓝[≠] (-ν₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto ν₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ν h e
    exact h (neg_injective e)
  filter_upwards [eventually_ne_sub_two_mul (-1 - μ) ν₀, hneg.eventually (eventually_ne_sub_two_mul (-1 - μ) (-ν₀))] with ν h1 h2 n
  exact ⟨fun e => h1 n (by linear_combination e), fun e => h2 n (by linear_combination e)⟩

/-! ### Continuation in `μ` by the recurrence -/

/-- `lommelI` continued to `ℜμ < 2n − ½`. -/
noncomputable def lommelIn : ℕ → ℂ → ℂ → ℂ → ℂ
  | 0, μ, ν, z => lommelI μ ν z
  | n + 1, μ, ν, z => z ^ (μ - 1) - ((μ - 1) ^ 2 - ν ^ 2) * lommelIn n (μ - 2) ν z

theorem isOpen_re_lt (a : ℝ) : IsOpen {μ : ℂ | μ.re < a} := isOpen_lt continuous_re continuous_const

theorem differentiableOn_lommelIn_mu (n : ℕ) (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableOn ℂ (fun μ => lommelIn n μ ν z) {μ : ℂ | μ.re < 2 * n - 1 / 2} := by
  have hz0 := slitPlane_ne_zero hz
  induction n with
  | zero => exact (differentiableOn_lommelI_mu ν hz).mono fun μ (h : μ.re < _) => by push_cast at h; exact (by linarith : μ.re < -1 / 2)
  | succ n ih =>
    have h1 : Differentiable ℂ fun μ : ℂ => z ^ (μ - 1) := (differentiable_const_cpow hz0).comp (by fun_prop : Differentiable ℂ fun μ : ℂ => μ - 1)
    have h2 : DifferentiableOn ℂ (fun μ => lommelIn n (μ - 2) ν z) {μ : ℂ | μ.re < 2 * (n + 1 : ℕ) - 1 / 2} :=
      ih.comp (g := fun μ => lommelIn n μ ν z) (f := fun μ : ℂ => μ - 2) (by fun_prop) fun μ (h : μ.re < _) => by
        push_cast at h; change (μ - 2).re < _; rw [sub_re, re_ofNat]; linarith
    exact h1.differentiableOn.sub (DifferentiableOn.mul (by fun_prop) h2)

theorem differentiable_lommelIn_nu (n : ℕ) {μ : ℂ} (hμ : μ.re < 2 * n - 1 / 2) {z : ℂ} (hz : z ∈ slitPlane) : Differentiable ℂ fun ν => lommelIn n μ ν z := by
  induction n generalizing μ with
  | zero => exact differentiable_lommelI_nu (by push_cast at hμ; linarith) hz
  | succ n ih =>
    have h2 := ih (μ := μ - 2) (by push_cast at hμ; rw [sub_re, re_ofNat]; linarith)
    exact (differentiable_const _).sub (Differentiable.mul (by fun_prop) h2)

theorem continuousAt_lommelIn (n : ℕ) {μ : ℂ} (hμ : μ.re < 2 * n - 1 / 2) (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℂ => lommelIn n p.1 p.2 z) (μ, ν) := by
  have hz0 := slitPlane_ne_zero hz
  induction n generalizing μ with
  | zero => exact continuousAt_lommelI (by push_cast at hμ; linarith) ν hz
  | succ n ih =>
    have h1 : Continuous fun p : ℂ × ℂ => z ^ (p.1 - 1) := (differentiable_const_cpow hz0).continuous.comp (by fun_prop : Continuous fun p : ℂ × ℂ => p.1 - 1)
    have h2 := ih (μ := μ - 2) (by push_cast at hμ; rw [sub_re, re_ofNat]; linarith)
    have h3 : ContinuousAt (fun p : ℂ × ℂ => lommelIn n (p.1 - 2) p.2 z) (μ, ν) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => lommelIn n p.1 p.2 z) (f := fun p : ℂ × ℂ => (p.1 - 2, p.2)) h2 (by fun_prop)
    exact h1.continuousAt.sub (ContinuousAt.mul (by fun_prop) h3)

theorem lommelD_eq_lommelIn (n : ℕ) {μ : ℂ} (hμ : μ.re < 2 * n - 1 / 2) (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : lommelD μ ν z = (lommelG μ ν)⁻¹ * lommelIn n μ ν z := by
  have hz0 := slitPlane_ne_zero hz
  induction n generalizing μ with
  | zero =>
    have hO := isOpen_re_lt (2 * (0 : ℕ) - 1 / 2)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] μ) (((differentiable_lommelD_mu ν hz0).continuous.tendsto μ).mono_left nhdsWithin_le_nhds)
      (((differentiable_inv_lommelG_mu ν).continuous.continuousAt.mul ((differentiableOn_lommelIn_mu 0 ν hz).continuousOn.continuousAt (hO.mem_nhds hμ))).tendsto.mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_lommelReg_mu μ ν, nhdsWithin_le_nhds (hO.mem_nhds hμ)] with μ' h1 (h2 : μ'.re < _)
    change lommelD μ' ν z = (lommelG μ' ν)⁻¹ * lommelI μ' ν z
    rw [← lommelSF_eq_lommelI h1 (by push_cast at h2; linarith) hz, lommelSF_eq_mul h1, inv_mul_cancel_left₀ h1.lommelG_ne_zero]
  | succ n ih =>
    have hO := isOpen_re_lt (2 * (n + 1 : ℕ) - 1 / 2)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] μ) (((differentiable_lommelD_mu ν hz0).continuous.tendsto μ).mono_left nhdsWithin_le_nhds)
      (((differentiable_inv_lommelG_mu ν).continuous.continuousAt.mul ((differentiableOn_lommelIn_mu (n + 1) ν hz).continuousOn.continuousAt (hO.mem_nhds hμ))).tendsto.mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_lommelReg_add (-2) μ ν, nhdsWithin_le_nhds (hO.mem_nhds hμ)] with μ' h1 (h2 : μ'.re < _)
    rw [← sub_eq_add_neg] at h1
    have h3 : LommelReg μ' ν := by have := h1.add_two; rwa [sub_add_cancel] at this
    have h4 := ih (μ := μ' - 2) (by push_cast at h2; rw [sub_re, re_ofNat]; linarith)
    have h5 : lommelSF (μ' - 2) ν z = lommelIn n (μ' - 2) ν z := by rw [lommelSF_eq_mul h1, h4, mul_inv_cancel_left₀ h1.lommelG_ne_zero]
    have h6 := lommelSF_add_two h1 hz0
    rw [sub_add_cancel, h5, show μ' - 2 + 1 = μ' - 1 by ring, lommelSF_eq_mul h3] at h6
    change lommelD μ' ν z = (lommelG μ' ν)⁻¹ * (z ^ (μ' - 1) - ((μ' - 1) ^ 2 - ν ^ 2) * lommelIn n (μ' - 2) ν z)
    rw [← h6, inv_mul_cancel_left₀ h3.lommelG_ne_zero]

theorem lommelSF_eq_lommelIn (n : ℕ) {μ ν : ℂ} (h : LommelReg μ ν) (hμ : μ.re < 2 * n - 1 / 2) {z : ℂ} (hz : z ∈ slitPlane) : lommelSF μ ν z = lommelIn n μ ν z := by
  rw [lommelSF_eq_mul h, lommelD_eq_lommelIn n hμ ν hz, mul_inv_cancel_left₀ h.lommelG_ne_zero]

theorem lommelS_eq_lommelIn (n : ℕ) {μ : ℂ} (hμ : μ.re < 2 * n - 1 / 2) (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : lommelS μ ν z = lommelIn n μ ν z := by
  by_cases h : LommelReg μ ν
  · rw [lommelS, ite_eq_left h, lommelSF_eq_lommelIn n h hμ hz]
  · rw [lommelS, ite_eq_right h]
    have hO := isOpen_re_lt (2 * n - 1 / 2)
    refine Tendsto.limUnder_eq ((((differentiableOn_lommelIn_mu n ν hz).continuousOn.continuousAt (hO.mem_nhds hμ)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [eventually_lommelReg_mu μ ν, nhdsWithin_le_nhds (hO.mem_nhds hμ)] with μ' h1 h2 using (lommelSF_eq_lommelIn n h1 h2 hz).symm

/-! ### `S_{μ,ν}` for all `μ, ν` -/

theorem exists_lommel_index (μ : ℂ) : ∃ n : ℕ, μ.re < 2 * n - 1 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (μ.re + 1 / 2)
  exact ⟨n, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

/-- `S_{μ,ν}(z) = ½π∫₀^∞ (z+s)^μ(J_ν(z)Y_ν(z+s) − Y_ν(z)J_ν(z+s))ds`, `ℜμ < −½`, all `ν`, `|ph z| < π`. -/
theorem lommelS_eq_lommelI {μ : ℂ} (hμ : μ.re < -1 / 2) (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : lommelS μ ν z =
    π / 2 * ∫ s in Ioi (0 : ℝ), (z + s) ^ μ * (besselJ ν z * besselY ν (z + s) - besselY ν z * besselJ ν (z + s)) := by
  rw [lommelS_eq_lommelIn 0 (by push_cast; linarith) ν hz, lommelIn, lommelI, cylTail]
  congr 2; funext s; rw [cylinderC]; ring

/-- `S_{μ,ν}(z) = z^{μ−1} − ((μ−1)² − ν²)S_{μ−2,ν}(z)` for all `μ, ν`. -/
theorem lommelS_eq_sub (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : lommelS μ ν z = z ^ (μ - 1) - ((μ - 1) ^ 2 - ν ^ 2) * lommelS (μ - 2) ν z := by
  obtain ⟨n, hn⟩ := exists_lommel_index μ
  rw [lommelS_eq_lommelIn (n + 1) (by push_cast; linarith) ν hz, lommelS_eq_lommelIn n (by rw [sub_re, re_ofNat]; linarith) ν hz, lommelIn]

/-- `S_{μ,ν}(z)` is continuous in `(μ, ν)`. -/
theorem continuous_lommelS {z : ℂ} (hz : z ∈ slitPlane) : Continuous fun p : ℂ × ℂ => lommelS p.1 p.2 z := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨n, hn⟩ := exists_lommel_index p.1
  refine (continuousAt_lommelIn n hn p.2 hz).congr ?_
  filter_upwards [((isOpen_re_lt (2 * n - 1 / 2)).preimage continuous_fst).mem_nhds hn] with q hq using (lommelS_eq_lommelIn n hq q.2 hz).symm

/-- `S_{μ,ν}(z)` is an entire function of `μ`. -/
theorem differentiable_lommelS_mu (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : Differentiable ℂ fun μ => lommelS μ ν z := fun μ => by
  obtain ⟨n, hn⟩ := exists_lommel_index μ
  have hO := (isOpen_re_lt (2 * n - 1 / 2)).mem_nhds hn
  refine ((differentiableOn_lommelIn_mu n ν hz).differentiableAt hO).congr_of_eventuallyEq ?_
  filter_upwards [hO] with μ' h using lommelS_eq_lommelIn n h ν hz

/-- `S_{μ,ν}(z)` is an entire function of `ν`. -/
theorem differentiable_lommelS_nu (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : Differentiable ℂ fun ν => lommelS μ ν z := by
  obtain ⟨n, hn⟩ := exists_lommel_index μ
  simp_rw [fun ν => lommelS_eq_lommelIn n hn ν hz]
  exact differentiable_lommelIn_nu n hn hz

/-- **DLMF 11.9.5**, limiting form: the right-hand side tends to `S_{μ,ν}(z)` as `(μ′, ν′) → (μ, ν)` through regular values, for all `μ, ν`. -/
theorem tendsto_lommelS (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun p : ℂ × ℂ => lommelSF p.1 p.2 z) (𝓝[{p | LommelReg p.1 p.2}] (μ, ν)) (𝓝 (lommelS μ ν z)) := by
  refine (((continuous_lommelS hz).tendsto (μ, ν)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp using by rw [lommelS, ite_eq_left hp]

/-- **DLMF 11.9.5**, limiting form for `μ′ → μ`. -/
theorem tendsto_lommelS_mu (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : Tendsto (fun μ' => lommelSF μ' ν z) (𝓝[≠] μ) (𝓝 (lommelS μ ν z)) := by
  refine (((differentiable_lommelS_mu ν hz).continuous.tendsto μ).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_lommelReg_mu μ ν] with μ' h using by rw [lommelS, ite_eq_left h]

/-- **DLMF 11.9.5**, limiting form for `ν′ → ν`. -/
theorem tendsto_lommelS_nu (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : Tendsto (fun ν' => lommelSF μ ν' z) (𝓝[≠] ν) (𝓝 (lommelS μ ν z)) := by
  refine (((differentiable_lommelS_nu μ hz).continuous.tendsto ν).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_lommelReg_nu μ ν] with ν' h using by rw [lommelS, ite_eq_left h]

theorem isInhomSolution_lommelIn (n : ℕ) {μ : ℂ} (hμ : μ.re < 2 * n - 1 / 2) (ν : ℂ) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) (lommelIn n μ ν) := by
  induction n generalizing μ with
  | zero => exact isInhomSolution_lommelI (by push_cast at hμ; linarith) ν
  | succ n ih =>
    have h := ih (μ := μ - 2) (by push_cast at hμ; rw [sub_re, re_ofNat]; linarith)
    refine isInhomSolution_of_hasDerivAt isOpen_slitPlane
      (w' := fun z => (μ - 1) * z ^ (μ - 1 - 1) - ((μ - 1) ^ 2 - ν ^ 2) * deriv (lommelIn n (μ - 2) ν) z) fun z hz => ?_
    have hz0 := slitPlane_ne_zero hz
    obtain ⟨d1, d2⟩ := h.hasDerivAt isOpen_slitPlane hz
    refine ⟨(hasDerivAt_cpow_const' (μ - 1) hz).sub (d1.const_mul _), (((hasDerivAt_cpow_const' (μ - 1 - 1) hz).const_mul _).sub (d2.const_mul _)).congr_deriv ?_⟩
    have p1 : z ^ (μ - 1 - 1) = z ^ (μ - 2 - 1) * z := by nth_rw 3 [← cpow_one z]; rw [← cpow_add _ _ hz0]; congr 1; ring
    have p2 : z ^ (μ - 1) = z ^ (μ - 2 - 1) * z ^ 2 := by rw [← cpow_ofNat, ← cpow_add _ _ hz0]; congr 1; ring
    rw [lommelIn, show μ - 1 - 1 - 1 = μ - 2 - 1 by ring, p1, p2]
    generalize z ^ (μ - 2 - 1) = Z
    field_simp; ring

/-- **DLMF 11.9.1** for `S_{μ,ν}`, all `μ, ν`. -/
theorem dlmf_11_9_1_S (μ ν : ℂ) : IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) (lommelS μ ν) := by
  obtain ⟨n, hn⟩ := exists_lommel_index μ
  refine isInhomSolution_of_hasDerivAt isOpen_slitPlane (w' := deriv (lommelIn n μ ν)) fun z hz => ?_
  obtain ⟨d1, d2⟩ := (isInhomSolution_lommelIn n hn ν).hasDerivAt isOpen_slitPlane hz
  refine ⟨d1.congr_of_eventuallyEq ?_, by rw [lommelS_eq_lommelIn n hn ν hz]; exact d2⟩
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy using lommelS_eq_lommelIn n hn ν hy

/-- **DLMF 11.9.2** with `S_{μ,ν}`: for all `μ, ν` the solutions of 11.9.1 are the functions `S_{μ,ν} + AJ_ν + BY_ν`. -/
theorem dlmf_11_9_2_S (μ ν : ℂ) (w : ℂ → ℂ) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) w ↔
      ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = lommelS μ ν z + A * besselJ ν z + B * besselY ν z := lommel_general (dlmf_11_9_1_S μ ν) w

/-! ### (iii) Asymptotic expansion -/

/-- `n` steps of the recurrence. -/
theorem lommelS_eq_sum (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) : lommelS μ ν z =
    ∑ k ∈ Finset.range n, z ^ (μ - 1) * ((-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ))) + (-1) ^ n * lommelA (-μ) ν n * lommelS (μ - 2 * n) ν z := by
  have hz0 := slitPlane_ne_zero hz
  induction n with
  | zero => simp [lommelA_zero]
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, lommelS_eq_sub (μ - 2 * n) ν hz, lommelA_succ, show μ - 2 * n - 1 = μ - 1 - (2 * n : ℕ) by push_cast; ring,
      cpow_sub (μ - 1) _ hz0, cpow_natCast, show μ - 2 * ((n + 1 : ℕ) : ℂ) = μ - 2 * n - 2 by push_cast; ring, zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_succ (-1 : ℂ)]
    push_cast
    ring

/-- **DLMF 11.9.9**: `S_{μ,ν}(z) ∼ z^{μ−1}∑ (−1)^k a_k(−μ, ν)z^{−2k}`, `z → ∞`, `|ph z| ≤ π − δ`, all `μ, ν`; the remainder after `m ≥ 0` terms is `O(z^{μ−1−2m})`. -/
theorem dlmf_11_9_9 (μ ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |arg z| ≤ π - δ → 1 ≤ ‖z‖ →
    ‖lommelS μ ν z - z ^ (μ - 1) * ∑ k ∈ Finset.range m, (-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ))‖ ≤ C * ‖z ^ (μ - 1 - 2 * m)‖ := by
  obtain ⟨n₀, hn₀⟩ := exists_lommel_index μ
  set N := n₀ + 1 with hN
  set n := m + N with hn
  have hre : (μ - 2 * n).re < -1 / 2 := by
    have e : (μ - 2 * n).re = μ.re - 2 * n := by simp
    rw [e, hn, hN]; push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨C, hC, hb⟩ := exists_lommelI_le hre ν hδ
  set E := Real.exp (π * |μ.im|) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨∑ k ∈ Finset.Ico m n, ‖lommelA (-μ) ν k‖ + ‖lommelA (-μ) ν n‖ * C * E, by positivity, fun z hz hz1 => ?_⟩
  have h0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 h0
  have hsl : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨fun h => by rw [h, abs_of_pos Real.pi_pos] at hz; linarith, hz0⟩
  have hp : ∀ k : ℕ, z ^ (μ - 1 - 2 * k) = z ^ (μ - 1) * z ^ (-(2 * k : ℤ)) := fun k => by
    rw [cpow_sub _ _ hz0, zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, show (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) by push_cast; ring,
      cpow_natCast, div_eq_mul_inv]
  have hsplit : lommelS μ ν z - z ^ (μ - 1) * ∑ k ∈ Finset.range m, (-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ)) =
      ∑ k ∈ Finset.Ico m n, (-1) ^ k * lommelA (-μ) ν k * z ^ (μ - 1 - 2 * k) + (-1) ^ n * lommelA (-μ) ν n * lommelS (μ - 2 * n) ν z := by
    rw [lommelS_eq_sum μ ν hsl n, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ n)]
    have e : ∑ k ∈ Finset.Ico m n, z ^ (μ - 1) * ((-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ))) =
        ∑ k ∈ Finset.Ico m n, (-1) ^ k * lommelA (-μ) ν k * z ^ (μ - 1 - 2 * k) := Finset.sum_congr rfl fun k _ => by rw [hp]; ring
    rw [e]; ring
  have hn1 : ∀ k : ℕ, ‖(-1 : ℂ) ^ k‖ = 1 := fun k => by rw [norm_pow, norm_neg, norm_one, one_pow]
  have hnk : ∀ k : ℕ, ‖z ^ (μ - 1 - 2 * k)‖ = ‖z‖ ^ (μ.re - 1 - 2 * k) / Real.exp (arg z * μ.im) := fun k => by
    rw [norm_cpow_of_ne_zero hz0]; simp
  have hlow : ‖z‖ ^ (μ.re - 2 * n) ≤ E * ‖z ^ (μ - 1 - 2 * m)‖ := by
    rw [hnk, mul_div_assoc', le_div_iff₀ (Real.exp_pos _), mul_comm]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hz1 ?_) (by positivity) hE0.le
    · refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; gcongr; exact abs_arg_le_pi z
    · rw [hn, hN]; push_cast; linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  rw [hsplit, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)) ?_)
  · rw [norm_mul, norm_mul, hn1, one_mul]
    gcongr ?_ * ?_
    rw [hnk, hnk]
    have : (m : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    gcongr
  · have h1 := hb z hz hz1
    rw [show (μ - 2 * n).re = μ.re - 2 * n by simp] at h1
    have e : lommelS (μ - 2 * n) ν z = lommelI (μ - 2 * n) ν z := by rw [lommelS_eq_lommelIn 0 (by push_cast; linarith) ν hsl, lommelIn]
    rw [norm_mul, norm_mul, hn1, one_mul, e]
    calc _ ≤ ‖lommelA (-μ) ν n‖ * (C * (E * ‖z ^ (μ - 1 - 2 * m)‖)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring

/-- **DLMF §11.9(iii)**: if `μ + ν` or `μ − ν` is the odd positive integer `2n + 1`, then 11.9.9 terminates and is exact, `|ph z| < π`. -/
theorem dlmf_11_9_9_exact {μ ν : ℂ} {n : ℕ} (h : μ + ν = 2 * n + 1 ∨ μ - ν = 2 * n + 1) : (∀ k, n < k → lommelA (-μ) ν k = 0) ∧ ∀ z ∈ slitPlane,
    lommelS μ ν z = z ^ (μ - 1) * ∑ k ∈ Finset.range (n + 1), (-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ)) := by
  have h0 : ∀ k, n < k → lommelA (-μ) ν k = 0 := fun k hk => by
    refine Finset.prod_eq_zero (i := n + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
    push_cast
    rcases h with h | h
    · linear_combination (μ - ν - 2 * n - 1) * h
    · linear_combination (μ + ν - 2 * n - 1) * h
  refine ⟨h0, fun z hz => ?_⟩
  rw [lommelS_eq_sum μ ν hz (n + 1), h0 (n + 1) (by omega), Finset.mul_sum]; ring

end Azurite.DLMF
