/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Gauss
public import Azurite.Texts.DLMF.Chapter10.Section22MellinY
public import Azurite.Texts.DLMF.Chapter10.Section25K

@[expose] public section

/-!
# DLMF 10.22.53: the Gaussian integral of `Y_{2ν}`

For `ν ≠ 0` this is 10.22.52 at orders `±2ν` with 10.2.3 and 10.27.4. For `ν = 0` let `ν → 0`: the
bound `|E_l(z)| ≤ Ce^{ε|z|²}`, uniform for bounded `l` and any `ε > 0`
(`exists_norm_besselE_le_exp_sq`), and the maximum modulus principle in the order dominate the
integrand.
-/

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Growth -/

/-- `|1/Γ(l + k + 1)| ≤ Cη^k` for `‖l‖ ≤ M`. -/
theorem exists_norm_inv_Gamma_le_geom (M : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℂ, ‖l‖ ≤ M → ∀ k : ℕ, ‖(Gamma (l + k + 1))⁻¹‖ ≤ C * η ^ k := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_inv_Gamma_le_ball 0 M
  set N := ⌈M + 1 / η⌉₊ with hN
  have hNM : M + 1 / η ≤ N := Nat.le_ceil _
  refine ⟨B / η ^ N, by positivity, fun l hl k => ?_⟩
  have hb : ∀ k : ℕ, ‖(Gamma (l + k + 1))⁻¹‖ ≤ B := hB l (mem_closedBall_zero_iff.2 hl)
  rcases le_total k N with hk | hk
  · refine (hb k).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη.le hη1 hk) hB0
  · induction k, hk using Nat.le_induction with
    | base => rw [div_mul_cancel₀ _ (by positivity)]; exact hb N
    | succ k hk ih =>
      have hrec := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (l + k + 1)
      have hkr : (N : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : 1 / η ≤ ‖l + k + 1‖ := by
        have := norm_sub_norm_le (((k + 1 : ℕ) : ℂ)) (-l)
        rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add] at this
        push_cast at this
        rw [show (k : ℂ) + 1 + l = l + k + 1 by ring] at this
        linarith
      have h2 := congrArg norm hrec
      rw [norm_mul] at h2
      have h3 := norm_nonneg (Gamma (l + k + 1 + 1))⁻¹
      rw [show l + ((k + 1 : ℕ) : ℂ) + 1 = l + k + 1 + 1 by push_cast; ring]
      have h4 : 1 / η * ‖(Gamma (l + k + 1 + 1))⁻¹‖ ≤ B / η ^ N * η ^ k :=
        (mul_le_mul_of_nonneg_right h1 h3).trans (h2.symm.le.trans ih)
      rw [one_div, inv_mul_le_iff₀ hη] at h4
      calc _ ≤ _ := h4
        _ = _ := by rw [pow_succ]; ring

/-- `‖E_l(z)‖ ≤ Ce^{ε‖z‖²}` uniformly for `‖l‖ ≤ M`. -/
theorem exists_norm_besselE_le_exp_sq (M : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℂ, ‖l‖ ≤ M → ∀ z : ℂ, ‖besselE l z‖ ≤ C * Real.exp (ε * ‖z‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_le_geom M (η := 4 * ε) (by positivity) (by linarith)
  refine ⟨C, hC0, fun l hl z => ?_⟩
  have he := (hasSum_exp_real (ε * ‖z‖ ^ 2)).mul_left C
  refine tsum_of_norm_bounded he fun k => ?_
  rw [norm_mul, norm_pow, norm_besselC_le, norm_mul, norm_pow]
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h4]
  calc _ ≤ C * (4 * ε) ^ k / k ! * (1 / 4 * ‖z‖ ^ 2) ^ k := by gcongr; exact hC l hl k
    _ = C * (((4 * ε) * (1 / 4 * ‖z‖ ^ 2)) ^ k / k !) := by rw [mul_pow (4 * ε)]; ring
    _ = _ := by ring_nf

/-- `‖J_l(bt)‖ ≤ C(t^δ + t^{−δ})e^{εt²}` uniformly for `‖l‖ ≤ M`, `|ℜl| ≤ δ`. -/
theorem exists_norm_besselJ_le_exp_sq {b : ℂ} (hb : b ≠ 0) (M : ℝ) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℂ, ‖l‖ ≤ M → |l.re| ≤ δ → ∀ t : ℝ, 0 < t →
      ‖besselJ l (b * t)‖ ≤ C * ((t ^ δ + t ^ (-δ)) * Real.exp (ε * t ^ 2)) := by
  set ε' := min (1 / 4) (ε / ‖b‖ ^ 2) with hε'
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselE_le_exp_sq M hε'0 (min_le_left _ _)
  have hbh : 1 / 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    (f := fun l => (1 / 2 * b) ^ l) ((continuous_id.const_cpow (Or.inl hbh)).continuousOn)
  refine ⟨max A 0 * C, by positivity, fun l hl hre t ht => ?_⟩
  rw [besselJ_eq_mul_besselE, show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring,
    ofReal_pos_mul_cpow ht, norm_mul, norm_mul, norm_cpow_ofReal_pos ht]
  have h1 := rpow_le_rpow_add_rpow_neg ht hre
  have h2 := (hA l (mem_closedBall_zero_iff.2 hl)).trans (le_max_left A 0)
  have h3 : ‖besselE l (b * t)‖ ≤ C * Real.exp (ε * t ^ 2) := by
    refine (hC l hl _).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    have h5 : ε' * (‖b‖ * t) ^ 2 ≤ ε * t ^ 2 := by
      calc ε' * (‖b‖ * t) ^ 2 ≤ ε / ‖b‖ ^ 2 * (‖b‖ * t) ^ 2 := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) hC0
  have p1 : 0 ≤ t ^ δ + t ^ (-δ) := by positivity
  calc _ ≤ (t ^ δ + t ^ (-δ)) * max A 0 * (C * Real.exp (ε * t ^ 2)) := by gcongr
    _ = _ := by ring

theorem integrableOn_gauss_dom {δ : ℝ} (hδ : |δ| < 1) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => (t ^ δ + t ^ (-δ)) * Real.exp (-ε * t ^ 2)) (Ioi 0) := by
  rw [abs_lt] at hδ
  refine ((integrableOn_rpow_mul_exp_neg_mul_sq hε (s := δ) (by linarith)).add
    (integrableOn_rpow_mul_exp_neg_mul_sq hε (s := -δ) (by linarith))).congr_fun
      (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

theorem norm_cexp_neg_mul_ofReal_sq (q : ℂ) (t : ℝ) :
    ‖cexp (-(q * (t : ℂ) ^ 2))‖ = Real.exp (-q.re * t ^ 2) := by
  rw [norm_exp, ← ofReal_pow, neg_re, re_mul_ofReal]; ring_nf

theorem continuousOn_besselJ_mul_ofReal (l : ℂ) {b : ℂ} (_hb : b ≠ 0) :
    ContinuousOn (fun t : ℝ => besselJ l (b * t)) (Ioi 0) := by
  have e : EqOn (fun t : ℝ => (t : ℂ) ^ l * ((1 / 2 * b) ^ l * besselE l (b * t)))
      (fun t : ℝ => besselJ l (b * t)) (Ioi 0) := fun t ht => by
    simp only
    rw [besselJ_eq_mul_besselE, show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring,
      ofReal_pos_mul_cpow ht]; ring
  refine ContinuousOn.congr (fun t ht => ?_) e.symm
  exact ((hasDerivAt_cpow_ofReal l ht).continuousAt.mul (continuousAt_const.mul
    ((continuous_besselE l).comp (by fun_prop : Continuous fun t : ℝ => b * (t : ℂ))).continuousAt)
    ).continuousWithinAt

theorem integrableOn_besselJ_gauss {l q b : ℂ} (hb : b ≠ 0) (hl : |l.re| < 1) (hq : 0 < q.re) :
    IntegrableOn (fun t : ℝ => besselJ l (b * t) * cexp (-(q * (t : ℂ) ^ 2))) (Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_le_exp_sq hb ‖l‖ |l.re| (half_pos hq)
  refine Integrable.mono' ((integrableOn_gauss_dom (δ := |l.re|) (by rwa [abs_abs])
    (half_pos hq)).const_mul C) (((continuousOn_besselJ_mul_ofReal l hb).mul
      (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_cexp_neg_mul_ofReal_sq]
  calc _ ≤ C * ((t ^ |l.re| + t ^ (-|l.re|)) * Real.exp (q.re / 2 * t ^ 2)) *
        Real.exp (-q.re * t ^ 2) := by gcongr; exact hC l le_rfl le_rfl t ht
    _ = C * ((t ^ |l.re| + t ^ (-|l.re|)) * (Real.exp (q.re / 2 * t ^ 2) *
        Real.exp (-q.re * t ^ 2))) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ### DLMF 10.22.53 -/

/-- The right-hand side of 10.22.53. -/
noncomputable def gaussYRhs (ν b p : ℂ) : ℂ :=
  -((√π : ℝ) / (2 * p) * cexp (-(b ^ 2 / (8 * p ^ 2))) *
    (besselI ν (b ^ 2 / (8 * p ^ 2)) * Complex.tan (ν * π) +
      1 / π * besselK ν (b ^ 2 / (8 * p ^ 2)) * (1 / Complex.cos (ν * π))))

theorem two_mul_ne_int {ν : ℂ} (hν : |ν.re| < 1 / 2) (h0 : ν ≠ 0) (n : ℤ) : 2 * ν ≠ n := by
  intro e
  have h1 := congrArg re e
  have h2 : (2 * ν).re = 2 * ν.re := by simp
  rw [h2, intCast_re] at h1
  rw [abs_lt] at hν
  have h3 : (n : ℝ) < 1 := by linarith
  have h4 : (-1 : ℝ) < n := by linarith
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  have h7 : n = 0 := by omega
  rw [h7, Int.cast_zero, mul_eq_zero] at e
  exact h0 (e.resolve_left two_ne_zero)

theorem dlmf_10_22_53_of_ne_zero {ν b p : ℂ} (hν : |ν.re| < 1 / 2) (h0 : ν ≠ 0)
    (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re) (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), besselY (2 * ν) (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      gaussYRhs ν b p := by
  have hb : b ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hbp; exact lt_irrefl _ hbp
  have hν2 := two_mul_ne_int hν h0
  have hνi : ∀ n : ℤ, ν ≠ n := fun n e => hν2 (2 * n) (by rw [e]; push_cast; ring)
  have hr : (2 * ν).re = 2 * ν.re := by simp
  have hν' := abs_lt.1 hν
  have h1 : |(2 * ν).re| < 1 := by rw [hr, abs_lt]; constructor <;> linarith
  have h2 : |(-(2 * ν)).re| < 1 := by rwa [neg_re, abs_neg]
  have e : ∀ t : ℝ, besselY (2 * ν) (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      Complex.cos (2 * ν * π) / Complex.sin (2 * ν * π) *
        (besselJ (2 * ν) (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2))) +
      (-1 / Complex.sin (2 * ν * π)) *
        (besselJ (-(2 * ν)) (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2))) := fun t => by
    rw [besselY_eq_of_not_int hν2]; ring
  simp only [e]
  rw [integral_add ((integrableOn_besselJ_gauss hb h1 hp2).const_mul _)
    ((integrableOn_besselJ_gauss hb h2 hp2).const_mul _), integral_const_mul, integral_const_mul,
    dlmf_10_22_52 (by linarith [(abs_lt.1 h1).1]) hp2 hp hbp,
    dlmf_10_22_52 (by linarith [(abs_lt.1 h2).1]) hp2 hp hbp, gaussYRhs, dlmf_10_27_4 hνi,
    show 2 * ν / 2 = ν by ring, show -(2 * ν) / 2 = -ν by ring]
  have hs := (sin_mul_pi_ne_zero_iff ν).2 hνi
  have hs2 := (sin_mul_pi_ne_zero_iff (2 * ν)).2 hν2
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * ν * (π : ℂ) = 2 * (ν * π) by ring] at hs2 ⊢
  rw [Complex.sin_two_mul] at hs2 ⊢
  have hc : Complex.cos (ν * π) ≠ 0 := right_ne_zero_of_mul hs2
  rw [Complex.cos_two_mul, Complex.tan_eq_sin_div_cos]
  have hsq := Complex.sin_sq_add_cos_sq (ν * π)
  generalize besselI ν (b ^ 2 / (8 * p ^ 2)) = X
  generalize besselI (-ν) (b ^ 2 / (8 * p ^ 2)) = Y
  generalize cexp (-(b ^ 2 / (8 * p ^ 2))) = W
  generalize ((√π : ℝ) : ℂ) = R
  generalize Complex.sin (ν * π) = S at *
  generalize Complex.cos (ν * π) = K at *
  field_simp
  linear_combination (2 * X * R * W) * hsq

/-- **DLMF 10.22.53**: for `|ℜν| < ½`, `ℜp² > 0`,
`∫₀^∞ Y_{2ν}(bt)e^{−p²t²}dt = −(√π/(2p))e^{−b²/(8p²)}(I_ν(b²/(8p²)) tan νπ + π^{−1}K_ν(b²/(8p²)) sec νπ)`
(branch `ℜp > 0`, and `ℜ(b/p) > 0`, which holds for `b > 0`). -/
theorem dlmf_10_22_53 {ν b p : ℂ} (hν : |ν.re| < 1 / 2) (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re)
    (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), besselY (2 * ν) (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      -((√π : ℝ) / (2 * p) * cexp (-(b ^ 2 / (8 * p ^ 2))) *
        (besselI ν (b ^ 2 / (8 * p ^ 2)) * Complex.tan (ν * π) +
          1 / π * besselK ν (b ^ 2 / (8 * p ^ 2)) * (1 / Complex.cos (ν * π)))) := by
  by_cases h0 : ν = 0
  swap
  · exact dlmf_10_22_53_of_ne_zero hν h0 hp2 hp hbp
  subst h0
  change _ = gaussYRhs 0 b p
  have hb : b ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hbp; exact lt_irrefl _ hbp
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  set x := b ^ 2 / (8 * p ^ 2) with hx
  have hx0 : x ≠ 0 := div_ne_zero (pow_ne_zero _ hb) (mul_ne_zero (by norm_num) (pow_ne_zero _ hp0))
  set s : ℕ → ℂ := fun k => ((1 / 4 * (1 / ((k : ℝ) + 1)) : ℝ) : ℂ) with hs
  have hsr : ∀ k : ℕ, 0 < 1 / 4 * (1 / ((k : ℝ) + 1)) ∧ 1 / 4 * (1 / ((k : ℝ) + 1)) ≤ 1 / 4 :=
    fun k => by
      refine ⟨by positivity, ?_⟩
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
  have hsne : ∀ k, s k ≠ 0 := fun k => ofReal_ne_zero.2 (hsr k).1.ne'
  have hsl : Tendsto s atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
    rw [mul_zero] at h1
    have h2 := (continuous_ofReal.tendsto 0).comp h1
    rw [ofReal_zero] at h2
    exact h2
  have hsre : ∀ k, |(s k).re| < 1 / 2 := fun k => by
    simp only [hs]; rw [ofReal_re, abs_of_pos (hsr k).1]; linarith [(hsr k).2]
  have hval := fun k => dlmf_10_22_53_of_ne_zero (hsre k) (hsne k) hp2 hp hbp
  -- the right side
  have hR : Tendsto (fun k => gaussYRhs (s k) b p) atTop (𝓝 (gaussYRhs 0 b p)) := by
    have hK : Tendsto (fun k => besselK (s k) x) atTop (𝓝 (besselK 0 x)) := by
      have h1 := (tendsto_besselK_int 0 hx0).comp (tendsto_nhdsWithin_iff.2
        ⟨by simpa using hsl, Eventually.of_forall fun k => by simpa using hsne k⟩)
      rw [Int.cast_zero] at h1
      refine h1.congr fun k => ?_
      refine (dlmf_10_27_4 (fun n e => two_mul_ne_int (hsre k) (hsne k) (2 * n) ?_) x).symm
      rw [e]; push_cast; ring
    have hI : Tendsto (fun k => besselI (s k) x) atTop (𝓝 (besselI 0 x)) :=
      ((differentiable_besselI_nu hx0).continuous.tendsto 0).comp hsl
    have hcos : Tendsto (fun k => Complex.cos (s k * π)) atTop (𝓝 (Complex.cos (0 * π))) :=
      ((by fun_prop : Continuous fun z : ℂ => Complex.cos (z * π)).tendsto 0).comp hsl
    have hsin : Tendsto (fun k => Complex.sin (s k * π)) atTop (𝓝 (Complex.sin (0 * π))) :=
      ((by fun_prop : Continuous fun z : ℂ => Complex.sin (z * π)).tendsto 0).comp hsl
    have hc0 : Complex.cos (0 * π) ≠ 0 := by simp
    simp only [gaussYRhs, Complex.tan_eq_sin_div_cos]
    exact (((hI.mul (hsin.div hcos hc0)).add ((hK.const_mul _).mul
      (tendsto_const_nhds.div hcos hc0))).const_mul _).neg
  -- the left side
  have hL : Tendsto (fun k => ∫ t in Ioi (0 : ℝ), besselY (2 * s k) (b * t) *
      cexp (-(p ^ 2 * (t : ℂ) ^ 2))) atTop (𝓝 (∫ t in Ioi (0 : ℝ), besselY (2 * 0) (b * t) *
      cexp (-(p ^ 2 * (t : ℂ) ^ 2)))) := by
    obtain ⟨K, hK0, hK⟩ := exists_norm_besselY_le_of_circle 0 (δ := 1 / 2) (by norm_num)
      (by norm_num)
    obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_le_exp_sq hb 1 (1 / 2) (half_pos hp2)
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ => K * C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) *
        Real.exp (-((p ^ 2).re / 2) * t ^ 2)))
      (fun k => ?_) ((integrableOn_gauss_dom (δ := 1 / 2) (by rw [abs_lt]; norm_num)
        (half_pos hp2)).const_mul _) (fun k => ?_) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      rw [besselY_eq_of_not_int (two_mul_ne_int (hsre k) (hsne k))]
      exact ((continuousOn_const.mul (continuousOn_besselJ_mul_ofReal _ hb)).add
        (continuousOn_const.mul (continuousOn_besselJ_mul_ofReal _ hb))).mul
          (by fun_prop : Continuous fun t : ℝ => cexp (-(p ^ 2 * (t : ℂ) ^ 2))).continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 := hK (b * t) (mul_ne_zero hb (ofReal_ne_zero.2 (ne_of_gt ht))) _
        (fun l hl hre => hC l (by simpa using hl) (by simpa using hre) t ht) (2 * s k) (by
          simp only [hs]
          rw [Int.cast_zero, sub_zero, norm_mul, norm_real, Real.norm_of_nonneg (hsr k).1.le]
          have : ‖(2 : ℂ)‖ = 2 := by simp
          rw [this]; linarith [(hsr k).2])
      rw [norm_mul, norm_cexp_neg_mul_ofReal_sq]
      calc _ ≤ K * (C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) *
            Real.exp ((p ^ 2).re / 2 * t ^ 2))) * Real.exp (-(p ^ 2).re * t ^ 2) := by gcongr
        _ = K * C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) * (Real.exp ((p ^ 2).re / 2 * t ^ 2) *
              Real.exp (-(p ^ 2).re * t ^ 2))) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hc : Continuous fun ν : ℂ => besselY ν (b * t) := (dlmf_10_2_3_entire_nu
        (mul_ne_zero hb (ofReal_ne_zero.2 (ne_of_gt ht)))).continuous
      exact ((hc.tendsto (2 * 0)).comp (hsl.const_mul 2)).mul_const _
  exact tendsto_nhds_unique (hL.congr hval) hR

end Azurite.DLMF
