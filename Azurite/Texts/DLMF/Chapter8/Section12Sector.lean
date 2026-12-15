/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Expansion
public import Azurite.Texts.DLMF.Chapter8.Section11SaddleExt

@[expose] public section

/-!
# DLMF §8.12: complex `a` in the right half-plane — the derivative of the remainder

For complex `a` with `ℜa > 0` and real `λ > 0` (the variable `t`), the proof of 8.12.7 for real
`a` goes through with `|e^{−aη²/2}| = e^{−ℜa η²/2}`:

* `halfSqrt a = (a/2)^{1/2}` (principal), `gaussCx a t = e^{−a(λ − 1 − ln λ)} = e^{−aη²/2}`;
* `density_eq_complex`: `(aλ)^{a−1} e^{−aλ} a/Γ(a) = (a/2)^{1/2} π^{−1/2} e^{−aη²/2} λ^{−1}/Γ*(a)`;
* `hasDerivAt_etaS_complex`: `dS/dλ = (a/2)^{1/2} π^{−1/2} e^{−aη²/2} η′ (1 − h₀/Γ*(a))`;
* `cRem a K` (`R_K = S − e^{−aη²/2}/(2π^{1/2}(a/2)^{1/2}) ∑_{k<K} c_k a^{−k}`), `cRho a K`
  (`ρ_K = 1/Γ*(a) − ∑_{k≤K} ε_k a^{−k}`), and `hasDerivAt_cRem`:
  `dR_K/dλ = −(a/2)^{1/2} π^{−1/2} e^{−aη²/2} η′ (h₀ ρ_K + η c_K a^{−K})`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### `(a/2)^{1/2}` -/

/-- `(a/2)^{1/2}`, principal branch. -/
noncomputable def halfSqrt (a : ℂ) : ℂ := (a / 2) ^ (1 / 2 : ℂ)

theorem halfSqrt_sq (a : ℂ) : halfSqrt a ^ 2 = a / 2 := by
  have h := Complex.cpow_nat_inv_pow (a / 2) (n := 2) (by norm_num)
  rw [halfSqrt, one_div]
  exact_mod_cast h

theorem halfSqrt_ne_zero {a : ℂ} (ha : a ≠ 0) : halfSqrt a ≠ 0 := by
  intro h
  have := halfSqrt_sq a
  rw [h, zero_pow two_ne_zero] at this
  exact ha (by linear_combination (-2 : ℂ) * this)

theorem norm_halfSqrt (a : ℂ) : ‖halfSqrt a‖ = Real.sqrt (‖a‖ / 2) := by
  have h := congrArg norm (halfSqrt_sq a)
  rw [norm_pow, norm_div, Complex.norm_ofNat] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- `(a/2)^{1/2} = e^{(ln a)/2}/√2`. -/
theorem halfSqrt_eq_exp {a : ℂ} (ha : a ≠ 0) :
    halfSqrt a = cexp (Complex.log a / 2) / (Real.sqrt 2 : ℂ) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hlog : Complex.log (a / 2) = Real.log (1 / 2) + Complex.log a := by
    rw [← Complex.log_ofReal_mul h2 ha]; congr 1; push_cast; ring
  have hs2 : (Real.sqrt 2 : ℂ) = cexp ((Real.log 2 / 2 : ℝ) : ℂ) := by
    rw [← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    congr 2; ring
  rw [halfSqrt, cpow_def_of_ne_zero (div_ne_zero ha (by norm_num)), hlog, hs2, ← Complex.exp_sub]
  congr 1
  rw [one_div, Real.log_inv]
  push_cast; ring

theorem halfSqrt_re_nonneg (a : ℂ) : 0 ≤ (halfSqrt a).re := by
  by_cases ha : a = 0
  · subst ha; simp [halfSqrt]
  rw [halfSqrt_eq_exp ha, div_ofReal_re, Complex.exp_re]
  have him : (Complex.log a / 2).im = arg a / 2 := by
    rw [show Complex.log a / 2 = Complex.log a / ((2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im,
      log_im]
  rw [him]
  have hc : 0 ≤ Real.cos (arg a / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_pi_lt_arg a, Real.pi_pos],
      by linarith [arg_le_pi a]⟩
  have := Real.exp_pos (Complex.log a / 2).re
  positivity

/-- `(2πa)^{1/2} = 2 π^{1/2} (a/2)^{1/2}`. -/
theorem two_pi_mul_cpow_half {a : ℂ} (ha : a ≠ 0) :
    (2 * π * a) ^ (1 / 2 : ℂ) = 2 * (Real.sqrt π : ℂ) * halfSqrt a := by
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have hlog : Complex.log (2 * π * a) = Real.log (4 * π) + Complex.log (a / 2) := by
    rw [← Complex.log_ofReal_mul h4 (div_ne_zero ha (by norm_num))]; congr 1; push_cast; ring
  have hs : (2 * (Real.sqrt π : ℂ)) = cexp ((Real.log (4 * π) / 2 : ℝ) : ℂ) := by
    rw [← ofReal_exp, show Real.exp (Real.log (4 * π) / 2) = Real.sqrt (4 * π) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h4]; congr 1; ring]
    rw [show (4 : ℝ) * π = 2 ^ 2 * π by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    push_cast; ring
  have h2pa : 2 * (π : ℂ) * a ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ha
    exact_mod_cast Real.pi_ne_zero
  rw [halfSqrt, cpow_def_of_ne_zero h2pa, cpow_def_of_ne_zero (div_ne_zero ha (by norm_num)), hlog,
    hs, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-! ### The Gaussian factor -/

/-- `e^{−aη²/2} = e^{−a(λ − 1 − ln λ)}` for complex `a` and real `λ`. -/
noncomputable def gaussCx (a : ℂ) (t : ℝ) : ℂ := cexp (-a * ((t - 1 - Real.log t : ℝ) : ℂ))

theorem norm_gaussCx (a : ℂ) (t : ℝ) : ‖gaussCx a t‖ = gaussR a.re t := by
  rw [gaussCx, Complex.norm_exp, gaussR, re_mul_ofReal, neg_re]

theorem gaussCx_ne_zero (a : ℂ) (t : ℝ) : gaussCx a t ≠ 0 := Complex.exp_ne_zero _

theorem gaussCx_eq_cexp_eta (a : ℂ) {t : ℝ} (ht : 0 < t) :
    gaussCx a t = cexp (-a * etaFun t ^ 2 / 2) := by
  rw [gaussCx, etaFun_sq, etaP, ← Complex.ofReal_log ht.le]
  congr 1; push_cast; ring

theorem hasDerivAt_gaussCx (a : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gaussCx a) (-a * ((etaR t * etaDR t : ℝ) : ℂ) * gaussCx a t) t := by
  have h0' : HasDerivAt (fun s : ℝ => s - 1 - Real.log s) (1 - t⁻¹) t :=
    ((hasDerivAt_id' (x := t)).sub_const 1).sub (Real.hasDerivAt_log ht.ne')
  have h0 : HasDerivAt (fun s : ℝ => s - 1 - Real.log s) (etaR t * etaDR t) t := by
    rw [etaR_mul_etaDR ht, one_div]; exact h0'
  have h := ((h0.ofReal_comp).const_mul (-a)).cexp
  refine h.congr_deriv ?_
  rw [gaussCx]; ring

/-! ### The density -/

/-- `(aλ)^{a−1} e^{−aλ} a/Γ(a) = (a/2)^{1/2} π^{−1/2} e^{−aη²/2} λ^{−1}/Γ*(a)`. -/
theorem density_eq_complex {a : ℂ} (ha : 0 < a.re) {t : ℝ} (ht : 0 < t) :
    (a * t) ^ (a - 1) * cexp (-(a * t)) * a / Gamma a =
      halfSqrt a / (Real.sqrt π : ℂ) * gaussCx a t * (t : ℂ)⁻¹ / scaledGamma a := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hG0 := Gamma_ne_zero_of_re_pos ha
  set L := Complex.log a with hL
  set ℓ := Real.log t with hℓ
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hlog : Complex.log (a * t) = ℓ + L := by
    rw [mul_comm, Complex.log_ofReal_mul ht ha0]
  have h1 : (a * t) ^ (a - 1) * a = cexp (L / 2) * cexp ((a - 1) * ℓ) * a ^ (a - 1 / 2) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero ha0 htC), hlog, cpow_def_of_ne_zero ha0, ← hL]
    nth_rewrite 2 [← Complex.exp_log ha0]
    rw [← hL, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have h2 : gaussCx a t * (t : ℂ)⁻¹ = cexp (-(a * t)) * cexp a * cexp ((a - 1) * ℓ) := by
    have ht' : (t : ℂ)⁻¹ = cexp (-(ℓ : ℂ)) := by
      rw [Complex.exp_neg, ← ofReal_exp, hℓ, Real.exp_log ht]
    rw [gaussCx, ht', ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hden : (Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2) ≠ 0 := by
    have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) ?_
    rw [cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  have hsg0 : scaledGamma a ≠ 0 := by
    rw [scaledGamma]; exact div_ne_zero hG0 hden
  have hGam : Gamma a = scaledGamma a * ((Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2)) := by
    rw [scaledGamma, div_mul_cancel₀ _ hden]
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have h2C : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have hs2π : (Real.sqrt (2 * π) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have hea : cexp (-a) * cexp a = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hpow0 : a ^ (a - 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  rw [show (a * t) ^ (a - 1) * cexp (-(a * t)) * a = (a * t) ^ (a - 1) * a * cexp (-(a * t)) by
    ring, h1, hGam, halfSqrt_eq_exp ha0, ← hL, hs2π,
    show cexp (L / 2) / (Real.sqrt 2 : ℂ) / (Real.sqrt π : ℂ) * gaussCx a t * (t : ℂ)⁻¹ =
      cexp (L / 2) / (Real.sqrt 2 : ℂ) / (Real.sqrt π : ℂ) * (gaussCx a t * (t : ℂ)⁻¹) by ring, h2]
  generalize a ^ (a - 1 / 2) = P at hpow0 ⊢
  generalize cexp (L / 2) = X
  generalize cexp ((a - 1) * ℓ) = Y
  generalize cexp (-(a * t)) = Z
  generalize cexp (-a) = U at hea ⊢
  generalize cexp a = V at hea ⊢
  have hU : U ≠ 0 := fun h => by rw [h, zero_mul] at hea; exact zero_ne_one hea
  field_simp
  linear_combination (-(X * Y * Z)) * hea

theorem scaledGamma_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) : scaledGamma a ≠ 0 := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
  rw [scaledGamma]
  refine div_ne_zero (Gamma_ne_zero_of_re_pos ha)
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) ?_)
  rw [cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _

/-! ### The derivative of `S` and of the remainder -/

/-- `dS/dλ = (a/2)^{1/2} π^{−1/2} e^{−aη²/2} η′ (1 − h₀/Γ*(a))` for `ℜa > 0`, `λ > 0`. -/
theorem hasDerivAt_etaS_complex {a : ℂ} (ha : 0 < a.re) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => etaS a s)
      (halfSqrt a / (Real.sqrt π : ℂ) * gaussCx a t * etaDR t * (1 - h0R t / scaledGamma a)) t := by
  have hz : a * (t : ℂ) ∈ slitPlane := by
    left; rw [re_mul_ofReal]; positivity
  have hQ : HasDerivAt (fun s : ℝ => incGammaUpper a (a * (s : ℂ)) / Gamma a)
      (-((a * t) ^ (a - 1) * cexp (-(a * t))) * a / Gamma a) t := by
    have h1 : HasDerivAt (fun z : ℂ => incGammaUpper a (a * z))
        (-((a * t) ^ (a - 1) * cexp (-(a * t))) * a) (t : ℂ) :=
      (hasDerivAt_incGammaUpper a hz).comp (t : ℂ)
        (((hasDerivAt_id' (t : ℂ)).const_mul a).congr_deriv (by ring))
    exact (h1.div_const (Gamma a)).comp_ofReal
  have hE : HasDerivAt (fun s : ℝ => erfc (etaFun (s : ℂ) * halfSqrt a))
      (-(2 / ((√π : ℝ) : ℂ) * cexp (-(etaFun t * halfSqrt a) ^ 2)) *
        ((etaDR t : ℂ) * halfSqrt a)) t := by
    have h1 : HasDerivAt (fun z : ℂ => etaFun z * halfSqrt a) ((etaDR t : ℂ) * halfSqrt a)
        (t : ℂ) := by
      have := (hasDerivAt_etaFun (ofReal_mem_etaDom ht)).mul_const (halfSqrt a)
      rwa [deriv_etaFun_ofReal' ht] at this
    exact ((hasDerivAt_erfc_complex _).comp (t : ℂ) h1).comp_ofReal
  have h : HasDerivAt (fun s : ℝ => etaS a s) _ t := hQ.sub (hE.div_const 2)
  refine h.congr_deriv ?_
  have hexp : cexp (-(etaFun t * halfSqrt a) ^ 2) = gaussCx a t := by
    rw [gaussCx_eq_cexp_eta a ht, mul_pow, halfSqrt_sq]; congr 1; ring
  have hd := density_eq_complex ha ht
  have hdh : (t : ℂ)⁻¹ = (etaDR t : ℂ) * (h0R t : ℂ) := by
    rw [← ofReal_mul, etaDR_mul_h0R ht]; push_cast; simp
  have hsg := scaledGamma_ne_zero_of_re_pos ha
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have e1 : -((a * t) ^ (a - 1) * cexp (-(a * t))) * a / Gamma a =
      -(halfSqrt a / (Real.sqrt π : ℂ) * gaussCx a t * ((etaDR t : ℂ) * (h0R t : ℂ)) /
        scaledGamma a) := by
    rw [← hdh, ← hd]; ring
  rw [e1, hexp]
  field_simp
  ring

/-- `R_K = S − e^{−aη²/2}/(2π^{1/2}(a/2)^{1/2}) ∑_{k<K} c_k a^{−k}` for complex `a`. -/
noncomputable def cRem (a : ℂ) (K : ℕ) (t : ℝ) : ℂ :=
  etaS a t - gaussCx a t / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
    ∑ k ∈ Finset.range K, etaC k t * a⁻¹ ^ k

/-- `ρ_K = 1/Γ*(a) − ∑_{k ≤ K} ε_k a^{−k}` for complex `a`. -/
noncomputable def cRho (a : ℂ) (K : ℕ) : ℂ :=
  (scaledGamma a)⁻¹ - ∑ k ∈ Finset.range (K + 1), etaEps k * a⁻¹ ^ k

/-- **The derivative of the remainder** for `ℜa > 0`:
`dR_K/dλ = −(a/2)^{1/2} π^{−1/2} e^{−aη²/2} η′ (h₀ ρ_K + η c_K a^{−K})`. -/
theorem hasDerivAt_cRem {a : ℂ} (ha : 0 < a.re) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cRem a K)
      (-(halfSqrt a / (Real.sqrt π : ℂ) * gaussCx a t * etaDR t) *
        (h0R t * cRho a K + etaR t * etaC K t * a⁻¹ ^ K)) t := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hS := hasDerivAt_etaS_complex ha ht
  have hG := (hasDerivAt_gaussCx a ht).div_const (2 * (Real.sqrt π : ℂ) * halfSqrt a)
  have hsum : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range K, etaC k s * a⁻¹ ^ k)
      (∑ k ∈ Finset.range K, etaDR t * etaD (etaC k) t * a⁻¹ ^ k) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_etaC_ofReal k ht).mul_const _
  have h := hS.sub (hG.mul hsum)
  unfold cRem
  refine h.congr_deriv ?_
  have htel := teleL_eq_teleR ha0 K (ofReal_mem_etaDom' ht)
  rw [teleL, teleR, etaFun_ofReal_eq ht, etaH0_ofReal ht] at htel
  rw [Finset.sum_sub_distrib] at htel
  have e1 : ∑ k ∈ Finset.range K, (etaR t : ℂ) * etaC k t * a * a⁻¹ ^ k =
      (etaR t : ℂ) * a * ∑ k ∈ Finset.range K, etaC k t * a⁻¹ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ Finset.range K, etaDR t * etaD (etaC k) t * a⁻¹ ^ k =
      etaDR t * ∑ k ∈ Finset.range K, etaD (etaC k) t * a⁻¹ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1] at htel
  rw [e2, cRho]
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hr0 := halfSqrt_ne_zero ha0
  have hq0 : 2 * (Real.sqrt π : ℂ) * halfSqrt a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπC) hr0
  have hr : halfSqrt a / (Real.sqrt π : ℂ) = a / (2 * (Real.sqrt π : ℂ) * halfSqrt a) := by
    have h2 := halfSqrt_sq a
    field_simp
    linear_combination (2 : ℂ) * h2
  have hsg := scaledGamma_ne_zero_of_re_pos ha
  push_cast
  rw [hr]
  generalize ∑ k ∈ Finset.range K, etaC k t * a⁻¹ ^ k = S1 at *
  generalize ∑ k ∈ Finset.range K, etaD (etaC k) t * a⁻¹ ^ k = S2 at *
  generalize ∑ k ∈ Finset.range (K + 1), etaEps k * a⁻¹ ^ k = S3 at *
  generalize 2 * (Real.sqrt π : ℂ) * halfSqrt a = q at *
  field_simp
  linear_combination (-(gaussCx a t) * (etaDR t : ℂ) * scaledGamma a) * htel

end Azurite.DLMF
