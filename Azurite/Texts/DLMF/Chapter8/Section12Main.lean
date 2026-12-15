/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Real
public import Azurite.Texts.DLMF.Chapter8.Section10

@[expose] public section

/-!
# DLMF §8.12: the derivative of the remainder

For real `a > 0` and `λ > 0` (the variable `t`): `S(a, λ)` in real form (`etaSR`),
`dS/dλ = (a/2π)^{1/2} e^{−aη²/2} η′ (1 − h₀/Γ*(a))` (`hasDerivAt_etaSR`, with the real scaled
gamma function `gammaStarR`), and for the remainder
`R_K = S − (2πa)^{−1/2} e^{−aη²/2} ∑_{k<K} c_k a^{−k}` (`etaRem`):
`dR_K/dλ = −(a/2π)^{1/2} e^{−aη²/2} η′ (h₀ ρ_K + η c_K a^{−K})` (`hasDerivAt_etaRem`), where
`ρ_K = 1/Γ*(a) − ∑_{k ≤ K} ε_k a^{−k}`. The key step is the telescoping identity
`∑_{k<K} (dc_k/dη a^{−k} − η c_k a^{1−k}) = η c_K a^{1−K} + a − a h₀ ∑_{k ≤ K} ε_k a^{−k}`
(`telescope_eq`), from the recursion off `λ = 1` and by continuity at `λ = 1`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- The real scaled gamma function `Γ*(a) = Γ(a)/((2π)^{1/2} e^{−a} a^{a−1/2})`. -/
noncomputable def gammaStarR (a : ℝ) : ℝ :=
  Real.Gamma a / (Real.sqrt (2 * π) * Real.exp (-a) * a ^ (a - 1 / 2))

theorem gammaStarR_pos {a : ℝ} (ha : 0 < a) : 0 < gammaStarR a :=
  div_pos (Real.Gamma_pos_of_pos ha) (by positivity)

theorem scaledGamma_ofReal {a : ℝ} (ha : 0 < a) : scaledGamma a = (gammaStarR a : ℂ) := by
  rw [scaledGamma, gammaStarR, Complex.Gamma_ofReal,
    show (a : ℂ) - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow ha.le, ← ofReal_neg, ← ofReal_exp]
  push_cast; ring

/-- `S(a, λ) = Q(a, aλ) − ½ erfc(η (a/2)^{1/2})` in real form. -/
noncomputable def etaSR (a t : ℝ) : ℝ :=
  incGammaUpperR a (a * t) / Real.Gamma a - BZ.erfc (etaR t * Real.sqrt (a / 2)) / 2

/-- `(at)^{a−1} e^{−at} a/Γ(a) = (a/2π)^{1/2} e^{−aη²/2} λ^{−1}/Γ*(a)`. -/
theorem density_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (a * t) ^ (a - 1) * Real.exp (-(a * t)) * a / Real.Gamma a =
      Real.sqrt (a / (2 * π)) * gaussR a t * (1 / t) / gammaStarR a := by
  have hG : Real.Gamma a = gammaStarR a * (Real.sqrt (2 * π) * Real.exp (-a) * a ^ (a - 1 / 2)) := by
    rw [gammaStarR, div_mul_cancel₀ _ (by positivity)]
  have hgs := gammaStarR_pos ha
  rw [hG, gaussR, Real.mul_rpow ha.le ht.le, Real.rpow_sub_one ha.ne', Real.rpow_sub_one ht.ne',
    Real.rpow_sub ha, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
  have h2pi : 0 < Real.sqrt (2 * π) := by positivity
  rw [show -a * (t - 1 - Real.log t) = -(a * t) + a + a * Real.log t by ring, Real.exp_add,
    Real.exp_add, Real.exp_neg a]
  field_simp
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
  ring_nf

theorem sqrt_half_div_sqrt_pi (a : ℝ) (_ha : 0 ≤ a) :
    Real.sqrt (a / 2) / Real.sqrt π = Real.sqrt (a / (2 * π)) := by
  rw [← Real.sqrt_div' _ Real.pi_pos.le, div_div]

/-- `dS/dλ = (a/2π)^{1/2} e^{−aη²/2} η′ (1 − h₀/Γ*(a))`. -/
theorem hasDerivAt_etaSR {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (etaSR a)
      (Real.sqrt (a / (2 * π)) * gaussR a t * etaDR t * (1 - h0R t / gammaStarR a)) t := by
  set c := Real.sqrt (a / 2) with hc
  have hQ : HasDerivAt (fun s => incGammaUpperR a (a * s))
      (-((a * t) ^ (a - 1) * Real.exp (-(a * t))) * a) t :=
    (hasDerivAt_incGammaUpperR a (mul_pos ha ht)).comp t ((hasDerivAt_id' t).const_mul a |>.congr_deriv (by ring))
  have hE : HasDerivAt (fun s => BZ.erfc (etaR s * c))
      (-(2 / Real.sqrt π * Real.exp (-(etaR t * c) ^ 2)) * (etaDR t * c)) t :=
    (hasDerivAt_BZ_erfc _).comp t ((hasDerivAt_etaR ht).mul_const c)
  have h := (hQ.div_const (Real.Gamma a)).sub (hE.div_const 2)
  refine h.congr_deriv ?_
  have hd := density_eq ha ht
  have hdh := etaDR_mul_h0R ht
  have hgs := gammaStarR_pos ha
  have hc2 : c ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(etaR t * c) ^ 2) = gaussR a t := by
    rw [gaussR_eq ht, mul_pow, hc2]; ring_nf
  have hsq : c / Real.sqrt π = Real.sqrt (a / (2 * π)) := sqrt_half_div_sqrt_pi a ha.le
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  rw [hexp]
  have e1 : -((a * t) ^ (a - 1) * Real.exp (-(a * t))) * a / Real.Gamma a =
      -(Real.sqrt (a / (2 * π)) * gaussR a t * (etaDR t * h0R t) / gammaStarR a) := by
    rw [hdh, ← hd]; ring
  rw [e1, ← hsq]
  field_simp
  ring

/-! ### The telescoping identity -/

/-- The left side of the telescoping identity. -/
noncomputable def teleL (A : ℂ) (K : ℕ) (l : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, (etaD (etaC k) l * A⁻¹ ^ k - etaFun l * etaC k l * A * A⁻¹ ^ k)

/-- The right side of the telescoping identity. -/
noncomputable def teleR (A : ℂ) (K : ℕ) (l : ℂ) : ℂ :=
  etaFun l * etaC K l * A * A⁻¹ ^ K + A -
    A * etaH0 l * ∑ k ∈ Finset.range (K + 1), etaEps k * A⁻¹ ^ k

theorem teleL_eq_teleR_of_ne {A : ℂ} (hA : A ≠ 0) (K : ℕ) {l : ℂ} (hl : l ∈ etaReg) :
    teleL A K l = teleR A K l := by
  have hη := etaFun_ne_zero hl.1.1 hl.2
  have hs : l - 1 ≠ 0 := sub_ne_zero.mpr hl.2
  have hH := etaH0_eq_of_ne hl.2
  induction K with
  | zero =>
    rw [teleL, teleR, Finset.sum_range_zero, Finset.sum_range_one, etaEps_zero,
      etaC_zero_eq hl.1 hl.2, hH]
    field_simp
    ring
  | succ K ih =>
    rw [teleL, Finset.sum_range_succ, ← teleL, ih, teleR, teleR, Finset.sum_range_succ _ (K + 1)]
    have hrec := etaC_succ_eq K hl.1 hl.2
    have hD : etaD (etaC K) l = etaFun l * etaC (K + 1) l - etaEps (K + 1) * etaH0 l := by
      rw [hrec, hH]; field_simp; ring
    rw [hD, pow_succ]
    field_simp
    ring

theorem continuousOn_teleL (A : ℂ) (K : ℕ) : ContinuousOn (teleL A K) etaDom' := by
  unfold teleL
  refine continuousOn_finsetSum _ fun k _ => ?_
  have h1 := (differentiableOn_etaD (differentiableOn_etaC k)).continuousOn
  have h2 := (differentiableOn_etaFun.mono etaDom'_subset).continuousOn
  have h3 := (differentiableOn_etaC k).continuousOn
  exact (h1.mul continuousOn_const).sub (((h2.mul h3).mul continuousOn_const).mul continuousOn_const)

theorem continuousOn_teleR (A : ℂ) (K : ℕ) : ContinuousOn (teleR A K) etaDom' := by
  unfold teleR
  have h2 := (differentiableOn_etaFun.mono etaDom'_subset).continuousOn
  have h3 := (differentiableOn_etaC K).continuousOn
  have h4 := (differentiableOn_etaH0.mono etaDom'_subset).continuousOn
  exact ((((h2.mul h3).mul continuousOn_const).mul continuousOn_const).add continuousOn_const).sub
    ((continuousOn_const.mul h4).mul continuousOn_const)

/-- **The telescoping identity** on all of `etaDom'`. -/
theorem teleL_eq_teleR {A : ℂ} (hA : A ≠ 0) (K : ℕ) {l : ℂ} (hl : l ∈ etaDom') :
    teleL A K l = teleR A K l := by
  by_cases h1 : l = 1
  · subst h1
    have hL := (continuousOn_teleL A K).continuousAt (isOpen_etaDom'.mem_nhds hl)
    have hR := (continuousOn_teleR A K).continuousAt (isOpen_etaDom'.mem_nhds hl)
    have hev : teleL A K =ᶠ[𝓝[≠] 1] teleR A K := by
      have : etaDom' ∈ 𝓝[≠] (1 : ℂ) := nhdsWithin_le_nhds (isOpen_etaDom'.mem_nhds hl)
      filter_upwards [this, self_mem_nhdsWithin] with w hw hw1
      exact teleL_eq_teleR_of_ne hA K ⟨hw, hw1⟩
    exact tendsto_nhds_unique ((hL.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hR.tendsto.mono_left nhdsWithin_le_nhds)
  · exact teleL_eq_teleR_of_ne hA K ⟨hl, h1⟩

/-! ### The remainder -/

/-- `R_K = S − (2πa)^{−1/2} e^{−aη²/2} ∑_{k<K} c_k a^{−k}`. -/
noncomputable def etaRem (a : ℝ) (K : ℕ) (t : ℝ) : ℂ :=
  (etaSR a t : ℂ) - ((gaussR a t / Real.sqrt (2 * π * a) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range K, etaC k t * (a : ℂ)⁻¹ ^ k

/-- `ρ_K = 1/Γ*(a) − ∑_{k ≤ K} ε_k a^{−k}`. -/
noncomputable def etaRho (a : ℝ) (K : ℕ) : ℂ :=
  ((gammaStarR a)⁻¹ : ℝ) - ∑ k ∈ Finset.range (K + 1), etaEps k * (a : ℂ)⁻¹ ^ k

theorem hasDerivAt_etaC_ofReal (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => etaC k s) (etaDR t * etaD (etaC k) t) t := by
  have h := ((differentiableOn_etaC k).differentiableAt
    (isOpen_etaDom'.mem_nhds (ofReal_mem_etaDom' ht))).hasDerivAt.comp_ofReal
  refine h.congr_deriv ?_
  have hd := (ofReal_mem_etaDom' ht).2
  rw [etaD, ← deriv_etaFun_ofReal' ht, mul_div_cancel₀ _ hd]

theorem sqrt_two_pi_mul_mul_sqrt {a : ℝ} (ha : 0 < a) :
    Real.sqrt (2 * π * a) * Real.sqrt (a / (2 * π)) = a := by
  rw [← Real.sqrt_mul (by positivity), show 2 * π * a * (a / (2 * π)) = a ^ 2 by field_simp,
    Real.sqrt_sq ha.le]

/-- **The derivative of the remainder**:
`dR_K/dλ = −(a/2π)^{1/2} e^{−aη²/2} η′ (h₀ ρ_K + η c_K a^{−K})`. -/
theorem hasDerivAt_etaRem {a : ℝ} (ha : 0 < a) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (etaRem a K)
      (-((Real.sqrt (a / (2 * π)) * gaussR a t * etaDR t : ℝ) : ℂ) *
        (h0R t * etaRho a K + etaR t * etaC K t * (a : ℂ)⁻¹ ^ K)) t := by
  have hS := (hasDerivAt_etaSR ha ht).ofReal_comp
  have hG := ((hasDerivAt_gaussR a ht).div_const (Real.sqrt (2 * π * a))).ofReal_comp
  have hsum : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range K, etaC k s * (a : ℂ)⁻¹ ^ k)
      (∑ k ∈ Finset.range K, etaDR t * etaD (etaC k) t * (a : ℂ)⁻¹ ^ k) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_etaC_ofReal k ht).mul_const _
  have h := hS.sub (hG.mul hsum)
  unfold etaRem
  refine h.congr_deriv ?_
  have hA : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have htel := teleL_eq_teleR hA K (ofReal_mem_etaDom' ht)
  rw [teleL, teleR, etaFun_ofReal_eq ht, etaH0_ofReal ht] at htel
  rw [Finset.sum_sub_distrib] at htel
  have e1 : ∑ k ∈ Finset.range K, (etaR t : ℂ) * etaC k t * a * (a : ℂ)⁻¹ ^ k =
      (etaR t : ℂ) * a * ∑ k ∈ Finset.range K, etaC k t * (a : ℂ)⁻¹ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ Finset.range K, etaDR t * etaD (etaC k) t * (a : ℂ)⁻¹ ^ k =
      etaDR t * ∑ k ∈ Finset.range K, etaD (etaC k) t * (a : ℂ)⁻¹ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1] at htel
  rw [e2, etaRho]
  have hsq := sqrt_two_pi_mul_mul_sqrt ha
  have hsq' : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * (Real.sqrt (a / (2 * π)) : ℝ) = a := by
    exact_mod_cast hsq
  have hs0 : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * π * a) := by positivity
    exact_mod_cast this.ne'
  have hgs : ((gammaStarR a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gammaStarR_pos ha).ne'
  have hr : ((Real.sqrt (a / (2 * π)) : ℝ) : ℂ) = a / ((Real.sqrt (2 * π * a) : ℝ) : ℂ) := by
    rw [eq_div_iff hs0, mul_comm]; exact hsq'
  push_cast
  rw [hr]
  generalize ∑ k ∈ Finset.range K, etaC k t * (a : ℂ)⁻¹ ^ k = S1 at *
  generalize ∑ k ∈ Finset.range K, etaD (etaC k) t * (a : ℂ)⁻¹ ^ k = S2 at *
  generalize ∑ k ∈ Finset.range (K + 1), etaEps k * (a : ℂ)⁻¹ ^ k = S3 at *
  generalize ((Real.sqrt (2 * π * a) : ℝ) : ℂ) = q at *
  field_simp
  linear_combination (-(gaussR a t : ℂ) * (etaDR t : ℂ) * (gammaStarR a : ℂ)) * htel

end Azurite.DLMF
