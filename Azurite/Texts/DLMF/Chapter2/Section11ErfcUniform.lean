/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11ErfcTaylor
public import Azurite.Texts.DLMF.Chapter8.Section11SaddleComplex

@[expose] public section

/-!
# DLMF 2.11.15 near the Stokes line `θ = π`

From the representation `stokes_repr`, the Taylor remainder bound `exists_stokesG_rem_bound` and
Laplace's method by moments (`laplace_moments`), followed by Stirling's series:
`F_q(ρe^{iθ}) = i e^{−πiq} (½ erfc(√(ρ/2) c(θ)) − i E/√(2πρ) ∑_{s<K} κₛ(θ, α)/ρˢ) + O(E ρ^{−K−1/2})`
uniformly near `θ = π` (`stokesLocal`), with coefficients `κₛ = stokesKappa` continuous in `(θ, α)`.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `λₛ = ∑_{k≤2s} gₖ [xˢ] mₖ(x)`, the coefficients of the moment expansion of `∫ e^{−ρu}u^{ρ−1}G`. -/
noncomputable def stokesLam (R θ : ℝ) (α : ℂ) (s : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2 * s + 1), stokesTc (R / 2) θ α k * (mPoly k).coeff s

/-- The phase `φ = e^{iθ + iα(π − θ)}` relating `P μ_0` to DLMF's prefactor. -/
noncomputable def stokesPhase (θ : ℝ) (α : ℂ) : ℂ := cexp (θ * I + α * ((π - θ : ℝ) : ℂ) * I)

/-- The coefficients of the local expansion: `κₛ = φ ∑_{j≤s} gⱼ λ_{s−j}` (`gⱼ` Stirling's). -/
noncomputable def stokesKappa (R θ : ℝ) (α : ℂ) (s : ℕ) : ℂ :=
  stokesPhase θ α *
    ∑ j ∈ Finset.range (s + 1), (BZ.stirlingCoeff j : ℂ) * stokesLam R θ α (s - j)

/-- `μ_0 = Γ(ρ)ρ^{−ρ} = 2π e^{−ρ} Γ*(ρ)/√(2πρ)`. -/
theorem gMom_eq_scaledGamma {ρ : ℝ} (hρ : 0 < ρ) :
    (gMom ρ 0 0 : ℂ) = 2 * π * cexp (-(ρ : ℂ)) * scaledGamma ρ / (Real.sqrt (2 * π * ρ) : ℂ) := by
  have h := terminantPref_eq hρ 0 0
  rw [terminantPref, terminantPrefDLMF] at h
  rw [gMom_zero_eq_Gamma hρ]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero, Complex.exp_zero,
    mul_one] at h
  have hs : (Real.sqrt (2 * π * ρ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * π * ρ) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast this.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : cexp (-(ρ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [show -(ρ : ℂ) - ρ = -(ρ : ℂ) + -(ρ : ℂ) by ring, Complex.exp_add] at h
  field_simp at h
  rw [eq_div_iff hs, show 2 * π * ρ = ρ * 2 * π by ring, h]
  ring

/-- `P μ_0 = e^{−πiq} E/√(2πρ) · φ · Γ*(ρ)`, `P = e^{−z} e^{(1−q)iθ}/(2π)`. -/
theorem stokes_pref_eq {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) (α : ℂ) :
    cexp (-(ρ * cexp (θ * I))) * cexp ((1 - ((ρ : ℂ) + α)) * (θ * I)) / (2 * π) *
        (gMom ρ 0 0 : ℂ) =
      cexp (-(π * I * ((ρ : ℂ) + α))) * stokesE ρ θ / (Real.sqrt (2 * π * ρ) : ℂ) *
        (stokesPhase θ α * scaledGamma ρ) := by
  rw [gMom_eq_scaledGamma hρ, stokesE, stokesPhase]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : (Real.sqrt (2 * π * ρ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * π * ρ) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast this.ne'
  field_simp
  simp only [← Complex.exp_add, mul_assoc]
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem stokesC_re_ne_zero {θ : ℝ} (hθ : |θ - π| < π) (hθπ : θ ≠ π) : (stokesC θ).re ≠ 0 := by
  rcases lt_or_gt_of_ne hθπ with h | h
  · exact (stokesC_re_pos (by linarith [(abs_lt.mp hθ).1, Real.pi_pos]) h).ne'
  · exact (stokesC_re_neg h (by linarith [(abs_lt.mp hθ).2, Real.pi_pos])).ne

theorem continuousAt_stokesG_ofReal {R : ℝ} (hD : StokesDisc R) {θ : ℝ} (hθ : |θ - π| < R)
    (hθπ : θ ≠ π) (α : ℂ) {u : ℝ} (hu : 0 < u) : ContinuousAt (stokesG θ α) (u : ℂ) := by
  have hθ' : |θ - π| < π := hθ.trans_le (hD.le_one.trans (by linarith [Real.pi_gt_three]))
  have hU := ofReal_mem_stokesU hu
  have hne1 : (u : ℂ) - stokesTau0 θ ≠ 0 := sub_ne_zero.mpr (stokesTau0_ne_ofReal hθπ hθ' u)
  have hne2 : stokesW u - stokesW (stokesTau0 θ) ≠ 0 := by
    have hw0 : stokesW (stokesTau0 θ) = -I * stokesC θ := stokesW_tau0 hD.le_one hD.sub hD.deriv_le hθ
    rw [stokesW_ofReal hu, hw0]
    intro h
    have := congrArg Complex.im h
    simp at this
    exact stokesC_re_ne_zero hθ' hθπ this
  have h1 : ContinuousAt (fun x : ℂ => x ^ α) (u : ℂ) :=
    continuousAt_id.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hu)
  have hW : ContinuousAt stokesW (u : ℂ) := (differentiableAt_stokesW hU).continuousAt
  have hW' : ContinuousAt (deriv stokesW) (u : ℂ) :=
    (differentiableOn_deriv_stokesW.differentiableAt (isOpen_stokesU.mem_nhds hU)).continuousAt
  unfold stokesG
  exact (h1.div (continuousAt_id.sub continuousAt_const) hne1).sub
    (((continuousAt_const.mul continuousAt_id).mul hW').div (hW.sub continuousAt_const) hne2)

theorem norm_stokesPhase_le {θ : ℝ} (hθ : |θ - π| ≤ 1) {α : ℂ} {A : ℝ} (hα : ‖α‖ ≤ A) :
    ‖stokesPhase θ α‖ ≤ Real.exp A := by
  rw [stokesPhase, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : ((θ : ℂ) * I + α * ((π - θ : ℝ) : ℂ) * I).re = -(α.im * (π - θ)) := by
    simp [mul_re, mul_im]
  rw [hre]
  have h1 : |α.im * (π - θ)| ≤ A := by
    rw [abs_mul, abs_sub_comm]
    calc |α.im| * |θ - π| ≤ ‖α‖ * 1 :=
          mul_le_mul (Complex.abs_im_le_norm α) hθ (abs_nonneg _) (norm_nonneg _)
      _ ≤ A := by linarith
  linarith [neg_abs_le (α.im * (π - θ)), (abs_le.mp h1).1]

/-- **2.11.15 near the Stokes line, `θ ≠ π`**: uniformly for `0 < |θ − π| ≤ r₂` and `|α| ≤ A`,
with the coefficients `κₛ = stokesKappa R θ α s`. -/
theorem stokesLocal (K : ℕ) (A : ℝ) {R : ℝ} (hD : StokesDisc R) :
    ∃ r₂ C ρ₀ : ℝ, 0 < r₂ ∧ r₂ ≤ R / 8 ∧ 0 < ρ₀ ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ θ : ℝ, θ ≠ π → |θ - π| ≤ r₂ → ∀ α : ℂ, ‖α‖ ≤ A →
        ‖terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (stokesKappa R θ α)‖ ≤
          C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
  have hR := hD.pos
  have hR1 := hD.le_one
  set M : ℕ := ⌈A⌉₊ + 1
  have hAM : A ≤ M := (Nat.le_ceil A).trans (by simp only [M]; push_cast; linarith)
  have hM1 : 1 ≤ M := by omega
  obtain ⟨r₂, B, C₀, hr₂, hr₂R, hB, hC₀, hrem⟩ := exists_stokesG_rem_bound hD K M hAM hM1
  obtain ⟨C₁, ρ₁, hρ₁, hlap⟩ := laplace_moments K M hB hC₀
  obtain ⟨C2, R2, hR2, hst⟩ := scaledGamma_real_bound K
  set Λ : ℕ → ℝ := fun s => ∑ k ∈ Finset.range (2 * s + 1), B * |(mPoly k).coeff s|
  set g : ℕ → ℂ := fun k => (BZ.stirlingCoeff k : ℂ)
  set MG := ∑ k ∈ Finset.range K, ‖g k‖
  set MT := ∑ s ∈ Finset.range K, Λ s
  set M3 := ∑ k ∈ Finset.range K, ∑ s ∈ Finset.range K, ‖g k‖ * Λ s
  set C₁' := max C₁ 0
  set Cst := C₁' * (MG + |C2|) + |C2| * MT + M3
  refine ⟨r₂, Real.exp (π * A) * Real.exp A / Real.sqrt (2 * π) * Cst, max (max ρ₁ R2) (A + 1),
    hr₂, hr₂R, by positivity, fun ρ hρ θ hθπ hθ α hα => ?_⟩
  have hρρ₁ : ρ₁ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρR2 : R2 ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have hρA : A + 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hρ1 : 1 ≤ ρ := hR2.trans hρR2
  have hρ0 : 0 < ρ := by linarith
  have hθR : |θ - π| < R := lt_of_le_of_lt hθ (by linarith)
  have hθ1 : |θ - π| ≤ 1 := hθ.trans (by linarith)
  have hq : 0 < ((ρ : ℂ) + α).re := by
    have := (Complex.abs_re_le_norm α).trans hα
    simp only [add_re, ofReal_re]
    linarith [(abs_le.mp this).1]
  have hrepr := stokes_repr hD.le_one hD.sub hD.deriv_le hρ0 hθR hθπ hq
  obtain ⟨hgB, hremθ⟩ := hrem θ hθ α hα
  have hcont : ContinuousOn (fun u : ℝ => stokesG θ α u) (Ioi 0) := fun u hu =>
    ((continuousAt_stokesG_ofReal hD hθR hθπ α hu).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hL := hlap ρ hρρ₁ (fun u => stokesG θ α u) (stokesTc (R / 2) θ α) hcont hgB (hremθ hθπ)
  set q : ℂ := (ρ : ℂ) + α
  set P := cexp (-(ρ * cexp (θ * I))) * cexp ((1 - q) * (θ * I)) / (2 * π)
  set Iint := ∫ u in Ioi (0 : ℝ), cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) * stokesG θ α u
  set μ0 := gMom ρ 0 0
  have hμ0 : 0 ≤ μ0 := gMom_nonneg_zero
  set T := cexp (-(π * I * q)) * stokesE ρ θ / (Real.sqrt (2 * π * ρ) : ℂ)
  set φ := stokesPhase θ α
  set Γs := scaledGamma ρ
  set SL := ∑ s ∈ Finset.range K, stokesLam R θ α s / (ρ : ℂ) ^ s
  set G := ∑ k ∈ Finset.range K, g k / (ρ : ℂ) ^ k
  set D := ∑ s ∈ Finset.range K,
    (∑ k ∈ Finset.range (s + 1), g k * stokesLam R θ α (s - k)) / (ρ : ℂ) ^ s
  have hκ : ∑ s ∈ Finset.range K, stokesKappa R θ α s / (ρ : ℂ) ^ s = φ * D := by
    simp only [D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [stokesKappa, φ, g]
    ring
  have happrox : stokesApprox K ρ θ α (stokesKappa R θ α) =
      I * cexp (-(π * I * q)) * (erfc ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ) / 2) + T * (φ * D) := by
    rw [stokesApprox, hκ]
    simp only [T]
    linear_combination (-(cexp (-(π * I * q)) * stokesE ρ θ / (Real.sqrt (2 * π * ρ) : ℂ) *
      (φ * D))) * I_sq
  have hpref : P * (μ0 : ℂ) = T * (φ * Γs) := stokes_pref_eq hρ0 θ α
  have hdec : terminant q (polarW ρ θ) - stokesApprox K ρ θ α (stokesKappa R θ α) =
      P * (Iint - (μ0 : ℂ) * SL) + T * φ * ((Γs - G) * SL) + T * φ * (G * SL - D) := by
    rw [happrox]
    linear_combination hrepr + SL * hpref
  -- the bounds
  have hρK : 0 < ρ ^ K := pow_pos hρ0 K
  have hinv : ∀ s, ‖1 / (ρ : ℂ) ^ s‖ ≤ 1 := fun s => by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact div_le_one_of_le₀ (one_le_pow₀ hρ1) (by positivity)
  have hs2π : Real.sqrt (2 * π * ρ) = Real.sqrt (2 * π) * Real.sqrt ρ :=
    Real.sqrt_mul (by positivity) ρ
  have hT : ‖T‖ ≤ Real.exp (π * A) * ‖stokesE ρ θ‖ / (Real.sqrt (2 * π) * Real.sqrt ρ) := by
    simp only [T]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs2π]
    gcongr
    exact norm_cexp_neg_pi_I_mul_le ρ hα
  have hφ : ‖φ‖ ≤ Real.exp A := norm_stokesPhase_le hθ1 hα
  have hG : ‖G‖ ≤ MG := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [div_eq_mul_one_div, norm_mul]
    calc ‖g k‖ * ‖1 / (ρ : ℂ) ^ k‖ ≤ ‖g k‖ * 1 := by gcongr; exact hinv k
      _ = ‖g k‖ := mul_one _)
  have hΓG : ‖Γs - G‖ ≤ |C2| / ρ ^ K :=
    (hst ρ hρR2).trans (by gcongr; exact le_abs_self _)
  have hΓ : ‖Γs‖ ≤ MG + |C2| := by
    have h1 : |C2| / ρ ^ K ≤ |C2| := div_le_self (abs_nonneg _) (one_le_pow₀ hρ1)
    calc ‖Γs‖ = ‖G + (Γs - G)‖ := by ring_nf
      _ ≤ ‖G‖ + ‖Γs - G‖ := norm_add_le _ _
      _ ≤ MG + |C2| := by linarith
  have hLam : ∀ s < K, ‖stokesLam R θ α s‖ ≤ Λ s := fun s hs =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
      have hk' := Finset.mem_range.mp hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact hgB k (by omega))
  have hSL : ‖SL‖ ≤ MT := (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => by
    rw [div_eq_mul_one_div, norm_mul]
    calc ‖stokesLam R θ α s‖ * ‖1 / (ρ : ℂ) ^ s‖ ≤ Λ s * 1 :=
          mul_le_mul (hLam s (Finset.mem_range.mp hs)) (hinv s) (norm_nonneg _)
            ((norm_nonneg _).trans (hLam s (Finset.mem_range.mp hs)))
      _ = Λ s := mul_one _)
  have hMT : 0 ≤ MT := (norm_nonneg _).trans hSL
  have hMG : 0 ≤ MG := (norm_nonneg _).trans hG
  have hL' : ‖Iint - (μ0 : ℂ) * SL‖ ≤ C₁ * μ0 / ρ ^ K := hL
  set X := ‖T‖ * Real.exp A
  have hX : 0 ≤ X := by positivity
  have e1 : ‖P * (Iint - (μ0 : ℂ) * SL)‖ ≤ C₁' * (X * (MG + |C2|)) / ρ ^ K := by
    have hPμ : ‖P‖ * μ0 ≤ X * (MG + |C2|) := by
      have : ‖P‖ * μ0 = ‖P * (μ0 : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0]
      rw [this, hpref, norm_mul, norm_mul]
      simp only [X]
      calc ‖T‖ * (‖φ‖ * ‖Γs‖) ≤ ‖T‖ * (Real.exp A * (MG + |C2|)) := by gcongr
        _ = _ := by ring
    rw [norm_mul]
    calc ‖P‖ * ‖Iint - (μ0 : ℂ) * SL‖ ≤ ‖P‖ * (C₁' * μ0 / ρ ^ K) := by
          gcongr; exact hL'.trans (by gcongr; exact le_max_left _ _)
      _ = C₁' * (‖P‖ * μ0) / ρ ^ K := by ring
      _ ≤ C₁' * (X * (MG + |C2|)) / ρ ^ K := by gcongr
  have e2 : ‖T * φ * ((Γs - G) * SL)‖ ≤ X * (|C2| * MT) / ρ ^ K := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖T‖ * ‖φ‖ * (‖Γs - G‖ * ‖SL‖) ≤ ‖T‖ * Real.exp A * (|C2| / ρ ^ K * MT) := by gcongr
      _ = _ := by simp only [X]; ring
  have e3 : ‖T * φ * (G * SL - D)‖ ≤ X * M3 / ρ ^ K := by
    have hc := norm_cauchy_trunc_sub_le g (stokesLam R θ α) K hρ1
    have hM : ∑ k ∈ Finset.range K, ∑ s ∈ Finset.range K, ‖g k‖ * ‖stokesLam R θ α s‖ ≤ M3 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s hs => by
        gcongr; exact hLam s (Finset.mem_range.mp hs)
    rw [norm_mul, norm_mul]
    calc ‖T‖ * ‖φ‖ * ‖G * SL - D‖ ≤ ‖T‖ * Real.exp A * (M3 / ρ ^ K) := by
          gcongr; exact hc.trans (by gcongr)
      _ = _ := by simp only [X]; ring
  have hsum : ‖terminant q (polarW ρ θ) - stokesApprox K ρ θ α (stokesKappa R θ α)‖ ≤
      X * Cst / ρ ^ K := by
    rw [hdec]
    refine (norm_add₃_le).trans ?_
    calc _ ≤ C₁' * (X * (MG + |C2|)) / ρ ^ K + X * (|C2| * MT) / ρ ^ K + X * M3 / ρ ^ K := by
          linarith
      _ = X * Cst / ρ ^ K := by simp only [Cst]; ring
  have hCst : 0 ≤ Cst := by positivity
  refine hsum.trans ?_
  have hsq : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  calc X * Cst / ρ ^ K ≤ Real.exp (π * A) * ‖stokesE ρ θ‖ / (Real.sqrt (2 * π) * Real.sqrt ρ) *
        Real.exp A * Cst / ρ ^ K := by simp only [X]; gcongr
    _ = _ := by field_simp

/-! ### Continuity in `θ` and the Stokes line itself -/

theorem continuous_terminant_polarW (q : ℂ) (ρ : ℝ) :
    Continuous fun θ : ℝ => terminant q (polarW ρ θ) := by
  unfold terminant polarW
  exact continuous_const.mul ((differentiable_eiP q).continuous.comp (by fun_prop))

theorem continuous_stokesE (ρ : ℝ) : Continuous fun θ : ℝ => stokesE ρ θ := by
  unfold stokesE; fun_prop

theorem continuousAt_stokesC_pi : ContinuousAt stokesC π :=
  continuousOn_stokesC.continuousAt (isOpen_Ioo.mem_nhds
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

theorem continuousAt_stokesKappa {R : ℝ} (hD : StokesDisc R) (α : ℂ) (s : ℕ) :
    ContinuousAt (fun θ => stokesKappa R θ α s) π := by
  have hR := hD.pos
  have hTc : ∀ k, ContinuousAt (fun θ : ℝ => stokesTc (R / 2) θ α k) π := fun k => by
    have h := continuousOn_stokesTc hD (r := R / 2) (by positivity) (by linarith) k
    have hopen : IsOpen {p : ℝ × ℂ | |p.1 - π| < R / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    have hat := h.continuousAt (x := ((π : ℝ), α)) (hopen.mem_nhds (by
      simp only [mem_ofPred_eq, sub_self, abs_zero]; positivity))
    exact hat.comp (f := fun θ : ℝ => (θ, α)) (by fun_prop : Continuous fun θ : ℝ => (θ, α)).continuousAt
  have hLam : ∀ j, ContinuousAt (fun θ : ℝ => stokesLam R θ α j) π := fun j => by
    unfold stokesLam
    exact tendsto_finsetSum _ fun k _ => (hTc k).mul continuousAt_const
  unfold stokesKappa stokesPhase
  exact ((by fun_prop : Continuous fun θ : ℝ => cexp (θ * I + α * ((π - θ : ℝ) : ℂ) * I)).continuousAt).mul
    (tendsto_finsetSum _ fun j _ => continuousAt_const.mul (hLam _))

theorem continuousAt_stokesApprox (K : ℕ) (ρ : ℝ) (α : ℂ) {h : ℝ → ℕ → ℂ}
    (hh : ∀ s, ContinuousAt (fun θ => h θ s) π) :
    ContinuousAt (fun θ => stokesApprox K ρ θ α (h θ)) π := by
  unfold stokesApprox
  have he : ContinuousAt (fun θ => erfc ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ)) π :=
    dlmf_7_2_i_erfc_entire.continuous.continuousAt.comp
      (continuousAt_const.mul continuousAt_stokesC_pi)
  have hs : ContinuousAt (fun θ => ∑ s ∈ Finset.range K, h θ s / (ρ : ℂ) ^ s) π :=
    tendsto_finsetSum _ fun s _ => (hh s).div_const _
  exact continuousAt_const.mul ((he.div_const 2).sub
    (((continuousAt_const.mul (continuous_stokesE ρ).continuousAt).div_const _).mul hs))

/-- A bound valid on a punctured neighbourhood of `π` extends to `π` by continuity. -/
theorem le_at_pi_of_punctured {f g : ℝ → ℝ} (hf : ContinuousAt f π) (hg : ContinuousAt g π)
    {r : ℝ} (hr : 0 < r) (h : ∀ θ, θ ≠ π → |θ - π| ≤ r → f θ ≤ g θ) : f π ≤ g π := by
  refine le_of_tendsto_of_tendsto (b := 𝓝[≠] π) (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) ?_
  have h1 : ∀ᶠ θ in 𝓝 π, |θ - π| ≤ r := by
    have : ∀ᶠ θ in 𝓝 π, θ ∈ Ioo (π - r) (π + r) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    exact this.mono fun θ hθ => abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with θ h2 h3
  exact h θ h3 h2

/-- `stokesLocal` including `θ = π`. -/
theorem stokesNear (K : ℕ) (A : ℝ) {R : ℝ} (hD : StokesDisc R) :
    ∃ r₂ C ρ₀ : ℝ, 0 < r₂ ∧ r₂ ≤ R / 8 ∧ 0 < ρ₀ ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ θ : ℝ, |θ - π| ≤ r₂ → ∀ α : ℂ, ‖α‖ ≤ A →
        ‖terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (stokesKappa R θ α)‖ ≤
          C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
  obtain ⟨r₂, C, ρ₀, hr₂, hr₂R, hρ₀, h⟩ := stokesLocal K A hD
  refine ⟨r₂, C, ρ₀, hr₂, hr₂R, hρ₀, fun ρ hρ θ hθ α hα => ?_⟩
  by_cases hθπ : θ = π
  · subst hθπ
    refine le_at_pi_of_punctured (f := fun θ => ‖terminant (ρ + α) (polarW ρ θ) -
      stokesApprox K ρ θ α (stokesKappa R θ α)‖)
      (g := fun θ => C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K)) ?_ ?_ hr₂
      fun θ h1 h2 => h ρ hρ θ h1 h2 α hα
    · exact (((continuous_terminant_polarW _ ρ).continuousAt).sub
        (continuousAt_stokesApprox K ρ α fun s => continuousAt_stokesKappa hD α s)).norm
    · exact ((continuousAt_const.mul (continuous_stokesE ρ).continuousAt.norm).div_const _)
  · exact h ρ hρ θ hθπ hθ α hα

/-! ### Identification of the coefficients -/

theorem eq_zero_of_norm_le_div {x : ℂ} {B ρ₀ : ℝ} (h : ∀ ρ : ℝ, ρ₀ ≤ ρ → ‖x‖ ≤ B / ρ) :
    x = 0 := by
  by_contra hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set ρ := max (max ρ₀ 1) (2 * |B| / ‖x‖ + 1)
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρ0 : 0 < ρ := by linarith
  have hρB : 2 * |B| / ‖x‖ < ρ := by linarith [le_max_right (max ρ₀ 1) (2 * |B| / ‖x‖ + 1)]
  have h1 := h ρ ((le_max_left _ _).trans (le_max_left _ _))
  have h2 : B / ρ ≤ |B| / ρ := by gcongr; exact le_abs_self _
  have h3 : |B| / ρ < ‖x‖ / 2 := by
    rw [div_lt_iff₀ hρ0]
    rw [div_lt_iff₀ hx0] at hρB
    linarith
  linarith

/-- **Uniqueness of asymptotic coefficients**: `∑_{s<K} dₛ/ρˢ = O(ρ^{−K})` forces `dₛ = 0`. -/
theorem asymp_coeff_unique : ∀ (K : ℕ) (d : ℕ → ℂ) (C ρ₀ : ℝ),
    (∀ ρ : ℝ, ρ₀ ≤ ρ → ‖∑ s ∈ Finset.range K, d s / (ρ : ℂ) ^ s‖ ≤ C / ρ ^ K) →
      ∀ s < K, d s = 0 := by
  intro K
  induction K with
  | zero => intro d C ρ₀ _ s hs; omega
  | succ K ih =>
    intro d C ρ₀ h
    set ρ₁ := max ρ₀ 1
    set Dd := ∑ s ∈ Finset.range K, ‖d (s + 1)‖
    have hsplit : ∀ ρ : ℝ, 0 < ρ → ∑ s ∈ Finset.range (K + 1), d s / (ρ : ℂ) ^ s =
        d 0 + (∑ s ∈ Finset.range K, d (s + 1) / (ρ : ℂ) ^ s) / ρ := by
      intro ρ hρ
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      rw [Finset.sum_range_succ', Finset.sum_div, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [pow_succ]; field_simp
    have htail : ∀ ρ : ℝ, 1 ≤ ρ → ‖∑ s ∈ Finset.range K, d (s + 1) / (ρ : ℂ) ^ s‖ ≤ Dd :=
      fun ρ hρ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact div_le_self (norm_nonneg _) (one_le_pow₀ hρ))
    have hd0 : d 0 = 0 := by
      refine eq_zero_of_norm_le_div (B := |C| + Dd) (ρ₀ := ρ₁) fun ρ hρ => ?_
      have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
      have hρ0 : 0 < ρ := by linarith
      have h1 := h ρ ((le_max_left _ _).trans hρ)
      rw [hsplit ρ hρ0] at h1
      have h2 : ‖d 0‖ ≤ C / ρ ^ (K + 1) +
          ‖(∑ s ∈ Finset.range K, d (s + 1) / (ρ : ℂ) ^ s) / ρ‖ := by
        have := norm_sub_le (d 0 + (∑ s ∈ Finset.range K, d (s + 1) / (ρ : ℂ) ^ s) / ρ)
          ((∑ s ∈ Finset.range K, d (s + 1) / (ρ : ℂ) ^ s) / ρ)
        rw [add_sub_cancel_right] at this
        linarith
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h2
      have h3 : C / ρ ^ (K + 1) ≤ |C| / ρ := by
        calc C / ρ ^ (K + 1) ≤ |C| / ρ ^ (K + 1) := by gcongr; exact le_abs_self _
          _ ≤ |C| / ρ := by
              gcongr
              calc ρ = ρ ^ 1 := (pow_one ρ).symm
                _ ≤ ρ ^ (K + 1) := pow_le_pow_right₀ hρ1 (by omega)
      have h4 : ‖∑ s ∈ Finset.range K, d (s + 1) / (ρ : ℂ) ^ s‖ / ρ ≤ Dd / ρ := by
        gcongr; exact htail ρ hρ1
      calc ‖d 0‖ ≤ |C| / ρ + Dd / ρ := by linarith
        _ = (|C| + Dd) / ρ := by ring
    have hrest := ih (fun s => d (s + 1)) C ρ₁ fun ρ hρ => by
      have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
      have hρ0 : 0 < ρ := by linarith
      have h1 := h ρ ((le_max_left _ _).trans hρ)
      rw [hsplit ρ hρ0, hd0, zero_add, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, div_le_iff₀ hρ0] at h1
      calc ‖∑ s ∈ Finset.range K, d (s + 1) / (ρ : ℂ) ^ s‖ ≤ C / ρ ^ (K + 1) * ρ := h1
        _ = C / ρ ^ K := by rw [pow_succ]; field_simp
    intro s hs
    rcases s with _ | s
    · exact hd0
    · exact hrest s (by omega)

theorem stokesApprox_sub (K : ℕ) (ρ θ : ℝ) (α : ℂ) (h h' : ℕ → ℂ) :
    stokesApprox K ρ θ α h - stokesApprox K ρ θ α h' =
      cexp (-(π * I * ((ρ : ℂ) + α))) * stokesE ρ θ / (Real.sqrt (2 * π * ρ) : ℂ) *
        ∑ s ∈ Finset.range K, (h s - h' s) / (ρ : ℂ) ^ s := by
  simp only [stokesApprox, sub_div, Finset.sum_sub_distrib]
  linear_combination (-(cexp (-(π * I * ((ρ : ℂ) + α))) * stokesE ρ θ /
    (Real.sqrt (2 * π * ρ) : ℂ) * (∑ s ∈ Finset.range K, h s / (ρ : ℂ) ^ s -
      ∑ s ∈ Finset.range K, h' s / (ρ : ℂ) ^ s))) * I_sq

theorem stokesApprox_congr {K : ℕ} {ρ θ : ℝ} {α : ℂ} {h h' : ℕ → ℂ}
    (hh : ∀ s < K, h s = h' s) : stokesApprox K ρ θ α h = stokesApprox K ρ θ α h' := by
  unfold stokesApprox
  congr 3
  exact Finset.sum_congr rfl fun s hs => by rw [hh s (Finset.mem_range.mp hs)]

/-- Away from `θ = π` (but near it), any coefficients for which 2.11.15 holds are DLMF's
`h_{2s}` of 2.11.17: compare with `stokesRem_left` / `stokesRem_right`. -/
theorem stokes_coeff_eq {K : ℕ} {θ : ℝ} (hθπ : θ ≠ π) (hθ : |θ - π| < π / 2) (α : ℂ)
    {κ : ℕ → ℂ} {C ρ₀ : ℝ}
    (h : ∀ ρ : ℝ, ρ₀ ≤ ρ → ‖terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α κ‖ ≤
      C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K)) :
    ∀ s < K, κ s = hFormula θ α s := by
  obtain ⟨C', ρ₀', hρ₀', h'⟩ : ∃ C' ρ₀' : ℝ, 0 < ρ₀' ∧ ∀ ρ : ℝ, ρ₀' ≤ ρ →
      ‖terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (hFormula θ α)‖ ≤
        C' * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
    rcases lt_or_gt_of_ne hθπ with hlt | hgt
    · obtain ⟨C', ρ₀', hρ₀', h'⟩ := stokesRem_left K (δ := π - θ) (A := ‖α‖) (by linarith)
        (by linarith [(abs_lt.mp hθ).1]) (norm_nonneg α)
      refine ⟨C', ρ₀', hρ₀', fun ρ hρ => h' ρ hρ θ ?_ α le_rfl⟩
      rw [abs_of_pos (by linarith [(abs_lt.mp hθ).1, Real.pi_pos])]
      linarith
    · obtain ⟨C', ρ₀', hρ₀', h'⟩ := stokesRem_right K (δ := θ - π) (A := ‖α‖) (by linarith)
        (by linarith [(abs_lt.mp hθ).2]) (norm_nonneg α)
      refine ⟨C', ρ₀', hρ₀', fun ρ hρ => h' ρ hρ θ ?_ α le_rfl⟩
      rw [abs_of_neg (by linarith [(abs_lt.mp hθ).2, Real.pi_pos])]
      linarith
  have he : 0 < Real.exp (π * α.im) := Real.exp_pos _
  have hs2 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  intro s hs
  have hd := asymp_coeff_unique K (fun s => κ s - hFormula θ α s)
    ((|C| + |C'|) * Real.sqrt (2 * π) / Real.exp (π * α.im)) (max (max ρ₀ ρ₀') 1)
    (fun ρ hρ => ?_) s hs
  · exact sub_eq_zero.mp hd
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hρ)
  have hE : 0 < ‖stokesE ρ θ‖ := norm_pos_iff.mpr (stokesE_ne_zero ρ θ)
  have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hρK : 0 < ρ ^ K := pow_pos hρ0 K
  have h1 := h ρ ((le_max_left _ _).trans ((le_max_left _ _).trans hρ))
  have h2 := h' ρ ((le_max_right _ _).trans ((le_max_left _ _).trans hρ))
  have hdiff : ‖stokesApprox K ρ θ α κ - stokesApprox K ρ θ α (hFormula θ α)‖ ≤
      (|C| + |C'|) * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
    have := norm_sub_le (terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (hFormula θ α))
      (terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α κ)
    rw [show terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (hFormula θ α) -
      (terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α κ) =
      stokesApprox K ρ θ α κ - stokesApprox K ρ θ α (hFormula θ α) by ring] at this
    have hC : C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) ≤
        |C| * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by gcongr; exact le_abs_self _
    have hC' : C' * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) ≤
        |C'| * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by gcongr; exact le_abs_self _
    calc _ ≤ _ := this
      _ ≤ |C'| * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) +
          |C| * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by linarith
      _ = _ := by ring
  rw [stokesApprox_sub, norm_mul, norm_div, norm_mul, norm_cexp_neg_pi_I_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (by positivity) ρ] at hdiff
  set S := ‖∑ s ∈ Finset.range K, (κ s - hFormula θ α s) / (ρ : ℂ) ^ s‖
  show S ≤ _
  have key : Real.exp (π * α.im) * ‖stokesE ρ θ‖ * S * ρ ^ K ≤
      (|C| + |C'|) * ‖stokesE ρ θ‖ * Real.sqrt (2 * π) := by
    have := hdiff
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)] at this
    nlinarith [mul_pos hs2 hsρ]
  rw [div_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_pos he hE]

/-! ### 2.11.15–2.11.18 -/

/-- DLMF's coefficients `h_{2s}(θ, α)` (2.11.17): `hFormula` for `θ ≠ π`, and at the Stokes line
`θ = π`, where both terms of 2.11.17 are singular, the limit (`tendsto_hFormula_pi`). -/
noncomputable def stokesH (θ : ℝ) (α : ℂ) (s : ℕ) : ℂ :=
  if θ = π then limUnder (𝓝[≠] π) (fun t => hFormula t α s) else hFormula θ α s

theorem stokesH_of_ne {θ : ℝ} (hθ : θ ≠ π) (α : ℂ) (s : ℕ) :
    stokesH θ α s = hFormula θ α s := by
  simp [stokesH, hθ]

/-- Near `π`, `h_{2s}` agrees with the local coefficients `κₛ`. -/
theorem eventually_hFormula_eq_stokesKappa {R : ℝ} (hD : StokesDisc R) (α : ℂ) (s : ℕ) :
    ∀ᶠ t in 𝓝[≠] π, hFormula t α s = stokesKappa R t α s := by
  obtain ⟨r₂, C, ρ₀, hr₂, hr₂R, -, h⟩ := stokesNear (s + 1) ‖α‖ hD
  have hR1 := hD.le_one
  have h1 : ∀ᶠ t in 𝓝 π, |t - π| < r₂ := by
    have : ∀ᶠ t in 𝓝 π, t ∈ Ioo (π - r₂) (π + r₂) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    exact this.mono fun t ht => abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht htπ
  have hπ2 : |t - π| < π / 2 := ht.trans (by linarith [Real.pi_gt_three])
  exact (stokes_coeff_eq htπ hπ2 α (fun ρ hρ => h ρ hρ t ht.le α le_rfl) s (by omega)).symm

/-- The value of `h_{2s}` at the Stokes line: `h_{2s}(θ, α) → κₛ(π, α)` as `θ → π`. -/
theorem tendsto_hFormula_stokesKappa {R : ℝ} (hD : StokesDisc R) (α : ℂ) (s : ℕ) :
    Tendsto (fun t => hFormula t α s) (𝓝[≠] π) (𝓝 (stokesKappa R π α s)) :=
  ((continuousAt_stokesKappa hD α s).tendsto.mono_left nhdsWithin_le_nhds).congr'
    ((eventually_hFormula_eq_stokesKappa hD α s).mono fun _ h => h.symm)

theorem stokesH_pi {R : ℝ} (hD : StokesDisc R) (α : ℂ) (s : ℕ) :
    stokesH π α s = stokesKappa R π α s := by
  simp only [stokesH, ite_true]
  exact (tendsto_hFormula_stokesKappa hD α s).limUnder_eq

/-- **The removable singularity of 2.11.17 at `θ = π`**: `h_{2s}(θ, α) → h_{2s}(π, α)`. -/
theorem tendsto_hFormula_pi (α : ℂ) (s : ℕ) :
    Tendsto (fun t => hFormula t α s) (𝓝[≠] π) (𝓝 (stokesH π α s)) := by
  obtain ⟨R, hD⟩ := exists_stokesDisc
  rw [stokesH_pi hD]
  exact tendsto_hFormula_stokesKappa hD α s

/-- **DLMF 2.11.15**: with `z = ρe^{iθ}` and `q = n + p = ρ + α`,
`F_q(z) ∼ i e^{−πiq} (½ erfc(√(ρ/2) c(θ)) − i e^{iρ(π−θ)} e^{−ρ−z}/(2πρ)^{1/2} ∑ h_{2s}(θ, α)/ρˢ)`
as `ρ → ∞`, uniformly for `θ ∈ [−π + δ, 3π − δ]` and `|α| ≤ A`, with `c(θ) = stokesC θ` (2.11.16)
and `h_{2s} = stokesH` (2.11.17, its value at `θ = π` by continuity). DLMF's
`(−1)ⁿ e^{−pπi}` is `e^{−πiq}` for integer `n`. The error after `K` terms is
`O(|e^{iρ(π−θ)}e^{−ρ−z}| ρ^{−K−1/2})`, of the order of the first neglected term. -/
theorem dlmf_2_11_15 (K : ℕ) {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (hA : 0 ≤ A) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ θ : ℝ, -π + δ ≤ θ → θ ≤ 3 * π - δ →
      ∀ α : ℂ, ‖α‖ ≤ A →
        ‖terminant (ρ + α) (polarW ρ θ) - stokesApprox K ρ θ α (stokesH θ α)‖ ≤
          C * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by
  obtain ⟨R, hD⟩ := exists_stokesDisc
  have hR1 := hD.le_one
  obtain ⟨r₂, C₁, ρ₁, hr₂, hr₂R, hρ₁, hnear⟩ := stokesNear K A hD
  set δ' := min δ r₂
  have hδ'0 : 0 < δ' := lt_min hδ hr₂
  have hδ'2 : δ' ≤ π / 2 := (min_le_left _ _).trans hδ'
  obtain ⟨C₂, ρ₂, hρ₂, hleft⟩ := stokesRem_left K hδ'0 hδ'2 hA
  obtain ⟨C₃, ρ₃, hρ₃, hright⟩ := stokesRem_right K hδ'0 hδ'2 hA
  refine ⟨max (max C₁ C₂) C₃, max (max ρ₁ ρ₂) ρ₃, lt_max_of_lt_right hρ₃,
    fun ρ hρ θ hθ1 hθ2 α hα => ?_⟩
  have hρ1' : ρ₁ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρ2' : ρ₂ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have hρ3' : ρ₃ ≤ ρ := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le hρ₃ hρ3'
  have hX : 0 ≤ ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := by positivity
  have hmono : ∀ C', C' ≤ max (max C₁ C₂) C₃ → C' * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) ≤
      max (max C₁ C₂) C₃ * ‖stokesE ρ θ‖ / (Real.sqrt ρ * ρ ^ K) := fun C' hC' => by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hC' hX
  by_cases hθn : |θ - π| ≤ r₂
  · -- near the Stokes line
    have hcoef : ∀ s < K, stokesKappa R θ α s = stokesH θ α s := by
      intro s hs
      by_cases hθπ : θ = π
      · subst hθπ; exact (stokesH_pi hD α s).symm
      · rw [stokesH_of_ne hθπ]
        exact stokes_coeff_eq hθπ (lt_of_le_of_lt hθn (by linarith [Real.pi_gt_three])) α
          (fun ρ' hρ' => hnear ρ' hρ' θ hθn α hα) s hs
    rw [← stokesApprox_congr hcoef]
    exact (hnear ρ hρ1' θ hθn α hα).trans
      (hmono C₁ ((le_max_left _ _).trans (le_max_left _ _)))
  · push Not at hθn
    rcases lt_or_gt_of_ne (show θ ≠ π by rintro rfl; simp at hθn; linarith) with hlt | hgt
    · have hθπ : θ ≠ π := hlt.ne
      rw [show stokesH θ α = hFormula θ α from funext fun s => stokesH_of_ne hθπ α s]
      refine (hleft ρ hρ2' θ ?_ α hα).trans
        (hmono C₂ ((le_max_right _ _).trans (le_max_left _ _)))
      rw [abs_sub_comm, abs_of_pos (by linarith)] at hθn
      rw [abs_le]; constructor
      · linarith [min_le_left δ r₂]
      · linarith [min_le_right δ r₂]
    · have hθπ : θ ≠ π := hgt.ne'
      rw [show stokesH θ α = hFormula θ α from funext fun s => stokesH_of_ne hθπ α s]
      refine (hright ρ hρ3' θ ?_ α hα).trans (hmono C₃ (le_max_right _ _))
      rw [abs_of_pos (by linarith)] at hθn
      rw [abs_le]; constructor
      · linarith [min_le_right δ r₂]
      · linarith [min_le_left δ r₂]

/-- **DLMF 2.11.17** (for `θ ≠ π`; at `θ = π` see `tendsto_hFormula_pi`):
`h_{2s}(θ, α) = e^{iα(π−θ)}/(1 + e^{−iθ}) a_{2s}(θ, α) + (−1)^{s−1} i (2s − 1)!!/c(θ)^{2s+1}`. -/
theorem dlmf_2_11_17 {θ : ℝ} (hθ : θ ≠ π) (α : ℂ) (s : ℕ) :
    stokesH θ α s = cexp (I * α * (π - θ)) / (1 + cexp (-(θ * I))) * terminantA θ α s -
      (-1) ^ s * I * ((2 * s - 1).doubleFactorial : ℂ) / stokesC θ ^ (2 * s + 1) := by
  rw [stokesH_of_ne hθ, hFormula]

/-- **DLMF 2.11.18**: `h_0(θ, α) = e^{iα(π−θ)}/(1 + e^{−iθ}) − i/c(θ)` (`θ ≠ π`). -/
theorem dlmf_2_11_18 {θ : ℝ} (hθ : θ ≠ π) (α : ℂ) :
    stokesH θ α 0 = cexp (I * α * (π - θ)) / (1 + cexp (-(θ * I))) - I / stokesC θ := by
  rw [dlmf_2_11_17 hθ, (terminantA_zero_one θ α).1]
  simp only [pow_zero, one_mul, mul_one, Nat.mul_zero, Nat.zero_sub, zero_add, pow_one]
  rw [show Nat.doubleFactorial 0 = 1 from rfl, Nat.cast_one, mul_one]

/-! ### The conjugate sector `−3π + δ ≤ ph z ≤ π − δ` -/

theorem terminant_conj (q w : ℂ) : conj (terminant (conj q) (conj w)) = terminant q w := by
  unfold terminant
  rw [map_mul, map_div₀, Complex.Gamma_conj, Complex.conj_conj, eiP_conj, Complex.conj_conj,
    map_mul, map_ofNat, Complex.conj_ofReal]

theorem polarW_neg (ρ θ : ℝ) : polarW ρ (-θ) = conj (polarW ρ θ) := by
  simp [polarW, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]

/-- **The conjugate result** (DLMF §2.11(iv), after 2.11.18): for
`−3π + δ ≤ θ ≤ π − δ`, `F_q(ρe^{iθ})` is the complex conjugate of the right-hand side of 2.11.15
at `−θ` with `ᾱ` in place of `α`, uniformly for `|α| ≤ A`. -/
theorem dlmf_2_11_15_conj (K : ℕ) {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (hA : 0 ≤ A) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ θ : ℝ, -3 * π + δ ≤ θ → θ ≤ π - δ →
      ∀ α : ℂ, ‖α‖ ≤ A →
        ‖terminant (ρ + α) (polarW ρ θ) -
            conj (stokesApprox K ρ (-θ) (conj α) (stokesH (-θ) (conj α)))‖ ≤
          C * ‖stokesE ρ (-θ)‖ / (Real.sqrt ρ * ρ ^ K) := by
  obtain ⟨C, ρ₀, hρ₀, h⟩ := dlmf_2_11_15 K hδ hδ' hA
  refine ⟨C, ρ₀, hρ₀, fun ρ hρ θ hθ1 hθ2 α hα => ?_⟩
  have hb := h ρ hρ (-θ) (by linarith) (by linarith) (conj α) (by rwa [Complex.norm_conj])
  have hF : terminant (ρ + α) (polarW ρ θ) =
      conj (terminant (ρ + conj α) (polarW ρ (-θ))) := by
    rw [polarW_neg, ← terminant_conj ((ρ : ℂ) + α) (polarW ρ θ), map_add, Complex.conj_ofReal]
  rw [hF, ← map_sub, Complex.norm_conj]
  exact hb

end Azurite.DLMF
