/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# An a-priori estimate for oscillatory Liouville–Green remainders

For Debye's expansions in the oscillatory region (DLMF 10.19.6–10.19.7) the remainder `R` of a
Liouville–Green expansion `e^{iνξ}(∑ A_s/(iν)^s + R)` satisfies `R_ξξ + 2iνR_ξ = q`, and both `R`
and `R_ξ` tend to `0` at one end of the interval (here `t → 0⁺` in a parameter `t`, with
`ξ = φ(t)`). Then `R_ξ(x) e^{2iνξ(x)} = ∫_0^x q e^{2iνξ}` and
`R + R_ξ/(2iν) = ∫_0^x q/(2iν)`, so `|R_ξ| ≤ ∫|q|` and `|R| ≤ ∫|q|/ν` (`osc_volterra`). With
`q = kR + F` and `∫|k| ≤ ν/2` this gives `|R| ≤ 2∫|F|/ν`, `|R_ξ| ≤ 2∫|F|` (`osc_bound`).

All integrals are in the parameter `t` (the Jacobian `φ′` is absorbed into `q`), so they are over
the finite interval `(0, x]`.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral

namespace Azurite.DLMF

/-- `∫_ε^x f → ∫_0^x f` as `ε → 0⁺`. -/
theorem tendsto_integral_left_zero {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hf : IntegrableOn f (Ioc 0 x)) :
    Tendsto (fun ε => ∫ t in ε..x, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..x, f t)) := by
  have hI : IntegrableOn f (uIcc 0 x) := by
    rw [uIcc_of_le hx.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hf
  have hc := (continuousOn_primitive_interval_left hI) 0 left_mem_uIcc
  refine hc.tendsto.mono_left (nhdsWithin_le_of_mem ?_)
  rw [uIcc_of_le hx.le]
  exact mem_nhdsWithin.2 ⟨Iio x, isOpen_Iio, hx, fun t ⟨h1, h2⟩ => ⟨le_of_lt h2, le_of_lt h1⟩⟩

/-- A function with derivative `f′` on `(0, x]` and limit `0` at `0⁺` is `∫_0^x f′`. -/
theorem eq_integral_of_tendsto_zero {f f' : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hd : ∀ t ∈ Ioc 0 x, HasDerivAt f (f' t) t) (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hi : IntegrableOn f' (Ioc 0 x)) : f x = ∫ t in (0 : ℝ)..x, f' t := by
  have heq : (fun ε => ∫ t in ε..x, f' t) =ᶠ[𝓝[>] 0] fun ε => f x - f ε := by
    filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
    refine integral_eq_sub_of_hasDerivAt (fun t ht => hd t ?_) ?_
    · rw [uIcc_of_le hε.2.le] at ht; exact ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le).2
        (hi.mono_set (Ioc_subset_Ioc_left hε.1.le))
  have h1 : Tendsto (fun ε => f x - f ε) (𝓝[>] 0) (𝓝 (f x - 0)) := tendsto_const_nhds.sub h0
  have := tendsto_nhds_unique ((tendsto_integral_left_zero hx hi).congr' heq) h1
  rw [this, sub_zero]

/-- **The a-priori estimate.** If `R′ = Pφ′` and `P′ = −2iνPφ′ + q` on `(0, x]` and `R, P → 0` at
`0⁺`, then `|P(x)| ≤ ∫_0^x |q|` and `|R(x)| ≤ ∫_0^x |q| / ν`. -/
theorem osc_volterra {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) {R P q : ℝ → ℂ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Ioc 0 x, HasDerivAt φ (φ' t) t)
    (hR : ∀ t ∈ Ioc 0 x, HasDerivAt R (P t * φ' t) t)
    (hP : ∀ t ∈ Ioc 0 x, HasDerivAt P (-(2 * I * ν) * P t * φ' t + q t) t)
    (hR0 : Tendsto R (𝓝[>] 0) (𝓝 0)) (hP0 : Tendsto P (𝓝[>] 0) (𝓝 0))
    (hq : IntegrableOn q (Ioc 0 x)) :
    ‖P x‖ ≤ ∫ t in Ioc 0 x, ‖q t‖ ∧ ‖R x‖ ≤ (∫ t in Ioc 0 x, ‖q t‖) / ν := by
  set E : ℝ → ℂ := fun t => cexp (((2 * ν * φ t : ℝ) : ℂ) * I)
  have hEn : ∀ t, ‖E t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hE : ∀ t ∈ Ioc 0 x, HasDerivAt E (E t * (((2 * ν * φ' t : ℝ) : ℂ) * I)) t := fun t ht =>
    ((((hφ t ht).const_mul (2 * ν)).ofReal_comp).mul_const I).cexp
  have hEc : ContinuousOn E (Ioc 0 x) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hqE : IntegrableOn (fun t => q t * E t) (Ioc 0 x) :=
    hq.mul_bdd (hEc.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t _ => (hEn t).le))
  -- `P E = ∫ q E`
  have hG : P x * E x = ∫ t in (0 : ℝ)..x, q t * E t := by
    refine eq_integral_of_tendsto_zero (f := fun t => P t * E t) hx (fun t ht => ?_) ?_ hqE
    · convert (hP t ht).mul (hE t ht) using 1
      push_cast; ring
    · have : Tendsto (fun t => ‖P t * E t‖) (𝓝[>] 0) (𝓝 0) := by
        simpa [norm_mul, hEn] using hP0.norm
      exact tendsto_zero_iff_norm_tendsto_zero.2 this
  have hPx : ‖P x‖ ≤ ∫ t in Ioc 0 x, ‖q t‖ := by
    have h := norm_integral_le_integral_norm (μ := volume) (f := fun t => q t * E t) hx.le
    rw [← hG, norm_mul, hEn, mul_one, integral_of_le hx.le] at h
    simpa [norm_mul, hEn] using h
  refine ⟨hPx, ?_⟩
  -- `R + P/(2iν) = ∫ q/(2iν)`
  have hc : (2 * I * (ν : ℂ)) ≠ 0 := by
    simp [hν.ne']
  have hK : R x + P x / (2 * I * ν) = ∫ t in (0 : ℝ)..x, q t / (2 * I * ν) := by
    refine eq_integral_of_tendsto_zero (f := fun t => R t + P t / (2 * I * ν)) hx
      (fun t ht => ?_) ?_ (hq.div_const _)
    · convert (hR t ht).add ((hP t ht).div_const (2 * I * ν)) using 1
      have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
      field_simp; ring
    · simpa using hR0.add (hP0.div_const (2 * I * ν))
  have hn : ‖(2 * I * (ν : ℂ))‖ = 2 * ν := by
    simp [abs_of_pos hν]
  have hR' : R x = (∫ t in (0 : ℝ)..x, q t) / (2 * I * ν) - P x / (2 * I * ν) := by
    rw [intervalIntegral.integral_div] at hK
    linear_combination hK
  have hint : ‖∫ t in (0 : ℝ)..x, q t‖ ≤ ∫ t in Ioc 0 x, ‖q t‖ := by
    exact (norm_integral_le_integral_norm (μ := volume) (f := q) hx.le).trans_eq
      (integral_of_le hx.le)
  calc ‖R x‖ ≤ ‖(∫ t in (0 : ℝ)..x, q t) / (2 * I * ν)‖ + ‖P x / (2 * I * ν)‖ := by
        rw [hR']; exact norm_sub_le _ _
    _ = (‖∫ t in (0 : ℝ)..x, q t‖ + ‖P x‖) / (2 * ν) := by
        rw [norm_div, norm_div, hn]; ring
    _ ≤ ((∫ t in Ioc 0 x, ‖q t‖) + ∫ t in Ioc 0 x, ‖q t‖) / (2 * ν) := by gcongr
    _ = (∫ t in Ioc 0 x, ‖q t‖) / ν := by field_simp; ring

/-- A function continuous on `(0, x₀]` with limit `0` at `0⁺` is bounded there. -/
theorem exists_bound_of_tendsto_nhdsGT {R : ℝ → ℂ} {x₀ : ℝ}
    (hc : ContinuousOn R (Ioc 0 x₀)) (h0 : Tendsto R (𝓝[>] 0) (𝓝 0)) :
    ∃ B, ∀ t ∈ Ioc 0 x₀, ‖R t‖ ≤ B := by
  rcases le_or_gt x₀ 0 with hx₀ | hx₀
  · exact ⟨0, fun t ht => absurd (lt_of_lt_of_le ht.1 ht.2) (not_lt.2 hx₀)⟩
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖R t‖ ≤ 1 :=
    h0.norm.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hδ0 : (0 : ℝ) < δ := hδ
  set a := min (δ / 2) x₀
  have ha : 0 < a := lt_min (half_pos hδ0) hx₀
  obtain ⟨B', hB'⟩ := (isCompact_Icc (a := a) (b := x₀)).exists_bound_of_continuousOn
    (hc.mono fun t ht => ⟨lt_of_lt_of_le ha ht.1, ht.2⟩)
  refine ⟨max 1 B', fun t ht => ?_⟩
  by_cases hta : a ≤ t
  · exact (hB' t ⟨hta, ht.2⟩).trans (le_max_right _ _)
  · push Not at hta
    have : t ∈ Ioo 0 δ :=
      ⟨ht.1, lt_of_lt_of_le hta ((min_le_left _ _).trans (half_le_self hδ0.le))⟩
    exact (hsub this).trans (le_max_left _ _)

/-- **The bound with a potential.** If `q = kR + F` with `∫_0^{x₀} |k| ≤ ν/2`, then
`|R(x₀)| ≤ 2∫|F|/ν` and `|P(x₀)| ≤ 2∫|F|`. -/
theorem osc_bound {ν x₀ : ℝ} (hν : 0 < ν) (hx₀ : 0 < x₀) {R P F : ℝ → ℂ} {k φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Ioc 0 x₀, HasDerivAt φ (φ' t) t)
    (hR : ∀ t ∈ Ioc 0 x₀, HasDerivAt R (P t * φ' t) t)
    (hP : ∀ t ∈ Ioc 0 x₀, HasDerivAt P (-(2 * I * ν) * P t * φ' t + (k t * R t + F t)) t)
    (hR0 : Tendsto R (𝓝[>] 0) (𝓝 0)) (hP0 : Tendsto P (𝓝[>] 0) (𝓝 0))
    (hk : Continuous k) (hF : IntegrableOn F (Ioc 0 x₀))
    (hK : ∫ t in Ioc 0 x₀, |k t| ≤ ν / 2) :
    ‖R x₀‖ ≤ 2 * (∫ t in Ioc 0 x₀, ‖F t‖) / ν ∧ ‖P x₀‖ ≤ 2 * ∫ t in Ioc 0 x₀, ‖F t‖ := by
  have hRc : ContinuousOn R (Ioc 0 x₀) := fun t ht => (hR t ht).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := exists_bound_of_tendsto_nhdsGT hRc hR0
  set 𝔉 := ∫ t in Ioc 0 x₀, ‖F t‖
  set K := ∫ t in Ioc 0 x₀, |k t|
  have hki : IntegrableOn (fun t => (k t : ℂ)) (Ioc 0 x₀) :=
    ((Complex.continuous_ofReal.comp hk).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hkr : IntegrableOn k (Ioc 0 x₀) := hk.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hq1 : IntegrableOn (fun t => (k t : ℂ) * R t) (Ioc 0 x₀) :=
    hki.mul_bdd (hRc.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hB))
  have hq : IntegrableOn (fun t => (k t : ℂ) * R t + F t) (Ioc 0 x₀) := hq1.add hF
  -- the supremum of `|R|`
  have hbdd : BddAbove ((fun t => ‖R t‖) '' Ioc 0 x₀) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
  set M := sSup ((fun t => ‖R t‖) '' Ioc 0 x₀)
  have hle : ∀ t ∈ Ioc 0 x₀, ‖R t‖ ≤ M := fun t ht => le_csSup hbdd (mem_image_of_mem _ ht)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hle x₀ ⟨hx₀, le_rfl⟩)
  have hQ : ∫ t in Ioc 0 x₀, ‖(k t : ℂ) * R t + F t‖ ≤ K * M + 𝔉 := by
    calc ∫ t in Ioc 0 x₀, ‖(k t : ℂ) * R t + F t‖
        ≤ ∫ t in Ioc 0 x₀, (|k t| * M + ‖F t‖) := by
          refine setIntegral_mono_on hq.norm ((hkr.abs.mul_const M).add hF.norm)
            measurableSet_Ioc fun t ht => ?_
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact hle t ht
      _ = K * M + 𝔉 := by
          rw [integral_add (hkr.abs.mul_const M) hF.norm, MeasureTheory.integral_mul_const]
  have hQx : ∀ x ∈ Ioc 0 x₀, ∫ t in Ioc 0 x, ‖(k t : ℂ) * R t + F t‖ ≤ K * M + 𝔉 := fun x hx =>
    (setIntegral_mono_set hq.norm (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))).trans hQ
  have hV : ∀ x ∈ Ioc 0 x₀, ‖P x‖ ≤ K * M + 𝔉 ∧ ‖R x‖ ≤ (K * M + 𝔉) / ν := fun x hx => by
    have hsub : Ioc 0 x ⊆ Ioc 0 x₀ := Ioc_subset_Ioc_right hx.2
    have h := osc_volterra hν hx.1 (fun t ht => hφ t (hsub ht)) (fun t ht => hR t (hsub ht))
      (fun t ht => hP t (hsub ht)) hR0 hP0 (hq.mono_set hsub)
    exact ⟨h.1.trans (hQx x hx), h.2.trans (by gcongr; exact hQx x hx)⟩
  have hM : M ≤ (K * M + 𝔉) / ν :=
    csSup_le ⟨_, mem_image_of_mem _ (show x₀ ∈ Ioc 0 x₀ from ⟨hx₀, le_rfl⟩)⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact (hV t ht).2)
  have hKM : K * M ≤ ν / 2 * M := mul_le_mul_of_nonneg_right hK hM0
  have hM2 : M ≤ 2 * 𝔉 / ν := by
    rw [le_div_iff₀ hν] at hM ⊢
    linarith
  refine ⟨(hle x₀ ⟨hx₀, le_rfl⟩).trans hM2, (hV x₀ ⟨hx₀, le_rfl⟩).1.trans ?_⟩
  have : ν / 2 * M ≤ 𝔉 := by
    rw [le_div_iff₀ hν] at hM2; linarith
  linarith

end Azurite.DLMF
