/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8SepVolterra
public import Azurite.Texts.DLMF.Chapter2.Section8AiryEnv

@[expose] public section

/-!
# DLMF 2.8.15–2.8.16 and 2.8.22–2.8.23: Airy-type expansions with error bounds

For `d²W/dξ² = (u²ξ + ψ(ξ))W` (2.8.14) on an open interval `I` and the coefficients of
2.8.17–2.8.18 (`CaseIIData`), with `𝒱(|ξ|^{1/2}B₀) = ½∫_I |ψ(v)| |v|^{−1/2} dv` and
`𝒱(|ξ|^{1/2}B_{n−1}) = ½∫_I |ψA_{n−1} − A″_{n−1}| |v|^{−1/2} dv` finite, there are solutions

`W_{n,1} = Ai(u^{2/3}ξ) ∑_{s<n} A_s/u^{2s} + Ai′(u^{2/3}ξ) ∑_{s<n−1} B_s/u^{2s+4/3} + ε₁`,
`|ε₁| ≤ C u^{1−2n} env Ai(u^{2/3}ξ)`, `|∂ε₁/∂ξ| ≤ C u^{2/3+1−2n} env Ai′(u^{2/3}ξ)`

(`CaseIIData.dlmf_2_8_22`), and the same with `Bi`, `env Bi` (`CaseIIData.dlmf_2_8_23`), uniformly
in `ξ ∈ I` and `u ≥ 1`. Olver's proof (1997b, Ch. 11): the truncated expansion leaves the residual
`u^{2−2n}(A″_{n−1} − ψA_{n−1}) Ai(u^{2/3}ξ)` (`CaseIIData.dlmf_2_8_15_formal`), and the error solves
the Volterra equation with the Airy kernel
`K(ξ, v) = (π/u^{2/3})(Ai(u^{2/3}ξ)Bi(u^{2/3}v) − Bi(u^{2/3}ξ)Ai(u^{2/3}v))`, integrated from `α₂`
for `Ai` (`sepVolterra_upper`) and from `α₁` for `Bi` (`SepVolterra.exists_solution`). The bound
`|K| ≤ (2π/u^{2/3}) env Ai(u^{2/3}ξ) env Bi(u^{2/3}v)` (`ξ ≤ v`) comes from the monotone ratio
`env Bi/env Ai` (`eBi_mul_eAi_le`), and `env Ai · env Bi ≤ λ|x|^{−1/2}` (`exists_eAi_mul_eBi_le`)
turns the weights into `|v|^{−1/2}`, i.e. the variations above.

`env Ai′`, `env Bi′` (`envAiD`, `envBiD`) are the derivative envelopes
`|Ai′| + |Bi′| env Ai/env Bi` and `|Bi′| + |Ai′| env Bi/env Ai` (Olver's `N/E` and `NE`; DLMF only
says the expansions are differentiable). 2.8.15–2.8.16 (`dlmf_2_8_15`, `dlmf_2_8_16`): the error
splits as `Ai(u^{2/3}ξ)O(u^{1−2n}) + Ai′(u^{2/3}ξ)O(u^{1−2n})` (`exists_decomp_Ai`).
-/

open Filter Topology Set MeasureTheory
open scoped Real ContDiff

namespace Azurite.DLMF

variable {I : Set ℝ}

/-- The derivative envelope `env Ai′ = |Ai′| + |Bi′| env Ai / env Bi`. -/
noncomputable def envAiD (x : ℝ) : ℝ := |Airy.AiD x| + |Airy.BiD x| * (eAi x / eBi x)

/-- The derivative envelope `env Bi′ = |Bi′| + |Ai′| env Bi / env Ai`. -/
noncomputable def envBiD (x : ℝ) : ℝ := |Airy.BiD x| + |Airy.AiD x| * (eBi x / eAi x)

theorem envAiD_nonneg (x : ℝ) : 0 ≤ envAiD x := by
  unfold envAiD; have := eAi_pos x; have := eBi_pos x; positivity

theorem envBiD_nonneg (x : ℝ) : 0 ≤ envBiD x := by
  unfold envBiD; have := eAi_pos x; have := eBi_pos x; positivity

theorem ae_ne_zero_real : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0 := by
  have h : ({0}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [h] with v hv using hv

/-- A weighted integrability transfer: `|G| ≤ c |F| |v|^{−1/2}` off `0`. -/
theorem weighted_int {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ I) {G F : ℝ → ℝ}
    (hG : ContinuousOn G I) (hF : IntegrableOn (fun v => |F v| / Real.sqrt |v|) I) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ v ∈ I, v ≠ 0 → |G v| ≤ c * (|F v| / Real.sqrt |v|)) :
    IntegrableOn G S ∧ ∫ v in S, |G v| ≤ c * ∫ v in I, |F v| / Real.sqrt |v| := by
  have hae : ∀ᵐ v ∂(volume.restrict S), |G v| ≤ c * (|F v| / Real.sqrt |v|) := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae ae_ne_zero_real] with v hv hv0
      using hb v (hSI hv) hv0
  have hint : IntegrableOn G S :=
    Integrable.mono' ((hF.mono_set hSI).const_mul c) ((hG.mono hSI).aestronglyMeasurable hS)
      (by simpa only [Real.norm_eq_abs] using hae)
  refine ⟨hint, ?_⟩
  calc ∫ v in S, |G v| ≤ ∫ v in S, c * (|F v| / Real.sqrt |v|) :=
        integral_mono_ae hint.abs ((hF.mono_set hSI).const_mul c) hae
    _ = c * ∫ v in S, |F v| / Real.sqrt |v| := integral_const_mul _ _
    _ ≤ c * ∫ v in I, |F v| / Real.sqrt |v| :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hF
          (ae_of_all _ fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
          hSI.eventuallySubset) hc

/-- `weighted_int` with the integral of the bound over `S` itself. -/
theorem weighted_int_S {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ I) {G F : ℝ → ℝ}
    (hG : ContinuousOn G I) (hF : IntegrableOn (fun v => |F v| / Real.sqrt |v|) I) {c : ℝ}
    (hb : ∀ v ∈ I, v ≠ 0 → |G v| ≤ c * (|F v| / Real.sqrt |v|)) :
    ∫ v in S, |G v| ≤ c * ∫ v in S, |F v| / Real.sqrt |v| := by
  have hae : ∀ᵐ v ∂(volume.restrict S), |G v| ≤ c * (|F v| / Real.sqrt |v|) := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae ae_ne_zero_real] with v hv hv0
      using hb v (hSI hv) hv0
  have hint : IntegrableOn G S :=
    Integrable.mono' ((hF.mono_set hSI).const_mul c) ((hG.mono hSI).aestronglyMeasurable hS)
      (by simpa only [Real.norm_eq_abs] using hae)
  calc ∫ v in S, |G v| ≤ ∫ v in S, c * (|F v| / Real.sqrt |v|) :=
        integral_mono_ae hint.abs ((hF.mono_set hSI).const_mul c) hae
    _ = c * ∫ v in S, |F v| / Real.sqrt |v| := integral_const_mul _ _

/-- `env Ai(kv) env Bi(kv) ≤ λ/(√k |v|^{1/2})`. -/
theorem eAi_mul_eBi_le_scaled {L : ℝ} (hL : ∀ x, eAi x * eBi x * Real.sqrt |x| ≤ L) {k : ℝ}
    (hk : 0 < k) {v : ℝ} (hv : v ≠ 0) :
    eAi (k * v) * eBi (k * v) ≤ L / (Real.sqrt k * Real.sqrt |v|) := by
  have h := hL (k * v)
  rw [abs_mul, abs_of_pos hk, Real.sqrt_mul hk.le] at h
  have hp : 0 < Real.sqrt k * Real.sqrt |v| :=
    mul_pos (Real.sqrt_pos.2 hk) (Real.sqrt_pos.2 (abs_pos.2 hv))
  rw [le_div_iff₀ hp]
  exact h

theorem rpow_two_thirds_mul_sqrt {u : ℝ} (hu : 0 < u) :
    u ^ (2 / 3 : ℝ) * Real.sqrt (u ^ (2 / 3 : ℝ)) = u := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
  norm_num

/-- `(k√k)² = k³`. -/
theorem cube_of_mul_sqrt {k u : ℝ} (hk : 0 < k) (hku : k * Real.sqrt k = u) : k ^ 3 = u ^ 2 := by
  rw [← hku, mul_pow, Real.sq_sqrt hk.le]; ring

/-- The Airy functions at `kξ` solve `f″ = u²ξ f` when `k³ = u²`. -/
theorem airy_scaled_ode {k u : ℝ} (hk3 : k ^ 3 = u ^ 2) {F F' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt F (F' t) t) (h2 : ∀ t, HasDerivAt F' (t * F t) t) (hk : k ≠ 0)
    (x : ℝ) :
    HasDerivAt (fun ξ => π / k * F (k * ξ)) (π * F' (k * x)) x ∧
      HasDerivAt (fun ξ => π * F' (k * ξ)) (u ^ 2 * x * (π / k * F (k * x))) x := by
  have hl : HasDerivAt (fun ξ : ℝ => k * ξ) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  constructor
  · refine (((h1 (k * x)).comp x hl).const_mul (π / k)).congr_deriv ?_
    field_simp
  · refine (((h2 (k * x)).comp x hl).const_mul π).congr_deriv ?_
    rw [← hk3]; field_simp

/-- **The error term for `Ai`** (integrating from the upper end): a solution of
`ε″ = (u²ξ + ψ)ε + R Ai(kξ)` with `|ε| ≤ (2πλ/u) 𝒱_R e^{2πλ𝒱₀/u} env Ai(kξ)` and
`|ε′| ≤ (πλk/u) 𝒱_R e^{2πλ𝒱₀/u} env Ai′(kξ)`, `k = u^{2/3}`. -/
theorem caseII_volterra_Ai (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    {ψ R : ℝ → ℝ} (hψ : ContinuousOn ψ I) (hR : ContinuousOn R I)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I)
    (hVR : IntegrableOn (fun v => |R v| / Real.sqrt |v|) I) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ x, eAi x * eBi x * Real.sqrt |x| ≤ L) {u k : ℝ} (hk : 0 < k)
    (hku : k * Real.sqrt k = u) :
    ∃ ε ε' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt ε (ε' x) x ∧
      HasDerivAt ε' ((u ^ 2 * x + ψ x) * ε x + R x * Airy.Ai (k * x)) x ∧
      |ε x| ≤ 2 * π * L * (∫ v in I, |R v| / Real.sqrt |v|) / u *
          Real.exp (2 * π * L * (∫ v in I, |ψ v| / Real.sqrt |v|) / u) * eAi (k * x) ∧
      |ε' x| ≤ π * L * (∫ v in I, |R v| / Real.sqrt |v|) * k / u *
          Real.exp (2 * π * L * (∫ v in I, |ψ v| / Real.sqrt |v|) / u) * envAiD (k * x) := by
  have hu : 0 < u := by rw [← hku]; exact mul_pos hk (Real.sqrt_pos.2 hk)
  have hk3 := cube_of_mul_sqrt hk hku
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have cA : Continuous fun ξ => Airy.Ai (k * ξ) := continuous_airyAi.comp (continuous_const.mul continuous_id)
  have cB : Continuous fun ξ => Airy.Bi (k * ξ) := continuous_airyBi.comp (continuous_const.mul continuous_id)
  have ceA : Continuous fun ξ => eAi (k * ξ) := continuous_eAi.comp (continuous_const.mul continuous_id)
  have ceB : Continuous fun ξ => eBi (k * ξ) := continuous_eBi.comp (continuous_const.mul continuous_id)
  set V₀ := ∫ v in I, |ψ v| / Real.sqrt |v|
  set VR := ∫ v in I, |R v| / Real.sqrt |v|
  have hwp : ∀ v, 0 ≤ 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v| := fun v =>
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (eAi_pos _).le) (eBi_pos _).le)
      (abs_nonneg _)
  -- the weights
  have hwb : ∀ v ∈ I, v ≠ 0 → |(2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v|)| ≤
      2 * π * L / u * (|ψ v| / Real.sqrt |v|) := by
    intro v _ hv
    have h := eAi_mul_eBi_le_scaled hL hk hv
    rw [abs_of_nonneg (hwp v)]
    calc 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v|
        = 2 * π / k * (eAi (k * v) * eBi (k * v)) * |ψ v| := by ring
      _ ≤ 2 * π / k * (L / (Real.sqrt k * Real.sqrt |v|)) * |ψ v| := by gcongr
      _ = 2 * π * L / (k * Real.sqrt k) * (|ψ v| / Real.sqrt |v|) := by ring
      _ = _ := by rw [hku]
  have hrb : ∀ v ∈ I, v ≠ 0 → |(eBi (k * v) * |R v * Airy.Ai (k * v)|)| ≤
      L / Real.sqrt k * (|R v| / Real.sqrt |v|) := by
    intro v _ hv
    have h := eAi_mul_eBi_le_scaled hL hk hv
    have hA := abs_Ai_le_eAi (k * v)
    have hB := (eBi_pos (k * v)).le
    rw [abs_of_nonneg (mul_nonneg hB (abs_nonneg _)), abs_mul]
    calc eBi (k * v) * (|R v| * |Airy.Ai (k * v)|) ≤ eBi (k * v) * (|R v| * eAi (k * v)) := by
          gcongr
      _ = eAi (k * v) * eBi (k * v) * |R v| := by ring
      _ ≤ L / (Real.sqrt k * Real.sqrt |v|) * |R v| := by gcongr
      _ = _ := by ring
  have hwc : ContinuousOn (fun v => 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v|) I :=
    ((continuous_const.mul ceA).mul ceB).continuousOn.mul hψ.abs
  have hrc : ContinuousOn (fun v => eBi (k * v) * |R v * Airy.Ai (k * v)|) I :=
    ceB.continuousOn.mul (hR.mul cA.continuousOn).abs
  have hmS : ∀ x, MeasurableSet (I ∩ Ici x) := fun x => hI.measurableSet.inter measurableSet_Ici
  obtain ⟨ε, ε', he⟩ := sepVolterra_upper (I := I)
    (f₁ := fun ξ => π / k * Airy.Ai (k * ξ)) (f₂ := fun ξ => π / k * Airy.Bi (k * ξ))
    (g₁ := fun v => Airy.Bi (k * v)) (g₂ := fun v => Airy.Ai (k * v))
    (P := fun ξ => 2 * π / k * eAi (k * ξ)) (Q := fun v => eBi (k * v)) (q := ψ)
    (r := fun v => R v * Airy.Ai (k * v))
    (f₁' := fun ξ => π * Airy.AiD (k * ξ)) (f₂' := fun ξ => π * Airy.BiD (k * ξ))
    (p := fun ξ => u ^ 2 * ξ) (P' := fun ξ => π * envAiD (k * ξ))
    hI hIc hne (continuous_const.mul cA).continuousOn (continuous_const.mul cB).continuousOn
    cB.continuousOn cA.continuousOn (continuous_const.mul ceA).continuousOn ceB.continuousOn hψ
    (hR.mul cA.continuousOn)
    (fun x _ => by have := eAi_pos (k * x); positivity) (fun x _ => (eBi_pos _).le)
    (fun x _ v _ hxv => by
      have hkv : k * x ≤ k * v := mul_le_mul_of_nonneg_left hxv hk.le
      have hm := eBi_mul_eAi_le hkv
      simp only [sepK]
      rw [show π / k * Airy.Ai (k * x) * Airy.Bi (k * v) - π / k * Airy.Bi (k * x) * Airy.Ai (k * v)
        = π / k * (Airy.Ai (k * x) * Airy.Bi (k * v) - Airy.Bi (k * x) * Airy.Ai (k * v)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < π / k)]
      have h1 := abs_sub (Airy.Ai (k * x) * Airy.Bi (k * v)) (Airy.Bi (k * x) * Airy.Ai (k * v))
      rw [abs_mul, abs_mul] at h1
      have h2 : |Airy.Ai (k * x)| * |Airy.Bi (k * v)| ≤ eAi (k * x) * eBi (k * v) :=
        mul_le_mul (abs_Ai_le_eAi _) (abs_Bi_le_eBi _) (abs_nonneg _) (eAi_pos _).le
      have h3 : |Airy.Bi (k * x)| * |Airy.Ai (k * v)| ≤ eBi (k * x) * eAi (k * v) :=
        mul_le_mul (abs_Bi_le_eBi _) (abs_Ai_le_eAi _) (abs_nonneg _) (eBi_pos _).le
      calc π / k * |Airy.Ai (k * x) * Airy.Bi (k * v) - Airy.Bi (k * x) * Airy.Ai (k * v)|
          ≤ π / k * (eAi (k * x) * eBi (k * v) + eAi (k * x) * eBi (k * v)) := by
            gcongr; linarith
        _ = 2 * π / k * eAi (k * x) * eBi (k * v) := by ring)
    (fun x _ => ⟨1, fun v _ => ⟨by rw [one_mul]; exact abs_Bi_le_eBi _,
      by rw [one_mul]; exact abs_Ai_le_eBi _⟩⟩)
    (fun x _ => (weighted_int (hmS x) inter_subset_left hwc hV0 (by positivity) hwb).1)
    (fun x _ => (weighted_int (hmS x) inter_subset_left hrc hVR (by positivity) hrb).1)
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD hk.ne' x).1)
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD hk.ne' x).1)
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD hk.ne' x).2)
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD hk.ne' x).2)
    (fun x _ => by simp only [sepK]; ring)
    (fun x _ => by
      have hw := Airy.wronskian_Ai_Bi (k * x)
      simp only [sepK]
      field_simp at hw
      linear_combination -hw)
    (fun x _ v _ hxv => by
      have hkv : k * x ≤ k * v := mul_le_mul_of_nonneg_left hxv hk.le
      have hm := eBi_mul_eAi_le hkv
      have hA := eAi_pos (k * x)
      have hB := eBi_pos (k * x)
      simp only [sepK]
      rw [show π * Airy.AiD (k * x) * Airy.Bi (k * v) - π * Airy.BiD (k * x) * Airy.Ai (k * v) =
        π * (Airy.AiD (k * x) * Airy.Bi (k * v) - Airy.BiD (k * x) * Airy.Ai (k * v)) by ring,
        abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have h1 := abs_sub (Airy.AiD (k * x) * Airy.Bi (k * v)) (Airy.BiD (k * x) * Airy.Ai (k * v))
      rw [abs_mul, abs_mul] at h1
      have h2 : |Airy.AiD (k * x)| * |Airy.Bi (k * v)| ≤ |Airy.AiD (k * x)| * eBi (k * v) :=
        mul_le_mul_of_nonneg_left (abs_Bi_le_eBi _) (abs_nonneg _)
      have h4 : eAi (k * v) ≤ eAi (k * x) / eBi (k * x) * eBi (k * v) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hB]; linarith
      have h3 : |Airy.BiD (k * x)| * |Airy.Ai (k * v)| ≤
          |Airy.BiD (k * x)| * (eAi (k * x) / eBi (k * x)) * eBi (k * v) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_Ai_le_eAi _).trans h4) (abs_nonneg _)
      unfold envAiD
      linarith)
    (fun x _ => mul_nonneg Real.pi_pos.le (envAiD_nonneg _))
  refine ⟨ε, ε', fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  -- the integrals
  have iF : ∫ v in I ∩ Ici x, eBi (k * v) * |R v * Airy.Ai (k * v)| ≤ L / Real.sqrt k * VR := by
    have := (weighted_int (hmS x) inter_subset_left hrc hVR (by positivity) hrb).2
    refine le_trans (le_of_eq ?_) this
    exact setIntegral_congr_fun (hmS x) fun v _ =>
      (abs_of_nonneg (mul_nonneg (eBi_pos _).le (abs_nonneg _))).symm
  have iΛ : ∫ v in I ∩ Ici x, 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v| ≤
      2 * π * L / u * V₀ := by
    have := (weighted_int (hmS x) inter_subset_left hwc hV0 (by positivity) hwb).2
    refine le_trans (le_of_eq ?_) this
    exact setIntegral_congr_fun (hmS x) fun v _ => (abs_of_nonneg (hwp v)).symm
  have hF0 : 0 ≤ ∫ v in I ∩ Ici x, eBi (k * v) * |R v * Airy.Ai (k * v)| :=
    setIntegral_nonneg (hmS x) fun v _ => mul_nonneg (eBi_pos _).le (abs_nonneg _)
  have hE : Real.exp (∫ v in I ∩ Ici x, 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v|) ≤
      Real.exp (2 * π * L * V₀ / u) := Real.exp_le_exp.2 (iΛ.trans_eq (by ring))
  have hFE : (∫ v in I ∩ Ici x, eBi (k * v) * |R v * Airy.Ai (k * v)|) *
      Real.exp (∫ v in I ∩ Ici x, 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v|) ≤
      L / Real.sqrt k * VR * Real.exp (2 * π * L * V₀ / u) :=
    mul_le_mul iF hE (Real.exp_pos _).le (by positivity)
  refine ⟨h1, ?_, ?_, ?_⟩
  · simpa only [add_mul] using h2
  · refine h3.trans ?_
    have hP := (eAi_pos (k * x)).le
    calc 2 * π / k * eAi (k * x) * ((∫ v in I ∩ Ici x, eBi (k * v) * |R v * Airy.Ai (k * v)|) *
          Real.exp (∫ v in I ∩ Ici x, 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v|))
        ≤ 2 * π / k * eAi (k * x) * (L / Real.sqrt k * VR * Real.exp (2 * π * L * V₀ / u)) :=
          mul_le_mul_of_nonneg_left hFE (by positivity)
      _ = 2 * π * L * VR / (k * Real.sqrt k) * Real.exp (2 * π * L * V₀ / u) * eAi (k * x) := by
          ring
      _ = _ := by rw [hku]
  · refine h4.trans ?_
    have hP := envAiD_nonneg (k * x)
    have hks : 1 / Real.sqrt k = k / u := by
      rw [← hku]; field_simp
    calc π * envAiD (k * x) * ((∫ v in I ∩ Ici x, eBi (k * v) * |R v * Airy.Ai (k * v)|) *
          Real.exp (∫ v in I ∩ Ici x, 2 * π / k * eAi (k * v) * eBi (k * v) * |ψ v|))
        ≤ π * envAiD (k * x) * (L / Real.sqrt k * VR * Real.exp (2 * π * L * V₀ / u)) :=
          mul_le_mul_of_nonneg_left hFE (by positivity)
      _ = π * L * VR * (1 / Real.sqrt k) * Real.exp (2 * π * L * V₀ / u) * envAiD (k * x) := by
          ring
      _ = _ := by rw [hks]; ring

/-- **The error term for `Bi`** (integrating from the lower end): a solution of
`ε″ = (u²ξ + ψ)ε + R Bi(kξ)` with `|ε| ≤ (2πλ/u) 𝒱_R e^{2πλ𝒱₀/u} env Bi(kξ)` and
`|ε′| ≤ (πλk/u) 𝒱_R e^{2πλ𝒱₀/u} env Bi′(kξ)`, `k = u^{2/3}`. -/
theorem caseII_volterra_Bi (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    {ψ R : ℝ → ℝ} (hψ : ContinuousOn ψ I) (hR : ContinuousOn R I)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I)
    (hVR : IntegrableOn (fun v => |R v| / Real.sqrt |v|) I) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ x, eAi x * eBi x * Real.sqrt |x| ≤ L) {u k : ℝ} (hk : 0 < k)
    (hku : k * Real.sqrt k = u) :
    ∃ ε ε' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt ε (ε' x) x ∧
      HasDerivAt ε' ((u ^ 2 * x + ψ x) * ε x + R x * Airy.Bi (k * x)) x ∧
      |ε x| ≤ 2 * π * L * (∫ v in I, |R v| / Real.sqrt |v|) / u *
          Real.exp (2 * π * L * (∫ v in I, |ψ v| / Real.sqrt |v|) / u) * eBi (k * x) ∧
      |ε' x| ≤ π * L * (∫ v in I, |R v| / Real.sqrt |v|) * k / u *
          Real.exp (2 * π * L * (∫ v in I, |ψ v| / Real.sqrt |v|) / u) * envBiD (k * x) ∧
      |ε x| ≤ 2 * π * L * (∫ v in I ∩ Iic x, |R v| / Real.sqrt |v|) / u *
          Real.exp (2 * π * L * (∫ v in I, |ψ v| / Real.sqrt |v|) / u) * eBi (k * x) := by
  have hu : 0 < u := by rw [← hku]; exact mul_pos hk (Real.sqrt_pos.2 hk)
  have hk3 := cube_of_mul_sqrt hk hku
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have cA : Continuous fun ξ => Airy.Ai (k * ξ) := continuous_airyAi.comp (continuous_const.mul continuous_id)
  have cB : Continuous fun ξ => Airy.Bi (k * ξ) := continuous_airyBi.comp (continuous_const.mul continuous_id)
  have ceA : Continuous fun ξ => eAi (k * ξ) := continuous_eAi.comp (continuous_const.mul continuous_id)
  have ceB : Continuous fun ξ => eBi (k * ξ) := continuous_eBi.comp (continuous_const.mul continuous_id)
  set V₀ := ∫ v in I, |ψ v| / Real.sqrt |v|
  set VR := ∫ v in I, |R v| / Real.sqrt |v|
  have hwp : ∀ v, 0 ≤ 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v| := fun v =>
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (eBi_pos _).le) (eAi_pos _).le)
      (abs_nonneg _)
  have hwb : ∀ v ∈ I, v ≠ 0 → |(2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|)| ≤
      2 * π * L / u * (|ψ v| / Real.sqrt |v|) := by
    intro v _ hv
    have h := eAi_mul_eBi_le_scaled hL hk hv
    rw [abs_of_nonneg (hwp v)]
    calc 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|
        = 2 * π / k * (eAi (k * v) * eBi (k * v)) * |ψ v| := by ring
      _ ≤ 2 * π / k * (L / (Real.sqrt k * Real.sqrt |v|)) * |ψ v| := by gcongr
      _ = 2 * π * L / (k * Real.sqrt k) * (|ψ v| / Real.sqrt |v|) := by ring
      _ = _ := by rw [hku]
  have hrb : ∀ v ∈ I, v ≠ 0 → |(eAi (k * v) * |R v * Airy.Bi (k * v)|)| ≤
      L / Real.sqrt k * (|R v| / Real.sqrt |v|) := by
    intro v _ hv
    have h := eAi_mul_eBi_le_scaled hL hk hv
    have hB := abs_Bi_le_eBi (k * v)
    have hA := (eAi_pos (k * v)).le
    rw [abs_of_nonneg (mul_nonneg hA (abs_nonneg _)), abs_mul]
    calc eAi (k * v) * (|R v| * |Airy.Bi (k * v)|) ≤ eAi (k * v) * (|R v| * eBi (k * v)) := by
          gcongr
      _ = eAi (k * v) * eBi (k * v) * |R v| := by ring
      _ ≤ L / (Real.sqrt k * Real.sqrt |v|) * |R v| := by gcongr
      _ = _ := by ring
  have hwc : ContinuousOn (fun v => 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|) I :=
    ((continuous_const.mul ceB).mul ceA).continuousOn.mul hψ.abs
  have hrc : ContinuousOn (fun v => eAi (k * v) * |R v * Airy.Bi (k * v)|) I :=
    ceA.continuousOn.mul (hR.mul cB.continuousOn).abs
  have hmS : ∀ x, MeasurableSet (I ∩ Iic x) := fun x => hI.measurableSet.inter measurableSet_Iic
  have H : SepVolterra I (fun ξ => π / k * Airy.Bi (k * ξ)) (fun ξ => π / k * Airy.Ai (k * ξ))
      (fun v => Airy.Ai (k * v)) (fun v => Airy.Bi (k * v)) (fun ξ => 2 * π / k * eBi (k * ξ))
      (fun v => eAi (k * v)) ψ := {
    isOpen := hI,
    ordConnected := hIc,
    nonempty := hne,
    f₁_cont := (continuous_const.mul cB).continuousOn,
    f₂_cont := (continuous_const.mul cA).continuousOn,
    g₁_cont := cA.continuousOn,
    g₂_cont := cB.continuousOn,
    P_cont := (continuous_const.mul ceB).continuousOn,
    Q_cont := ceA.continuousOn,
    q_cont := hψ,
    P_nonneg := fun x _ => by have := eBi_pos (k * x); positivity,
    Q_nonneg := fun x _ => (eAi_pos _).le,
    kernel_le := fun x _ v _ hvx => by
      have hkv : k * v ≤ k * x := mul_le_mul_of_nonneg_left hvx hk.le
      have hm := eBi_mul_eAi_le hkv
      simp only [sepK]
      rw [show π / k * Airy.Bi (k * x) * Airy.Ai (k * v) - π / k * Airy.Ai (k * x) * Airy.Bi (k * v)
        = π / k * (Airy.Bi (k * x) * Airy.Ai (k * v) - Airy.Ai (k * x) * Airy.Bi (k * v)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < π / k)]
      have h1 := abs_sub (Airy.Bi (k * x) * Airy.Ai (k * v)) (Airy.Ai (k * x) * Airy.Bi (k * v))
      rw [abs_mul, abs_mul] at h1
      have h2 : |Airy.Bi (k * x)| * |Airy.Ai (k * v)| ≤ eBi (k * x) * eAi (k * v) :=
        mul_le_mul (abs_Bi_le_eBi _) (abs_Ai_le_eAi _) (abs_nonneg _) (eBi_pos _).le
      have h3 : |Airy.Ai (k * x)| * |Airy.Bi (k * v)| ≤ eAi (k * x) * eBi (k * v) :=
        mul_le_mul (abs_Ai_le_eAi _) (abs_Bi_le_eBi _) (abs_nonneg _) (eAi_pos _).le
      calc π / k * |Airy.Bi (k * x) * Airy.Ai (k * v) - Airy.Ai (k * x) * Airy.Bi (k * v)|
          ≤ π / k * (eBi (k * x) * eAi (k * v) + eBi (k * x) * eAi (k * v)) := by
            gcongr; linarith
        _ = 2 * π / k * eBi (k * x) * eAi (k * v) := by ring,
    g_le := fun x _ => ⟨1 + eBi (k * x) / eAi (k * x), fun v hv => by
      have hkv : k * v ≤ k * x := mul_le_mul_of_nonneg_left hv.2 hk.le
      have hm := eBi_mul_eAi_le hkv
      have hA := eAi_pos (k * v)
      have hAx := eAi_pos (k * x)
      have hr : 0 ≤ eBi (k * x) / eAi (k * x) := (div_pos (eBi_pos _) hAx).le
      constructor
      · calc |Airy.Ai (k * v)| ≤ 1 * eAi (k * v) := by rw [one_mul]; exact abs_Ai_le_eAi _
          _ ≤ _ := by gcongr; linarith
      · have h4 : eBi (k * v) ≤ eBi (k * x) / eAi (k * x) * eAi (k * v) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hAx]; linarith
        calc |Airy.Bi (k * v)| ≤ eBi (k * x) / eAi (k * x) * eAi (k * v) :=
              (abs_Bi_le_eBi _).trans h4
          _ ≤ _ := by gcongr; linarith⟩,
    w_int := fun x _ => (weighted_int (hmS x) inter_subset_left hwc hV0 (by positivity) hwb).1 }
  obtain ⟨ε, ε', he⟩ := H.exists_solution (r := fun v => R v * Airy.Bi (k * v))
    (hR.mul cB.continuousOn)
    (fun x _ => (weighted_int (hmS x) inter_subset_left hrc hVR (by positivity) hrb).1)
    (f₁' := fun ξ => π * Airy.BiD (k * ξ)) (f₂' := fun ξ => π * Airy.AiD (k * ξ))
    (p := fun ξ => u ^ 2 * ξ) (P' := fun ξ => π * envBiD (k * ξ))
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD hk.ne' x).1)
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD hk.ne' x).1)
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD hk.ne' x).2)
    (fun x _ => (airy_scaled_ode hk3 Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD hk.ne' x).2)
    (fun x _ => by simp only [sepK]; ring)
    (fun x _ => by
      have hw := Airy.wronskian_Ai_Bi (k * x)
      simp only [sepK]
      field_simp at hw
      linear_combination hw)
    (fun x _ v _ hvx => by
      have hkv : k * v ≤ k * x := mul_le_mul_of_nonneg_left hvx hk.le
      have hm := eBi_mul_eAi_le hkv
      have hA := eAi_pos (k * x)
      have hB := eBi_pos (k * x)
      simp only [sepK]
      rw [show π * Airy.BiD (k * x) * Airy.Ai (k * v) - π * Airy.AiD (k * x) * Airy.Bi (k * v) =
        π * (Airy.BiD (k * x) * Airy.Ai (k * v) - Airy.AiD (k * x) * Airy.Bi (k * v)) by ring,
        abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have h1 := abs_sub (Airy.BiD (k * x) * Airy.Ai (k * v)) (Airy.AiD (k * x) * Airy.Bi (k * v))
      rw [abs_mul, abs_mul] at h1
      have h2 : |Airy.BiD (k * x)| * |Airy.Ai (k * v)| ≤ |Airy.BiD (k * x)| * eAi (k * v) :=
        mul_le_mul_of_nonneg_left (abs_Ai_le_eAi _) (abs_nonneg _)
      have h4 : eBi (k * v) ≤ eBi (k * x) / eAi (k * x) * eAi (k * v) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hA]; linarith
      have h3 : |Airy.AiD (k * x)| * |Airy.Bi (k * v)| ≤
          |Airy.AiD (k * x)| * (eBi (k * x) / eAi (k * x)) * eAi (k * v) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_Bi_le_eBi _).trans h4) (abs_nonneg _)
      unfold envBiD
      linarith)
    (fun x _ => mul_nonneg Real.pi_pos.le (envBiD_nonneg _))
  refine ⟨ε, ε', fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  have iF : ∫ v in I ∩ Iic x, eAi (k * v) * |R v * Airy.Bi (k * v)| ≤ L / Real.sqrt k * VR := by
    have := (weighted_int (hmS x) inter_subset_left hrc hVR (by positivity) hrb).2
    refine le_trans (le_of_eq ?_) this
    exact setIntegral_congr_fun (hmS x) fun v _ =>
      (abs_of_nonneg (mul_nonneg (eAi_pos _).le (abs_nonneg _))).symm
  have iΛ : ∫ v in I ∩ Iic x, 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v| ≤
      2 * π * L / u * V₀ := by
    have := (weighted_int (hmS x) inter_subset_left hwc hV0 (by positivity) hwb).2
    refine le_trans (le_of_eq ?_) this
    exact setIntegral_congr_fun (hmS x) fun v _ => (abs_of_nonneg (hwp v)).symm
  have hE : Real.exp (∫ v in I ∩ Iic x, 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|) ≤
      Real.exp (2 * π * L * V₀ / u) := Real.exp_le_exp.2 (iΛ.trans_eq (by ring))
  have hFE : (∫ v in I ∩ Iic x, eAi (k * v) * |R v * Airy.Bi (k * v)|) *
      Real.exp (∫ v in I ∩ Iic x, 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|) ≤
      L / Real.sqrt k * VR * Real.exp (2 * π * L * V₀ / u) :=
    mul_le_mul iF hE (Real.exp_pos _).le (by positivity)
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · simpa only [add_mul] using h2
  · refine h3.trans ?_
    have hP := (eBi_pos (k * x)).le
    calc 2 * π / k * eBi (k * x) * ((∫ v in I ∩ Iic x, eAi (k * v) * |R v * Airy.Bi (k * v)|) *
          Real.exp (∫ v in I ∩ Iic x, 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|))
        ≤ 2 * π / k * eBi (k * x) * (L / Real.sqrt k * VR * Real.exp (2 * π * L * V₀ / u)) :=
          mul_le_mul_of_nonneg_left hFE (by positivity)
      _ = 2 * π * L * VR / (k * Real.sqrt k) * Real.exp (2 * π * L * V₀ / u) * eBi (k * x) := by
          ring
      _ = _ := by rw [hku]
  · refine h4.trans ?_
    have hP := envBiD_nonneg (k * x)
    have hks : 1 / Real.sqrt k = k / u := by
      rw [← hku]; field_simp
    calc π * envBiD (k * x) * ((∫ v in I ∩ Iic x, eAi (k * v) * |R v * Airy.Bi (k * v)|) *
          Real.exp (∫ v in I ∩ Iic x, 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|))
        ≤ π * envBiD (k * x) * (L / Real.sqrt k * VR * Real.exp (2 * π * L * V₀ / u)) :=
          mul_le_mul_of_nonneg_left hFE (by positivity)
      _ = π * L * VR * (1 / Real.sqrt k) * Real.exp (2 * π * L * V₀ / u) * envBiD (k * x) := by
          ring
      _ = _ := by rw [hks]; ring
  · refine h3.trans ?_
    have hP := (eBi_pos (k * x)).le
    have iF' : ∫ v in I ∩ Iic x, eAi (k * v) * |R v * Airy.Bi (k * v)| ≤
        L / Real.sqrt k * ∫ v in I ∩ Iic x, |R v| / Real.sqrt |v| := by
      have := weighted_int_S (hmS x) inter_subset_left hrc hVR hrb
      refine le_trans (le_of_eq ?_) this
      exact setIntegral_congr_fun (hmS x) fun v _ =>
        (abs_of_nonneg (mul_nonneg (eAi_pos _).le (abs_nonneg _))).symm
    have hVx : 0 ≤ ∫ v in I ∩ Iic x, |R v| / Real.sqrt |v| :=
      integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hFE' : (∫ v in I ∩ Iic x, eAi (k * v) * |R v * Airy.Bi (k * v)|) *
        Real.exp (∫ v in I ∩ Iic x, 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|) ≤
        L / Real.sqrt k * (∫ v in I ∩ Iic x, |R v| / Real.sqrt |v|) *
          Real.exp (2 * π * L * V₀ / u) :=
      mul_le_mul iF' hE (Real.exp_pos _).le (by positivity)
    calc 2 * π / k * eBi (k * x) * ((∫ v in I ∩ Iic x, eAi (k * v) * |R v * Airy.Bi (k * v)|) *
          Real.exp (∫ v in I ∩ Iic x, 2 * π / k * eBi (k * v) * eAi (k * v) * |ψ v|))
        ≤ 2 * π / k * eBi (k * x) * (L / Real.sqrt k * (∫ v in I ∩ Iic x, |R v| / Real.sqrt |v|) *
            Real.exp (2 * π * L * V₀ / u)) :=
          mul_le_mul_of_nonneg_left hFE' (by positivity)
      _ = 2 * π * L * (∫ v in I ∩ Iic x, |R v| / Real.sqrt |v|) / (k * Real.sqrt k) *
            Real.exp (2 * π * L * V₀ / u) * eBi (k * x) := by ring
      _ = _ := by rw [hku]

/-! ### Assembly -/

/-- The numerical constants: for `u ≥ 1`, `2πλ(𝒱ₙ/u^{2n−2})/u · e^{2πλ𝒱₀/u} ≤ C/u^{2n−1}` and
`πλ(𝒱ₙ/u^{2n−2})k/u · e^{2πλ𝒱₀/u} ≤ Ck/u^{2n−1}` with `C = 2πλ𝒱ₙe^{2πλ𝒱₀}`. -/
theorem caseII_const_le {n : ℕ} (hn : 1 ≤ n) {u L V₀ Vn k : ℝ} (hu : 1 ≤ u) (hL : 0 ≤ L)
    (hV₀ : 0 ≤ V₀) (hVn : 0 ≤ Vn) (hk : 0 ≤ k) :
    2 * π * L * (Vn / u ^ (2 * (n - 1))) / u * Real.exp (2 * π * L * V₀ / u) ≤
        2 * π * L * Vn * Real.exp (2 * π * L * V₀) / u ^ (2 * n - 1) ∧
      π * L * (Vn / u ^ (2 * (n - 1))) * k / u * Real.exp (2 * π * L * V₀ / u) ≤
        2 * π * L * Vn * Real.exp (2 * π * L * V₀) * k / u ^ (2 * n - 1) := by
  have hu0 : 0 < u := by linarith
  have hcu : u ^ (2 * (n - 1)) * u = u ^ (2 * n - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hp : 0 < u ^ (2 * n - 1) := pow_pos hu0 _
  have hE : Real.exp (2 * π * L * V₀ / u) ≤ Real.exp (2 * π * L * V₀) :=
    Real.exp_le_exp.2 (div_le_self (by positivity) hu)
  have e1 : 2 * π * L * (Vn / u ^ (2 * (n - 1))) / u = 2 * π * L * Vn / u ^ (2 * n - 1) := by
    rw [← hcu]; field_simp
  have e2 : π * L * (Vn / u ^ (2 * (n - 1))) * k / u = π * L * Vn * k / u ^ (2 * n - 1) := by
    rw [← hcu]; field_simp
  constructor
  · rw [e1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hp.le
  · rw [e2, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    have : π * L * Vn * k ≤ 2 * π * L * Vn * k := by nlinarith [Real.pi_pos, mul_nonneg (mul_nonneg hL hVn) hk]
    calc π * L * Vn * k * Real.exp (2 * π * L * V₀ / u)
        ≤ 2 * π * L * Vn * k * Real.exp (2 * π * L * V₀) :=
          mul_le_mul this hE (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

namespace CaseIIData

variable {ψ : ℝ → ℝ} {A A' A'' B B' B'' : ℕ → ℝ → ℝ} {n : ℕ}
  (D : CaseIIData I ψ A A' A'' B B' B'' n)
include D

/-- Adding an error term `ε` with forcing `u^{2−2n}(ψA_{n−1} − A″_{n−1})𝒜(u^{2/3}ξ)` to the formal
expansion gives a solution of 2.8.14. -/
theorem assemble (hn : 1 ≤ n) {F F' e d : ℝ → ℝ} (hF1 : ∀ t, HasDerivAt F (F' t) t)
    (hF2 : ∀ t, HasDerivAt F' (t * F t) t) {u : ℝ} (hu : 0 < u) {ε ε' : ℝ → ℝ} {Kε Kd : ℝ}
    (he : ∀ x ∈ I, HasDerivAt ε (ε' x) x ∧
      HasDerivAt ε' ((u ^ 2 * x + ψ x) * ε x + (ψ x * A (n - 1) x - A'' (n - 1) x) /
        u ^ (2 * (n - 1)) * F (u ^ (2 / 3 : ℝ) * x)) x ∧
      |ε x| ≤ Kε * e (u ^ (2 / 3 : ℝ) * x) ∧ |ε' x| ≤ Kd * d (u ^ (2 / 3 : ℝ) * x)) :
    ∃ W W' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + ψ x) * W x) x ∧
      |W x - (F (u ^ (2 / 3 : ℝ) * x) * sumA A u n x + F' (u ^ (2 / 3 : ℝ) * x) * sumB B u n x)| ≤
        Kε * e (u ^ (2 / 3 : ℝ) * x) ∧
      |W' x - (F (u ^ (2 / 3 : ℝ) * x) * (sumA A' u n x + u ^ (4 / 3 : ℝ) * x * sumB B u n x) +
          F' (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA A u n x + sumB B' u n x))| ≤
        Kd * d (u ^ (2 / 3 : ℝ) * x) := by
  refine ⟨fun x => F (u ^ (2 / 3 : ℝ) * x) * sumA A u n x +
      F' (u ^ (2 / 3 : ℝ) * x) * sumB B u n x + ε x,
    fun x => F (u ^ (2 / 3 : ℝ) * x) * (sumA A' u n x + u ^ (4 / 3 : ℝ) * x * sumB B u n x) +
      F' (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA A u n x + sumB B' u n x) + ε' x,
    fun x hx => ?_⟩
  obtain ⟨hE1, hE2⟩ := D.dlmf_2_8_15_formal hn hF1 hF2 hu hx
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  refine ⟨hE1.add h1, (hE2.add h2).congr_deriv (by ring), ?_, ?_⟩
  · rwa [add_sub_cancel_left]
  · rwa [add_sub_cancel_left]

/-- **DLMF 2.8.22** (with the derivative): for `n ≥ 1` and `u ≥ 1` there is a solution `W_{n,1}`
of 2.8.14 with
`W_{n,1} = Ai(u^{2/3}ξ) ∑_{s<n} A_s/u^{2s} + Ai′(u^{2/3}ξ) ∑_{s<n−1} B_s/u^{2s+4/3}
  + env Ai(u^{2/3}ξ) O(u^{1−2n})`
and `∂W_{n,1}/∂ξ` = the derivative of the sum `+ u^{2/3} env Ai′(u^{2/3}ξ) O(u^{1−2n})`, uniformly
on `I`, provided `𝒱(|ξ|^{1/2}B₀) = ½∫ |ψ||v|^{−1/2}` and
`𝒱(|ξ|^{1/2}B_{n−1}) = ½∫ |ψA_{n−1} − A″_{n−1}||v|^{−1/2}` are finite. -/
theorem dlmf_2_8_22 (hn : 1 ≤ n) (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    (hψ : ContinuousOn ψ I) (hA'' : ContinuousOn (A'' (n - 1)) I)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I)
    (hVn : IntegrableOn (fun v => |ψ v * A (n - 1) v - A'' (n - 1) v| / Real.sqrt |v|) I) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W W' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + ψ x) * W x) x ∧
      |W x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) * sumA A u n x +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * sumB B u n x)| ≤
        C / u ^ (2 * n - 1) * eAi (u ^ (2 / 3 : ℝ) * x) ∧
      |W' x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) *
            (sumA A' u n x + u ^ (4 / 3 : ℝ) * x * sumB B u n x) +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA A u n x + sumB B' u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envAiD (u ^ (2 / 3 : ℝ) * x) := by
  obtain ⟨L, hL0, hL⟩ := exists_eAi_mul_eBi_le
  set Rt := fun v => ψ v * A (n - 1) v - A'' (n - 1) v with hRt
  set V₀ := ∫ v in I, |ψ v| / Real.sqrt |v|
  set Vn := ∫ v in I, |Rt v| / Real.sqrt |v|
  have hV₀ : 0 ≤ V₀ := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hVn' : 0 ≤ Vn := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hAc : ContinuousOn (A (n - 1)) I := fun x hx =>
    (D.A_deriv (n - 1) (by omega) x hx).continuousAt.continuousWithinAt
  refine ⟨2 * π * L * Vn * Real.exp (2 * π * L * V₀), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hc : 0 < u ^ (2 * (n - 1)) := pow_pos hu0 _
  have hk : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hRc : ContinuousOn (fun v => Rt v / u ^ (2 * (n - 1))) I :=
    ((hψ.mul hAc).sub hA'').div_const _
  have hVR : IntegrableOn (fun v => |Rt v / u ^ (2 * (n - 1))| / Real.sqrt |v|) I :=
    IntegrableOn.congr_fun (hVn.div_const (u ^ (2 * (n - 1)))) (fun v _ => by
      simp only [Rt, abs_div, abs_of_pos hc]; ring) hI.measurableSet
  have hVReq : ∫ v in I, |Rt v / u ^ (2 * (n - 1))| / Real.sqrt |v| = Vn / u ^ (2 * (n - 1)) := by
    rw [← integral_div]
    exact setIntegral_congr_fun hI.measurableSet fun v _ => by
      simp only [Rt, abs_div, abs_of_pos hc]; ring
  obtain ⟨ε, ε', he⟩ := caseII_volterra_Ai hI hIc hne hψ hRc hV0 hVR hL0 hL hk
    (rpow_two_thirds_mul_sqrt hu0)
  rw [hVReq] at he
  obtain ⟨hC1, hC2⟩ := caseII_const_le hn hu hL0.le hV₀ hVn' hk.le
  refine D.assemble hn Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD hu0 (ε := ε) (ε' := ε')
    fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  refine ⟨h1, h2, h3.trans ?_, h4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hC1 (eAi_pos _).le
  · exact (mul_le_mul_of_nonneg_right hC2 (envAiD_nonneg _)).trans_eq (by ring)

/-- **DLMF 2.8.23** (with the derivative): the same for `W_{n,2}` with `Bi`, `env Bi`. -/
theorem dlmf_2_8_23 (hn : 1 ≤ n) (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    (hψ : ContinuousOn ψ I) (hA'' : ContinuousOn (A'' (n - 1)) I)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I)
    (hVn : IntegrableOn (fun v => |ψ v * A (n - 1) v - A'' (n - 1) v| / Real.sqrt |v|) I) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W W' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + ψ x) * W x) x ∧
      |W x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) * sumA A u n x +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * sumB B u n x)| ≤
        C / u ^ (2 * n - 1) * eBi (u ^ (2 / 3 : ℝ) * x) ∧
      |W' x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) *
            (sumA A' u n x + u ^ (4 / 3 : ℝ) * x * sumB B u n x) +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA A u n x + sumB B' u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envBiD (u ^ (2 / 3 : ℝ) * x) := by
  obtain ⟨L, hL0, hL⟩ := exists_eAi_mul_eBi_le
  set Rt := fun v => ψ v * A (n - 1) v - A'' (n - 1) v with hRt
  set V₀ := ∫ v in I, |ψ v| / Real.sqrt |v|
  set Vn := ∫ v in I, |Rt v| / Real.sqrt |v|
  have hV₀ : 0 ≤ V₀ := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hVn' : 0 ≤ Vn := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hAc : ContinuousOn (A (n - 1)) I := fun x hx =>
    (D.A_deriv (n - 1) (by omega) x hx).continuousAt.continuousWithinAt
  refine ⟨2 * π * L * Vn * Real.exp (2 * π * L * V₀), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hc : 0 < u ^ (2 * (n - 1)) := pow_pos hu0 _
  have hk : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hRc : ContinuousOn (fun v => Rt v / u ^ (2 * (n - 1))) I :=
    ((hψ.mul hAc).sub hA'').div_const _
  have hVR : IntegrableOn (fun v => |Rt v / u ^ (2 * (n - 1))| / Real.sqrt |v|) I :=
    IntegrableOn.congr_fun (hVn.div_const (u ^ (2 * (n - 1)))) (fun v _ => by
      simp only [Rt, abs_div, abs_of_pos hc]; ring) hI.measurableSet
  have hVReq : ∫ v in I, |Rt v / u ^ (2 * (n - 1))| / Real.sqrt |v| = Vn / u ^ (2 * (n - 1)) := by
    rw [← integral_div]
    exact setIntegral_congr_fun hI.measurableSet fun v _ => by
      simp only [Rt, abs_div, abs_of_pos hc]; ring
  obtain ⟨ε, ε', he⟩ := caseII_volterra_Bi hI hIc hne hψ hRc hV0 hVR hL0 hL hk
    (rpow_two_thirds_mul_sqrt hu0)
  rw [hVReq] at he
  obtain ⟨hC1, hC2⟩ := caseII_const_le hn hu hL0.le hV₀ hVn' hk.le
  refine D.assemble hn Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD hu0 (ε := ε) (ε' := ε')
    fun x hx => ?_
  obtain ⟨h1, h2, h3, h4, -⟩ := he x hx
  refine ⟨h1, h2, h3.trans ?_, h4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hC1 (eBi_pos _).le
  · exact (mul_le_mul_of_nonneg_right hC2 (envBiD_nonneg _)).trans_eq (by ring)

/-- **DLMF 2.8.23 with the error integrated from the lower end**: the same solution `W_{n,2}` also
satisfies `|ε| ≤ C'·𝒱_{a₁,x}(\|ξ\|^{1/2}B_{n−1})·env Bi`, which vanishes at the lower end of `I`. -/
theorem dlmf_2_8_23_lower (hn : 1 ≤ n) (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    (hψ : ContinuousOn ψ I) (hA'' : ContinuousOn (A'' (n - 1)) I)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I)
    (hVn : IntegrableOn (fun v => |ψ v * A (n - 1) v - A'' (n - 1) v| / Real.sqrt |v|) I) :
    ∃ C C' : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W W' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + ψ x) * W x) x ∧
      |W x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) * sumA A u n x +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * sumB B u n x)| ≤
        C / u ^ (2 * n - 1) * eBi (u ^ (2 / 3 : ℝ) * x) ∧
      |W' x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) *
            (sumA A' u n x + u ^ (4 / 3 : ℝ) * x * sumB B u n x) +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA A u n x + sumB B' u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envBiD (u ^ (2 / 3 : ℝ) * x) ∧
      |W x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) * sumA A u n x +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * sumB B u n x)| ≤
        C' * (∫ v in I ∩ Iic x, |ψ v * A (n - 1) v - A'' (n - 1) v| / Real.sqrt |v|) *
          eBi (u ^ (2 / 3 : ℝ) * x) := by
  obtain ⟨L, hL0, hL⟩ := exists_eAi_mul_eBi_le
  set Rt := fun v => ψ v * A (n - 1) v - A'' (n - 1) v with hRt
  set V₀ := ∫ v in I, |ψ v| / Real.sqrt |v|
  set Vn := ∫ v in I, |Rt v| / Real.sqrt |v|
  have hV₀ : 0 ≤ V₀ := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hVn' : 0 ≤ Vn := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hAc : ContinuousOn (A (n - 1)) I := fun x hx =>
    (D.A_deriv (n - 1) (by omega) x hx).continuousAt.continuousWithinAt
  refine ⟨2 * π * L * Vn * Real.exp (2 * π * L * V₀), 2 * π * L * Real.exp (2 * π * L * V₀),
    fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hc : 0 < u ^ (2 * (n - 1)) := pow_pos hu0 _
  have hc1 : 1 ≤ u ^ (2 * (n - 1)) := one_le_pow₀ hu
  have hk : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hRc : ContinuousOn (fun v => Rt v / u ^ (2 * (n - 1))) I :=
    ((hψ.mul hAc).sub hA'').div_const _
  have hVR : IntegrableOn (fun v => |Rt v / u ^ (2 * (n - 1))| / Real.sqrt |v|) I :=
    IntegrableOn.congr_fun (hVn.div_const (u ^ (2 * (n - 1)))) (fun v _ => by
      simp only [Rt, abs_div, abs_of_pos hc]; ring) hI.measurableSet
  have hVReq : ∫ v in I, |Rt v / u ^ (2 * (n - 1))| / Real.sqrt |v| = Vn / u ^ (2 * (n - 1)) := by
    rw [← integral_div]
    exact setIntegral_congr_fun hI.measurableSet fun v _ => by
      simp only [Rt, abs_div, abs_of_pos hc]; ring
  obtain ⟨ε, ε', he⟩ := caseII_volterra_Bi hI hIc hne hψ hRc hV0 hVR hL0 hL hk
    (rpow_two_thirds_mul_sqrt hu0)
  rw [hVReq] at he
  obtain ⟨hC1, hC2⟩ := caseII_const_le hn hu hL0.le hV₀ hVn' hk.le
  refine ⟨fun x => Airy.Bi (u ^ (2 / 3 : ℝ) * x) * sumA A u n x +
      Airy.BiD (u ^ (2 / 3 : ℝ) * x) * sumB B u n x + ε x,
    fun x => Airy.Bi (u ^ (2 / 3 : ℝ) * x) * (sumA A' u n x + u ^ (4 / 3 : ℝ) * x * sumB B u n x) +
      Airy.BiD (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA A u n x + sumB B' u n x) + ε' x,
    fun x hx => ?_⟩
  obtain ⟨hE1, hE2⟩ := D.dlmf_2_8_15_formal hn Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD hu0 hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := he x hx
  refine ⟨hE1.add h1, (hE2.add h2).congr_deriv (by ring), ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact h3.trans (mul_le_mul_of_nonneg_right hC1 (eBi_pos _).le)
  · rw [add_sub_cancel_left]
    exact h4.trans ((mul_le_mul_of_nonneg_right hC2 (envBiD_nonneg _)).trans_eq (by ring))
  · rw [add_sub_cancel_left]
    refine h5.trans ?_
    have hS : ∫ v in I ∩ Iic x, |Rt v / u ^ (2 * (n - 1))| / Real.sqrt |v| =
        (∫ v in I ∩ Iic x, |Rt v| / Real.sqrt |v|) / u ^ (2 * (n - 1)) := by
      rw [← integral_div]
      exact setIntegral_congr_fun (hI.measurableSet.inter measurableSet_Iic) fun v _ => by
        simp only [Rt, abs_div, abs_of_pos hc]; ring
    rw [hS]
    have hX : 0 ≤ ∫ v in I ∩ Iic x, |Rt v| / Real.sqrt |v| :=
      integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hB := (eBi_pos (u ^ (2 / 3 : ℝ) * x)).le
    have hE : Real.exp (2 * π * L * V₀ / u) ≤ Real.exp (2 * π * L * V₀) :=
      Real.exp_le_exp.2 (div_le_self (by positivity) hu)
    have hq : (∫ v in I ∩ Iic x, |Rt v| / Real.sqrt |v|) / u ^ (2 * (n - 1)) / u ≤
        ∫ v in I ∩ Iic x, |Rt v| / Real.sqrt |v| :=
      (div_le_self (div_nonneg hX hc.le) hu).trans (div_le_self hX hc1)
    calc 2 * π * L * ((∫ v in I ∩ Iic x, |Rt v| / Real.sqrt |v|) / u ^ (2 * (n - 1))) / u *
          Real.exp (2 * π * L * V₀ / u) * eBi (u ^ (2 / 3 : ℝ) * x)
        = 2 * π * L * ((∫ v in I ∩ Iic x, |Rt v| / Real.sqrt |v|) / u ^ (2 * (n - 1)) / u) *
          Real.exp (2 * π * L * V₀ / u) * eBi (u ^ (2 / 3 : ℝ) * x) := by ring
      _ ≤ 2 * π * L * (∫ v in I ∩ Iic x, |Rt v| / Real.sqrt |v|) *
          Real.exp (2 * π * L * V₀) * eBi (u ^ (2 / 3 : ℝ) * x) := by gcongr
      _ = _ := by ring

/-- **DLMF 2.8.15**: for `n ≥ 1` and `u ≥ 1` there is a solution `W_{n,1}` of 2.8.14 with
`W_{n,1} = Ai(u^{2/3}ξ)(∑_{s<n} A_s/u^{2s} + O(u^{1−2n})) +
  Ai′(u^{2/3}ξ)(∑_{s<n−1} B_s/u^{2s+4/3} + O(u^{1−2n}))`, uniformly on `I`. -/
theorem dlmf_2_8_15 (hn : 1 ≤ n) (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    (hψ : ContinuousOn ψ I) (hA'' : ContinuousOn (A'' (n - 1)) I)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I)
    (hVn : IntegrableOn (fun v => |ψ v * A (n - 1) v - A'' (n - 1) v| / Real.sqrt |v|) I) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W W' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + ψ x) * W x) x ∧
      ∃ η₁ η₂ : ℝ, W x = Airy.Ai (u ^ (2 / 3 : ℝ) * x) * (sumA A u n x + η₁) +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * (sumB B u n x + η₂) ∧
        |η₁| ≤ C / u ^ (2 * n - 1) ∧ |η₂| ≤ C / u ^ (2 * n - 1) := by
  obtain ⟨C, hC⟩ := D.dlmf_2_8_22 hn hI hIc hne hψ hA'' hV0 hVn
  refine ⟨decompC * C, fun u hu => ?_⟩
  obtain ⟨W, W', hW⟩ := hC u hu
  refine ⟨W, W', fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hW x hx
  obtain ⟨η₁, η₂, he, hη₁, hη₂⟩ := exists_decomp_Ai h3
  refine ⟨h1, h2, η₁, η₂, by linear_combination he, ?_, ?_⟩
  · exact hη₁.trans_eq (by ring)
  · exact hη₂.trans_eq (by ring)

/-- **DLMF 2.8.16**: the same for `W_{n,2}` with `Bi`. -/
theorem dlmf_2_8_16 (hn : 1 ≤ n) (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    (hψ : ContinuousOn ψ I) (hA'' : ContinuousOn (A'' (n - 1)) I)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I)
    (hVn : IntegrableOn (fun v => |ψ v * A (n - 1) v - A'' (n - 1) v| / Real.sqrt |v|) I) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W W' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + ψ x) * W x) x ∧
      ∃ η₁ η₂ : ℝ, W x = Airy.Bi (u ^ (2 / 3 : ℝ) * x) * (sumA A u n x + η₁) +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * (sumB B u n x + η₂) ∧
        |η₁| ≤ C / u ^ (2 * n - 1) ∧ |η₂| ≤ C / u ^ (2 * n - 1) := by
  obtain ⟨C, hC⟩ := D.dlmf_2_8_23 hn hI hIc hne hψ hA'' hV0 hVn
  refine ⟨decompC * C, fun u hu => ?_⟩
  obtain ⟨W, W', hW⟩ := hC u hu
  refine ⟨W, W', fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hW x hx
  obtain ⟨η₁, η₂, he, hη₁, hη₂⟩ := exists_decomp_Bi h3
  refine ⟨h1, h2, η₁, η₂, by linear_combination he, ?_, ?_⟩
  · exact hη₁.trans_eq (by ring)
  · exact hη₂.trans_eq (by ring)

end CaseIIData

/-! ### DLMF's hypotheses: `ψ ∈ C^∞`, the coefficients 2.8.17–2.8.18, finite variations -/

/-- `|d/dv (|v|^{1/2} B(v))| = |B + 2vB′| / (2|v|^{1/2})` for `v ≠ 0`. -/
theorem abs_deriv_sqrt_abs_mul {Bf : ℝ → ℝ} {b v : ℝ} (hv : v ≠ 0) (hB : HasDerivAt Bf b v) :
    |deriv (fun v => Real.sqrt |v| * Bf v) v| = |Bf v + 2 * v * b| / (2 * Real.sqrt |v|) := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · have hs : HasDerivAt (fun v => Real.sqrt |v|) (-(1 / (2 * Real.sqrt (-v)))) v := by
      have h := (Real.hasDerivAt_sqrt (show -v ≠ 0 by linarith)).comp v (hasDerivAt_neg v)
      refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hv] with y hy
      simp [abs_of_neg hy]
    have hp : 0 < Real.sqrt (-v) := Real.sqrt_pos.2 (by linarith)
    have hss : Real.sqrt (-v) * Real.sqrt (-v) = -v := Real.mul_self_sqrt (by linarith)
    have hd : HasDerivAt (fun v => Real.sqrt |v| * Bf v) _ v := hs.mul hB
    rw [hd.deriv, abs_of_neg hv]
    rw [show -(1 / (2 * Real.sqrt (-v))) * Bf v + Real.sqrt (-v) * b =
      -((Bf v + 2 * v * b) / (2 * Real.sqrt (-v))) by field_simp; linear_combination (2 * b) * hss,
      abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (-v))]
  · have hs : HasDerivAt (fun v => Real.sqrt |v|) (1 / (2 * Real.sqrt v)) v := by
      refine (Real.hasDerivAt_sqrt hv.ne').congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hv] with y hy
      rw [abs_of_pos hy]
    have hp : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    have hss : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
    have hd : HasDerivAt (fun v => Real.sqrt |v| * Bf v) _ v := hs.mul hB
    rw [hd.deriv, abs_of_pos hv]
    rw [show 1 / (2 * Real.sqrt v) * Bf v + Real.sqrt v * b =
      (Bf v + 2 * v * b) / (2 * Real.sqrt v) by field_simp; linear_combination (2 * b) * hss,
      abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt v)]

/-- A finite variation `𝒱(|ξ|^{1/2}B) = ∫ |(|v|^{1/2}B)′|` with `B + 2ξB′ = g` gives
`∫ |g| |v|^{−1/2} < ∞`. -/
theorem integrableOn_of_variation (hI : IsOpen I) {Bf Bf' g : ℝ → ℝ}
    (hB : ∀ v ∈ I, HasDerivAt Bf (Bf' v) v) (hode : ∀ v ∈ I, Bf v + 2 * v * Bf' v = g v)
    (h : IntegrableOn (deriv fun v => Real.sqrt |v| * Bf v) I) :
    IntegrableOn (fun v => |g v| / Real.sqrt |v|) I := by
  refine Integrable.congr (h.norm.const_mul 2) ?_
  filter_upwards [ae_restrict_mem hI.measurableSet, ae_restrict_of_ae ae_ne_zero_real] with v hv hv0
  rw [Real.norm_eq_abs, abs_deriv_sqrt_abs_mul hv0 (hB v hv), hode v hv]
  have : 0 < Real.sqrt |v| := Real.sqrt_pos.2 (abs_pos.2 hv0)
  field_simp

/-- Solutions of `W″ = gW` with `g ∈ C^∞` are `C^∞`. -/
theorem contDiffOn_of_ode (hI : IsOpen I) {W W' g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g I)
    (hW : ∀ x ∈ I, HasDerivAt W (W' x) x) (hW' : ∀ x ∈ I, HasDerivAt W' (g x * W x) x) :
    ContDiffOn ℝ ∞ W I := by
  have key : ∀ k : ℕ, ContDiffOn ℝ k W I ∧ ContDiffOn ℝ k W' I := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact ⟨fun x hx => (hW x hx).continuousAt.continuousWithinAt,
        fun x hx => (hW' x hx).continuousAt.continuousWithinAt⟩
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen hI, contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨⟨fun x hx => (hW x hx).differentiableAt.differentiableWithinAt, by simp,
        ih.2.congr fun x hx => (hW x hx).deriv⟩,
        ⟨fun x hx => (hW' x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩⟩
      exact ((hg.of_le (by exact_mod_cast le_top)).mul ih.1).congr fun x hx => (hW' x hx).deriv
  exact contDiffOn_infty.mpr fun k => (key k).1

theorem hasDerivAt_of_contDiffOn (hI : IsOpen I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) {x : ℝ}
    (hx : x ∈ I) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by simp)).differentiableAt (hI.mem_nhds hx)).hasDerivAt

/-- The coefficients of 2.8.17–2.8.18 satisfy `CaseIIData` (for every `n`). -/
theorem CaseIIData.of_caseII (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    {ψ : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hψ : ContDiffOn ℝ ∞ ψ I) (c : ℕ → ℝ) (n : ℕ) :
    CaseIIData I ψ (caseIIA ψ x₀ c) (fun s => deriv (caseIIA ψ x₀ c s))
      (fun s => deriv (deriv (caseIIA ψ x₀ c s))) (caseIIB ψ x₀ c)
      (fun s => deriv (caseIIB ψ x₀ c s)) (fun s => deriv (deriv (caseIIB ψ x₀ c s))) n where
  A_zero := fun _ => rfl
  A_deriv := fun s _ x hx => hasDerivAt_of_contDiffOn hI (dlmf_2_8_18 hI hIc h0 hx₀ hψ c s).1 hx
  A'_deriv := fun s _ x hx => hasDerivAt_of_contDiffOn hI
    ((dlmf_2_8_18 hI hIc h0 hx₀ hψ c s).1.deriv_of_isOpen hI (m := ∞) (by simp)) hx
  B_deriv := fun s _ x hx => hasDerivAt_of_contDiffOn hI (dlmf_2_8_18 hI hIc h0 hx₀ hψ c s).2.1 hx
  B'_deriv := fun s _ x hx => hasDerivAt_of_contDiffOn hI
    ((dlmf_2_8_18 hI hIc h0 hx₀ hψ c s).2.1.deriv_of_isOpen hI (m := ∞) (by simp)) hx
  Beq := fun s _ x hx => (dlmf_2_8_18 hI hIc h0 hx₀ hψ c s).2.2.1 x hx
  Aeq := fun s _ x hx => (dlmf_2_8_18 hI hIc h0 hx₀ hψ c s).2.2.2 x hx

/-- **DLMF 2.8.15 and 2.8.22** under DLMF's hypotheses: `ψ ∈ C^∞` on `I = (α₁, α₂) ∋ 0`,
`A_s`, `B_s` from 2.8.17–2.8.18 (any constants of integration), and finite variations
`𝒱(|ξ|^{1/2}B₀)`, `𝒱(|ξ|^{1/2}B_{n−1})` (`∫_I |d/dv(|v|^{1/2}B(v))| dv < ∞`). For each `n ≥ 1`
there is `C` such that for every `u ≥ 1` there is a `C^∞` solution `W_{n,1}` of 2.8.14 with the
expansion in both forms (2.8.15: `Ai(u^{2/3}ξ)(∑ A_s/u^{2s} + O(u^{1−2n})) +
Ai′(u^{2/3}ξ)(∑ B_s/u^{2s+4/3} + O(u^{1−2n}))`; 2.8.22: error `env Ai(u^{2/3}ξ) O(u^{1−2n})`) and
differentiated (error `u^{2/3} env Ai′(u^{2/3}ξ) O(u^{1−2n})`), uniformly in `ξ ∈ I`. -/
theorem dlmf_2_8_15_22 (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hV0 : IntegrableOn (deriv fun v => Real.sqrt |v| * caseIIB ψ x₀ c 0 v) I)
    (hVn : IntegrableOn (deriv fun v => Real.sqrt |v| * caseIIB ψ x₀ c (n - 1) v) I) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W : ℝ → ℝ, ContDiffOn ℝ ∞ W I ∧ ∀ x ∈ I,
      deriv (deriv W) x = (u ^ 2 * x + ψ x) * W x ∧
      (∃ η₁ η₂ : ℝ, W x = Airy.Ai (u ^ (2 / 3 : ℝ) * x) * (sumA (caseIIA ψ x₀ c) u n x + η₁) +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * (sumB (caseIIB ψ x₀ c) u n x + η₂) ∧
        |η₁| ≤ C / u ^ (2 * n - 1) ∧ |η₂| ≤ C / u ^ (2 * n - 1)) ∧
      |W x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) * sumA (caseIIA ψ x₀ c) u n x +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * sumB (caseIIB ψ x₀ c) u n x)| ≤
        C / u ^ (2 * n - 1) * eAi (u ^ (2 / 3 : ℝ) * x) ∧
      |deriv W x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) * (sumA (fun s => deriv (caseIIA ψ x₀ c s)) u n x +
            u ^ (4 / 3 : ℝ) * x * sumB (caseIIB ψ x₀ c) u n x) +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA (caseIIA ψ x₀ c) u n x +
            sumB (fun s => deriv (caseIIB ψ x₀ c s)) u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envAiD (u ^ (2 / 3 : ℝ) * x) := by
  have D := CaseIIData.of_caseII hI hIc h0 hx₀ hψ c n
  have hA := (dlmf_2_8_18 hI hIc h0 hx₀ hψ c (n - 1)).1
  have hA'' : ContinuousOn (deriv (deriv (caseIIA ψ x₀ c (n - 1)))) I :=
    ((hA.deriv_of_isOpen hI (m := ∞) (by simp)).deriv_of_isOpen hI (m := ∞) (by simp)).continuousOn
  have hV0' : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I := by
    refine integrableOn_of_variation hI (Bf' := deriv (caseIIB ψ x₀ c 0))
      (fun v hv => hasDerivAt_of_contDiffOn hI (dlmf_2_8_18 hI hIc h0 hx₀ hψ c 0).2.1 hv)
      (fun v hv => ?_) hV0
    rw [(dlmf_2_8_18 hI hIc h0 hx₀ hψ c 0).2.2.1 v hv]
    simp [caseIIA]
  have hVn' := integrableOn_of_variation hI (Bf' := deriv (caseIIB ψ x₀ c (n - 1)))
    (fun v hv => hasDerivAt_of_contDiffOn hI (dlmf_2_8_18 hI hIc h0 hx₀ hψ c (n - 1)).2.1 hv)
    (dlmf_2_8_18 hI hIc h0 hx₀ hψ c (n - 1)).2.2.1 hVn
  obtain ⟨C, hC⟩ := D.dlmf_2_8_22 hn hI hIc ⟨0, h0⟩ hψ.continuousOn hA'' hV0' hVn'
  refine ⟨max C (decompC * C), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hp : 0 < u ^ (2 * n - 1) := pow_pos hu0 _
  obtain ⟨W, W', hW⟩ := hC u hu
  refine ⟨W, contDiffOn_of_ode hI (g := fun x => u ^ 2 * x + ψ x)
    ((contDiffOn_const.mul contDiffOn_id).add hψ) (fun x hx => (hW x hx).1)
    (fun x hx => (hW x hx).2.1), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hW x hx
  have hev : deriv W =ᶠ[𝓝 x] W' := by
    filter_upwards [hI.mem_nhds hx] with y hy using (hW y hy).1.deriv
  have hle : C / u ^ (2 * n - 1) ≤ max C (decompC * C) / u ^ (2 * n - 1) :=
    div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  obtain ⟨η₁, η₂, he, hη₁, hη₂⟩ := exists_decomp_Ai h3
  refine ⟨hev.deriv_eq.trans h2.deriv, ⟨η₁, η₂, by linear_combination he, ?_, ?_⟩, ?_, ?_⟩
  · exact hη₁.trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
  · exact hη₂.trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
  · exact h3.trans (mul_le_mul_of_nonneg_right hle (eAi_pos _).le)
  · rw [h1.deriv]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (envAiD_nonneg _))
    rw [mul_div_right_comm, mul_div_right_comm (max _ _)]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hu0 _).le

/-- **DLMF 2.8.16 and 2.8.23** under DLMF's hypotheses: `ψ ∈ C^∞` on `I = (α₁, α₂) ∋ 0`,
`A_s`, `B_s` from 2.8.17–2.8.18 (any constants of integration), and finite variations
`𝒱(|ξ|^{1/2}B₀)`, `𝒱(|ξ|^{1/2}B_{n−1})` (`∫_I |d/dv(|v|^{1/2}B(v))| dv < ∞`). For each `n ≥ 1`
there is `C` such that for every `u ≥ 1` there is a `C^∞` solution `W_{n,2}` of 2.8.14 with the
expansion in both forms (2.8.16: `Bi(u^{2/3}ξ)(∑ A_s/u^{2s} + O(u^{1−2n})) +
Bi′(u^{2/3}ξ)(∑ B_s/u^{2s+4/3} + O(u^{1−2n}))`; 2.8.23: error `env Bi(u^{2/3}ξ) O(u^{1−2n})`) and
differentiated (error `u^{2/3} env Bi′(u^{2/3}ξ) O(u^{1−2n})`), uniformly in `ξ ∈ I`. -/
theorem dlmf_2_8_16_23 (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hV0 : IntegrableOn (deriv fun v => Real.sqrt |v| * caseIIB ψ x₀ c 0 v) I)
    (hVn : IntegrableOn (deriv fun v => Real.sqrt |v| * caseIIB ψ x₀ c (n - 1) v) I) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W : ℝ → ℝ, ContDiffOn ℝ ∞ W I ∧ ∀ x ∈ I,
      deriv (deriv W) x = (u ^ 2 * x + ψ x) * W x ∧
      (∃ η₁ η₂ : ℝ, W x = Airy.Bi (u ^ (2 / 3 : ℝ) * x) * (sumA (caseIIA ψ x₀ c) u n x + η₁) +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * (sumB (caseIIB ψ x₀ c) u n x + η₂) ∧
        |η₁| ≤ C / u ^ (2 * n - 1) ∧ |η₂| ≤ C / u ^ (2 * n - 1)) ∧
      |W x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) * sumA (caseIIA ψ x₀ c) u n x +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * sumB (caseIIB ψ x₀ c) u n x)| ≤
        C / u ^ (2 * n - 1) * eBi (u ^ (2 / 3 : ℝ) * x) ∧
      |deriv W x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) * (sumA (fun s => deriv (caseIIA ψ x₀ c s)) u n x +
            u ^ (4 / 3 : ℝ) * x * sumB (caseIIB ψ x₀ c) u n x) +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * (u ^ (2 / 3 : ℝ) * sumA (caseIIA ψ x₀ c) u n x +
            sumB (fun s => deriv (caseIIB ψ x₀ c s)) u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envBiD (u ^ (2 / 3 : ℝ) * x) := by
  have D := CaseIIData.of_caseII hI hIc h0 hx₀ hψ c n
  have hA := (dlmf_2_8_18 hI hIc h0 hx₀ hψ c (n - 1)).1
  have hA'' : ContinuousOn (deriv (deriv (caseIIA ψ x₀ c (n - 1)))) I :=
    ((hA.deriv_of_isOpen hI (m := ∞) (by simp)).deriv_of_isOpen hI (m := ∞) (by simp)).continuousOn
  have hV0' : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) I := by
    refine integrableOn_of_variation hI (Bf' := deriv (caseIIB ψ x₀ c 0))
      (fun v hv => hasDerivAt_of_contDiffOn hI (dlmf_2_8_18 hI hIc h0 hx₀ hψ c 0).2.1 hv)
      (fun v hv => ?_) hV0
    rw [(dlmf_2_8_18 hI hIc h0 hx₀ hψ c 0).2.2.1 v hv]
    simp [caseIIA]
  have hVn' := integrableOn_of_variation hI (Bf' := deriv (caseIIB ψ x₀ c (n - 1)))
    (fun v hv => hasDerivAt_of_contDiffOn hI (dlmf_2_8_18 hI hIc h0 hx₀ hψ c (n - 1)).2.1 hv)
    (dlmf_2_8_18 hI hIc h0 hx₀ hψ c (n - 1)).2.2.1 hVn
  obtain ⟨C, hC⟩ := D.dlmf_2_8_23 hn hI hIc ⟨0, h0⟩ hψ.continuousOn hA'' hV0' hVn'
  refine ⟨max C (decompC * C), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hp : 0 < u ^ (2 * n - 1) := pow_pos hu0 _
  obtain ⟨W, W', hW⟩ := hC u hu
  refine ⟨W, contDiffOn_of_ode hI (g := fun x => u ^ 2 * x + ψ x)
    ((contDiffOn_const.mul contDiffOn_id).add hψ) (fun x hx => (hW x hx).1)
    (fun x hx => (hW x hx).2.1), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hW x hx
  have hev : deriv W =ᶠ[𝓝 x] W' := by
    filter_upwards [hI.mem_nhds hx] with y hy using (hW y hy).1.deriv
  have hle : C / u ^ (2 * n - 1) ≤ max C (decompC * C) / u ^ (2 * n - 1) :=
    div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  obtain ⟨η₁, η₂, he, hη₁, hη₂⟩ := exists_decomp_Bi h3
  refine ⟨hev.deriv_eq.trans h2.deriv, ⟨η₁, η₂, by linear_combination he, ?_, ?_⟩, ?_, ?_⟩
  · exact hη₁.trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
  · exact hη₂.trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
  · exact h3.trans (mul_le_mul_of_nonneg_right hle (eBi_pos _).le)
  · rw [h1.deriv]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (envBiD_nonneg _))
    rw [mul_div_right_comm, mul_div_right_comm (max _ _)]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hu0 _).le

end Azurite.DLMF
