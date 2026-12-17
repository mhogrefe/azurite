/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8
public import Azurite.Texts.DLMF.Chapter6.Section2Sine
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-!
# DLMF §9.10: integrals of Airy functions — primitives and repeated integrals

The entire primitives `∫₀^z Ai`, `∫₀^z Bi` (`airyAiPrim`, `airyBiPrim`), the indefinite integrals
9.10.8–9.10.10 (valid for every solution of Airy's equation), and the repeated integrals
9.10.20–9.10.21.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Primitives -/

/-- `∫₀^z Ai(t) dt` (along the segment). -/
noncomputable def airyAiPrim (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, airyAi (z * s) * z

/-- `∫₀^z Bi(t) dt` (along the segment). -/
noncomputable def airyBiPrim (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, airyBi (z * s) * z

theorem hasDerivAt_airyAiPrim (z : ℂ) : HasDerivAt airyAiPrim (airyAi z) z := by
  obtain ⟨F, hF⟩ := differentiable_airyAi.isExactOn_univ
  have hF' : ∀ w, HasDerivAt F (airyAi w) w := fun w => hF w (mem_univ w)
  have heq : airyAiPrim = fun w => F w - F 0 := by
    funext w
    exact segment_eq_sub hF' differentiable_airyAi.continuous (fun _ _ => rfl) w
  rw [heq]
  exact (hF' z).sub_const _

theorem hasDerivAt_airyBiPrim (z : ℂ) : HasDerivAt airyBiPrim (airyBi z) z := by
  obtain ⟨F, hF⟩ := differentiable_airyBi.isExactOn_univ
  have hF' : ∀ w, HasDerivAt F (airyBi w) w := fun w => hF w (mem_univ w)
  have heq : airyBiPrim = fun w => F w - F 0 := by
    funext w
    exact segment_eq_sub hF' differentiable_airyBi.continuous (fun _ _ => rfl) w
  rw [heq]
  exact (hF' z).sub_const _

theorem airyAiPrim_zero : airyAiPrim 0 = 0 := by simp [airyAiPrim]
theorem airyBiPrim_zero : airyBiPrim 0 = 0 := by simp [airyBiPrim]

/-- On the real axis, `airyAiPrim x = ∫₀^x Ai`. -/
theorem airyAiPrim_ofReal (x : ℝ) : airyAiPrim x = ((∫ t in (0 : ℝ)..x, Airy.Ai t : ℝ) : ℂ) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => airyAiPrim t) (Airy.Ai t : ℂ) t :=
    fun t _ => by
      have := (hasDerivAt_airyAiPrim t).comp_ofReal
      rwa [airyAi_ofReal] at this
  rw [← intervalIntegral.integral_ofReal]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_ofReal.comp continuous_airyAi_real).intervalIntegrable 0 x)
  rw [ofReal_zero, airyAiPrim_zero, sub_zero] at this
  exact this.symm

theorem airyBiPrim_ofReal (x : ℝ) : airyBiPrim x = ((∫ t in (0 : ℝ)..x, Airy.Bi t : ℝ) : ℂ) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => airyBiPrim t) (Airy.Bi t : ℂ) t :=
    fun t _ => by
      have := (hasDerivAt_airyBiPrim t).comp_ofReal
      rwa [airyBi_ofReal] at this
  rw [← intervalIntegral.integral_ofReal]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_ofReal.comp continuous_airyBi_real).intervalIntegrable 0 x)
  rw [ofReal_zero, airyBiPrim_zero, sub_zero] at this
  exact this.symm

/-! ### §9.10(iii): other indefinite integrals -/

/-- **DLMF 9.10.8**: `∫ z w(z) dz = w′(z)` for every solution `w` of Airy's equation. -/
theorem dlmf_9_10_8 {w w' : ℂ → ℂ} (hw' : ∀ z, HasDerivAt w' (z * w z) z) (z : ℂ) :
    HasDerivAt w' (z * w z) z := hw' z

/-- **DLMF 9.10.9**: `∫ z² w(z) dz = z w′(z) − w(z)`. -/
theorem dlmf_9_10_9 {w w' : ℂ → ℂ} (hw : ∀ z, HasDerivAt w (w' z) z)
    (hw' : ∀ z, HasDerivAt w' (z * w z) z) (z : ℂ) :
    HasDerivAt (fun z => z * w' z - w z) (z ^ 2 * w z) z := by
  have := ((hasDerivAt_id z).mul (hw' z)).sub (hw z)
  exact this.congr_deriv (by simp only [id_eq]; ring)

/-- **DLMF 9.10.10**: `∫ z^{n+3} w(z) dz = z^{n+2}w′(z) − (n+2)z^{n+1}w(z) + (n+1)(n+2)∫ zⁿ w(z) dz`:
if `F` is a primitive of `zⁿ w`, the right side is a primitive of `z^{n+3} w`. -/
theorem dlmf_9_10_10 {w w' F : ℂ → ℂ} (hw : ∀ z, HasDerivAt w (w' z) z)
    (hw' : ∀ z, HasDerivAt w' (z * w z) z) (n : ℕ) (hF : ∀ z, HasDerivAt F (z ^ n * w z) z)
    (z : ℂ) :
    HasDerivAt (fun z => z ^ (n + 2) * w' z - (n + 2) * z ^ (n + 1) * w z + (n + 1) * (n + 2) * F z)
      (z ^ (n + 3) * w z) z := by
  have h1 := (hasDerivAt_pow (n + 2) z).mul (hw' z)
  have h2 := ((hasDerivAt_pow (n + 1) z).mul (hw z)).const_mul ((n : ℂ) + 2)
  have h3 := (hF z).const_mul (((n : ℂ) + 1) * (n + 2))
  have := (h1.sub h2).add h3
  convert this using 1
  · funext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  · simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    push_cast; ring

/-! ### §9.10(viii): repeated integrals -/

theorem repeated_integral_eq {f g' : ℝ → ℝ} (hf : Continuous f)
    (hg' : ∀ x, HasDerivAt g' (x * f x) x) (x : ℝ) :
    ∫ v in (0 : ℝ)..x, ∫ t in (0 : ℝ)..v, f t = x * (∫ t in (0 : ℝ)..x, f t) - g' x + g' 0 := by
  set I : ℝ → ℝ := fun v => ∫ t in (0 : ℝ)..v, f t with hI
  have hId : ∀ v, HasDerivAt I (f v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 v)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun v => (hId v).continuousAt
  have hL : ∀ v, HasDerivAt (fun v => ∫ s in (0 : ℝ)..v, I s) (I v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hIc.intervalIntegrable 0 v)
      hIc.aestronglyMeasurable.stronglyMeasurableAtFilter hIc.continuousAt
  have hR : ∀ v, HasDerivAt (fun v => v * I v - g' v + g' 0) (I v) v := fun v => by
    have := (((hasDerivAt_id v).mul (hId v)).sub (hg' v)).add_const (g' 0)
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have hD : ∀ v, HasDerivAt (fun v => (∫ s in (0 : ℝ)..v, I s) - (v * I v - g' v + g' 0)) 0 v :=
    fun v => ((hL v).sub (hR v)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun v => (hD v).differentiableAt)
    (fun v => (hD v).deriv) x 0
  simp only [intervalIntegral.integral_same, hI, mul_zero, zero_sub, sub_self, neg_add_cancel]
    at hconst
  have h := sub_eq_zero.1 hconst
  simp only [hI]
  exact h

/-- **DLMF 9.10.20**: `∫₀^x ∫₀^v Ai(t) dt dv = x ∫₀^x Ai(t) dt − Ai′(x) + Ai′(0)`. -/
theorem dlmf_9_10_20 (x : ℝ) :
    ∫ v in (0 : ℝ)..x, ∫ t in (0 : ℝ)..v, Airy.Ai t =
      x * (∫ t in (0 : ℝ)..x, Airy.Ai t) - Airy.AiD x + Airy.AiD 0 :=
  repeated_integral_eq continuous_airyAi_real Airy.hasDerivAt_AiD x

/-- **DLMF 9.10.21**: `∫₀^x ∫₀^v Bi(t) dt dv = x ∫₀^x Bi(t) dt − Bi′(x) + Bi′(0)`. -/
theorem dlmf_9_10_21 (x : ℝ) :
    ∫ v in (0 : ℝ)..x, ∫ t in (0 : ℝ)..v, Airy.Bi t =
      x * (∫ t in (0 : ℝ)..x, Airy.Bi t) - Airy.BiD x + Airy.BiD 0 :=
  repeated_integral_eq continuous_airyBi_real Airy.hasDerivAt_BiD x

end Azurite.DLMF
