/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section43KLAsymp
public import Azurite.Texts.DLMF.Chapter1.Section14Inversion

@[expose] public section

/-!
# DLMF §10.43(v): the Kontorovich–Lebedev transform (10.43.30–10.43.32)

`klTransform g y = (2y/π²)sinh(πy)∫₀^∞ g(x)x^{−1}K_{iy}(x)dx` (**10.43.30**). The inversion **10.43.31** holds
at every `x > 0` near which `g` has bounded variation, with value `½(g(x+) + g(x−))`, whenever
`∫₀^∞ |g(x)|x^{−1}(1 + x)^{1/2}dx < ∞` (`kontorovich_lebedev`). The integral in 10.43.31 is `lim_{Y→∞} ∫₀^Y`.
Proof: `∫₀^Y f(y)K_{iy}(x)dy = ∫₀^∞ g(ξ)ξ^{−1}klS Y x ξ dξ` (Fubini); the kernel is the Dirichlet kernel in
`ln(ξ/x)` up to an error that tends to `0` boundedly; Fourier's theorem 1.14.3 in the variable `ln ξ`.

DLMF's two sets of conditions follow:
* `dlmf_10_43_31_b`: `g` of bounded variation on compact intervals, and the integrals **10.43.32** converge
  absolutely (the logarithm is not needed for the inversion);
* `dlmf_10_43_31_a`: `x^{−1}g(x)` is `C¹`, and `xg(x)`, `x d(x^{−1}g(x))/dx` are absolutely integrable.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 10.43.30**: the Kontorovich–Lebedev transform. -/
noncomputable def klTransform (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  2 * y / π ^ 2 * (Real.sinh (π * y) : ℝ) * ∫ x in Ioi (0 : ℝ), g x / x * besselK (I * y) x

theorem dlmf_10_43_30 (g : ℝ → ℂ) (y : ℝ) : klTransform g y =
    2 * y / π ^ 2 * (Real.sinh (π * y) : ℝ) * ∫ x in Ioi (0 : ℝ), g x / x * besselK (I * y) x := rfl

/-! ### Measurability -/

theorem stronglyMeasurable_besselK_line :
    AEStronglyMeasurable (fun p : ℝ × ℝ => besselK (I * p.1) p.2)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous fun q : (ℝ × ℝ) × ℝ => cexp (-((q.1.2 : ℂ) * Real.cosh q.2) - I * q.1.1 * q.2) := by
    fun_prop
  have h1 : StronglyMeasurable fun p : ℝ × ℝ =>
      ∫ t : ℝ, cexp (-((p.2 : ℂ) * Real.cosh t) - I * p.1 * t) :=
    hc.stronglyMeasurable.integral_prod_right'
      (f := fun q : (ℝ × ℝ) × ℝ => cexp (-((q.1.2 : ℂ) * Real.cosh q.2) - I * q.1.1 * q.2))
  refine (h1.const_mul (1 / 2 : ℂ)).aestronglyMeasurable.congr ?_
  have h2 : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))), p.2 ∈ Ioi (0 : ℝ) := by
    have h3 : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
        ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi 0) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h3]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp using hp.2
  filter_upwards [h2] with p hp
  exact (besselK_eq_integral (I * p.1) (w := (p.2 : ℂ)) (by simpa using hp)).symm

/-! ### Fubini -/

/-- `f(y)K_{iy}(x)` as an integral. -/
theorem klTransform_mul (g : ℝ → ℂ) (y : ℝ) {x : ℝ} :
    klTransform g y * besselK (I * y) x =
      2 / π * ∫ ξ in Ioi (0 : ℝ), g ξ / ξ * (klK (I * y) x * klK (-(I * y)) ξ) := by
  have e : ∀ ξ ∈ Ioi (0 : ℝ), g ξ / ξ * (klK (I * y) x * klK (-(I * y)) ξ) =
      ((y * Real.sinh (π * y) / π : ℝ) : ℂ) * besselK (I * y) x * (g ξ / ξ * besselK (I * y) ξ) := fun ξ hξ => by
    rw [klK_mul_klK_neg y hξ]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, klTransform]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

theorem kl_fubini {g : ℝ → ℂ} (hg : IntegrableOn (fun ξ : ℝ => (√(1 + ξ) : ℝ) * (g ξ / ξ)) (Ioi 0)) {x : ℝ}
    (hx : 0 < x) {Y : ℝ} (hY : 0 ≤ Y) :
    IntegrableOn (fun ξ : ℝ => g ξ / ξ * klS Y x ξ) (Ioi 0) ∧
    ∫ y in (0 : ℝ)..Y, klTransform g y * besselK (I * y) x = ∫ ξ in Ioi (0 : ℝ), g ξ / ξ * klS Y x ξ := by
  set F : ℝ → ℝ → ℂ := fun y ξ => g ξ / ξ * (klK (I * y) x * klK (-(I * y)) ξ) with hF
  set C := Real.exp 1 * π with hC
  have hC0 : 0 < C := by positivity
  have hqm : AEStronglyMeasurable (fun ξ : ℝ => g ξ / ξ) (volume.restrict (Ioi 0)) := by
    have h1 : AEStronglyMeasurable (fun ξ : ℝ => (((√(1 + ξ))⁻¹ : ℝ) : ℂ) * ((√(1 + ξ) : ℝ) * (g ξ / ξ)))
        (volume.restrict (Ioi 0)) :=
      (by fun_prop : Measurable fun ξ : ℝ => (((√(1 + ξ))⁻¹ : ℝ) : ℂ)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ0 : (0 : ℝ) < ξ := hξ
    have : ((√(1 + ξ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne'
    push_cast; field_simp
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 Y)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (C * √(1 + x) * C) * ‖((√(1 + p.2) : ℝ) : ℂ) * (g p.2 / p.2)‖)
        ((volume.restrict (Ioc 0 Y)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h1 : Integrable (fun _ : ℝ => C * √(1 + x) * C) (volume.restrict (Ioc 0 Y)) := by
        rw [← IntegrableOn]; exact integrableOn_const (by simp)
      exact h1.mul_prod hg.norm
    refine hdom.mono' ?_ ?_
    · have hac : (volume.restrict (Ioc 0 Y)).prod (volume.restrict (Ioi (0 : ℝ))) ≤
          (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) :=
        Measure.prod_mono Measure.restrict_le_self le_rfl
      have m1 := stronglyMeasurable_besselK_line.mono_measure hac
      have m2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((p.1 * Real.sinh (π * p.1) / π : ℝ) : ℂ) *
          besselK (I * p.1) x) ((volume.restrict (Ioc 0 Y)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hKc : Continuous fun y : ℝ => besselK (I * y) x :=
          (besselK_entire_nu (ofReal_ne_zero.2 hx.ne')).continuous.comp (by fun_prop)
        exact ((by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1 * Real.sinh (π * p.1) / π : ℝ) : ℂ)).mul
          (hKc.comp continuous_fst)).aestronglyMeasurable
      refine (hqm.comp_snd.mul (m2.mul m1)).congr ?_
      have h2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 Y)).prod (volume.restrict (Ioi (0 : ℝ)))),
          p.2 ∈ Ioi (0 : ℝ) := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp using hp.2
      filter_upwards [h2] with p hp
      simp only [Function.uncurry, hF, Pi.mul_apply]
      rw [klK_mul_klK_neg p.1 hp]; ring
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
      have h1 := (norm_klK_line_le p.1 hx).1
      have h2 := (norm_klK_line_le (-p.1) hp.2).1
      rw [show I * ((-p.1 : ℝ) : ℂ) = -(I * p.1) by push_cast; ring] at h2
      simp only [Function.uncurry, hF]
      rw [norm_mul, norm_mul, norm_mul _ (g p.2 / p.2), norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc _ ≤ ‖g p.2 / (p.2 : ℂ)‖ * ((C * √(1 + x)) * (C * √(1 + p.2))) := by gcongr
        _ = _ := by ring
  have hin : ∀ ξ : ℝ, 2 / π * ∫ y in Ioc (0 : ℝ) Y, F y ξ = g ξ / ξ * klS Y x ξ := fun ξ => by
    simp only [hF]
    rw [integral_const_mul, klS, intervalIntegral.integral_of_le hY]; ring
  constructor
  · exact ((hFi.integral_prod_right).const_mul (2 / π : ℂ)).congr (Eventually.of_forall hin)
  · rw [intervalIntegral.integral_of_le hY]
    simp only [klTransform_mul]
    rw [integral_const_mul]
    have hsw := integral_integral_swap hFi
    simp only [hF] at hsw
    rw [hsw, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hin)

/-! ### The Dirichlet kernel in `ln ξ` -/

theorem tendsto_dirichlet_log {g : ℝ → ℂ} (hg : IntegrableOn (fun ξ : ℝ => g ξ / ξ) (Ioi 0)) {x δ : ℝ}
    (hδ : 0 < δ) (hδx : δ < x) (hbv : BoundedVariationOn g (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto g (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto g (𝓝[<] x) (𝓝 Lm)) :
    (∀ Y : ℝ, IntegrableOn (fun ξ : ℝ => g ξ / ξ *
      ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)) (Ioi 0)) ∧
    Tendsto (fun Y : ℝ => ∫ ξ in Ioi (0 : ℝ), g ξ / ξ *
      ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)) atTop (𝓝 ((Lp + Lm) / 2)) := by
  have hx : 0 < x := hδ.trans hδx
  constructor
  · intro Y
    refine Integrable.mul_bdd (c := 1 / π * |Y|) hg ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (by fun_prop : Measurable fun ξ : ℝ =>
        ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)).aestronglyMeasurable
    · rw [norm_real, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / π)]
      gcongr
      exact abs_sinc_le Y _
  set φ : ℝ → ℝ := fun v => x * Real.exp v with hφ
  have hφd : ∀ v ∈ (univ : Set ℝ), HasDerivWithinAt φ (x * Real.exp v) univ v := fun v _ =>
    ((Real.hasDerivAt_exp v).const_mul x).hasDerivWithinAt
  have hφi : InjOn φ univ := fun a _ b _ h => Real.exp_injective (mul_left_cancel₀ hx.ne' h)
  have himg : φ '' univ = Ioi 0 := by
    ext ξ; constructor
    · rintro ⟨v, -, rfl⟩; exact mul_pos hx (Real.exp_pos v)
    · intro hξ
      have hξ0 : (0 : ℝ) < ξ := hξ
      exact ⟨Real.log (ξ / x), mem_univ _, by
        simp only [hφ]; rw [Real.exp_log (by positivity)]; field_simp⟩
  set h : ℝ → ℂ := fun v => g (φ v) with hh
  have hφ0 : ∀ v, 0 < φ v := fun v => mul_pos hx (Real.exp_pos v)
  have hmono : Monotone φ := fun a b hab => by simp only [hφ]; gcongr
  have hhi : Integrable h := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hφd hφi
      (fun ξ : ℝ => g ξ / ξ)).1 (by rw [himg]; exact hg)
    rw [integrableOn_univ] at h1
    refine h1.congr (Eventually.of_forall fun v => ?_)
    have h0 : (φ v : ℂ) ≠ 0 := ofReal_ne_zero.2 (hφ0 v).ne'
    simp only [hh]
    rw [show x * Real.exp v = φ v from rfl, abs_of_pos (hφ0 v), real_smul]; field_simp
  -- bounded variation
  set η := min (Real.log ((x + δ) / x)) (-Real.log ((x - δ) / x)) with hη
  have hη0 : 0 < η := by
    refine lt_min (Real.log_pos ?_) (neg_pos.2 (Real.log_neg (by apply div_pos <;> linarith) ?_))
    · rw [lt_div_iff₀ hx]; linarith
    · rw [div_lt_one hx]; linarith
  have hmaps : MapsTo φ (Icc (0 - η) (0 + η)) (Icc (x - δ) (x + δ)) := fun v hv => by
    have h1 : v ≤ Real.log ((x + δ) / x) := by
      have := min_le_left (Real.log ((x + δ) / x)) (-Real.log ((x - δ) / x))
      linarith [hv.2]
    have h2 : Real.log ((x - δ) / x) ≤ v := by
      have := min_le_right (Real.log ((x + δ) / x)) (-Real.log ((x - δ) / x))
      linarith [hv.1]
    have e1 := Real.exp_le_exp.2 h1
    have e2 := Real.exp_le_exp.2 h2
    rw [Real.exp_log (by positivity), le_div_iff₀ hx] at e1
    rw [Real.exp_log (by apply div_pos <;> linarith), div_le_iff₀ hx] at e2
    exact ⟨by simp only [hφ]; linarith, by simp only [hφ]; linarith⟩
  have hhbv : BoundedVariationOn h (Icc (0 - η) (0 + η)) :=
    ne_top_of_le_ne_top hbv (eVariationOn.comp_le_of_monotoneOn g φ (hmono.monotoneOn _) hmaps)
  have hφc : Tendsto φ (𝓝 0) (𝓝 x) := by
    have : Continuous φ := by simp only [hφ]; fun_prop
    simpa [hφ] using this.tendsto 0
  have hsm : StrictMono φ := hmono.strictMono_of_injective (by simpa using hφi)
  have hφz : φ 0 = x := by simp [hφ]
  have hhp : Tendsto h (𝓝[>] 0) (𝓝 Lp) := hp.comp (tendsto_nhdsWithin_iff.2
    ⟨hφc.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have := hsm (show (0 : ℝ) < v from hv); rw [hφz] at this; exact this⟩)
  have hhm : Tendsto h (𝓝[<] 0) (𝓝 Lm) := hm.comp (tendsto_nhdsWithin_iff.2
    ⟨hφc.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have := hsm (show v < (0 : ℝ) from hv); rw [hφz] at this; exact this⟩)
  refine (dlmf_1_14_3 hhi hη0 hhbv hhp hhm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [partial_inverse_eq hhi 0 hY, ← integral_const_mul, ← himg,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hφd hφi, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h0 : (φ v : ℂ) ≠ 0 := ofReal_ne_zero.2 (hφ0 v).ne'
  have hl : Real.log (φ v / x) = v := by
    simp only [hφ]; rw [mul_div_cancel_left₀ _ hx.ne', Real.log_exp]
  simp only [hh, zero_add]
  rw [show x * Real.exp v = φ v from rfl, abs_of_pos (hφ0 v), real_smul, hl]
  push_cast
  field_simp

/-! ### The inversion theorem -/

/-- The error in replacing the kernel by the Dirichlet kernel. -/
theorem kl_error {g : ℝ → ℂ} (hg : IntegrableOn (fun ξ : ℝ => (√(1 + ξ) : ℝ) * (g ξ / ξ)) (Ioi 0)) {x : ℝ}
    (hx : 0 < x) (hD : ∀ Y : ℝ, IntegrableOn (fun ξ : ℝ => g ξ / ξ *
      ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)) (Ioi 0)) :
    Tendsto (fun Y : ℝ => ∫ ξ in Ioi (0 : ℝ), g ξ / ξ * (klS Y x ξ -
      ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_klS_asymp (x := x) (a := x / 2) (b := 2 * x) (by positivity) (by linarith)
    (by linarith)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_klS_le hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C := C₁ + C₂ * (2 * (1 + x) / x + (2 + 1 / x)) + 1 / Real.log 2 with hCd
  have hne : ∀ᵐ ξ : ℝ ∂(volume.restrict (Ioi 0)), ξ ≠ x := ae_restrict_of_ae (by simp [ae_iff])
  have hbound : ∀ Y : ℝ, 4 ≤ Y → ∀ ξ : ℝ, 0 < ξ → ξ ≠ x → ‖klS Y x ξ -
      ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)‖ ≤ C * √(1 + ξ) :=
    fun Y hY ξ hξ hneq => by
      have hs1 : 1 ≤ √(1 + ξ) := by rw [Real.one_le_sqrt]; linarith
      have p1 : 0 ≤ C₂ * (2 * (1 + x) / x + (2 + 1 / x)) := by positivity
      have p2 : 0 ≤ 1 / Real.log 2 := by positivity
      have hd : 0 < |ξ - x| := abs_pos.2 (sub_ne_zero.2 hneq)
      -- away from `x`
      have far : 1 + ξ ≤ (2 * (1 + x) / x + (2 + 1 / x)) * |ξ - x| → Real.log 2 ≤ |Real.log (ξ / x)| →
          ‖klS Y x ξ - ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)‖ ≤
            C * √(1 + ξ) := fun f1 f2 => by
        have q1 := h₂ Y ξ hξ hneq
        have q2 : (1 + ξ) * √(1 + ξ) / |ξ - x| ≤ (2 * (1 + x) / x + (2 + 1 / x)) * √(1 + ξ) := by
          rw [div_le_iff₀ hd]
          calc _ ≤ (2 * (1 + x) / x + (2 + 1 / x)) * |ξ - x| * √(1 + ξ) := by gcongr
            _ = _ := by ring
        have q3 : ‖((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)‖ ≤
            1 / Real.log 2 := by
          rw [norm_real, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / π), norm_div, Real.norm_eq_abs,
            Real.norm_eq_abs]
          have a1 : 1 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
          calc _ ≤ 1 * (1 / Real.log 2) := by
                gcongr
                exact Real.abs_sin_le_one _
            _ = _ := one_mul _
        calc _ ≤ C₂ * ((2 * (1 + x) / x + (2 + 1 / x)) * √(1 + ξ)) + 1 / Real.log 2 :=
              (norm_sub_le _ _).trans (add_le_add (q1.trans (by gcongr)) q3)
          _ ≤ (C₁ + C₂ * (2 * (1 + x) / x + (2 + 1 / x)) + 1 / Real.log 2) * √(1 + ξ) := by nlinarith
      rcases lt_or_ge ξ (x / 2) with h | h
      · refine far ?_ ?_
        · have e : |ξ - x| = x - ξ := by rw [abs_of_neg (by linarith)]; ring
          rw [e]
          have k1 : 2 * (1 + x) / x * (x / 2) = 1 + x := by field_simp
          have k2 : 0 ≤ 2 * (1 + x) / x := by positivity
          have k3 : 0 ≤ 2 + 1 / x := by positivity
          nlinarith
        · have k : Real.log (ξ / x) ≤ -Real.log 2 := by
            rw [← Real.log_inv]
            exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hx]; linarith)
          rw [abs_of_neg (by linarith)]; linarith
      rcases le_or_gt ξ (2 * x) with h' | h'
      · refine (h₁ Y hY ξ ⟨h, h'⟩ hneq).1.trans ?_
        rw [hCd]; nlinarith
      · refine far ?_ ?_
        · have e : |ξ - x| = ξ - x := abs_of_pos (by linarith)
          rw [e]
          have k1 : 1 / x * x = 1 := by field_simp
          have k2 : 0 ≤ 2 * (1 + x) / x := by positivity
          have k3 : 0 ≤ 1 / x := by positivity
          nlinarith
        · have k : Real.log 2 ≤ Real.log (ξ / x) :=
            Real.log_le_log two_pos (by rw [le_div_iff₀ hx]; linarith)
          rw [abs_of_pos (by linarith)]; exact k
  have hlim : ∀ ξ : ℝ, 0 < ξ → ξ ≠ x → Tendsto (fun Y : ℝ => klS Y x ξ -
      ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)) atTop (𝓝 0) :=
    fun ξ hξ hneq => by
      obtain ⟨C₃, hC₃, h₃⟩ := exists_klS_asymp (x := x) (a := min ξ x) (b := max ξ x) (lt_min hξ hx)
        (min_le_right _ _) (le_max_right _ _)
      have hd : 0 < |ξ - x| := abs_pos.2 (sub_ne_zero.2 hneq)
      have hz : Tendsto (fun Y : ℝ => C₃ / Real.log Y / |ξ - x|) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := C₃)).div_atTop Real.tendsto_log_atTop
        simpa using this.div_const |ξ - x|
      refine squeeze_zero_norm' ?_ hz
      filter_upwards [eventually_ge_atTop 4] with Y hY
      rw [le_div_iff₀ hd]
      exact (h₃ Y hY ξ ⟨min_le_left _ _, le_max_left _ _⟩ hneq).2
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun Y ξ => g ξ / ξ * (klS Y x ξ -
      ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)))
    (f := fun _ => (0 : ℂ)) (l := atTop) (fun ξ => C * ‖((√(1 + ξ) : ℝ) : ℂ) * (g ξ / ξ)‖) ?_ ?_
    (hg.norm.const_mul C) ?_
  · simpa using h
  · filter_upwards [eventually_ge_atTop 0] with Y hY
    refine ((kl_fubini hg hx hY).1.sub (hD Y)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.sub_apply]; ring
  · filter_upwards [eventually_ge_atTop 4] with Y hY
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with ξ hξ hneq
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ ‖g ξ / (ξ : ℂ)‖ * (C * √(1 + ξ)) := by gcongr; exact hbound Y hY ξ hξ hneq
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with ξ hξ hneq
    have := (hlim ξ hξ hneq).const_mul (g ξ / ξ)
    rwa [mul_zero] at this

/-- **The Kontorovich–Lebedev inversion**: if `∫₀^∞ |g(x)|x^{−1}(1 + x)^{1/2}dx < ∞` and `g` has bounded variation
near `x > 0`, then `∫₀^∞ f(y)K_{iy}(x)dy = ½(g(x+) + g(x−))`, `f = klTransform g`. -/
theorem kontorovich_lebedev {g : ℝ → ℂ}
    (hg : IntegrableOn (fun ξ : ℝ => (√(1 + ξ) : ℝ) * (g ξ / ξ)) (Ioi 0)) {x δ : ℝ} (hδ : 0 < δ) (hδx : δ < x)
    (hbv : BoundedVariationOn g (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto g (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto g (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun Y : ℝ => ∫ y in (0 : ℝ)..Y, klTransform g y * besselK (I * y) x) atTop
      (𝓝 ((Lp + Lm) / 2)) := by
  have hx : 0 < x := hδ.trans hδx
  have hq : IntegrableOn (fun ξ : ℝ => g ξ / ξ) (Ioi 0) := by
    have h1 : IntegrableOn (fun ξ : ℝ => (((√(1 + ξ))⁻¹ : ℝ) : ℂ) * ((√(1 + ξ) : ℝ) * (g ξ / ξ))) (Ioi 0) := by
      refine Integrable.bdd_mul (c := 1) hg
        (by fun_prop : Measurable fun ξ : ℝ => (((√(1 + ξ))⁻¹ : ℝ) : ℂ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξ0 : (0 : ℝ) < ξ := hξ
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith)
    refine h1.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    have hξ0 : (0 : ℝ) < ξ := hξ
    have : ((√(1 + ξ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne'
    simp only
    push_cast; field_simp
  obtain ⟨hD, hlim⟩ := tendsto_dirichlet_log hq hδ hδx hbv hp hm
  have h := (kl_error hg hx hD).add hlim
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with Y hY
  obtain ⟨i1, e1⟩ := kl_fubini hg hx hY
  rw [e1, ← integral_add ((i1.sub (hD Y)).congr (Eventually.of_forall fun ξ => by
    simp only [Pi.sub_apply]; ring)) (hD Y)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only; ring)

/-! ### DLMF's conditions -/

/-- **DLMF 10.43.31** under condition (b): `g` is of bounded variation on every compact interval in `(0, ∞)` (and
has the one-sided limits `Lp`, `Lm` at `x`), and the integrals **10.43.32**, `∫₀^{1/2} (g(x)/x) ln(1/x)dx` and
`∫_{1/2}^∞ |g(x)|x^{−1/2}dx`, converge absolutely. -/
theorem dlmf_10_43_31_b {g : ℝ → ℂ} (hbv : ∀ a b : ℝ, 0 < a → BoundedVariationOn g (Icc a b))
    (h0 : IntegrableOn (fun x : ℝ => g x / x * (Real.log (1 / x) : ℝ)) (Ioc 0 (1 / 2)))
    (h1 : IntegrableOn (fun x : ℝ => g x / (√x : ℝ)) (Ioi (1 / 2))) {x : ℝ} (hx : 0 < x) {Lp Lm : ℂ}
    (hp : Tendsto g (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto g (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun Y : ℝ => ∫ y in (0 : ℝ)..Y, klTransform g y * besselK (I * y) x) atTop
      (𝓝 ((Lp + Lm) / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have i0 : IntegrableOn (fun ξ : ℝ => (√(1 + ξ) : ℝ) * (g ξ / ξ)) (Ioc 0 (1 / 2)) := by
    have hl : ∀ ξ ∈ Ioc (0 : ℝ) (1 / 2), Real.log 2 ≤ Real.log (1 / ξ) := fun ξ hξ =>
      Real.log_le_log two_pos (by rw [le_div_iff₀ hξ.1]; linarith [hξ.2])
    have h2 : IntegrableOn (fun ξ : ℝ => ((√(1 + ξ) / Real.log (1 / ξ) : ℝ) : ℂ) *
        (g ξ / ξ * (Real.log (1 / ξ) : ℝ))) (Ioc 0 (1 / 2)) := by
      refine Integrable.bdd_mul (c := 2 / Real.log 2) h0
        (by fun_prop : Measurable fun ξ : ℝ => ((√(1 + ξ) / Real.log (1 / ξ) : ℝ) : ℂ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      have h3 := hl ξ hξ
      have h4 : √(1 + ξ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [hξ.2]
      rw [norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith))]
      gcongr
    refine h2.congr_fun (fun ξ hξ => ?_) measurableSet_Ioc
    have h3 : ((Real.log (1 / ξ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hlog2.trans_le (hl ξ hξ)).ne'
    simp only
    rw [ofReal_div]
    generalize ((Real.log (1 / ξ) : ℝ) : ℂ) = L at h3 ⊢
    field_simp
  have i1 : IntegrableOn (fun ξ : ℝ => (√(1 + ξ) : ℝ) * (g ξ / ξ)) (Ioi (1 / 2)) := by
    have h2 : IntegrableOn (fun ξ : ℝ => ((√(1 + ξ) / √ξ : ℝ) : ℂ) * (g ξ / (√ξ : ℝ))) (Ioi (1 / 2)) := by
      refine Integrable.bdd_mul (c := 2) h1
        (by fun_prop : Measurable fun ξ : ℝ => ((√(1 + ξ) / √ξ : ℝ) : ℂ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξ' : (1 / 2 : ℝ) < ξ := hξ
      have hs : 0 < √ξ := Real.sqrt_pos.2 (by linarith)
      rw [norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ hs,
        show (2 : ℝ) * √ξ = √(2 ^ 2 * ξ) by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    refine h2.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    have hξ' : (1 / 2 : ℝ) < ξ := hξ
    have hs : ((√ξ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne'
    have hs2 : (ξ : ℂ) = (√ξ : ℝ) * (√ξ : ℝ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by linarith)]
    simp only
    rw [ofReal_div, hs2]
    field_simp
  have hg := i0.union i1
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num)] at hg
  exact kontorovich_lebedev hg (δ := x / 2) (by positivity) (by linarith) (hbv _ _ (by linarith)) hp hm

/-- **DLMF 10.43.31** under condition (b), at a point of continuity of `g`. -/
theorem dlmf_10_43_31_b_continuousAt {g : ℝ → ℂ} (hbv : ∀ a b : ℝ, 0 < a → BoundedVariationOn g (Icc a b))
    (h0 : IntegrableOn (fun x : ℝ => g x / x * (Real.log (1 / x) : ℝ)) (Ioc 0 (1 / 2)))
    (h1 : IntegrableOn (fun x : ℝ => g x / (√x : ℝ)) (Ioi (1 / 2))) {x : ℝ} (hx : 0 < x)
    (hc : ContinuousAt g x) :
    Tendsto (fun Y : ℝ => ∫ y in (0 : ℝ)..Y, klTransform g y * besselK (I * y) x) atTop (𝓝 (g x)) := by
  have h := dlmf_10_43_31_b hbv h0 h1 hx (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [add_self_div_two] at h

/-- If `x q′(x)` is integrable on `(0, 1]` then so is `q`. -/
theorem integrableOn_of_mul_deriv {q q' : ℝ → ℂ} (hd : ∀ x : ℝ, 0 < x → HasDerivAt q (q' x) x)
    (hc : ContinuousOn q' (Ioi 0)) (h : IntegrableOn (fun x : ℝ => (x : ℂ) * q' x) (Ioi 0)) :
    IntegrableOn q (Ioc 0 1) := by
  have hqc : ContinuousOn q (Ioi 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hnc : ContinuousOn (fun x => ‖q' x‖) (Ioi 0) := hc.norm
  have hsub : ∀ ε : ℝ, 0 < ε → uIcc ε 1 ⊆ Ioi (0 : ℝ) := fun ε hε t ht =>
    (lt_min hε one_pos).trans_le ht.1
  set J := ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) * q' x‖ with hJ
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := ‖q 1‖ + J)
    (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (l := atTop) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => ?_)
  · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ((hqc.mono fun t (ht : t ∈ Icc (1 / ((n : ℝ) + 1)) 1) => hε.trans_le ht.1).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  set ε := 1 / ((n : ℝ) + 1) with hεd
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεd, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set Q : ℝ → ℝ := fun t => ‖q 1‖ + ∫ s in t..1, ‖q' s‖ with hQ
  have hii : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun s => ‖q' s‖) volume a b := fun a b ha hb => by
    refine (hnc.mono fun t ht => ?_).intervalIntegrable
    exact (lt_min ha hb).trans_le (show t ∈ Icc (min a b) (max a b) from ht).1
  have hQd : ∀ t : ℝ, 0 < t → HasDerivAt Q (-‖q' t‖) t := fun t ht => by
    have h1 := intervalIntegral.integral_hasDerivAt_left (hii t 1 ht one_pos)
      (hnc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hnc.continuousAt (Ioi_mem_nhds ht))
    exact h1.const_add _
  have hle : ∀ t ∈ Ioc ε 1, ‖q t‖ ≤ Q t := fun t ht => by
    have ht0 : 0 < t := hε.trans ht.1
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 1) (f := q) (f' := q')
      (fun s hs => hd s (hsub t ht0 hs)) ((hc.mono (hsub t ht0)).intervalIntegrable)
    have h2 := intervalIntegral.norm_integral_le_integral_norm (f := q') (μ := volume) ht.2
    rw [h1] at h2
    have h3 := norm_sub_norm_le (q t) (q 1)
    rw [norm_sub_rev] at h3
    simp only [hQ]; linarith
  have hQc : ContinuousOn Q (Ioi 0) := fun t ht => (hQd t ht).continuousAt.continuousWithinAt
  have hPd : ∀ t ∈ uIcc ε 1, HasDerivAt (fun t => t * Q t) (Q t - t * ‖q' t‖) t := fun t ht =>
    ((hasDerivAt_id' t).mul (hQd t (hsub ε hε ht))).congr_deriv (by ring)
  have iQ : IntervalIntegrable Q volume ε 1 := (hQc.mono (hsub ε hε)).intervalIntegrable
  have iT : IntervalIntegrable (fun t => t * ‖q' t‖) volume ε 1 :=
    ((continuousOn_id.mul hnc).mono (hsub ε hε)).intervalIntegrable
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hPd (iQ.sub iT)
  rw [intervalIntegral.integral_sub iQ iT] at h4
  have h5 : ∫ t in ε..1, t * ‖q' t‖ ≤ J := by
    rw [intervalIntegral.integral_of_le hε1, hJ]
    have e : ∫ t in Ioc ε 1, t * ‖q' t‖ = ∫ t in Ioc ε 1, ‖(t : ℂ) * q' t‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (hε.le.trans ht.1.le)]
    rw [e]
    exact setIntegral_mono_set h.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun t (ht : t ∈ Ioc ε 1) => hε.trans ht.1)
  have h6 : 0 ≤ ε * Q ε := by
    have : 0 ≤ ∫ s in ε..1, ‖q' s‖ := intervalIntegral.integral_nonneg hε1 fun _ _ => norm_nonneg _
    simp only [hQ]; positivity
  have h7 : Q 1 = ‖q 1‖ := by simp [hQ]
  have h8 : ∫ t in Ioc ε 1, ‖q t‖ ≤ ∫ t in ε..1, Q t := by
    rw [intervalIntegral.integral_of_le hε1]
    refine setIntegral_mono_on ?_ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε1).1 iQ) measurableSet_Ioc hle
    exact ((hqc.norm.mono fun t (ht : t ∈ Icc ε 1) => hε.trans_le ht.1).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [h7] at h4
  linarith

/-- **DLMF 10.43.31** under condition (a): on `(0, ∞)`, `x^{−1}g(x)` is continuously differentiable (derivative
`q'`), and `xg(x)`, `x d(x^{−1}g(x))/dx` are absolutely integrable. -/
theorem dlmf_10_43_31_a {g q' : ℝ → ℂ} (hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => g x / x) (q' x) x)
    (hc : ContinuousOn q' (Ioi 0)) (h1 : IntegrableOn (fun x : ℝ => (x : ℂ) * g x) (Ioi 0))
    (h2 : IntegrableOn (fun x : ℝ => (x : ℂ) * q' x) (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun Y : ℝ => ∫ y in (0 : ℝ)..Y, klTransform g y * besselK (I * y) x) atTop (𝓝 (g x)) := by
  set q : ℝ → ℂ := fun x => g x / x with hq
  have hsm : Measurable fun ξ : ℝ => ((√(1 + ξ) : ℝ) : ℂ) := by fun_prop
  have i0 : IntegrableOn (fun ξ : ℝ => (√(1 + ξ) : ℝ) * (g ξ / ξ)) (Ioc 0 1) := by
    refine Integrable.bdd_mul (c := 2) (integrableOn_of_mul_deriv hd hc h2) hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]
    linarith [hξ.2]
  have i1 : IntegrableOn (fun ξ : ℝ => (√(1 + ξ) : ℝ) * (g ξ / ξ)) (Ioi 1) := by
    have h3 : IntegrableOn (fun ξ : ℝ => ((√(1 + ξ) / ξ ^ 2 : ℝ) : ℂ) * ((ξ : ℂ) * g ξ)) (Ioi 1) := by
      refine Integrable.bdd_mul (c := 2) (h1.mono_set (Ioi_subset_Ioi zero_le_one))
        (by fun_prop : Measurable fun ξ : ℝ => ((√(1 + ξ) / ξ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξ' : (1 : ℝ) < ξ := hξ
      rw [norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      nlinarith [mul_pos (sub_pos.2 hξ') (sub_pos.2 hξ'), sq_nonneg (ξ ^ 2 - 1)]
    refine h3.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    have hξ' : (1 : ℝ) < ξ := hξ
    have hξc : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    simp only
    push_cast; field_simp
  have hg := i0.union i1
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hg
  -- `g` is `C¹`
  have hgd : ∀ t : ℝ, 0 < t → HasDerivAt g (q t + t * q' t) t := fun t ht => by
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * q t) (1 * q t + t * q' t) t :=
      (ofRealCLM.hasDerivAt (x := t)).mul (hd t ht)
    rw [one_mul] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hs)
    simp only [hq]; field_simp
  have hgc : ContinuousOn (fun t : ℝ => q t + t * q' t) (Ioi 0) :=
    (show ContinuousOn q (Ioi 0) from fun t ht => (hd t ht).continuousAt.continuousWithinAt).add
      (continuous_ofReal.continuousOn.mul hc)
  have hsub : Icc (x - x / 2) (x + x / 2) ⊆ Ioi 0 := fun t ht => by
    have := ht.1; change 0 < t; linarith
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgc.mono hsub)
  have hlip : LipschitzOnWith (Real.toNNReal B) g (Icc (x - x / 2) (x + x / 2)) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hgd t (hsub ht)).hasDerivWithinAt) fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hB t ht).trans (Real.le_coe_toNNReal B)
  have hbv : BoundedVariationOn g (Icc (x - x / 2) (x + x / 2)) := by
    have h3 := hlip.locallyBoundedVariationOn (x - x / 2) (x + x / 2)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    rwa [inter_self] at h3
  have hca : ContinuousAt g x := (hgd x hx).continuousAt
  have h := kontorovich_lebedev hg (δ := x / 2) (by positivity) (by linarith) hbv
    (hca.tendsto.mono_left nhdsWithin_le_nhds) (hca.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [add_self_div_two] at h

end Azurite.DLMF
