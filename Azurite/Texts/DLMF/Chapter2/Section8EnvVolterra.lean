/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8SepVolterra

@[expose] public section

/-!
# Error terms from envelopes

The separable Volterra equation (`Section8SepVolterra`) for `ε″ = (p + q)ε + f s`, where `f`, `g` solve `y″ = p y`, with constant
Wronskian `f′g − g′f = w`, and have positive envelopes `e_f`, `e_g` whose ratio `e_f/e_g` is monotone. If `∫ e_fe_g|q| ≤ Λ₀` and
`∫ e_fe_g|s| ≤ Λ₁` then `|ε| ≤ (2/|w|)Λ₁e^{2Λ₀/|w|}e_f`: `env_volterra_lower` (`e_f/e_g` nondecreasing, integration from the lower end),
`env_volterra_upper` (`e_f/e_g` nonincreasing, from the upper end). Used for DLMF §2.8(iv).
-/

open Filter Topology Set MeasureTheory

namespace Azurite.DLMF

variable {I : Set ℝ}

/-- Integrability and a bound from a majorant. -/
theorem integrableOn_of_majorant {S : Set ℝ} (hI : IsOpen I) {h m : ℝ → ℝ} {Λ : ℝ}
    (hc : ContinuousOn h I) (h0 : ∀ x ∈ I, 0 ≤ h x) (hm : IntegrableOn m I) (hle : ∀ x ∈ I, h x ≤ m x) (hΛ : ∫ x in I, m x ≤ Λ) :
    IntegrableOn h (I ∩ S) ∧ ∫ x in I ∩ S, h x ≤ Λ := by
  have hi : IntegrableOn h I := Integrable.mono' hm (hc.aestronglyMeasurable hI.measurableSet)
    ((ae_restrict_iff' hI.measurableSet).2 (Eventually.of_forall fun x hx => by
      rw [Real.norm_of_nonneg (h0 x hx)]; exact hle x hx))
  refine ⟨hi.mono_set inter_subset_left, ?_⟩
  calc ∫ x in I ∩ S, h x ≤ ∫ x in I, h x := setIntegral_mono_set hi
        ((ae_restrict_iff' hI.measurableSet).2 (Eventually.of_forall h0)) (Eventually.of_forall inter_subset_left)
    _ ≤ ∫ x in I, m x := setIntegral_mono_on hi hm hI.measurableSet hle
    _ ≤ Λ := hΛ

/-- `|f(x)g(v) − g(x)f(v)|/|w| ≤ (2/|w|)e_f(x)e_g(v)`, and the same with the derivatives in `x`. -/
theorem env_kernel_le {w F G F' G' f g eF eG ef eg : ℝ} (hF : |F| ≤ eF) (hG : |G| ≤ eG) (hf : |f| ≤ ef) (hg : |g| ≤ eg)
    (heG : 0 < eG) (hr : ef * eG ≤ eg * eF) :
    |F / w * g - G / w * f| ≤ 2 / |w| * eF * eg ∧ |F' / w * g - G' / w * f| ≤ 1 / |w| * (|F'| + |G'| * (eF / eG)) * eg := by
  have h0F := (abs_nonneg F).trans hF
  have h0g := (abs_nonneg g).trans hg
  have key (a b : ℝ) : |a / w * g - b / w * f| ≤ 1 / |w| * (|a| * eg + |b| * ef) := by
    rw [show a / w * g - b / w * f = 1 / w * (a * g - b * f) by ring, abs_mul, abs_div, abs_one]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]; gcongr
  constructor
  · refine (key F G).trans ?_
    have h1 : |F| * eg + |G| * ef ≤ eF * eg + eG * ef := by
      have := (abs_nonneg f).trans hf
      gcongr
    calc _ ≤ 1 / |w| * (eF * eg + eF * eg) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · refine (key F' G').trans ?_
    have h2 : ef ≤ eF / eG * eg := by rw [div_mul_eq_mul_div, le_div_iff₀ heG]; linarith
    calc _ ≤ 1 / |w| * (|F'| * eg + |G'| * (eF / eG * eg)) := by gcongr
      _ = _ := by ring

section

variable {f f' g g' p q s ef eg m₀ m₁ : ℝ → ℝ} {w Λ₀ Λ₁ : ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
  (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ I, HasDerivAt f' (p x * f x) x)
  (hg : ∀ x ∈ I, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ I, HasDerivAt g' (p x * g x) x)
  (hw0 : w ≠ 0) (hw : ∀ x ∈ I, f' x * g x - g' x * f x = w)
  (hef : ∀ x ∈ I, |f x| ≤ ef x) (heg : ∀ x ∈ I, |g x| ≤ eg x) (hef0 : ∀ x ∈ I, 0 < ef x) (heg0 : ∀ x ∈ I, 0 < eg x)
  (hefc : ContinuousOn ef I) (hegc : ContinuousOn eg I) (hq : ContinuousOn q I) (hs : ContinuousOn s I)
  (hm₀ : IntegrableOn m₀ I) (hm₀' : ∀ x ∈ I, ef x * eg x * |q x| ≤ m₀ x) (hΛ₀ : ∫ x in I, m₀ x ≤ Λ₀)
  (hm₁ : IntegrableOn m₁ I) (hm₁' : ∀ x ∈ I, ef x * eg x * |s x| ≤ m₁ x) (hΛ₁ : ∫ x in I, m₁ x ≤ Λ₁)
include hI hIc hne hf hf' hg hg' hw0 hw hef heg hef0 heg0 hefc hegc hq hs hm₀ hm₀' hΛ₀ hm₁ hm₁' hΛ₁

/-- `ε` by integration from the lower end; `e_f/e_g` nondecreasing. -/
theorem env_volterra_lower (hr : ∀ v ∈ I, ∀ x ∈ I, v ≤ x → ef v * eg x ≤ eg v * ef x) :
    ∃ ε ε' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt ε (ε' x) x ∧ HasDerivAt ε' ((p x + q x) * ε x + f x * s x) x ∧
      |ε x| ≤ 2 / |w| * ef x * (Λ₁ * Real.exp (2 / |w| * Λ₀)) ∧
      |ε' x| ≤ 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)) * (Λ₁ * Real.exp (2 / |w| * Λ₀)) := by
  have hfc : ContinuousOn f I := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g I := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hw' : 0 < |w| := abs_pos.2 hw0
  have hm : MeasurableSet I := hI.measurableSet
  have hSm : ∀ x : ℝ, MeasurableSet (Iic x) := fun x => measurableSet_Iic
  have hP0 : ∀ x ∈ I, 0 ≤ 2 / |w| * ef x := fun x hx => by have := hef0 x hx; positivity
  have iw : ∀ x, IntegrableOn (fun v => 2 / |w| * ef v * eg v * |q v|) (I ∩ Iic x) ∧
      ∫ v in I ∩ Iic x, 2 / |w| * ef v * eg v * |q v| ≤ 2 / |w| * Λ₀ := fun x =>
    integrableOn_of_majorant hI (m := fun v => 2 / |w| * m₀ v)
      (((continuousOn_const.mul hefc).mul hegc).mul hq.abs)
      (fun v hv => mul_nonneg (mul_nonneg (hP0 v hv) (heg0 v hv).le) (abs_nonneg _)) (hm₀.const_mul _)
      (fun v hv => by
        calc 2 / |w| * ef v * eg v * |q v| = 2 / |w| * (ef v * eg v * |q v|) := by ring
          _ ≤ _ := by gcongr; exact hm₀' v hv)
      (by rw [integral_const_mul]; gcongr)
  have ir : ∀ x, IntegrableOn (fun v => eg v * |f v * s v|) (I ∩ Iic x) ∧
      ∫ v in I ∩ Iic x, eg v * |f v * s v| ≤ Λ₁ := fun x =>
    integrableOn_of_majorant hI (hegc.mul (hfc.mul hs).abs)
      (fun v hv => mul_nonneg (heg0 v hv).le (abs_nonneg _)) hm₁
      (fun v hv => by
        refine le_trans ?_ (hm₁' v hv)
        rw [abs_mul]
        calc eg v * (|f v| * |s v|) ≤ eg v * (ef v * |s v|) := by
              have := (heg0 v hv).le
              gcongr; exact hef v hv
          _ = _ := by ring) hΛ₁
  have hK : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → |sepK (fun x => f x / w) (fun x => g x / w) g f x v| ≤ 2 / |w| * ef x * eg v ∧
      |sepK (fun x => f' x / w) (fun x => g' x / w) g f x v| ≤ 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)) * eg v :=
    fun x hx v hv hvx => by
      have h := env_kernel_le (w := w) (F' := f' x) (G' := g' x) (hef x hx) (heg x hx) (hef v hv) (heg v hv) (heg0 x hx)
        (hr v hv x hx hvx)
      exact h
  have hgle : ∀ x ∈ I, ∃ C, ∀ v ∈ I ∩ Iic x, |g v| ≤ C * eg v ∧ |f v| ≤ C * eg v := fun x hx => by
    have hx1 := heg0 x hx
    have hx2 := hef0 x hx
    refine ⟨1 + ef x / eg x, fun v hv => ?_⟩
    have h1 := heg0 v hv.1
    have h2 : ef v ≤ ef x / eg x * eg v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx1]
      have := hr v hv.1 x hx hv.2
      linarith
    have h3 : 0 ≤ ef x / eg x * eg v := by positivity
    have h4 := heg v hv.1
    have h5 := hef v hv.1
    constructor <;> nlinarith
  have hP' : ∀ x ∈ I, 0 ≤ 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)) := fun x hx => by
    have := hef0 x hx
    have := heg0 x hx
    positivity
  have H : SepVolterra I (fun x => f x / w) (fun x => g x / w) g f (fun x => 2 / |w| * ef x) eg q :=
    ⟨hI, hIc, hne, hfc.div_const w, hgc.div_const w, hgc, hfc, continuousOn_const.mul hefc, hegc, hq, hP0,
      fun x hx => (heg0 x hx).le, fun x hx v hv h => (hK x hx v hv h).1, hgle, fun x _ => (iw x).1⟩
  obtain ⟨ε, ε', he⟩ := H.exists_solution (r := fun v => f v * s v) (hfc.mul hs) (fun x _ => (ir x).1)
    (f₁' := fun x => f' x / w) (f₂' := fun x => g' x / w) (p := p) (P' := fun x => 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)))
    (fun x hx => (hf x hx).div_const w) (fun x hx => (hg x hx).div_const w)
    (fun x hx => ((hf' x hx).div_const w).congr_deriv (by ring)) (fun x hx => ((hg' x hx).div_const w).congr_deriv (by ring))
    (fun x _ => by simp only [sepK]; ring)
    (fun x hx => by
      simp only [sepK]
      rw [show f' x / w * g x - g' x / w * f x = (f' x * g x - g' x * f x) / w by ring, hw x hx, div_self hw0])
    (fun x hx v hv h => (hK x hx v hv h).2) hP'
  refine ⟨ε, ε', fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  have hE : (∫ v in I ∩ Iic x, eg v * |f v * s v|) * Real.exp (∫ v in I ∩ Iic x, 2 / |w| * ef v * eg v * |q v|) ≤
      Λ₁ * Real.exp (2 / |w| * Λ₀) := by
    have h0 : 0 ≤ ∫ v in I ∩ Iic x, eg v * |f v * s v| :=
      setIntegral_nonneg (hm.inter (hSm x)) fun v hv => mul_nonneg (heg0 v hv.1).le (abs_nonneg _)
    exact mul_le_mul (ir x).2 (Real.exp_le_exp.2 (iw x).2) (Real.exp_pos _).le (h0.trans (ir x).2)
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left hE (hP0 x hx)), h4.trans (mul_le_mul_of_nonneg_left hE (hP' x hx))⟩

/-- `ε` by integration from the upper end; `e_f/e_g` nonincreasing. -/
theorem env_volterra_upper (hr : ∀ v ∈ I, ∀ x ∈ I, x ≤ v → ef v * eg x ≤ eg v * ef x) :
    ∃ ε ε' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt ε (ε' x) x ∧ HasDerivAt ε' ((p x + q x) * ε x + f x * s x) x ∧
      |ε x| ≤ 2 / |w| * ef x * (Λ₁ * Real.exp (2 / |w| * Λ₀)) ∧
      |ε' x| ≤ 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)) * (Λ₁ * Real.exp (2 / |w| * Λ₀)) := by
  have hfc : ContinuousOn f I := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g I := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hw' : 0 < |w| := abs_pos.2 hw0
  have hm : MeasurableSet I := hI.measurableSet
  have hSm : ∀ x : ℝ, MeasurableSet (Ici x) := fun x => measurableSet_Ici
  have hP0 : ∀ x ∈ I, 0 ≤ 2 / |w| * ef x := fun x hx => by have := hef0 x hx; positivity
  have iw : ∀ x, IntegrableOn (fun v => 2 / |w| * ef v * eg v * |q v|) (I ∩ Ici x) ∧
      ∫ v in I ∩ Ici x, 2 / |w| * ef v * eg v * |q v| ≤ 2 / |w| * Λ₀ := fun x =>
    integrableOn_of_majorant hI (m := fun v => 2 / |w| * m₀ v)
      (((continuousOn_const.mul hefc).mul hegc).mul hq.abs)
      (fun v hv => mul_nonneg (mul_nonneg (hP0 v hv) (heg0 v hv).le) (abs_nonneg _)) (hm₀.const_mul _)
      (fun v hv => by
        calc 2 / |w| * ef v * eg v * |q v| = 2 / |w| * (ef v * eg v * |q v|) := by ring
          _ ≤ _ := by gcongr; exact hm₀' v hv)
      (by rw [integral_const_mul]; gcongr)
  have ir : ∀ x, IntegrableOn (fun v => eg v * |f v * s v|) (I ∩ Ici x) ∧
      ∫ v in I ∩ Ici x, eg v * |f v * s v| ≤ Λ₁ := fun x =>
    integrableOn_of_majorant hI (hegc.mul (hfc.mul hs).abs)
      (fun v hv => mul_nonneg (heg0 v hv).le (abs_nonneg _)) hm₁
      (fun v hv => by
        refine le_trans ?_ (hm₁' v hv)
        rw [abs_mul]
        calc eg v * (|f v| * |s v|) ≤ eg v * (ef v * |s v|) := by
              have := (heg0 v hv).le
              gcongr; exact hef v hv
          _ = _ := by ring) hΛ₁
  have hK : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → |sepK (fun x => f x / (-w)) (fun x => g x / (-w)) g f x v| ≤ 2 / |w| * ef x * eg v ∧
      |sepK (fun x => f' x / (-w)) (fun x => g' x / (-w)) g f x v| ≤ 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)) * eg v :=
    fun x hx v hv hvx => by
      have h := env_kernel_le (w := (-w)) (F' := f' x) (G' := g' x) (hef x hx) (heg x hx) (hef v hv) (heg v hv) (heg0 x hx)
        (hr v hv x hx hvx)
      rwa [abs_neg] at h
  have hgle : ∀ x ∈ I, ∃ C, ∀ v ∈ I ∩ Ici x, |g v| ≤ C * eg v ∧ |f v| ≤ C * eg v := fun x hx => by
    have hx1 := heg0 x hx
    have hx2 := hef0 x hx
    refine ⟨1 + ef x / eg x, fun v hv => ?_⟩
    have h1 := heg0 v hv.1
    have h2 : ef v ≤ ef x / eg x * eg v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx1]
      have := hr v hv.1 x hx hv.2
      linarith
    have h3 : 0 ≤ ef x / eg x * eg v := by positivity
    have h4 := heg v hv.1
    have h5 := hef v hv.1
    constructor <;> nlinarith
  have hP' : ∀ x ∈ I, 0 ≤ 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)) := fun x hx => by
    have := hef0 x hx
    have := heg0 x hx
    positivity
  obtain ⟨ε, ε', he⟩ := sepVolterra_upper (f₁ := fun x => f x / -w) (f₂ := fun x => g x / -w) (g₁ := g) (g₂ := f)
    (P := fun x => 2 / |w| * ef x) (Q := eg) (r := fun v => f v * s v) (f₁' := fun x => f' x / -w) (f₂' := fun x => g' x / -w)
    (p := p) (P' := fun x => 1 / |w| * (|f' x| + |g' x| * (ef x / eg x)))
    hI hIc hne (hfc.div_const (-w)) (hgc.div_const (-w)) hgc hfc (continuousOn_const.mul hefc) hegc hq (hfc.mul hs) hP0
    (fun x hx => (heg0 x hx).le) (fun x hx v hv h => (hK x hx v hv h).1) hgle (fun x _ => (iw x).1) (fun x _ => (ir x).1)
    (fun x hx => (hf x hx).div_const (-w)) (fun x hx => (hg x hx).div_const (-w))
    (fun x hx => ((hf' x hx).div_const (-w)).congr_deriv (by ring)) (fun x hx => ((hg' x hx).div_const (-w)).congr_deriv (by ring))
    (fun x _ => by simp only [sepK]; ring)
    (fun x hx => by
      simp only [sepK]
      rw [show f' x / -w * g x - g' x / -w * f x = -((f' x * g x - g' x * f x) / w) by rw [div_neg, div_neg]; ring, hw x hx,
        div_self hw0])
    (fun x hx v hv h => (hK x hx v hv h).2) hP'
  refine ⟨ε, ε', fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  have hE : (∫ v in I ∩ Ici x, eg v * |f v * s v|) * Real.exp (∫ v in I ∩ Ici x, 2 / |w| * ef v * eg v * |q v|) ≤
      Λ₁ * Real.exp (2 / |w| * Λ₀) := by
    have h0 : 0 ≤ ∫ v in I ∩ Ici x, eg v * |f v * s v| :=
      setIntegral_nonneg (hm.inter (hSm x)) fun v hv => mul_nonneg (heg0 v hv.1).le (abs_nonneg _)
    exact mul_le_mul (ir x).2 (Real.exp_le_exp.2 (iw x).2) (Real.exp_pos _).le (h0.trans (ir x).2)
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left hE (hP0 x hx)), h4.trans (mul_le_mul_of_nonneg_left hE (hP' x hx))⟩

end

end Azurite.DLMF
