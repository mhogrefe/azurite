/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter9.Section9Complex
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# The complex phase `Θ(ζ) = π/4 + ζ + Φ(ζ)` and the complex zeros of `Bi`

Nemes's function `Φ = nemesPhi` (`Section8NemesRepr`) has, for `ℜζ > 0`, the representation
`Φ(ζ) = −(ζ/π) ∫₀^∞ α(s)/(ζ² + s²) ds` with `0 ≤ α ≤ π/6`. On the sector `|ℑζ| ≤ ℜζ` we have
`|ζ² + s²| ≥ (|ζ|² + s²)/√2`, which gives

* `|Φ(ζ₁) − Φ(ζ₂)| ≤ π|ζ₁ − ζ₂|/(6 min(|ζ₁|, |ζ₂|))`,
* `−π/6 ≤ ℜΦ(ζ) ≤ 0`,
* `|ℑΦ(ζ)| ≤ π|ℑζ|/(6|ζ|)`.

With `z = airyZp ζ` (`= e^{πi/3}(3ζ/2)^{2/3}`), `Bi(z) = iAi(z)(1 − 2e^{2iΘ(ζ)})` (9.2.11), so the zeros
of `Bi` in `π/3 < ph z < π/2` are the points with `Θ(ζ) = kπ + (i/2) ln 2`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Pointwise kernel bounds -/

/-- `2|ζ² + s²|² ≥ (|ζ|² + s²)²` when `|ℑζ| ≤ ℜζ`. -/
theorem two_normSq_sq_add_ge {ζ : ℂ} (h : |ζ.im| ≤ ζ.re) (s : ℝ) :
    (‖ζ‖ ^ 2 + s ^ 2) ^ 2 ≤ 2 * ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, add_im, pow_two, mul_re, mul_im, ofReal_re, ofReal_im]
  have hy : ζ.im ^ 2 ≤ ζ.re ^ 2 := by
    have := abs_nonneg ζ.im
    nlinarith [sq_abs ζ.im]
  nlinarith [sq_nonneg (s ^ 2 - 2 * ζ.im ^ 2), sq_nonneg (ζ.re ^ 2 - ζ.im ^ 2),
    mul_nonneg (sq_nonneg ζ.im) (sub_nonneg.2 hy), mul_nonneg (sq_nonneg s) (sq_nonneg ζ.re),
    mul_nonneg (sq_nonneg s) (sq_nonneg ζ.im)]

/-- The Stieltjes kernel `ζ/(ζ² + s²)`. -/
noncomputable def nemesK (ζ : ℂ) (s : ℝ) : ℂ := ζ / (ζ ^ 2 + (s : ℂ) ^ 2)

theorem norm_sq_eq_re_im (ζ : ℂ) : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

theorem nemesK_re (ζ : ℂ) (s : ℝ) :
    (nemesK ζ s).re = ζ.re * (‖ζ‖ ^ 2 + s ^ 2) / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2 := by
  rw [nemesK, div_re, ← normSq_eq_norm_sq (ζ ^ 2 + (s : ℂ) ^ 2), norm_sq_eq_re_im]
  generalize normSq (ζ ^ 2 + (s : ℂ) ^ 2) = N
  simp only [add_re, add_im, pow_two, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

theorem nemesK_im (ζ : ℂ) (s : ℝ) :
    (nemesK ζ s).im = ζ.im * (s ^ 2 - ‖ζ‖ ^ 2) / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2 := by
  rw [nemesK, div_im, ← normSq_eq_norm_sq (ζ ^ 2 + (s : ℂ) ^ 2), norm_sq_eq_re_im]
  generalize normSq (ζ ^ 2 + (s : ℂ) ^ 2) = N
  simp only [add_re, add_im, pow_two, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

theorem sector_D_pos {ζ : ℂ} (h0 : ζ ≠ 0) (s : ℝ) : 0 < ‖ζ‖ ^ 2 + s ^ 2 := by
  have : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  positivity

theorem sector_N_pos {ζ : ℂ} (h : |ζ.im| ≤ ζ.re) (h0 : ζ ≠ 0) (s : ℝ) :
    0 < ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2 := by
  have h1 := two_normSq_sq_add_ge h s
  have := sector_D_pos h0 s
  nlinarith

/-- `D/N² ≤ 2/D` with `D = |ζ|² + s²`, `N = |ζ² + s²|`. -/
theorem sector_D_div_N {ζ : ℂ} (h : |ζ.im| ≤ ζ.re) (h0 : ζ ≠ 0) (s : ℝ) :
    (‖ζ‖ ^ 2 + s ^ 2) / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2 ≤ 2 / (‖ζ‖ ^ 2 + s ^ 2) := by
  have hD := sector_D_pos h0 s
  have hN := sector_N_pos h h0 s
  rw [div_le_div_iff₀ hN hD]
  nlinarith [two_normSq_sq_add_ge h s]

theorem nemesK_re_nonneg {ζ : ℂ} (h : |ζ.im| ≤ ζ.re) (s : ℝ) : 0 ≤ (nemesK ζ s).re := by
  rw [nemesK_re]
  have : 0 ≤ ζ.re := (abs_nonneg _).trans h
  positivity

theorem nemesK_re_le {ζ : ℂ} (h : |ζ.im| ≤ ζ.re) (h0 : ζ ≠ 0) (s : ℝ) :
    (nemesK ζ s).re ≤ 2 * ζ.re / (‖ζ‖ ^ 2 + s ^ 2) := by
  rw [nemesK_re, mul_div_assoc]
  have : 0 ≤ ζ.re := (abs_nonneg _).trans h
  calc ζ.re * ((‖ζ‖ ^ 2 + s ^ 2) / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2) ≤
      ζ.re * (2 / (‖ζ‖ ^ 2 + s ^ 2)) := mul_le_mul_of_nonneg_left (sector_D_div_N h h0 s) this
    _ = 2 * ζ.re / (‖ζ‖ ^ 2 + s ^ 2) := by ring

theorem abs_nemesK_im_le {ζ : ℂ} (h : |ζ.im| ≤ ζ.re) (h0 : ζ ≠ 0) (s : ℝ) :
    |(nemesK ζ s).im| ≤ 2 * |ζ.im| / (‖ζ‖ ^ 2 + s ^ 2) := by
  rw [nemesK_im, abs_div, abs_mul, abs_of_pos (sector_N_pos h h0 s)]
  have hD := sector_D_pos h0 s
  have h1 : |s ^ 2 - ‖ζ‖ ^ 2| ≤ ‖ζ‖ ^ 2 + s ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s, sq_nonneg ‖ζ‖]
  calc |ζ.im| * |s ^ 2 - ‖ζ‖ ^ 2| / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2 ≤
      |ζ.im| * (‖ζ‖ ^ 2 + s ^ 2) / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2 := by
        gcongr
    _ = |ζ.im| * ((‖ζ‖ ^ 2 + s ^ 2) / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ^ 2) := by ring
    _ ≤ |ζ.im| * (2 / (‖ζ‖ ^ 2 + s ^ 2)) :=
        mul_le_mul_of_nonneg_left (sector_D_div_N h h0 s) (abs_nonneg _)
    _ = _ := by ring

theorem nemesK_sub {ζ₁ ζ₂ : ℂ} (h₁ : ζ₁ ^ 2 + ((s : ℝ) : ℂ) ^ 2 ≠ 0)
    (h₂ : ζ₂ ^ 2 + ((s : ℝ) : ℂ) ^ 2 ≠ 0) :
    nemesK ζ₁ s - nemesK ζ₂ s = (ζ₁ - ζ₂) * ((s : ℂ) ^ 2 - ζ₁ * ζ₂) /
      ((ζ₁ ^ 2 + (s : ℂ) ^ 2) * (ζ₂ ^ 2 + (s : ℂ) ^ 2)) := by
  unfold nemesK; field_simp; ring

/-- `|K(ζ₁) − K(ζ₂)| ≤ 2|ζ₁ − ζ₂|/(m² + s²)` for `ζ₁, ζ₂` in the sector with `|ζᵢ| ≥ m > 0`. -/
theorem norm_nemesK_sub_le {ζ₁ ζ₂ : ℂ} (h₁ : |ζ₁.im| ≤ ζ₁.re) (h₂ : |ζ₂.im| ≤ ζ₂.re) {m : ℝ}
    (hm : 0 < m) (hm₁ : m ≤ ‖ζ₁‖) (hm₂ : m ≤ ‖ζ₂‖) (s : ℝ) :
    ‖nemesK ζ₁ s - nemesK ζ₂ s‖ ≤ 2 * ‖ζ₁ - ζ₂‖ / (m ^ 2 + s ^ 2) := by
  have h0₁ : ζ₁ ≠ 0 := norm_pos_iff.1 (hm.trans_le hm₁)
  have h0₂ : ζ₂ ≠ 0 := norm_pos_iff.1 (hm.trans_le hm₂)
  have hN₁ := sector_N_pos h₁ h0₁ s
  have hN₂ := sector_N_pos h₂ h0₂ s
  have hn₁ : 0 < ‖ζ₁ ^ 2 + (s : ℂ) ^ 2‖ := by
    rcases (norm_nonneg (ζ₁ ^ 2 + (s : ℂ) ^ 2)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hN₁; norm_num at hN₁
  have hn₂ : 0 < ‖ζ₂ ^ 2 + (s : ℂ) ^ 2‖ := by
    rcases (norm_nonneg (ζ₂ ^ 2 + (s : ℂ) ^ 2)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hN₂; norm_num at hN₂
  rw [nemesK_sub (norm_pos_iff.1 hn₁) (norm_pos_iff.1 hn₂), norm_div, norm_mul, norm_mul]
  set a := ‖ζ₁‖
  set b := ‖ζ₂‖
  set A := ‖ζ₁ ^ 2 + (s : ℂ) ^ 2‖
  set B := ‖ζ₂ ^ 2 + (s : ℂ) ^ 2‖
  have hA := two_normSq_sq_add_ge h₁ s
  have hB := two_normSq_sq_add_ge h₂ s
  have hnum : ‖(s : ℂ) ^ 2 - ζ₁ * ζ₂‖ ≤ s ^ 2 + a * b := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hAB : (a ^ 2 + s ^ 2) * (b ^ 2 + s ^ 2) / 2 ≤ A * B := by
    have h4 : ((a ^ 2 + s ^ 2) * (b ^ 2 + s ^ 2) / 2) ^ 2 ≤ (A * B) ^ 2 := by
      have := mul_le_mul hA hB (by positivity) (by positivity)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4
  have hkey : (s ^ 2 + a * b) * (m ^ 2 + s ^ 2) ≤ (a ^ 2 + s ^ 2) * (b ^ 2 + s ^ 2) := by
    have hm2 : m ^ 2 ≤ a * b := by nlinarith
    nlinarith [sq_nonneg (a - b), sq_nonneg s, mul_le_mul_of_nonneg_left hm2 (sq_nonneg s),
      mul_le_mul_of_nonneg_left hm2 (mul_nonneg (hm.le.trans hm₁) (hm.le.trans hm₂))]
  have hm0 : 0 < m ^ 2 + s ^ 2 := by positivity
  rw [div_le_div_iff₀ (mul_pos hn₁ hn₂) hm0]
  have hΔ := norm_nonneg (ζ₁ - ζ₂)
  calc ‖ζ₁ - ζ₂‖ * ‖(s : ℂ) ^ 2 - ζ₁ * ζ₂‖ * (m ^ 2 + s ^ 2) ≤
      ‖ζ₁ - ζ₂‖ * ((s ^ 2 + a * b) * (m ^ 2 + s ^ 2)) := by
        rw [mul_assoc]; gcongr
    _ ≤ ‖ζ₁ - ζ₂‖ * ((a ^ 2 + s ^ 2) * (b ^ 2 + s ^ 2)) := by gcongr
    _ ≤ 2 * ‖ζ₁ - ζ₂‖ * (A * B) := by nlinarith

/-! ### `α ≤ π/6` -/

theorem airyAi_le_zero_val {x : ℝ} (hx : 0 ≤ x) : Airy.Ai x ≤ Airy.c₁ := by
  have h : AntitoneOn Airy.Ai (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun r _ => (Airy.hasDerivAt_Ai r).continuousAt.continuousWithinAt)
      (fun r _ => (Airy.hasDerivAt_Ai r).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [interior_Ici] at hr
        rw [(Airy.hasDerivAt_Ai r).deriv]; exact (airyAiD_neg_of_nonneg (le_of_lt hr)).le)
  have := h (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  rwa [Airy.Ai_zero] at this

theorem airyBi_ge_zero_val {x : ℝ} (hx : 0 ≤ x) : Real.sqrt 3 * Airy.c₁ ≤ Airy.Bi x := by
  have h : MonotoneOn Airy.Bi (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (Airy.hasDerivAt_Bi r).continuousAt.continuousWithinAt)
      (fun r _ => (Airy.hasDerivAt_Bi r).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [interior_Ici] at hr
        rw [(Airy.hasDerivAt_Bi r).deriv]; exact (airyBiD_pos_of_nonneg (le_of_lt hr)).le)
  have := h (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  rwa [Airy.Bi_zero] at this

/-- `α(s) = arctan(Ai(r)/Bi(r)) ≤ arctan(1/√3) = π/6`. -/
theorem nemesAlpha_le_pi_div_six {s : ℝ} (hs : 0 ≤ s) : nemesAlpha s ≤ π / 6 := by
  rw [nemesAlpha, ← Real.arctan_inv_sqrt_three]
  apply Real.arctan_strictMono.monotone
  have hr := nemesR_nonneg hs
  have hA := airyAi_le_zero_val hr
  have hB := airyBi_ge_zero_val hr
  have hc := Airy.c₁_pos
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hBp := airyBi_nemesR_pos hs
  rw [div_le_iff₀ hBp]
  calc Airy.Ai (nemesR s) ≤ Airy.c₁ := hA
    _ = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 * Airy.c₁) := by field_simp
    _ ≤ (Real.sqrt 3)⁻¹ * Airy.Bi (nemesR s) := by gcongr

/-! ### `∫₀^∞ ds/(m² + s²) = π/(2m)` -/

theorem integrableOn_inv_sq_add {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun s : ℝ => 1 / (m ^ 2 + s ^ 2)) (Ioi 0) := by
  have h := (integrable_inv_one_add_mul_sq (b := m⁻¹) (inv_ne_zero hm.ne')).const_mul (m ^ 2)⁻¹
  refine (h.congr (Eventually.of_forall fun s => ?_)).integrableOn
  simp only
  field_simp

theorem integral_inv_sq_add {m : ℝ} (hm : 0 < m) :
    ∫ s in Ioi (0 : ℝ), 1 / (m ^ 2 + s ^ 2) = π / (2 * m) := by
  have e : ∀ s : ℝ, 1 / (m ^ 2 + s ^ 2) = m⁻¹ ^ 2 * (1 + (m⁻¹ * s) ^ 2)⁻¹ := fun s => by
    field_simp
  simp_rw [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun u => (1 + u ^ 2)⁻¹) 0 (inv_pos.2 hm),
    mul_zero, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul]
  field_simp

/-! ### The representation for complex `ζ` -/

/-- The sector `|ℑζ| ≤ ℜζ`, `ζ ≠ 0`. -/
def nemesSector : Set ℂ := {ζ | |ζ.im| ≤ ζ.re ∧ ζ ≠ 0}

theorem nemesSector_re_pos {ζ : ℂ} (h : ζ ∈ nemesSector) : 0 < ζ.re := by
  rcases (abs_nonneg ζ.im |>.trans h.1).lt_or_eq with h' | h'
  · exact h'
  · exfalso; apply h.2
    have him : ζ.im = 0 := by have := h.1; rw [← h'] at this; exact abs_nonpos_iff.1 this
    exact Complex.ext h'.symm him

theorem continuous_nemesK {ζ : ℂ} (h : ζ ∈ nemesSector) : Continuous (nemesK ζ) := by
  unfold nemesK
  refine continuous_const.div (by fun_prop) fun s => ?_
  have := sector_N_pos h.1 h.2 s
  intro h0; rw [h0, norm_zero] at this; norm_num at this

theorem norm_nemesAlpha_mul_nemesK_le {ζ : ℂ} (h : ζ ∈ nemesSector) {s : ℝ} (hs : 0 ≤ s) :
    ‖(nemesAlpha s : ℂ) * nemesK ζ s‖ ≤ π / 6 * (2 * ζ.re + 2 * |ζ.im|) / (‖ζ‖ ^ 2 + s ^ 2) := by
  have hD := sector_D_pos h.2 s
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (nemesAlpha_nonneg hs)]
  have hK : ‖nemesK ζ s‖ ≤ (2 * ζ.re + 2 * |ζ.im|) / (‖ζ‖ ^ 2 + s ^ 2) := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg (nemesK_re_nonneg h.1 s), add_div]
    exact add_le_add (by have := nemesK_re_le h.1 h.2 s; rw [mul_div_assoc] at this ⊢; exact this)
      (by have := abs_nemesK_im_le h.1 h.2 s; rw [mul_div_assoc] at this ⊢; exact this)
  calc nemesAlpha s * ‖nemesK ζ s‖ ≤ π / 6 * ((2 * ζ.re + 2 * |ζ.im|) / (‖ζ‖ ^ 2 + s ^ 2)) :=
        mul_le_mul (nemesAlpha_le_pi_div_six hs) hK (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem integrableOn_nemesAlpha_mul_nemesK {ζ : ℂ} (h : ζ ∈ nemesSector) :
    IntegrableOn (fun s : ℝ => (nemesAlpha s : ℂ) * nemesK ζ s) (Ioi 0) := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h.2
  have hg := (integrableOn_inv_sq_add hn).const_mul (π / 6 * (2 * ζ.re + 2 * |ζ.im|))
  refine Integrable.mono' hg ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuous_ofReal.comp_continuousOn (continuousOn_nemesAlpha.mono Ioi_subset_Ici_self)).mul
      (continuous_nemesK h).continuousOn)
  · refine (norm_nemesAlpha_mul_nemesK_le h (le_of_lt hs)).trans_eq ?_
    simp only [mul_one_div]

/-- **Nemes's representation for complex `ζ`**: `Φ(ζ) = −(1/π) ∫₀^∞ α(s) ζ/(ζ² + s²) ds`. -/
theorem nemesPhi_eq_integral {ζ : ℂ} (h : ζ ∈ nemesSector) :
    nemesPhi ζ = -(1 / π) * ∫ s in Ioi (0 : ℝ), (nemesAlpha s : ℂ) * nemesK ζ s := by
  obtain ⟨C, hC⟩ := nemesPhi_bound
  have hre := nemesSector_re_pos h
  have hrep := halfPlane_repr_re continuousOn_nemesPhi differentiableOn_nemesPhi hC
    (fun z hz => nemesPhi_conj hz) hre
  have hint : ∫ y in Ioi (0 : ℝ), ((nemesPhi (y * I)).re : ℂ) / (ζ ^ 2 + (y : ℂ) ^ 2) =
      (-(1 / (2 * ζ))) * ∫ s in Ioi (0 : ℝ), (nemesAlpha s : ℂ) * nemesK ζ s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [re_nemesPhi_mul_I (le_of_lt hy), nemesK]
    have hN := sector_N_pos h.1 h.2 y
    have hN' : ζ ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hN; norm_num at hN
    have hζ := h.2
    push_cast
    field_simp
  rw [hrep, hint]
  have hζ := h.2
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-! ### Estimates -/

/-- **Lipschitz bound**: `|Φ(ζ₁) − Φ(ζ₂)| ≤ π|ζ₁ − ζ₂|/(6m)` for `|ζᵢ| ≥ m > 0` in the sector. -/
theorem norm_nemesPhi_sub_le {ζ₁ ζ₂ : ℂ} (h₁ : ζ₁ ∈ nemesSector) (h₂ : ζ₂ ∈ nemesSector) {m : ℝ}
    (hm : 0 < m) (hm₁ : m ≤ ‖ζ₁‖) (hm₂ : m ≤ ‖ζ₂‖) :
    ‖nemesPhi ζ₁ - nemesPhi ζ₂‖ ≤ π * ‖ζ₁ - ζ₂‖ / (6 * m) := by
  have hp := Real.pi_pos
  rw [nemesPhi_eq_integral h₁, nemesPhi_eq_integral h₂, ← mul_sub,
    ← integral_sub (integrableOn_nemesAlpha_mul_nemesK h₁) (integrableOn_nemesAlpha_mul_nemesK h₂),
    norm_mul, norm_neg, norm_div, norm_one, norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hg := (integrableOn_inv_sq_add hm).const_mul (π / 6 * (2 * ‖ζ₁ - ζ₂‖))
  have hb := norm_integral_le_of_norm_le
    (f := fun s : ℝ => (nemesAlpha s : ℂ) * nemesK ζ₁ s - (nemesAlpha s : ℂ) * nemesK ζ₂ s) hg
    ((ae_restrict_mem measurableSet_Ioi).mono
    fun s (hs : 0 < s) => by
      rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (nemesAlpha_nonneg hs.le)]
      calc nemesAlpha s * ‖nemesK ζ₁ s - nemesK ζ₂ s‖ ≤
          π / 6 * (2 * ‖ζ₁ - ζ₂‖ / (m ^ 2 + s ^ 2)) :=
            mul_le_mul (nemesAlpha_le_pi_div_six hs.le)
              (norm_nemesK_sub_le h₁.1 h₂.1 hm hm₁ hm₂ s) (norm_nonneg _) (by positivity)
        _ = π / 6 * (2 * ‖ζ₁ - ζ₂‖) * (1 / (m ^ 2 + s ^ 2)) := by ring)
  rw [integral_const_mul, integral_inv_sq_add hm] at hb
  calc 1 / π * ‖∫ s in Ioi (0 : ℝ), ((nemesAlpha s : ℂ) * nemesK ζ₁ s -
        (nemesAlpha s : ℂ) * nemesK ζ₂ s)‖ ≤
      1 / π * (π / 6 * (2 * ‖ζ₁ - ζ₂‖) * (π / (2 * m))) := by gcongr
    _ = π * ‖ζ₁ - ζ₂‖ / (6 * m) := by field_simp

theorem integrableOn_re_nemesK {ζ : ℂ} (h : ζ ∈ nemesSector) :
    IntegrableOn (fun s : ℝ => nemesAlpha s * (nemesK ζ s).re) (Ioi 0) := by
  refine (integrableOn_nemesAlpha_mul_nemesK h).re.congr (Eventually.of_forall fun s => ?_)
  simp

theorem integrableOn_im_nemesK {ζ : ℂ} (h : ζ ∈ nemesSector) :
    IntegrableOn (fun s : ℝ => nemesAlpha s * (nemesK ζ s).im) (Ioi 0) := by
  refine (integrableOn_nemesAlpha_mul_nemesK h).im.congr (Eventually.of_forall fun s => ?_)
  simp

theorem re_nemesPhi_eq {ζ : ℂ} (h : ζ ∈ nemesSector) :
    (nemesPhi ζ).re = -(1 / π) * ∫ s in Ioi (0 : ℝ), nemesAlpha s * (nemesK ζ s).re := by
  rw [nemesPhi_eq_integral h, show -(1 / (π : ℂ)) = ((-(1 / π) : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul]
  have hI := integral_re (integrableOn_nemesAlpha_mul_nemesK h)
  simp only [RCLike.re_to_complex] at hI
  rw [← hI]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp

theorem im_nemesPhi_eq {ζ : ℂ} (h : ζ ∈ nemesSector) :
    (nemesPhi ζ).im = -(1 / π) * ∫ s in Ioi (0 : ℝ), nemesAlpha s * (nemesK ζ s).im := by
  rw [nemesPhi_eq_integral h, show -(1 / (π : ℂ)) = ((-(1 / π) : ℝ) : ℂ) by push_cast; ring,
    im_ofReal_mul]
  have hI := integral_im (integrableOn_nemesAlpha_mul_nemesK h)
  simp only [RCLike.im_to_complex] at hI
  rw [← hI]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp

/-- `−πℜζ/(6|ζ|) ≤ ℜΦ(ζ) ≤ 0` on the sector. -/
theorem re_nemesPhi_mem {ζ : ℂ} (h : ζ ∈ nemesSector) :
    -(π * ζ.re / (6 * ‖ζ‖)) ≤ (nemesPhi ζ).re ∧ (nemesPhi ζ).re ≤ 0 := by
  have hp := Real.pi_pos
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h.2
  have hre := nemesSector_re_pos h
  rw [re_nemesPhi_eq h]
  have h0 : 0 ≤ ∫ s in Ioi (0 : ℝ), nemesAlpha s * (nemesK ζ s).re :=
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (nemesAlpha_nonneg (le_of_lt hs)) (nemesK_re_nonneg h.1 s)
  have hg := (integrableOn_inv_sq_add hn).const_mul (π / 6 * (2 * ζ.re))
  have h1 : ∫ s in Ioi (0 : ℝ), nemesAlpha s * (nemesK ζ s).re ≤
      ∫ s in Ioi (0 : ℝ), π / 6 * (2 * ζ.re) * (1 / (‖ζ‖ ^ 2 + s ^ 2)) :=
    setIntegral_mono_on (integrableOn_re_nemesK h) hg measurableSet_Ioi fun s hs => by
      calc nemesAlpha s * (nemesK ζ s).re ≤ π / 6 * (2 * ζ.re / (‖ζ‖ ^ 2 + s ^ 2)) :=
            mul_le_mul (nemesAlpha_le_pi_div_six (le_of_lt hs)) (nemesK_re_le h.1 h.2 s)
              (nemesK_re_nonneg h.1 s) (by positivity)
        _ = _ := by ring
  rw [integral_const_mul, integral_inv_sq_add hn] at h1
  constructor
  · have : -(1 / π) * (π / 6 * (2 * ζ.re) * (π / (2 * ‖ζ‖))) = -(π * ζ.re / (6 * ‖ζ‖)) := by
      field_simp
    rw [← this]
    have : 0 < 1 / π := by positivity
    exact mul_le_mul_of_nonpos_left h1 (by linarith)
  · have : 0 < 1 / π := by positivity
    nlinarith

/-- `|ℑΦ(ζ)| ≤ π|ℑζ|/(6|ζ|)` on the sector. -/
theorem abs_im_nemesPhi_le {ζ : ℂ} (h : ζ ∈ nemesSector) :
    |(nemesPhi ζ).im| ≤ π * |ζ.im| / (6 * ‖ζ‖) := by
  have hp := Real.pi_pos
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h.2
  rw [im_nemesPhi_eq h, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  have hg := (integrableOn_inv_sq_add hn).const_mul (π / 6 * (2 * |ζ.im|))
  have h1 := norm_integral_le_of_norm_le
    (f := fun s : ℝ => nemesAlpha s * (nemesK ζ s).im) hg ((ae_restrict_mem measurableSet_Ioi).mono
    fun s (hs : 0 < s) => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nemesAlpha_nonneg hs.le)]
      calc nemesAlpha s * |(nemesK ζ s).im| ≤ π / 6 * (2 * |ζ.im| / (‖ζ‖ ^ 2 + s ^ 2)) :=
            mul_le_mul (nemesAlpha_le_pi_div_six hs.le) (abs_nemesK_im_le h.1 h.2 s)
              (abs_nonneg _) (by positivity)
        _ = π / 6 * (2 * |ζ.im|) * (1 / (‖ζ‖ ^ 2 + s ^ 2)) := by ring)
  rw [integral_const_mul, integral_inv_sq_add hn, Real.norm_eq_abs] at h1
  calc 1 / π * |∫ s in Ioi (0 : ℝ), nemesAlpha s * (nemesK ζ s).im| ≤
      1 / π * (π / 6 * (2 * |ζ.im|) * (π / (2 * ‖ζ‖))) := by gcongr
    _ = π * |ζ.im| / (6 * ‖ζ‖) := by field_simp

/-! ### The complex phase and the zeros of `Bi` -/

/-- The complex phase `Θ(ζ) = π/4 + ζ + Φ(ζ)`; for `ζ = ⅔(−x)^{3/2}` it is `θ(x)`. -/
noncomputable def airyThetaC (ζ : ℂ) : ℂ := π / 4 + ζ + nemesPhi ζ

theorem airyZp_mul_rot (ζ : ℂ) : airyZp ζ * cexp (-(2 * π * I / 3)) = airyZm ζ := by
  rw [airyZp, airyZm, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem cexp_two_I_airyThetaC {ζ : ℂ} (hζ : ζ ∈ closedRHP) :
    cexp (2 * I * airyThetaC ζ) =
      cexp (π * I / 3) * airyAi (airyZm ζ) / airyAi (airyZp ζ) := by
  have hL : 2 * I * nemesPhi ζ = airyQLog ζ := by
    rw [nemesPhi]; field_simp
  have e : 2 * I * airyThetaC ζ = π * I / 2 + 2 * ζ * I + airyQLog ζ := by
    rw [airyThetaC, ← hL]; ring
  rw [e, Complex.exp_add, Complex.exp_add, exp_airyQLog hζ, airyQ]
  have hp := airyAi_airyZp_ne (Or.inl hζ)
  have e1 : cexp (π * I / 2) * cexp (-(π * I / 6)) = cexp (π * I / 3) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (2 * ζ * I) * cexp (-(2 * ζ * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc cexp (π * I / 2) * cexp (2 * ζ * I) *
        (cexp (-(π * I / 6)) * cexp (-(2 * ζ * I)) * airyAi (airyZm ζ) / airyAi (airyZp ζ)) =
      (cexp (π * I / 2) * cexp (-(π * I / 6))) * (cexp (2 * ζ * I) * cexp (-(2 * ζ * I))) *
        airyAi (airyZm ζ) / airyAi (airyZp ζ) := by ring
    _ = _ := by rw [e1, e2, mul_one]

/-- **`Bi` in terms of the complex phase**: `Bi(z₊) = iAi(z₊)(1 − 2e^{2iΘ(ζ)})`. -/
theorem airyBi_airyZp {ζ : ℂ} (hζ : ζ ∈ closedRHP) :
    airyBi (airyZp ζ) = I * airyAi (airyZp ζ) * (1 - 2 * cexp (2 * I * airyThetaC ζ)) := by
  have h := dlmf_9_2_11_upper (airyZp ζ)
  rw [airyZp_mul_rot] at h
  have hp := airyAi_airyZp_ne (Or.inl hζ)
  rw [cexp_two_I_airyThetaC hζ]
  have e : cexp (π * I / 3) * cexp (-(π * I / 3)) = 1 := by rw [← Complex.exp_add]; simp
  generalize cexp (π * I / 3) = E at e ⊢
  generalize cexp (-(π * I / 3)) = E' at e h
  generalize airyAi (airyZp ζ) = A at hp h ⊢
  rw [mul_sub, mul_one, show I * A * (2 * (E * airyAi (airyZm ζ) / A)) =
    I * (2 * E * airyAi (airyZm ζ)) by field_simp, ← mul_sub]
  linear_combination (I * E) * h + (I * (A + I * airyBi (airyZp ζ))) * e +
    airyBi (airyZp ζ) * I_sq

/-- The values `kπ + (i/2) ln 2` of `Θ` at the zeros of `Bi`. -/
noncomputable def airyTau (k : ℤ) : ℂ := ((k * π : ℝ) : ℂ) + ((Real.log 2 / 2 : ℝ) : ℂ) * I

/-- **Zeros of `Bi` and the complex phase**: `Bi(z₊) = 0 ⟺ Θ(ζ) = kπ + (i/2) ln 2`. -/
theorem airyBi_airyZp_eq_zero_iff {ζ : ℂ} (hζ : ζ ∈ closedRHP) :
    airyBi (airyZp ζ) = 0 ↔ ∃ k : ℤ, airyThetaC ζ = airyTau k := by
  rw [airyBi_airyZp hζ, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  simp only [I_ne_zero, airyAi_airyZp_ne (Or.inl hζ), false_or]
  have hl : (1 : ℂ) / 2 = cexp (-(Real.log 2 : ℂ)) := by
    rw [Complex.exp_neg, ← ofReal_exp, Real.exp_log (by norm_num)]; push_cast; ring
  rw [eq_comm, show (1 : ℂ) = 2 * (1 / 2) by norm_num, mul_right_inj' two_ne_zero, hl,
    Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [airyTau]
    have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    apply mul_left_cancel₀ hI
    rw [hn]; push_cast
    linear_combination (-(Real.log 2 : ℂ)) * I_sq
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn, airyTau]; push_cast
    linear_combination (Real.log 2 : ℂ) * I_sq

/-! ### Counting the zeros -/

theorem log_two_bounds : 0.69 < Real.log 2 ∧ Real.log 2 < 0.7 :=
  ⟨by have := Real.log_two_gt_d9; norm_num at this ⊢; linarith,
    by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith⟩

theorem re_airyThetaC (ζ : ℂ) : (airyThetaC ζ).re = π / 4 + ζ.re + (nemesPhi ζ).re := by
  simp [airyThetaC]

theorem im_airyThetaC (ζ : ℂ) : (airyThetaC ζ).im = ζ.im + (nemesPhi ζ).im := by
  simp [airyThetaC]

theorem re_airyTau (k : ℤ) : (airyTau k).re = k * π := by
  simp only [airyTau, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]; ring

theorem im_airyTau (k : ℤ) : (airyTau k).im = Real.log 2 / 2 := by
  simp only [airyTau, add_im, ofReal_re, mul_im, I_re, I_im, ofReal_im]; ring

theorem re_le_norm_sector {ζ : ℂ} : ζ.re ≤ ‖ζ‖ := re_le_norm ζ

/-- A point of the sector with `Θ(ζ) = τ_k` has `k ≥ 1` and `ℜζ ≥ 2`. -/
theorem airyThetaC_eq_tau_bounds {ζ : ℂ} (h : ζ ∈ nemesSector) {k : ℤ}
    (hk : airyThetaC ζ = airyTau k) : 1 ≤ k ∧ 2 ≤ ζ.re := by
  have hp := Real.pi_gt_three
  have hre := nemesSector_re_pos h
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h.2
  obtain ⟨h1, h2⟩ := re_nemesPhi_mem h
  have h3 : π * ζ.re / (6 * ‖ζ‖) ≤ π / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [re_le_norm ζ]
  have he := congrArg re hk
  rw [re_airyThetaC, re_airyTau] at he
  have hk1 : 1 ≤ k := by
    by_contra hc; push Not at hc
    have : (k : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 hc
    nlinarith
  refine ⟨hk1, ?_⟩
  by_contra hc; push Not at hc
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  nlinarith [Real.pi_gt_d2]

/-- The rectangle `2 ≤ ℜζ`, `0 ≤ ℑζ ≤ 1`. -/
def airyRect : Set ℂ := {ζ | 2 ≤ ζ.re ∧ 0 ≤ ζ.im ∧ ζ.im ≤ 1}

theorem airyRect_sub {ζ : ℂ} (h : ζ ∈ airyRect) : ζ ∈ nemesSector := by
  refine ⟨?_, fun h0 => ?_⟩
  · rw [abs_of_nonneg h.2.1]; linarith [h.1, h.2.2]
  · have := h.1; rw [h0, zero_re] at this; norm_num at this

theorem two_le_norm_of_re {ζ : ℂ} (h : 2 ≤ ζ.re) : 2 ≤ ‖ζ‖ := h.trans (re_le_norm ζ)

theorem isClosed_airyRect : IsClosed airyRect := by
  have := ((isClosed_le (continuous_const (y := (2 : ℝ))) continuous_re).inter
    (isClosed_le (continuous_const (y := (0 : ℝ))) continuous_im)).inter
    (isClosed_le continuous_im (continuous_const (y := (1 : ℝ))))
  convert this using 1
  ext ζ; simp [airyRect, and_assoc]

/-- A zero with `ℑζ ≥ 0` lies in the rectangle (and has `ℑζ > 0`). -/
theorem mem_airyRect_of_tau {ζ : ℂ} (h : ζ ∈ nemesSector) (him : 0 ≤ ζ.im) {k : ℤ}
    (hk : airyThetaC ζ = airyTau k) : ζ ∈ airyRect ∧ 0 < ζ.im := by
  obtain ⟨-, hre⟩ := airyThetaC_eq_tau_bounds h hk
  have hn := two_le_norm_of_re hre
  have hp := Real.pi_lt_d2
  have hp' := Real.pi_pos
  have hb := abs_im_nemesPhi_le h
  rw [abs_of_nonneg him] at hb
  have hb' : π * ζ.im / (6 * ‖ζ‖) ≤ π * ζ.im / 12 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have he := congrArg im hk
  rw [im_airyThetaC, im_airyTau] at he
  obtain ⟨l1, l2⟩ := log_two_bounds
  have hab := abs_le.1 (hb.trans hb')
  refine ⟨⟨hre, him, ?_⟩, ?_⟩ <;> nlinarith [hab.1, hab.2]

/-- **Uniqueness**: `Θ` is injective on the sector outside `|ζ| < 2`. -/
theorem airyThetaC_injOn {ζ₁ ζ₂ : ℂ} (h₁ : ζ₁ ∈ nemesSector) (h₂ : ζ₂ ∈ nemesSector)
    (hn₁ : 2 ≤ ‖ζ₁‖) (hn₂ : 2 ≤ ‖ζ₂‖) (he : airyThetaC ζ₁ = airyThetaC ζ₂) : ζ₁ = ζ₂ := by
  have hb := norm_nemesPhi_sub_le h₁ h₂ (by norm_num : (0 : ℝ) < 2) hn₁ hn₂
  have e : ζ₁ - ζ₂ = -(nemesPhi ζ₁ - nemesPhi ζ₂) := by
    unfold airyThetaC at he; linear_combination he
  rw [e, norm_neg] at hb
  have hp := Real.pi_lt_d2
  have : ‖nemesPhi ζ₁ - nemesPhi ζ₂‖ ≤ 0 := by nlinarith [norm_nonneg (nemesPhi ζ₁ - nemesPhi ζ₂)]
  rw [norm_le_zero_iff] at this
  rw [this, neg_zero] at e
  exact sub_eq_zero.1 e

/-- **Existence**: for `k ≥ 1` there is `ζ` in the rectangle with `Θ(ζ) = τ_k` (contraction
`ζ ↦ τ_k − π/4 − Φ(ζ)`, Lipschitz constant `π/12`). -/
theorem exists_airyThetaC_eq_tau {k : ℤ} (hk : 1 ≤ k) :
    ∃ ζ ∈ airyRect, airyThetaC ζ = airyTau k := by
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  obtain ⟨T, hT⟩ : ∃ T : ℂ → ℂ, T = fun ζ => airyTau k - π / 4 - nemesPhi ζ := ⟨_, rfl⟩
  have hTre : ∀ ζ, (T ζ).re = k * π - π / 4 - (nemesPhi ζ).re := fun ζ => by
    simp only [hT, sub_re, re_airyTau]
    congr 2
    rw [show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have hTim : ∀ ζ, (T ζ).im = Real.log 2 / 2 - (nemesPhi ζ).im := fun ζ => by
    simp only [hT, sub_im, im_airyTau]
    rw [show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ofReal_im, sub_zero]
  have hmaps : MapsTo T airyRect airyRect := fun ζ hζ => by
    have hs := airyRect_sub hζ
    have hn := two_le_norm_of_re hζ.1
    obtain ⟨h1, h2⟩ := re_nemesPhi_mem hs
    have hb := abs_im_nemesPhi_le hs
    rw [abs_of_nonneg hζ.2.1] at hb
    have hb' : π * ζ.im / (6 * ‖ζ‖) ≤ π / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hζ.2.2, hζ.2.1]
    have hab := abs_le.1 (hb.trans hb')
    obtain ⟨l1, l2⟩ := log_two_bounds
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨?_, ?_, ?_⟩
    · rw [hTre]; nlinarith
    · rw [hTim]; linarith [hab.2]
    · rw [hTim]; linarith [hab.1]
  have hK1 : (⟨π / 12, by positivity⟩ : NNReal) < 1 := by
    exact NNReal.coe_lt_coe.1 (by show π / 12 < 1; linarith)
  have hlip : LipschitzWith ⟨π / 12, by positivity⟩ (hmaps.restrict T airyRect airyRect) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      change dist (T a.1) (T b.1) ≤ (π / 12 : ℝ) * dist a.1 b.1
      rw [dist_eq_norm, dist_eq_norm, hT]
      simp only
      rw [show airyTau k - π / 4 - nemesPhi a - (airyTau k - π / 4 - nemesPhi b) =
        -(nemesPhi a - nemesPhi b) by ring, norm_neg]
      refine (norm_nemesPhi_sub_le (airyRect_sub a.2) (airyRect_sub b.2) (by norm_num : (0 : ℝ) < 2)
        (two_le_norm_of_re a.2.1) (two_le_norm_of_re b.2.1)).trans_eq ?_
      ring
  have h2 : (2 : ℂ) ∈ airyRect := by simp [airyRect]
  obtain ⟨ζ, hζ, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_airyRect.isComplete hmaps
    ⟨hK1, hlip⟩ h2 (edist_ne_top _ _)
  refine ⟨ζ, hζ, ?_⟩
  have hf : T ζ = ζ := hfix
  rw [hT] at hf
  simp only at hf
  rw [airyThetaC]
  linear_combination -hf

end Azurite.DLMF






