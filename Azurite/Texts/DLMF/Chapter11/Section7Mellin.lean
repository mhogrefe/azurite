/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14Hilbert
public import Azurite.Texts.DLMF.Chapter5.Section9Trig
public import Azurite.Texts.DLMF.Chapter10.Section22MellinY
public import Azurite.Texts.DLMF.Chapter11.Section6
public import Azurite.Texts.DLMF.Chapter11.Section7

@[expose] public section

/-!
# DLMF §11.7(ii): Mellin transforms of `𝐇_ν`, 11.7.8–11.7.11

Source: <https://dlmf.nist.gov/11.7#ii>.

`∫₀^∞ t^{μ−ν−1}𝐇_ν(t)dt = π2^{μ−ν−1}/(Γ(1−½μ)cos(½πμ)Γ(ν−½μ+1))` (`struveMellin`), `|ℜμ| < 1`, `ℜν > ℜμ − 3/2`
(`tendsto_struve_mellin`), as `lim_{T→∞} ∫₀^T`: the integral converges absolutely only for `ℜν > ℜμ − ½` (`integrableOn_struve_mellin`).
For `μ ≠ 0` this is **11.7.11**; the right-hand side of 11.7.11 is undefined at `μ = 0`, which the page's condition `|ℜμ| < 1` allows; there the
value is **11.7.10**. **11.7.9** is `μ = ν + 1`; **11.7.8** is 11.7.10 for `ν = 0, 1`.

Proof: for `ℜν > −½`, insert 11.5.1 and integrate over `t ∈ (0, T)` first (5.9.7). For smaller `ν`, integrate by parts with
`(t^{ν+1}𝐇_{ν+1})′ = t^{ν+1}𝐇_ν`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### `𝐇_ν(t)` for `t > 0` -/

/-- `|𝐇_ν(t)| ≤ C(t^{−½} + t^{ℜν−1})`, `t ≥ 1`. -/
theorem exists_norm_struveH_le (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖struveH ν t‖ ≤ C * (t ^ (-(1 / 2) : ℝ) + t ^ (ν.re - 1)) := by
  obtain ⟨K, hK, h₁⟩ := exists_norm_besselY_le_rpow ν
  obtain ⟨C, R, hC, hR, h₂⟩ := dlmf_11_6_1 ν Real.pi_pos 0
  have hcont : ContinuousOn (fun t : ℝ => struveH ν t) (Icc 1 R) := fun t ht =>
    ((hasDerivAt_struveH_sub ν (ofReal_mem_slitPlane (by linarith [ht.1] : 0 < t))).comp_ofReal).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hR0 : 0 < R := by linarith
  refine ⟨K + C + |B| * R ^ (1 / 2 : ℝ), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  set p := t ^ (-(1 / 2) : ℝ) with hp
  set q := t ^ (ν.re - 1)
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hBR : 0 ≤ |B| * R ^ (1 / 2 : ℝ) := by positivity
  rcases le_total R t with h | h
  · have h3 := h₂ t (by rw [arg_ofReal_of_nonneg ht0.le, abs_zero, sub_self]) (by rw [norm_real, Real.norm_of_nonneg ht0.le]; exact h)
    rw [Finset.range_zero, Finset.sum_empty, sub_zero, norm_cpow_eq_rpow_re_of_pos ht0, show (ν - 2 * ((0 : ℕ) : ℂ) - 1).re = ν.re - 1 by simp] at h3
    have h4 := h₁ t ht
    have e : struveH ν t = struveK ν t + besselY ν t := by rw [struveK]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
    nlinarith [mul_nonneg hK hq0.le, mul_nonneg hC hp0.le, mul_nonneg hBR hp0.le, mul_nonneg hBR hq0.le]
  · have h3 := (hB t ⟨ht, h⟩).trans (le_abs_self B)
    have h4 : 1 ≤ R ^ (1 / 2 : ℝ) * p := by
      rw [hp, Real.rpow_neg ht0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow ht0.le h (by norm_num)
    have h5 : |B| ≤ |B| * R ^ (1 / 2 : ℝ) * p := by rw [mul_assoc]; exact le_mul_of_one_le_right (abs_nonneg B) h4
    nlinarith [mul_nonneg hK hq0.le, mul_nonneg hC hp0.le, mul_nonneg hBR hq0.le, mul_nonneg hK hp0.le, mul_nonneg hC hq0.le]

/-- `t^{ν+1}g(t)` with `g` entire: `𝐇_ν(t)`, `t > 0`. -/
noncomputable def struveG0 (ν : ℂ) (t : ℝ) : ℂ := (1 / 2) ^ (ν + 1) * pseries (struveC ν) (1 / 4 * (t : ℂ) ^ 2)

theorem continuous_struveG0 (ν : ℂ) : Continuous (struveG0 ν) :=
  continuous_const.mul ((continuous_pseries_struveC ν).comp (by fun_prop))

theorem struveH_eq_G0 (ν : ℂ) {t : ℝ} (ht : 0 < t) : struveH ν t = (t : ℂ) ^ (ν + 1) * struveG0 ν t := by
  have h := struveH_mul_ofReal ν 1 ht
  rwa [one_mul, mul_one] at h

theorem mellin_eq_G0 (μ ν : ℂ) {t : ℝ} (ht : 0 < t) : (t : ℂ) ^ (μ - ν - 1) * struveH ν t = (t : ℂ) ^ μ * struveG0 ν t := by
  rw [struveH_eq_G0 ν ht, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]; congr 2; ring

theorem continuousOn_mellin (μ ν : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (μ - ν - 1) * struveH ν t) (Ioi 0) := by
  have h : ContinuousOn (fun t : ℝ => (t : ℂ) ^ μ * struveG0 ν t) (Ioi 0) := fun t ht =>
    ((continuousAt_ofReal_cpow_const t μ (Or.inr (ne_of_gt ht))).mul (continuous_struveG0 ν).continuousAt).continuousWithinAt
  exact h.congr fun t ht => mellin_eq_G0 μ ν ht

theorem intervalIntegrable_mellin {μ : ℂ} (hμ : -1 < μ.re) (ν : ℂ) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (μ - ν - 1) * struveH ν t) volume 0 T := by
  have h := (intervalIntegral.intervalIntegrable_cpow' hμ (a := 0) (b := T)).mul_continuousOn (continuous_struveG0 ν).continuousOn
  refine h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_))
  rw [uIoc_of_le hT] at ht
  exact (mellin_eq_G0 μ ν ht.1).symm

/-- Absolute convergence: `ℜμ > −1`, `ℜμ < 1`, `ℜν > ℜμ − ½`. -/
theorem integrableOn_struve_mellin {μ ν : ℂ} (h1 : -1 < μ.re) (h2 : μ.re < 1) (h3 : μ.re - 1 / 2 < ν.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - ν - 1) * struveH ν t) (Ioi 0) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_struveH_le ν
  have i1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - ν - 1) * struveH ν t) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegrable_mellin h1 ν 1 zero_le_one)
  have i2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - ν - 1) * struveH ν t) (Ioi 1) := by
    have g1 : IntegrableOn (fun t : ℝ => C * (t ^ (μ.re - ν.re - 3 / 2) + t ^ (μ.re - 2))) (Ioi 1) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).add (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)).const_mul C
    refine g1.mono' (((continuousOn_mellin μ ν).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, show (μ - ν - 1).re = μ.re - ν.re - 1 by simp]
    calc _ ≤ t ^ (μ.re - ν.re - 1) * (C * (t ^ (-(1 / 2) : ℝ) + t ^ (ν.re - 1))) := by gcongr; exact hb t ht1.le
      _ = C * (t ^ (μ.re - ν.re - 1) * t ^ (-(1 / 2) : ℝ) + t ^ (μ.re - ν.re - 1) * t ^ (ν.re - 1)) := by ring
      _ = _ := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 3 <;> ring
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact i1.union i2

/-! ### The sine integral -/

/-- `∫₀^∞ t^{μ−1} sin t dt = π/(2Γ(1−μ)cos(½πμ))`, `|ℜμ| < 1` (5.9.7, and Dirichlet's integral at `μ = 0`). -/
theorem tendsto_mellin_sin {μ : ℂ} (h1 : -1 < μ.re) (h2 : μ.re < 1) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (μ - 1) * Real.sin t) atTop (𝓝 (π / (2 * Gamma (1 - μ) * cos (π * μ / 2)))) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · have h := (continuous_ofReal.tendsto _).comp tendsto_sinInt
    simp only [sub_zero, Complex.Gamma_one, mul_zero, zero_div, Complex.cos_zero, mul_one]
    rw [show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; rfl] at h
    refine h.congr fun R => ?_
    simp only [Function.comp, sinInt]
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [zero_sub, cpow_neg_one]
    push_cast; ring
  · have h := dlmf_5_9_7 h1 h2 hμ
    have hG : Gamma (1 - μ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hc : cos (π * μ / 2) ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h0
      have h3 : μ = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by
        have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine mul_left_cancel₀ hπ0 ?_
        push_cast; linear_combination 2 * hk
      rw [h3, ofReal_re] at h1 h2
      have h4 : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      have h5 : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
      omega
    have hs : sin (π * μ / 2) ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
      have h3 : μ = ((2 * (k : ℝ) : ℝ) : ℂ) := by
        have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine mul_left_cancel₀ hπ0 ?_
        push_cast; linear_combination 2 * hk
      rw [h3, ofReal_re] at h1 h2
      have h4 : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      have h5 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      have h6 : k = 0 := by omega
      rw [h6] at h3; simp at h3; exact hμ h3
    have e : Gamma μ * sin (π * μ / 2) = π / (2 * Gamma (1 - μ) * cos (π * μ / 2)) := by
      have h3 := Complex.Gamma_mul_Gamma_one_sub μ
      rw [show (π : ℂ) * μ = 2 * (π * μ / 2) by ring, Complex.sin_two_mul, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs) hc)] at h3
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hG) hc)]
      linear_combination h3
    rwa [e] at h

/-! ### `ℜν > −½` -/

/-- The value `π2^{μ−ν−1}/(Γ(1−½μ)cos(½πμ)Γ(ν−½μ+1))`. -/
noncomputable def struveMellin (μ ν : ℂ) : ℂ := π * 2 ^ (μ - ν - 1) / (Gamma (1 - μ / 2) * cos (π * μ / 2) * Gamma (ν - μ / 2 + 1))

/-- `∫₀¹ s^{−μ}(1 − s²)^{ν−½}ds = ½B(ν+½, ½(1−μ))`; integrable. -/
theorem beta_mellin {μ ν : ℂ} (h2 : μ.re < 1) (hν : -1 / 2 < ν.re) :
    IntervalIntegrable (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * (s : ℂ) ^ (-μ)) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * (s : ℂ) ^ (-μ) = 1 / 2 * dlmfBeta (ν + 1 / 2) ((1 - μ) / 2) := by
  have ha : 0 < (ν + 1 / 2).re := by simp; linarith
  have hb : 0 < ((1 - μ) / 2).re := by
    rw [show (1 - μ) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 - μ) by push_cast; ring, re_ofReal_mul]; simp; linarith
  have hB : ∫ s in (0 : ℝ)..1, ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * (s : ℂ) ^ (-μ) = 1 / 2 * dlmfBeta (ν + 1 / 2) ((1 - μ) / 2) := by
    rw [integral_poisson_cos_subst ν fun s : ℝ => (s : ℂ) ^ (-μ), ← dlmf_5_12_2 ha hb]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show 2 * (ν + 1 / 2) - 1 = 2 * ν by ring, show 2 * ((1 - μ) / 2) - 1 = -μ by ring, mul_comm]
  refine ⟨?_, hB⟩
  by_contra hc
  rw [intervalIntegral.integral_undef hc] at hB
  refine (mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ha) (Complex.Gamma_ne_zero_of_re_pos hb))
    (Complex.Gamma_ne_zero_of_re_pos (by rw [add_re]; linarith))) : (1 / 2 : ℂ) * dlmfBeta (ν + 1 / 2) ((1 - μ) / 2) ≠ 0) hB.symm

theorem struveMellin_value {μ ν : ℂ} (h2 : μ.re < 1) (hν : -1 / 2 < ν.re) :
    2 * 2 ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * (π / (2 * Gamma (1 - μ) * cos (π * μ / 2)) * (1 / 2 * dlmfBeta (ν + 1 / 2) ((1 - μ) / 2))) =
      struveMellin μ ν := by
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hG : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hb : 0 < ((1 - μ) / 2).re := by
    rw [show (1 - μ) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 - μ) by push_cast; ring, re_ofReal_mul]; simp; linarith
  have hb2 : 0 < (1 - μ / 2).re := by
    rw [show 1 - μ / 2 = ((1 / 2 : ℝ) : ℂ) * (2 - μ) by push_cast; ring, re_ofReal_mul]; simp; linarith
  have hG1 := Complex.Gamma_ne_zero_of_re_pos hb
  have hG2 := Complex.Gamma_ne_zero_of_re_pos hb2
  -- duplication
  have hd := Complex.Gamma_mul_Gamma_add_half ((1 - μ) / 2)
  rw [show (1 - μ) / 2 + 1 / 2 = 1 - μ / 2 by ring, show 2 * ((1 - μ) / 2) = 1 - μ by ring, show 1 - (1 - μ) = μ by ring] at hd
  have h2μ : (2 : ℂ) ^ μ ≠ 0 := cpow_ne_zero_of_ne_zero two_ne_zero _
  have hG3 : Gamma (1 - μ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hd' : (Gamma (1 - μ))⁻¹ * Gamma ((1 - μ) / 2) = 2 ^ μ * ((√π : ℝ) : ℂ) * (Gamma (1 - μ / 2))⁻¹ := by
    generalize Gamma (1 - μ / 2) = W at *
    generalize Gamma ((1 - μ) / 2) = Y at *
    generalize Gamma (1 - μ) = X at *
    field_simp; linear_combination hd
  rw [struveMellin, dlmfBeta, show ν + 1 / 2 + (1 - μ) / 2 = ν - μ / 2 + 1 by ring, show μ - ν - 1 = μ + -ν + -1 by ring, cpow_add _ _ two_ne_zero,
    cpow_add _ _ two_ne_zero, cpow_neg_one]
  simp only [div_eq_mul_inv, mul_inv] at hd' ⊢
  have hGi : (Gamma (ν + 1 * 2⁻¹))⁻¹ * Gamma (ν + 1 * 2⁻¹) = 1 := inv_mul_cancel₀ (by simpa [div_eq_mul_inv] using hG)
  have hsi : ((√π : ℝ) : ℂ)⁻¹ * ((√π : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hsπ
  generalize (Gamma (ν + 1 * 2⁻¹))⁻¹ = g' at *
  generalize Gamma (ν + 1 * 2⁻¹) = g at *
  generalize (Gamma (1 - μ))⁻¹ = x at *
  generalize Gamma ((1 - μ) * 2⁻¹) = y at *
  generalize (Gamma (1 - μ * 2⁻¹))⁻¹ = w at *
  generalize (Gamma (ν - μ * 2⁻¹ + 1))⁻¹ = v
  generalize (cos (π * μ * 2⁻¹))⁻¹ = c
  generalize ((√π : ℝ) : ℂ)⁻¹ = s' at *
  generalize ((√π : ℝ) : ℂ) = s at *
  generalize (2 : ℂ) ^ (-ν) = q
  generalize (2 : ℂ) ^ μ = r at *
  have h2i : (2 : ℂ) * 2⁻¹ = 1 := by norm_num
  linear_combination (2 * q * s' * (π * 2⁻¹ * c) * 2⁻¹ * v * x * y) * hGi + (2 * q * s' * (π * 2⁻¹ * c) * 2⁻¹ * v) * hd' +
    (2 * q * (π * 2⁻¹ * c) * 2⁻¹ * v * r * w) * hsi + (q * π * 2⁻¹ * c * v * r * w) * h2i

/-- The Mellin transform for `ℜν > −½`. -/
theorem tendsto_struve_mellin_base {μ ν : ℂ} (h1 : -1 < μ.re) (h2 : μ.re < 1) (hν : -1 / 2 < ν.re) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t) atTop (𝓝 (struveMellin μ ν)) := by
  set S : ℝ → ℂ := fun R => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (μ - 1) * Real.sin t with hS
  set S₀ : ℂ := π / (2 * Gamma (1 - μ) * cos (π * μ / 2))
  have hSlim : Tendsto S atTop (𝓝 S₀) := tendsto_mellin_sin h1 h2
  set K : ℂ := 2 * 2 ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) with hK
  set wt : ℝ → ℂ := fun s => ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) with hwt
  -- `t^{μ−1} sin t` near `0`
  have hsin : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (μ - 1) * Real.sin t) volume 0 T := fun T hT => by
    have h := (intervalIntegral.intervalIntegrable_cpow' h1 (a := 0) (b := T)).mul_continuousOn (g := fun t : ℝ => ((Real.sinc t : ℝ) : ℂ))
      ((continuous_ofReal.comp Real.continuous_sinc).continuousOn)
    refine h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_))
    rw [uIoc_of_le hT] at ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    simp only
    rw [Real.sinc_of_ne_zero ht.1.ne', cpow_sub _ _ ht0, cpow_one]; push_cast; ring
  -- `S` is bounded
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 ≤ R → ‖S R‖ ≤ M := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hSlim.norm.eventually_le_const (lt_add_one ‖S₀‖))
    set R₁ := max R₀ 0
    have hcont : ContinuousOn S (Icc 0 R₁) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun t : ℝ => (t : ℂ) ^ (μ - 1) * Real.sin t) (a := 0) (b := R₁)
        (by rw [uIcc_of_le (le_max_right _ _), integrableOn_Icc_iff_integrableOn_Ioc]
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right _ _)).1 (hsin R₁ (le_max_right _ _)))
      rwa [uIcc_of_le (le_max_right _ _)] at h
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max |B| (‖S₀‖ + 1), le_max_of_le_left (abs_nonneg _), fun R hR => ?_⟩
    rcases le_total R R₁ with h | h
    · exact ((hB R ⟨hR, h⟩).trans (le_abs_self B)).trans (le_max_left _ _)
    · exact (hR₀ R ((le_max_left _ _).trans h)).trans (le_max_right _ _)
  obtain ⟨hβi, hβ⟩ := beta_mellin h2 hν
  -- the finite integrals
  have hfin : ∀ T : ℝ, 0 < T → ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t = K * ∫ s in Ioc (0 : ℝ) 1, wt s * (s : ℂ) ^ (-μ) * S (T * s) := fun T hT => by
    have e1 : ∀ t ∈ Ioc (0 : ℝ) T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t = K * ∫ s in Ioc (0 : ℝ) 1, (t : ℂ) ^ (μ - 1) * (wt s * sin ((t : ℂ) * s)) := fun t ht => by
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
      rw [dlmf_11_5_1 hν ht0, intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
      have e : (1 / 2 * (t : ℂ)) ^ ν = 2 ^ (-ν) * (t : ℂ) ^ ν := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
          inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_neg]
      rw [e, show μ - 1 = (μ - ν - 1) + ν by ring, cpow_add _ _ ht0, hK]
      simp only [hwt]; ring
    have hprod : Integrable (Function.uncurry fun (t s : ℝ) => (t : ℂ) ^ (μ - 1) * (wt s * sin ((t : ℂ) * s)))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 1))) := by
      have g1 : IntegrableOn (fun t : ℝ => t ^ μ.re) (Ioc 0 T) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 (intervalIntegral.intervalIntegrable_rpow' h1)
      have g2 : IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (ν.re - 1 / 2)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegrable_one_sub_sq_rpow (by linarith))
      refine (Integrable.mul_prod g1 g2).mono' (Measurable.aestronglyMeasurable (by simp only [hwt, Function.uncurry_def]; fun_prop)) ?_
      rw [Measure.prod_restrict]
      have hs1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 1 := by
        have : (volume.prod volume) {p : ℝ × ℝ | ¬p.2 ≠ 1} = 0 := by
          rw [show {p : ℝ × ℝ | ¬p.2 ≠ 1} = univ ×ˢ {(1 : ℝ)} by ext p; simp, Measure.prod_prod]; simp
        exact this
      filter_upwards [ae_restrict_of_ae hs1, ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp1 hp
      have ht0 : 0 < p.1 := hp.1.1
      have hs0 : 0 < p.2 := hp.2.1
      have hs2 : 0 < 1 - p.2 ^ 2 := by have := lt_of_le_of_ne hp.2.2 hp1; nlinarith
      simp only [Function.uncurry, hwt]
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos hs2, ← ofReal_mul, ← ofReal_sin, norm_real, Real.norm_eq_abs,
        show (μ - 1).re = μ.re - 1 by simp, show (ν - 1 / 2).re = ν.re - 1 / 2 by simp]
      have h5 : |Real.sin (p.1 * p.2)| ≤ p.1 := by
        have h6 : |Real.sin (p.1 * p.2)| ≤ |p.1 * p.2| := Real.abs_sin_le_abs
        rw [abs_of_pos (mul_pos ht0 hs0)] at h6
        exact h6.trans (mul_le_of_le_one_right ht0.le hp.2.2)
      calc _ ≤ p.1 ^ (μ.re - 1) * ((1 - p.2 ^ 2) ^ (ν.re - 1 / 2) * p.1) := by gcongr
        _ = p.1 ^ (μ.re - 1) * p.1 ^ (1 : ℝ) * (1 - p.2 ^ 2) ^ (ν.re - 1 / 2) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring
    rw [intervalIntegral.integral_of_le hT.le, setIntegral_congr_fun measurableSet_Ioc e1, integral_const_mul, integral_integral_swap hprod]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.1.ne'
    -- `∫₀^T t^{μ−1} sin(ts)dt = s^{−μ}S(Ts)`
    have h7 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := T) (fun t : ℝ => (t : ℂ) ^ (μ - 1) * Real.sin t) s
    rw [zero_mul, real_smul] at h7
    simp only [hS]
    rw [← h7, ← intervalIntegral.integral_of_le hT.le, mul_assoc, ← mul_assoc ((s : ℂ) ^ (-μ)), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hT.le] at ht
    have e8 : ((t * s : ℝ) : ℂ) ^ (μ - 1) = (t : ℂ) ^ (μ - 1) * (s : ℂ) ^ (μ - 1) := by push_cast; rw [Complex.ofReal_mul_cpow ht.1.le]
    have e9 : (s : ℂ) ^ (-μ) * s * (s : ℂ) ^ (μ - 1) = 1 := by
      nth_rewrite 2 [← cpow_one (s : ℂ)]
      rw [← cpow_add _ _ hs0, ← cpow_add _ _ hs0, show -μ + 1 + (μ - 1) = 0 by ring, cpow_zero]
    rw [e8]; push_cast
    linear_combination (-((t : ℂ) ^ (μ - 1) * wt s * sin (t * s))) * e9
  have hlim : Tendsto (fun T : ℝ => ∫ s in Ioc (0 : ℝ) 1, wt s * (s : ℂ) ^ (-μ) * S (T * s)) atTop (𝓝 (∫ s in Ioc (0 : ℝ) 1, wt s * (s : ℂ) ^ (-μ) * S₀)) := by
    have hβi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hβi
    have hSm : ∀ T : ℝ, 0 < T → AEStronglyMeasurable (fun s : ℝ => S (T * s)) (volume.restrict (Ioc 0 1)) := fun T hT => by
      have hc : ContinuousOn S (Icc 0 T) := by
        have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun t : ℝ => (t : ℂ) ^ (μ - 1) * Real.sin t) (a := 0) (b := T)
          (by rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 (hsin T hT.le))
        rwa [uIcc_of_le hT.le] at h
      exact (hc.comp (by fun_prop : ContinuousOn (fun s : ℝ => T * s) (Ioc 0 1)) fun s hs =>
        ⟨mul_nonneg hT.le hs.1.le, mul_le_of_le_one_right hT.le hs.2⟩).aestronglyMeasurable measurableSet_Ioc
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖wt s * (s : ℂ) ^ (-μ)‖ * M) ?_ ?_ (hβi'.norm.mul_const M) ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT using hβi'.aestronglyMeasurable.mul (hSm T hT)
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      rw [norm_mul]; gcongr; exact hM _ (mul_nonneg hT.le hs.1.le)
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      exact (hSlim.comp (tendsto_id.atTop_mul_const hs.1)).const_mul _
  have h := hlim.const_mul K
  rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one, hβ, mul_comm (1 / 2 * _) S₀, struveMellin_value h2 hν] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT using (hfin T hT).symm

/-! ### All `ν` -/

theorem mellin_step {μ ν : ℂ} (h1 : -1 < μ.re) (h2 : μ.re < 1) (h3 : μ.re - 3 / 2 < ν.re)
    (h : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - (ν + 1) - 1) * struveH (ν + 1) t) atTop (𝓝 (struveMellin μ (ν + 1)))) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t) atTop (𝓝 (struveMellin μ ν)) := by
  set F : ℝ → ℂ := fun t => (t : ℂ) ^ (μ - ν - 1) * struveH (ν + 1) t with hF
  -- the boundary terms
  have hFinf : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, hC, hb⟩ := exists_norm_struveH_le (ν + 1)
    have t1 : Tendsto (fun t : ℝ => C * (t ^ (μ.re - ν.re - 3 / 2) + t ^ (μ.re - 1))) atTop (𝓝 0) := by
      have a1 := tendsto_rpow_neg_atTop (y := -(μ.re - ν.re - 3 / 2)) (by linarith)
      have a2 := tendsto_rpow_neg_atTop (y := -(μ.re - 1)) (by linarith)
      simpa using (a1.add a2).const_mul C
    refine squeeze_zero_norm' ?_ t1
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    simp only [hF]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, show (μ - ν - 1).re = μ.re - ν.re - 1 by simp]
    have h4 := hb t ht
    rw [show (ν + 1).re - 1 = ν.re by simp] at h4
    calc _ ≤ t ^ (μ.re - ν.re - 1) * (C * (t ^ (-(1 / 2) : ℝ) + t ^ ν.re)) := by gcongr
      _ = C * (t ^ (μ.re - ν.re - 1) * t ^ (-(1 / 2) : ℝ) + t ^ (μ.re - ν.re - 1) * t ^ ν.re) := by ring
      _ = _ := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 3 <;> ring
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hre : 0 < (μ + 1).re := by simp; linarith
    have hc : Continuous fun t : ℝ => (t : ℂ) ^ (μ + 1) * struveG0 (ν + 1) t := (continuous_ofReal_cpow_const hre).mul (continuous_struveG0 (ν + 1))
    have h4 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [ofReal_zero, zero_cpow (fun h0 => by rw [h0, zero_re] at hre; exact lt_irrefl _ hre), zero_mul] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simp only [hF]
    rw [struveH_eq_G0 (ν + 1) ht0, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 ht0.ne')]; congr 2; ring
  have hFd : ∀ t : ℝ, 0 < t → HasDerivAt F ((μ - 2 * ν - 2) * ((t : ℂ) ^ (μ - (ν + 1) - 1) * struveH (ν + 1) t) + (t : ℂ) ^ (μ - ν - 1) * struveH ν t) t := fun t ht => by
    have hs : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h4 := ((hasDerivAt_cpow_slit (μ - ν - 1) hs).mul (hasDerivAt_struveH_sub (ν + 1) hs)).comp_ofReal
    refine h4.congr_deriv ?_
    have e : (t : ℂ) ^ (μ - (ν + 1) - 1) = (t : ℂ) ^ (μ - ν - 1) / t := by rw [show μ - (ν + 1) - 1 = μ - ν - 1 - 1 by ring, cpow_sub _ _ ht0, cpow_one]
    rw [add_sub_cancel_right, e]
    generalize (t : ℂ) ^ (μ - ν - 1) = p
    field_simp; ring
  have hstep : ∀ T : ℝ, 0 < T → ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t =
      F T - (μ - 2 * ν - 2) * ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - (ν + 1) - 1) * struveH (ν + 1) t := fun T hT => by
    have i1 := intervalIntegrable_mellin h1 ν T hT.le
    have i2 := intervalIntegrable_mellin h1 (ν + 1) T hT.le
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT (fun t ht => hFd t ht.1) ((i2.const_mul _).add i1) hF0
      ((hFd T hT).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_add (i2.const_mul _) i1, intervalIntegral.integral_const_mul] at h5
    linear_combination h5
  have h6 := hFinf.sub (h.const_mul (μ - 2 * ν - 2))
  have e : 0 - (μ - 2 * ν - 2) * struveMellin μ (ν + 1) = struveMellin μ ν := by
    have h7 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν - μ / 2 + 1)
    rw [struveMellin, struveMellin, show ν + 1 - μ / 2 + 1 = ν - μ / 2 + 1 + 1 by ring, show μ - (ν + 1) - 1 = μ - ν - 1 + -1 by ring, cpow_add _ _ two_ne_zero,
      cpow_neg_one, div_mul_eq_div_div _ _ (Gamma (ν - μ / 2 + 1 + 1)), div_mul_eq_div_div _ _ (Gamma (ν - μ / 2 + 1)), div_eq_mul_inv _ (Gamma (ν - μ / 2 + 1)), div_eq_mul_inv _ (Gamma (ν - μ / 2 + 1 + 1)), h7]
    ring
  rw [e] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT using (hstep T hT).symm

/-- `lim_{T→∞} ∫₀^T t^{μ−ν−1}𝐇_ν(t)dt = π2^{μ−ν−1}/(Γ(1−½μ)cos(½πμ)Γ(ν−½μ+1))`, `|ℜμ| < 1`, `ℜν > ℜμ − 3/2`. -/
theorem tendsto_struve_mellin {μ ν : ℂ} (h1 : -1 < μ.re) (h2 : μ.re < 1) (h3 : μ.re - 3 / 2 < ν.re) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t) atTop (𝓝 (struveMellin μ ν)) := by
  have key : ∀ (n : ℕ) (ν : ℂ), μ.re - 3 / 2 < ν.re → -1 / 2 < ν.re + n →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t) atTop (𝓝 (struveMellin μ ν)) := by
    intro n
    induction n with
    | zero => intro ν _ hn; exact tendsto_struve_mellin_base h1 h2 (by simpa using hn)
    | succ n ih =>
      intro ν h3 hn
      push_cast at hn
      exact mellin_step h1 h2 h3 (ih (ν + 1) (by simp; linarith) (by simp; linarith))
  exact key 2 ν h3 (by push_cast; linarith)

theorem integral_struve_mellin {μ ν : ℂ} (h1 : -1 < μ.re) (h2 : μ.re < 1) (h3 : μ.re - 1 / 2 < ν.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - ν - 1) * struveH ν t = struveMellin μ ν :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_struve_mellin h1 h2 h3) tendsto_id)
    (tendsto_struve_mellin h1 h2 (by linarith))

/-! ### The formulas of the page -/

theorem struveMellin_zero (ν : ℂ) : struveMellin 0 ν = π / (2 ^ (ν + 1) * Gamma (ν + 1)) := by
  rw [struveMellin]
  simp only [zero_div, sub_zero, Complex.Gamma_one, mul_zero, Complex.cos_zero, one_mul]
  rw [show (0 : ℂ) - ν - 1 = -(ν + 1) by ring, cpow_neg]; field_simp

theorem struveMellin_eq {μ ν : ℂ} (hμ : μ ≠ 0) (h1 : -1 < μ.re) (h2 : μ.re < 1) :
    struveMellin μ ν = Gamma (1 / 2 * μ) * 2 ^ (μ - ν - 1) * tan (1 / 2 * π * μ) / Gamma (ν - 1 / 2 * μ + 1) := by
  have hr : (μ / 2).re = μ.re / 2 := by
    rw [show μ / 2 = ((1 / 2 : ℝ) : ℂ) * μ by push_cast; ring, re_ofReal_mul]; ring
  have hs : sin (π * (μ / 2)) ≠ 0 := fun h0 => by
    have h3 := Complex.Gamma_mul_Gamma_one_sub (μ / 2)
    rw [h0, div_zero] at h3
    refine mul_ne_zero (Complex.Gamma_ne_zero fun m hm => ?_) (Complex.Gamma_ne_zero_of_re_pos (by rw [sub_re, one_re, hr]; linarith)) h3
    have h4 : μ.re = -(2 * m) := by rw [show μ = 2 * (μ / 2) by ring, hm]; simp
    rcases Nat.eq_zero_or_pos m with rfl | h5
    · exact hμ (by have : μ = 2 * (μ / 2) := by ring
                   rw [this, hm]; simp)
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h5
      linarith
  have h3 := Complex.Gamma_mul_Gamma_one_sub (μ / 2)
  have hG : Gamma (1 - μ / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [sub_re, one_re, hr]; linarith)
  rw [struveMellin, show 1 / 2 * μ = μ / 2 by ring, show 1 / 2 * (π : ℂ) * μ = π * (μ / 2) by ring, show (π : ℂ) * μ / 2 = π * (μ / 2) by ring, Complex.tan]
  rw [eq_div_iff hs] at h3
  have hp : (π : ℂ) * (Gamma (1 - μ / 2))⁻¹ = Gamma (μ / 2) * sin (π * (μ / 2)) := by rw [mul_inv_eq_iff_eq_mul₀ hG]; linear_combination -h3
  simp only [div_eq_mul_inv, mul_inv] at hp ⊢
  linear_combination ((2 : ℂ) ^ (μ - ν - 1) * (cos (π * (μ * 2⁻¹)))⁻¹ * (Gamma (ν - μ * 2⁻¹ + 1))⁻¹) * hp

/-- **DLMF 11.7.11**: `∫₀^∞ t^{μ−ν−1}𝐇_ν(t)dt = Γ(½μ)2^{μ−ν−1}tan(½πμ)/Γ(ν−½μ+1)`, `|ℜμ| < 1`, `μ ≠ 0`, `ℜν > ℜμ − 3/2`, as `lim_{T→∞} ∫₀^T`. -/
theorem dlmf_11_7_11 {μ ν : ℂ} (h : |μ.re| < 1) (hμ : μ ≠ 0) (h3 : μ.re - 3 / 2 < ν.re) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (μ - ν - 1) * struveH ν t) atTop
      (𝓝 (Gamma (1 / 2 * μ) * 2 ^ (μ - ν - 1) * tan (1 / 2 * π * μ) / Gamma (ν - 1 / 2 * μ + 1))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [← struveMellin_eq hμ h1 h2]; exact tendsto_struve_mellin h1 h2 h3

/-- **DLMF 11.7.10**: `∫₀^∞ t^{−ν−1}𝐇_ν(t)dt = π/(2^{ν+1}Γ(ν+1))`, `ℜν > −3/2`, as `lim_{T→∞} ∫₀^T`; the integral converges absolutely for `ℜν > −½`. -/
theorem dlmf_11_7_10 {ν : ℂ} (hν : -3 / 2 < ν.re) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (t : ℂ) ^ (-ν - 1) * struveH ν t) atTop (𝓝 (π / (2 ^ (ν + 1) * Gamma (ν + 1)))) ∧
      (-1 / 2 < ν.re → IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-ν - 1) * struveH ν t) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ν - 1) * struveH ν t = π / (2 ^ (ν + 1) * Gamma (ν + 1))) := by
  have e : (0 : ℂ) - ν - 1 = -ν - 1 := by ring
  have a1 : -1 < (0 : ℂ).re := by simp
  have a2 : (0 : ℂ).re < 1 := by simp
  have h1 := tendsto_struve_mellin a1 a2 (ν := ν) (by simp; linarith)
  rw [struveMellin_zero, e] at h1
  refine ⟨h1, fun h => ?_⟩
  have h2 := integrableOn_struve_mellin a1 a2 (ν := ν) (by simp; linarith)
  have h3 := integral_struve_mellin a1 a2 (ν := ν) (by simp; linarith)
  rw [e] at h2
  rw [struveMellin_zero, e] at h3
  exact ⟨h2, h3⟩

/-- **DLMF 11.7.8**: `∫₀^∞ 𝐇₀(t)dt/t = ½π`, `∫₀^∞ 𝐇₁(t)dt/t² = ¼π`; both converge absolutely. -/
theorem dlmf_11_7_8 : (IntegrableOn (fun t : ℝ => struveH 0 t / t) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), struveH 0 t / t = 1 / 2 * π) ∧
    (IntegrableOn (fun t : ℝ => struveH 1 t / t ^ 2) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), struveH 1 t / t ^ 2 = 1 / 4 * π) := by
  constructor
  · obtain ⟨h1, h2⟩ := (dlmf_11_7_10 (ν := 0) (by norm_num)).2 (by norm_num)
    have e : (fun t : ℝ => (t : ℂ) ^ (-(0 : ℂ) - 1) * struveH 0 t) = fun t : ℝ => struveH 0 t / t := funext fun t => by
      rw [neg_zero, zero_sub, cpow_neg_one]; ring
    rw [e] at h1 h2
    exact ⟨h1, by rw [h2, zero_add, cpow_one, Complex.Gamma_one]; ring⟩
  · obtain ⟨h1, h2⟩ := (dlmf_11_7_10 (ν := 1) (by norm_num)).2 (by norm_num)
    have e : (fun t : ℝ => (t : ℂ) ^ (-(1 : ℂ) - 1) * struveH 1 t) = fun t : ℝ => struveH 1 t / t ^ 2 := funext fun t => by
      rw [show (-(1 : ℂ) - 1) = -((2 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]; ring
    rw [e] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one, show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; norm_num; ring

/-- **DLMF 11.7.9**: `∫₀^∞ 𝐇_ν(t)dt = −cot(½πν)`, `−2 < ℜν < 0`, as `lim_{T→∞} ∫₀^T`. -/
theorem dlmf_11_7_9 {ν : ℂ} (h1 : -2 < ν.re) (h2 : ν.re < 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, struveH ν t) atTop (𝓝 (-Complex.cot (1 / 2 * π * ν))) := by
  have h := tendsto_struve_mellin (μ := ν + 1) (ν := ν) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have e1 : ∀ t : ℂ, t ^ (ν + 1 - ν - 1) * struveH ν t = struveH ν t := fun t => by rw [show ν + 1 - ν - 1 = 0 by ring, cpow_zero, one_mul]
  simp only [e1] at h
  have e2 : struveMellin (ν + 1) ν = -Complex.cot (1 / 2 * π * ν) := by
    rcases eq_or_ne (ν + 1) 0 with h0 | h0
    · have hν : ν = -1 := by linear_combination h0
      rw [h0, struveMellin_zero, h0, Complex.Gamma_zero, mul_zero, div_zero, hν, Complex.cot_eq_cos_div_sin,
        show 1 / 2 * (π : ℂ) * -1 = -(π / 2) by ring, Complex.cos_neg, Complex.cos_pi_div_two, zero_div, neg_zero]
    · have hG : Gamma (1 / 2 * (ν + 1)) ≠ 0 := Complex.Gamma_ne_zero fun m hm => by
        have h4 : ν.re + 1 = -(2 * m) := by
          have h5 : ν + 1 = 2 * (1 / 2 * (ν + 1)) := by ring
          have h6 := congrArg re h5
          rw [hm] at h6; simpa using h6
        rcases Nat.eq_zero_or_pos m with rfl | h5
        · refine h0 ?_
          have h6 : ν + 1 = 2 * (1 / 2 * (ν + 1)) := by ring
          rw [h6, hm]; simp
        · have : (1 : ℝ) ≤ m := by exact_mod_cast h5
          linarith
      rw [struveMellin_eq h0 (by simp; linarith) (by simp; linarith), show ν + 1 - ν - 1 = 0 by ring, cpow_zero, mul_one,
        show ν - 1 / 2 * (ν + 1) + 1 = 1 / 2 * (ν + 1) by ring, mul_div_cancel_left₀ _ hG, Complex.cot_eq_cos_div_sin, Complex.tan,
        show 1 / 2 * (π : ℂ) * (ν + 1) = 1 / 2 * π * ν + π / 2 by ring, Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two, div_neg]
  rwa [e2] at h

end Azurite.DLMF
