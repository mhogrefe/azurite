/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18AsympN
public import Azurite.Texts.DLMF.Chapter10.Section9

@[expose] public section

/-!
# DLMF 10.18.18: the phase `θ_ν` near `x = 1`

For `ν ≥ 0` and `0 < x ≤ 1`, `J_ν(x) > 0` (Poisson's integral 10.9.4, `besselJr_pos`). So
`θ_ν(x) ∈ (−π/2, π/2)` there and `θ_ν(1) = arctan(Y_ν(1)/J_ν(1))` (`besselTheta_one`), a continuous
function of `ν` (`continuousOn_besselTheta_one`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `J_ν(x) > 0` for `ν ≥ 0`, `0 < x ≤ 1` (Poisson's integral 10.9.4). -/
theorem besselJr_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < besselJr ν x := by
  have h := dlmf_10_9_4_t (ν := (ν : ℂ)) (by simp; linarith) (x : ℂ)
  set f : ℝ → ℝ := fun s => (1 - s ^ 2) ^ (ν - 1 / 2) * Real.cos (x * s)
  have hf : EqOn (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) * Complex.cos (x * s))
      (fun s => (f s : ℂ)) (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    show ((1 - s ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) * Complex.cos (x * s) = ((f s : ℝ) : ℂ)
    rw [show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h0]
    simp only [f]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_ofReal,
    half_cpow_ofReal hx ν, show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal] at h
  have hint : 0 < ∫ s in (0 : ℝ)..1, f s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) one_pos
    · exact (intervalIntegrable_one_sub_sq_rpow (by linarith)).mul_continuousOn
        (by fun_prop)
    · have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      refine mul_pos (Real.rpow_pos_of_pos h1 _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
      · nlinarith [Real.pi_pos, hs.1]
      · have : x * s < 1 := by nlinarith [hs.1, hs.2]
        linarith [Real.pi_gt_three]
  have hΓ : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by positivity) ν
  rw [besselJr, h]
  have e : (2 : ℂ) * (((x / 2) ^ ν : ℝ) : ℂ) / (((√π : ℝ) : ℂ) * (Real.Gamma (ν + 1 / 2) : ℂ)) *
      ((∫ s in (0 : ℝ)..1, f s : ℝ) : ℂ) =
      ((2 * (x / 2) ^ ν / (√π * Real.Gamma (ν + 1 / 2)) * ∫ s in (0 : ℝ)..1, f s : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, ofReal_re]
  have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  positivity

theorem continuousOn_besselTheta (ν : ℝ) (hν : 0 ≤ ν) : ContinuousOn (besselTheta ν) (Ioi 0) :=
  fun _ hx => (hasDerivAt_besselTheta hν hx).continuousAt.continuousWithinAt

theorem strictMonoOn_besselTheta {ν : ℝ} (hν : 0 ≤ ν) : StrictMonoOn (besselTheta ν) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_besselTheta ν hν) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_besselTheta hν hx).deriv]
  have := besselM_pos ν hx
  have hx' : (0 : ℝ) < x := hx
  positivity

/-- `−π/2 < θ_ν(x) < π/2` for `ν ≥ 0`, `0 < x ≤ 1`. -/
theorem besselTheta_mem {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    -(π / 2) < besselTheta ν x ∧ besselTheta ν x < π / 2 := by
  have hmono := strictMonoOn_besselTheta hν
  have hlim := (dlmf_10_18_3 hν).1
  constructor
  · have hx2 : (0 : ℝ) < x / 2 := by positivity
    have h1 : -(π / 2) ≤ besselTheta ν (x / 2) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with s hs
      exact (hmono.monotoneOn hs.1 hx2 hs.2.le)
    have h2 := hmono hx2 (show (0 : ℝ) < x from hx) (by linarith)
    linarith
  · by_contra hc
    push Not at hc
    obtain ⟨s0, hs0, hs0x⟩ : ∃ s0, 0 < s0 ∧ s0 ≤ x ∧ besselTheta ν s0 < π / 2 := by
      have hev := hlim.eventually (gt_mem_nhds (show -(π / 2) < π / 2 by linarith [Real.pi_pos]))
      obtain ⟨s, hs⟩ := (hev.and (Ioo_mem_nhdsGT hx)).exists
      exact ⟨s, hs.2.1, hs.2.2.le, hs.1⟩
    obtain ⟨hs0x, hθs0⟩ := hs0x
    have hcont : ContinuousOn (besselTheta ν) (Icc s0 x) :=
      (continuousOn_besselTheta ν hν).mono fun t ht => lt_of_lt_of_le hs0 ht.1
    obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc hs0x hcont ⟨hθs0.le, hc⟩
    have hspos : 0 < s := lt_of_lt_of_le hs0 hs.1
    have hJ := besselJr_pos hν hspos (hs.2.trans hx1)
    rw [besselJr_eq_cos hν hspos, hθs, Real.cos_pi_div_two, mul_zero] at hJ
    exact lt_irrefl 0 hJ

/-- `θ_ν(1) = arctan(Y_ν(1)/J_ν(1))` for `ν ≥ 0`. -/
theorem besselTheta_one {ν : ℝ} (hν : 0 ≤ ν) :
    besselTheta ν 1 = Real.arctan (besselYr ν 1 / besselJr ν 1) := by
  obtain ⟨h1, h2⟩ := besselTheta_mem hν one_pos le_rfl
  have hM := besselM_pos ν one_pos
  have hc : 0 < Real.cos (besselTheta ν 1) := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  rw [besselYr_eq_sin hν one_pos, besselJr_eq_cos hν one_pos,
    show besselM ν 1 * Real.sin (besselTheta ν 1) / (besselM ν 1 * Real.cos (besselTheta ν 1)) =
      Real.tan (besselTheta ν 1) by rw [Real.tan_eq_sin_div_cos]; field_simp,
    Real.arctan_tan h1 h2]

/-- `ν ↦ θ_ν(1)` is continuous on `[0, ∞)`. -/
theorem continuousOn_besselTheta_one : ContinuousOn (fun ν => besselTheta ν 1) (Ici 0) := by
  have hJ : Continuous fun ν : ℝ => besselJr ν 1 := by
    unfold besselJr
    exact Complex.continuous_re.comp (((dlmf_10_2_2_entire_nu (z := ((1 : ℝ) : ℂ))
      (by simp)).continuous).comp Complex.continuous_ofReal)
  have hY : Continuous fun ν : ℝ => besselYr ν 1 := by
    unfold besselYr
    exact Complex.continuous_re.comp (((dlmf_10_2_3_entire_nu (z := ((1 : ℝ) : ℂ))
      (by simp)).continuous).comp Complex.continuous_ofReal)
  refine (Real.continuous_arctan.comp_continuousOn
    (hY.continuousOn.div hJ.continuousOn fun ν hν => (besselJr_pos hν one_pos le_rfl).ne')).congr
    fun ν hν => besselTheta_one hν

end Azurite.DLMF
