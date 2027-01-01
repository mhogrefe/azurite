/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Schlafli
public import Azurite.Texts.DLMF.Chapter11.Section9Asymp
public import Azurite.Texts.DLMF.Chapter11.Section10Series

@[expose] public section

/-!
# DLMF §11.10 The associated Anger–Weber function `𝐀_ν`

* 11.10.4: `angerA`, the integral, for `ℜz > 0`. For `ℜν > 0` it also converges on `ℜz = 0` and is continuous on `ℜz ≥ 0` (`continuousOn_angerA`).
* The analytic continuation to `|ph z| < π` is `angerAc = (S_{0,ν} − νS_{−1,ν})/π` in terms of Lommel's functions (`angerA_eq_angerAc`, `ℜz > 0`;
  `angerA_eq_angerAc_of_re_pos`, `ℜz ≥ 0`, `ℜν > 0`), entire in `ν` and analytic in `z`.
* 11.10.15, 11.10.16: for `ℜz > 0` (`dlmf_11_10_15`, `dlmf_11_10_16`; 10.9.6, 10.9.7) and for `|ph z| < π` (`dlmf_11_10_15_slit`, `dlmf_11_10_16_slit`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 11.10.4**: `𝐀_ν(z) = (1/π)∫₀^∞ e^{−νt − z sinh t}dt`, `ℜz > 0`, and `ℜz = 0`, `ℜν > 0`. -/
noncomputable def angerA (ν z : ℂ) : ℂ := 1 / π * ∫ t in Ioi (0 : ℝ), cexp (-(ν * t) - z * sinh t)

theorem angerA_eq_schlafliT (ν z : ℂ) : angerA ν z = 1 / π * schlafliT z ν := by
  rw [angerA, schlafliT]; congr 2; funext t; push_cast; congr 1; ring

/-- Absolute convergence of 11.10.4. -/
theorem dlmf_11_10_4 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : IntegrableOn (fun t : ℝ => cexp (-(ν * t) - z * sinh t)) (Ioi 0) := by
  refine (integrableOn_schlafliT hz ν).congr_fun (fun t _ => ?_) measurableSet_Ioi
  push_cast; congr 1; ring

/-- **DLMF 11.10.15**, `ℜz > 0`. -/
theorem dlmf_11_10_15 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : angerJ ν z = besselJ ν z + sin (π * ν) * angerA ν z := by
  have h : ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - ν * θ) = ∫ θ in (0 : ℝ)..π, cos (ν * θ - z * sin θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Complex.cos_neg]; congr 1; push_cast; ring
  rw [dlmf_10_9_6 ν hz, angerA_eq_schlafliT, schlafliT, angerJ, h, mul_comm ν (π : ℂ)]; ring

/-- **DLMF 11.10.16**, `ℜz > 0`. -/
theorem dlmf_11_10_16 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : weberEc ν z = -besselY ν z - cos (π * ν) * angerA ν z - angerA (-ν) z := by
  have h : ∫ θ in (0 : ℝ)..π, sin (z * Real.sin θ - ν * θ) = -∫ θ in (0 : ℝ)..π, sin (ν * θ - z * sin θ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Complex.sin_neg]; congr 1; push_cast; ring
  have h2 : ∫ t in Ioi (0 : ℝ), (cexp (ν * t) + cexp (-(ν * t)) * cos (ν * π)) * cexp (-(z * Real.sinh t)) = schlafliT z (-ν) + cos (π * ν) * schlafliT z ν := by
    rw [schlafliT, schlafliT, ← integral_const_mul, ← integral_add (integrableOn_schlafliT hz (-ν)) ((integrableOn_schlafliT hz ν).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show -(z * (Real.sinh t : ℂ)) - -ν * t = ν * t + -(z * Real.sinh t) by ring, show -(z * (Real.sinh t : ℂ)) - ν * t = -(ν * t) + -(z * Real.sinh t) by ring,
      Complex.exp_add, Complex.exp_add, mul_comm ν (π : ℂ)]
    ring
  rw [dlmf_10_9_7 ν hz, h, h2, angerA_eq_schlafliT, angerA_eq_schlafliT, weberEc]; ring

/-! ### Continuation -/

/-- `𝐀_ν(z) = (S_{0,ν}(z) − νS_{−1,ν}(z))/π`, `|ph z| < π`. -/
noncomputable def angerAc (ν z : ℂ) : ℂ := 1 / π * (lommelS 0 ν z - ν * lommelS (-1) ν z)

theorem differentiable_angerAc_nu {z : ℂ} (hz : z ∈ slitPlane) : Differentiable ℂ fun ν => angerAc ν z :=
  ((differentiable_lommelS_nu 0 hz).sub (differentiable_id.mul (differentiable_lommelS_nu (-1) hz))).const_mul _

theorem differentiableOn_angerAc_z (ν : ℂ) : DifferentiableOn ℂ (angerAc ν) slitPlane :=
  ((dlmf_11_9_1_S 0 ν).1.sub ((dlmf_11_9_1_S (-1) ν).1.const_mul _)).const_mul _

theorem angerAc_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) : angerJ ν z = besselJ ν z + sin (π * ν) * angerAc ν z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hν0 : ν ≠ 0 := by have := hν 0; rwa [Int.cast_zero] at this
  have hR0 : LommelReg 0 ν := by have := lommelReg_of_not_int hν 0; rwa [Int.cast_zero] at this
  have hR1 : LommelReg (-1) ν := by have := lommelReg_of_not_int hν (-1); push_cast at this; exact this
  obtain ⟨h1, h2⟩ := half_sin_cos_ne hν
  have g0 := lommel_gamma_zero ν
  have g1 := lommel_gamma_neg_one hν0
  have p0 : (2 : ℂ) ^ ((0 : ℂ) - 1) = 1 / 2 := by rw [zero_sub, cpow_neg_one]; ring
  have p1 : (2 : ℂ) ^ ((-1 : ℂ) - 1) = 1 / 4 := by rw [show (-1 : ℂ) - 1 = -((2 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]; norm_num
  have t1 : sin (1 / 2 * (0 - ν) * π) = -sin (1 / 2 * π * ν) := by rw [← Complex.sin_neg]; congr 1; ring
  have t2 : cos (1 / 2 * (0 - ν) * π) = cos (1 / 2 * π * ν) := by rw [← Complex.cos_neg]; congr 1; ring
  have t3 : sin (1 / 2 * (-1 - ν) * π) = -cos (1 / 2 * π * ν) := by rw [← Complex.sin_add_pi_div_two, ← Complex.sin_neg]; congr 1; ring
  have t4 : cos (1 / 2 * (-1 - ν) * π) = -sin (1 / 2 * π * ν) := by rw [← Complex.cos_add_pi_div_two, ← Complex.cos_neg]; congr 1; ring
  have hsq := Complex.sin_sq_add_cos_sq (1 / 2 * π * ν)
  rw [angerAc, dlmf_11_9_5 hR0, dlmf_11_9_5 hR1, dlmf_11_10_17 hν, p0, p1, t1, t2, t3, t4, show (π : ℂ) * ν = 2 * (1 / 2 * π * ν) by ring, Complex.sin_two_mul]
  generalize Gamma (1 / 2 * 0 + 1 / 2 * ν + 1 / 2) = G1 at *
  generalize Gamma (1 / 2 * 0 - 1 / 2 * ν + 1 / 2) = G2 at *
  generalize Gamma (1 / 2 * -1 + 1 / 2 * ν + 1 / 2) = G3 at *
  generalize Gamma (1 / 2 * -1 - 1 / 2 * ν + 1 / 2) = G4 at *
  generalize sin (1 / 2 * π * ν) = s at *
  generalize cos (1 / 2 * π * ν) = c at *
  have g0' : G1 * G2 * c = π := by rw [g0]; field_simp
  have g1' : ν * (G3 * G4) * s = -(2 * π) := by rw [g1]; field_simp
  field_simp
  linear_combination (4 * s * (s * besselJ ν z + c * besselY ν z)) * g0' + (2 * c * (-(c * besselJ ν z) + s * besselY ν z)) * g1' + (4 * π * besselJ ν z) * hsq

/-- **DLMF 11.10.15** for the continuation, `|ph z| < π`. -/
theorem dlmf_11_10_15_slit (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : angerJ ν z = besselJ ν z + sin (π * ν) * angerAc ν z := by
  by_cases h : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := h
    have hc : Continuous fun ν : ℂ => besselJ ν z + sin (π * ν) * angerAc ν z :=
      (dlmf_10_2_2_entire_nu (slitPlane_ne_zero hz)).continuous.add ((by fun_prop : Continuous fun ν : ℂ => sin (π * ν)).mul (differentiable_angerAc_nu hz).continuous)
    exact tendsto_nhds_unique (tendsto_of_eq_off_int (differentiable_angerJ_nu z).continuous (fun _ hν => (angerAc_of_not_int hν z).symm) n)
      ((hc.tendsto _).mono_left nhdsWithin_le_nhds)
  · push Not at h; exact angerAc_of_not_int h z

theorem differentiable_angerA_nu {z : ℂ} (hz : 0 < z.re) : Differentiable ℂ fun ν => angerA ν z := by
  have h : DifferentiableOn ℂ (fun ν => ∫ t in Ioi (0 : ℝ), cexp (-(ν * t) - z * sinh t)) univ := by
    refine differentiableOn_param_integral measurableSet_Ioi isOpen_univ
      (fun ν => (by fun_prop : Continuous fun t : ℝ => cexp (-(ν * t) - z * sinh t)).aestronglyMeasurable) (fun t _ => by fun_prop) fun ν₀ _ => ?_
    refine ⟨1, one_pos, fun t => Real.exp ((‖ν₀‖ + 1) * t - z.re * Real.sinh t), integrableOn_exp_mul_sub_sinh _ hz, fun ν hν t ht => ?_⟩
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    rw [Complex.norm_exp, Real.exp_le_exp, ← ofReal_sinh, sub_re, neg_re, re_mul_ofReal, re_mul_ofReal]
    have h1 : -ν.re ≤ ‖ν₀‖ + 1 := by
      have h2 := norm_le_norm_add_norm_sub' ν ν₀
      have h3 := (neg_le_abs ν.re).trans (abs_re_le_norm ν)
      linarith
    nlinarith
  exact (differentiableOn_univ.1 h).const_mul _

/-- The integral 11.10.4 is `angerAc` for `ℜz > 0`. -/
theorem angerA_eq_angerAc (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : angerA ν z = angerAc ν z := by
  have hsl : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hz)
  have key : ∀ ν : ℂ, (∀ n : ℤ, ν ≠ n) → angerAc ν z = angerA ν z := fun ν hν => by
    have hs : sin (π * ν) ≠ 0 := by rw [mul_comm]; exact (sin_mul_pi_ne_zero_iff ν).2 hν
    have h1 := dlmf_11_10_15 ν hz
    rw [angerAc_of_not_int hν z] at h1
    exact mul_left_cancel₀ hs (add_left_cancel h1)
  by_cases h : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := h
    exact tendsto_nhds_unique (tendsto_of_eq_off_int (differentiable_angerA_nu hz).continuous key n)
      (((differentiable_angerAc_nu hsl).continuous.tendsto _).mono_left nhdsWithin_le_nhds)
  · push Not at h; exact (key ν h).symm

/-- **DLMF 11.10.16** for the continuation, `|ph z| < π`. -/
theorem dlmf_11_10_16_slit (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : weberEc ν z = -besselY ν z - cos (π * ν) * angerAc ν z - angerAc (-ν) z := by
  refine eqOn_slitPlane_of_re_pos (G := fun z => -besselY ν z - cos (π * ν) * angerAc ν z - angerAc (-ν) z) (differentiable_weberEc_z ν).differentiableOn
    (((isODESolution_besselY ν).1.neg.sub ((differentiableOn_angerAc_z ν).const_mul _)).sub (differentiableOn_angerAc_z (-ν))) (fun z hz => ?_) hz
  rw [dlmf_11_10_16 ν hz, angerA_eq_angerAc ν hz, angerA_eq_angerAc (-ν) hz]

/-- **DLMF 11.10.4** for `ℜν > 0`: the integral converges absolutely for `ℜz ≥ 0` and is continuous there. -/
theorem continuousOn_angerA {ν : ℂ} (hν : 0 < ν.re) : (∀ z : ℂ, 0 ≤ z.re → IntegrableOn (fun t : ℝ => cexp (-(ν * t) - z * sinh t)) (Ioi 0)) ∧
    ContinuousOn (angerA ν) {z | 0 ≤ z.re} := by
  have hm : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => cexp (-(ν * t) - z * sinh t)) (volume.restrict (Ioi 0)) := fun z =>
    (by fun_prop : Continuous fun t : ℝ => cexp (-(ν * t) - z * sinh t)).aestronglyMeasurable
  have hb : ∀ z : ℂ, 0 ≤ z.re → ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ‖cexp (-(ν * t) - z * sinh t)‖ ≤ Real.exp (-ν.re * t) := fun z hz => by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Complex.norm_exp, Real.exp_le_exp, ← ofReal_sinh, sub_re, neg_re, re_mul_ofReal, re_mul_ofReal]
    have := mul_nonneg hz (Real.sinh_nonneg_iff.2 (le_of_lt ht))
    linarith
  have hi := exp_neg_integrableOn_Ioi 0 hν
  refine ⟨fun z hz => Integrable.mono' hi (hm z) (hb z hz), ?_⟩
  exact (continuousOn_of_dominated (fun z _ => hm z) (fun z hz => hb z hz) hi (Eventually.of_forall fun t => by fun_prop)).const_smul (1 / π : ℂ)

/-- **DLMF 11.10.4** "also applies when `ℜz = 0` and `ℜν > 0`": the integral is the continuation. -/
theorem angerA_eq_angerAc_of_re_pos {ν : ℂ} (hν : 0 < ν.re) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) : angerA ν z = angerAc ν z := by
  have hsl : z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hz.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr fun hi => hz0 (Complex.ext h.symm hi)
  have hp : Tendsto (fun e : ℝ => z + e) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun e : ℝ => z + e) (𝓝 0) (𝓝 (z + (0 : ℝ))) := (by fun_prop : Continuous fun e : ℝ => z + e).tendsto 0
    rw [ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hre : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < (z + e).re := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have : (0 : ℝ) < e := he
    rw [add_re, ofReal_re]; linarith
  have h1 : Tendsto (fun e : ℝ => angerA ν (z + e)) (𝓝[>] 0) (𝓝 (angerA ν z)) :=
    ((continuousOn_angerA hν).2 z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, hre.mono fun e he => le_of_lt he⟩)
  have h2 : Tendsto (fun e : ℝ => angerAc ν (z + e)) (𝓝[>] 0) (𝓝 (angerAc ν z)) :=
    ((differentiableOn_angerAc_z ν).differentiableAt (isOpen_slitPlane.mem_nhds hsl)).continuousAt.tendsto.comp hp
  exact tendsto_nhds_unique (h1.congr' (hre.mono fun e he => angerA_eq_angerAc ν he)) h2

end Azurite.DLMF
