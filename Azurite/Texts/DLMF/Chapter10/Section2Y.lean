/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section2Nu
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# DLMF §10.2(ii): `Y_ν`, `H^{(1)}_ν`, `H^{(2)}_ν`, cylinder functions

* **10.2.3** (`besselY`, `dlmf_10_2_3`): `Y_ν = (J_ν cos νπ − J_{−ν})/sin νπ` for `ν ∉ ℤ`.
* **10.2.4** (`dlmf_10_2_4`): for `ν = n ∈ ℤ` the definition is DLMF's limiting value
  `(1/π) ∂J_ν/∂ν|_{ν=n} + ((−1)^n/π) ∂J_ν/∂ν|_{ν=−n}`; that this is the limit of 10.2.3 as `ν → n`
  (`z ≠ 0`) is `dlmf_10_2_4_limit` (l'Hôpital, with `J_{−n} = (−1)^n J_n`).
* `Y_ν` solves 10.2.1 (`isODESolution_besselY`, `dlmf_10_2_1_besselY`): for `ν ∉ ℤ` as a
  combination of `J_{±ν}`, for `ν = n` from `z² D″ + z D′ + (z² − n²) D = 2n J_n` (`besselJD_ode`).
* For fixed `z ≠ 0`, `Y_ν(z)` is entire in `ν` (`dlmf_10_2_3_entire_nu`; removable singularities
  at the integers); `J_ν(x)`, `Y_ν(x)` are real for real `ν` and `x > 0` (`besselJ_ofReal_im`,
  `besselY_ofReal_im`).
* Hankel functions: here `H^{(1)}_ν = J_ν + iY_ν`, `H^{(2)}_ν = J_ν − iY_ν` (`hankelH1`,
  `hankelH2`; DLMF 10.4.3). DLMF characterizes them by their behaviour at infinity
  (10.2.5, 10.2.6), which needs Hankel's expansions (§10.17); those two are deferred. They solve
  10.2.1 and are entire in `ν` (`isODESolution_hankelH1`, `dlmf_10_2_5_entire_nu`, …).
* Cylinder functions `𝒞_ν = A J_ν + B Y_ν` (`cylinderC`, `cylinderC_combination`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Preliminaries -/

theorem cos_int_mul_pi_complex (n : ℤ) : cos ((n : ℂ) * π) = (-1 : ℂ) ^ n := by
  rw [show (n : ℂ) * π = ((n * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, Real.cos_int_mul_pi]
  rw [ofReal_zpow]; norm_num

theorem sin_int_mul_pi_complex (n : ℤ) : sin ((n : ℂ) * π) = 0 := Complex.sin_int_mul_pi n

theorem neg_one_zpow_mul_self (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_zpow]; norm_num

theorem sin_mul_pi_ne_zero_iff (ν : ℂ) : sin (ν * π) ≠ 0 ↔ ∀ n : ℤ, ν ≠ n := by
  rw [Ne, Complex.sin_eq_zero_iff]
  constructor
  · rintro h n rfl; exact h ⟨n, rfl⟩
  · rintro h ⟨k, hk⟩
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    exact h k (mul_right_cancel₀ hπ hk)

/-- `J_{−n} = (−1)^n J_n`. -/
theorem besselJ_neg_int (n : ℤ) (z : ℂ) : besselJ (-(n : ℂ)) z = (-1 : ℂ) ^ n * besselJ n z := by
  rw [besselJ_eq_complexBesselJ, besselJ_eq_complexBesselJ, ← Complex.besselJ_neg_int]

/-- Values and derivatives from `HasDerivAt` on an open set. -/
theorem deriv2_of_hasDerivAt {w w1 : ℂ → ℂ} {w2 z : ℂ} {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (h1 : ∀ x ∈ U, HasDerivAt w (w1 x) x) (h2 : HasDerivAt w1 w2 z) :
    deriv w z = w1 z ∧ deriv (deriv w) z = w2 := by
  refine ⟨(h1 z hz).deriv, ?_⟩
  have : deriv w =ᶠ[𝓝 z] w1 :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun x hx => (h1 x hx).deriv
  rw [this.deriv_eq, h2.deriv]

/-- The `deriv` form of 10.2.1 from `IsODESolution`. -/
theorem bessel_eq_of_isODESolution {ν : ℂ} {w : ℂ → ℂ}
    (hw : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) w) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv w) z + z * deriv w z + (z ^ 2 - ν ^ 2) * w z = 0 := by
  have h := hw.2 z hz
  have hz0 := slitPlane_ne_zero hz
  field_simp at h
  linear_combination h

theorem isODESolution_besselJ_neg (ν : ℂ) :
    IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (besselJ (-ν)) := by
  simpa [neg_sq] using isODESolution_besselJ (-ν)

/-! ### `Y_ν` -/

/-- **DLMF 10.2.3–10.2.4**: the Bessel function of the second kind. For `ν ∉ ℤ`,
`Y_ν(z) = (J_ν(z) cos νπ − J_{−ν}(z))/sin νπ`; for `ν = n ∈ ℤ` the limiting value
`(1/π) ∂J_ν(z)/∂ν|_{ν=n} + (cos nπ/π) ∂J_ν(z)/∂ν|_{ν=−n}` (`cos nπ = (−1)^n`). -/
noncomputable def besselY (ν z : ℂ) : ℂ := by
  classical exact
  if ∃ n : ℤ, ν = n then 1 / π * besselJD ν z + cos (ν * π) / π * besselJD (-ν) z
  else (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π)

/-- **DLMF 10.2.3**. -/
theorem dlmf_10_2_3 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselY ν z = (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π) := by
  have hc : ¬ ∃ n : ℤ, ν = n := by rintro ⟨n, rfl⟩; exact hν n rfl
  simp only [besselY, hc, ↓reduceIte]

/-- **DLMF 10.2.4**. -/
theorem dlmf_10_2_4 (n : ℤ) (z : ℂ) :
    besselY n z = 1 / π * besselJD n z + (-1 : ℂ) ^ n / π * besselJD (-(n : ℂ)) z := by
  have hc : ∃ m : ℤ, (n : ℂ) = m := ⟨n, rfl⟩
  simp only [besselY, hc, ↓reduceIte, cos_int_mul_pi_complex]

/-- **DLMF 10.2.4** as the limiting value of 10.2.3: for `z ≠ 0`,
`(J_ν cos νπ − J_{−ν})/sin νπ → Y_n` as `ν → n`. -/
theorem dlmf_10_2_4_limit (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν => (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π))
      (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z)) := by
  set f : ℂ → ℂ := fun ν => besselJ ν z * cos (ν * π) - besselJ (-ν) z
  set g : ℂ → ℂ := fun ν => sin (ν * π)
  have hf : HasDerivAt f (besselJD n z * cos (n * π) + besselJ n z * (-sin (n * π) * π) -
      besselJD (-(n : ℂ)) z * (-1)) n := by
    have hJ := hasDerivAt_besselJ_nu (n : ℂ) hz
    have hJn := (hasDerivAt_besselJ_nu (-(n : ℂ)) hz).comp (n : ℂ) (hasDerivAt_neg (n : ℂ))
    have hc := ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).ccos
    rw [← besselJD_eq _ hz] at hJ hJn
    exact (hJ.mul (hc.congr_deriv (by simp))).sub hJn
  have hg : HasDerivAt g (cos (n * π) * π) n := by
    have := ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).csin
    exact this.congr_deriv (by simp)
  have hf0 : f n = 0 := by
    simp only [f, cos_int_mul_pi_complex, besselJ_neg_int]; ring
  have hg0 : g n = 0 := sin_int_mul_pi_complex n
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hc : cos ((n : ℂ) * π) ≠ 0 := by
    rw [cos_int_mul_pi_complex]; exact zpow_ne_zero _ (by norm_num)
  have hlim := ((hasDerivAt_iff_tendsto_slope.1 hf).div (hasDerivAt_iff_tendsto_slope.1 hg)
    (mul_ne_zero hc hπ))
  have hval : (besselJD n z * cos (n * π) + besselJ n z * (-sin (n * π) * π) -
      besselJD (-(n : ℂ)) z * (-1)) / (cos (n * π) * π) = besselY n z := by
    rw [dlmf_10_2_4, sin_int_mul_pi_complex, cos_int_mul_pi_complex]
    have h1 := neg_one_zpow_mul_self n
    have h2 : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
    field_simp
    linear_combination (-besselJD (-(n : ℂ)) z) * h1
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hν' : ν - n ≠ 0 := sub_ne_zero.2 hν
  simp only [Pi.div_apply, slope_def_field, hf0, hg0, sub_zero, f, g]
  rw [div_div_div_cancel_right₀ hν']

/-! ### `Y_ν` solves Bessel's equation -/

theorem besselY_eq_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) :
    besselY ν = fun z => cos (ν * π) / sin (ν * π) * besselJ ν z +
      (-1 / sin (ν * π)) * besselJ (-ν) z :=
  funext fun z => by rw [dlmf_10_2_3 hν]; ring

theorem besselY_int_eq (n : ℤ) :
    besselY n = fun z => 1 / π * besselJD n z + (-1 : ℂ) ^ n / π * besselJD (-(n : ℂ)) z :=
  funext (dlmf_10_2_4 n)

theorem isODESolution_besselY (ν : ℂ) :
    IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (besselY ν) := by
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    rw [besselY_int_eq]
    have hd : ∀ x ∈ slitPlane, HasDerivAt
        (fun z => 1 / (π : ℂ) * besselJD n z + (-1 : ℂ) ^ n / π * besselJD (-(n : ℂ)) z)
        (1 / (π : ℂ) * besselJDz1 n x + (-1 : ℂ) ^ n / π * besselJDz1 (-(n : ℂ)) x) x :=
      fun x hx => ((hasDerivAt_besselJD _ hx).const_mul _).add
        ((hasDerivAt_besselJD _ hx).const_mul _)
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
    have h2 : HasDerivAt
        (fun x => 1 / (π : ℂ) * besselJDz1 n x + (-1 : ℂ) ^ n / π * besselJDz1 (-(n : ℂ)) x)
        (1 / (π : ℂ) * besselJDz2 n z + (-1 : ℂ) ^ n / π * besselJDz2 (-(n : ℂ)) z) z :=
      ((hasDerivAt_besselJDz1 _ hz).const_mul _).add ((hasDerivAt_besselJDz1 _ hz).const_mul _)
    obtain ⟨d1, d2⟩ := deriv2_of_hasDerivAt isOpen_slitPlane hz hd h2
    rw [d1, d2]
    beta_reduce
    have hz0 := slitPlane_ne_zero hz
    have o1 := besselJDz_ode (n : ℂ) hz
    have o2 := besselJDz_ode (-(n : ℂ)) hz
    rw [neg_sq, besselJ_neg_int] at o2
    rw [besselJD_eq _ hz0, besselJD_eq _ hz0]
    have h1 := neg_one_zpow_mul_self n
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have e1 : besselJDz (n : ℂ) z = log (1 / 2 * z) * besselJ n z +
        (1 / 2 * z) ^ (n : ℂ) * qser (besselCD n) z := rfl
    have e2 : besselJDz (-(n : ℂ)) z = log (1 / 2 * z) * besselJ (-(n : ℂ)) z +
        (1 / 2 * z) ^ (-(n : ℂ)) * qser (besselCD (-(n : ℂ))) z := rfl
    rw [← e1, ← e2]
    linear_combination (norm := (field_simp; ring))
      (1 / (π * z ^ 2)) * o1 + ((-1 : ℂ) ^ n / (π * z ^ 2)) * o2 +
        (-2 * n * besselJ n z / (π * z ^ 2)) * h1
  · push Not at hν
    rw [besselY_eq_of_not_int hν]
    exact (isODESolution_besselJ ν).linearCombo isOpen_slitPlane (isODESolution_besselJ_neg ν) _ _

/-- **DLMF 10.2.1** for `Y_ν`. -/
theorem dlmf_10_2_1_besselY (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselY ν)) z + z * deriv (besselY ν) z +
      (z ^ 2 - ν ^ 2) * besselY ν z = 0 :=
  bessel_eq_of_isODESolution (isODESolution_besselY ν) hz

/-! ### `Y_ν(z)` as a function of `ν` -/

theorem differentiableAt_besselY_nu_of_not_int {z : ℂ} (hz : z ≠ 0) {ν₀ : ℂ}
    (hν₀ : sin (ν₀ * π) ≠ 0) : DifferentiableAt ℂ (fun ν => besselY ν z) ν₀ := by
  have hopen : IsOpen {ν : ℂ | sin (ν * π) ≠ 0} :=
    isOpen_ne_fun (Complex.continuous_sin.comp (continuous_id.mul continuous_const))
      continuous_const
  have heq : (fun ν => besselY ν z) =ᶠ[𝓝 ν₀]
      fun ν => (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π) :=
    Filter.eventually_of_mem (hopen.mem_nhds hν₀) fun ν hν =>
      dlmf_10_2_3 ((sin_mul_pi_ne_zero_iff ν).1 hν) z
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hJ := dlmf_10_2_2_entire_nu hz
  exact (((hJ ν₀).mul ((differentiableAt_id.mul_const _).ccos)).sub
    ((hJ.comp differentiable_neg) ν₀)).div ((differentiableAt_id.mul_const _).csin) hν₀

/-- **DLMF §10.2(ii)**: for fixed `z ≠ 0`, `Y_ν(z)` is entire in `ν`. -/
theorem dlmf_10_2_3_entire_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun ν => besselY ν z := by
  intro ν₀
  by_cases h : sin (ν₀ * π) ≠ 0
  · exact differentiableAt_besselY_nu_of_not_int hz h
  push Not at h
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ν₀ = n := by
    by_contra hc; push Not at hc; exact (sin_mul_pi_ne_zero_iff ν₀).2 hc h
  subst hn
  have hs : ball (n : ℂ) (1 / 2) ∈ 𝓝 (n : ℂ) := ball_mem_nhds _ (by norm_num)
  have hdiff : DifferentiableOn ℂ (fun ν => besselY ν z) (ball (n : ℂ) (1 / 2)) := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff hs).1 ⟨?_, ?_⟩
    · intro ν hν
      refine (differentiableAt_besselY_nu_of_not_int hz ?_).differentiableWithinAt
      rw [sin_mul_pi_ne_zero_iff]
      rintro m rfl
      obtain ⟨hb, hne⟩ := hν
      rw [mem_ball, dist_eq_norm, ← Int.cast_sub, norm_intCast] at hb
      have : m - n = 0 := by
        by_contra h0
        have : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        linarith
      exact hne (by rw [mem_singleton_iff, show m = n by omega])
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      refine (dlmf_10_2_4_limit n hz).congr' ?_
      filter_upwards [self_mem_nhdsWithin, inter_mem_nhdsWithin _ (ball_mem_nhds (n : ℂ)
        (by norm_num : (0 : ℝ) < 1 / 2))] with ν hν hb
      refine (dlmf_10_2_3 ?_ z).symm
      rintro m rfl
      have hb' := hb.2
      rw [mem_ball, dist_eq_norm, ← Int.cast_sub, norm_intCast] at hb'
      have : m - n = 0 := by
        by_contra h0
        have : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        linarith
      exact hν (by rw [mem_singleton_iff, show m = n by omega])
  exact hdiff.differentiableAt hs

/-! ### Real values -/

/-- A function that is real on the real axis has a real derivative there. -/
theorem im_deriv_eq_zero_of_real {f : ℂ → ℂ} (hf : ∀ t : ℝ, (f t).im = 0) {f' : ℂ} {t₀ : ℝ}
    (h : HasDerivAt f f' t₀) : f'.im = 0 := by
  have h1 := h.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (f y).im) f'.im t₀ :=
    (imCLM.hasFDerivAt.comp_hasDerivAt t₀ h1)
  have h3 : (fun y : ℝ => (f y).im) = fun _ => 0 := funext hf
  rw [h3] at h2
  exact (h2.unique (hasDerivAt_const _ _)).symm ▸ rfl

/-- `J_ν(x)` is real for real `ν` and `x > 0`. -/
theorem besselJ_ofReal_im (ν : ℝ) {x : ℝ} (hx : 0 < x) : (besselJ ν x).im = 0 := by
  rw [besselJ]
  have hp : ((1 : ℂ) / 2 * x) ^ (ν : ℂ) = (((1 / 2 * x) ^ ν : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]; push_cast; rfl
  have ht : ∀ k : ℕ, (-1 : ℂ) ^ k * (1 / 4 * (x : ℂ) ^ 2) ^ k / (k ! * Gamma ((ν : ℂ) + k + 1)) =
      (((-1) ^ k * (1 / 4 * x ^ 2) ^ k / (k ! * Real.Gamma (ν + k + 1)) : ℝ) : ℂ) := by
    intro k
    rw [show ((ν : ℂ) + k + 1) = ((ν + k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    push_cast; ring
  simp_rw [ht, hp, ← ofReal_tsum, ← ofReal_mul, ofReal_im]

theorem besselJD_ofReal_im (ν : ℝ) {x : ℝ} (hx : 0 < x) : (besselJD ν x).im = 0 :=
  im_deriv_eq_zero_of_real (fun t => besselJ_ofReal_im t hx)
    (dlmf_10_2_2_entire_nu (by exact_mod_cast hx.ne') (ν : ℂ)).hasDerivAt

/-- **DLMF §10.2(ii)**: `J_ν(x)` and `Y_ν(x)` are real when `ν` is real and `ph x = 0`. -/
theorem besselY_ofReal_im (ν : ℝ) {x : ℝ} (hx : 0 < x) : (besselY ν x).im = 0 := by
  by_cases h : ∃ n : ℤ, (ν : ℂ) = n
  · obtain ⟨n, hn⟩ := h
    rw [hn, dlmf_10_2_4]
    have h1 := besselJD_ofReal_im (n : ℝ) hx
    have h2 := besselJD_ofReal_im (-(n : ℝ)) hx
    push_cast at h1 h2
    have hs : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hs]
    simp only [add_im, mul_im, div_re, div_im, ofReal_re, ofReal_im, one_re, one_im, h1, h2]
    simp
  · push Not at h
    rw [dlmf_10_2_3 h]
    have hJ := besselJ_ofReal_im ν hx
    have hJn := besselJ_ofReal_im (-ν) hx
    push_cast at hJn
    have hc : cos ((ν : ℂ) * π) = ((Real.cos (ν * π) : ℝ) : ℂ) := by push_cast; rfl
    have hs : sin ((ν : ℂ) * π) = ((Real.sin (ν * π) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, hs]
    simp only [div_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, hJ, hJn]
    simp

/-! ### Hankel functions -/

/-- `H^{(1)}_ν = J_ν + iY_ν` (DLMF 10.4.3). -/
noncomputable def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + I * besselY ν z

/-- `H^{(2)}_ν = J_ν − iY_ν` (DLMF 10.4.3). -/
noncomputable def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - I * besselY ν z

theorem isODESolution_hankelH1 (ν : ℂ) :
    IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (hankelH1 ν) := by
  have := (isODESolution_besselJ ν).linearCombo isOpen_slitPlane (isODESolution_besselY ν) 1 I
  simp only [one_mul] at this
  exact this

theorem isODESolution_hankelH2 (ν : ℂ) :
    IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (hankelH2 ν) := by
  have := (isODESolution_besselJ ν).linearCombo isOpen_slitPlane (isODESolution_besselY ν) 1 (-I)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
  exact this

/-- **DLMF §10.2(ii)**: `H^{(1)}_ν(z)` is entire in `ν` for fixed `z ≠ 0`. -/
theorem dlmf_10_2_5_entire_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun ν => hankelH1 ν z :=
  (dlmf_10_2_2_entire_nu hz).add ((dlmf_10_2_3_entire_nu hz).const_mul I)

/-- **DLMF §10.2(ii)**: `H^{(2)}_ν(z)` is entire in `ν` for fixed `z ≠ 0`. -/
theorem dlmf_10_2_6_entire_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun ν => hankelH2 ν z :=
  (dlmf_10_2_2_entire_nu hz).sub ((dlmf_10_2_3_entire_nu hz).const_mul I)

/-! ### Cylinder functions -/

/-- **DLMF §10.2(ii)**: a cylinder function `𝒞_ν(z) = A J_ν(z) + B Y_ν(z)`, the coefficients
independent of `z` and `ν` (nontrivial when `(A, B) ≠ (0, 0)`). -/
noncomputable def cylinderC (A B ν z : ℂ) : ℂ := A * besselJ ν z + B * besselY ν z

/-- Every linear combination of `J_ν`, `Y_ν`, `H^{(1)}_ν`, `H^{(2)}_ν` is of this form. -/
theorem cylinderC_combination (a b c d ν z : ℂ) :
    a * besselJ ν z + b * besselY ν z + c * hankelH1 ν z + d * hankelH2 ν z =
      cylinderC (a + c + d) (b + I * c - I * d) ν z := by
  simp only [cylinderC, hankelH1, hankelH2]; ring

theorem cylinderC_besselJ (ν z : ℂ) : besselJ ν z = cylinderC 1 0 ν z := by
  simp [cylinderC]

theorem cylinderC_besselY (ν z : ℂ) : besselY ν z = cylinderC 0 1 ν z := by
  simp [cylinderC]

theorem cylinderC_hankelH1 (ν z : ℂ) : hankelH1 ν z = cylinderC 1 I ν z := by
  simp [cylinderC, hankelH1]

theorem cylinderC_hankelH2 (ν z : ℂ) : hankelH2 ν z = cylinderC 1 (-I) ν z := by
  simp [cylinderC, hankelH2, sub_eq_add_neg]

theorem isODESolution_cylinderC (A B ν : ℂ) :
    IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (cylinderC A B ν) :=
  (isODESolution_besselJ ν).linearCombo isOpen_slitPlane (isODESolution_besselY ν) A B

end Azurite.DLMF
