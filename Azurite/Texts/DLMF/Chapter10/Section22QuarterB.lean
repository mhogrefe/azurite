/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Quarter
public import Azurite.Texts.DLMF.Chapter10.Section22TripY

@[expose] public section

/-!
# DLMF §10.22(v): `z^{1/2}J_ν(z)`, `z^{1/2}H^{(1)}_ν(z)` on the first quadrant

Asymptotics and bounds used on the quarter circles, phases on the imaginary axis, and
`H^{(1)}_ν(z) ≠ 0` for real `ν` on the closed first quadrant (`hankelH1_ne_zero_quad`: Lommel's
integral of `t|H^{(1)}_ν(zt)|²` over `(1, ∞)`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Asymptotics and bounds -/

noncomputable def sJ0 (ν z : ℂ) : ℂ := 1 / 2 * (sH0 ν z + sH0' ν z)

theorem sqrt_two_div_pi_le_one : √(2 / π) ≤ 1 := by
  exact Real.sqrt_le_iff.2 ⟨zero_le_one, by
    rw [one_pow, div_le_one Real.pi_pos]; exact Real.two_le_pi⟩

theorem norm_sH0_le (ν : ℝ) (z : ℂ) : ‖sH0 ν z‖ ≤ Real.exp (-z.im) ∧ ‖sH0' ν z‖ ≤ Real.exp z.im := by
  obtain ⟨n1, n2⟩ := norm_cexp_omega ν z
  constructor
  · rw [sH0, norm_mul, n1, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le sqrt_two_div_pi_le_one
  · rw [sH0', norm_mul, n2, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le sqrt_two_div_pi_le_one

theorem quad_exp_le {z : ℂ} (hz : z ∈ quadI) : Real.exp (-z.im) ≤ Real.exp z.im :=
  Real.exp_le_exp.2 (by linarith [hz.2.1])

theorem norm_sJ0_le (ν : ℝ) {z : ℂ} (hz : z ∈ quadI) : ‖sJ0 ν z‖ ≤ Real.exp z.im := by
  obtain ⟨n1, n2⟩ := norm_sH0_le ν z
  have h1 := quad_exp_le hz
  rw [sJ0, norm_mul]
  have h2 := norm_add_le (sH0 ν z) (sH0' ν z)
  norm_num
  linarith

/-- Leading asymptotics of both functions, and bounds, for `‖z‖ ≥ r` on the quadrant. -/
theorem exists_sJ_sH_asymp (ν : ℝ) : ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ z ∈ quadI, r ≤ ‖z‖ →
    ‖sH ν z - sH0 ν z‖ ≤ C / ‖z‖ * Real.exp (-z.im) ∧
    ‖sJ ν z - sJ0 ν z‖ ≤ C / ‖z‖ * Real.exp z.im ∧
    ‖sH ν z‖ ≤ (1 + C) * Real.exp (-z.im) ∧ ‖sJ ν z‖ ≤ (1 + C) * Real.exp z.im := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sH_asymp ν
  refine ⟨C, r, hC0, hr, fun z hz hzr => ?_⟩
  obtain ⟨h1, h2⟩ := h z hz hzr
  have hz1 : 1 ≤ ‖z‖ := hr.trans hzr
  have hCz : C / ‖z‖ ≤ C := div_le_self hC0 hz1
  have hCz0 : 0 ≤ C / ‖z‖ := by positivity
  have he := quad_exp_le hz
  have h3 : ‖sJ ν z - sJ0 ν z‖ ≤ C / ‖z‖ * Real.exp z.im := by
    have e : sJ ν z - sJ0 ν z = 1 / 2 * ((sH ν z - sH0 ν z) +
        (z ^ (1 / 2 : ℂ) * hankelH2 ν z - sH0' ν z)) := by
      rw [sJ, sJ0, sH, dlmf_10_4_4_J]; ring
    have h4 := norm_add_le (sH ν z - sH0 ν z) (z ^ (1 / 2 : ℂ) * hankelH2 ν z - sH0' ν z)
    have h5 := mul_le_mul_of_nonneg_left he hCz0
    rw [e, norm_mul]
    norm_num
    linarith
  refine ⟨h1, h3, ?_, ?_⟩
  · have h4 := norm_add_le (sH ν z - sH0 ν z) (sH0 ν z)
    rw [sub_add_cancel] at h4
    have h5 := mul_le_mul_of_nonneg_right hCz (Real.exp_pos (-z.im)).le
    linarith [(norm_sH0_le ν z).1]
  · have h4 := norm_add_le (sJ ν z - sJ0 ν z) (sJ0 ν z)
    rw [sub_add_cancel] at h4
    have h5 := mul_le_mul_of_nonneg_right hCz (Real.exp_pos z.im).le
    linarith [norm_sJ0_le ν hz]

theorem exists_bound_annulus {F : ℂ → ℂ} (hF : ContinuousOn F quadI) {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ quadI, ρ ≤ ‖z‖ → ‖z‖ ≤ r → ‖F z‖ ≤ M := by
  set K : Set ℂ := {z | (0 ≤ z.re ∧ 0 ≤ z.im) ∧ ρ ≤ ‖z‖} ∩ Metric.closedBall 0 r
  have hK : IsCompact K := by
    refine (isCompact_closedBall 0 r).inter_left ?_
    exact ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_const continuous_im)).inter (isClosed_le continuous_const continuous_norm)
  have hsub : K ⊆ quadI := fun z hz => ⟨hz.1.1.1, hz.1.1.2, norm_pos_iff.1 (hρ.trans_le hz.1.2)⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono hsub)
  exact ⟨max M 0, le_max_right _ _, fun z hz h1 h2 => (hM z ⟨⟨⟨hz.1, hz.2.1⟩, h1⟩, by
    simpa using h2⟩).trans (le_max_left _ _)⟩

theorem continuousOn_sJ (ν : ℂ) : ContinuousOn (sJ ν) quadI := fun _ hz =>
  (differentiableAt_sJ ν (quad_slit hz)).continuousAt.continuousWithinAt

theorem continuousOn_sH (ν : ℂ) : ContinuousOn (sH ν) quadI := fun _ hz =>
  (differentiableAt_sH ν (quad_slit hz)).continuousAt.continuousWithinAt

theorem norm_half_cpow {z : ℂ} (hz : z ≠ 0) : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by
  have := norm_cpow_of_ne_zero hz (1 / 2 : ℂ)
  rw [this]; norm_num

/-- Extending a power bound from `‖z‖ ≤ 1` to `‖z‖ ≤ r`, after scaling the argument. -/
theorem exists_small_bound {F : ℂ → ℂ} (hF : ContinuousOn F quadI) {A e : ℝ} (hA : 0 ≤ A)
    (h : ∀ z ∈ quadI, ‖z‖ ≤ 1 → ‖F z‖ ≤ A * ‖z‖ ^ e) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ quadI, ‖z‖ ≤ 1 → ‖F (c * z)‖ ≤ C * ‖z‖ ^ e := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_annulus hF one_pos c
  refine ⟨A * c ^ e + M * (1 / c) ^ (-|e|), by positivity, fun z hz hz1 => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have hcn : ‖(c : ℂ) * z‖ = c * ‖z‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hc.le]
  have hp : 0 < ‖z‖ ^ e := Real.rpow_pos_of_pos hn _
  rcases le_total (c * ‖z‖) 1 with h1 | h1
  · have h2 := h _ (quad_mul hz hc) (by rwa [hcn])
    rw [hcn, Real.mul_rpow hc.le hn.le] at h2
    have h3 : 0 ≤ M * (1 / c) ^ (-|e|) * ‖z‖ ^ e := by positivity
    calc _ ≤ _ := h2
      _ ≤ _ := by linarith
  · have h2 := hM _ (quad_mul hz hc) (by rwa [hcn]) (by rw [hcn]; nlinarith)
    have h3 : 1 / c ≤ ‖z‖ := by rw [div_le_iff₀ hc]; linarith
    have h4 : 1 ≤ (1 / c) ^ (-|e|) * ‖z‖ ^ e := by
      have h5 : ‖z‖ ^ |e| ≤ ‖z‖ ^ e := Real.rpow_le_rpow_of_exponent_ge hn hz1 (le_abs_self e)
      have h6 : (1 / c) ^ |e| ≤ ‖z‖ ^ |e| := Real.rpow_le_rpow (by positivity) h3 (abs_nonneg e)
      rw [Real.rpow_neg (by positivity), inv_mul_eq_div, one_le_div (by positivity)]
      exact h6.trans h5
    have h5 : 0 ≤ A * c ^ e * ‖z‖ ^ e := by positivity
    calc _ ≤ M := h2
      _ ≤ M * ((1 / c) ^ (-|e|) * ‖z‖ ^ e) := le_mul_of_one_le_right hM0 h4
      _ ≤ _ := by linarith

theorem exists_sJ_small (ν : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ quadI, ‖z‖ ≤ 1 →
    ‖sJ ν (c * z)‖ ≤ C * ‖z‖ ^ (ν + 1 / 2) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_disk_le (ρ := ‖(ν : ℂ)‖) (norm_nonneg _)
  refine exists_small_bound (continuousOn_sJ ν) hA0 (fun z hz hz1 => ?_) hc
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have h1 := hA ν le_rfl z hz.2.2 hz1
  rw [ofReal_re] at h1
  rw [sJ, norm_mul, norm_half_cpow hz.2.2, Real.rpow_add hn]
  calc _ ≤ ‖z‖ ^ (1 / 2 : ℝ) * (A * ‖z‖ ^ ν) := by gcongr
    _ = _ := by ring

theorem exists_sH_small (ν : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ quadI, ‖z‖ ≤ 1 → ‖sH ν (c * z)‖ ≤ C * ‖z‖ ^ (1 / 2 - |ν| - δ) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_hankel_disk_le ν hδ hδ1
  refine exists_small_bound (continuousOn_sH ν) hA0 (fun z hz hz1 => ?_) hc
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have h1 := (hA z hz.2.2 hz1).1
  rw [ofReal_re] at h1
  rw [sH, norm_mul, norm_half_cpow hz.2.2, show 1 / 2 - |ν| - δ = 1 / 2 + -(|ν| + δ) by ring,
    Real.rpow_add hn]
  calc _ ≤ ‖z‖ ^ (1 / 2 : ℝ) * (A * ‖z‖ ^ (-(|ν| + δ))) := by gcongr
    _ = _ := by ring

/-- `‖z^{1/2}J_ν(z)‖ ≤ Ce^{ℑz}(1 + ‖z‖^μ)`, `μ = min(ν + ½, 0)`. -/
theorem exists_sJ_bound (ν : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ quadI,
    ‖sJ ν z‖ ≤ C * Real.exp z.im * (1 + ‖z‖ ^ min (ν + 1 / 2) 0) := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sJ_sH_asymp ν
  obtain ⟨A, hA0, hA⟩ := exists_sJ_small ν one_pos
  obtain ⟨M, hM0, hM⟩ := exists_bound_annulus (continuousOn_sJ ν) one_pos r
  refine ⟨A + M + (1 + C), by positivity, fun z hz => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have hE : 1 ≤ Real.exp z.im := Real.one_le_exp hz.2.1
  have hE0 := Real.exp_pos z.im
  have hp : 0 < ‖z‖ ^ min (ν + 1 / 2) 0 := Real.rpow_pos_of_pos hn _
  set P := ‖z‖ ^ min (ν + 1 / 2) 0 with hP
  have g1 : (1 : ℝ) ≤ Real.exp z.im * (1 + P) := by nlinarith
  rw [mul_assoc]
  rcases le_total ‖z‖ 1 with h1 | h1
  · have h2 := hA z hz h1
    rw [ofReal_one, one_mul] at h2
    have h3 : ‖z‖ ^ (ν + 1 / 2) ≤ P := Real.rpow_le_rpow_of_exponent_ge hn h1 (min_le_left _ _)
    have h4 : P ≤ Real.exp z.im * (1 + P) := by nlinarith
    calc _ ≤ A * (Real.exp z.im * (1 + P)) := h2.trans (by gcongr; exact h3.trans h4)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rcases le_total ‖z‖ r with h2 | h2
    · calc _ ≤ M := hM z hz h1 h2
        _ ≤ M * (Real.exp z.im * (1 + P)) := le_mul_of_one_le_right hM0 g1
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have h3 := (h z hz h2).2.2.2
      calc _ ≤ (1 + C) * Real.exp z.im := h3
        _ ≤ (1 + C) * (Real.exp z.im * (1 + P)) := by gcongr; nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### The product of square roots, and the axes -/

theorem half_cpow_mul {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {z : ℂ} (hz : z ≠ 0) :
    ((m : ℂ) * z) ^ (1 / 2 : ℂ) * ((M : ℂ) * z) ^ (1 / 2 : ℂ) = ((√m * √M : ℝ) : ℂ) * z := by
  have e : ∀ {x : ℝ}, 0 < x → (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := fun {x} hx => by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; push_cast; rfl
  have h2 : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    rw [← cpow_add _ _ hz]; norm_num
  rw [ofReal_pos_mul_cpow hm, ofReal_pos_mul_cpow hM, e hm, e hM]
  push_cast
  linear_combination ((√m : ℂ) * (√M : ℂ)) * h2

theorem conj_eq_ofReal {z : ℂ} (h : conj z = z) : ∃ r : ℝ, z = r := conj_eq_iff_real.1 h

theorem besselJ_real_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJ ν x = ((besselJ (ν : ℂ) x).re : ℝ) := by
  have h := conj_besselJ_ofReal hx (ν : ℂ)
  rw [conj_ofReal] at h
  exact (conj_eq_iff_re.1 h).symm

theorem hankelH1_re_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (hankelH1 (ν : ℂ) x).re = (besselJ (ν : ℂ) x).re := by
  have h1 := conj_hankelH1_ofReal hx (ν : ℂ)
  rw [conj_ofReal] at h1
  have h2 : besselJ (ν : ℂ) (x : ℂ) = 1 / 2 * (hankelH1 ν x + conj (hankelH1 ν x)) := by
    rw [h1, dlmf_10_4_4_J]
  rw [h2, add_conj]
  simp

/-- `J_ν(is) = e^{νπi/2}j`, `j` real. -/
theorem besselJ_I_mul_real (ν : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ j : ℝ, besselJ ν (I * s) = cexp (ν * π * I / 2) * j := by
  have hre : 0 < (s : ℂ).re := by rwa [ofReal_re]
  have h : conj (besselI ν s) = besselI ν s := by
    rw [besselI, map_mul, Complex.conj_tsum]
    congr 1
    · have h1 : 0 < 1 / 2 * s := by positivity
      have h2 := conj_ofReal_cpow h1 (ν : ℂ)
      rw [conj_ofReal] at h2
      push_cast at h2
      exact h2
    · refine tsum_congr fun k => ?_
      rw [map_div₀, map_mul, map_pow, ← Complex.Gamma_conj]
      simp only [map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat, conj_ofReal, map_natCast]
  obtain ⟨j, hj⟩ := conj_eq_ofReal h
  exact ⟨j, by rw [besselJ_I_mul hre, hj]⟩

/-- `H^{(1)}_ν(is) = −ie^{−νπi/2}k`, `k > 0`. -/
theorem hankelH1_I_mul_real (ν : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ k : ℝ, k ≠ 0 ∧ hankelH1 ν (I * s) = cexp (-(ν * π * I / 2)) * (-I * k) := by
  have hre : 0 < (s : ℂ).re := by rwa [ofReal_re]
  have h1 := besselK_eq_hankelH1 (ν : ℂ) hre
  have h2 := norm_besselK_real ν s hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine ⟨2 / π * ‖besselK (ν : ℂ) (s : ℂ)‖, mul_ne_zero (by positivity) ?_, ?_⟩
  · rw [norm_ne_zero_iff, besselK_eq_integral _ hre]
    have hr : ∀ t : ℝ, cexp (-((s : ℂ) * Real.cosh t) - (ν : ℂ) * t) =
        ((Real.exp (-(s * Real.cosh t) - ν * t) : ℝ) : ℂ) := fun t => by push_cast; rfl
    have hi := integrable_besselK_integrand (ν : ℂ) hre
    simp only [hr] at hi ⊢
    rw [integral_complex_ofReal]
    refine mul_ne_zero (by norm_num) (ofReal_ne_zero.2 (ne_of_gt ?_))
    exact integral_exp_pos (by simpa only [RCLike.re_to_complex, ofReal_re] using hi.re)
  · have h3 : hankelH1 ν (I * s) = 2 / (π * I) * cexp (-(ν * π * I / 2)) * besselK ν s := by
      rw [h1]
      have hI := I_ne_zero
      calc _ = (cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2)) * hankelH1 ν (I * s) := by
            rw [hE, one_mul]
        _ = _ := by field_simp
    rw [h3, show (2 : ℂ) / (π * I) = -I * (2 / π) by
      rw [div_mul_eq_div_div, div_I]; ring, ofReal_mul, ← h2]
    push_cast; ring

/-! ### Zeros -/

/-- For real `ν`, `H^{(1)}_ν` has no zero on the closed first quadrant. -/
theorem hankelH1_ne_zero_quad (ν : ℝ) {z : ℂ} (hz : z ∈ quadI) : hankelH1 ν z ≠ 0 := by
  rcases hz.2.1.eq_or_lt with him | him
  · have hre : 0 < z.re := lt_of_le_of_ne hz.1 fun h => hz.2.2 (Complex.ext h.symm him.symm)
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← him])
    rw [e]; exact hankelH1_ofReal_ne_zero ν hre
  rcases hz.1.eq_or_lt with hre | hre
  · have e : z = I * (z.im : ℂ) := Complex.ext (by simp [← hre]) (by simp)
    obtain ⟨k, hk, h⟩ := hankelH1_I_mul_real ν him
    rw [e, h]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ofReal_ne_zero.2 hk))
  intro h0
  have hslit : ∀ t : ℝ, 0 < t → z * t ∈ slitPlane := fun t ht => by
    rw [mul_comm]; exact quad_slit (quad_mul hz ht)
  have hslit' : ∀ t : ℝ, 0 < t → conj z * t ∈ slitPlane := fun t ht => by
    rw [mem_slitPlane_iff]; left; rw [re_mul_ofReal, conj_re]; positivity
  have hconj : ∀ (e : ℝ) (t : ℝ), 0 < t → hankelH2 e (conj z * t) = conj (hankelH1 e (z * t)) :=
    fun e t ht => by
      have hq := quad_mul hz ht
      have harg : (conj z * t).arg ≠ π := by
        intro h; have := (arg_eq_pi_iff.1 h).1
        rw [re_mul_ofReal, conj_re] at this; nlinarith
      have hne : conj z * (t : ℂ) ≠ 0 := slitPlane_ne_zero (hslit' t ht)
      have h1 := hankelH1_conj_general (e : ℂ) harg hne
      rw [conj_ofReal, map_mul, conj_conj, conj_ofReal] at h1
      rw [h1, conj_conj]
  have hab : z ^ 2 - conj z ^ 2 ≠ 0 := by
    intro h
    have h1 := congrArg im h
    simp only [sq, sub_im, mul_im, conj_re, conj_im, zero_im] at h1
    nlinarith
  -- Lommel
  set F : ℝ → ℂ := fun t => (t : ℂ) * (z * hankelH1 (ν + 1 : ℝ) (z * t) * hankelH2 ν (conj z * t) -
    conj z * hankelH1 ν (z * t) * hankelH2 (ν + 1 : ℝ) (conj z * t)) / (z ^ 2 - conj z ^ 2) with hF
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt F ((t * ‖hankelH1 ν (z * t)‖ ^ 2 : ℝ) : ℂ) t := fun t ht => by
    have h1 := (dlmf_10_22_4 1 I 1 (-I) ν z (conj z) hab (hslit t ht) (hslit' t ht)).comp_ofReal
    simp only [← hankelH1_eq_cyl, ← hankelH2_eq_cyl] at h1
    have e : (t : ℂ) * hankelH1 ν (z * t) * hankelH2 ν (conj z * t) =
        ((t * ‖hankelH1 ν (z * t)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hconj ν t ht, mul_assoc, mul_conj, normSq_eq_norm_sq]; push_cast; ring
    rw [e] at h1
    simpa only [hF, ofReal_add, ofReal_one] using h1
  have hF1 : F 1 = 0 := by
    simp only [hF]
    rw [hconj ν 1 one_pos]
    simp [h0]
  have hlim : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := exists_norm_hankelH1_le ν
    obtain ⟨C', hC'⟩ := exists_norm_hankelH1_le ((ν + 1 : ℝ) : ℂ)
    have h1 : Tendsto (fun t : ℝ => 2 * ‖z‖ * |C| * |C'| / ‖z ^ 2 - conj z ^ 2‖ *
        (t ^ (1 : ℝ) * Real.exp (-(2 * z.im) * t))) atTop (𝓝 0) := by
      have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * z.im) (by positivity)
      simpa using h2.const_mul (2 * ‖z‖ * |C| * |C'| / ‖z ^ 2 - conj z ^ 2‖)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (1 / z.im), eventually_gt_atTop 0] with t ht ht0
    have him' : (z * t).im = z.im * t := im_mul_ofReal _ _
    have h2 : 1 ≤ (z * t).im := by
      rw [him']; rw [div_le_iff₀ him] at ht; linarith
    have b1 := (hC _ h2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have b2 := (hC' _ h2).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le)
    rw [him'] at b1 b2
    simp only [hF]
    rw [hconj ν t ht0, hconj (ν + 1) t ht0, norm_div, norm_mul, norm_real, Real.norm_of_nonneg ht0.le,
      div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le (E := ℂ) _ _) ht0.le) ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj]
    calc _ ≤ t * (‖z‖ * (|C'| * Real.exp (-(z.im * t))) * (|C| * Real.exp (-(z.im * t))) +
          ‖z‖ * (|C| * Real.exp (-(z.im * t))) * (|C'| * Real.exp (-(z.im * t)))) := by gcongr
      _ = 2 * ‖z‖ * |C| * |C'| * (t * (Real.exp (-(z.im * t)) * Real.exp (-(z.im * t)))) := by ring
      _ = _ := by rw [← Real.exp_add, Real.rpow_one]; congr 3; ring
  -- `‖F‖` as a monotone real function
  have hd' : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => (F t).re) (t * ‖hankelH1 ν (z * t)‖ ^ 2) t :=
    fun t ht => by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)
      exact this.congr_deriv (by rw [reCLM_apply, ofReal_re])
  have hmono : MonotoneOn (fun t => (F t).re) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun t ht =>
      (hd' t (one_pos.trans_le ht)).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hd' t (one_pos.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hd' t (one_pos.trans ht)).deriv]
      have : (0 : ℝ) < t := one_pos.trans ht
      positivity
  have hlim' : Tendsto (fun t => (F t).re) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp hlim
    rw [zero_re] at h
    exact h
  have hzero : ∀ t : ℝ, 1 ≤ t → (F t).re = 0 := fun t ht => by
    refine le_antisymm ?_ ?_
    · refine ge_of_tendsto hlim' ?_
      filter_upwards [eventually_ge_atTop t] with s hs using hmono ht (ht.trans hs) hs
    · have := hmono (mem_Ici.2 le_rfl) ht ht
      simpa [hF1] using this
  have hH : ∀ t : ℝ, 1 < t → hankelH1 ν (z * t) = 0 := fun t ht => by
    have h1 : HasDerivAt (fun t => (F t).re) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs using hzero s (le_of_lt hs)
    have h2 := (hd' t (one_pos.trans ht)).unique h1
    have h3 : t ≠ 0 := (one_pos.trans ht).ne'
    simpa [h3] using h2
  -- contradiction with the asymptotics
  obtain ⟨C, r, hC0, hr, hA⟩ := exists_sJ_sH_asymp ν
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have hs0 : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  set t := 1 + (r + (C + 1) / √(2 / π)) / ‖z‖ with ht
  have ht1 : 1 < t := by
    have : 0 < (r + (C + 1) / √(2 / π)) / ‖z‖ := by positivity
    rw [ht]; linarith
  have ht0 : 0 < t := by linarith
  have hn : ‖z * t‖ = ‖z‖ + r + (C + 1) / √(2 / π) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le, ht]; field_simp; ring
  have hp : 0 < (C + 1) / √(2 / π) := by positivity
  have hq : z * t ∈ quadI := by rw [mul_comm]; exact quad_mul hz ht0
  have h1 := (hA _ hq (by rw [hn]; linarith)).1
  rw [sH, hH t ht1, mul_zero, zero_sub, norm_neg, sH0, norm_mul, (norm_cexp_omega ν _).1, norm_real,
    Real.norm_of_nonneg hs0.le] at h1
  have h2 := le_of_mul_le_mul_right h1 (Real.exp_pos _)
  rw [le_div_iff₀ (by rw [hn]; linarith), hn] at h2
  have h3 : √(2 / π) * ((C + 1) / √(2 / π)) = C + 1 := by field_simp
  nlinarith [mul_pos hs0 hzn, mul_pos hs0 (by linarith : (0 : ℝ) < r)]

end Azurite.DLMF
