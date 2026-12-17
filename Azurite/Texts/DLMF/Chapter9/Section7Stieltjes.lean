/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.HalfPlane
public import Azurite.Texts.DLMF.Chapter9.Section8NemesBound

@[expose] public section

/-!
# A Stieltjes representation of the normalized `Ai` (after Nemes 2017b)

Put `u = ζ^{1/2}` (`ℜu ≥ 0`, so `|ph z| ≤ 2π/3`) and `z = (3/2)^{2/3} u^{4/3}` (`airySZ`). The function
`φ(u) = 2√π (3/2)^{1/6} u^{4/3} e^{u²} Ai(z) − u = u (2√π z^{1/4} e^{ζ} Ai(z) − 1)` (`airySPhi`) is
continuous on `ℜu ≥ 0`, holomorphic on `ℜu > 0`, `O(1/u)` (9.7.5), and real on the real axis.
On the imaginary axis `ℜφ(iy) = −√π (3/2)^{1/6} y^{4/3} e^{−y²} Ai(r)`, `r = (3/2)^{2/3}y^{4/3}`
(9.2.11). The half-plane representation (`halfPlane_repr_re`) gives, for `|ph ζ| < π`,

  `2√π z^{1/4} e^{ζ} Ai(z) = 1 − ∫₀^∞ ω(y)/(ζ + y²) dy`,  `ω(y) = (2/√π)(3/2)^{1/6} y^{4/3} e^{−y²} Ai(r) ≥ 0`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### The change of variable `z = (3/2)^{2/3} u^{4/3}` -/

/-- `b = (3/2)^{2/3}`. -/
noncomputable def airySB : ℝ := (3 / 2 : ℝ) ^ (2 / 3 : ℝ)

/-- `a = (3/2)^{1/6} = b^{1/4}`. -/
noncomputable def airySA : ℝ := (3 / 2 : ℝ) ^ (1 / 6 : ℝ)

theorem airySB_pos : 0 < airySB := by unfold airySB; positivity
theorem airySA_pos : 0 < airySA := by unfold airySA; positivity

/-- `z = (3/2)^{2/3} u^{4/3}`. -/
noncomputable def airySZ (u : ℂ) : ℂ := (airySB : ℂ) * u ^ (4 / 3 : ℂ)

theorem im_log_cpow_mul {u : ℂ} {p : ℝ} (h : |p * arg u| < π) :
    -π < (log u * (p : ℂ)).im ∧ (log u * (p : ℂ)).im ≤ π := by
  have : (log u * (p : ℂ)).im = p * arg u := by simp [log_im]; ring
  rw [this]; constructor <;> linarith [abs_lt.1 h]

theorem log_cpow_of_abs_lt {u : ℂ} (hu : u ≠ 0) {p : ℝ} (h : |p * arg u| < π) :
    log (u ^ (p : ℂ)) = p * log u := by
  obtain ⟨h1, h2⟩ := im_log_cpow_mul h
  rw [cpow_def_of_ne_zero hu, log_exp h1 h2]; ring

theorem abs_four_thirds_arg_lt {u : ℂ} (hu : 0 ≤ u.re) : |(4 / 3 : ℝ) * arg u| < π := by
  have := abs_arg_le_pi_div_two_iff.2 hu
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  nlinarith [Real.pi_pos]

theorem log_airySZ {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    log (airySZ u) = Real.log airySB + 4 / 3 * log u := by
  have hc : u ^ (4 / 3 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hu0 h.1
  rw [airySZ, log_ofReal_mul airySB_pos hc,
    show ((4 / 3 : ℂ)) = ((4 / 3 : ℝ) : ℂ) by push_cast; ring,
    log_cpow_of_abs_lt hu0 (abs_four_thirds_arg_lt hu)]

theorem airySZ_ne_zero {u : ℂ} (hu0 : u ≠ 0) : airySZ u ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 airySB_pos.ne') (by rw [Ne, cpow_eq_zero_iff]; exact fun h => hu0 h.1)

theorem arg_airySZ {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) : arg (airySZ u) = 4 / 3 * arg u := by
  rw [← log_im, log_airySZ hu hu0]; simp [log_im]

theorem abs_arg_airySZ_le {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    |arg (airySZ u)| ≤ 2 * π / 3 := by
  rw [arg_airySZ hu hu0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have := abs_arg_le_pi_div_two_iff.2 hu
  linarith

theorem airySZ_mem_slitPlane {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) : airySZ u ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun h => ?_, airySZ_ne_zero hu0⟩
  have := abs_arg_airySZ_le hu hu0
  rw [h, abs_of_pos Real.pi_pos] at this
  linarith [Real.pi_pos]

theorem exp_log_airySB_quarter : Real.exp (Real.log airySB / 4) = airySA := by
  rw [airySB, Real.log_rpow (by norm_num), airySA, Real.rpow_def_of_pos (by norm_num)]
  congr 1; ring

theorem exp_log_airySB_three_halves : Real.exp (3 / 2 * Real.log airySB) = 3 / 2 := by
  rw [airySB, Real.log_rpow (by norm_num), show 3 / 2 * (2 / 3 * Real.log (3 / 2 : ℝ)) =
    Real.log (3 / 2) by ring, Real.exp_log (by norm_num)]

/-- `z^{1/4} = (3/2)^{1/6} u^{1/3}`. -/
theorem airySZ_cpow_quarter {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    airySZ u ^ (1 / 4 : ℂ) = (airySA : ℂ) * u ^ (1 / 3 : ℂ) := by
  rw [cpow_def_of_ne_zero (airySZ_ne_zero hu0), log_airySZ hu hu0, cpow_def_of_ne_zero hu0,
    ← exp_log_airySB_quarter, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `ζ = ⅔ z^{3/2} = u²`. -/
theorem airyZeta_airySZ {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) : airyZeta (airySZ u) = u ^ 2 := by
  rw [airyZeta, cpow_def_of_ne_zero (airySZ_ne_zero hu0), log_airySZ hu hu0]
  have h2 : u ^ 2 = cexp (2 * log u) := by
    rw [← cpow_natCast, cpow_def_of_ne_zero hu0]; push_cast; ring_nf
  rw [h2, show (Real.log airySB + 4 / 3 * log u) * (3 / 2) =
    ((3 / 2 * Real.log airySB : ℝ) : ℂ) + 2 * log u by push_cast; ring, Complex.exp_add,
    ← ofReal_exp, exp_log_airySB_three_halves]
  push_cast; ring

theorem cpow_four_thirds_eq {u : ℂ} (hu0 : u ≠ 0) : u ^ (4 / 3 : ℂ) = u * u ^ (1 / 3 : ℂ) := by
  rw [show (4 / 3 : ℂ) = 1 + 1 / 3 by norm_num, cpow_add _ _ hu0, cpow_one]

/-! ### `φ` -/

/-- `φ(u) = 2√π (3/2)^{1/6} u^{4/3} e^{u²} Ai((3/2)^{2/3} u^{4/3}) − u`. -/
noncomputable def airySPhi (u : ℂ) : ℂ :=
  2 * Real.sqrt π * airySA * u ^ (4 / 3 : ℂ) * cexp (u ^ 2) * airyAi (airySZ u) - u

/-- `φ(u) = u · R₁(z)`, `R₁ = airyAiRem 1`. -/
theorem airySPhi_eq {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    airySPhi u = u * airyAiRem 1 (airySZ u) := by
  rw [airySPhi, airyAiRem, airySZ_cpow_quarter hu hu0, airyZeta_airySZ hu hu0,
    cpow_four_thirds_eq hu0]
  simp [airyU]; ring

theorem continuousAt_cpow_rhp {u : ℂ} (hu : 0 ≤ u.re) {p : ℂ} (hp : 0 < p.re) :
    ContinuousAt (fun w : ℂ => w ^ p) u :=
  continuousAt_cpow_const_of_re_pos (Or.inl hu) hp

theorem continuousOn_airySPhi : ContinuousOn airySPhi closedRHP := fun u hu => by
  have hu' : 0 ≤ u.re := hu
  have h1 := continuousAt_cpow_rhp hu' (p := 4 / 3) (by norm_num)
  have h2 : ContinuousAt (fun w => airyAi (airySZ w)) u :=
    differentiable_airyAi.continuous.continuousAt.comp (continuousAt_const.mul h1)
  refine ContinuousAt.continuousWithinAt ?_
  unfold airySPhi
  have h3 : ContinuousAt (fun w : ℂ => cexp (w ^ 2)) u :=
    (Complex.continuous_exp.comp (continuous_pow 2)).continuousAt
  exact (((continuousAt_const.mul h1).mul h3).mul h2).sub continuousAt_id

theorem differentiableOn_airySPhi : DifferentiableOn ℂ airySPhi openRHP := fun u hu => by
  have hs : u ∈ slitPlane := Or.inl hu
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (4 / 3 : ℂ)) u :=
    differentiableAt_id.cpow_const (by simpa using hs)
  have h2 : DifferentiableAt ℂ (fun w => airyAi (airySZ w)) u :=
    (differentiable_airyAi _).comp u ((differentiableAt_const _).mul h1)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold airySPhi
  have h3 : DifferentiableAt ℂ (fun w : ℂ => cexp (w ^ 2)) u :=
    (Complex.differentiable_exp.comp (differentiable_pow 2)).differentiableAt
  exact ((((differentiableAt_const _).mul h1).mul h3).mul h2).sub differentiableAt_id

/-- `|φ(u)| ≤ 8√2 u₁/|u|` for `ℜu ≥ 0`, `u ≠ 0`. -/
theorem norm_airySPhi_le {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    ‖airySPhi u‖ ≤ airyU 1 * (8 * Real.sqrt 2) / ‖u‖ := by
  have hs := airySZ_mem_slitPlane hu hu0
  have hR := norm_airyAiRem_le hs 1
  rw [airyZeta_airySZ hu hu0, norm_pow] at hR
  have harg := abs_arg_airySZ_le hu hu0
  have hc : 1 / 2 ≤ Real.cos (arg (airySZ u) / 2) := by
    rw [← Real.cos_pi_div_three]
    have := abs_le.1 harg
    rw [← Real.cos_abs (arg (airySZ u) / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_two]; linarith
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [airySPhi_eq hu hu0, norm_mul]
  have hU := airyU_pos 1
  set c := Real.cos (arg (airySZ u) / 2)
  have hden : (1 / 2) ^ 3 * Real.sqrt (1 / 2) ≤ c ^ (3 * 1) * Real.sqrt c := by
    gcongr
  have hs2 : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  calc ‖u‖ * ‖airyAiRem 1 (airySZ u)‖ ≤ ‖u‖ * (airyU 1 / ((‖u‖ ^ 2) ^ 1 * c ^ (3 * 1) *
        Real.sqrt c)) := by gcongr
    _ ≤ ‖u‖ * (airyU 1 / (‖u‖ ^ 2 * ((1 / 2) ^ 3 * Real.sqrt (1 / 2)))) := by
        rw [pow_one, mul_assoc]; gcongr
    _ = airyU 1 * (8 * Real.sqrt 2) / ‖u‖ := by
        field_simp
        linear_combination (-8) * hs2

theorem airySPhi_bound : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ →
    ‖airySPhi z‖ ≤ airyU 1 * (8 * Real.sqrt 2) / ‖z‖ := fun z hz h1 =>
  norm_airySPhi_le hz (norm_pos_iff.1 (by linarith))

theorem arg_ne_pi_of_re_nonneg {u : ℂ} (hu : 0 ≤ u.re) : arg u ≠ π := by
  intro h
  have := abs_arg_le_pi_div_two_iff.2 hu
  rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]

theorem conj_cpow_real {u : ℂ} (hu : 0 ≤ u.re) (p : ℝ) :
    conj u ^ (p : ℂ) = conj (u ^ (p : ℂ)) := by
  rw [conj_cpow _ _ (arg_ne_pi_of_re_nonneg hu), conj_ofReal]

theorem airySZ_conj {u : ℂ} (hu : 0 ≤ u.re) : airySZ (conj u) = conj (airySZ u) := by
  rw [airySZ, airySZ, show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; ring, conj_cpow_real hu,
    map_mul, conj_ofReal]

theorem airySPhi_conj {u : ℂ} (hu : 0 ≤ u.re) : airySPhi (conj u) = conj (airySPhi u) := by
  rw [airySPhi, airySPhi, airySZ_conj hu, airyAi_conj,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; ring, conj_cpow_real hu,
    ← map_pow, Complex.exp_conj]
  simp only [map_sub, map_mul, conj_ofReal, map_ofNat]

/-! ### The imaginary axis -/

/-- `r = (3/2)^{2/3} y^{4/3}`. -/
noncomputable def airySR (y : ℝ) : ℝ := airySB * y ^ (4 / 3 : ℝ)

theorem mul_I_cpow {y : ℝ} (hy : 0 < y) (p : ℝ) :
    ((y : ℂ) * I) ^ (p : ℂ) = ((y ^ p : ℝ) : ℂ) * cexp (((p * (π / 2)) : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hy.ne') I_ne_zero),
    log_ofReal_mul hy I_ne_zero, log_I, ofReal_cpow hy.le, cpow_def_of_ne_zero
    (ofReal_ne_zero.2 hy.ne'), ← Complex.exp_add, ← ofReal_log hy.le]
  congr 1; push_cast; ring

theorem airySZ_mul_I {y : ℝ} (hy : 0 < y) :
    airySZ ((y : ℂ) * I) = (airySR y : ℂ) * cexp (2 * π * I / 3) := by
  rw [airySZ, show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; ring, mul_I_cpow hy, airySR]
  push_cast; ring_nf

/-- `ℜφ(iy) = −√π (3/2)^{1/6} y^{4/3} e^{−y²} Ai(r)`. -/
theorem re_airySPhi_mul_I {y : ℝ} (hy : 0 < y) :
    (airySPhi ((y : ℂ) * I)).re =
      -(Real.sqrt π * airySA * y ^ (4 / 3 : ℝ) * Real.exp (-y ^ 2) * Airy.Ai (airySR y)) := by
  have h1 := dlmf_9_2_11_lower (airySR y : ℂ)
  rw [airyAi_ofReal, airyBi_ofReal] at h1
  have hP : cexp (2 * π * I / 3) * cexp (π * I / 3) = -1 := by
    rw [← Complex.exp_add, show 2 * π * I / 3 + π * I / 3 = π * I by ring, exp_pi_mul_I]
  have hphi : airySPhi ((y : ℂ) * I) = -((Real.sqrt π : ℂ) * airySA *
      ((y ^ (4 / 3 : ℝ) : ℝ) : ℂ) * (Real.exp (-y ^ 2) : ℂ)) *
      ((Airy.Ai (airySR y) : ℂ) - I * Airy.Bi (airySR y)) - (y : ℂ) * I := by
    rw [airySPhi, airySZ_mul_I hy, show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; ring,
      mul_I_cpow hy, show cexp (((y : ℂ) * I) ^ 2) = (Real.exp (-y ^ 2) : ℂ) by
        rw [ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring]
    have he : cexp ((((4 / 3 : ℝ) * (π / 2) : ℝ) : ℂ) * I) = cexp (2 * π * I / 3) := by
      congr 1; push_cast; ring
    rw [he]
    generalize airyAi ((airySR y : ℂ) * cexp (2 * π * I / 3)) = A at *
    generalize cexp (2 * π * I / 3) = C at *
    generalize cexp (π * I / 3) = P at *
    generalize ((y ^ (4 / 3 : ℝ) : ℝ) : ℂ) = Y at *
    generalize (Real.exp (-y ^ 2) : ℂ) = E at *
    linear_combination ((Real.sqrt π : ℂ) * airySA * Y * E * C) * h1 +
      ((Real.sqrt π : ℂ) * airySA * Y * E * ((Airy.Ai (airySR y) : ℂ) - I * Airy.Bi (airySR y))) * hP
  rw [hphi, sub_re, neg_mul, neg_re]
  simp only [← ofReal_mul, re_ofReal_mul]
  simp

/-! ### The representation -/

/-- `ω(y) = (2/√π)(3/2)^{1/6} y^{4/3} e^{−y²} Ai(r)`. -/
noncomputable def airySOmega (y : ℝ) : ℝ :=
  2 / Real.sqrt π * airySA * y ^ (4 / 3 : ℝ) * Real.exp (-y ^ 2) * Airy.Ai (airySR y)

theorem continuous_airySR : Continuous airySR :=
  continuous_const.mul (Real.continuous_rpow_const (by norm_num))

theorem continuous_airySOmega : Continuous airySOmega := by
  unfold airySOmega
  have := continuous_airyAi_real.comp continuous_airySR
  have h2 : Continuous fun y : ℝ => y ^ (4 / 3 : ℝ) := Real.continuous_rpow_const (by norm_num)
  fun_prop

theorem airySR_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ airySR y := by
  unfold airySR; have := airySB_pos; positivity

/-- **The Stieltjes representation in `u`**: for `ℜu > 0`, `φ(u) = −u ∫₀^∞ ω(y)/(u² + y²) dy`. -/
theorem airySPhi_repr {u : ℂ} (hu : 0 < u.re) :
    airySPhi u = -u * ∫ y in Ioi (0 : ℝ), (airySOmega y : ℂ) / (u ^ 2 + (y : ℂ) ^ 2) := by
  rw [halfPlane_repr_re continuousOn_airySPhi differentiableOn_airySPhi airySPhi_bound
    (fun z hz => airySPhi_conj hz) hu]
  have : ∫ y in Ioi (0 : ℝ), ((airySPhi (y * I)).re : ℂ) / (u ^ 2 + (y : ℂ) ^ 2) =
      ∫ y in Ioi (0 : ℝ), (-(π / 2) : ℂ) * ((airySOmega y : ℂ) / (u ^ 2 + (y : ℂ) ^ 2)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hr : (airySPhi ((y : ℂ) * I)).re = -(π / 2) * airySOmega y := by
      rw [re_airySPhi_mul_I hy, airySOmega]
      have hs := Real.sqrt_pos.2 Real.pi_pos
      have hs2 := Real.mul_self_sqrt Real.pi_pos.le
      field_simp
      linear_combination (-(airySA * y ^ (4 / 3 : ℝ) * Airy.Ai (airySR y))) * hs2
    rw [hr]; push_cast; ring
  rw [this, MeasureTheory.integral_const_mul]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  field_simp

/-! ### Back to `z` -/

theorem log_airyZeta {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) :
    log (airyZeta z) = Real.log (2 / 3) + 3 / 2 * log z := by
  have hc : z ^ (3 / 2 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h => hz h.1
  have h32 : |(3 / 2 : ℝ) * arg z| < π := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  rw [airyZeta, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
    log_ofReal_mul (by norm_num) hc, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    log_cpow_of_abs_lt hz h32]

/-- `u = ζ^{1/2}`. -/
noncomputable def airySU (z : ℂ) : ℂ := airyZeta z ^ (1 / 2 : ℂ)

theorem log_airySU {z : ℂ} (hz : z ≠ 0) :
    log (airySU z) = 1 / 2 * log (airyZeta z) := by
  have hz' := airyZeta_ne_zero hz
  have ha : |(1 / 2 : ℝ) * arg (airyZeta z)| < π := by
    have := abs_arg_le_pi (airyZeta z)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [Real.pi_pos]
  rw [airySU, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    log_cpow_of_abs_lt hz' ha]

theorem airySU_ne_zero {z : ℂ} (hz : z ≠ 0) : airySU z ≠ 0 := by
  rw [airySU, Ne, cpow_eq_zero_iff]; exact fun h => airyZeta_ne_zero hz h.1

theorem airySU_sq (z : ℂ) : airySU z ^ 2 = airyZeta z := by
  rw [airySU, ← cpow_natCast, ← cpow_mul]
  · norm_num
  · have := neg_pi_lt_arg (airyZeta z)
    simp [log_im]; nlinarith [Real.pi_pos]
  · have := arg_le_pi (airyZeta z)
    simp [log_im]; nlinarith [Real.pi_pos]

theorem arg_airySU {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) :
    arg (airySU z) = 3 / 4 * arg z := by
  rw [← log_im, log_airySU hz, log_airyZeta hz h]; simp [log_im]; ring

theorem re_airySU_pos {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) : 0 < (airySU z).re := by
  have ha := arg_airySU hz h
  have hlt : |arg (airySU z)| < π / 2 := by
    rw [ha, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
  have h0 := airySU_ne_zero hz
  have hc := Complex.cos_arg h0
  have : 0 < Real.cos (arg (airySU z)) := by
    rw [← Real.cos_abs]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (arg (airySU z))], hlt⟩
  rw [hc] at this
  have hn := norm_pos_iff.2 h0
  exact (div_pos_iff_of_pos_right hn).1 this

theorem airySZ_airySU {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) : airySZ (airySU z) = z := by
  have hu := re_airySU_pos hz h
  have hu0 := airySU_ne_zero hz
  rw [airySZ, cpow_def_of_ne_zero hu0, log_airySU hz, log_airyZeta hz h]
  have hb : (airySB : ℂ) = cexp (((2 / 3 : ℝ) * Real.log (3 / 2) : ℝ)) := by
    rw [← ofReal_exp, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity), airySB]
  have h23 : Real.log (2 / 3) = -Real.log (3 / 2) := by
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [hb, ← Complex.exp_add, h23]
  conv_rhs => rw [← Complex.exp_log hz]
  congr 1; push_cast; ring

/-- **The Stieltjes representation in `z`**: for `|ph z| < 2π/3`,
`2√π z^{1/4}e^{ζ}Ai(z) − 1 = −∫₀^∞ ω(y)/(ζ + y²) dy`. -/
theorem airyAiRem_one_repr {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) :
    airyAiRem 1 z = -∫ y in Ioi (0 : ℝ), (airySOmega y : ℂ) / (airyZeta z + (y : ℂ) ^ 2) := by
  have hu := re_airySU_pos hz h
  have hu0 := airySU_ne_zero hz
  have h1 := airySPhi_repr hu
  rw [airySPhi_eq hu.le hu0, airySZ_airySU hz h, airySU_sq] at h1
  refine mul_left_cancel₀ hu0 ?_
  rw [h1]; ring

/-! ### The density `g = ω/y²` -/

theorem airyAiD_neg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Airy.AiD x < 0 := by
  have hne : ∀ r : ℝ, 0 ≤ r → Airy.AiD r ≠ 0 := fun r hr h => by
    have := airyAiD_ne_zero (z₀ := (r : ℂ)) (Or.inl (by simpa using hr))
    rw [airyAiD_ofReal, h, ofReal_zero] at this; exact this rfl
  by_contra hc
  push Not at hc
  have hA0 : Airy.AiD 0 < 0 := by rw [Airy.AiD_zero]; linarith [Airy.c₂_pos]
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hx continuous_airyAiD_real.continuousOn
    ⟨hA0.le, hc⟩
  exact hne c hc1.1 hc2

theorem airyAi_le_c₁ {x : ℝ} (hx : 0 ≤ x) : Airy.Ai x ≤ Airy.c₁ := by
  have hanti : AntitoneOn Airy.Ai (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_airyAi_real.continuousOn
      (fun x _ => (Airy.hasDerivAt_Ai x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(Airy.hasDerivAt_Ai x).deriv]; exact (airyAiD_neg_of_nonneg (le_of_lt hx)).le)
  rw [← Airy.Ai_zero]; exact hanti self_mem_Ici hx hx

theorem airyAi_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Airy.Ai x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Airy.Ai_zero]; exact Airy.c₁_pos.le
  · exact airyAi_nonneg h

/-- `g(y) = ω(y)/y² = (2/√π)(3/2)^{1/6} y^{−2/3} e^{−y²} Ai(r)`. -/
noncomputable def airySG (y : ℝ) : ℝ := airySOmega y / y ^ 2

theorem airySOmega_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ airySOmega y := by
  have := airyAi_nonneg' (airySR_nonneg hy)
  have := airySA_pos
  unfold airySOmega; positivity

theorem airySG_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ airySG y := by
  have := airySOmega_nonneg hy; unfold airySG; positivity

/-- `K_g = (2/√π)(3/2)^{1/6} Ai(0)`. -/
noncomputable def airySKg : ℝ := 2 / Real.sqrt π * airySA * Airy.c₁

theorem airySG_le {y : ℝ} (hy : 0 < y) :
    airySG y ≤ airySKg * (y ^ (-(2 / 3) : ℝ) * Real.exp (-1 * y ^ 2)) := by
  have hA := airyAi_le_c₁ (airySR_nonneg hy.le)
  have hA0 := airyAi_nonneg' (airySR_nonneg hy.le)
  have hpow : y ^ (4 / 3 : ℝ) / y ^ 2 = y ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hy]; norm_num
  have hsa := airySA_pos
  have hsp := Real.sqrt_pos.2 Real.pi_pos
  rw [airySG, airySOmega, airySKg, neg_one_mul]
  calc 2 / Real.sqrt π * airySA * y ^ (4 / 3 : ℝ) * Real.exp (-y ^ 2) * Airy.Ai (airySR y) / y ^ 2
      = 2 / Real.sqrt π * airySA * (y ^ (4 / 3 : ℝ) / y ^ 2) * Real.exp (-y ^ 2) *
          Airy.Ai (airySR y) := by ring
    _ ≤ 2 / Real.sqrt π * airySA * (y ^ (4 / 3 : ℝ) / y ^ 2) * Real.exp (-y ^ 2) * Airy.c₁ := by
        gcongr
    _ = 2 / Real.sqrt π * airySA * Airy.c₁ * (y ^ (-(2 / 3) : ℝ) * Real.exp (-y ^ 2)) := by
        rw [hpow]; ring

theorem continuousOn_airySG : ContinuousOn airySG (Ioi 0) :=
  continuous_airySOmega.continuousOn.div (continuous_pow 2).continuousOn
    fun _ hy => pow_ne_zero 2 (ne_of_gt hy)

theorem integrableOn_pow_mul_airySG (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * k) * airySG y) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := (2 * k : ℝ) - 2 / 3) (by have : (0 : ℝ) ≤ 2 * k := by positivity
                                   linarith)).const_mul airySKg
  refine hi.mono' (((continuous_pow _).continuousOn.mul continuousOn_airySG).aestronglyMeasurable
    measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy' : 0 < y := hy
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy'.le _) (airySG_nonneg hy'.le))]
  have hp : y ^ (2 * k) * y ^ (-(2 / 3) : ℝ) = y ^ ((2 * k : ℝ) - 2 / 3) := by
    rw [sub_eq_add_neg, Real.rpow_add hy', ← Real.rpow_natCast]; push_cast; ring_nf
  calc y ^ (2 * k) * airySG y ≤ y ^ (2 * k) * (airySKg * (y ^ (-(2 / 3) : ℝ) *
        Real.exp (-1 * y ^ 2))) := by gcongr; exact airySG_le hy'
    _ = airySKg * (y ^ ((2 * k : ℝ) - 2 / 3) * Real.exp (-1 * y ^ 2)) := by rw [← hp]; ring

/-- The moments `m_k = ∫₀^∞ y^{2k} g(y) dy` (`= u_k`, `airySMom_eq`). -/
noncomputable def airySMom (k : ℕ) : ℝ := ∫ y in Ioi (0 : ℝ), y ^ (2 * k) * airySG y

/-! ### The remainder in terms of the moments -/

/-- `J_k(ζ) = ∫₀^∞ y^{2k} g(y)/(ζ + y²) dy`. -/
noncomputable def airySJ (k : ℕ) (ζ : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (2 * k) * (airySG y : ℂ) / (ζ + (y : ℂ) ^ 2)

theorem exists_norm_add_sq_ge {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    ∃ c > 0, ∀ y : ℝ, c ≤ ‖ζ + (y : ℂ) ^ 2‖ := by
  rcases hζ with h | h
  · refine ⟨ζ.re, h, fun y => ?_⟩
    calc ζ.re ≤ (ζ + (y : ℂ) ^ 2).re := by simp [← ofReal_pow]; positivity
      _ ≤ ‖ζ + (y : ℂ) ^ 2‖ := re_le_norm _
  · refine ⟨|ζ.im|, abs_pos.2 h, fun y => ?_⟩
    calc |ζ.im| = |(ζ + (y : ℂ) ^ 2).im| := by simp [← ofReal_pow]
      _ ≤ ‖ζ + (y : ℂ) ^ 2‖ := abs_im_le_norm _

theorem add_sq_ne_zero_of_slit {ζ : ℂ} (hζ : ζ ∈ slitPlane) (y : ℝ) : ζ + (y : ℂ) ^ 2 ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_norm_add_sq_ge hζ
  intro h0; have := h y; rw [h0, norm_zero] at this; linarith

/-- `y^{2k} g(y) · b(y)` is integrable for bounded continuous `b`. -/
theorem integrableOn_pow_mul_airySG_mul {k : ℕ} {b : ℝ → ℂ} {M : ℝ}
    (hb : ContinuousOn b (Ioi 0)) (hM : ∀ y, ‖b y‖ ≤ M) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (2 * k) * (airySG y : ℂ) * b y) (Ioi 0) := by
  have hi : IntegrableOn (fun y : ℝ => ((y ^ (2 * k) * airySG y : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_pow_mul_airySG k).ofReal
  refine (hi.norm.mul_const M).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun y _ => ?_))
  · refine (ContinuousOn.mul ?_ hb).aestronglyMeasurable measurableSet_Ioi
    exact (continuous_ofReal.comp_continuousOn ((continuous_pow (2 * k)).continuousOn.mul
      continuousOn_airySG)).congr fun y _ => by
      simp only [Function.comp_apply, Pi.mul_apply]; push_cast; ring
  · rw [norm_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)

theorem integrableOn_airySJ {ζ : ℂ} (hζ : ζ ∈ slitPlane) (k : ℕ) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (2 * k) * (airySG y : ℂ) / (ζ + (y : ℂ) ^ 2)) (Ioi 0) := by
  obtain ⟨c, hc, h⟩ := exists_norm_add_sq_ge hζ
  have := integrableOn_pow_mul_airySG_mul (k := k) (b := fun y : ℝ => 1 / (ζ + (y : ℂ) ^ 2))
    (M := 1 / c) (ContinuousOn.div continuousOn_const (by fun_prop)
      fun y _ => add_sq_ne_zero_of_slit hζ y) (fun y => by
        rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hc (h y))
  exact this.congr_fun (fun y _ => by simp only [mul_one_div]) measurableSet_Ioi

theorem integrableOn_pow_mul_airySG_complex (k : ℕ) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (2 * k) * (airySG y : ℂ)) (Ioi 0) := by
  have := integrableOn_pow_mul_airySG_mul (k := k) (b := fun _ => (1 : ℂ)) (M := 1)
    continuousOn_const (fun _ => by simp)
  exact this.congr_fun (fun y _ => by simp) measurableSet_Ioi

theorem integral_airySG_complex (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (2 * k) * (airySG y : ℂ) = (airySMom k : ℂ) := by
  rw [airySMom, ← integral_complex_ofReal]; push_cast; rfl

/-- `ζ/(ζ + y²) = ∑_{k<n} (−1)^k y^{2k}/ζ^k + (−1)^n (ζ/ζⁿ) y^{2n}/(ζ + y²)`. -/
theorem div_add_sq_expand {ζ : ℂ} (hζ : ζ ≠ 0) {w : ℂ} (hw : ζ + w ≠ 0) (n : ℕ) :
    ζ / (ζ + w) = ∑ k ∈ Finset.range n, (-1) ^ k * w ^ k / ζ ^ k +
      (-1) ^ n * (ζ / ζ ^ n) * (w ^ n / (ζ + w)) := by
  induction n with
  | zero => simp [div_eq_mul_inv]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

theorem zeta_mul_airySJ_zero {ζ : ℂ} (hζ : ζ ∈ slitPlane) (n : ℕ) :
    ζ * airySJ 0 ζ = ∑ k ∈ Finset.range n, (-1) ^ k * (airySMom k : ℂ) / ζ ^ k +
      (-1) ^ n * (ζ / ζ ^ n) * airySJ n ζ := by
  have hζ0 := slitPlane_ne_zero hζ
  have hpt : ∀ y : ℝ, ζ * ((y : ℂ) ^ (2 * 0) * (airySG y : ℂ) / (ζ + (y : ℂ) ^ 2)) =
      ∑ k ∈ Finset.range n, (-1) ^ k / ζ ^ k * ((y : ℂ) ^ (2 * k) * (airySG y : ℂ)) +
        (-1) ^ n * (ζ / ζ ^ n) * ((y : ℂ) ^ (2 * n) * (airySG y : ℂ) / (ζ + (y : ℂ) ^ 2)) :=
    fun y => by
      have h := div_add_sq_expand hζ0 (add_sq_ne_zero_of_slit hζ y) n
      have e : ∀ k : ℕ, ((y : ℂ) ^ 2) ^ k = (y : ℂ) ^ (2 * k) := fun k => by rw [← pow_mul]
      simp only [e] at h
      calc ζ * ((y : ℂ) ^ (2 * 0) * (airySG y : ℂ) / (ζ + (y : ℂ) ^ 2)) =
          (airySG y : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2)) := by ring
        _ = _ := by rw [h, mul_add, Finset.mul_sum]; congr 1
                    · exact Finset.sum_congr rfl fun k _ => by ring
                    · ring
  rw [airySJ, ← MeasureTheory.integral_const_mul]
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_airySG_complex k).const_mul ((-1) ^ k / ζ ^ k))
      ((integrableOn_airySJ hζ n).const_mul _),
    integral_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_airySG_complex k).const_mul ((-1) ^ k / ζ ^ k)]
  simp_rw [MeasureTheory.integral_const_mul, integral_airySG_complex]
  rw [airySJ]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem arg_airyZeta {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) :
    arg (airyZeta z) = 3 / 2 * arg z := by
  rw [← log_im, log_airyZeta hz h]; simp [log_im]

theorem airyZeta_mem_slitPlane {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) :
    airyZeta z ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun he => ?_, airyZeta_ne_zero hz⟩
  rw [arg_airyZeta hz h] at he
  have := abs_lt.1 h
  have : arg z = 2 * π / 3 := by linarith
  linarith

theorem airyAiRem_eq_one_add {z : ℂ} (n : ℕ) :
    airyAiRem n z = airyAiRem 1 z + 1 -
      ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / airyZeta z ^ k := by
  simp [airyAiRem, airyU]

/-- **The remainder of 9.7.5 in terms of the moments**: for `|ph z| < 2π/3`, with
`m_k = ∫ y^{2k} g`, `R_n(z) = (1 − m₀) + ∑_{k<n} (−1)^k (m_k − u_k)/ζ^k + (−1)^n ζ^{1−n} J_n(ζ)`. -/
theorem airyAiRem_eq_moments {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) (n : ℕ) :
    airyAiRem n z = (1 - airySMom 0) + ∑ k ∈ Finset.range n,
      (-1) ^ k * ((airySMom k : ℂ) - airyU k) / airyZeta z ^ k +
      (-1) ^ n * (airyZeta z / airyZeta z ^ n) * airySJ n (airyZeta z) := by
  set ζ := airyZeta z with hζdef
  have hs := airyZeta_mem_slitPlane hz h
  rw [← hζdef] at hs
  have h1 : airyAiRem 1 z = -airySJ 1 ζ := by
    rw [airyAiRem_one_repr hz h, airySJ]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hy)
    simp only [airySG, ← hζdef]
    push_cast
    field_simp
  have hJ1 : airySJ 1 ζ = (airySMom 0 : ℂ) - ζ * airySJ 0 ζ := by
    rw [airySJ, airySJ, ← integral_airySG_complex 0, ← MeasureTheory.integral_const_mul,
      ← integral_sub (integrableOn_pow_mul_airySG_complex 0)
        ((integrableOn_airySJ hs 0).const_mul ζ)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have := add_sq_ne_zero_of_slit hs y
    field_simp
    ring
  rw [airyAiRem_eq_one_add, h1, hJ1, zeta_mul_airySJ_zero hs n, ← hζdef]
  rw [show ∑ k ∈ Finset.range n, (-1) ^ k * ((airySMom k : ℂ) - airyU k) / ζ ^ k =
    ∑ k ∈ Finset.range n, (-1) ^ k * (airySMom k : ℂ) / ζ ^ k -
      ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / ζ ^ k by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring]
  ring

/-! ### The positive axis -/

/-- `J_k(ξ)` for real `ξ`. -/
noncomputable def airySJR (k : ℕ) (ξ : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (2 * k) * airySG y / (ξ + y ^ 2)

theorem airySJ_ofReal (k : ℕ) (ξ : ℝ) : airySJ k (ξ : ℂ) = (airySJR k ξ : ℂ) := by
  rw [airySJR, ← integral_complex_ofReal, airySJ]; push_cast; rfl

theorem integrableOn_airySJR {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * k) * airySG y / (ξ + y ^ 2)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_airySG k).div_const ξ).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  · exact (((continuous_pow _).continuousOn.mul continuousOn_airySG).div (by fun_prop)
      fun _ _ => by positivity).aestronglyMeasurable measurableSet_Ioi
  · have hy' : (0 : ℝ) < y := hy
    have hn : 0 ≤ y ^ (2 * k) * airySG y := mul_nonneg (by positivity) (airySG_nonneg hy'.le)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hn hξ (by nlinarith)

theorem airySJR_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) : 0 ≤ airySJR k ξ :=
  setIntegral_nonneg measurableSet_Ioi fun y hy => by
    have hy' : (0 : ℝ) < y := hy
    have := airySG_nonneg hy'.le
    positivity

theorem airySJR_le {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) : airySJR k ξ ≤ airySMom k / ξ := by
  rw [airySMom, ← integral_div]
  refine setIntegral_mono_on (integrableOn_airySJR hξ k)
    ((integrableOn_pow_mul_airySG k).div_const _) measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  have hn : 0 ≤ y ^ (2 * k) * airySG y := mul_nonneg (by positivity) (airySG_nonneg hy'.le)
  exact div_le_div_of_nonneg_left hn hξ (by nlinarith)

theorem airySMom_nonneg (k : ℕ) : 0 ≤ airySMom k :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy =>
    mul_nonneg (pow_nonneg (le_of_lt hy) _) (airySG_nonneg (le_of_lt hy))

/-- `F(x) = 2√π x^{1/4} e^{ξ} Ai(x)` on the reals. -/
noncomputable def airySFR (x : ℝ) : ℝ :=
  2 * Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (airyXi x) * Airy.Ai x

theorem airySFR_eq {x : ℝ} (hx : 0 < x) : airySFR x = Airy.Ai x / airyAiPref x := by
  have := airyAiPref_pos hx
  rw [airySFR, eq_div_iff this.ne', airyAiPref]
  have hs := Real.sqrt_pos.2 Real.pi_pos
  have hx4 : 0 < x ^ (1 / 4 : ℝ) := by positivity
  field_simp
  rw [mul_right_comm, ← Real.exp_add]; simp

theorem airyAiRem_ofReal {x : ℝ} (hx : 0 < x) (n : ℕ) :
    airyAiRem n (x : ℂ) = ((airySFR x - ∑ k ∈ Finset.range n,
      (-1) ^ k * airyU k / airyXi x ^ k : ℝ) : ℂ) := by
  rw [airyAiRem, airyZeta_ofReal hx, airyAi_ofReal, airySFR,
    show (x : ℂ) ^ (1 / 4 : ℂ) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) by
      rw [ofReal_cpow hx.le]; push_cast; ring]
  push_cast; ring

theorem abs_airyAiRem_real_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |airySFR x - ∑ k ∈ Finset.range n, (-1) ^ k * airyU k / airyXi x ^ k| ≤
      airyU n / airyXi x ^ n := by
  obtain ⟨h1, h2⟩ := dlmf_9_7_5_real hx n
  have hP := airyAiPref_pos hx
  set D := Airy.Ai x - airyAiPref x * ∑ k ∈ Finset.range n, (-1) ^ k * airyU k / airyXi x ^ k
  have hD : airySFR x - ∑ k ∈ Finset.range n, (-1) ^ k * airyU k / airyXi x ^ k =
      D / airyAiPref x := by rw [airySFR_eq hx]; field_simp; rfl
  have hpm : |(-1 : ℝ) ^ n| = 1 := by simp
  rw [hD, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  have : |D| = (-1) ^ n * D := by
    rw [← abs_of_nonneg h1, abs_mul, hpm, one_mul]
  rw [this]; linarith

theorem continuous_airySFR : Continuous airySFR := by
  unfold airySFR airyXi
  have h1 : Continuous fun x : ℝ => x ^ (1 / 4 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have h2 : Continuous fun x : ℝ => x ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have := continuous_airyAi_real
  fun_prop

theorem airySFR_zero : airySFR 0 = 0 := by
  simp [airySFR]

/-- `ξ J₀(ξ) → 0` as `ξ → 0⁺`. -/
theorem tendsto_mul_airySJR_zero :
    Tendsto (fun ξ : ℝ => ξ * airySJR 0 ξ) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ξ : ℝ => ∫ y in Ioi (0 : ℝ), ξ * (y ^ (2 * 0) * airySG y / (ξ + y ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => y ^ (2 * 0) * airySG y) ?_ ?_
      (integrableOn_pow_mul_airySG 0) ?_
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact ((integrableOn_airySJR hξ 0).const_mul ξ).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
      have hξ' : (0 : ℝ) < ξ := hξ
      have hy' : (0 : ℝ) < y := hy
      have hg := airySG_nonneg hy'.le
      rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul, mul_div_assoc', div_le_iff₀
        (by positivity)]
      nlinarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
      have hy' : (0 : ℝ) < y := hy
      have hc : ContinuousAt (fun ξ : ℝ => ξ * (y ^ (2 * 0) * airySG y / (ξ + y ^ 2))) 0 := by
        refine continuousAt_id.mul (continuousAt_const.div (continuousAt_id.add continuousAt_const)
          ?_)
        simp; positivity
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
  simp only [integral_zero] at h
  refine h.congr fun ξ => ?_
  rw [airySJR, ← MeasureTheory.integral_const_mul]

/-- **`m₀ = ∫₀^∞ g = 1`**. -/
theorem airySMom_zero : airySMom 0 = 1 := by
  have hX : Tendsto airyXi (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous airyXi := continuous_const.mul (Real.continuous_rpow_const (by norm_num))
      have h0 : airyXi 0 = 0 := by simp [airyXi, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      simpa [h0] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using airyXi_pos hx
  have hF : Tendsto airySFR (𝓝[>] 0) (𝓝 0) := by
    simpa [airySFR_zero] using (continuous_airySFR.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun x => (1 - airySMom 0) + airyXi x * airySJR 0 (airyXi x)) (𝓝[>] 0)
      (𝓝 ((1 - airySMom 0) + 0)) := (tendsto_mul_airySJR_zero.comp hX).const_add _
  have heq : ∀ᶠ x in 𝓝[>] (0 : ℝ), airySFR x = (1 - airySMom 0) + airyXi x * airySJR 0 (airyXi x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    have h := airyAiRem_eq_moments (z := (x : ℂ)) (ofReal_ne_zero.2 hx'.ne')
      (by rw [arg_ofReal_of_nonneg hx'.le, abs_zero]; positivity) 0
    rw [airyAiRem_ofReal hx', airyZeta_ofReal hx', airySJ_ofReal] at h
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one, one_mul,
      add_zero] at h
    exact_mod_cast h
  have := tendsto_nhds_unique (hF.congr' heq) hR
  linarith

/-- **The moments are the coefficients**: `∫₀^∞ y^{2k} g(y) dy = u_k`. -/
theorem airySMom_eq (k : ℕ) : airySMom k = airyU k := by
  set n := k + 1
  set e : ℕ → ℝ := fun j => (-1) ^ j * (airySMom j - airyU j) with hedef
  have hb : ∀ t : ℝ, 1 ≤ t → |∑ j ∈ Finset.range n, e j / t ^ (2 * j + 1)| ≤
      (airyU n + airySMom n) / t ^ (2 * n + 1) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    set x := nemesR (t ^ 2)
    have hx : 0 < x := lt_of_lt_of_le one_pos (one_le_nemesR (by nlinarith))
    have hξ : airyXi x = t ^ 2 := airyXi_nemesR (by positivity)
    have h := airyAiRem_eq_moments (z := (x : ℂ)) (ofReal_ne_zero.2 hx.ne')
      (by rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity) n
    rw [airyAiRem_ofReal hx, airyZeta_ofReal hx, airySJ_ofReal, hξ, airySMom_zero] at h
    have hr : airySFR x - ∑ j ∈ Finset.range n, (-1) ^ j * airyU j / (t ^ 2) ^ j =
        ∑ j ∈ Finset.range n, (-1) ^ j * (airySMom j - airyU j) / (t ^ 2) ^ j +
          (-1) ^ n * (t ^ 2 / (t ^ 2) ^ n) * airySJR n (t ^ 2) := by
      have := h; push_cast at this; rw [sub_self, zero_add] at this
      exact_mod_cast this
    have h1 := abs_airyAiRem_real_le hx n
    rw [hξ] at h1
    have h2 := airySJR_le (by positivity : 0 < t ^ 2) n
    have h3 := airySJR_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2) n
    have hsum : ∑ j ∈ Finset.range n, e j / t ^ (2 * j + 1) =
        (∑ j ∈ Finset.range n, (-1) ^ j * (airySMom j - airyU j) / (t ^ 2) ^ j) / t := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [hedef]; field_simp; ring
    rw [hsum, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    have hE : ∑ j ∈ Finset.range n, (-1) ^ j * (airySMom j - airyU j) / (t ^ 2) ^ j =
        (airySFR x - ∑ j ∈ Finset.range n, (-1) ^ j * airyU j / (t ^ 2) ^ j) -
          (-1) ^ n * (t ^ 2 / (t ^ 2) ^ n) * airySJR n (t ^ 2) := by linarith
    rw [hE]
    have hpm : |(-1 : ℝ) ^ n| = 1 := by simp
    have hJ : |(-1) ^ n * (t ^ 2 / (t ^ 2) ^ n) * airySJR n (t ^ 2)| ≤
        airySMom n / (t ^ 2) ^ n := by
      rw [abs_mul, abs_mul, hpm, one_mul, abs_of_pos (by positivity), abs_of_nonneg h3]
      calc t ^ 2 / (t ^ 2) ^ n * airySJR n (t ^ 2) ≤ t ^ 2 / (t ^ 2) ^ n *
          (airySMom n / t ^ 2) := by gcongr
        _ = airySMom n / (t ^ 2) ^ n := by field_simp
    calc |_ - _| ≤ |airySFR x - ∑ j ∈ Finset.range n, (-1) ^ j * airyU j / (t ^ 2) ^ j| +
          |(-1) ^ n * (t ^ 2 / (t ^ 2) ^ n) * airySJR n (t ^ 2)| := abs_sub _ _
      _ ≤ airyU n / (t ^ 2) ^ n + airySMom n / (t ^ 2) ^ n := add_le_add h1 hJ
      _ = (airyU n + airySMom n) / t ^ (2 * n + 1) * t := by
          rw [← pow_mul]; field_simp; ring
  have := odd_coeffs_eq_zero n e _ 1 one_pos hb k (by omega)
  simp only [hedef, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
    false_or] at this
  linarith

/-! ### The error bounds 9.7.17 -/

/-- `R_n(z) = (−1)^n ζ^{1−n} ∫₀^∞ y^{2n} g(y)/(ζ + y²) dy` for `|ph z| < 2π/3`. -/
theorem airyAiRem_eq_airySJ {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) (n : ℕ) :
    airyAiRem n z = (-1) ^ n * (airyZeta z / airyZeta z ^ n) * airySJ n (airyZeta z) := by
  rw [airyAiRem_eq_moments hz h n, airySMom_zero]
  simp [airySMom_eq]

theorem norm_airySJ_le {ζ : ℂ} {D : ℝ} (hD : 0 < D)
    (hle : ∀ y : ℝ, D ≤ ‖ζ + (y : ℂ) ^ 2‖) (n : ℕ) : ‖airySJ n ζ‖ ≤ airyU n / D := by
  rw [airySJ, ← airySMom_eq, airySMom, ← integral_div]
  refine norm_integral_le_of_norm_le ((integrableOn_pow_mul_airySG n).div_const D)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy' : (0 : ℝ) < y := hy
  have hg := airySG_nonneg hy'.le
  rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy'.le, norm_real,
    Real.norm_of_nonneg hg]
  exact div_le_div_of_nonneg_left (by positivity) hD (hle y)

theorem norm_add_ofReal_sq_ge {ζ : ℂ} (hre : 0 ≤ ζ.re) (y : ℝ) : ‖ζ‖ ≤ ‖ζ + (y : ℂ) ^ 2‖ := by
  have h1 : ‖ζ‖ ^ 2 ≤ ‖ζ + (y : ℂ) ^ 2‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [add_re, add_im, ← ofReal_pow, ofReal_re, ofReal_im, add_zero]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem norm_im_le_norm_add_ofReal_sq (ζ : ℂ) (y : ℝ) : |ζ.im| ≤ ‖ζ + (y : ℂ) ^ 2‖ := by
  calc |ζ.im| = |(ζ + (y : ℂ) ^ 2).im| := by simp [← ofReal_pow]
    _ ≤ ‖ζ + (y : ℂ) ^ 2‖ := abs_im_le_norm _

/-- **DLMF 9.7.17, `|ph z| ≤ π/3`** (Nemes 2017b): the `n`th error term of 9.7.5 is bounded in
magnitude by the first neglected term, `|R_n(z)| ≤ u_n/|ζ|ⁿ`, for every `n ≥ 0`. -/
theorem dlmf_9_7_17_Ai {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 3) (n : ℕ) :
    ‖airyAiRem n z‖ ≤ airyU n / ‖airyZeta z‖ ^ n := by
  have h' : |arg z| < 2 * π / 3 := by linarith [Real.pi_pos]
  have hs := airyZeta_mem_slitPlane hz h'
  have hζ0 := airyZeta_ne_zero hz
  have hn : 0 < ‖airyZeta z‖ := norm_pos_iff.2 hζ0
  have hre : 0 ≤ (airyZeta z).re := by
    rw [← abs_arg_le_pi_div_two_iff, arg_airyZeta hz h', abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  rw [airyAiRem_eq_airySJ hz h' n, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_div, norm_pow]
  have hJ := norm_airySJ_le hn (norm_add_ofReal_sq_ge hre) n
  calc ‖airyZeta z‖ / ‖airyZeta z‖ ^ n * ‖airySJ n (airyZeta z)‖ ≤
      ‖airyZeta z‖ / ‖airyZeta z‖ ^ n * (airyU n / ‖airyZeta z‖) := by gcongr
    _ = airyU n / ‖airyZeta z‖ ^ n := by field_simp

/-- **DLMF 9.7.17, `π/3 ≤ |ph z| < 2π/3`, the `|csc ph ζ|` branch** (Nemes 2017b):
`|R_n(z)| ≤ (u_n/|ζ|ⁿ) |csc(ph ζ)|`, `n ≥ 0`. -/
theorem dlmf_9_7_17_Ai_csc {z : ℂ} (hz : z ≠ 0) (h1 : π / 3 ≤ |arg z|) (h : |arg z| < 2 * π / 3)
    (n : ℕ) :
    ‖airyAiRem n z‖ ≤ airyU n / ‖airyZeta z‖ ^ n / |Real.sin (arg (airyZeta z))| := by
  have hs := airyZeta_mem_slitPlane hz h
  have hζ0 := airyZeta_ne_zero hz
  have hn : 0 < ‖airyZeta z‖ := norm_pos_iff.2 hζ0
  have harg := arg_airyZeta hz h
  have hsin : 0 < |Real.sin (arg (airyZeta z))| := by
    rw [harg]
    have hb := abs_lt.1 h
    rcases le_or_gt 0 (arg z) with ha | ha
    · rw [abs_of_nonneg ha] at h1
      exact abs_pos.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · rw [abs_of_neg ha] at h1
      have : Real.sin (3 / 2 * arg z) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      exact abs_pos.2 this.ne
  have hD : ∀ y : ℝ, ‖airyZeta z‖ * |Real.sin (arg (airyZeta z))| ≤
      ‖airyZeta z + (y : ℂ) ^ 2‖ := fun y => by
    have := norm_im_le_norm_add_ofReal_sq (airyZeta z) y
    rw [Complex.sin_arg, abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne']
    exact this
  rw [airyAiRem_eq_airySJ hz h n, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_div, norm_pow]
  have hJ := norm_airySJ_le (mul_pos hn hsin) hD n
  calc ‖airyZeta z‖ / ‖airyZeta z‖ ^ n * ‖airySJ n (airyZeta z)‖ ≤
      ‖airyZeta z‖ / ‖airyZeta z‖ ^ n * (airyU n / (‖airyZeta z‖ *
        |Real.sin (arg (airyZeta z))|)) := by gcongr
    _ = airyU n / ‖airyZeta z‖ ^ n / |Real.sin (arg (airyZeta z))| := by field_simp

end Azurite.DLMF
