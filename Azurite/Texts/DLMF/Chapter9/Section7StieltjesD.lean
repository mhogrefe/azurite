/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Stieltjes
public import Azurite.Texts.DLMF.Chapter9.Section8NemesQD

@[expose] public section

/-!
# A Stieltjes representation of the normalized `Ai′`

The `Ai′` analogue of `Section7Stieltjes`: with `z = (3/2)^{2/3}u^{4/3}`,
`φ̃(u) = −(2√π/(3/2)^{1/6}) u^{2/3} e^{u²} Ai′(z) − u = u S₁(z)` (`S₁ = airyAiDRem 1`), and

  `−2√π z^{−1/4} e^{ζ} Ai′(z) − 1 = ∫₀^∞ w̃(y)/(ζ + y²) dy`,
  `w̃(y) = −(2/(√π (3/2)^{1/6})) y^{2/3} e^{−y²} Ai′(r) ≥ 0`.

The moments are `∫ y^{2k} w̃ = −v_{k+1}` and `S_{n+1}(z) = (−1)ⁿ ζ^{−n} ∫ y^{2n} w̃/(ζ + y²)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `φ̃` -/

/-- `φ̃(u) = −(2√π/(3/2)^{1/6}) u^{2/3} e^{u²} Ai′((3/2)^{2/3}u^{4/3}) − u`. -/
noncomputable def airySPhiD (u : ℂ) : ℂ :=
  -(2 * Real.sqrt π / airySA * u ^ (2 / 3 : ℂ) * cexp (u ^ 2) * airyAiD (airySZ u)) - u

theorem cpow_two_thirds_mul {u : ℂ} (hu0 : u ≠ 0) : u ^ (2 / 3 : ℂ) * u ^ (1 / 3 : ℂ) = u := by
  rw [← cpow_add _ _ hu0]; norm_num

theorem airySPhiD_eq {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    airySPhiD u = u * airyAiDRem 1 (airySZ u) := by
  have ha : (airySA : ℂ) ≠ 0 := ofReal_ne_zero.2 airySA_pos.ne'
  have h3 : u ^ (1 / 3 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h => hu0 h.1
  rw [airySPhiD, airyAiDRem, airySZ_cpow_quarter hu hu0, airyZeta_airySZ hu hu0]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, airyV_zero, ofReal_one, div_one,
    mul_one]
  have key : u / u ^ (1 / 3 : ℂ) = u ^ (2 / 3 : ℂ) := by
    rw [div_eq_iff h3, cpow_two_thirds_mul hu0]
  rw [← key]
  field_simp

theorem continuousOn_airySPhiD : ContinuousOn airySPhiD closedRHP := fun u hu => by
  have hu' : 0 ≤ u.re := hu
  have h1 := continuousAt_cpow_rhp hu' (p := 4 / 3) (by norm_num)
  have h0 := continuousAt_cpow_rhp hu' (p := 2 / 3) (by norm_num)
  have h2 : ContinuousAt (fun w => airyAiD (airySZ w)) u :=
    differentiable_airyAiD.continuous.continuousAt.comp (continuousAt_const.mul h1)
  have h3 : ContinuousAt (fun w : ℂ => cexp (w ^ 2)) u :=
    (Complex.continuous_exp.comp (continuous_pow 2)).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  unfold airySPhiD
  exact ((((continuousAt_const.mul h0).mul h3).mul h2).neg).sub continuousAt_id

theorem differentiableOn_airySPhiD : DifferentiableOn ℂ airySPhiD openRHP := fun u hu => by
  have hs : u ∈ slitPlane := Or.inl hu
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (4 / 3 : ℂ)) u :=
    differentiableAt_id.cpow_const (by simpa using hs)
  have h0 : DifferentiableAt ℂ (fun w : ℂ => w ^ (2 / 3 : ℂ)) u :=
    differentiableAt_id.cpow_const (by simpa using hs)
  have h2 : DifferentiableAt ℂ (fun w => airyAiD (airySZ w)) u :=
    (differentiable_airyAiD _).comp u ((differentiableAt_const _).mul h1)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => cexp (w ^ 2)) u :=
    (Complex.differentiable_exp.comp (differentiable_pow 2)).differentiableAt
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold airySPhiD
  exact (((((differentiableAt_const _).mul h0).mul h3).mul h2).neg).sub differentiableAt_id

/-- `K̃ = (u₁ + u₀/6) 8√2`. -/
noncomputable def airySKD : ℝ := (airyU 1 + 1 / 6 * airyU 0) * (8 * Real.sqrt 2)

theorem norm_airySPhiD_le {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    ‖airySPhiD u‖ ≤ airySKD / ‖u‖ := by
  have hs := airySZ_mem_slitPlane hu hu0
  have hR := norm_airyAiDRem_le hs 0
  rw [airyZeta_airySZ hu hu0, norm_pow] at hR
  have harg := abs_arg_airySZ_le hu hu0
  have hc : 1 / 2 ≤ Real.cos (arg (airySZ u) / 2) := by
    rw [← Real.cos_pi_div_three]
    have := abs_le.1 harg
    rw [← Real.cos_abs (arg (airySZ u) / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_two]; linarith
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [airySPhiD_eq hu hu0, norm_mul]
  have hU := airyU_pos 1
  have hU0 := airyU_pos 0
  set c := Real.cos (arg (airySZ u) / 2)
  have hden : (1 / 2) ^ 3 * Real.sqrt (1 / 2) ≤ c ^ (3 * (0 + 1)) * Real.sqrt c := by
    gcongr
  have hs2 : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  simp only [CharP.cast_eq_zero, mul_zero, zero_add] at hR
  calc ‖u‖ * ‖airyAiDRem (0 + 1) (airySZ u)‖ ≤ ‖u‖ * ((airyU (0 + 1) + 1 / 6 * airyU 0) /
        ((‖u‖ ^ 2) ^ (0 + 1) * c ^ (3 * (0 + 1)) * Real.sqrt c)) := by gcongr
    _ ≤ ‖u‖ * ((airyU 1 + 1 / 6 * airyU 0) / (‖u‖ ^ 2 * ((1 / 2) ^ 3 * Real.sqrt (1 / 2)))) := by
        rw [zero_add, pow_one, mul_assoc]; gcongr
    _ = airySKD / ‖u‖ := by
        unfold airySKD
        field_simp
        linear_combination (-8) * hs2

theorem airySPhiD_bound : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖airySPhiD z‖ ≤ airySKD / ‖z‖ :=
  fun z hz h1 => norm_airySPhiD_le hz (norm_pos_iff.1 (by linarith))

theorem airySPhiD_conj {u : ℂ} (hu : 0 ≤ u.re) : airySPhiD (conj u) = conj (airySPhiD u) := by
  rw [airySPhiD, airySPhiD, airySZ_conj hu, airyAiD_conj,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, conj_cpow_real hu,
    ← map_pow, Complex.exp_conj]
  simp only [map_sub, map_neg, map_mul, map_div₀, conj_ofReal, map_ofNat]

/-- `ℜφ̃(iy) = −(√π/(3/2)^{1/6}) y^{2/3} e^{−y²} Ai′(r)`. -/
theorem re_airySPhiD_mul_I {y : ℝ} (hy : 0 < y) :
    (airySPhiD ((y : ℂ) * I)).re =
      -(Real.sqrt π / airySA * y ^ (2 / 3 : ℝ) * Real.exp (-y ^ 2) * Airy.AiD (airySR y)) := by
  have h1 := dlmf_9_2_11_lower_deriv (airySR y : ℂ)
  rw [airyAiD_ofReal, airyBiD_ofReal] at h1
  have hP : cexp (π * I / 3) = cexp (2 * π * I / 3) * cexp (-(π * I / 3)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hphi : airySPhiD ((y : ℂ) * I) = -((Real.sqrt π : ℂ) / airySA *
      ((y ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (Real.exp (-y ^ 2) : ℂ)) *
      ((Airy.AiD (airySR y) : ℂ) - I * Airy.BiD (airySR y)) - (y : ℂ) * I := by
    rw [airySPhiD, airySZ_mul_I hy, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      mul_I_cpow hy, show cexp (((y : ℂ) * I) ^ 2) = (Real.exp (-y ^ 2) : ℂ) by
        rw [ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring]
    have he : cexp ((((2 / 3 : ℝ) * (π / 2) : ℝ) : ℂ) * I) = cexp (π * I / 3) := by
      congr 1; push_cast; ring
    rw [he]
    have ha : (airySA : ℂ) ≠ 0 := ofReal_ne_zero.2 airySA_pos.ne'
    have hC : cexp (2 * π * I / 3) ≠ 0 := Complex.exp_ne_zero _
    have hcc : cexp (-(π * I / 3)) * cexp (π * I / 3) = 1 := by
      rw [← Complex.exp_add]; simp
    generalize airyAiD ((airySR y : ℂ) * cexp (2 * π * I / 3)) = A at *
    generalize cexp (2 * π * I / 3) = C at *
    generalize cexp (π * I / 3) = P at *
    generalize cexp (-(π * I / 3)) = P' at *
    generalize ((y ^ (2 / 3 : ℝ) : ℝ) : ℂ) = Y at *
    generalize (Real.exp (-y ^ 2) : ℂ) = E at *
    subst hP
    field_simp
    linear_combination (-(Real.sqrt π : ℂ) * Y * E * P') * h1 +
      (-((Real.sqrt π : ℂ) * Y * E * ((Airy.AiD (airySR y) : ℂ) - I * Airy.BiD (airySR y)))) * hcc
  rw [hphi, sub_re, neg_mul, neg_re]
  simp only [← ofReal_mul, ← ofReal_div, re_ofReal_mul]
  simp

/-! ### The weight `w̃` and the representation -/

/-- `w̃(y) = −(2/(√π (3/2)^{1/6})) y^{2/3} e^{−y²} Ai′(r)`. -/
noncomputable def airySWD (y : ℝ) : ℝ :=
  -(2 / (Real.sqrt π * airySA) * y ^ (2 / 3 : ℝ) * Real.exp (-y ^ 2) * Airy.AiD (airySR y))

theorem airyAiD_ge_neg_c₂ {x : ℝ} (hx : 0 ≤ x) : -Airy.c₂ ≤ Airy.AiD x := by
  have hmono : MonotoneOn Airy.AiD (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_airyAiD_real.continuousOn
      (fun x _ => (Airy.hasDerivAt_AiD x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(Airy.hasDerivAt_AiD x).deriv]
        exact mul_nonneg (le_of_lt hx) (airyAi_nonneg' (le_of_lt hx)))
  rw [← Airy.AiD_zero]; exact hmono self_mem_Ici hx hx

theorem airySWD_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ airySWD y := by
  have := airyAiD_neg_of_nonneg (airySR_nonneg hy)
  have := airySA_pos
  have := Real.sqrt_pos.2 Real.pi_pos
  unfold airySWD
  have : 0 ≤ 2 / (Real.sqrt π * airySA) * y ^ (2 / 3 : ℝ) * Real.exp (-y ^ 2) := by positivity
  nlinarith

/-- `K_w̃ = 2 Ai′-bound/(√π (3/2)^{1/6})`. -/
noncomputable def airySKw : ℝ := 2 / (Real.sqrt π * airySA) * Airy.c₂

theorem airySWD_le {y : ℝ} (hy : 0 ≤ y) :
    airySWD y ≤ airySKw * (y ^ (2 / 3 : ℝ) * Real.exp (-1 * y ^ 2)) := by
  have hA := airyAiD_ge_neg_c₂ (airySR_nonneg hy)
  have := airySA_pos
  have := Real.sqrt_pos.2 Real.pi_pos
  have hp : 0 ≤ 2 / (Real.sqrt π * airySA) * y ^ (2 / 3 : ℝ) * Real.exp (-y ^ 2) := by positivity
  rw [airySWD, airySKw, neg_one_mul]
  nlinarith

theorem continuous_airySWD : Continuous airySWD := by
  unfold airySWD
  have := continuous_airyAiD_real.comp continuous_airySR
  have h2 : Continuous fun y : ℝ => y ^ (2 / 3 : ℝ) := Real.continuous_rpow_const (by norm_num)
  fun_prop

theorem integrableOn_pow_mul_airySWD (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * k) * airySWD y) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := (2 * k : ℝ) + 2 / 3) (by have : (0 : ℝ) ≤ 2 * k := by positivity
                                   linarith)).const_mul airySKw
  refine hi.mono' (((continuous_pow _).mul continuous_airySWD).continuousOn.aestronglyMeasurable
    measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy' : 0 < y := hy
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy'.le _) (airySWD_nonneg hy'.le))]
  have hp : y ^ (2 * k) * y ^ (2 / 3 : ℝ) = y ^ ((2 * k : ℝ) + 2 / 3) := by
    rw [Real.rpow_add hy', ← Real.rpow_natCast]; push_cast; ring_nf
  calc y ^ (2 * k) * airySWD y ≤ y ^ (2 * k) * (airySKw * (y ^ (2 / 3 : ℝ) *
        Real.exp (-1 * y ^ 2))) := by gcongr; exact airySWD_le hy'.le
    _ = airySKw * (y ^ ((2 * k : ℝ) + 2 / 3) * Real.exp (-1 * y ^ 2)) := by rw [← hp]; ring

/-- **The Stieltjes representation in `u`**: for `ℜu > 0`, `φ̃(u) = u ∫₀^∞ w̃(y)/(u² + y²) dy`. -/
theorem airySPhiD_repr {u : ℂ} (hu : 0 < u.re) :
    airySPhiD u = u * ∫ y in Ioi (0 : ℝ), (airySWD y : ℂ) / (u ^ 2 + (y : ℂ) ^ 2) := by
  rw [halfPlane_repr_re continuousOn_airySPhiD differentiableOn_airySPhiD airySPhiD_bound
    (fun z hz => airySPhiD_conj hz) hu]
  have : ∫ y in Ioi (0 : ℝ), ((airySPhiD (y * I)).re : ℂ) / (u ^ 2 + (y : ℂ) ^ 2) =
      ∫ y in Ioi (0 : ℝ), ((π / 2 : ℝ) : ℂ) * ((airySWD y : ℂ) / (u ^ 2 + (y : ℂ) ^ 2)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hr : (airySPhiD ((y : ℂ) * I)).re = π / 2 * airySWD y := by
      rw [re_airySPhiD_mul_I hy, airySWD]
      have hs := Real.sqrt_pos.2 Real.pi_pos
      have hs2 := Real.mul_self_sqrt Real.pi_pos.le
      have := airySA_pos
      field_simp
      linear_combination (-(y ^ (2 / 3 : ℝ) * Airy.AiD (airySR y))) * hs2
    rw [hr]; push_cast; ring
  rw [this, MeasureTheory.integral_const_mul]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  push_cast
  field_simp

/-- `S₁(z) = −2√π z^{−1/4}e^{ζ}Ai′(z) − 1 = ∫₀^∞ w̃(y)/(ζ + y²) dy`, `|ph z| < 2π/3`. -/
theorem airyAiDRem_one_repr {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) :
    airyAiDRem 1 z = ∫ y in Ioi (0 : ℝ), (airySWD y : ℂ) / (airyZeta z + (y : ℂ) ^ 2) := by
  have hu := re_airySU_pos hz h
  have hu0 := airySU_ne_zero hz
  have h1 := airySPhiD_repr hu
  rw [airySPhiD_eq hu.le hu0, airySZ_airySU hz h, airySU_sq] at h1
  exact mul_left_cancel₀ hu0 h1

/-! ### Moments and the remainder -/

/-- `μ̃_k = ∫₀^∞ y^{2k} w̃(y) dy` (`= −v_{k+1}`, `airySMomD_eq`). -/
noncomputable def airySMomD (k : ℕ) : ℝ := ∫ y in Ioi (0 : ℝ), y ^ (2 * k) * airySWD y

/-- `J̃_k(ζ) = ∫₀^∞ y^{2k} w̃(y)/(ζ + y²) dy`. -/
noncomputable def airySJD (k : ℕ) (ζ : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (2 * k) * (airySWD y : ℂ) / (ζ + (y : ℂ) ^ 2)

theorem integrableOn_pow_mul_airySWD_mul {k : ℕ} {b : ℝ → ℂ} {M : ℝ}
    (hb : ContinuousOn b (Ioi 0)) (hM : ∀ y, ‖b y‖ ≤ M) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (2 * k) * (airySWD y : ℂ) * b y) (Ioi 0) := by
  have hi : IntegrableOn (fun y : ℝ => ((y ^ (2 * k) * airySWD y : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_pow_mul_airySWD k).ofReal
  refine (hi.norm.mul_const M).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun y _ => ?_))
  · refine (ContinuousOn.mul ?_ hb).aestronglyMeasurable measurableSet_Ioi
    exact (continuous_ofReal.comp ((continuous_pow (2 * k)).mul
      continuous_airySWD)).continuousOn.congr fun y _ => by
        simp only [Function.comp_apply, Pi.mul_apply]; push_cast; ring
  · rw [norm_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)

theorem integrableOn_airySJD {ζ : ℂ} (hζ : ζ ∈ slitPlane) (k : ℕ) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (2 * k) * (airySWD y : ℂ) / (ζ + (y : ℂ) ^ 2))
      (Ioi 0) := by
  obtain ⟨c, hc, h⟩ := exists_norm_add_sq_ge hζ
  have := integrableOn_pow_mul_airySWD_mul (k := k) (b := fun y : ℝ => 1 / (ζ + (y : ℂ) ^ 2))
    (M := 1 / c) (ContinuousOn.div continuousOn_const (by fun_prop)
      fun y _ => add_sq_ne_zero_of_slit hζ y) (fun y => by
        rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hc (h y))
  exact this.congr_fun (fun y _ => by simp only [mul_one_div]) measurableSet_Ioi

theorem integrableOn_pow_mul_airySWD_complex (k : ℕ) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (2 * k) * (airySWD y : ℂ)) (Ioi 0) := by
  have := integrableOn_pow_mul_airySWD_mul (k := k) (b := fun _ => (1 : ℂ)) (M := 1)
    continuousOn_const (fun _ => by simp)
  exact this.congr_fun (fun y _ => by simp) measurableSet_Ioi

theorem integral_airySWD_complex (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (2 * k) * (airySWD y : ℂ) = (airySMomD k : ℂ) := by
  rw [airySMomD, ← integral_complex_ofReal]; push_cast; rfl

theorem airySJD_zero_expand {ζ : ℂ} (hζ : ζ ∈ slitPlane) (N : ℕ) :
    airySJD 0 ζ = ∑ j ∈ Finset.range N, (-1) ^ j * (airySMomD j : ℂ) / ζ ^ (j + 1) +
      (-1) ^ N / ζ ^ N * airySJD N ζ := by
  have hζ0 := slitPlane_ne_zero hζ
  have hpt : ∀ y : ℝ, (y : ℂ) ^ (2 * 0) * (airySWD y : ℂ) / (ζ + (y : ℂ) ^ 2) =
      ∑ j ∈ Finset.range N, (-1) ^ j / ζ ^ (j + 1) * ((y : ℂ) ^ (2 * j) * (airySWD y : ℂ)) +
        (-1) ^ N / ζ ^ N * ((y : ℂ) ^ (2 * N) * (airySWD y : ℂ) / (ζ + (y : ℂ) ^ 2)) :=
    fun y => by
      have hw := add_sq_ne_zero_of_slit hζ y
      have h := div_add_sq_expand hζ0 hw N
      have e : ∀ k : ℕ, ((y : ℂ) ^ 2) ^ k = (y : ℂ) ^ (2 * k) := fun k => by rw [← pow_mul]
      simp only [e] at h
      have h' : (1 : ℂ) / (ζ + (y : ℂ) ^ 2) = (∑ k ∈ Finset.range N,
          (-1) ^ k * (y : ℂ) ^ (2 * k) / ζ ^ k + (-1) ^ N * (ζ / ζ ^ N) *
            ((y : ℂ) ^ (2 * N) / (ζ + (y : ℂ) ^ 2))) / ζ := by
        rw [← h]; field_simp
      rw [show (y : ℂ) ^ (2 * 0) * (airySWD y : ℂ) / (ζ + (y : ℂ) ^ 2) =
        (airySWD y : ℂ) * (1 / (ζ + (y : ℂ) ^ 2)) by ring, h', add_div, Finset.sum_div, mul_add,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by field_simp; ring
      · field_simp
  rw [airySJD]
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_airySWD_complex k).const_mul ((-1) ^ k / ζ ^ (k + 1)))
      ((integrableOn_airySJD hζ N).const_mul _),
    integral_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_airySWD_complex k).const_mul ((-1) ^ k / ζ ^ (k + 1))]
  simp_rw [MeasureTheory.integral_const_mul, integral_airySWD_complex]
  rw [airySJD]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem airyAiDRem_eq_one_add {z : ℂ} (n : ℕ) :
    airyAiDRem (n + 1) z = airyAiDRem 1 z -
      ∑ j ∈ Finset.range n, (-1) ^ (j + 1) * (airyV (j + 1) : ℂ) / airyZeta z ^ (j + 1) := by
  simp only [airyAiDRem]
  rw [Finset.sum_range_succ', Finset.range_one, Finset.sum_singleton]
  ring

/-- `S_{N+1}(z) = ∑_{j<N} (−1)^j (μ̃_j + v_{j+1})/ζ^{j+1} + (−1)^N ζ^{−N} J̃_N(ζ)`. -/
theorem airyAiDRem_eq_moments {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) (N : ℕ) :
    airyAiDRem (N + 1) z = ∑ j ∈ Finset.range N,
      (-1) ^ j * ((airySMomD j : ℂ) + airyV (j + 1)) / airyZeta z ^ (j + 1) +
      (-1) ^ N / airyZeta z ^ N * airySJD N (airyZeta z) := by
  have hs := airyZeta_mem_slitPlane hz h
  rw [airyAiDRem_eq_one_add, airyAiDRem_one_repr hz h]
  have h0 : ∫ y in Ioi (0 : ℝ), (airySWD y : ℂ) / (airyZeta z + (y : ℂ) ^ 2) =
      airySJD 0 (airyZeta z) := by
    rw [airySJD]; congr 1; ext y; simp
  rw [h0, airySJD_zero_expand hs N]
  rw [show ∑ j ∈ Finset.range N, (-1) ^ j * ((airySMomD j : ℂ) + airyV (j + 1)) /
      airyZeta z ^ (j + 1) = ∑ j ∈ Finset.range N, (-1) ^ j * (airySMomD j : ℂ) /
      airyZeta z ^ (j + 1) - ∑ j ∈ Finset.range N, (-1) ^ (j + 1) * (airyV (j + 1) : ℂ) /
      airyZeta z ^ (j + 1) by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring]
  ring

/-! ### The positive axis and the moments -/

noncomputable def airySJDR (k : ℕ) (ξ : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (2 * k) * airySWD y / (ξ + y ^ 2)

theorem airySJD_ofReal (k : ℕ) (ξ : ℝ) : airySJD k (ξ : ℂ) = (airySJDR k ξ : ℂ) := by
  rw [airySJDR, ← integral_complex_ofReal, airySJD]; push_cast; rfl

theorem integrableOn_airySJDR {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * k) * airySWD y / (ξ + y ^ 2)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_airySWD k).div_const ξ).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  · exact (((continuous_pow _).mul continuous_airySWD).continuousOn.div (by fun_prop)
      fun _ _ => by positivity).aestronglyMeasurable measurableSet_Ioi
  · have hy' : (0 : ℝ) < y := hy
    have hn : 0 ≤ y ^ (2 * k) * airySWD y := mul_nonneg (by positivity) (airySWD_nonneg hy'.le)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hn hξ (by nlinarith)

theorem airySJDR_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) : 0 ≤ airySJDR k ξ :=
  setIntegral_nonneg measurableSet_Ioi fun y hy => by
    have hy' : (0 : ℝ) < y := hy
    have := airySWD_nonneg hy'.le
    positivity

theorem airySMomD_nonneg (k : ℕ) : 0 ≤ airySMomD k :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy =>
    mul_nonneg (pow_nonneg (le_of_lt hy) _) (airySWD_nonneg (le_of_lt hy))

theorem airySJDR_le {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) : airySJDR k ξ ≤ airySMomD k / ξ := by
  rw [airySMomD, ← integral_div]
  refine setIntegral_mono_on (integrableOn_airySJDR hξ k)
    ((integrableOn_pow_mul_airySWD k).div_const _) measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  have hn : 0 ≤ y ^ (2 * k) * airySWD y := mul_nonneg (by positivity) (airySWD_nonneg hy'.le)
  exact div_le_div_of_nonneg_left hn hξ (by nlinarith)

theorem airyAiDRem_ofReal {x : ℝ} (hx : 0 < x) (n : ℕ) :
    airyAiDRem n (x : ℂ) = ((-Airy.AiD x / airyAiDPref x - ∑ k ∈ Finset.range n,
      (-1) ^ k * airyV k / airyXi x ^ k : ℝ) : ℂ) := by
  have hP := airyAiDPref_pos hx
  have hx4 : 0 < x ^ (1 / 4 : ℝ) := by positivity
  have hs := Real.sqrt_pos.2 Real.pi_pos
  rw [airyAiDRem, airyZeta_ofReal hx, airyAiD_ofReal,
    show (x : ℂ) ^ (1 / 4 : ℂ) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) by
      rw [ofReal_cpow hx.le]; push_cast; ring, airyAiDPref]
  have he : (Real.exp (airyXi x) : ℂ) * (Real.exp (-airyXi x) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add]; simp
  have hx4' : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx4.ne'
  have hs' : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have he' : (Real.exp (-airyXi x) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  push_cast at he he' ⊢
  field_simp
  linear_combination (-(2 * (Real.sqrt π : ℂ) * (Airy.AiD x : ℂ))) * he

theorem abs_airyAiDRem_real_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    |-Airy.AiD x / airyAiDPref x - ∑ k ∈ Finset.range n, (-1) ^ k * airyV k / airyXi x ^ k| ≤
      -airyV n / airyXi x ^ n := by
  obtain ⟨h1, h2⟩ := dlmf_9_7_6_real hx hn
  set E := -Airy.AiD x / airyAiDPref x - ∑ k ∈ Finset.range n, (-1) ^ k * airyV k / airyXi x ^ k
  have hpm : |(-1 : ℝ) ^ (n + 1)| = 1 := by simp
  have : |E| = (-1) ^ (n + 1) * E := by rw [← abs_of_nonneg h1, abs_mul, hpm, one_mul]
  rw [this]; exact h2

/-- **The moments are the coefficients**: `∫₀^∞ y^{2k} w̃(y) dy = −v_{k+1}`. -/
theorem airySMomD_eq (k : ℕ) : airySMomD k = -airyV (k + 1) := by
  set N := k + 1
  set e : ℕ → ℝ := fun j => (-1) ^ j * (airySMomD j + airyV (j + 1)) with hedef
  have hb : ∀ t : ℝ, 1 ≤ t → |∑ j ∈ Finset.range N, e j / t ^ (2 * j + 1)| ≤
      (-airyV (N + 1) + airySMomD N) / t ^ (2 * N + 1) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    set x := nemesR (t ^ 2)
    have hx : 0 < x := lt_of_lt_of_le one_pos (one_le_nemesR (by nlinarith))
    have hξ : airyXi x = t ^ 2 := airyXi_nemesR (by positivity)
    have h := airyAiDRem_eq_moments (z := (x : ℂ)) (ofReal_ne_zero.2 hx.ne')
      (by rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity) N
    rw [airyAiDRem_ofReal hx, airyZeta_ofReal hx, airySJD_ofReal, hξ] at h
    have hr : -Airy.AiD x / airyAiDPref x - ∑ j ∈ Finset.range (N + 1),
        (-1) ^ j * airyV j / (t ^ 2) ^ j =
        ∑ j ∈ Finset.range N, (-1) ^ j * (airySMomD j + airyV (j + 1)) / (t ^ 2) ^ (j + 1) +
          (-1) ^ N / (t ^ 2) ^ N * airySJDR N (t ^ 2) := by
      exact_mod_cast h
    have h1 := abs_airyAiDRem_real_le hx (n := N + 1) (by omega)
    rw [hξ] at h1
    have h2 := airySJDR_le (by positivity : 0 < t ^ 2) N
    have h3 := airySJDR_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2) N
    have hsum : ∑ j ∈ Finset.range N, e j / t ^ (2 * j + 1) =
        t * ∑ j ∈ Finset.range N, (-1) ^ j * (airySMomD j + airyV (j + 1)) / (t ^ 2) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hedef]; field_simp; ring
    rw [hsum, abs_mul, abs_of_pos ht0]
    have hE : ∑ j ∈ Finset.range N, (-1) ^ j * (airySMomD j + airyV (j + 1)) / (t ^ 2) ^ (j + 1) =
        (-Airy.AiD x / airyAiDPref x - ∑ j ∈ Finset.range (N + 1),
          (-1) ^ j * airyV j / (t ^ 2) ^ j) - (-1) ^ N / (t ^ 2) ^ N * airySJDR N (t ^ 2) := by
      linarith
    rw [hE]
    have hpm : |(-1 : ℝ) ^ N| = 1 := by simp
    have hJ : |(-1) ^ N / (t ^ 2) ^ N * airySJDR N (t ^ 2)| ≤ airySMomD N / (t ^ 2) ^ (N + 1) := by
      rw [abs_mul, abs_div, hpm, abs_of_pos (by positivity), abs_of_nonneg h3]
      calc 1 / (t ^ 2) ^ N * airySJDR N (t ^ 2) ≤ 1 / (t ^ 2) ^ N * (airySMomD N / t ^ 2) := by
            gcongr
        _ = airySMomD N / (t ^ 2) ^ (N + 1) := by rw [pow_succ]; field_simp; ring
    calc t * |_ - _| ≤ t * (|-Airy.AiD x / airyAiDPref x - ∑ j ∈ Finset.range (N + 1),
          (-1) ^ j * airyV j / (t ^ 2) ^ j| + |(-1) ^ N / (t ^ 2) ^ N * airySJDR N (t ^ 2)|) := by
          gcongr; exact abs_sub _ _
      _ ≤ t * (-airyV (N + 1) / (t ^ 2) ^ (N + 1) + airySMomD N / (t ^ 2) ^ (N + 1)) := by
          gcongr
      _ = (-airyV (N + 1) + airySMomD N) / t ^ (2 * N + 1) := by
          rw [← pow_mul]; field_simp; ring
  have := odd_coeffs_eq_zero N e _ 1 one_pos hb k (by omega)
  simp only [hedef, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
    false_or] at this
  linarith

/-! ### The error bounds 9.7.17 for `Ai′` -/

theorem airyAiDRem_eq_airySJD {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) (N : ℕ) :
    airyAiDRem (N + 1) z = (-1) ^ N / airyZeta z ^ N * airySJD N (airyZeta z) := by
  rw [airyAiDRem_eq_moments hz h N]
  simp [airySMomD_eq]

theorem norm_airySJD_le {ζ : ℂ} {D : ℝ} (hD : 0 < D)
    (hle : ∀ y : ℝ, D ≤ ‖ζ + (y : ℂ) ^ 2‖) (N : ℕ) : ‖airySJD N ζ‖ ≤ -airyV (N + 1) / D := by
  rw [airySJD, ← airySMomD_eq, airySMomD, ← integral_div]
  refine norm_integral_le_of_norm_le ((integrableOn_pow_mul_airySWD N).div_const D)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy' : (0 : ℝ) < y := hy
  have hg := airySWD_nonneg hy'.le
  rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy'.le, norm_real,
    Real.norm_of_nonneg hg]
  exact div_le_div_of_nonneg_left (by positivity) hD (hle y)

/-- **DLMF 9.7.17 for (9.7.6), `|ph z| ≤ π/3`** (Nemes 2017b): for `n ≥ 1` the `n`th error term
of 9.7.6 is bounded in magnitude by the first neglected term, `|S_n(z)| ≤ |v_n|/|ζ|ⁿ`. -/
theorem dlmf_9_7_17_AiD {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 3) {n : ℕ} (hn : 1 ≤ n) :
    ‖airyAiDRem n z‖ ≤ |airyV n| / ‖airyZeta z‖ ^ n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h' : |arg z| < 2 * π / 3 := by linarith [Real.pi_pos]
  have hζ0 := airyZeta_ne_zero hz
  have hn' : 0 < ‖airyZeta z‖ := norm_pos_iff.2 hζ0
  have hre : 0 ≤ (airyZeta z).re := by
    rw [← abs_arg_le_pi_div_two_iff, arg_airyZeta hz h', abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  have hv : |airyV (N + 1)| = -airyV (N + 1) := by
    have := airySMomD_eq N; have := airySMomD_nonneg N
    rw [abs_of_nonpos (by linarith)]
  rw [airyAiDRem_eq_airySJD hz h' N, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_pow, hv]
  have hJ := norm_airySJD_le hn' (norm_add_ofReal_sq_ge hre) N
  calc 1 / ‖airyZeta z‖ ^ N * ‖airySJD N (airyZeta z)‖ ≤
      1 / ‖airyZeta z‖ ^ N * (-airyV (N + 1) / ‖airyZeta z‖) := by gcongr
    _ = -airyV (N + 1) / ‖airyZeta z‖ ^ (N + 1) := by rw [pow_succ]; field_simp

/-- **DLMF 9.7.17 for (9.7.6), the `|csc ph ζ|` branch** (`π/3 ≤ |ph z| < 2π/3`, `n ≥ 1`). -/
theorem dlmf_9_7_17_AiD_csc {z : ℂ} (hz : z ≠ 0) (h1 : π / 3 ≤ |arg z|) (h : |arg z| < 2 * π / 3)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖airyAiDRem n z‖ ≤ |airyV n| / ‖airyZeta z‖ ^ n / |Real.sin (arg (airyZeta z))| := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hζ0 := airyZeta_ne_zero hz
  have hn' : 0 < ‖airyZeta z‖ := norm_pos_iff.2 hζ0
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
    rw [Complex.sin_arg, abs_div, abs_of_pos hn', mul_div_cancel₀ _ hn'.ne']
    exact this
  have hv : |airyV (N + 1)| = -airyV (N + 1) := by
    have := airySMomD_eq N; have := airySMomD_nonneg N
    rw [abs_of_nonpos (by linarith)]
  rw [airyAiDRem_eq_airySJD hz h N, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_pow, hv]
  have hJ := norm_airySJD_le (mul_pos hn' hsin) hD N
  calc 1 / ‖airyZeta z‖ ^ N * ‖airySJD N (airyZeta z)‖ ≤
      1 / ‖airyZeta z‖ ^ N * (-airyV (N + 1) / (‖airyZeta z‖ *
        |Real.sin (arg (airyZeta z))|)) := by gcongr
    _ = -airyV (N + 1) / ‖airyZeta z‖ ^ (N + 1) / |Real.sin (arg (airyZeta z))| := by
        rw [pow_succ]; field_simp

end Azurite.DLMF
