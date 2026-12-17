/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section13Paths
public import Azurite.Texts.DLMF.Chapter9.Section12Asym
public import Azurite.Texts.DLMF.Chapter9.Section12Int

@[expose] public section

/-!
# DLMF §9.13(ii): generalized Airy functions from integral representations

Reid's functions `A_k(z, p) = (2πi)⁻¹∫_{𝓛_k} t^{−p} exp(zt − t³/3) dt` (9.13.25), `B₀` (9.13.26) and
`B_k` (9.13.27). The paths of Figure 9.13.1 are realized concretely:

* `𝓛₁`: from `∞e^{−2πi/3}` along a ray to `−1`, then along a ray to `∞e^{2πi/3}`;
* `𝓛₂ = e^{2πi/3}𝓛₁` (vertex `e^{−πi/3}`, from `∞` to `∞e^{−2πi/3}`), `𝓛₃ = e^{−2πi/3}𝓛₁`
  (vertex `e^{πi/3}`, from `∞e^{2πi/3}` to `∞`); `𝓛₂` lies in the lower and `𝓛₃` in the upper
  half-plane, so none of them meets the cut `[0, ∞)` of `t^{−p}` (`0 ≤ ph t < 2π`, `cutPow`);
* `𝓛₀`: the unit circle, counterclockwise; `𝓘_k`: the rays from `0` in directions
  `1, e^{2πi/3}, e^{−2πi/3}` (Figure 9.13.2).

On `𝓛₁`, `|ph(−t)| < π/3` and `|t| ≥ 1` (`L1_geom`); with the decay `reidF_bound` this gives absolute
convergence (9.13.25), and the rotations `t ↦ e^{±2πi/3}t` give 9.13.33.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Directions -/

/-- `e^{2πi/3}`. -/
noncomputable def omegaP : ℂ := cexp (2 * π * I / 3)

/-- `e^{−2πi/3}`. -/
noncomputable def omegaM : ℂ := cexp (-(2 * π * I / 3))

theorem omegaP_eq : omegaP = zeta12 ^ 4 := cexp_eq_zeta12_pow.2.2.1

theorem omegaM_eq : omegaM = zeta12 ^ 8 := cexp_eq_zeta12_pow.2.2.2.1

theorem omegaP_cube : omegaP ^ 3 = 1 := by
  rw [omegaP_eq, ← pow_mul]; exact zeta12_pow_twelve

theorem omegaM_cube : omegaM ^ 3 = 1 := by
  rw [omegaM_eq, ← pow_mul, show 8 * 3 = 12 * 2 by norm_num, pow_mul, zeta12_pow_twelve, one_pow]

theorem norm_omegaP : ‖omegaP‖ = 1 := by rw [omegaP_eq]; exact norm_zeta12_pow 4

theorem norm_omegaM : ‖omegaM‖ = 1 := by rw [omegaM_eq]; exact norm_zeta12_pow 8

theorem omegaP_mul_omegaM : omegaP * omegaM = 1 := by
  rw [omegaP_eq, omegaM_eq, ← pow_add]; exact zeta12_pow_twelve

theorem omegaP_sq : omegaP ^ 2 = omegaM := by
  rw [omegaP_eq, omegaM_eq, ← pow_mul]

theorem omegaM_sq : omegaM ^ 2 = omegaP := by
  rw [omegaP_eq, omegaM_eq, ← pow_mul, show 8 * 2 = 12 + 4 by norm_num, pow_add,
    zeta12_pow_twelve, one_mul]

theorem omegaP_coord : omegaP = -1 / 2 + (Real.sqrt 3 : ℂ) / 2 * I := by
  rw [omegaP_eq, show zeta12 ^ 4 = (zeta12 ^ 2) ^ 2 by ring, zeta12_sq]
  linear_combination (I ^ 2 / 4) * sqrt_three_sq + (3 / 4 : ℂ) * I_sq

theorem omegaM_coord : omegaM = -1 / 2 - (Real.sqrt 3 : ℂ) / 2 * I := by
  rw [omegaM_eq, zeta12_eight_eq, zeta12_sq]; ring

theorem omegaP_eq_exp_real : omegaP = cexp (((2 * π / 3 : ℝ) : ℂ) * I) := by
  rw [omegaP]; push_cast; ring_nf

theorem omegaM_eq_exp_real : omegaM = cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) := by
  rw [omegaM]; push_cast; ring_nf

/-! ### Geometry of `𝓛₁` -/

/-- `|ph w| < π/3` (and `w` in the slit plane) when `ℜw > 0`, `|ℑw| < √3 ℜw`. -/
theorem abs_arg_lt_pi_div_three {w : ℂ} (hre : 0 < w.re) (him : |w.im| < Real.sqrt 3 * w.re) :
    w ∈ slitPlane ∧ |arg w| < π / 3 := by
  refine ⟨mem_slitPlane_iff.2 (Or.inl hre), ?_⟩
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [arg_of_re_nonneg hre.le]
  set x := w.im / ‖w‖
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hx2 : x ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, div_pow, h3, div_lt_div_iff₀ (by positivity) (by norm_num), hsq]
    have : w.im ^ 2 < 3 * w.re ^ 2 := by
      have h1 := sq_lt_sq' (neg_lt_of_abs_lt him) (lt_of_abs_lt him)
      nlinarith
    nlinarith
  have hx := abs_lt_of_sq_lt_sq hx2 (by positivity)
  have hx1 : |x| ≤ 1 := by
    rw [abs_div, abs_of_pos hn, div_le_one hn]; exact abs_im_le_norm w
  have hs : Real.arcsin (Real.sqrt 3 / 2) = π / 3 := by
    rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  have hs1 : Real.sqrt 3 / 2 ≤ 1 := by
    rw [div_le_one (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num
  rw [abs_lt]
  constructor
  · have := Real.arcsin_lt_arcsin (x := -(Real.sqrt 3 / 2)) (y := x) (by linarith)
      (by linarith [(abs_lt.1 hx).1]) (by linarith [(abs_le.1 hx1).2])
    rw [Real.arcsin_neg, hs] at this; linarith
  · have := Real.arcsin_lt_arcsin (x := x) (y := Real.sqrt 3 / 2) (by linarith [(abs_le.1 hx1).1])
      (abs_lt.1 hx).2 hs1
    rw [hs] at this; exact this

/-- On `𝓛₁` (`t = −1 + rω`, `ω = e^{±2πi/3}`, `r ≥ 0`): `−t` is in the slit plane with
`|ph(−t)| < π/3`, and `|t| ≥ 1`. -/
theorem L1_geom {ω : ℂ} (hω : ω = omegaP ∨ ω = omegaM) {r : ℝ} (hr : 0 ≤ r) :
    -(-1 + r * ω) ∈ slitPlane ∧ |arg (-(-1 + r * ω))| < π / 3 ∧ 1 ≤ ‖-1 + r * ω‖ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  have hre : (-(-1 + r * ω)).re = 1 + r / 2 := by
    rcases hω with rfl | rfl <;> simp [omegaP_coord, omegaM_coord] <;> ring
  have him : |(-(-1 + r * ω)).im| = Real.sqrt 3 / 2 * r := by
    have hq : |Real.sqrt 3 / 2| = Real.sqrt 3 / 2 := abs_of_pos (by positivity)
    rcases hω with rfl | rfl <;> simp [omegaP_coord, omegaM_coord, abs_mul, abs_of_nonneg hr] <;>
      rw [hq] <;> ring
  obtain ⟨h1, h2⟩ := abs_arg_lt_pi_div_three (w := -(-1 + r * ω)) (by rw [hre]; linarith)
    (by rw [him, hre]; nlinarith)
  refine ⟨h1, h2, ?_⟩
  have hn : ‖-1 + r * ω‖ ^ 2 = (1 + r / 2) ^ 2 + (Real.sqrt 3 / 2 * r) ^ 2 := by
    rw [← norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← him, hre, sq_abs]; ring
  have : 1 ≤ ‖-1 + r * ω‖ ^ 2 := by rw [hn]; nlinarith
  nlinarith [norm_nonneg (-1 + r * ω)]

/-! ### Rotations -/

/-- `t^{−p}` under a rotation `t ↦ e^{iθ}t` that keeps `ph(−t) + θ` in `(−π, π)`. -/
theorem cutPow_rot {t : ℂ} (h : -t ∈ slitPlane) {θ : ℝ} (h1 : -π < arg (-t) + θ)
    (h2 : arg (-t) + θ < π) (p : ℂ) :
    -(cexp (θ * I) * t) ∈ slitPlane ∧
      cutPow p (cexp (θ * I) * t) = cexp (-(p * θ * I)) * cutPow p t := by
  have h0 : -t ≠ 0 := slitPlane_ne_zero h
  have e : -(cexp (θ * I) * t) = -t * cexp (θ * I) := by ring
  have hmem : -(cexp (θ * I) * t) ∈ slitPlane := by
    rw [e, mem_slitPlane_iff_arg, airy_arg_rot h0 h1 h2.le]
    exact ⟨by linarith, mul_ne_zero h0 (Complex.exp_ne_zero _)⟩
  refine ⟨hmem, ?_⟩
  rw [cutPow_eq_of_cut hmem, cutPow_eq_of_cut h, e, cpow_rot h0 h1 h2.le]
  ring_nf

/-- A ray integral of `reidF` under a rotation by a cube root of unity. -/
theorem vray_reidF_rot {θ : ℝ} (hu : cexp (θ * I) ^ 3 = 1) {z p a ω : ℂ}
    (harg : ∀ r : ℝ, 0 < r → -(a + r * ω) ∈ slitPlane ∧ -π < arg (-(a + r * ω)) + θ ∧
      arg (-(a + r * ω)) + θ < π) :
    vray (reidF z p) (cexp (θ * I) * a) (cexp (θ * I) * ω) =
      cexp (θ * I) * cexp (-(p * θ * I)) * vray (reidF (z * cexp (θ * I)) p) a ω := by
  unfold vray
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  obtain ⟨h0, h1, h2⟩ := harg r hr
  have hc := (cutPow_rot h0 h1 h2 p).2
  simp only [reidF]
  rw [show cexp (θ * I) * a + r * (cexp (θ * I) * ω) = cexp (θ * I) * (a + r * ω) by ring, hc,
    show (cexp (θ * I) * (a + r * ω)) ^ 3 = cexp (θ * I) ^ 3 * (a + r * ω) ^ 3 by ring, hu]
  ring_nf

/-! ### The functions -/

/-- `A₁(z, p)` (9.13.25), along `𝓛₁`. -/
noncomputable def reidA1 (z p : ℂ) : ℂ :=
  (vray (reidF z p) (-1) omegaP - vray (reidF z p) (-1) omegaM) / (2 * π * I)

/-- `A₂(z, p)` (9.13.25), along `𝓛₂ = e^{2πi/3}𝓛₁`. -/
noncomputable def reidA2 (z p : ℂ) : ℂ :=
  (vray (reidF z p) (-omegaP) omegaM - vray (reidF z p) (-omegaP) 1) / (2 * π * I)

/-- `A₃(z, p)` (9.13.25), along `𝓛₃ = e^{−2πi/3}𝓛₁`. -/
noncomputable def reidA3 (z p : ℂ) : ℂ :=
  (vray (reidF z p) (-omegaM) 1 - vray (reidF z p) (-omegaM) omegaP) / (2 * π * I)

/-- `B₀(z, p)` (9.13.26), `p ∈ ℤ`, along the unit circle. -/
noncomputable def reidB0 (z : ℂ) (p : ℤ) : ℂ := (2 * π * I)⁻¹ * ∮ t in C(0, 1), reidF z p t

/-- `B₁(z, p)` (9.13.27), along `𝓘₁ = [0, ∞)`. -/
noncomputable def reidB1 (z : ℂ) (p : ℤ) : ℂ := vray (reidF z p) 0 1

/-- `B₂(z, p)` (9.13.27), along `𝓘₂ = [0, ∞e^{2πi/3})`. -/
noncomputable def reidB2 (z : ℂ) (p : ℤ) : ℂ := vray (reidF z p) 0 omegaP

/-- `B₃(z, p)` (9.13.27), along `𝓘₃ = [0, ∞e^{−2πi/3})`. -/
noncomputable def reidB3 (z : ℂ) (p : ℤ) : ℂ := vray (reidF z p) 0 omegaM

/-! ### Convergence (9.13.25–9.13.27) -/

theorem integrableOn_reidRay {z p a ω : ℂ} (hω : ω ^ 3 = 1) (hω1 : ‖ω‖ = 1)
    (hcont : ContinuousOn (fun r : ℝ => reidF z p (a + r * ω)) (Ioi 0))
    (hbig : ∀ r : ℝ, 0 < r → 1 ≤ ‖a + r * ω‖ ∨ p.re ≤ 0) :
    IntegrableOn (fun r : ℝ => ω * reidF z p (a + r * ω)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := reidF_bound p ⌈|p.re|⌉₊ (Nat.le_ceil _) (norm_nonneg z) (norm_nonneg a)
  exact integrableOn_vray hω1 hcont fun r hr =>
    hC z a ω r le_rfl le_rfl hω hω1 hr.le (hbig r hr)

theorem continuousOn_L1 (z p : ℂ) {ω : ℂ} (hω : ω = omegaP ∨ ω = omegaM) :
    ContinuousOn (fun r : ℝ => reidF z p (-1 + r * ω)) (Ici 0) :=
  (continuousOn_reidF z p).comp (by fun_prop) fun _ hr => (L1_geom hω hr).1

theorem integrableOn_L1 (z p : ℂ) {ω : ℂ} (hω : ω = omegaP ∨ ω = omegaM) :
    IntegrableOn (fun r : ℝ => ω * reidF z p (-1 + r * ω)) (Ioi 0) := by
  have h3 : ω ^ 3 = 1 := by rcases hω with rfl | rfl; exacts [omegaP_cube, omegaM_cube]
  have h1 : ‖ω‖ = 1 := by rcases hω with rfl | rfl; exacts [norm_omegaP, norm_omegaM]
  exact integrableOn_reidRay h3 h1 ((continuousOn_L1 z p hω).mono Ioi_subset_Ici_self)
    fun r hr => Or.inl (L1_geom hω hr.le).2.2

theorem expP_cube : cexp (((2 * π / 3 : ℝ) : ℂ) * I) ^ 3 = 1 := by
  rw [← omegaP_eq_exp_real]; exact omegaP_cube

theorem expM_cube : cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) ^ 3 = 1 := by
  rw [← omegaM_eq_exp_real]; exact omegaM_cube

/-- The rotation hypotheses of `vray_reidF_rot` on the rays of `𝓛₁`, for `θ = ±2π/3`. -/
theorem L1_rot_arg {ω : ℂ} (hω : ω = omegaP ∨ ω = omegaM) {θ : ℝ}
    (hθ : θ = 2 * π / 3 ∨ θ = -(2 * π / 3)) (r : ℝ) (hr : 0 ≤ r) :
    -(-1 + r * ω) ∈ slitPlane ∧ -π < arg (-(-1 + r * ω)) + θ ∧ arg (-(-1 + r * ω)) + θ < π := by
  obtain ⟨h0, h1, -⟩ := L1_geom hω hr
  have := abs_lt.1 h1
  refine ⟨h0, ?_, ?_⟩ <;> rcases hθ with rfl | rfl <;> linarith [Real.pi_pos]

/-- The points of `𝓛₂`, `𝓛₃` lie in the cut plane and have modulus `≥ 1`. -/
theorem L23_geom {ω : ℂ} (hω : ω = omegaP ∨ ω = omegaM) {θ : ℝ}
    (hθ : θ = 2 * π / 3 ∨ θ = -(2 * π / 3)) {r : ℝ} (hr : 0 ≤ r) :
    -(cexp (θ * I) * (-1 + r * ω)) ∈ slitPlane ∧ 1 ≤ ‖cexp (θ * I) * (-1 + r * ω)‖ := by
  obtain ⟨h0, h1, h2⟩ := L1_rot_arg hω hθ r hr
  refine ⟨(cutPow_rot h0 h1 h2 0).1, ?_⟩
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact (L1_geom hω hr).2.2

/-- **DLMF 9.13.25**: the integrals defining `A₁`, `A₂`, `A₃` converge absolutely, for all `z`, `p`
(the six rays of `𝓛₁`, `𝓛₂`, `𝓛₃`). -/
theorem dlmf_9_13_25 (z p : ℂ) :
    IntegrableOn (fun r : ℝ => omegaP * reidF z p (-1 + r * omegaP)) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ => omegaM * reidF z p (-1 + r * omegaM)) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ => omegaM * reidF z p (-omegaP + r * omegaM)) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ => 1 * reidF z p (-omegaP + r * 1)) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ => 1 * reidF z p (-omegaM + r * 1)) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ => omegaP * reidF z p (-omegaM + r * omegaP)) (Ioi 0) := by
  have rot : ∀ {ω : ℂ}, (ω = omegaP ∨ ω = omegaM) → ∀ {θ : ℝ},
      (θ = 2 * π / 3 ∨ θ = -(2 * π / 3)) →
      IntegrableOn (fun r : ℝ => (cexp (θ * I) * ω) * reidF z p (cexp (θ * I) * -1 +
        r * (cexp (θ * I) * ω))) (Ioi 0) := by
    intro ω hω θ hθ
    have h3 : (cexp (θ * I) * ω) ^ 3 = 1 := by
      rw [mul_pow]
      rcases hω with rfl | rfl <;> rcases hθ with rfl | rfl <;>
        simp only [expP_cube, expM_cube, omegaP_cube, omegaM_cube, one_mul]
    have h1 : ‖cexp (θ * I) * ω‖ = 1 := by
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
      rcases hω with rfl | rfl; exacts [norm_omegaP, norm_omegaM]
    have e : ∀ r : ℝ, cexp (θ * I) * -1 + r * (cexp (θ * I) * ω) =
        cexp (θ * I) * (-1 + r * ω) := fun r => by ring
    refine integrableOn_reidRay h3 h1 ?_ fun r hr => Or.inl (by rw [e]; exact (L23_geom hω hθ hr.le).2)
    simp_rw [e]
    exact (continuousOn_reidF z p).comp (by fun_prop) fun r hr => (L23_geom hω hθ hr.le).1
  have eP := omegaP_eq_exp_real
  have eM := omegaM_eq_exp_real
  have a1 : -omegaP = cexp (((2 * π / 3 : ℝ) : ℂ) * I) * -1 := by rw [← eP]; ring
  have a2 : omegaM = cexp (((2 * π / 3 : ℝ) : ℂ) * I) * omegaP := by rw [← eP, ← sq, omegaP_sq]
  have a3 : (1 : ℂ) = cexp (((2 * π / 3 : ℝ) : ℂ) * I) * omegaM := by rw [← eP, omegaP_mul_omegaM]
  have b1 : -omegaM = cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * -1 := by rw [← eM]; ring
  have b2 : (1 : ℂ) = cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * omegaP := by
    rw [← eM, mul_comm, omegaP_mul_omegaM]
  have b3 : omegaP = cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * omegaM := by rw [← eM, ← sq, omegaM_sq]
  refine ⟨integrableOn_L1 z p (Or.inl rfl), integrableOn_L1 z p (Or.inr rfl), ?_, ?_, ?_, ?_⟩
  · have := rot (Or.inl rfl) (Or.inl rfl); rwa [← a1, ← a2] at this
  · have := rot (Or.inr rfl) (Or.inl rfl); rwa [← a1, ← a3] at this
  · have := rot (Or.inl rfl) (Or.inr rfl); rwa [← b1, ← b2] at this
  · have := rot (Or.inr rfl) (Or.inr rfl); rwa [← b1, ← b3] at this

/-- **DLMF 9.13.33**: `A₂(z, p) = e^{−2(p−1)πi/3}A₁(ze^{2πi/3}, p)`,
`A₃(z, p) = e^{2(p−1)πi/3}A₁(ze^{−2πi/3}, p)`. -/
theorem dlmf_9_13_33 (z p : ℂ) :
    reidA2 z p = cexp (-(2 * (p - 1) * π * I / 3)) * reidA1 (z * cexp (2 * π * I / 3)) p ∧
      reidA3 z p = cexp (2 * (p - 1) * π * I / 3) * reidA1 (z * cexp (-(2 * π * I / 3))) p := by
  have eP := omegaP_eq_exp_real
  have eM := omegaM_eq_exp_real
  have hP : ∀ {ω : ℂ}, (ω = omegaP ∨ ω = omegaM) →
      vray (reidF z p) (cexp (((2 * π / 3 : ℝ) : ℂ) * I) * -1)
        (cexp (((2 * π / 3 : ℝ) : ℂ) * I) * ω) =
      cexp (((2 * π / 3 : ℝ) : ℂ) * I) * cexp (-(p * ((2 * π / 3 : ℝ) : ℂ) * I)) *
        vray (reidF (z * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) p) (-1) ω := fun hω =>
    vray_reidF_rot expP_cube fun r hr => L1_rot_arg hω (Or.inl rfl) r hr.le
  have hM : ∀ {ω : ℂ}, (ω = omegaP ∨ ω = omegaM) →
      vray (reidF z p) (cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * -1)
        (cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * ω) =
      cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * cexp (-(p * ((-(2 * π / 3) : ℝ) : ℂ) * I)) *
        vray (reidF (z * cexp (((-(2 * π / 3) : ℝ) : ℂ) * I)) p) (-1) ω := fun hω =>
    vray_reidF_rot expM_cube fun r hr => L1_rot_arg hω (Or.inr rfl) r hr.le
  have a1 : -omegaP = cexp (((2 * π / 3 : ℝ) : ℂ) * I) * -1 := by rw [← eP]; ring
  have a2 : omegaM = cexp (((2 * π / 3 : ℝ) : ℂ) * I) * omegaP := by rw [← eP, ← sq, omegaP_sq]
  have a3 : (1 : ℂ) = cexp (((2 * π / 3 : ℝ) : ℂ) * I) * omegaM := by rw [← eP, omegaP_mul_omegaM]
  have b1 : -omegaM = cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * -1 := by rw [← eM]; ring
  have b2 : (1 : ℂ) = cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * omegaP := by
    rw [← eM, mul_comm, omegaP_mul_omegaM]
  have b3 : omegaP = cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) * omegaM := by rw [← eM, ← sq, omegaM_sq]
  have hcP : cexp (2 * π * I / 3) * cexp (-(p * ((2 * π / 3 : ℝ) : ℂ) * I)) =
      cexp (-(2 * (p - 1) * π * I / 3)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcM : cexp (-(2 * π * I / 3)) * cexp (-(p * ((-(2 * π / 3) : ℝ) : ℂ) * I)) =
      cexp (2 * (p - 1) * π * I / 3) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have r1 := hP (Or.inl rfl)
  rw [← a1, ← a2] at r1
  have r2 := hP (Or.inr rfl)
  rw [← a1, ← a3] at r2
  have r3 := hM (Or.inl rfl)
  rw [← b1, ← b2] at r3
  have r4 := hM (Or.inr rfl)
  rw [← b1, ← b3] at r4
  rw [← eP] at r1 r2
  rw [← eM] at r3 r4
  constructor
  · rw [reidA2, reidA1, r1, r2, ← hcP]
    simp only [omegaP]
    ring
  · rw [reidA3, reidA1, r3, r4, ← hcM]
    simp only [omegaM]
    ring

/-- **DLMF 9.13.26**: for `p ∈ ℤ` the integrand of `B₀` is continuous on the unit circle. -/
theorem dlmf_9_13_26 (z : ℂ) (p : ℤ) : CircleIntegrable (reidF z p) 0 1 :=
  ContinuousOn.circleIntegrable zero_le_one fun t ht =>
    (differentiableAt_reidF_intCast (by
      rintro rfl; simp at ht) z p).continuousAt.continuousWithinAt

theorem continuousOn_B (z : ℂ) (p : ℤ) (ω : ℂ) (hω : ω ≠ 0) :
    ContinuousOn (fun r : ℝ => reidF z p (0 + r * ω)) (Ioi 0) := fun r hr =>
  ((differentiableAt_reidF_intCast (by
    simp only [zero_add]; exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hr)) hω) z p).continuousAt.comp
    (by fun_prop : Continuous fun r : ℝ => 0 + (r : ℂ) * ω).continuousAt).continuousWithinAt

/-- **DLMF 9.13.27**: for `p = 0, −1, −2, …` the integrals defining `B₁`, `B₂`, `B₃` converge
absolutely. -/
theorem dlmf_9_13_27 (z : ℂ) {p : ℤ} (hp : p ≤ 0) {ω : ℂ}
    (hω : ω = 1 ∨ ω = omegaP ∨ ω = omegaM) :
    IntegrableOn (fun r : ℝ => ω * reidF z p (0 + r * ω)) (Ioi 0) := by
  have h3 : ω ^ 3 = 1 := by rcases hω with rfl | rfl | rfl; exacts [one_pow 3, omegaP_cube, omegaM_cube]
  have h1 : ‖ω‖ = 1 := by
    rcases hω with rfl | rfl | rfl; exacts [norm_one, norm_omegaP, norm_omegaM]
  exact integrableOn_reidRay h3 h1 (continuousOn_B z p ω (norm_ne_zero_iff.1 (by rw [h1]; norm_num)))
    fun _ _ => Or.inr (by simp; exact_mod_cast hp)

/-- **DLMF 9.13.27, `p ≥ 1`**: the integral along a ray from `0` diverges (`t^{−p}` is not integrable
at `0`), so 9.13.27 defines `B_k` only for `p = 0, −1, −2, …`. -/
theorem dlmf_9_13_27_not_integrable (z : ℂ) {p : ℤ} (hp : 1 ≤ p) {ω : ℂ} (hω1 : ‖ω‖ = 1) :
    ¬ IntegrableOn (fun r : ℝ => ω * reidF z p (0 + r * ω)) (Ioi 0) := by
  intro h
  set K := Real.exp (‖z‖ + 1 / 3)
  have hrp : IntegrableOn (fun r : ℝ => r ^ (-p : ℝ)) (Ioo 0 1) := by
    refine ((h.mono_set Ioo_subset_Ioi_self).norm.const_mul K).mono'
      ((continuousOn_id.rpow_const fun r (hr : r ∈ Ioo (0 : ℝ) 1) => Or.inl (ne_of_gt hr.1)).aestronglyMeasurable
        measurableSet_Ioo) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall
          fun r hr => ?_))
    have hr0 : (r : ℂ) * ω ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hr.1)) (norm_ne_zero_iff.1 (by rw [hω1]; norm_num))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _), zero_add, norm_mul, hω1, one_mul, reidF,
      cutPow_intCast hr0, norm_mul, norm_zpow, norm_mul, hω1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, ← Real.rpow_intCast, Int.cast_neg, norm_exp]
    have hw : ‖z * (r * ω) - (r * ω) ^ 3 / 3‖ ≤ ‖z‖ + 1 / 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        norm_div, norm_pow, norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have : r ^ 3 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      norm_num
      nlinarith [norm_nonneg z, hr.2]
    set w := z * (r * ω) - (r * ω) ^ 3 / 3
    have hw1 := abs_re_le_norm w
    have hw2 := neg_abs_le w.re
    have he : 1 ≤ K * Real.exp w.re := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hpos : 0 ≤ r ^ (-(p : ℝ)) := Real.rpow_nonneg hr.1.le _
    nlinarith [mul_le_mul_of_nonneg_left he hpos]
  have h1 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-p : ℝ)) one_pos).1 hrp
  have h2 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-! ### The entire case `p = 0, −1, −2, …` -/

/-- `t^{−p} exp(zt − t³/3)` with the integer power (entire for `p ≤ 0`). -/
noncomputable def reidEnt (z : ℂ) (p : ℤ) (t : ℂ) : ℂ := t ^ (-p) * cexp (z * t - t ^ 3 / 3)

theorem reidF_eq_reidEnt {t : ℂ} (ht : t ≠ 0) (z : ℂ) (p : ℤ) : reidF z p t = reidEnt z p t := by
  rw [reidF, cutPow_intCast ht, reidEnt]

theorem differentiable_reidEnt (z : ℂ) {p : ℤ} (hp : p ≤ 0) : Differentiable ℂ (reidEnt z p) := by
  intro t
  have h1 : DifferentiableAt ℂ (fun t : ℂ => t ^ (-p)) t :=
    (differentiableAt_zpow (m := -p)).2 (Or.inr (by omega))
  have h2 : DifferentiableAt ℂ (fun t : ℂ => cexp (z * t - t ^ 3 / 3)) t := by fun_prop
  exact h1.mul h2

theorem reidF_at_zero (z p : ℂ) : reidF z p 0 = 1 := by
  simp [reidF, cutPow, argTwoPi]

theorem norm_reidEnt_le (z : ℂ) {p : ℤ} (hp : p ≤ 0) (t : ℂ) : ‖reidEnt z p t‖ ≤ ‖reidF z p t‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [reidF_at_zero, reidEnt, norm_one]
    rcases (show -p = 0 ∨ 0 < -p by omega) with h | h
    · simp [h]
    · simp [zero_zpow _ h.ne']
  · rw [reidF_eq_reidEnt ht]

/-- `|t^{−p} e^{zt − t³/3}| ≤ Ce^{−R}` on `t = c + Rω` (`ω³ = 1`), `|c| ≤ K`, for `p ≤ 0`. -/
theorem reidEnt_bound (z : ℂ) {p : ℤ} (hp : p ≤ 0) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C, ∀ (c ω : ℂ) (R : ℝ), ‖c‖ ≤ K → ω ^ 3 = 1 → ‖ω‖ = 1 → 0 ≤ R →
      ‖reidEnt z p (c + R * ω)‖ ≤ C * Real.exp (-R) := by
  obtain ⟨C, hC⟩ := reidF_bound (p : ℂ) ⌈|((p : ℂ)).re|⌉₊ (Nat.le_ceil _) (norm_nonneg z) hK
  exact ⟨C, fun c ω R hc hω hω1 hR => (norm_reidEnt_le z hp _).trans
    (hC z c ω R le_rfl hc hω hω1 hR (Or.inr (by simp; exact_mod_cast hp)))⟩

/-- Rays with the same direction for an entire integrand: `∫_{ray a} g − ∫_{ray b} g = G(b) − G(a)`. -/
theorem vray_sub_vray_entire {g G : ℂ → ℂ} (hG : ∀ t, HasDerivAt G (g t) t)
    (hgc : Continuous g) {ω : ℂ} (hω1 : ‖ω‖ = 1) {a b : ℂ} {C : ℝ}
    (hb : ∀ c : ℂ, ‖c‖ ≤ max ‖a‖ ‖b‖ → ∀ R : ℝ, 0 ≤ R → ‖g (c + R * ω)‖ ≤ C * Real.exp (-R)) :
    vray g a ω - vray g b ω = G b - G a := by
  have hint : ∀ c : ℂ, ‖c‖ ≤ max ‖a‖ ‖b‖ → IntegrableOn (fun r : ℝ => ω * g (c + r * ω)) (Ioi 0) :=
    fun c hc => integrableOn_vray hω1 (hgc.comp (by fun_prop)).continuousOn
      fun r hr => hb c hc r hr.le
  have ta := tendsto_vray (fun r _ => hG (a + r * ω)) (hgc.comp (by fun_prop)).continuousOn
    (hint a (le_max_left _ _))
  have tb := tendsto_vray (fun r _ => hG (b + r * ω)) (hgc.comp (by fun_prop)).continuousOn
    (hint b (le_max_right _ _))
  refine vray_sub_vray ta tb (tendsto_sub_of_seg (U := univ) (fun t _ => hG t) hgc.continuousOn
    (R₀ := 0) (C := C) (fun _ _ _ _ => mem_univ _) fun R hR s hs => ?_)
  have hc : ‖a + s * (b - a)‖ ≤ max ‖a‖ ‖b‖ := by
    have e : a + s * (b - a) = ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
    nlinarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖, hs.1, hs.2]
  have := hb _ hc R hR
  rwa [show a + s * (b - a) + R * ω = a + R * ω + s * (b - a) by ring] at this

theorem vray_reidF_eq_reidEnt {z : ℂ} {p : ℤ} {a ω : ℂ} (h : ∀ r : ℝ, 0 < r → a + r * ω ≠ 0) :
    vray (reidF z p) a ω = vray (reidEnt z p) a ω :=
  setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [reidF_eq_reidEnt (h r hr)]

/-- `−ω′ + rω = ω′(−1 + r ω/ω′)`: the rays of `𝓛₂`, `𝓛₃` avoid `0`. -/
theorem L_ne_zero {a ω : ℂ} (h : (a = -1 ∧ (ω = omegaP ∨ ω = omegaM)) ∨
    (a = -omegaP ∧ (ω = omegaM ∨ ω = 1)) ∨ (a = -omegaM ∧ (ω = 1 ∨ ω = omegaP))) (r : ℝ)
    (hr : 0 ≤ r) : a + r * ω ≠ 0 := by
  have hL : ∀ {ω' : ℂ}, (ω' = omegaP ∨ ω' = omegaM) → -1 + r * ω' ≠ 0 := fun hω' h0 => by
    have := (L1_geom hω' hr).2.2; rw [h0, norm_zero] at this; linarith
  have hP0 : omegaP ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_omegaP]; norm_num)
  have hM0 : omegaM ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_omegaM]; norm_num)
  have pm := omegaP_mul_omegaM
  have psq := omegaP_sq
  have msq := omegaM_sq
  rcases h with ⟨rfl, hω⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hL hω
  · rw [show -omegaP + r * omegaM = omegaP * (-1 + r * omegaP) by linear_combination (-(r : ℂ)) * psq]
    exact mul_ne_zero hP0 (hL (Or.inl rfl))
  · rw [show -omegaP + r * 1 = omegaP * (-1 + r * omegaM) by linear_combination (-(r : ℂ)) * pm]
    exact mul_ne_zero hP0 (hL (Or.inr rfl))
  · rw [show -omegaM + r * 1 = omegaM * (-1 + r * omegaP) by linear_combination (-(r : ℂ)) * pm]
    exact mul_ne_zero hM0 (hL (Or.inl rfl))
  · rw [show -omegaM + r * omegaP = omegaM * (-1 + r * omegaM) by linear_combination (-(r : ℂ)) * msq]
    exact mul_ne_zero hM0 (hL (Or.inr rfl))

theorem ray0_ne_zero {ω : ℂ} (hω : ‖ω‖ = 1) (r : ℝ) (hr : 0 < r) : 0 + r * ω ≠ 0 := by
  rw [zero_add]
  exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (norm_ne_zero_iff.1 (by rw [hω]; norm_num))

/-- `B_j − B_k` for rays from `0` against the rays of `𝓛` from vertex `a`, entire case. -/
theorem reid_shift (z : ℂ) {p : ℤ} (hp : p ≤ 0) {a ω : ℂ} (hω3 : ω ^ 3 = 1) (hω1 : ‖ω‖ = 1)
    (ha : ‖a‖ = 1) (hray : ∀ r : ℝ, 0 < r → a + r * ω ≠ 0) :
    ∃ G : ℂ → ℂ, vray (reidF z p) 0 ω - vray (reidF z p) a ω = G a - G 0 ∧
      ∀ ω' : ℂ, ω' ^ 3 = 1 → ‖ω'‖ = 1 → (∀ r : ℝ, 0 < r → a + r * ω' ≠ 0) →
        vray (reidF z p) 0 ω' - vray (reidF z p) a ω' = G a - G 0 := by
  obtain ⟨G, -, hG⟩ := exists_primitive_of_simplyConnected isOpen_univ isConnected_univ
    isSimplyConnectedDLMF_univ (differentiable_reidEnt z hp).differentiableOn (mem_univ (0 : ℂ))
  obtain ⟨C, hC⟩ := reidEnt_bound z hp (K := 1) zero_le_one
  have key : ∀ ω' : ℂ, ω' ^ 3 = 1 → ‖ω'‖ = 1 → (∀ r : ℝ, 0 < r → a + r * ω' ≠ 0) →
      vray (reidF z p) 0 ω' - vray (reidF z p) a ω' = G a - G 0 := by
    intro ω' h3 h1 hr
    rw [vray_reidF_eq_reidEnt (fun r hr' => ray0_ne_zero h1 r hr'), vray_reidF_eq_reidEnt hr]
    exact vray_sub_vray_entire (fun t => hG t (mem_univ t)) (differentiable_reidEnt z hp).continuous h1
      fun c hc R hR => hC c ω' R (by rw [norm_zero, ha] at hc; simpa using hc) h3 h1 hR
  exact ⟨G, key ω hω3 hω1 hray, key⟩

theorem norm_neg_omegaP : ‖-omegaP‖ = 1 := by rw [norm_neg, norm_omegaP]

theorem norm_neg_omegaM : ‖-omegaM‖ = 1 := by rw [norm_neg, norm_omegaM]

/-- **DLMF 9.13.35–9.13.37** (`p = 0, −1, −2, …`): `B₂ − B₃ = 2πiA₁`, `B₃ − B₁ = 2πiA₂`,
`B₁ − B₂ = 2πiA₃`. -/
theorem dlmf_9_13_35_37 (z : ℂ) {p : ℤ} (hp : p ≤ 0) :
    reidB2 z p - reidB3 z p = 2 * π * I * reidA1 z p ∧
      reidB3 z p - reidB1 z p = 2 * π * I * reidA2 z p ∧
      reidB1 z p - reidB2 z p = 2 * π * I * reidA3 z p := by
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hne := fun {a ω : ℂ} h => fun r (hr : (0 : ℝ) < r) => L_ne_zero (a := a) (ω := ω) h r hr.le
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨G, h1, h2⟩ := reid_shift z hp omegaP_cube norm_omegaP (by simp)
      (hne (Or.inl ⟨rfl, Or.inl rfl⟩))
    have h3 := h2 omegaM omegaM_cube norm_omegaM (hne (Or.inl ⟨rfl, Or.inr rfl⟩))
    rw [reidB2, reidB3, reidA1, mul_div_cancel₀ _ h2pi]
    linear_combination h1 - h3
  · obtain ⟨G, h1, h2⟩ := reid_shift z hp omegaM_cube norm_omegaM norm_neg_omegaP
      (hne (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
    have h3 := h2 1 (one_pow 3) norm_one (hne (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
    rw [reidB3, reidB1, reidA2, mul_div_cancel₀ _ h2pi]
    linear_combination h1 - h3
  · obtain ⟨G, h1, h2⟩ := reid_shift z hp (one_pow 3) norm_one norm_neg_omegaM
      (hne (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
    have h3 := h2 omegaP omegaP_cube norm_omegaP (hne (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
    rw [reidB1, reidB2, reidA3, mul_div_cancel₀ _ h2pi]
    linear_combination h1 - h3

/-- `R_{e^{πi/3}} = −B₃(·, 0)` and `R_{e^{−πi/3}} = −B₂(·, 0)` (the ray integrals of §9.5). -/
theorem airyRay_eq_neg_reidB (z : ℂ) :
    airyRay (cexp (π * I / 3)) z = -reidB3 z 0 ∧ airyRay (cexp (-(π * I / 3))) z = -reidB2 z 0 := by
  have hM : cexp (π * I / 3) = -omegaM := by
    rw [airyOmega_eq.1, omegaM_eq, zeta12_eight_eq]; ring
  have hP : cexp (-(π * I / 3)) = -omegaP := by
    rw [airyOmega_eq.2, omegaP_eq, zeta12_ten_eq]
  have key : ∀ ω : ℂ, ω ^ 3 = 1 → airyRay (-ω) z = -vray (reidF z ((0 : ℤ) : ℂ)) 0 ω := by
    intro ω h3
    rw [airyRay, airyMoment, vray, ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [airyMomentF, pow_zero, one_mul, Int.cast_zero, reidF_zero, zero_add]
    rw [show ((r : ℂ) * ω) ^ 3 = (r : ℂ) ^ 3 * ω ^ 3 by ring, h3]
    ring_nf
  exact ⟨by rw [hM, key _ omegaM_cube, reidB3], by rw [hP, key _ omegaP_cube, reidB2]⟩

/-- **DLMF 9.13.28**: `A₁(z, 0) = Ai(z)`. -/
theorem dlmf_9_13_28 (z : ℂ) : reidA1 z 0 = airyAi z := by
  have h := (dlmf_9_13_35_37 z (p := 0) le_rfl).1
  obtain ⟨h3, h2⟩ := airyRay_eq_neg_reidB z
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [dlmf_9_5_4, h3, h2]
  rw [show ((0 : ℤ) : ℂ) = 0 by simp] at h
  field_simp
  linear_combination -h

/-- **DLMF 9.13.29**: `A₂(z, 0) = e^{2πi/3}Ai(ze^{2πi/3})`, `A₃(z, 0) = e^{−2πi/3}Ai(ze^{−2πi/3})`. -/
theorem dlmf_9_13_29 (z : ℂ) :
    reidA2 z 0 = cexp (2 * π * I / 3) * airyAi (z * cexp (2 * π * I / 3)) ∧
      reidA3 z 0 = cexp (-(2 * π * I / 3)) * airyAi (z * cexp (-(2 * π * I / 3))) := by
  obtain ⟨h2, h3⟩ := dlmf_9_13_33 z 0
  rw [h2, h3, dlmf_9_13_28, dlmf_9_13_28]
  constructor <;> congr 2 <;> ring

/-- **DLMF 9.13.30**: `B₀(z, 0) = 0`, `B₁(z, 0) = π Hi(z)`. -/
theorem dlmf_9_13_30 (z : ℂ) : reidB0 z 0 = 0 ∧ reidB1 z 0 = π * scorerHi z := by
  constructor
  · have hf : (fun t => reidF z ((0 : ℤ) : ℂ) t) = fun t => cexp (z * t - t ^ 3 / 3) := by
      funext t; rw [Int.cast_zero, reidF_zero]
    rw [reidB0, hf, circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      countable_empty (by fun_prop) (fun t _ => by fun_prop), mul_zero]
  · rw [reidB1, vray, dlmf_9_12_20, ← mul_assoc, show (π : ℂ) * (1 / π) = 1 by
      field_simp [Real.pi_ne_zero], one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Int.cast_zero, reidF_zero, zero_add, mul_one, one_mul]
    ring_nf

end Azurite.DLMF
