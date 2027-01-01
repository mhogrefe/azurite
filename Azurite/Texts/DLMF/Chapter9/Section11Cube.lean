/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Rep
public import Azurite.Texts.DLMF.Chapter9.Section10AsymPos

@[expose] public section

/-!
# DLMF 9.11.16 and 9.11.17

`∫_{−∞}^∞ Ai³ = Γ²(1/3)/(4π²)`, `∫_{−∞}^∞ Ai²Bi = Γ²(1/3)/(4√3π²)` (improper at `−∞`).

Method. Let `L(p) = ∫_ℝ e^{px}Ai² = e^{p³/12}(π/p)^{1/2}/(2π)` (`laplace_airyAi_sq`) and
`h_ε(u) = e^{u³/3} L(ε − u)`. With `c = ε/2`, `Ai = ℜK_c/π` and
`Bi = (∫_{−∞}^c e^{s³/3−xs}ds + ℑK_c)/π`
(`Section11Rep`), Fubini gives
`∫_ℝ e^{εx}Ai²(x) K_c(x) dx = ∫_0^∞ h_ε(c − iτ) dτ` and
`∫_ℝ e^{εx}Ai²(x) ∫_{−∞}^c e^{s³/3−xs} ds dx = ∫_{−∞}^c h_ε(s) ds`. The vertical half-line is moved
to
the ray `c + re^{−πi/3}` (`deform_lower`; `h_ε` is holomorphic on `ℜu + ℑu < ε`), and `ε → 0⁺` by
dominated convergence: `h_0(re^{−πi/3}) = e^{−r³/4}(π/r)^{1/2}e^{−πi/3}/(2π)`,
`h_0(−t) = e^{−t³/4}(π/t)^{1/2}/(2π)`. The Abelian bridge (`tendsto_integral_symm_of_abel`) and the
convergence of the improper integrals (`exists_tendsto_integral_neg_triple`) finish the proof;
`∫_0^∞ e^{−r³/4}r^{−1/2}dr = 4^{1/6}Γ(1/6)/3` and Legendre's duplication formula give the constants.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `L(p) = e^{p³/12}(π/p)^{1/2}/(2π)`. -/
noncomputable def airyL2 (p : ℂ) : ℂ := cexp (p ^ 3 / 12) * (π / p) ^ (1 / 2 : ℂ) / (2 * π)

/-- `h_ε(u) = e^{u³/3} L(ε − u)`. -/
noncomputable def airyH (ε : ℝ) (u : ℂ) : ℂ := cexp (u ^ 3 / 3) * airyL2 (ε - u)

theorem norm_airyL2 {p : ℂ} (hp : p ≠ 0) :
    ‖airyL2 p‖ = Real.exp ((p ^ 3).re / 12) * (π / ‖p‖) ^ (1 / 2 : ℝ) / (2 * π) := by
  have hπ : (π : ℂ) / p ≠ 0 := div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hp
  rw [airyL2, norm_div, norm_mul, Complex.norm_exp, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
    push_cast; ring, norm_cpow_real hπ, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by simp]
  congr 3
  simp

theorem norm_airyH {ε : ℝ} {u : ℂ} (hu : (ε : ℂ) - u ≠ 0) :
    ‖airyH ε u‖ = Real.exp ((u ^ 3).re / 3 + ((ε - u) ^ 3).re / 12) *
      (π / ‖(ε : ℂ) - u‖) ^ (1 / 2 : ℝ) / (2 * π) := by
  rw [airyH, norm_mul, norm_airyL2 hu, Complex.norm_exp, div_re,
    show ((3 : ℂ)).re = 3 by norm_num, show ((3 : ℂ)).im = 0 by norm_num]
  simp only [mul_zero, Complex.normSq_ofNat]
  norm_num
  rw [Real.exp_add]
  ring_nf

theorem laplace_airyAi_sq' {p : ℂ} (hp : 0 < p.re) :
    ∫ t : ℝ, cexp (p * t) * (Airy.Ai t : ℂ) ^ 2 = airyL2 p := laplace_airyAi_sq hp

/-- For real `p > 0`, `∫_ℝ ‖e^{px}Ai²‖ = ‖L(p)‖`. -/
theorem integral_norm_laplace_airyAi_sq {p : ℝ} (hp : 0 < p) :
    ∫ t : ℝ, ‖cexp (p * t) * (Airy.Ai t : ℂ) ^ 2‖ = ‖airyL2 p‖ := by
  rw [← laplace_airyAi_sq' (by simpa using hp)]
  have e : ∀ t : ℝ, cexp (p * t) * (Airy.Ai t : ℂ) ^ 2 =
      ((Real.exp (p * t) * Airy.Ai t ^ 2 : ℝ) : ℂ) := fun t => by push_cast; ring
  simp_rw [e, norm_real, Real.norm_eq_abs]
  rw [integral_complex_ofReal, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun t => by positivity)]
  exact integral_congr_ae (Eventually.of_forall fun t => abs_of_nonneg (by positivity))

/-! ### Fubini -/

theorem cexp_mul_airyExpF (ε x : ℝ) (u : ℂ) :
    cexp (ε * x) * airyExpF x u = cexp (u ^ 3 / 3) * cexp ((ε - u) * x) := by
  rw [airyExpF, ← Complex.exp_add, ← Complex.exp_add]; ring_nf

/-- `∫_ℝ e^{εx}Ai²(x)K_c(x) dx = ∫_0^∞ h_ε(c − iτ) dτ`. -/
theorem fubini_vert {ε c : ℝ} (hc : 0 < c) (hcε : c < ε) :
    Integrable (fun x : ℝ => cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * airyVert c x) ∧
    ∫ x : ℝ, cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * airyVert c x =
      ∫ τ in Ioi (0 : ℝ), airyH ε (c - τ * I) := by
  set G : ℝ → ℝ → ℂ := fun x τ => cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * airyExpF x (c - τ * I)
  have hG : ∀ x τ : ℝ, G x τ = cexp ((c - τ * I) ^ 3 / 3) *
      (cexp ((ε - (c - τ * I)) * x) * (Airy.Ai x : ℂ) ^ 2) := by
    intro x τ
    simp only [G]
    rw [mul_right_comm, cexp_mul_airyExpF]; ring
  have hint : Integrable (Function.uncurry G) ((volume : Measure ℝ).prod
      (volume.restrict (Ioi (0 : ℝ)))) := by
    have hb := (integrable_laplace_airyAi_sq (p := ((ε - c : ℝ) : ℂ))
      (by simpa using hcε)).norm.mul_prod
      (((integrable_exp_neg_mul_sq hc).const_mul (Real.exp (c ^ 3 / 3))).integrableOn
        (s := Ioi (0 : ℝ)))
    refine hb.mono' (Continuous.aestronglyMeasurable (by
      simp only [G, airyExpF]
      exact ((by fun_prop : Continuous fun z : ℝ × ℝ => cexp (ε * z.1)).mul
        ((continuous_ofReal.comp (continuous_airyAiReal.comp continuous_fst)).pow 2)).mul
        (by fun_prop))) (Eventually.of_forall fun z => le_of_eq ?_)
    simp only [Function.uncurry, G]
    rw [norm_mul, norm_airyExpF_vert, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, norm_pow, norm_real,
      Real.norm_eq_abs]
    rw [show Real.exp ((c ^ 3 - 3 * c * z.2 ^ 2) / 3 - z.1 * c) =
      Real.exp (-(c * z.1)) * Real.exp (c ^ 3 / 3 + -c * z.2 ^ 2) by
        rw [← Real.exp_add]; ring_nf]
    rw [show Real.exp ((ε - c) * z.1) = Real.exp (ε * z.1) * Real.exp (-(c * z.1)) by
      rw [← Real.exp_add]; ring_nf, Real.exp_add]
    ring
  have e1 : ∫ x : ℝ, cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * airyVert c x =
      ∫ x : ℝ, ∫ τ in Ioi (0 : ℝ), G x τ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, airyVert]
    rw [integral_const_mul]
  refine ⟨hint.integral_prod_left.congr (Eventually.of_forall fun x => ?_), ?_⟩
  · simp only [Function.uncurry_apply_pair, G, airyVert]
    rw [integral_const_mul]
  rw [e1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  simp_rw [hG _ τ]
  rw [integral_const_mul, laplace_airyAi_sq' (by simp; linarith), airyH]

/-- `∫_ℝ e^{εx}Ai²(x)∫_{−∞}^c e^{s³/3−xs} ds dx = ∫_{−∞}^c h_ε(s) ds`, with integrability. -/
theorem fubini_Iic' {ε c : ℝ} (hcε : c < ε)
    (hh : IntegrableOn (fun s : ℝ => ‖airyH ε s‖) (Iic c)) :
    Integrable (fun x : ℝ => cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 *
        ((∫ s in Iic c, Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ)) ∧
    ∫ x : ℝ, cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 *
        ((∫ s in Iic c, Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ) =
      ∫ s in Iic c, airyH ε s := by
  set G : ℝ → ℝ → ℂ := fun x s =>
    cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * ((Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ)
  have hG : ∀ x s : ℝ, G x s = cexp ((s : ℂ) ^ 3 / 3) *
      (cexp (((ε - s : ℝ) : ℂ) * x) * (Airy.Ai x : ℂ) ^ 2) := by
    intro x s
    simp only [G]
    rw [← airyExpF_ofReal, mul_right_comm, cexp_mul_airyExpF]; push_cast; ring
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      ((volume : Measure ℝ).prod (volume.restrict (Iic c))) :=
    Continuous.aestronglyMeasurable (by
      simp only [G]
      exact ((by fun_prop : Continuous fun z : ℝ × ℝ => cexp (ε * z.1)).mul
        ((continuous_ofReal.comp (continuous_airyAiReal.comp continuous_fst)).pow 2)).mul
        (continuous_ofReal.comp (by fun_prop)))
  have hint : Integrable (Function.uncurry G) ((volume : Measure ℝ).prod
      (volume.restrict (Iic c))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun s hs => ?_)
      simp only [Function.uncurry_apply_pair]
      simp_rw [hG _ s]
      exact (integrable_laplace_airyAi_sq (by simp; linarith [show s ≤ c from hs])).const_mul _
    · refine hh.congr_fun (fun s hs => ?_) measurableSet_Iic
      have hs : s ≤ c := hs
      simp only [Function.uncurry_apply_pair]
      have hn : ∀ x : ℝ, ‖G x s‖ = ‖cexp ((s : ℂ) ^ 3 / 3)‖ *
          ‖cexp (((ε - s : ℝ) : ℂ) * x) * (Airy.Ai x : ℂ) ^ 2‖ := fun x => by rw [hG, norm_mul]
      simp_rw [hn]
      rw [integral_const_mul, integral_norm_laplace_airyAi_sq (by linarith), airyH, norm_mul]
      push_cast
      ring
  have e1 : ∫ x : ℝ, cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 *
      ((∫ s in Iic c, Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ) =
      ∫ x : ℝ, ∫ s in Iic c, G x s := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G]
    rw [← integral_complex_ofReal, integral_const_mul]
  refine ⟨hint.integral_prod_left.congr (Eventually.of_forall fun x => ?_), ?_⟩
  · simp only [Function.uncurry_apply_pair, G]
    rw [← integral_complex_ofReal, integral_const_mul]
  rw [e1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
  have hs : s ≤ c := hs
  simp_rw [hG _ s]
  rw [integral_const_mul, laplace_airyAi_sq' (by simp; linarith), airyH]
  push_cast
  ring

/-! ### Holomorphy of `h_ε` on `ℜu + ℑu < ε` -/

theorem sub_ne_zero_of_lowerHalf {ε : ℝ} {u : ℂ} (hu : u ∈ lowerHalf ε) : (ε : ℂ) - u ≠ 0 := by
  intro h
  have : u = ε := by linear_combination -h
  simp [lowerHalf, this] at hu

theorem div_mem_slitPlane_of_lowerHalf {ε : ℝ} {u : ℂ} (hu : u ∈ lowerHalf ε) :
    (π : ℂ) / (ε - u) ∈ slitPlane := by
  have hw := sub_ne_zero_of_lowerHalf hu
  have hn : 0 < Complex.normSq ((ε : ℂ) - u) := Complex.normSq_pos.2 hw
  rw [mem_slitPlane_iff, div_re, div_im]
  simp only [ofReal_re, ofReal_im, zero_mul, add_zero, zero_div, sub_re, sub_im, zero_sub]
  by_cases him : u.im = 0
  · left
    have hre : u.re < ε := by simpa [lowerHalf, him] using hu
    exact div_pos (mul_pos Real.pi_pos (by linarith)) hn
  · right
    rw [neg_ne_zero]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (neg_ne_zero.2 him)) hn.ne'

theorem differentiableOn_airyH (ε : ℝ) : DifferentiableOn ℂ (airyH ε) (lowerHalf ε) := by
  intro u hu
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold airyH airyL2
  have h1 : DifferentiableAt ℂ (fun u : ℂ => (π : ℂ) / (ε - u)) u :=
    (differentiableAt_const _).div (by fun_prop) (sub_ne_zero_of_lowerHalf hu)
  exact (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => cexp (u ^ 3 / 3)) u).mul
    ((((by fun_prop : DifferentiableAt ℂ (fun u : ℂ => cexp (((ε : ℂ) - u) ^ 3 / 12)) u)).mul
      (h1.cpow_const (div_mem_slitPlane_of_lowerHalf hu))).div_const _)

/-! ### Real parts of the exponent -/

/-- On the ray `a + rω`: `ℜ(u³/3 + (ε − u)³/12)`. -/
theorem re_exponent_ray (a ε r : ℝ) :
    (((a : ℂ) + r * lowerOmega) ^ 3).re / 3 + ((((ε : ℂ) - (a + r * lowerOmega))) ^ 3).re / 12 =
      -r ^ 3 / 4 + (-a / 2 - (ε - a) / 8) * r ^ 2 + (a ^ 2 / 2 - (ε - a) ^ 2 / 8) * r +
        a ^ 3 / 3 + (ε - a) ^ 3 / 12 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [lowerOmega, pow_succ, pow_zero, one_mul, mul_re, mul_im, add_re, add_im, sub_re,
    sub_im, ofReal_re, ofReal_im, I_re, I_im, div_ofNat_re, div_ofNat_im, one_re, one_im]
  ring_nf
  rw [h3]
  ring

/-- On the vertical line `c − iτ`. -/
theorem re_exponent_vert (c ε τ : ℝ) :
    (((c : ℂ) - τ * I) ^ 3).re / 3 + ((((ε : ℂ) - (c - τ * I))) ^ 3).re / 12 =
      c ^ 3 / 3 + (ε - c) ^ 3 / 12 - τ ^ 2 * (c + (ε - c) / 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im,
    I_re, I_im]
  ring

/-! ### Bounds -/

theorem integral_Iic_eq_Ioi_sub (f : ℝ → ℂ) (c : ℝ) :
    ∫ s in Iic c, f s = ∫ t in Ioi (0 : ℝ), f (c - t) := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi, ← integral_sub_left_eq_self _ volume c]
  congr 1
  funext t
  by_cases ht : 0 < t
  · simp [indicator, ht, show c - t < c by linarith]
  · simp [indicator, ht, show ¬ c - t < c by linarith]

theorem rpow_half_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (π / b) ^ (1 / 2 : ℝ) ≤ (π / a) ^ (1 / 2 : ℝ) :=
  Real.rpow_le_rpow (div_pos Real.pi_pos (lt_of_lt_of_le ha hab)).le
    (div_le_div_of_nonneg_left Real.pi_pos.le ha hab)
    (by norm_num)

/-- The dominating function on the ray. -/
noncomputable def rayDom (r : ℝ) : ℝ :=
  Real.exp (4 - r) * (2 * π / (Real.sqrt 3 * r)) ^ (1 / 2 : ℝ) / (2 * π)

/-- The dominating function on the half-line. -/
noncomputable def halfDom (t : ℝ) : ℝ := Real.exp (4 - t) * (π / t) ^ (1 / 2 : ℝ) / (2 * π)

theorem integrableOn_rpow_half_exp {C : ℝ} (hC : 0 < C) :
    IntegrableOn (fun r : ℝ => Real.exp (4 - r) * (C / r) ^ (1 / 2 : ℝ) / (2 * π)) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => Real.exp 4 * C ^ (1 / 2 : ℝ) / (2 * π) *
      (x ^ (-(1 / 2) : ℝ) * Real.exp (-1 * x ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine h.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  have h1 : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  beta_reduce
  rw [Real.div_rpow hC.le hr.le, Real.rpow_neg hr.le, Real.rpow_one,
    show (4 : ℝ) - r = 4 + -(1 * r) by ring, Real.exp_add]
  field_simp

theorem integrableOn_rayDom : IntegrableOn rayDom (Ioi 0) := by
  refine (integrableOn_rpow_half_exp (C := 2 * π / Real.sqrt 3) (by positivity)).congr_fun
    (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  simp only [rayDom]
  congr 3
  field_simp

theorem integrableOn_halfDom : IntegrableOn halfDom (Ioi 0) :=
  integrableOn_rpow_half_exp Real.pi_pos

theorem cubic_ray_le {r : ℝ} (hr : 0 ≤ r) : -r ^ 3 / 4 + r + 1 ≤ 4 - r := by
  nlinarith [mul_nonneg hr (sq_nonneg (r - 2)), sq_nonneg (r - 3 / 2)]

theorem cubic_half_le {t : ℝ} (ht : 0 ≤ t) : -t ^ 3 / 4 + 5 / 8 * t ^ 2 + 1 ≤ 4 - t := by
  nlinarith [mul_nonneg ht (sq_nonneg (t - 2)), sq_nonneg (t - 8 / 3)]

theorem ray_mem_lowerHalf {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    ((ε / 2 : ℝ) : ℂ) + r * lowerOmega ∈ lowerHalf ε := by
  have h3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [lowerHalf, mem_ofPred_eq, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    lowerOmega_re, lowerOmega_im, zero_mul, sub_zero, zero_add]
  nlinarith

/-- The bound on the ray, `0 < ε ≤ 1`. -/
theorem norm_airyH_ray_le {ε r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r) :
    ‖airyH ε (((ε / 2 : ℝ) : ℂ) + r * lowerOmega)‖ ≤ rayDom r := by
  have hmem := ray_mem_lowerHalf hε.le hr
  rw [norm_airyH (sub_ne_zero_of_lowerHalf hmem), re_exponent_ray, rayDom]
  have hs3 : 0 < Real.sqrt 3 := by positivity
  -- the exponent
  have hE : -r ^ 3 / 4 + (-(ε / 2) / 2 - (ε - ε / 2) / 8) * r ^ 2 +
      ((ε / 2) ^ 2 / 2 - (ε - ε / 2) ^ 2 / 8) * r + (ε / 2) ^ 3 / 3 + (ε - ε / 2) ^ 3 / 12 ≤
      4 - r := by
    refine le_trans ?_ (cubic_ray_le hr.le)
    have h1 : ε ^ 2 ≤ 1 := by nlinarith
    have h2 : ε ^ 3 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg r, mul_nonneg hε.le (sq_nonneg r)]
  -- the distance
  have hd : Real.sqrt 3 * r / 2 ≤ ‖(ε : ℂ) - (((ε / 2 : ℝ) : ℂ) + r * lowerOmega)‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, lowerOmega_im, lowerOmega_re,
      zero_mul, add_zero, zero_sub]
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  have hq := rpow_half_div_le (by positivity) hd
  rw [show π / (Real.sqrt 3 * r / 2) = 2 * π / (Real.sqrt 3 * r) by field_simp] at hq
  gcongr

/-- The bound on the half-line, `0 < ε ≤ 1`. -/
theorem norm_airyH_half_le {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t) :
    ‖airyH ε (((ε / 2 - t : ℝ) : ℂ))‖ ≤ halfDom t := by
  have hne : (ε : ℂ) - ((ε / 2 - t : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_sub, ofReal_ne_zero]; linarith
  rw [norm_airyH hne, halfDom]
  have hE : (((ε / 2 - t : ℝ) : ℂ) ^ 3).re / 3 + (((ε : ℂ) - ((ε / 2 - t : ℝ) : ℂ)) ^ 3).re / 12 ≤
      4 - t := by
    rw [← ofReal_pow, ← ofReal_sub, ← ofReal_pow, ofReal_re, ofReal_re]
    refine le_trans ?_ (cubic_half_le ht.le)
    have h1 : ε ^ 2 ≤ 1 := by nlinarith
    have h2 : ε ^ 3 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg t, mul_nonneg hε.le (sq_nonneg t), mul_nonneg (sq_nonneg ε) ht.le]
  have hd : t ≤ ‖(ε : ℂ) - ((ε / 2 - t : ℝ) : ℂ)‖ := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hq := rpow_half_div_le ht hd
  gcongr

/-! ### `ε → 0⁺` -/

theorem continuousAt_airyH_param {g : ℝ → ℂ} (hg : Continuous g) {ε₀ : ℝ}
    (hmem : g ε₀ ∈ lowerHalf ε₀) :
    ContinuousAt (fun ε : ℝ => airyH ε (g ε)) ε₀ := by
  unfold airyH airyL2
  have hb : ContinuousAt (fun ε : ℝ => (π : ℂ) / ((ε : ℂ) - g ε)) ε₀ :=
    continuousAt_const.div (by fun_prop) (sub_ne_zero_of_lowerHalf hmem)
  have hc := hb.cpow (continuousAt_const (y := (1 / 2 : ℂ))) (div_mem_slitPlane_of_lowerHalf hmem)
  exact (by fun_prop : ContinuousAt (fun ε : ℝ => cexp (g ε ^ 3 / 3)) ε₀).mul
    (((by fun_prop : ContinuousAt (fun ε : ℝ => cexp (((ε : ℂ) - g ε) ^ 3 / 12)) ε₀).mul
      hc).div_const
      _)

theorem tendsto_ray_integral :
    Tendsto (fun ε : ℝ => ∫ r in Ioi (0 : ℝ), airyH ε (((ε / 2 : ℝ) : ℂ) + r * lowerOmega))
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), airyH 0 (((0 / 2 : ℝ) : ℂ) + r * lowerOmega))) := by
  refine tendsto_integral_filter_of_dominated_convergence rayDom ?_ ?_ integrableOn_rayDom ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
    have hr : (0 : ℝ) < r := hr
    refine ContinuousAt.continuousWithinAt ?_
    have hm := ray_mem_lowerHalf hε.le hr
    exact ContinuousAt.comp (f := fun r : ℝ => ((ε / 2 : ℝ) : ℂ) + r * lowerOmega)
      ((differentiableOn_airyH ε).differentiableAt
        ((isOpen_lowerHalf ε).mem_nhds hm)).continuousAt (by fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) =>
      norm_airyH_ray_le hε.1 hε.2 hr)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
    exact (continuousAt_airyH_param (g := fun ε : ℝ => ((ε / 2 : ℝ) : ℂ) + r * lowerOmega)
      (by fun_prop) (ray_mem_lowerHalf le_rfl hr)).tendsto.mono_left nhdsWithin_le_nhds

theorem half_mem_lowerHalf {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    (((ε / 2 - t : ℝ)) : ℂ) ∈ lowerHalf ε := by
  simp only [lowerHalf, mem_ofPred_eq, ofReal_re, ofReal_im, add_zero]
  linarith

theorem tendsto_half_integral :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), airyH ε ((ε / 2 - t : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), airyH 0 ((0 / 2 - t : ℝ) : ℂ))) := by
  refine tendsto_integral_filter_of_dominated_convergence halfDom ?_ ?_ integrableOn_halfDom ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht : (0 : ℝ) < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (f := fun t : ℝ => ((ε / 2 - t : ℝ) : ℂ))
      ((differentiableOn_airyH ε).differentiableAt
        ((isOpen_lowerHalf ε).mem_nhds (half_mem_lowerHalf hε.le ht))).continuousAt (by fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) =>
      norm_airyH_half_le hε.1 hε.2 ht)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    exact (continuousAt_airyH_param (g := fun ε : ℝ => ((ε / 2 - t : ℝ) : ℂ))
      (by fun_prop) (half_mem_lowerHalf le_rfl ht)).tendsto.mono_left nhdsWithin_le_nhds

/-! ### Values at `ε = 0` -/

/-- `Q = ∫_0^∞ e^{−t³/4}(π/t)^{1/2}/(2π) dt`. -/
noncomputable def airyCubeQ : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 4) * (π / t) ^ (1 / 2 : ℝ) / (2 * π)

theorem lowerOmega_cube : lowerOmega ^ 3 = -1 := by
  rw [lowerOmega_eq, ← Complex.exp_natCast_mul,
    show ((3 : ℕ) : ℂ) * -(π * I / 3) = -(π * I) by push_cast; ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

theorem airyH_zero_half {t : ℝ} (ht : 0 < t) :
    airyH 0 ((0 / 2 - t : ℝ) : ℂ) =
      ((Real.exp (-t ^ 3 / 4) * (π / t) ^ (1 / 2 : ℝ) / (2 * π) : ℝ) : ℂ) := by
  rw [airyH, airyL2, show ((0 : ℝ) : ℂ) - ((0 / 2 - t : ℝ) : ℂ) = ((t : ℝ) : ℂ) by push_cast; ring,
    show (π : ℂ) / (t : ℂ) = ((π / t : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity)]
  have e : cexp ((((0 / 2 - t : ℝ) : ℂ)) ^ 3 / 3) * cexp ((t : ℂ) ^ 3 / 12) =
      ((Real.exp (-t ^ 3 / 4) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ofReal_exp]; congr 1; push_cast; ring
  calc _ = (cexp ((((0 / 2 - t : ℝ) : ℂ)) ^ 3 / 3) * cexp ((t : ℂ) ^ 3 / 12)) *
        (((π / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (2 * π) := by ring
    _ = _ := by rw [e]; push_cast; ring

/-- `(π/(−rω))^{1/2} = (π/r)^{1/2} ω` for `r > 0`. -/
theorem cpow_half_neg_ray {r : ℝ} (hr : 0 < r) :
    ((π : ℂ) / (0 - r * lowerOmega)) ^ (1 / 2 : ℂ) =
      (((π / r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * lowerOmega := by
  have hω0 : lowerOmega ≠ 0 := by
    intro h; have := norm_lowerOmega; rw [h, norm_zero] at this; norm_num at this
  have hω2 : lowerOmega ^ 2 = cexp (-(2 * π * I / 3)) := by
    rw [lowerOmega_eq, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have e1 : (π : ℂ) / (0 - r * lowerOmega) = ((π / r : ℝ) : ℂ) * lowerOmega ^ 2 := by
    have h3 := lowerOmega_cube
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have hden : (0 : ℂ) - r * lowerOmega ≠ 0 := by
      rw [zero_sub, neg_ne_zero]; exact mul_ne_zero hr' hω0
    have hrr : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr'
    rw [div_eq_iff hden]
    push_cast
    rw [div_eq_mul_inv]
    linear_combination ((π : ℂ) * lowerOmega ^ 3) * hrr + (π : ℂ) * h3
  have hlog : Complex.log (lowerOmega ^ 2) = -(2 * π * I / 3) := by
    rw [hω2, Complex.log_exp]
    · simp; nlinarith [Real.pi_pos]
    · simp; nlinarith [Real.pi_pos]
  rw [e1, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by positivity)) (pow_ne_zero 2 hω0)),
    Complex.log_ofReal_mul (by positivity) (pow_ne_zero 2 hω0), hlog,
    Real.rpow_def_of_pos (by positivity), ofReal_exp, lowerOmega_eq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem airyH_zero_ray {r : ℝ} (hr : 0 < r) :
    airyH 0 (((0 / 2 : ℝ) : ℂ) + r * lowerOmega) =
      ((Real.exp (-r ^ 3 / 4) * (π / r) ^ (1 / 2 : ℝ) / (2 * π) : ℝ) : ℂ) * lowerOmega := by
  have h3 := lowerOmega_cube
  rw [airyH, airyL2, show ((0 : ℝ) : ℂ) - (((0 / 2 : ℝ) : ℂ) + r * lowerOmega) =
    0 - r * lowerOmega by push_cast; ring, cpow_half_neg_ray hr]
  have e : cexp ((((0 / 2 : ℝ) : ℂ) + r * lowerOmega) ^ 3 / 3) *
      cexp ((0 - r * lowerOmega) ^ 3 / 12) =
      ((Real.exp (-r ^ 3 / 4) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ofReal_exp]
    congr 1
    push_cast
    linear_combination ((r : ℂ) ^ 3 / 4) * h3
  calc _ = (cexp ((((0 / 2 : ℝ) : ℂ) + r * lowerOmega) ^ 3 / 3) *
        cexp ((0 - r * lowerOmega) ^ 3 / 12)) * (((π / r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * lowerOmega /
          (2 * π) := by ring
    _ = _ := by rw [e]; push_cast; ring

theorem integral_half_zero :
    ∫ t in Ioi (0 : ℝ), airyH 0 ((0 / 2 - t : ℝ) : ℂ) = (airyCubeQ : ℂ) := by
  rw [airyCubeQ, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => airyH_zero_half ht

theorem integral_ray_zero :
    ∫ r in Ioi (0 : ℝ), airyH 0 (((0 / 2 : ℝ) : ℂ) + r * lowerOmega) =
      (airyCubeQ : ℂ) * lowerOmega := by
  rw [airyCubeQ, ← integral_complex_ofReal, ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => airyH_zero_ray hr

/-! ### The deformation for `h_ε` -/

theorem norm_airyH_vert_le {ε c τ : ℝ} (hcε : c < ε) :
    ‖airyH ε ((c : ℂ) - τ * I)‖ ≤ Real.exp (c ^ 3 / 3 + (ε - c) ^ 3 / 12) *
      (π / (ε - c)) ^ (1 / 2 : ℝ) / (2 * π) * Real.exp (-c * τ ^ 2) := by
  have hre : ((ε : ℂ) - (c - τ * I)).re = ε - c := by simp
  have hne : (ε : ℂ) - (c - τ * I) ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  rw [norm_airyH hne, re_exponent_vert]
  have hd : ε - c ≤ ‖(ε : ℂ) - (c - τ * I)‖ := by
    rw [← hre]; exact (le_abs_self _).trans (abs_re_le_norm _)
  have hq := rpow_half_div_le (by linarith) hd
  have he : Real.exp (c ^ 3 / 3 + (ε - c) ^ 3 / 12 - τ ^ 2 * (c + (ε - c) / 4)) ≤
      Real.exp (c ^ 3 / 3 + (ε - c) ^ 3 / 12) * Real.exp (-c * τ ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith [sq_nonneg τ]
  calc _ ≤ Real.exp (c ^ 3 / 3 + (ε - c) ^ 3 / 12) * Real.exp (-c * τ ^ 2) *
        (π / (ε - c)) ^ (1 / 2 : ℝ) / (2 * π) := by gcongr
    _ = _ := by ring

theorem tendsto_airyH_conn {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Tendsto (fun H : ℝ => ∫ σ in (ε / 2)..(ε / 2 + H / Real.sqrt 3), airyH ε (σ - H * I)) atTop
      (𝓝 0) := by
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hs31 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  set K := Real.exp (ε ^ 3 / 12) * (π / 1) ^ (1 / 2 : ℝ) / (2 * π)
  have hT := (tendsto_id_mul_exp_neg_sq (by positivity : (0 : ℝ) < ε / 4)).const_mul K
  rw [mul_zero] at hT
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hb : ∀ σ ∈ uIoc (ε / 2) (ε / 2 + H / Real.sqrt 3), ‖airyH ε (σ - H * I)‖ ≤
      K * Real.exp (-(ε / 4) * H ^ 2) := by
    intro σ hσ
    rw [uIoc_of_le (le_add_of_nonneg_right (by positivity))] at hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    have hσH : σ ≤ 3 / 2 * H := by
      have : H / Real.sqrt 3 ≤ H := by rw [div_le_iff₀ hs3]; nlinarith
      linarith [hσ.2]
    have hre : ((ε : ℂ) - (σ - H * I)).im = H := by simp
    have hne : (ε : ℂ) - (σ - H * I) ≠ 0 := by
      intro h; rw [h] at hre; simp at hre; linarith
    rw [norm_airyH hne, re_exponent_vert]
    have hd : 1 ≤ ‖(ε : ℂ) - (σ - H * I)‖ := by
      calc (1 : ℝ) ≤ H := hH
        _ = |((ε : ℂ) - (σ - H * I)).im| := by rw [hre, abs_of_pos (by linarith)]
        _ ≤ _ := abs_im_le_norm _
    have hq := rpow_half_div_le one_pos hd
    have he : Real.exp (σ ^ 3 / 3 + (ε - σ) ^ 3 / 12 - H ^ 2 * (σ + (ε - σ) / 4)) ≤
        Real.exp (ε ^ 3 / 12) * Real.exp (-(ε / 4) * H ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : (ε - σ) ^ 3 ≤ ε ^ 3 := by
        nlinarith [sq_nonneg (σ - 3 / 2 * ε), mul_nonneg hσ0.le (sq_nonneg (σ - 3 / 2 * ε)),
          mul_nonneg hσ0.le (sq_nonneg ε)]
      have h2 : σ ^ 3 / 3 ≤ 3 / 4 * σ * H ^ 2 := by
        have : σ ^ 2 ≤ 9 / 4 * H ^ 2 := by nlinarith
        nlinarith
      nlinarith
    calc _ ≤ Real.exp (ε ^ 3 / 12) * Real.exp (-(ε / 4) * H ^ 2) * (π / 1) ^ (1 / 2 : ℝ) /
          (2 * π) := by gcongr
      _ = _ := by simp only [K]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [show ε / 2 + H / Real.sqrt 3 - ε / 2 = H / Real.sqrt 3 by ring,
    abs_of_nonneg (by positivity)]
  have : H / Real.sqrt 3 ≤ H := by rw [div_le_iff₀ hs3]; nlinarith
  have hK : 0 ≤ K := by positivity
  calc K * Real.exp (-(ε / 4) * H ^ 2) * (H / Real.sqrt 3) ≤
      K * Real.exp (-(ε / 4) * H ^ 2) * H := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **`∫_0^∞ h_ε(c − iτ) dτ = iω ∫_0^∞ h_ε(c + rω) dr`**, `c = ε/2`. -/
theorem airyH_vert_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ τ in Ioi (0 : ℝ), airyH ε (((ε / 2 : ℝ) : ℂ) - τ * I) =
      I * lowerOmega * ∫ r in Ioi (0 : ℝ), airyH ε (((ε / 2 : ℝ) : ℂ) + r * lowerOmega) := by
  have hc : (0 : ℝ) < ε / 2 := by positivity
  have hcε : ε / 2 < ε := by linarith
  have hray : IntegrableOn (fun r : ℝ => airyH ε (((ε / 2 : ℝ) : ℂ) + r * lowerOmega)) (Ioi 0) := by
    refine integrableOn_rayDom.mono' (ContinuousOn.aestronglyMeasurable (fun r hr => ?_)
      measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun r (hr : 0 < r) => norm_airyH_ray_le hε hε1 hr))
    have hr : (0 : ℝ) < r := hr
    exact (ContinuousAt.comp (f := fun r : ℝ => ((ε / 2 : ℝ) : ℂ) + r * lowerOmega)
      ((differentiableOn_airyH ε).differentiableAt ((isOpen_lowerHalf ε).mem_nhds
        (ray_mem_lowerHalf hε.le hr))).continuousAt (by fun_prop)).continuousWithinAt
  have hvert : IntegrableOn (fun τ : ℝ => airyH ε (((ε / 2 : ℝ) : ℂ) - τ * I)) (Ioi 0) := by
    refine (((integrable_exp_neg_mul_sq hc).const_mul (Real.exp ((ε / 2) ^ 3 / 3 +
      (ε - ε / 2) ^ 3 / 12) * (π / (ε - ε / 2)) ^ (1 / 2 : ℝ) / (2 * π))).integrableOn).mono'
      (ContinuousOn.aestronglyMeasurable (fun τ hτ => ?_) measurableSet_Ioi)
      (Eventually.of_forall fun τ => ?_)
    · refine (ContinuousAt.comp (f := fun τ : ℝ => ((ε / 2 : ℝ) : ℂ) - τ * I)
        ((differentiableOn_airyH ε).differentiableAt
          ((isOpen_lowerHalf ε).mem_nhds ?_)).continuousAt
        (by fun_prop)).continuousWithinAt
      show _ < _
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
        mul_one, sub_zero, zero_sub]
      have hτ : (0 : ℝ) < τ := hτ
      linarith
    · have := norm_airyH_vert_le (τ := τ) hcε
      calc _ ≤ _ := this
        _ = _ := by ring_nf
  have h := deform_lower (a := ε / 2) (c := ε / 2) le_rfl hcε (differentiableOn_airyH ε) hray hvert
    (tendsto_airyH_conn hε hε1)
  rw [intervalIntegral.integral_same, zero_sub] at h
  linear_combination (-I) * h +
    (∫ τ in Ioi (0 : ℝ), airyH ε (((ε / 2 : ℝ) : ℂ) - τ * I)) * Complex.I_sq

/-! ### The regularized integrals -/

theorem integrableOn_norm_airyH_Iic {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun s : ℝ => ‖airyH ε s‖) (Iic (ε / 2)) := by
  set C := Real.exp (4 - ε / 2) * (2 * π / ε) ^ (1 / 2 : ℝ) / (2 * π)
  refine ((integrableOn_exp_Iic (ε / 2)).const_mul C).mono'
    (ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Iic)
    ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun s hs => ?_))
  · have hs : s ≤ ε / 2 := hs
    have hm : ((s : ℝ) : ℂ) ∈ lowerHalf ε := by
      simp only [lowerHalf, mem_ofPred_eq, ofReal_re, ofReal_im, add_zero]; linarith
    exact (ContinuousAt.comp (f := fun s : ℝ => ((s : ℝ) : ℂ))
      ((differentiableOn_airyH ε).differentiableAt ((isOpen_lowerHalf ε).mem_nhds hm)).continuousAt
      (by fun_prop)).norm.continuousWithinAt
  · have hs : s ≤ ε / 2 := hs
    have hne : (ε : ℂ) - (s : ℂ) ≠ 0 := by rw [← ofReal_sub, ofReal_ne_zero]; linarith
    rw [norm_norm, norm_airyH hne, ← ofReal_pow, ← ofReal_sub, ← ofReal_pow, ofReal_re, ofReal_re]
    set t := ε / 2 - s
    have ht : 0 ≤ t := by simp [t]; linarith
    have hE : s ^ 3 / 3 + (ε - s) ^ 3 / 12 ≤ 4 - ε / 2 + s := by
      have hst : s = ε / 2 - t := by simp [t]
      rw [hst]
      have := cubic_half_le ht
      have h1 : ε ^ 2 ≤ 1 := by nlinarith
      have h2 : ε ^ 3 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg t, mul_nonneg hε.le (sq_nonneg t), mul_nonneg (sq_nonneg ε) ht]
    have hd : ε / 2 ≤ ‖(((ε - s : ℝ)) : ℂ)‖ := by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have hq := rpow_half_div_le (by positivity) hd
    rw [show π / (ε / 2) = 2 * π / ε by field_simp] at hq
    calc _ ≤ Real.exp (4 - ε / 2 + s) * (2 * π / ε) ^ (1 / 2 : ℝ) / (2 * π) :=
          div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.2 hE) hq (by positivity)
            (by positivity)) (by positivity)
      _ = C * Real.exp s := by simp only [C]; rw [Real.exp_add]; ring

theorem integral_Iic_airyH_eq (ε : ℝ) :
    ∫ s in Iic (ε / 2), airyH ε s = ∫ t in Ioi (0 : ℝ), airyH ε ((ε / 2 - t : ℝ) : ℂ) := by
  rw [integral_Iic_eq_Ioi_sub (fun s : ℝ => airyH ε s)]

/-- `Ai³` regularized: `∫_ℝ e^{εx}Ai³ = ℜZ_ε/π`. -/
theorem integral_exp_airyAi_cube {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, cexp (ε * x) * (Airy.Ai x : ℂ) ^ 3 =
      (((∫ τ in Ioi (0 : ℝ), airyH ε (((ε / 2 : ℝ) : ℂ) - τ * I)).re / π : ℝ) : ℂ) := by
  have hc : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨hF, hZ⟩ := fubini_vert hc (by linarith : ε / 2 < ε)
  rw [← hZ]
  have e : ∀ x : ℝ, cexp (ε * x) * (Airy.Ai x : ℂ) ^ 3 =
      (((cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * airyVert (ε / 2) x).re / π : ℝ) : ℂ) := by
    intro x
    have hA := airyAi_eq_re_vert x hc
    have hg : cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 =
        ((Real.exp (ε * x) * Airy.Ai x ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hA' : ((Airy.Ai x : ℝ) : ℂ) = (((airyVert (ε / 2) x).re / π : ℝ) : ℂ) := by rw [hA]
    rw [pow_succ, ← mul_assoc, hg, hA', re_ofReal_mul]
    push_cast
    ring
  simp_rw [e]
  have hre := integral_re hF
  simp only [RCLike.re_to_complex] at hre
  rw [integral_complex_ofReal, integral_div, hre]

/-- `Ai²Bi` regularized. -/
theorem integral_exp_airyAi_sq_airyBi {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x : ℝ, cexp (ε * x) * ((Airy.Ai x : ℂ) ^ 2 * (Airy.Bi x : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), airyH ε ((ε / 2 - t : ℝ) : ℂ)) +
        (((∫ τ in Ioi (0 : ℝ), airyH ε (((ε / 2 : ℝ) : ℂ) - τ * I)).im : ℝ) : ℂ)) / π := by
  have hc : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨hF, hZ⟩ := fubini_vert hc (by linarith : ε / 2 < ε)
  obtain ⟨hP, hPZ⟩ := fubini_Iic' (by linarith : ε / 2 < ε) (integrableOn_norm_airyH_Iic hε hε1)
  rw [← hZ, ← integral_Iic_airyH_eq, ← hPZ]
  have e : ∀ x : ℝ, cexp (ε * x) * ((Airy.Ai x : ℂ) ^ 2 * (Airy.Bi x : ℂ)) =
      (cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 *
        ((∫ s in Iic (ε / 2), Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ) +
        (((cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * airyVert (ε / 2) x).im : ℝ) : ℂ)) / π := by
    intro x
    have hB := airyBi_eq_vert x hc
    have hg : cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 =
        ((Real.exp (ε * x) * Airy.Ai x ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hg, im_ofReal_mul, hB]
    push_cast
    ring
  simp_rw [e]
  have him := integral_im hF
  simp only [RCLike.im_to_complex] at him
  have hFi : Integrable (fun x : ℝ =>
      (((cexp (ε * x) * (Airy.Ai x : ℂ) ^ 2 * airyVert (ε / 2) x).im : ℝ) : ℂ)) :=
    hF.im.ofReal
  rw [integral_div, integral_add hP hFi, integral_complex_ofReal, him]

/-! ### The limits -/

theorem I_mul_lowerOmega_sq : I * lowerOmega ^ 2 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2) * I := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> simp [lowerOmega, sq, mul_re, mul_im] <;> nlinarith

theorem tendsto_vert_integral :
    Tendsto (fun ε : ℝ => ∫ τ in Ioi (0 : ℝ), airyH ε (((ε / 2 : ℝ) : ℂ) - τ * I)) (𝓝[>] 0)
      (𝓝 (I * lowerOmega ^ 2 * airyCubeQ)) := by
  have h := (tendsto_ray_integral.const_mul (I * lowerOmega))
  rw [integral_ray_zero, show I * lowerOmega * ((airyCubeQ : ℂ) * lowerOmega) =
    I * lowerOmega ^ 2 * airyCubeQ by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact (airyH_vert_eq hε.1 hε.2).symm

theorem tendsto_regularized_cube :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, cexp (ε * x) * (Airy.Ai x : ℂ) ^ 3) (𝓝[>] 0)
      (𝓝 (((Real.sqrt 3 / 2 * airyCubeQ / π : ℝ) : ℂ))) := by
  have hre := ((Complex.continuous_re.tendsto _).comp tendsto_vert_integral).div_const π
  have hc := (Complex.continuous_ofReal.tendsto _).comp hre
  have hval : (I * lowerOmega ^ 2 * (airyCubeQ : ℂ)).re = Real.sqrt 3 / 2 * airyCubeQ := by
    rw [I_mul_lowerOmega_sq]; simp
  rw [Function.comp_def, hval] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_def]
  exact (integral_exp_airyAi_cube hε).symm

theorem tendsto_regularized_sq_bi :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, cexp (ε * x) * ((Airy.Ai x : ℂ) ^ 2 * (Airy.Bi x : ℂ)))
      (𝓝[>] 0) (𝓝 (((airyCubeQ / (2 * π) : ℝ) : ℂ))) := by
  have him := (Complex.continuous_ofReal.tendsto _).comp
    ((Complex.continuous_im.tendsto _).comp tendsto_vert_integral)
  have hhalf := tendsto_half_integral
  rw [integral_half_zero] at hhalf
  have h := (hhalf.add him).div_const (π : ℂ)
  have hval : (I * lowerOmega ^ 2 * (airyCubeQ : ℂ)).im = -(1 / 2) * airyCubeQ := by
    rw [I_mul_lowerOmega_sq]; simp
  rw [Function.comp_def, Function.comp_def, hval] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show ((airyCubeQ : ℂ) + ((-(1 / 2) * airyCubeQ : ℝ) : ℂ)) / π =
      ((airyCubeQ / (2 * π) : ℝ) : ℂ) by push_cast; field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact (integral_exp_airyAi_sq_airyBi hε.1 hε.2).symm

/-! ### `Q = √3 Γ(1/3)²/(6π)` -/

theorem airyCubeQ_eq : airyCubeQ = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 / (6 * π) := by
  have hJ := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := -(1 / 2)) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have e : airyCubeQ = π ^ (1 / 2 : ℝ) / (2 * π) *
      ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4) * x ^ (3 : ℝ)) := by
    rw [airyCubeQ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0 : ℝ) < t := ht
    rw [Real.div_rpow Real.pi_pos.le ht.le, Real.rpow_neg ht.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := Real.rpow_pos_of_pos ht (1 / 2)
    field_simp
  rw [e, hJ]
  obtain ⟨ha, -, h3, -, -, hd16, -⟩ := muldoon_gamma_facts
  have hr := gamma_third_mul_gamma_two_thirds
  have hq : (1 / 4 : ℝ) ^ (-(-(1 / 2 : ℝ) + 1) / 3) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (-(-(1 / 2 : ℝ) + 1) / 3 : ℝ) = -(1 / 6 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      one_div, Real.inv_rpow (by norm_num), inv_inv, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hq, show ((-(1 / 2 : ℝ) + 1) / 3 : ℝ) = (1 / 6 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  set a := (2 : ℝ) ^ (1 / 3 : ℝ)
  have g2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have g16 : Real.Gamma (1 / 6) =
      Real.Gamma (1 / 3) * a ^ 2 * Real.sqrt π / Real.Gamma (2 / 3) := by
    rw [eq_div_iff g2, hd16]
  have g23 : Real.Gamma (2 / 3) = 2 * π / Real.sqrt 3 / Real.Gamma (1 / 3) := by
    have g1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
    rw [eq_div_iff g1, mul_comm, hr]
  rw [g16, g23]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsp := Real.sq_sqrt Real.pi_pos.le
  have g1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have hπ := Real.pi_pos.ne'
  have hspi : Real.sqrt π ≠ 0 := by positivity
  field_simp
  rw [show a ^ 3 = 2 from ha] at *
  linear_combination 12 * hsp

/-! ### 9.11.16, 9.11.17 -/

theorem TripleBound.mono {w w' : ℝ → ℝ} {B C C' : ℝ} (h : TripleBound w w' B C) (hC : C ≤ C') :
    TripleBound w w' B C' :=
  ⟨h.bound, fun t ht => (h.dbound t ht).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg t))⟩

theorem continuous_airyBiReal : Continuous Airy.Bi :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Bi x).continuousAt

theorem tendsto_airyAi_mul_airyBi : Tendsto (fun x => Airy.Ai x * Airy.Bi x) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => airyAiPref x * airyBiPref x) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).div_const (2 * π)
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply, airyAiPref, airyBiPref]
    have h4 : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]; norm_num
    have hsp := Real.sq_sqrt Real.pi_pos.le
    have hx4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
    have hsq : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    have hex : Real.exp (-airyXi x) * Real.exp (airyXi x) = 1 := by
      rw [← Real.exp_add]; simp
    field_simp
    rw [← h4]
    linear_combination ((x ^ (1 / 4 : ℝ)) ^ 2) * hsp - ((x ^ (1 / 4 : ℝ)) ^ 2 * π) * hex
  have h := (tendsto_airyAi_div_pref.mul tendsto_airyBi_div_pref).mul hp
  rw [one_mul, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 := airyAiPref_pos hx
  have h2 := airyBiPref_pos hx
  field_simp

theorem exists_abs_airyAi_mul_airyBi_le : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, |Airy.Ai x * Airy.Bi x| ≤ K := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((tendsto_airyAi_mul_airyBi.abs).eventually
    (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
    ((continuous_airyAiReal.mul continuous_airyBiReal).continuousOn)
  refine ⟨max (airyM 0 ^ 2) (max 1 M), by positivity, fun x => ?_⟩
  rcases le_total x 0 with hx | hx
  · rw [abs_mul]
    have h1 := airyAi_neg_bounded x hx
    have h2 := airyBi_neg_bounded x hx
    have h0 : 0 ≤ airyM 0 := (abs_nonneg _).trans h1
    have h3 : |Airy.Ai x| * |Airy.Bi x| ≤ airyM 0 ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) h0
    exact le_max_of_le_left h3
  · rcases le_total X x with hX' | hX'
    · exact le_max_of_le_right (le_max_of_le_left (hX x hX').le)
    · have := hM x ⟨hx, hX'⟩
      rw [Real.norm_eq_abs] at this
      exact le_max_of_le_right (le_max_of_le_right this)

/-- The Abelian bridge for a product of solutions. -/
theorem tendsto_symm_of_regularized {g : ℝ → ℝ} {V : ℝ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ x, |g x| ≤ K * |Airy.Ai x|)
    (hL : ∃ L : ℝ, Tendsto (fun R => ∫ t in (0 : ℝ)..R, g (-t)) atTop (𝓝 L))
    (hV : Tendsto (fun ε : ℝ => ∫ x : ℝ, cexp (ε * x) * (g x : ℂ)) (𝓝[>] 0) (𝓝 (V : ℂ))) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, g t) atTop (𝓝 V) := by
  obtain ⟨L, hL⟩ := hL
  have hK0 : 0 ≤ K := by
    have := hK 0
    have h0 := airyAi_pos_of_nonneg (le_refl (0 : ℝ))
    by_contra hc; push Not at hc
    have : K * |Airy.Ai 0| < 0 := mul_neg_of_neg_of_pos hc (abs_pos.2 h0.ne')
    linarith [abs_nonneg (g 0)]
  have hdom : IntegrableOn (fun x => Real.exp x * ‖(g x : ℂ)‖) (Ioi 0) := by
    refine (((integrable_laplace_airyAi_real (p := 1) (by norm_num)).norm.const_mul
      K).integrableOn).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
    rw [norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul,
      norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp only [one_mul, ofReal_re]
    calc Real.exp x * |g x| ≤ Real.exp x * (K * |Airy.Ai x|) :=
          mul_le_mul_of_nonneg_left (hK x) (Real.exp_pos _).le
      _ = _ := by ring
  have hint : ∀ ε : ℝ, 0 < ε → Integrable fun x : ℝ => cexp (ε * x) * (g x : ℂ) := by
    intro ε hε
    refine ((integrable_laplace_airyAi_real (p := ε) (by simpa using hε)).norm.const_mul K).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖cexp (ε * x)‖ * |g x| ≤ ‖cexp (ε * x)‖ * (K * |Airy.Ai x|) :=
          mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)
      _ = _ := by ring
  have hLc : Tendsto (fun R => ∫ t in (0 : ℝ)..R, ((g (-t) : ℝ) : ℂ)) atTop (𝓝 (L : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hL).congr fun R => by
      simp [intervalIntegral.integral_ofReal]
  have h := tendsto_integral_symm_of_abel (g := fun x => ((g x : ℝ) : ℂ))
    (continuous_ofReal.comp hg) hdom hint hLc hV
  have h' := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, ofReal_re] at h'
  refine h'.congr fun R => ?_
  rw [intervalIntegral.integral_ofReal, ofReal_re]

/-- **DLMF 9.11.16**: `∫_{−∞}^∞ Ai³(t) dt = Γ²(1/3)/(4π²)` (improper at `−∞`). -/
theorem dlmf_9_11_16 :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, Airy.Ai t ^ 3) atTop
      (𝓝 (Real.Gamma (1 / 3) ^ 2 / (4 * π ^ 2))) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_airyAi_le
  have kb := tripleBound_of Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded
  have hL := exists_tendsto_integral_neg_triple Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD
    Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD kb kb kb
  have hval : Real.sqrt 3 / 2 * airyCubeQ / π = Real.Gamma (1 / 3) ^ 2 / (4 * π ^ 2) := by
    rw [airyCubeQ_eq]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hπ := Real.pi_pos.ne'
    field_simp
    nlinarith
  rw [← hval]
  refine tendsto_symm_of_regularized (g := fun x => Airy.Ai x ^ 3) (continuous_airyAiReal.pow 3)
    (K := K ^ 2) (fun x => ?_) ?_ ?_
  · rw [abs_pow, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hK x) 2) (abs_nonneg _)
  · obtain ⟨L, hL⟩ := hL
    exact ⟨L, hL.congr fun R => by congr 1; funext t; ring⟩
  · refine tendsto_regularized_cube.congr fun ε => ?_
    push_cast; rfl

/-- **DLMF 9.11.17**: `∫_{−∞}^∞ Ai²(t)Bi(t) dt = Γ²(1/3)/(4√3π²)` (improper at `−∞`). -/
theorem dlmf_9_11_17 :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, Airy.Ai t ^ 2 * Airy.Bi t) atTop
      (𝓝 (Real.Gamma (1 / 3) ^ 2 / (4 * Real.sqrt 3 * π ^ 2))) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_airyAi_mul_airyBi_le
  have ka := (tripleBound_of Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded).mono
    (le_max_left (|Airy.AiD 0| + airyM 0) (|Airy.BiD 0| + airyM 0))
  have kb := (tripleBound_of Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD airyBi_neg_bounded).mono
    (le_max_right (|Airy.AiD 0| + airyM 0) (|Airy.BiD 0| + airyM 0))
  have hL := exists_tendsto_integral_neg_triple Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD
    Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD ka ka kb
  have hval : airyCubeQ / (2 * π) = Real.Gamma (1 / 3) ^ 2 / (4 * Real.sqrt 3 * π ^ 2) := by
    rw [airyCubeQ_eq]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hπ := Real.pi_pos.ne'
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    nlinarith
  rw [← hval]
  refine tendsto_symm_of_regularized (g := fun x => Airy.Ai x ^ 2 * Airy.Bi x)
    ((continuous_airyAiReal.pow 2).mul continuous_airyBiReal) (K := K) (fun x => ?_) ?_ ?_
  · rw [show Airy.Ai x ^ 2 * Airy.Bi x = Airy.Ai x * (Airy.Ai x * Airy.Bi x) by ring, abs_mul,
      mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK x) (abs_nonneg _)
  · obtain ⟨L, hL⟩ := hL
    exact ⟨L, hL.congr fun R => by congr 1; funext t; ring⟩
  · refine tendsto_regularized_sq_bi.congr fun ε => ?_
    push_cast; rfl

end Azurite.DLMF
