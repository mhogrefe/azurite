/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Stieltjes
public import Azurite.Texts.DLMF.Chapter9.Section7Rot

@[expose] public section

/-!
# §9.7(iii): the sign statements for (9.7.9), (9.7.10)

For `x > 0` put `ξ = ⅔x^{3/2}`, `θ = ξ − π/4` and `P + iQ = 2√π z^{1/4}e^{ζ}Ai(z)` at
`z = xe^{πi/3}` (`ζ = iξ`). Then (9.2.12, 9.2.10)

  `√π x^{1/4} Ai(−x) = cos θ · P + sin θ · Q`,   `√π x^{1/4} Bi(−x) = −sin θ · P + cos θ · Q`,

and by the Stieltjes representation (`Section7Stieltjes`)
`P = ∫₀^∞ g(y) ξ²/(ξ² + y⁴) dy`, `Q = ∫₀^∞ g(y) ξy²/(ξ² + y⁴) dy`; expanding geometrically,
the error after `n` terms of `P ∼ ∑ (−1)^k u_{2k}/ξ^{2k}` and of `Q ∼ ∑ (−1)^k u_{2k+1}/ξ^{2k+1}`
is bounded in magnitude by the first neglected term and has its sign.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `z = x e^{±πi/3}` -/

theorem airyZeta_rot_pi_third {x : ℝ} (hx : 0 < x) :
    airyZeta ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) = (airyXi x : ℂ) * I := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [airyZeta_rot hx0 (by rw [arg_ofReal_of_nonneg hx.le]; linarith [Real.pi_pos])
    (by rw [arg_ofReal_of_nonneg hx.le]; linarith [Real.pi_pos]), airyZeta_ofReal hx,
    show (3 / 2 : ℂ) * ((π / 3 : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    cexp_pi_div_two_I]

theorem cpow_quarter_rot_pi_third {x : ℝ} (hx : 0 < x) {a : ℝ} (ha1 : -π < a) (ha2 : a ≤ π) :
    ((x : ℂ) * cexp ((a : ℂ) * I)) ^ (1 / 4 : ℂ) =
      ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (((a / 4 : ℝ) : ℂ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [cpow_rot hx0 (by rw [arg_ofReal_of_nonneg hx.le]; linarith)
    (by rw [arg_ofReal_of_nonneg hx.le]; linarith), ofReal_cpow hx.le]
  push_cast; ring_nf

/-- `P + iQ = 2√π z^{1/4} e^{ζ} Ai(z)`, `z = x e^{πi/3}`. -/
noncomputable def airyNegF (x : ℝ) : ℂ := airyAiRem 0 ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I))

/-- `P(ξ)` of 9.7.9–9.7.10. -/
noncomputable def airyNegP (x : ℝ) : ℝ := (airyNegF x).re

/-- `Q(ξ)` of 9.7.9–9.7.10. -/
noncomputable def airyNegQ (x : ℝ) : ℝ := (airyNegF x).im

theorem airyNegF_eq {x : ℝ} (hx : 0 < x) :
    airyNegF x = 2 * Real.sqrt π * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      cexp (((π / 12 : ℝ) : ℂ) * I) * cexp ((airyXi x : ℂ) * I) *
      airyAi ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) := by
  rw [airyNegF, airyAiRem, airyZeta_rot_pi_third hx,
    cpow_quarter_rot_pi_third hx (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
  rw [show (π / 3 / 4 : ℝ) = π / 12 by ring]; ring

theorem conj_airyNegF {x : ℝ} (hx : 0 < x) :
    conj (airyNegF x) = 2 * Real.sqrt π * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      cexp (((-(π / 12) : ℝ) : ℂ) * I) * cexp (-((airyXi x : ℂ) * I)) *
      airyAi ((x : ℂ) * cexp (((-(π / 3)) : ℝ) * I)) := by
  rw [airyNegF_eq hx]
  have hz : conj ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) =
      (x : ℂ) * cexp (((-(π / 3)) : ℝ) * I) := by
    rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
    congr 2; push_cast; ring
  simp only [map_mul, map_ofNat, conj_ofReal, ← Complex.exp_conj, conj_I,
    ← airyAi_conj, hz]
  congr 3 <;> congr 1 <;> simp

theorem cexp_rot_id1 (ξ : ℝ) :
    -cexp (-(2 * π * I / 3)) = cexp (-(((ξ - π / 4 : ℝ) : ℂ) * I)) *
      (cexp (((π / 12 : ℝ) : ℂ) * I) * cexp ((ξ : ℂ) * I)) := by
  rw [← Complex.exp_add, ← Complex.exp_add,
    show -(2 * π * I / 3) = (π / 3 : ℂ) * I + -(π * I) by ring, Complex.exp_add,
    exp_neg_pi_mul_I]
  rw [show -(((ξ - π / 4 : ℝ) : ℂ) * I) + ((((π / 12 : ℝ) : ℂ) * I) + (ξ : ℂ) * I) =
    (π / 3 : ℂ) * I by push_cast; ring]
  ring

theorem cexp_rot_id2 (ξ : ℝ) :
    -cexp (2 * π * I / 3) = cexp ((((ξ - π / 4 : ℝ) : ℂ) * I)) *
      (cexp ((((-(π / 12)) : ℝ) : ℂ) * I) * cexp (-((ξ : ℂ) * I))) := by
  rw [← Complex.exp_add, ← Complex.exp_add,
    show (2 * π * I / 3) = -((π / 3 : ℂ) * I) + π * I by ring, Complex.exp_add,
    exp_pi_mul_I]
  rw [show (((ξ - π / 4 : ℝ) : ℂ) * I) + (((((-(π / 12)) : ℝ) : ℂ) * I) + -((ξ : ℂ) * I)) =
    -((π / 3 : ℂ) * I) by push_cast; ring]
  ring

theorem neg_rot_eq_pos {x : ℝ} :
    -(x : ℂ) * cexp (-(2 * π * I / 3)) = (x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I) := by
  rw [show -(2 * π * I / 3) = ((π / 3 : ℝ) : ℂ) * I + -(π * I) by push_cast; ring,
    Complex.exp_add, exp_neg_pi_mul_I]; ring

theorem neg_rot_eq_neg {x : ℝ} :
    -(x : ℂ) * cexp (2 * π * I / 3) = (x : ℂ) * cexp (((-(π / 3)) : ℝ) * I) := by
  rw [show (2 * π * I / 3) = (((-(π / 3)) : ℝ) : ℂ) * I + π * I by push_cast; ring,
    Complex.exp_add, exp_pi_mul_I]; ring

/-- `2√π x^{1/4} Ai(−x) = e^{−iθ}(P + iQ) + e^{iθ}(P − iQ)`. -/
theorem two_sqrt_pi_airyAi_neg {x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt π * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * airyAi (-(x : ℂ)) =
      cexp (-(((airyXi x - π / 4 : ℝ) : ℂ) * I)) * airyNegF x +
        cexp ((((airyXi x - π / 4 : ℝ) : ℂ) * I)) * conj (airyNegF x) := by
  have h := dlmf_9_2_12 (-(x : ℂ))
  rw [neg_rot_eq_pos, neg_rot_eq_neg] at h
  rw [conj_airyNegF hx, airyNegF_eq hx]
  have h1 := cexp_rot_id1 (airyXi x)
  have h2 := cexp_rot_id2 (airyXi x)
  generalize airyAi ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) = A at *
  generalize airyAi ((x : ℂ) * cexp (((-(π / 3)) : ℝ) * I)) = B at *
  linear_combination (2 * (Real.sqrt π : ℂ) * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ)) * h +
    (2 * (Real.sqrt π : ℂ) * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * A) * h1 +
    (2 * (Real.sqrt π : ℂ) * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * B) * h2

/-- `2√π x^{1/4} Bi(−x) = −i e^{−iθ}(P + iQ) + i e^{iθ}(P − iQ)`. -/
theorem two_sqrt_pi_airyBi_neg {x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt π * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * airyBi (-(x : ℂ)) =
      -I * cexp (-(((airyXi x - π / 4 : ℝ) : ℂ) * I)) * airyNegF x +
        I * cexp ((((airyXi x - π / 4 : ℝ) : ℂ) * I)) * conj (airyNegF x) := by
  have h := dlmf_9_2_10 (-(x : ℂ))
  rw [neg_rot_eq_pos, neg_rot_eq_neg] at h
  rw [conj_airyNegF hx, airyNegF_eq hx, h]
  have e1 : cexp (-(π * I / 6)) = -I * cexp (-(((airyXi x - π / 4 : ℝ) : ℂ) * I)) *
      (cexp (((π / 12 : ℝ) : ℂ) * I) * cexp ((airyXi x : ℂ) * I)) := by
    rw [show -I = cexp (((-(π / 2)) : ℝ) * I) by rw [cexp_neg_pi_div_two_I]]
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (π * I / 6) = cexp (((π / 2 : ℝ) : ℂ) * I) *
      cexp ((((airyXi x - π / 4 : ℝ) : ℂ) * I)) *
      (cexp ((((-(π / 12)) : ℝ) : ℂ) * I) * cexp (-((airyXi x : ℂ) * I))) := by
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  rw [cexp_pi_div_two_I] at e2
  rw [e1, e2]
  ring

theorem cexp_neg_real_mul_I (t : ℝ) :
    cexp (-((t : ℂ) * I)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * I := by
  rw [show -((t : ℂ) * I) = ((-t : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring

theorem cexp_real_mul_I (t : ℝ) :
    cexp ((t : ℂ) * I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- **DLMF 9.7.9, the modulus-free form**: `√π x^{1/4} Ai(−x) = cos θ · P + sin θ · Q`. -/
theorem airyAi_neg_eq_PQ {x : ℝ} (hx : 0 < x) :
    Real.sqrt π * x ^ (1 / 4 : ℝ) * Airy.Ai (-x) =
      Real.cos (airyXi x - π / 4) * airyNegP x + Real.sin (airyXi x - π / 4) * airyNegQ x := by
  have h := two_sqrt_pi_airyAi_neg hx
  rw [cexp_neg_real_mul_I, cexp_real_mul_I, ← re_add_im (airyNegF x), map_add, conj_ofReal,
    map_mul, conj_ofReal, conj_I, ← ofReal_neg, airyAi_ofReal] at h
  have h' := congrArg re h
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, add_re, sub_im, add_im,
    neg_re, neg_im, re_ofNat, im_ofNat] at h'
  rw [airyNegP, airyNegQ]
  nlinarith [h']

/-- **DLMF 9.7.10, the modulus-free form**: `√π x^{1/4} Bi(−x) = −sin θ · P + cos θ · Q`. -/
theorem airyBi_neg_eq_PQ {x : ℝ} (hx : 0 < x) :
    Real.sqrt π * x ^ (1 / 4 : ℝ) * Airy.Bi (-x) =
      -Real.sin (airyXi x - π / 4) * airyNegP x + Real.cos (airyXi x - π / 4) * airyNegQ x := by
  have h := two_sqrt_pi_airyBi_neg hx
  rw [cexp_neg_real_mul_I, cexp_real_mul_I, ← re_add_im (airyNegF x), map_add, conj_ofReal,
    map_mul, conj_ofReal, conj_I, ← ofReal_neg, airyBi_ofReal] at h
  have h' := congrArg re h
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, add_re, sub_im, add_im,
    neg_re, neg_im, re_ofNat, im_ofNat] at h'
  rw [airyNegP, airyNegQ]
  nlinarith [h']

/-! ### `P` and `Q` as integrals -/

theorem integrableOn_airySG_mul_bdd {k : ℕ} {b : ℝ → ℝ} (hb : ContinuousOn b (Ioi 0))
    (h0 : ∀ y, 0 < y → 0 ≤ b y) (h1 : ∀ y, 0 < y → b y ≤ 1) :
    IntegrableOn (fun y : ℝ => y ^ (2 * k) * airySG y * b y) (Ioi 0) := by
  refine (integrableOn_pow_mul_airySG k).mono' (((continuous_pow _).continuousOn.mul
    continuousOn_airySG).mul hb |>.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy' : (0 : ℝ) < y := hy
  have hg := airySG_nonneg hy'.le
  have hn : 0 ≤ y ^ (2 * k) * airySG y := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hn (h0 y hy'))]
  exact mul_le_of_le_one_right hn (h1 y hy')

theorem airyNegF_eq_integral {x : ℝ} (hx : 0 < x) :
    airyNegF x = ((∫ y in Ioi (0 : ℝ), airySG y * (airyXi x ^ 2 / (airyXi x ^ 2 + y ^ 4)) : ℝ) : ℂ) +
      ((∫ y in Ioi (0 : ℝ), airySG y * (airyXi x * y ^ 2 / (airyXi x ^ 2 + y ^ 4)) : ℝ) : ℂ) * I := by
  set ξ := airyXi x with hξdef
  have hξ : 0 < ξ := airyXi_pos hx
  have hz0 : (x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _)
  have harg : |arg ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I))| < 2 * π / 3 := by
    rw [airy_arg_rot (ofReal_ne_zero.2 hx.ne') (by rw [arg_ofReal_of_nonneg hx.le]; linarith
      [Real.pi_pos]) (by rw [arg_ofReal_of_nonneg hx.le]; linarith [Real.pi_pos]),
      arg_ofReal_of_nonneg hx.le, zero_add, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  have hP : IntegrableOn (fun y : ℝ => airySG y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) (Ioi 0) := by
    have := integrableOn_airySG_mul_bdd (k := 0) (b := fun y => ξ ^ 2 / (ξ ^ 2 + y ^ 4))
      (by fun_prop (disch := intro y _; positivity)) (fun y _ => by positivity)
      (fun y _ => by rw [div_le_one (by positivity)]; nlinarith [pow_nonneg (le_of_lt ‹0 < y›) 4])
    exact this.congr_fun (fun y _ => by ring) measurableSet_Ioi
  have hQ : IntegrableOn (fun y : ℝ => airySG y * (ξ * y ^ 2 / (ξ ^ 2 + y ^ 4))) (Ioi 0) := by
    have := integrableOn_airySG_mul_bdd (k := 0) (b := fun y => ξ * y ^ 2 / (ξ ^ 2 + y ^ 4))
      (by fun_prop (disch := intro y _; positivity)) (fun y _ => by positivity)
      (fun y _ => by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (ξ - y ^ 2), sq_nonneg ξ])
    exact this.congr_fun (fun y _ => by ring) measurableSet_Ioi
  have hint : airyNegF x = ∫ y in Ioi (0 : ℝ), (((airySG y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4)) : ℝ) : ℂ) +
      ((airySG y * (ξ * y ^ 2 / (ξ ^ 2 + y ^ 4)) : ℝ) : ℂ) * I) := by
    rw [airyNegF, airyAiRem_eq_airySJ hz0 harg 0, airyZeta_rot_pi_third hx, ← hξdef, airySJ]
    simp only [pow_zero, div_one, one_mul, mul_zero]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have hd : (ξ : ℂ) * I + (y : ℂ) ^ 2 ≠ 0 := fun h => by
      have := congrArg im h; simp [← ofReal_pow] at this; linarith
    have hd2 : ((ξ ^ 2 + y ^ 4 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    push_cast at hd2 ⊢
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hi1 : Integrable (fun y : ℝ => ((airySG y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4)) : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := hP.ofReal
  have hi2 : Integrable (fun y : ℝ => ((airySG y * (ξ * y ^ 2 / (ξ ^ 2 + y ^ 4)) : ℝ) : ℂ) * I)
      (volume.restrict (Ioi 0)) := (hQ.ofReal (𝕜 := ℂ)).mul_const I
  rw [hint, integral_add hi1 hi2,
    MeasureTheory.integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

theorem airyNegP_eq {x : ℝ} (hx : 0 < x) :
    airyNegP x = ∫ y in Ioi (0 : ℝ), airySG y * (airyXi x ^ 2 / (airyXi x ^ 2 + y ^ 4)) := by
  rw [airyNegP, airyNegF_eq_integral hx]; simp

theorem airyNegQ_eq {x : ℝ} (hx : 0 < x) :
    airyNegQ x = ∫ y in Ioi (0 : ℝ), airySG y * (airyXi x * y ^ 2 / (airyXi x ^ 2 + y ^ 4)) := by
  rw [airyNegQ, airyNegF_eq_integral hx]; simp

/-! ### The remainders of `P` and `Q` -/

theorem geom_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) :
    a / (a + b) = ∑ k ∈ Finset.range n, (-1) ^ k * (b / a) ^ k +
      (-1) ^ n * (b / a) ^ n * (a / (a + b)) := by
  have hab : 0 < a + b := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    conv_lhs => rw [ih]
    have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    field_simp
    linear_combination (b * b ^ n * a⁻¹ ^ n * (-1) ^ n) * hai

/-- `∫₀^∞ y^{2m} g(y) ξ²/(ξ² + y⁴) dy`. -/
noncomputable def airyNegI (m : ℕ) (ξ : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (2 * m) * airySG y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))

theorem integrableOn_airyNegI {ξ : ℝ} (hξ : 0 < ξ) (m : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * m) * airySG y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) (Ioi 0) :=
  integrableOn_airySG_mul_bdd (by fun_prop (disch := intro y _; positivity))
    (fun y _ => by positivity)
    (fun y hy => by rw [div_le_one (by positivity)]; nlinarith [pow_nonneg hy.le 4])

theorem airyNegI_nonneg {ξ : ℝ} (hξ : 0 < ξ) (m : ℕ) : 0 ≤ airyNegI m ξ :=
  setIntegral_nonneg measurableSet_Ioi fun y hy => by
    have hy' : (0 : ℝ) < y := hy
    have := airySG_nonneg hy'.le
    positivity

theorem airyNegI_le {ξ : ℝ} (hξ : 0 < ξ) (m : ℕ) : airyNegI m ξ ≤ airyU m := by
  rw [← airySMom_eq, airySMom]
  refine setIntegral_mono_on (integrableOn_airyNegI hξ m) (integrableOn_pow_mul_airySG m)
    measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  have hn : 0 ≤ y ^ (2 * m) * airySG y := mul_nonneg (by positivity) (airySG_nonneg hy'.le)
  exact mul_le_of_le_one_right hn (by rw [div_le_one (by positivity)]; nlinarith [pow_nonneg hy'.le 4])

/-- `I_j = ∑_{k<n} (−1)^k u_{2k+j}/ξ^{2k} + (−1)^n I_{2n+j}/ξ^{2n}`. -/
theorem airyNegI_expand {ξ : ℝ} (hξ : 0 < ξ) (j n : ℕ) :
    airyNegI j ξ = ∑ k ∈ Finset.range n, (-1) ^ k * airyU (2 * k + j) / ξ ^ (2 * k) +
      (-1) ^ n / ξ ^ (2 * n) * airyNegI (2 * n + j) ξ := by
  have hpt : ∀ y : ℝ, y ^ (2 * j) * airySG y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4)) =
      ∑ k ∈ Finset.range n, (-1) ^ k / ξ ^ (2 * k) * (y ^ (2 * (2 * k + j)) * airySG y) +
        (-1) ^ n / ξ ^ (2 * n) * (y ^ (2 * (2 * n + j)) * airySG y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) :=
    fun y => by
      conv_lhs => rw [geom_div (by positivity : (0 : ℝ) < ξ ^ 2) (by positivity : (0 : ℝ) ≤ y ^ 4) n]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_pow, ← pow_mul, ← pow_mul]
        field_simp
        ring
      · rw [div_pow, ← pow_mul, ← pow_mul]
        field_simp
        ring
  rw [airyNegI]
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_airySG (2 * k + j)).const_mul _)
      ((integrableOn_airyNegI hξ (2 * n + j)).const_mul _),
    integral_finsetSum _ fun k _ => (integrableOn_pow_mul_airySG (2 * k + j)).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [← airyNegI]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← airySMom, airySMom_eq]; ring

/-- **§9.7(iii) for (9.7.9)–(9.7.10), the series `P`**: for `x > 0` and every `n`, the error in
`P ∼ ∑ (−1)^k u_{2k}/ξ^{2k}` after `n` terms has the sign of the first neglected term
`(−1)ⁿ u_{2n}/ξ^{2n}` and is bounded by it in magnitude. -/
theorem dlmf_9_7_iii_P {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ (-1) ^ n * (airyNegP x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyU (2 * k) / airyXi x ^ (2 * k)) ∧
      (-1) ^ n * (airyNegP x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyU (2 * k) / airyXi x ^ (2 * k)) ≤ airyU (2 * n) / airyXi x ^ (2 * n) := by
  have hξ := airyXi_pos hx
  have hP : airyNegP x = airyNegI 0 (airyXi x) := by
    rw [airyNegP_eq hx, airyNegI]; congr 1; ext y; ring
  have he := airyNegI_expand hξ 0 n
  simp only [add_zero] at he
  rw [hP, he, add_sub_cancel_left]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hr : (-1) ^ n * ((-1) ^ n / airyXi x ^ (2 * n) * airyNegI (2 * n) (airyXi x)) =
      airyNegI (2 * n) (airyXi x) / airyXi x ^ (2 * n) := by
    field_simp; linear_combination airyNegI (2 * n) (airyXi x) * hsq
  rw [hr]
  exact ⟨div_nonneg (airyNegI_nonneg hξ _) (by positivity),
    div_le_div_of_nonneg_right (airyNegI_le hξ _) (by positivity)⟩

/-- **§9.7(iii) for (9.7.9)–(9.7.10), the series `Q`**: the error in
`Q ∼ ∑ (−1)^k u_{2k+1}/ξ^{2k+1}` after `n` terms has the sign of the first neglected term
`(−1)ⁿ u_{2n+1}/ξ^{2n+1}` and is bounded by it in magnitude. -/
theorem dlmf_9_7_iii_Q {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ (-1) ^ n * (airyNegQ x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyU (2 * k + 1) / airyXi x ^ (2 * k + 1)) ∧
      (-1) ^ n * (airyNegQ x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyU (2 * k + 1) / airyXi x ^ (2 * k + 1)) ≤
        airyU (2 * n + 1) / airyXi x ^ (2 * n + 1) := by
  have hξ := airyXi_pos hx
  have hQ : airyNegQ x = airyNegI 1 (airyXi x) / airyXi x := by
    rw [airyNegQ_eq hx, airyNegI, ← integral_div]; congr 1; ext y; field_simp
  have he := airyNegI_expand hξ 1 n
  rw [hQ, he]
  have hs : (∑ k ∈ Finset.range n, (-1) ^ k * airyU (2 * k + 1) / airyXi x ^ (2 * k) +
      (-1) ^ n / airyXi x ^ (2 * n) * airyNegI (2 * n + 1) (airyXi x)) / airyXi x -
      ∑ k ∈ Finset.range n, (-1) ^ k * airyU (2 * k + 1) / airyXi x ^ (2 * k + 1) =
      (-1) ^ n / airyXi x ^ (2 * n + 1) * airyNegI (2 * n + 1) (airyXi x) := by
    rw [add_div, Finset.sum_div, add_sub_right_comm, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_zero fun k _ => by rw [pow_succ]; field_simp; ring, zero_add, pow_succ]
    field_simp
  rw [hs]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hr : (-1) ^ n * ((-1) ^ n / airyXi x ^ (2 * n + 1) * airyNegI (2 * n + 1) (airyXi x)) =
      airyNegI (2 * n + 1) (airyXi x) / airyXi x ^ (2 * n + 1) := by
    field_simp; linear_combination airyNegI (2 * n + 1) (airyXi x) * hsq
  rw [hr]
  exact ⟨div_nonneg (airyNegI_nonneg hξ _) (by positivity),
    div_le_div_of_nonneg_right (airyNegI_le hξ _) (by positivity)⟩

end Azurite.DLMF
