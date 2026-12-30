/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesNeg
public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesD

@[expose] public section

/-!
# §9.7(iii): the sign statements for (9.7.11), (9.7.12)

For `x > 0`, `P̃ + iQ̃ = −2√π z^{−1/4} e^{ζ} Ai′(z)` at `z = xe^{πi/3}` (`ζ = iξ`). Then

  `√π x^{−1/4} Ai′(−x) = sin θ · P̃ − cos θ · Q̃`,   `√π x^{−1/4} Bi′(−x) = cos θ · P̃ + sin θ · Q̃`,

and `P̃ = 1 + ∫ w̃ y²/(ξ² + y⁴)`, `Q̃ = −ξ ∫ w̃/(ξ² + y⁴)`, so the errors in
`P̃ ∼ ∑ (−1)^k v_{2k}/ξ^{2k}` (after `n ≥ 1` terms) and `Q̃ ∼ ∑ (−1)^k v_{2k+1}/ξ^{2k+1}` are
bounded by the first neglected term and have its sign.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Differentiated connection formulas -/

theorem dlmf_9_2_12_deriv (z : ℂ) :
    airyAiD z + cexp (-(2 * π * I / 3)) ^ 2 * airyAiD (z * cexp (-(2 * π * I / 3))) +
      cexp (2 * π * I / 3) ^ 2 * airyAiD (z * cexp (2 * π * I / 3)) = 0 := by
  set c := cexp (-(2 * π * I / 3))
  set d := cexp (2 * π * I / 3)
  have h1 : HasDerivAt (fun w => airyAi w + c * airyAi (w * c) + d * airyAi (w * d))
      (airyAiD z + c * (airyAiD (z * c) * c) + d * (airyAiD (z * d) * d)) z := by
    have hc := (hasDerivAt_airyAi (z * c)).comp z (hasDerivAt_mul_const c)
    have hd := (hasDerivAt_airyAi (z * d)).comp z (hasDerivAt_mul_const d)
    exact ((hasDerivAt_airyAi z).add (hc.const_mul c)).add (hd.const_mul d)
  have he : (fun w => airyAi w + c * airyAi (w * c) + d * airyAi (w * d)) = fun _ => 0 :=
    funext dlmf_9_2_12
  rw [he] at h1
  have := h1.unique (hasDerivAt_const z 0)
  linear_combination this

theorem dlmf_9_2_10_deriv (z : ℂ) :
    airyBiD z = cexp (-(π * I / 6)) * cexp (-(2 * π * I / 3)) *
        airyAiD (z * cexp (-(2 * π * I / 3))) +
      cexp (π * I / 6) * cexp (2 * π * I / 3) * airyAiD (z * cexp (2 * π * I / 3)) := by
  set c := cexp (-(2 * π * I / 3))
  set d := cexp (2 * π * I / 3)
  have h1 : HasDerivAt (fun w => cexp (-(π * I / 6)) * airyAi (w * c) +
      cexp (π * I / 6) * airyAi (w * d))
      (cexp (-(π * I / 6)) * (airyAiD (z * c) * c) + cexp (π * I / 6) * (airyAiD (z * d) * d)) z := by
    have hc := (hasDerivAt_airyAi (z * c)).comp z (hasDerivAt_mul_const c)
    have hd := (hasDerivAt_airyAi (z * d)).comp z (hasDerivAt_mul_const d)
    exact (hc.const_mul _).add (hd.const_mul _)
  have he : (fun w => cexp (-(π * I / 6)) * airyAi (w * c) + cexp (π * I / 6) * airyAi (w * d)) =
      airyBi := funext fun w => (dlmf_9_2_10 w).symm
  rw [he] at h1
  rw [← h1.unique (hasDerivAt_airyBi z)]; ring

/-! ### `P̃`, `Q̃` -/

/-- `P̃ + iQ̃ = −2√π z^{−1/4} e^{ζ} Ai′(z)`, `z = x e^{πi/3}`. -/
noncomputable def airyNegFD (x : ℝ) : ℂ := airyAiDRem 0 ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I))

noncomputable def airyNegPD (x : ℝ) : ℝ := (airyNegFD x).re
noncomputable def airyNegQD (x : ℝ) : ℝ := (airyNegFD x).im

theorem airyNegFD_eq {x : ℝ} (hx : 0 < x) :
    airyNegFD x = -(2 * Real.sqrt π * cexp ((airyXi x : ℂ) * I) /
      (((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I))) *
      airyAiD ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) := by
  rw [airyNegFD, airyAiDRem, airyZeta_rot_pi_third hx,
    cpow_quarter_rot_pi_third hx (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
  rw [show (π / 3 / 4 : ℝ) = π / 12 by ring]

theorem conj_airyNegFD {x : ℝ} (hx : 0 < x) :
    conj (airyNegFD x) = -(2 * Real.sqrt π * cexp (-((airyXi x : ℂ) * I)) /
      (((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (((-(π / 12) : ℝ) : ℂ) * I))) *
      airyAiD ((x : ℂ) * cexp (((-(π / 3)) : ℝ) * I)) := by
  rw [airyNegFD_eq hx]
  have hz : conj ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) =
      (x : ℂ) * cexp (((-(π / 3)) : ℝ) * I) := by
    rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
    congr 2; push_cast; ring
  simp only [map_mul, map_neg, map_div₀, map_ofNat, conj_ofReal, ← Complex.exp_conj, conj_I,
    ← airyAiD_conj, hz]
  congr 3 <;> congr 1 <;> push_cast <;> ring_nf

theorem cexp_two_pi_shift (w : ℂ) : cexp (w - 2 * π * I) = cexp w := by
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- `2√π Ai′(−x) = x^{1/4}(i e^{−iθ}(P̃ + iQ̃) − i e^{iθ}(P̃ − iQ̃))`. -/
theorem two_sqrt_pi_airyAiD_neg {x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt π * airyAiD (-(x : ℂ)) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (I * cexp (-(((airyXi x - π / 4 : ℝ) : ℂ) * I)) * airyNegFD x -
        I * cexp ((((airyXi x - π / 4 : ℝ) : ℂ) * I)) * conj (airyNegFD x)) := by
  have h := dlmf_9_2_12_deriv (-(x : ℂ))
  rw [neg_rot_eq_pos, neg_rot_eq_neg] at h
  rw [conj_airyNegFD hx, airyNegFD_eq hx]
  have hX : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  set θ := airyXi x - π / 4 with hθ
  have k1 : cexp (-(2 * π * I / 3)) ^ 2 * cexp (((π / 12 : ℝ) : ℂ) * I) =
      cexp (((π / 2 : ℝ) : ℂ) * I) * cexp (-((θ : ℂ) * I)) * cexp ((airyXi x : ℂ) * I) := by
    rw [← Complex.exp_natCast_mul]
    simp only [← Complex.exp_add]
    conv_rhs => rw [← cexp_two_pi_shift]
    congr 1; rw [hθ]; push_cast; ring
  have k2 : cexp (2 * π * I / 3) ^ 2 * cexp (((-(π / 12) : ℝ) : ℂ) * I) =
      cexp (((-(π / 2) : ℝ) : ℂ) * I) * cexp (((θ : ℂ) * I)) * cexp (-((airyXi x : ℂ) * I)) := by
    rw [← Complex.exp_natCast_mul]
    simp only [← Complex.exp_add]
    conv_lhs => rw [← cexp_two_pi_shift]
    congr 1; rw [hθ]; push_cast; ring
  rw [cexp_pi_div_two_I] at k1
  rw [cexp_neg_pi_div_two_I] at k2
  have hQ : cexp (((π / 12 : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hQ' : cexp (((-(π / 12)) : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  generalize airyAiD ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) = A at *
  generalize airyAiD ((x : ℂ) * cexp (((-(π / 3)) : ℝ) * I)) = B at *
  generalize cexp (((π / 12 : ℝ) : ℂ) * I) = Q at *
  generalize cexp (((-(π / 12)) : ℝ) * I) = Q' at *
  generalize cexp (-(2 * π * I / 3)) = c at *
  generalize cexp (2 * π * I / 3) = d at *
  generalize cexp (-((θ : ℂ) * I)) = T1 at *
  generalize cexp (((θ : ℂ) * I)) = T2 at *
  generalize cexp ((airyXi x : ℂ) * I) = E at *
  generalize cexp (-((airyXi x : ℂ) * I)) = E' at *
  generalize ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) = X at *
  field_simp
  linear_combination (Q * Q') * h - (A * Q') * k1 - (B * Q) * k2

/-- `2√π Bi′(−x) = x^{1/4}(e^{−iθ}(P̃ + iQ̃) + e^{iθ}(P̃ − iQ̃))`. -/
theorem two_sqrt_pi_airyBiD_neg {x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt π * airyBiD (-(x : ℂ)) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (cexp (-(((airyXi x - π / 4 : ℝ) : ℂ) * I)) * airyNegFD x +
        cexp ((((airyXi x - π / 4 : ℝ) : ℂ) * I)) * conj (airyNegFD x)) := by
  have h := dlmf_9_2_10_deriv (-(x : ℂ))
  rw [neg_rot_eq_pos, neg_rot_eq_neg] at h
  rw [conj_airyNegFD hx, airyNegFD_eq hx]
  have hX : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  set θ := airyXi x - π / 4 with hθ
  have k1 : cexp (-(π * I / 6)) * cexp (-(2 * π * I / 3)) * cexp (((π / 12 : ℝ) : ℂ) * I) =
      cexp (π * I) * cexp (-((θ : ℂ) * I)) * cexp ((airyXi x : ℂ) * I) := by
    simp only [← Complex.exp_add]
    conv_rhs => rw [← cexp_two_pi_shift]
    congr 1; rw [hθ]; push_cast; ring
  have k2 : cexp (π * I / 6) * cexp (2 * π * I / 3) * cexp (((-(π / 12) : ℝ) : ℂ) * I) =
      cexp (π * I) * cexp (((θ : ℂ) * I)) * cexp (-((airyXi x : ℂ) * I)) := by
    simp only [← Complex.exp_add]
    congr 1; rw [hθ]; push_cast; ring
  rw [exp_pi_mul_I] at k1 k2
  have hQ : cexp (((π / 12 : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hQ' : cexp (((-(π / 12)) : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  rw [h]
  generalize airyAiD ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) = A at *
  generalize airyAiD ((x : ℂ) * cexp (((-(π / 3)) : ℝ) * I)) = B at *
  generalize cexp (((π / 12 : ℝ) : ℂ) * I) = Q at *
  generalize cexp (((-(π / 12)) : ℝ) * I) = Q' at *
  generalize cexp (-(2 * π * I / 3)) = c at *
  generalize cexp (2 * π * I / 3) = d at *
  generalize cexp (-(π * I / 6)) = p at *
  generalize cexp (π * I / 6) = p' at *
  generalize cexp (-((θ : ℂ) * I)) = T1 at *
  generalize cexp (((θ : ℂ) * I)) = T2 at *
  generalize cexp ((airyXi x : ℂ) * I) = E at *
  generalize cexp (-((airyXi x : ℂ) * I)) = E' at *
  generalize ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) = X at *
  field_simp
  linear_combination (A * Q') * k1 + (B * Q) * k2

/-- **DLMF 9.7.11, the modulus-free form**: `√π Ai′(−x) = x^{1/4}(sin θ · P̃ − cos θ · Q̃)`. -/
theorem airyAiD_neg_eq_PQ {x : ℝ} (hx : 0 < x) :
    Real.sqrt π * Airy.AiD (-x) = x ^ (1 / 4 : ℝ) *
      (Real.sin (airyXi x - π / 4) * airyNegPD x - Real.cos (airyXi x - π / 4) * airyNegQD x) := by
  have h := two_sqrt_pi_airyAiD_neg hx
  rw [cexp_neg_real_mul_I, cexp_real_mul_I, ← re_add_im (airyNegFD x), map_add, conj_ofReal,
    map_mul, conj_ofReal, conj_I, ← ofReal_neg, airyAiD_ofReal] at h
  have h' := congrArg re h
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, add_re, sub_im, add_im,
    neg_re, neg_im, re_ofNat, im_ofNat] at h'
  rw [airyNegPD, airyNegQD]
  nlinarith [h']

/-- **DLMF 9.7.12, the modulus-free form**: `√π Bi′(−x) = x^{1/4}(cos θ · P̃ + sin θ · Q̃)`. -/
theorem airyBiD_neg_eq_PQ {x : ℝ} (hx : 0 < x) :
    Real.sqrt π * Airy.BiD (-x) = x ^ (1 / 4 : ℝ) *
      (Real.cos (airyXi x - π / 4) * airyNegPD x + Real.sin (airyXi x - π / 4) * airyNegQD x) := by
  have h := two_sqrt_pi_airyBiD_neg hx
  rw [cexp_neg_real_mul_I, cexp_real_mul_I, ← re_add_im (airyNegFD x), map_add, conj_ofReal,
    map_mul, conj_ofReal, conj_I, ← ofReal_neg, airyBiD_ofReal] at h
  have h' := congrArg re h
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, add_re, sub_im, add_im,
    neg_re, neg_im, re_ofNat, im_ofNat] at h'
  rw [airyNegPD, airyNegQD]
  nlinarith [h']

/-! ### `P̃` and `Q̃` as integrals -/

/-- `∫₀^∞ y^{2m} w̃(y) ξ²/(ξ² + y⁴) dy`. -/
noncomputable def airyNegID (m : ℕ) (ξ : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (2 * m) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))

theorem integrableOn_airySWD_mul_bdd {k : ℕ} {b : ℝ → ℝ} (hb : ContinuousOn b (Ioi 0))
    (h0 : ∀ y, 0 < y → 0 ≤ b y) (h1 : ∀ y, 0 < y → b y ≤ 1) :
    IntegrableOn (fun y : ℝ => y ^ (2 * k) * airySWD y * b y) (Ioi 0) := by
  refine (integrableOn_pow_mul_airySWD k).mono' (((continuous_pow _).mul
    continuous_airySWD).continuousOn.mul hb |>.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy' : (0 : ℝ) < y := hy
  have hn : 0 ≤ y ^ (2 * k) * airySWD y := mul_nonneg (by positivity) (airySWD_nonneg hy'.le)
  rw [Real.norm_of_nonneg (mul_nonneg hn (h0 y hy'))]
  exact mul_le_of_le_one_right hn (h1 y hy')

theorem integrableOn_airyNegID {ξ : ℝ} (hξ : 0 < ξ) (m : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * m) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) (Ioi 0) :=
  integrableOn_airySWD_mul_bdd (by fun_prop (disch := intro y _; positivity))
    (fun y _ => by positivity)
    (fun y hy => by rw [div_le_one (by positivity)]; nlinarith [pow_nonneg hy.le 4])

theorem airyNegID_nonneg {ξ : ℝ} (hξ : 0 < ξ) (m : ℕ) : 0 ≤ airyNegID m ξ :=
  setIntegral_nonneg measurableSet_Ioi fun y hy => by
    have hy' : (0 : ℝ) < y := hy
    have := airySWD_nonneg hy'.le
    positivity

theorem airyNegID_le {ξ : ℝ} (hξ : 0 < ξ) (m : ℕ) : airyNegID m ξ ≤ -airyV (m + 1) := by
  rw [← airySMomD_eq, airySMomD]
  refine setIntegral_mono_on (integrableOn_airyNegID hξ m) (integrableOn_pow_mul_airySWD m)
    measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  have hn : 0 ≤ y ^ (2 * m) * airySWD y := mul_nonneg (by positivity) (airySWD_nonneg hy'.le)
  exact mul_le_of_le_one_right hn (by rw [div_le_one (by positivity)]; nlinarith [pow_nonneg hy'.le 4])

theorem airyNegID_expand {ξ : ℝ} (hξ : 0 < ξ) (j n : ℕ) :
    airyNegID j ξ = ∑ k ∈ Finset.range n, (-1) ^ k * -airyV (2 * k + j + 1) / ξ ^ (2 * k) +
      (-1) ^ n / ξ ^ (2 * n) * airyNegID (2 * n + j) ξ := by
  have hpt : ∀ y : ℝ, y ^ (2 * j) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4)) =
      ∑ k ∈ Finset.range n, (-1) ^ k / ξ ^ (2 * k) * (y ^ (2 * (2 * k + j)) * airySWD y) +
        (-1) ^ n / ξ ^ (2 * n) * (y ^ (2 * (2 * n + j)) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) :=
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
  rw [airyNegID]
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_airySWD (2 * k + j)).const_mul _)
      ((integrableOn_airyNegID hξ (2 * n + j)).const_mul _),
    integral_finsetSum _ fun k _ => (integrableOn_pow_mul_airySWD (2 * k + j)).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [← airyNegID]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← airySMomD, airySMomD_eq]; ring

theorem airyAiDRem_zero_eq (z : ℂ) : airyAiDRem 0 z = airyAiDRem 1 z + 1 := by
  simp [airyAiDRem, airyV_zero]

theorem airyNegFD_eq_integral {x : ℝ} (hx : 0 < x) :
    airyNegFD x = ((1 + airyNegID 1 (airyXi x) / airyXi x ^ 2 : ℝ) : ℂ) +
      ((-(airyNegID 0 (airyXi x) / airyXi x)) : ℝ) * I := by
  set ξ := airyXi x with hξdef
  have hξ : 0 < ξ := airyXi_pos hx
  have hz0 : (x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _)
  have harg : |arg ((x : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I))| < 2 * π / 3 := by
    rw [airy_arg_rot (ofReal_ne_zero.2 hx.ne') (by rw [arg_ofReal_of_nonneg hx.le]; linarith
      [Real.pi_pos]) (by rw [arg_ofReal_of_nonneg hx.le]; linarith [Real.pi_pos]),
      arg_ofReal_of_nonneg hx.le, zero_add, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  have hP := integrableOn_airyNegID hξ 1
  have hQ := integrableOn_airyNegID hξ 0
  have hint : airyNegFD x - 1 = ∫ y in Ioi (0 : ℝ),
      ((((y ^ (2 * 1) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) / ξ ^ 2 : ℝ) : ℂ) +
        ((-((y ^ (2 * 0) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) / ξ) : ℝ) : ℂ) * I) := by
    rw [airyNegFD, airyAiDRem_zero_eq, add_sub_cancel_right, airyAiDRem_one_repr hz0 harg,
      airyZeta_rot_pi_third hx, ← hξdef]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have hd : (ξ : ℂ) * I + (y : ℂ) ^ 2 ≠ 0 := fun h => by
      have := congrArg im h; simp [← ofReal_pow] at this; linarith
    have hd2 : ((ξ ^ 2 + y ^ 4 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have hξ0 : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ.ne'
    push_cast at hd2 ⊢
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hi1 : Integrable (fun y : ℝ => (((y ^ (2 * 1) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) /
      ξ ^ 2 : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := (hP.div_const _).ofReal
  have hi2 : Integrable (fun y : ℝ => ((-((y ^ (2 * 0) * airySWD y * (ξ ^ 2 / (ξ ^ 2 + y ^ 4))) /
      ξ) : ℝ) : ℂ) * I) (volume.restrict (Ioi 0)) := ((hQ.div_const _).neg.ofReal (𝕜 := ℂ)).mul_const I
  rw [integral_add hi1 hi2, MeasureTheory.integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_div, integral_neg, integral_div, ← airyNegID,
    ← airyNegID] at hint
  rw [← sub_add_cancel (airyNegFD x) 1, hint]
  push_cast; ring

theorem airyNegPD_eq {x : ℝ} (hx : 0 < x) :
    airyNegPD x = 1 + airyNegID 1 (airyXi x) / airyXi x ^ 2 := by
  rw [airyNegPD, airyNegFD_eq_integral hx]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    add_zero]

theorem airyNegQD_eq {x : ℝ} (hx : 0 < x) :
    airyNegQD x = -(airyNegID 0 (airyXi x) / airyXi x) := by
  rw [airyNegQD, airyNegFD_eq_integral hx]
  simp only [add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
    add_zero]

/-- **§9.7(iii) for (9.7.11)–(9.7.12), the series `P̃`**: for `x > 0` and `n ≥ 1`, the error in
`P̃ ∼ ∑ (−1)^k v_{2k}/ξ^{2k}` after `n` terms has the sign of the first neglected term
`(−1)ⁿ v_{2n}/ξ^{2n}` and is bounded by it in magnitude. -/
theorem dlmf_9_7_iii_PD {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (-1) ^ (n + 1) * (airyNegPD x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyV (2 * k) / airyXi x ^ (2 * k)) ∧
      (-1) ^ (n + 1) * (airyNegPD x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyV (2 * k) / airyXi x ^ (2 * k)) ≤ |airyV (2 * n)| / airyXi x ^ (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hξ := airyXi_pos hx
  have he := airyNegID_expand hξ 1 m
  have hv : |airyV (2 * (m + 1))| = -airyV (2 * m + 1 + 1) := by
    have := airyNegID_le hξ (2 * m + 1); have := airyNegID_nonneg hξ (2 * m + 1)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, abs_of_nonpos (by linarith)]
  rw [airyNegPD_eq hx, he, Finset.sum_range_succ', hv]
  simp only [mul_zero, pow_zero, airyV_zero, div_one, one_mul]
  have hsum : ∑ k ∈ Finset.range m, (-1) ^ k * -airyV (2 * k + 1 + 1) / airyXi x ^ (2 * k) /
      airyXi x ^ 2 = ∑ k ∈ Finset.range m, (-1) ^ (k + 1) * airyV (2 * (k + 1)) /
        airyXi x ^ (2 * (k + 1)) := by
    exact Finset.sum_congr rfl fun k _ => by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ (-1 : ℝ), pow_add]; field_simp; ring
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hr : (-1) ^ (m + 1 + 1) * (1 + (∑ k ∈ Finset.range m, (-1) ^ k * -airyV (2 * k + 1 + 1) /
      airyXi x ^ (2 * k) + (-1) ^ m / airyXi x ^ (2 * m) * airyNegID (2 * m + 1) (airyXi x)) /
        airyXi x ^ 2 - (∑ k ∈ Finset.range m, (-1) ^ (k + 1) * airyV (2 * (k + 1)) /
          airyXi x ^ (2 * (k + 1)) + 1)) =
      airyNegID (2 * m + 1) (airyXi x) / airyXi x ^ (2 * (m + 1)) := by
    rw [add_div, Finset.sum_div, hsum]
    rw [pow_succ, pow_succ, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    field_simp
    linear_combination airyNegID (2 * m + 1) (airyXi x) * hsq
  rw [hr]
  exact ⟨div_nonneg (airyNegID_nonneg hξ _) (by positivity),
    div_le_div_of_nonneg_right (by have := airyNegID_le hξ (2 * m + 1); linarith) (by positivity)⟩

/-- **§9.7(iii) for (9.7.11)–(9.7.12), the series `Q̃`**: for every `n`, the error in
`Q̃ ∼ ∑ (−1)^k v_{2k+1}/ξ^{2k+1}` after `n` terms has the sign of the first neglected term and
is bounded by it in magnitude. -/
theorem dlmf_9_7_iii_QD {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ (-1) ^ (n + 1) * (airyNegQD x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyV (2 * k + 1) / airyXi x ^ (2 * k + 1)) ∧
      (-1) ^ (n + 1) * (airyNegQD x - ∑ k ∈ Finset.range n,
        (-1) ^ k * airyV (2 * k + 1) / airyXi x ^ (2 * k + 1)) ≤
        |airyV (2 * n + 1)| / airyXi x ^ (2 * n + 1) := by
  have hξ := airyXi_pos hx
  have he := airyNegID_expand hξ 0 n
  have hv : |airyV (2 * n + 1)| = -airyV (2 * n + 0 + 1) := by
    have := airyNegID_le hξ (2 * n + 0); have := airyNegID_nonneg hξ (2 * n + 0)
    rw [abs_of_nonpos (by simp only [add_zero] at *; linarith)]
  rw [airyNegQD_eq hx, he, hv]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  set S := ∑ k ∈ Finset.range n, (-1) ^ k * -airyV (2 * k + 0 + 1) / airyXi x ^ (2 * k)
  set S' := ∑ k ∈ Finset.range n, (-1) ^ k * airyV (2 * k + 1) / airyXi x ^ (2 * k + 1)
  have hS : -(S / airyXi x) = S' := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [add_zero]; rw [pow_succ]; field_simp
  have hr : (-1) ^ (n + 1) * (-((S + (-1) ^ n / airyXi x ^ (2 * n) *
      airyNegID (2 * n + 0) (airyXi x)) / airyXi x) - S') =
      airyNegID (2 * n + 0) (airyXi x) / airyXi x ^ (2 * n + 1) := by
    rw [show -((S + (-1) ^ n / airyXi x ^ (2 * n) * airyNegID (2 * n + 0) (airyXi x)) /
      airyXi x) - S' = -((-1) ^ n / airyXi x ^ (2 * n) * airyNegID (2 * n + 0) (airyXi x) /
        airyXi x) by rw [← hS]; ring]
    rw [pow_succ, pow_succ]
    field_simp
    linear_combination airyNegID (2 * n + 0) (airyXi x) * hsq
  rw [hr]
  exact ⟨div_nonneg (airyNegID_nonneg hξ _) (by positivity),
    div_le_div_of_nonneg_right (by have := airyNegID_le hξ (2 * n + 0); linarith) (by positivity)⟩

end Azurite.DLMF
