/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section12Int
public import Azurite.Texts.DLMF.Chapter9.Section10Mellin
public import Azurite.Texts.DLMF.Chapter9.Section11Fourth
public import Azurite.Texts.DLMF.Chapter5.Section11Modulus
public import Azurite.Texts.DLMF.Chapter5.Section9Barnes
public import Azurite.Texts.DLMF.Chapter2.Section5Laplace
public import Azurite.Texts.DLMF.Chapter7.Section7Analytic

@[expose] public section

/-!
# DLMF 9.12.24: the Mellin–Barnes integral for `Hi`

For real `x > 0`, `Hi(−x) = π⁻¹ R₁(x)` with `R₁(x) = ∫₀^∞ e^{−s³/3 − xs} ds`, whose Mellin transform
is `Γ(s) 3^{−(s+2)/3} Γ((1−s)/3)` on `0 < ℜs < 1` (`mellin_airyRay`, Fubini). The transform is
integrable on vertical lines (`Γ(s)` is, and `Γ((1−s)/3)` is bounded), so Mellin inversion
(`mellinInv_mellin_eq`) gives 9.12.24 on the negative real axis after the substitution `t = −s`;
the contour is `ℜt = c`, `−1 < c < 0`, which separates the poles `t = −1, −4, …` of
`Γ(1/3 + t/3)` from the poles `t = 0, 1, …` of `Γ(−t)`.

By Stirling (5.11.9, in the explicit form `norm_Gamma_eq_mul_exp`) the gamma product decays like
`(1 + |y|) e^{−2π|y|/3}` along the contour, while `|w^t| = |w|^c e^{−y ph w}`; so the integral is
holomorphic in `w = e^{πi} z = −z` on the sector `|ph w| < 2π/3`, and the identity theorem extends
the formula there. DLMF gives no domain; `e^{πi} z` is read as `−z` with the principal branch,
which is the reading under which the integral converges (`|ph(−z)| < 2π/3`, `z ≠ 0`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The real axis: Mellin inversion -/

/-- `Hi(−t) = R₁(t)/π`. -/
theorem scorerHi_neg_eq_airyRay (t : ℂ) : scorerHi (-t) = airyRay 1 t / π := by
  rw [dlmf_9_12_20, airyRay, airyMoment, one_mul, one_div, inv_mul_eq_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [airyMomentF, pow_zero, one_mul, mul_one]
  congr 1
  ring

/-- `Hi(−x)` as a function of real `x`. -/
noncomputable def scorerNegF (x : ℝ) : ℂ := scorerHi (-(x : ℂ))

/-- The Mellin transform of `Hi(−x)`: `Γ(s) 3^{−(s+2)/3} Γ((1−s)/3) / π`. -/
noncomputable def scorerMellin (s : ℂ) : ℂ :=
  Gamma s * ((3 : ℂ) ^ (-(s + 2) / 3) * Gamma ((1 - s) / 3)) / π

theorem mellinConvergent_scorerNegF {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    MellinConvergent scorerNegF s := by
  have h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * airyRay 1 t / π) (Ioi 0) :=
    (integrableOn_mellin_airyRay h0 h1 (c := 1) (by norm_num)).div_const (π : ℂ)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [scorerNegF, scorerHi_neg_eq_airyRay, smul_eq_mul]
  ring

theorem mellin_scorerNegF {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin scorerNegF s = scorerMellin s := by
  have h := mellin_airyRay h0 h1 (c := 1) (by norm_num)
  simp only [one_cpow, mul_one, one_mul] at h
  have e : (fun t : ℝ => (t : ℂ) ^ (s - 1) • scorerNegF t) =
      fun t : ℝ => (t : ℂ) ^ (s - 1) * airyRay 1 t / π := funext fun t => by
    simp only [scorerNegF, scorerHi_neg_eq_airyRay, smul_eq_mul]; ring
  rw [mellin, e, integral_div, h, scorerMellin]

theorem continuous_scorerMellin_line {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Continuous fun y : ℝ => scorerMellin (σ + y * I) := by
  have hg1 := continuous_Gamma_vertical (σ := σ) fun n h => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hg2 : Continuous fun y : ℝ => Gamma ((1 - ((σ : ℂ) + y * I)) / 3) := by
    refine continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := Gamma)
      (continuousAt_Gamma _ fun m hm => ?_) (by fun_prop)
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hc : Continuous fun y : ℝ => (3 : ℂ) ^ (-(((σ : ℂ) + y * I) + 2) / 3) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by norm_num))
  unfold scorerMellin
  fun_prop

/-- `‖3^w‖ = 3^{ℜw}`. -/
theorem norm_three_cpow (w : ℂ) : ‖(3 : ℂ) ^ w‖ = (3 : ℝ) ^ w.re := by
  have := norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num) w
  simpa using this

theorem integrable_scorerMellin_line {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Integrable fun y : ℝ => scorerMellin (σ + y * I) := by
  have hg := (integrable_Gamma_vertical (σ := σ) fun n h => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith).norm.mul_const ((3 : ℝ) ^ (-(σ + 2) / 3) * Real.Gamma ((1 - σ) / 3) / π)
  refine hg.mono' (continuous_scorerMellin_line h0 h1).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hre : 0 < ((1 - ((σ : ℂ) + y * I)) / 3).re := by
    simp; linarith
  have hΓ := norm_Gamma_le_Gamma_re hre
  have h3 : ‖(3 : ℂ) ^ (-(((σ : ℂ) + y * I) + 2) / 3)‖ = (3 : ℝ) ^ (-(σ + 2) / 3) := by
    rw [norm_three_cpow]; congr 1; simp
  have hre' : ((1 - ((σ : ℂ) + y * I)) / 3).re = (1 - σ) / 3 := by simp
  rw [hre'] at hΓ
  rw [scorerMellin, norm_div, norm_mul, norm_mul, h3, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have h3p : (0 : ℝ) ≤ (3 : ℝ) ^ (-(σ + 2) / 3) := by positivity
  calc ‖Gamma (σ + y * I)‖ * ((3 : ℝ) ^ (-(σ + 2) / 3) * ‖Gamma ((1 - (σ + y * I)) / 3)‖) / π
      ≤ ‖Gamma (σ + y * I)‖ * ((3 : ℝ) ^ (-(σ + 2) / 3) * Real.Gamma ((1 - σ) / 3)) / π := by
        gcongr
    _ = _ := by ring

/-- **DLMF 9.12.24 on the negative real axis**, as Mellin inversion on `ℜs = σ ∈ (0, 1)`. -/
theorem scorerHi_neg_eq_mellinInv {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {x : ℝ} (hx : 0 < x) :
    scorerHi (-(x : ℂ)) = 1 / (2 * π) * ∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + y * I)) *
      scorerMellin (σ + y * I) := by
  have hconv : MellinConvergent scorerNegF (σ : ℂ) :=
    mellinConvergent_scorerNegF (by simpa using h0) (by simpa using h1)
  have hvert : VerticalIntegrable (mellin scorerNegF) σ := by
    refine (integrable_scorerMellin_line h0 h1).congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [mellin_scorerNegF (by simpa using h0) (by simpa using h1)]
  have hcont : ContinuousAt scorerNegF x :=
    (scorer_differentiable.2.continuous.comp (by fun_prop : Continuous fun x : ℝ => -(x : ℂ))).continuousAt
  have h := mellinInv_mellin_eq σ scorerNegF hx hconv hvert hcont
  rw [mellinInv] at h
  rw [← show scorerNegF x = scorerHi (-(x : ℂ)) from rfl, ← h]
  have e : ∀ y : ℝ, mellin scorerNegF (σ + y * I) = scorerMellin (σ + y * I) := fun y =>
    mellin_scorerNegF (by simpa using h0) (by simpa using h1)
  simp_rw [e, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-! ### The DLMF form on the negative real axis -/

/-- The integrand of 9.12.24 on `ℜt = c` (`t = c + iy`), with `w = e^{πi} z`. -/
noncomputable def scorerMBF (c : ℝ) (w : ℂ) (y : ℝ) : ℂ :=
  Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) * Gamma (-((c : ℂ) + y * I)) *
    ((3 : ℂ) ^ ((1 : ℂ) / 3) * w) ^ ((c : ℂ) + y * I)

/-- `3^{1/3}` is a positive real. -/
theorem three_cpow_third : (3 : ℂ) ^ ((1 : ℂ) / 3) = (((3 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
  rw [ofReal_cpow (by norm_num)]; push_cast; rfl

theorem three_rpow_third_pos : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity

/-- `(3^{1/3})^t = 3^{t/3}`. -/
theorem three_cpow_third_cpow (t : ℂ) : ((3 : ℂ) ^ ((1 : ℂ) / 3)) ^ t = (3 : ℂ) ^ (t / 3) := by
  rw [← cpow_mul]
  · ring_nf
  · have : (Complex.log 3 * (1 / 3)).im = 0 := by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num)]
      simp only [one_div, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      norm_num
    rw [this]; linarith [Real.pi_pos]
  · have : (Complex.log 3 * (1 / 3)).im = 0 := by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num)]
      simp only [one_div, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      norm_num
    rw [this]; exact Real.pi_pos.le

/-- `(3^{1/3} w)^t = 3^{t/3} w^t`. -/
theorem three_third_mul_cpow {w : ℂ} (hw : w ≠ 0) (t : ℂ) :
    ((3 : ℂ) ^ ((1 : ℂ) / 3) * w) ^ t = (3 : ℂ) ^ (t / 3) * w ^ t := by
  have := ofReal_mul_cpow_complex three_rpow_third_pos hw t
  rw [← three_cpow_third] at this
  rw [this, three_cpow_third_cpow]

/-- **DLMF 9.12.24 on the negative real axis**: for `x > 0` and `−1 < c < 0`,
`Hi(−x) = 3^{−2/3}/(2π²i) ∫_{c−i∞}^{c+i∞} Γ(1/3 + t/3) Γ(−t) (3^{1/3} x)^t dt`. -/
theorem scorerHi_neg_eq_MB {c : ℝ} (hc1 : -1 < c) (hc2 : c < 0) {x : ℝ} (hx : 0 < x) :
    scorerHi (-(x : ℂ)) = (3 : ℂ) ^ (-(2 : ℂ) / 3) / (2 * π ^ 2 * I) *
      ∫ y : ℝ, scorerMBF c x y * I := by
  rw [scorerHi_neg_eq_mellinInv (σ := -c) (by linarith) (by linarith) hx,
    ← integral_neg_eq_self, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext y
  set t : ℂ := (c : ℂ) + y * I with ht_def
  have ht : ((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I = -t := by rw [ht_def]; push_cast; ring
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h3 : (3 : ℂ) ^ (-(-t + 2) / 3) = (3 : ℂ) ^ (-(2 : ℂ) / 3) * (3 : ℂ) ^ (t / 3) := by
    rw [← cpow_add _ _ (by norm_num)]; ring_nf
  rw [ht, neg_neg, scorerMellin, scorerMBF, ← ht_def, three_third_mul_cpow hx0, h3,
    show (1 - -t) / 3 = 1 / 3 + 1 / 3 * t by ring]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  field_simp

/-! ### Decay of the gamma product along the contour -/

/-- The constant `K(x)` of `norm_modulusQ_le`. -/
noncomputable def modulusK (x : ℝ) : ℝ :=
  x ^ 2 + (|x| + 1 / 2) * (3 / 2 * |x|) + 1 / 8 / Real.sin (π / 8) ^ 2

theorem modulusK_nonneg (x : ℝ) : 0 ≤ modulusK x := by unfold modulusK; positivity

/-- `|Γ(x + iy)| ≤ √(2π) e^{K(x)} |y|^{x−½} e^{−π|y|/2}` for `|y| ≥ 1`, `|x| ≤ |y|/2`. -/
theorem norm_Gamma_le_line {x y : ℝ} (hy : 1 ≤ |y|) (hxy : |x| ≤ |y| / 2) :
    ‖Gamma (x + y * I)‖ ≤ Real.sqrt (2 * π) * Real.exp (modulusK x) * |y| ^ (x - 1 / 2) *
      Real.exp (-(π * |y|) / 2) := by
  have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
  rw [norm_Gamma_eq_mul_exp hy0 hxy]
  have hQ : (modulusQ x y).re ≤ modulusK x :=
    (re_le_norm _).trans ((norm_modulusQ_le hy0 hxy).trans (div_le_self (modulusK_nonneg x) hy))
  have hA : 0 ≤ Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-(π * |y|) / 2) := by
    positivity
  calc _ = (Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-(π * |y|) / 2)) *
        Real.exp (modulusQ x y).re := by ring
    _ ≤ (Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-(π * |y|) / 2)) *
        Real.exp (modulusK x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hQ) hA
    _ = _ := by ring

/-- `|Γ(1/3 + t/3) Γ(−t)| ≤ C (1 + |y|) e^{−2π|y|/3}` on `t = c + iy`, `−1 < c < 0`. -/
theorem norm_scorerMB_gamma_le {c : ℝ} (hc1 : -1 < c) (hc2 : c < 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, ‖Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) * Gamma (-((c : ℂ) + y * I))‖ ≤
      C * ((1 + |y|) * Real.exp (-(2 * π / 3) * |y|)) := by
  set a := (1 + c) / 3 with ha_def
  have e1 : ∀ y : ℝ, 1 / 3 + 1 / 3 * ((c : ℂ) + y * I) = (a : ℂ) + ((y / 3 : ℝ) : ℂ) * I :=
    fun y => by rw [ha_def]; push_cast; ring
  have e2 : ∀ y : ℝ, -((c : ℂ) + y * I) = ((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := fun y => by
    push_cast; ring
  have ha0 : 0 < a := by rw [ha_def]; linarith
  have ha1 : a < 1 / 3 := by rw [ha_def]; linarith
  have hB0 : 0 ≤ Real.Gamma a * Real.Gamma (-c) :=
    mul_nonneg (Real.Gamma_pos_of_pos ha0).le (Real.Gamma_pos_of_pos (by linarith)).le
  set C1 := Real.sqrt (2 * π) * Real.exp (modulusK a) *
    (Real.sqrt (2 * π) * Real.exp (modulusK (-c))) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨Real.Gamma a * Real.Gamma (-c) * Real.exp (2 * π) + C1, by positivity, fun y => ?_⟩
  rw [e1, e2, norm_mul]
  have hE : 0 ≤ (1 + |y|) * Real.exp (-(2 * π / 3) * |y|) := by positivity
  rw [add_mul]
  rcases le_or_gt |y| 3 with hy | hy
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hC10 hE)
    have g1 := norm_Gamma_le_Gamma_re (s := (a : ℂ) + ((y / 3 : ℝ) : ℂ) * I) (by simpa using ha0)
    have g2 := norm_Gamma_le_Gamma_re (s := ((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)
      (by simp; linarith)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at g1 g2
    have hexp : 1 ≤ Real.exp (2 * π) * ((1 + |y|) * Real.exp (-(2 * π / 3) * |y|)) := by
      have h1 : 1 ≤ Real.exp (2 * π) * Real.exp (-(2 * π / 3) * |y|) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
      have h2 : 0 ≤ Real.exp (2 * π) * Real.exp (-(2 * π / 3) * |y|) := by positivity
      nlinarith [abs_nonneg y]
    calc ‖Gamma ((a : ℂ) + ((y / 3 : ℝ) : ℂ) * I)‖ * ‖Gamma (((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖
        ≤ Real.Gamma a * Real.Gamma (-c) :=
          mul_le_mul g1 g2 (norm_nonneg _) (Real.Gamma_pos_of_pos ha0).le
      _ ≤ Real.Gamma a * Real.Gamma (-c) *
          (Real.exp (2 * π) * ((1 + |y|) * Real.exp (-(2 * π / 3) * |y|))) :=
          le_mul_of_one_le_right hB0 hexp
      _ = _ := by ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hy3 : 1 ≤ |y / 3| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have g1 := norm_Gamma_le_line (x := a) (y := y / 3) hy3 (by
      rw [abs_of_pos ha0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
    have g2 := norm_Gamma_le_line (x := -c) (y := -y) (by rw [abs_neg]; linarith) (by
      rw [abs_neg, abs_neg, abs_of_neg hc2]; linarith)
    have p1 : |y / 3| ^ (a - 1 / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy3 (by linarith)
    have p2 : |-y| ^ (-c - 1 / 2) ≤ 1 + |y| := by
      rw [abs_neg]
      calc |y| ^ (-c - 1 / 2) ≤ |y| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ 1 + |y| := by rw [Real.rpow_one]; linarith
    have hex : Real.exp (-(π * |y / 3|) / 2) * Real.exp (-(π * |-y|) / 2) =
        Real.exp (-(2 * π / 3) * |y|) := by
      rw [← Real.exp_add, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      congr 1; ring
    have hK1 : 0 ≤ Real.sqrt (2 * π) * Real.exp (modulusK a) := by positivity
    have hK2 : 0 ≤ Real.sqrt (2 * π) * Real.exp (modulusK (-c)) := by positivity
    calc ‖Gamma ((a : ℂ) + ((y / 3 : ℝ) : ℂ) * I)‖ * ‖Gamma (((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖
        ≤ (Real.sqrt (2 * π) * Real.exp (modulusK a) * |y / 3| ^ (a - 1 / 2) *
            Real.exp (-(π * |y / 3|) / 2)) * (Real.sqrt (2 * π) * Real.exp (modulusK (-c)) *
            |-y| ^ (-c - 1 / 2) * Real.exp (-(π * |-y|) / 2)) :=
          mul_le_mul g1 g2 (norm_nonneg _) (by positivity)
      _ ≤ (Real.sqrt (2 * π) * Real.exp (modulusK a) * 1 *
            Real.exp (-(π * |y / 3|) / 2)) * (Real.sqrt (2 * π) * Real.exp (modulusK (-c)) *
            (1 + |y|) * Real.exp (-(π * |-y|) / 2)) := by gcongr
      _ = C1 * ((1 + |y|) * (Real.exp (-(π * |y / 3|) / 2) * Real.exp (-(π * |-y|) / 2))) := by
          rw [hC1]; ring
      _ = _ := by rw [hex]

/-- `(1 + |y|) e^{−b|y|}` is integrable for `b > 0`. -/
theorem integrable_one_add_abs_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable fun y : ℝ => (1 + |y|) * Real.exp (-b * |y|) := by
  refine ((integrable_rexp_neg_mul_abs (b := b / 2) (by positivity)).const_mul (1 + 2 / b)).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  have hy := abs_nonneg y
  have h1 : b / 2 * |y| + 1 ≤ Real.exp (b / 2 * |y|) := Real.add_one_le_exp _
  have h2 : Real.exp (-b * |y|) = Real.exp (-(b / 2) * |y|) * Real.exp (-(b / 2) * |y|) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (b / 2 * |y|) * Real.exp (-(b / 2) * |y|) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hp := Real.exp_pos (-(b / 2) * |y|)
  rw [Real.norm_of_nonneg (by positivity), h2]
  have h4 : |y| * Real.exp (-(b / 2) * |y|) ≤ 2 / b := by
    rw [le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
  have h5 : Real.exp (-(b / 2) * |y|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_right h4 hp.le, mul_le_mul_of_nonneg_right h5 hp.le]

/-! ### Holomorphy on the sector `|ph w| < 2π/3` and continuation -/

/-- The sector `|ph w| < 2π/3`. -/
def scorerSector : Set ℂ := {w | w ∈ slitPlane ∧ |arg w| < 2 * π / 3}

theorem isOpen_scorerSector : IsOpen scorerSector := by
  have hc : ContinuousOn (fun w : ℂ => |arg w|) slitPlane := fun w hw =>
    (continuousAt_arg hw).abs.continuousWithinAt
  exact hc.isOpen_inter_preimage isOpen_slitPlane isOpen_Iio

theorem scorerSector_eq_image :
    scorerSector = cexp '' (Complex.imLm ⁻¹' Ioo (-(2 * π / 3)) (2 * π / 3)) := by
  ext w
  constructor
  · rintro ⟨hs, ha⟩
    exact ⟨Complex.log w, by simpa [log_im, abs_lt] using ha, exp_log (slitPlane_ne_zero hs)⟩
  · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
    change -(2 * π / 3) < ζ.im at h1
    change ζ.im < 2 * π / 3 at h2
    have harg : arg (cexp ζ) = ζ.im := by
      rw [← log_im, log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    refine ⟨mem_slitPlane_iff_arg.2 ⟨by rw [harg]; linarith [Real.pi_pos], exp_ne_zero _⟩, ?_⟩
    rw [harg, abs_lt]; exact ⟨h1, h2⟩

theorem isPreconnected_scorerSector : IsPreconnected scorerSector := by
  rw [scorerSector_eq_image]
  exact ((convex_Ioo _ _).linear_preimage Complex.imLm).isPreconnected.image _
    Complex.continuous_exp.continuousOn

theorem hasDerivAt_scorerMBF (c : ℝ) {w : ℂ} (hw : w ∈ slitPlane) (y : ℝ) :
    HasDerivAt (fun w => scorerMBF c w y)
      (Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) * Gamma (-((c : ℂ) + y * I)) *
        (((c : ℂ) + y * I) * ((3 : ℂ) ^ ((1 : ℂ) / 3) * w) ^ ((c : ℂ) + y * I - 1) *
          ((3 : ℂ) ^ ((1 : ℂ) / 3) * 1))) w := by
  have hs : (3 : ℂ) ^ ((1 : ℂ) / 3) * w ∈ slitPlane := by
    rw [three_cpow_third]; exact ofReal_mul_mem_slitPlane three_rpow_third_pos hw
  exact (((hasDerivAt_id w).const_mul _).cpow_const hs).const_mul _

/-- `‖(3^{1/3} w)^t‖ = (3^{1/3}‖w‖)^c e^{−y ph w}`. -/
theorem norm_three_third_mul_cpow {w : ℂ} (hw : w ≠ 0) (c y : ℝ) :
    ‖((3 : ℂ) ^ ((1 : ℂ) / 3) * w) ^ ((c : ℂ) + y * I)‖ =
      ((3 : ℝ) ^ ((1 : ℝ) / 3) * ‖w‖) ^ c / Real.exp (arg w * y) := by
  have h0 : (3 : ℂ) ^ ((1 : ℂ) / 3) * w ≠ 0 := by
    rw [three_cpow_third]; exact mul_ne_zero (ofReal_ne_zero.2 three_rpow_third_pos.ne') hw
  rw [norm_cpow_of_ne_zero h0, three_cpow_third, arg_ofReal_mul three_rpow_third_pos _, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg three_rpow_third_pos.le]
  simp

/-- The integral of 9.12.24 is holomorphic in `w` on the sector `|ph w| < 2π/3`. -/
theorem differentiableOn_scorerMB {c : ℝ} (hc1 : -1 < c) (hc2 : c < 0) :
    DifferentiableOn ℂ (fun w => ∫ y : ℝ, scorerMBF c w y) scorerSector := by
  obtain ⟨C, hC0, hC⟩ := norm_scorerMB_gamma_le hc1 hc2
  have hg1 : Continuous fun y : ℝ => Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) := by
    refine continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := Gamma)
      (continuousAt_Gamma _ fun m hm => ?_) (by fun_prop)
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hg2 : Continuous fun y : ℝ => Gamma (-((c : ℂ) + y * I)) := by
    refine continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := Gamma)
      (continuousAt_Gamma _ fun m hm => ?_) (by fun_prop)
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hcont : ∀ w : ℂ, w ≠ 0 → Continuous (scorerMBF c w) := fun w hw => by
    have h0 : (3 : ℂ) ^ ((1 : ℂ) / 3) * w ≠ 0 := by
      rw [three_cpow_third]; exact mul_ne_zero (ofReal_ne_zero.2 three_rpow_third_pos.ne') hw
    have hp : Continuous fun y : ℝ => ((3 : ℂ) ^ ((1 : ℂ) / 3) * w) ^ ((c : ℂ) + y * I) :=
      Continuous.const_cpow (by fun_prop) (Or.inl h0)
    unfold scorerMBF
    exact (hg1.mul hg2).mul hp
  refine differentiableOn_integral_of_holo (μ := volume) (F := scorerMBF c)
    (F' := fun w y => Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) * Gamma (-((c : ℂ) + y * I)) *
        (((c : ℂ) + y * I) * ((3 : ℂ) ^ ((1 : ℂ) / 3) * w) ^ ((c : ℂ) + y * I - 1) *
          ((3 : ℂ) ^ ((1 : ℂ) / 3) * 1)))
    (fun w (hw : w ∈ scorerSector) => (hcont w (slitPlane_ne_zero hw.1)).aestronglyMeasurable)
    (fun w hw => ?_) fun w₀ hw₀ => ?_
  · have h0 : (3 : ℂ) ^ ((1 : ℂ) / 3) * w ≠ 0 := by
      rw [three_cpow_third]
      exact mul_ne_zero (ofReal_ne_zero.2 three_rpow_third_pos.ne') (slitPlane_ne_zero hw.1)
    have hp : Continuous fun y : ℝ => ((3 : ℂ) ^ ((1 : ℂ) / 3) * w) ^ ((c : ℂ) + y * I - 1) :=
      Continuous.const_cpow (by fun_prop) (Or.inl h0)
    exact ((hg1.mul hg2).mul (((by fun_prop : Continuous fun y : ℝ => (c : ℂ) + y * I).mul
      hp).mul continuous_const)).aestronglyMeasurable
  · have hw0 : w₀ ∈ slitPlane := hw₀.1
    have hn0 : 0 < ‖w₀‖ := norm_pos_iff.2 (slitPlane_ne_zero hw0)
    set ε := (2 * π / 3 - |arg w₀|) / 2 with hε
    have hε0 : 0 < ε := by have := hw₀.2; rw [hε]; linarith
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (continuousAt_arg hw0) ε hε0
    set r := min δ ‖w₀‖ / 4 with hr
    have hr0 : 0 < r := by rw [hr]; exact div_pos (lt_min hδ0 hn0) (by norm_num)
    have hclose : ∀ w ∈ Metric.closedBall w₀ (2 * r), w ∈ scorerSector ∧ ‖w₀‖ / 2 ≤ ‖w‖ ∧
        |arg w| ≤ |arg w₀| + ε := by
      intro w hw
      rw [Metric.mem_closedBall] at hw
      have h1 : dist w w₀ < δ := by have := min_le_left δ ‖w₀‖; linarith
      have h2 : dist w w₀ ≤ ‖w₀‖ / 2 := by have := min_le_right δ ‖w₀‖; linarith
      have harg := hδ h1
      rw [Real.dist_eq] at harg
      have hnorm : ‖w₀‖ / 2 ≤ ‖w‖ := by
        have := norm_sub_norm_le w₀ w
        rw [dist_eq_norm] at h2
        rw [norm_sub_rev] at this
        linarith
      have habs : |arg w| ≤ |arg w₀| + ε := by
        have := abs_sub_abs_le_abs_sub (arg w) (arg w₀)
        linarith
      have hlt : |arg w| < 2 * π / 3 := by linarith
      refine ⟨⟨mem_slitPlane_iff_arg.2 ⟨fun h => ?_, fun h => ?_⟩, hlt⟩, hnorm, habs⟩
      · rw [h, abs_of_pos Real.pi_pos] at hlt; linarith [Real.pi_pos]
      · rw [h, norm_zero] at hnorm; linarith
    refine ⟨r, hr0, fun w hw => (hclose w (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hw)).1,
      fun y => C * ((3 : ℝ) ^ ((1 : ℝ) / 3) * (‖w₀‖ / 2)) ^ c * ((1 + |y|) * Real.exp (-ε * |y|)),
      (integrable_one_add_abs_mul_exp hε0).const_mul _,
      Eventually.of_forall fun y w hw => hasDerivAt_scorerMBF c (hclose w hw).1.1 y,
      Eventually.of_forall fun y w hw => ?_⟩
    obtain ⟨hs, hn, ha⟩ := hclose w hw
    rw [scorerMBF, norm_mul, norm_three_third_mul_cpow (slitPlane_ne_zero hs.1)]
    have hρ := three_rpow_third_pos
    have p1 : ((3 : ℝ) ^ ((1 : ℝ) / 3) * ‖w‖) ^ c ≤ ((3 : ℝ) ^ ((1 : ℝ) / 3) * (‖w₀‖ / 2)) ^ c :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hc2.le
    have p2 : 1 / Real.exp (arg w * y) ≤ Real.exp ((|arg w₀| + ε) * |y|) := by
      rw [one_div, ← Real.exp_neg]
      apply Real.exp_le_exp.2
      have h1 : -(arg w * y) ≤ |arg w| * |y| := by rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg y]
    have hg := hC y
    calc ‖Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) * Gamma (-((c : ℂ) + y * I))‖ *
          (((3 : ℝ) ^ ((1 : ℝ) / 3) * ‖w‖) ^ c / Real.exp (arg w * y))
        = ‖Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) * Gamma (-((c : ℂ) + y * I))‖ *
          (((3 : ℝ) ^ ((1 : ℝ) / 3) * ‖w‖) ^ c * (1 / Real.exp (arg w * y))) := by ring
      _ ≤ (C * ((1 + |y|) * Real.exp (-(2 * π / 3) * |y|))) *
          (((3 : ℝ) ^ ((1 : ℝ) / 3) * (‖w₀‖ / 2)) ^ c * Real.exp ((|arg w₀| + ε) * |y|)) :=
          mul_le_mul hg (mul_le_mul p1 p2 (by positivity) (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by
          have he : Real.exp (-ε * |y|) =
              Real.exp (-(2 * π / 3) * |y|) * Real.exp ((|arg w₀| + ε) * |y|) := by
            rw [← Real.exp_add]; congr 1; rw [hε]; ring
          show _ = C * _ * ((1 + |y|) * Real.exp (-ε * |y|))
          rw [he]; ring

/-- **DLMF 9.12.24**: for `−1 < c < 0` and `z ≠ 0` with `|ph(−z)| < 2π/3`,
`Hi(z) = 3^{−2/3}/(2π²i) ∫_{c−i∞}^{c+i∞} Γ(1/3 + t/3) Γ(−t) (3^{1/3} e^{πi} z)^t dt`, written with
`t = c + iy`, `dt = i dy`. The line `ℜt = c` separates the poles `t = −1, −4, −7, …` of
`Γ(1/3 + t/3)` from the poles `t = 0, 1, 2, …` of `Γ(−t)`; `(·)^t` is the principal branch. -/
theorem dlmf_9_12_24 {z : ℂ} (hz0 : z ≠ 0) (hz : |arg (-z)| < 2 * π / 3) {c : ℝ} (hc1 : -1 < c)
    (hc2 : c < 0) :
    scorerHi z = (3 : ℂ) ^ (-(2 : ℂ) / 3) / (2 * π ^ 2 * I) *
      ∫ y : ℝ, Gamma (1 / 3 + 1 / 3 * ((c : ℂ) + y * I)) * Gamma (-((c : ℂ) + y * I)) *
        ((3 : ℂ) ^ ((1 : ℂ) / 3) * (cexp (π * I) * z)) ^ ((c : ℂ) + y * I) * I := by
  rw [Complex.exp_pi_mul_I, neg_one_mul]
  change scorerHi z = _ * ∫ y : ℝ, scorerMBF c (-z) y * I
  rw [integral_mul_const]
  set U := (fun w : ℂ => -w) '' scorerSector with hU
  have hmem : ∀ z, z ∈ U ↔ -z ∈ scorerSector := fun z =>
    ⟨fun ⟨w, hw, h⟩ => by rw [← h, neg_neg]; exact hw, fun h => ⟨-z, h, neg_neg z⟩⟩
  have hUo : IsOpen U := (Homeomorph.neg ℂ).isOpenMap _ isOpen_scorerSector
  have hUc : IsPreconnected U := isPreconnected_scorerSector.image _ continuous_neg.continuousOn
  have hf : DifferentiableOn ℂ scorerHi U := scorer_differentiable.2.differentiableOn
  have hg : DifferentiableOn ℂ (fun z => (3 : ℂ) ^ (-(2 : ℂ) / 3) / (2 * π ^ 2 * I) *
      ((∫ y : ℝ, scorerMBF c (-z) y) * I)) U := by
    refine DifferentiableOn.const_mul (DifferentiableOn.mul_const ?_ _) _
    exact (differentiableOn_scorerMB hc1 hc2).comp (differentiableOn_neg _) fun z hz => (hmem z).1 hz
  have h1 : (-1 : ℂ) ∈ U := (hmem _).2 (by
    rw [neg_neg]
    exact ⟨one_mem_slitPlane, by simp; positivity⟩)
  have hu : Tendsto (fun n : ℕ => -((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (-1)) :=
    tendsto_one_add_inv_succ.neg
  have key := eqOn_of_seq hUo hUc hf hg h1 hu
    (fun n h => one_add_inv_succ_ne_one n (neg_inj.1 h)) (fun n => by
      simp only [neg_neg]
      rw [scorerHi_neg_eq_MB hc1 hc2 (one_add_inv_succ_pos n), integral_mul_const])
  refine key ((hmem z).2 ⟨mem_slitPlane_iff_arg.2 ⟨fun h => ?_, neg_ne_zero.2 hz0⟩, hz⟩)
  rw [h, abs_of_pos Real.pi_pos] at hz
  linarith [Real.pi_pos]

end Azurite.DLMF
