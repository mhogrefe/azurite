/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32Prod

@[expose] public section

/-!
# DLMF 10.32.19: the Mellin–Barnes integral of `K_μ(z)K_ν(z)`

In 10.32.17, `K_{μ+ν}(2z cosh s)` is replaced by its Mellin–Barnes integral 10.32.13, in the symmetric form
`besselK_mb_symm`; after Fubini the integral over `s` is 5.12.7. The integrand is bounded by
`C e^{−η|τ|}(cosh s)^{−2c}cosh(ℜ(μ−ν)s)`, `η > 0`, since `2|ph z| < π`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- 10.32.13, symmetric: `K_λ(w) = (4π)⁻¹∫ Γ(t + ½λ)Γ(t − ½λ)(½w)^{−2t} dτ`, `t = c + iτ`, `c > ½|ℜλ|`. -/
theorem besselK_mb_symm {l : ℂ} {c : ℝ} (hc : |l.re| / 2 < c) {w : ℂ} (hw : 0 < w.re) :
    besselK l w = 1 / (4 * π) * ∫ τ : ℝ, Gamma (c + τ * I + l / 2) * Gamma (c + τ * I - l / 2) *
      (1 / 2 * w) ^ (-2 * ((c : ℂ) + τ * I)) := by
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; exact lt_irrefl _ hw
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have h1 := le_abs_self l.re
  have h2 := neg_abs_le l.re
  have h := dlmf_10_32_13 l (c := c + l.re / 2) (by linarith) (by linarith) hw
  rw [← integral_add_right_eq_self _ (l.im / 2)] at h
  have e : ∀ τ : ℝ, Gamma (((c + l.re / 2 : ℝ) : ℂ) + ((τ + l.im / 2 : ℝ) : ℂ) * I) *
      Gamma (((c + l.re / 2 : ℝ) : ℂ) + ((τ + l.im / 2 : ℝ) : ℂ) * I - l) *
      (1 / 2 * w) ^ (-2 * (((c + l.re / 2 : ℝ) : ℂ) + ((τ + l.im / 2 : ℝ) : ℂ) * I)) =
      (1 / 2 * w) ^ (-l) * (Gamma (c + τ * I + l / 2) * Gamma (c + τ * I - l / 2) *
        (1 / 2 * w) ^ (-2 * ((c : ℂ) + τ * I))) := fun τ => by
    have hl : ((c + l.re / 2 : ℝ) : ℂ) + ((τ + l.im / 2 : ℝ) : ℂ) * I = c + τ * I + l / 2 := by
      have := re_add_im l
      push_cast; linear_combination (1 / 2 : ℂ) * this
    rw [hl, show c + τ * I + l / 2 - l = c + τ * I - l / 2 by ring,
      show -2 * (c + τ * I + l / 2) = -l + -2 * ((c : ℂ) + τ * I) by ring, cpow_add _ _ (half_mul_ne_zero hw0)]
    ring
  simp only [e] at h
  rw [integral_const_mul] at h
  have hp := cpow_mul_cpow_neg hw0 l
  rw [h]
  generalize ∫ τ : ℝ, Gamma (c + τ * I + l / 2) * Gamma (c + τ * I - l / 2) *
      (1 / 2 * w) ^ (-2 * ((c : ℂ) + τ * I)) = T
  generalize (1 / 2 * w) ^ l = p at hp ⊢
  generalize (1 / 2 * w) ^ (-l) = q at hp ⊢
  calc _ = 1 / (4 * π) * T * (p * q) := by field_simp
    _ = _ := by rw [hp, mul_one]

theorem two_cpow_mul_four_cpow (t : ℂ) : (2 : ℂ) ^ (-2 * t) * (4 : ℂ) ^ (t - 1) = 1 / 4 := by
  have h4 : (4 : ℂ) ^ (t - 1) = (2 : ℂ) ^ (2 * (t - 1)) := by
    have hl : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show (2 : ℂ) ^ (2 * (t - 1)) =
      ((2 : ℝ) : ℂ) ^ (2 * (t - 1)) by norm_num, cpow_def_of_ne_zero (ofReal_ne_zero.2 (by norm_num)),
      cpow_def_of_ne_zero (ofReal_ne_zero.2 (by norm_num)), ← ofReal_log (by norm_num),
      ← ofReal_log (by norm_num), hl]
    congr 1; push_cast; ring
  rw [h4, ← cpow_add _ _ two_ne_zero, show -2 * t + 2 * (t - 1) = ((-2 : ℤ) : ℂ) by push_cast; ring,
    cpow_intCast]
  norm_num

/-- `∫₀^∞ cosh(δs)(2 cosh s)^{−2t} ds = ¼Γ(t + ½δ)Γ(t − ½δ)/Γ(2t)`, `ℜt > ½|ℜδ|` (5.12.7). -/
theorem integral_cosh_mul_two_cosh_cpow {t d : ℂ} (h : |d.re| / 2 < t.re) :
    ∫ s in Ioi (0 : ℝ), cosh (d * s) * ((2 * Real.cosh s : ℝ) : ℂ) ^ (-2 * t) =
      1 / 4 * (Gamma (t + d / 2) * Gamma (t - d / 2) / Gamma (2 * t)) := by
  have hd : |(d / 2).re| < t.re := by
    rw [show d / 2 = ((1 / 2 : ℝ) : ℂ) * d by push_cast; ring, re_ofReal_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have h1 := dlmf_5_12_7 hd
  rw [dlmfBeta, show t + d / 2 + (t - d / 2) = 2 * t by ring] at h1
  have e : ∀ s : ℝ, cosh (d * s) * ((2 * Real.cosh s : ℝ) : ℂ) ^ (-2 * t) =
      (2 : ℂ) ^ (-2 * t) * (cosh (2 * (d / 2) * s) / (Real.cosh s : ℂ) ^ (2 * t)) := fun s => by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num) (Real.cosh_pos s).le, ofReal_ofNat,
      show (-2 * t) = -(2 * t) by ring, cpow_neg (Real.cosh s : ℂ), show 2 * (d / 2) = d by ring]
    ring
  simp only [e]
  rw [integral_const_mul, h1, ← mul_assoc, two_cpow_mul_four_cpow]

/-- **DLMF 10.32.19**: for `c > ½(|ℜμ| + |ℜν|)`, `|ph z| < ½π`,
`K_μ(z)K_ν(z) = (8πi)⁻¹ ∫_{c−i∞}^{c+i∞} Γ(t+½μ+½ν)Γ(t+½μ−½ν)Γ(t−½μ+½ν)Γ(t−½μ−½ν)/Γ(2t) (½z)^{−2t} dt`. -/
theorem dlmf_10_32_19 (μ ν : ℂ) {c : ℝ} (hc : 1 / 2 * (|μ.re| + |ν.re|) < c) {z : ℂ} (hz : 0 < z.re) :
    besselK μ z * besselK ν z = 1 / (8 * π * I) * (I * ∫ τ : ℝ,
      Gamma (c + τ * I + μ / 2 + ν / 2) * Gamma (c + τ * I + μ / 2 - ν / 2) *
        Gamma (c + τ * I - μ / 2 + ν / 2) * Gamma (c + τ * I - μ / 2 - ν / 2) /
          Gamma (2 * (c + τ * I)) * (1 / 2 * z) ^ (-2 * ((c : ℂ) + τ * I))) := by
  have hπ := Real.pi_pos
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hz2 := half_mul_ne_zero hz0
  have hs : |(μ + ν).re| / 2 < c := by
    rw [add_re]; linarith [abs_add_le μ.re ν.re]
  have hd : |(μ - ν).re| / 2 < c := by
    rw [sub_re]; linarith [abs_sub μ.re ν.re]
  have hs' := abs_lt.1 (by linarith : |(μ + ν).re| < 2 * c)
  set G : ℝ → ℂ := fun τ => Gamma (c + τ * I + (μ + ν) / 2) * Gamma (c + τ * I - (μ + ν) / 2) with hG
  set f : ℝ → ℝ → ℂ := fun s τ => G τ * (1 / 2 * z) ^ (-2 * ((c : ℂ) + τ * I)) *
    (cosh ((μ - ν) * s) * ((2 * Real.cosh s : ℝ) : ℂ) ^ (-2 * ((c : ℂ) + τ * I))) with hf
  have hre2 : ∀ w : ℂ, (w / 2).re = w.re / 2 := fun w => by
    rw [show w / 2 = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring, re_ofReal_mul]; ring
  have p1 : 0 < ((c : ℂ) + (μ + ν) / 2).re := by rw [add_re, ofReal_re, hre2]; linarith [hs'.1]
  have p2 : 0 < ((c : ℂ) - (μ + ν) / 2).re := by rw [sub_re, ofReal_re, hre2]; linarith [hs'.2]
  have g1 : ∀ τ : ℝ, (c : ℂ) + τ * I + (μ + ν) / 2 = c + (μ + ν) / 2 + τ * I := fun τ => by ring
  have g2 : ∀ τ : ℝ, (c : ℂ) + τ * I - (μ + ν) / 2 = c - (μ + ν) / 2 + τ * I := fun τ => by ring
  have hGc : Continuous G := by
    simp only [hG, g1, g2]; exact (continuous_Gamma_line p1).mul (continuous_Gamma_line p2)
  -- decay
  have harg : |arg z| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  set η := (π - 2 * |arg z|) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨C₁, hC₁, b₁⟩ := exists_bound_Gamma_line p1 (ε := η / 2) (by positivity)
  obtain ⟨C₂, hC₂, b₂⟩ := exists_bound_Gamma_line p2 (ε := η / 2) (by positivity)
  have hbG : ∀ τ : ℝ, ‖G τ * (1 / 2 * z) ^ (-2 * ((c : ℂ) + τ * I))‖ ≤
      C₁ * C₂ * ‖1 / 2 * z‖ ^ (-2 * c) * Real.exp (-(η * |τ|)) := fun τ => by
    have harg2 : arg (1 / 2 * z) = arg z := by
      rw [show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring]
      exact arg_real_mul z (by norm_num)
    have hr : (-2 * ((c : ℂ) + τ * I)).re = -2 * c := by simp
    have hi : (-2 * ((c : ℂ) + τ * I)).im = -2 * τ := by simp
    have hz3 : ‖(1 / 2 * z) ^ (-2 * ((c : ℂ) + τ * I))‖ ≤
        ‖1 / 2 * z‖ ^ (-2 * c) * Real.exp (2 * |arg z| * |τ|) := by
      rw [norm_cpow_of_ne_zero hz2, hr, hi, harg2, div_eq_mul_inv, ← Real.exp_neg]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := le_abs_self (arg z * τ)
      rw [abs_mul] at this; linarith
    have hG1 : ‖G τ‖ ≤ C₁ * C₂ * Real.exp (-((π - η) * |τ|)) := by
      simp only [hG]
      rw [g1, g2, norm_mul]
      calc _ ≤ (C₁ * Real.exp (-((π / 2 - η / 2) * |τ|))) * (C₂ * Real.exp (-((π / 2 - η / 2) * |τ|))) :=
            mul_le_mul (b₁ τ) (b₂ τ) (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    rw [norm_mul]
    calc _ ≤ (C₁ * C₂ * Real.exp (-((π - η) * |τ|))) *
          (‖1 / 2 * z‖ ^ (-2 * c) * Real.exp (2 * |arg z| * |τ|)) :=
          mul_le_mul hG1 hz3 (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * ‖1 / 2 * z‖ ^ (-2 * c) *
          (Real.exp (-((π - η) * |τ|)) * Real.exp (2 * |arg z| * |τ|)) := by ring
      _ = _ := by
          rw [← Real.exp_add]; congr 2
          have : π = 2 * |arg z| + 2 * η := by rw [hη]; ring
          linear_combination (-|τ|) * this
  -- the `s`-factor
  set d := (μ - ν).re with hdd
  have hd1 : |d| < 2 * c := by linarith
  set H : ℝ → ℝ := fun s => 2 ^ (-2 * c) * (Real.exp (-(d * s)) * (1 / Real.cosh s) ^ (2 * c) +
    Real.exp (-(-d * s)) * (1 / Real.cosh s) ^ (2 * c)) with hH
  have hHi : Integrable H :=
    ((integrable_exp_mul_cosh_rpow hd1).add
      (integrable_exp_mul_cosh_rpow (a := -d) (by rwa [abs_neg]))).const_mul _
  have hbH : ∀ s τ : ℝ, ‖cosh ((μ - ν) * s) * ((2 * Real.cosh s : ℝ) : ℂ) ^ (-2 * ((c : ℂ) + τ * I))‖ ≤ H s :=
    fun s τ => by
      have hc0 := Real.cosh_pos s
      have h1 : ‖cosh ((μ - ν) * s)‖ ≤ Real.exp (-(d * s)) + Real.exp (-(-d * s)) := by
        rw [Complex.cosh, norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
        refine (norm_add_le _ _).trans ?_
        rw [norm_exp, norm_exp, neg_re, re_mul_ofReal, ← hdd, neg_mul, neg_neg]
        linarith [Real.exp_pos (d * s), Real.exp_pos (-(d * s))]
      have h2 : ‖((2 * Real.cosh s : ℝ) : ℂ) ^ (-2 * ((c : ℂ) + τ * I))‖ =
          2 ^ (-2 * c) * (1 / Real.cosh s) ^ (2 * c) := by
        rw [norm_cpow_eq_rpow_re_of_pos (by positivity), show (-2 * ((c : ℂ) + τ * I)).re = -2 * c by simp,
          Real.mul_rpow (by norm_num) hc0.le, one_div, Real.inv_rpow hc0.le, ← Real.rpow_neg hc0.le]
        congr 2; ring
      rw [norm_mul, h2, hH]
      calc _ ≤ (Real.exp (-(d * s)) + Real.exp (-(-d * s))) * (2 ^ (-2 * c) * (1 / Real.cosh s) ^ (2 * c)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
  have hfm : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    have hGm : Measurable G := hGc.measurable
    refine Measurable.aestronglyMeasurable ?_
    simp only [hf]; unfold Function.uncurry; fun_prop
  have hfi : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    refine ((hHi.integrableOn (s := Ioi 0)).mul_prod ((integrable_exp_neg_mul_abs hη0).const_mul
      (C₁ * C₂ * ‖1 / 2 * z‖ ^ (-2 * c)))).mono' hfm (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hf]
    rw [norm_mul, mul_comm (H p.1)]
    exact mul_le_mul (hbG p.2) (hbH p.1 p.2) (norm_nonneg _) (by positivity)
  have hsw := integral_integral_swap hfi
  -- the `τ`-integral first: 10.32.13
  have hL : ∀ s : ℝ, ∫ τ : ℝ, f s τ = 4 * π * (besselK (μ + ν) (2 * z * Real.cosh s) * cosh ((μ - ν) * s)) :=
    fun s => by
      have hcs := Real.cosh_pos s
      have hw : 0 < (2 * z * Real.cosh s).re := by
        rw [re_mul_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]; positivity
      have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      rw [besselK_mb_symm hs hw]
      have e : ∀ τ : ℝ, f s τ = cosh ((μ - ν) * s) * (Gamma (c + τ * I + (μ + ν) / 2) *
          Gamma (c + τ * I - (μ + ν) / 2) * (1 / 2 * (2 * z * Real.cosh s)) ^ (-2 * ((c : ℂ) + τ * I))) :=
        fun τ => by
          rw [show 1 / 2 * (2 * z * Real.cosh s) = ((2 * Real.cosh s : ℝ) : ℂ) * (1 / 2 * z) by
            push_cast; ring, ofReal_mul_cpow_of_pos (by positivity) hz2]
          simp only [hf, hG]; ring
      simp only [e]
      have key : ∀ A B : ℂ, B * A = 4 * π * (1 / (4 * π) * A * B) := fun A B => by field_simp
      rw [integral_const_mul]; exact key _ _
  -- the `s`-integral first: 5.12.7
  have hR : ∀ τ : ℝ, ∫ s in Ioi (0 : ℝ), f s τ = 1 / 4 * (Gamma (c + τ * I + μ / 2 + ν / 2) *
      Gamma (c + τ * I + μ / 2 - ν / 2) * Gamma (c + τ * I - μ / 2 + ν / 2) *
        Gamma (c + τ * I - μ / 2 - ν / 2) / Gamma (2 * (c + τ * I)) *
          (1 / 2 * z) ^ (-2 * ((c : ℂ) + τ * I))) := fun τ => by
    have h := integral_cosh_mul_two_cosh_cpow (t := c + τ * I) (d := μ - ν) (by
      rw [show ((c : ℂ) + τ * I).re = c by simp]; exact hd)
    simp only [hf]
    rw [integral_const_mul, h, hG]
    simp only
    rw [show (c : ℂ) + τ * I + (μ + ν) / 2 = c + τ * I + μ / 2 + ν / 2 by ring,
      show (c : ℂ) + τ * I - (μ + ν) / 2 = c + τ * I - μ / 2 - ν / 2 by ring,
      show (c : ℂ) + τ * I + (μ - ν) / 2 = c + τ * I + μ / 2 - ν / 2 by ring,
      show (c : ℂ) + τ * I - (μ - ν) / 2 = c + τ * I - μ / 2 + ν / 2 by ring]
    ring
  simp only [hL, hR] at hsw
  rw [integral_const_mul, integral_const_mul] at hsw
  rw [(dlmf_10_32_17 μ ν hz).1]
  generalize ∫ t in Ioi (0 : ℝ), besselK (μ + ν) (2 * z * Real.cosh t) * cosh ((μ - ν) * t) = A at hsw ⊢
  generalize ∫ τ : ℝ, Gamma (c + τ * I + μ / 2 + ν / 2) * Gamma (c + τ * I + μ / 2 - ν / 2) *
      Gamma (c + τ * I - μ / 2 + ν / 2) * Gamma (c + τ * I - μ / 2 - ν / 2) /
        Gamma (2 * (c + τ * I)) * (1 / 2 * z) ^ (-2 * ((c : ℂ) + τ * I)) = T at hsw ⊢
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hI := I_ne_zero
  field_simp
  linear_combination 4 * hsw

end Azurite.DLMF
