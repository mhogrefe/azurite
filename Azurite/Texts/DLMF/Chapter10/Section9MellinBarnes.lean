/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Contour
public import Azurite.Texts.DLMF.Chapter5.Section13
public import Azurite.Texts.DLMF.Chapter5.Section12

@[expose] public section

/-!
# DLMF §10.9(ii): Mellin–Barnes integrals for the Hankel functions (10.9.24–10.9.25)

On the ray `z = iy` (`y > 0`), 10.9.10 reads `πi e^{νπi/2} H^{(1)}_ν(iy) = K(y)` with
`K(y) = ∫_{−∞}^{∞} e^{−y cosh t − νt} dt`. Its Mellin transform is
`2 · 4^{s/2−1} Γ((s−ν)/2) Γ((s+ν)/2)` (Fubini and 5.12.7), and Mellin inversion (1.14.35) gives
10.9.24 on the ray; analytic continuation in `z` gives `0 < ph z < π`, and conjugation 10.9.25.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `K(y) = ∫_{−∞}^{∞} e^{−y cosh t − νt} dt`. -/
noncomputable def hankelK (ν : ℂ) (y : ℝ) : ℂ := ∫ t : ℝ, cexp (-(y * Real.cosh t) - ν * t)

theorem hankelK_eq (ν : ℂ) (y : ℝ) :
    hankelK ν y = ∫ t : ℝ, cexp (I * (I * y) * Real.cosh t - ν * t) := by
  unfold hankelK
  congr 1; funext t; congr 1
  rw [show I * (I * (y : ℂ)) = I ^ 2 * y by ring, I_sq]; ring

/-- On the ray: `H^{(1)}_ν(iy) = e^{−νπi/2}/(πi) K(y)`. -/
theorem hankelH1_I_mul (ν : ℂ) {y : ℝ} (hy : 0 < y) :
    hankelH1 ν (I * y) = cexp (-(ν * π * I / 2)) / (π * I) * hankelK ν y := by
  rw [hankelK_eq, dlmf_10_9_10 ν (by simpa using hy)]

theorem cosh_ge_exp_abs_div_two (t : ℝ) : Real.exp |t| / 2 ≤ Real.cosh t := by
  rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]

/-- `t ↦ e^{−νt} (cosh t)^{−s}` is integrable for `|ℜν| < ℜs`. -/
theorem integrable_exp_mul_cosh_rpow {a σ : ℝ} (h : |a| < σ) :
    Integrable fun t : ℝ => Real.exp (-(a * t)) * (1 / Real.cosh t) ^ σ := by
  have hσ : 0 < σ := (abs_nonneg a).trans_lt h
  refine ((integrable_exp_neg_mul_abs (c := σ - |a|) (by linarith)).const_mul (2 ^ σ)).mono'
    (by fun_prop) (Eventually.of_forall fun t => ?_)
  have hc := Real.cosh_pos t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 / Real.cosh t) ^ σ ≤ (2 / Real.exp |t|) ^ σ := by
    apply Real.rpow_le_rpow (by positivity) _ hσ.le
    rw [div_le_div_iff₀ hc (Real.exp_pos _)]
    linarith [cosh_ge_exp_abs_div_two t]
  have h2 : (2 / Real.exp |t|) ^ σ = 2 ^ σ * Real.exp (-(σ * |t|)) := by
    rw [Real.div_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, Real.exp_neg, div_eq_mul_inv]
    ring_nf
  have h3 : Real.exp (-(a * t)) ≤ Real.exp (|a| * |t|) := by
    apply Real.exp_le_exp.2; rw [← abs_mul]; exact neg_le_abs _
  calc Real.exp (-(a * t)) * (1 / Real.cosh t) ^ σ
      ≤ Real.exp (|a| * |t|) * (2 ^ σ * Real.exp (-(σ * |t|))) := by
        rw [← h2]; gcongr
    _ = 2 ^ σ * Real.exp (-((σ - |a|) * |t|)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring


/-- The Fubini integrand `y^{s−1} e^{−y cosh t − νt}`. -/
noncomputable def kF (ν s : ℂ) (t y : ℝ) : ℂ := (y : ℂ) ^ (s - 1) * cexp (-(y * Real.cosh t) - ν * t)

theorem norm_kF (ν s : ℂ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖kF ν s t y‖ = y ^ (s.re - 1) * Real.exp (-(Real.cosh t * y)) * Real.exp (-(ν.re * t)) := by
  rw [kF, norm_mul, norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp, sub_re, mul_assoc,
    ← Real.exp_add]
  congr 2
  simp only [sub_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; ring

theorem integral_norm_kF (ν s : ℂ) (hs : 0 < s.re) (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), ‖kF ν s t y‖ =
      Real.Gamma s.re * (Real.exp (-(ν.re * t)) * (1 / Real.cosh t) ^ s.re) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => norm_kF ν s t hy,
    integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hs (Real.cosh_pos t)]
  ring

theorem integrableOn_kF (ν s : ℂ) (hs : 0 < s.re) (t : ℝ) :
    IntegrableOn (kF ν s t) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 1) (p := 1) (b := Real.cosh t)
    (by linarith) one_pos (Real.cosh_pos t)).mul_const (Real.exp (-(ν.re * t)))
  refine h.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro y (hy : 0 < y)
    refine ContinuousAt.continuousWithinAt ?_
    unfold kF
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hy.ne')).mul (by fun_prop)
  · rw [norm_kF ν s t hy, Real.rpow_one, neg_mul]

theorem integrable_kF {ν s : ℂ} (h : |ν.re| < s.re) :
    Integrable (Function.uncurry (kF ν s)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hs : 0 < s.re := (abs_nonneg _).trans_lt h
  have hmeas : AEStronglyMeasurable (Function.uncurry (kF ν s))
      (volume.prod (volume.restrict (Ioi 0))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
    rintro ⟨t, y⟩ ⟨-, hy⟩
    have hy' : 0 < y := hy
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (fun p : ℝ × ℝ => kF ν s p.1 p.2) (t, y)
    unfold kF
    have h1 : ContinuousAt (fun p : ℝ × ℝ => ((p.2 : ℂ)) ^ (s - 1)) (t, y) :=
      ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ (s - 1)) (f := Prod.snd) (x := (t, y))
        (continuousAt_ofReal_cpow_const y (s - 1) (Or.inr hy'.ne')) continuousAt_snd
    exact h1.mul (by fun_prop)
  refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall fun t => integrableOn_kF ν s hs t, ?_⟩
  refine ((integrable_exp_mul_cosh_rpow h).const_mul (Real.Gamma s.re)).congr
    (Eventually.of_forall fun t => ?_)
  simp only [Function.uncurry_apply_pair]
  rw [integral_norm_kF ν s hs]

/-- `∫_{−∞}^{∞} e^{−νt} (cosh t)^{−s} dt = 2 · 4^{s/2−1} B((s+ν)/2, (s−ν)/2)` (5.12.7). -/
theorem integral_exp_div_cosh_cpow {ν s : ℂ} (h : |ν.re| < s.re) :
    ∫ t : ℝ, cexp (-(ν * t)) / (Real.cosh t : ℂ) ^ s =
      2 * ((4 : ℂ) ^ (s / 2 - 1) * dlmfBeta (s / 2 + ν / 2) (s / 2 - ν / 2)) := by
  set G : ℝ → ℂ := fun t => cexp (-(ν * t)) / (Real.cosh t : ℂ) ^ s
  have hG : Integrable G := by
    refine (integrable_exp_mul_cosh_rpow h).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    have hc := Real.cosh_pos t
    show ‖cexp (-(ν * t)) / (Real.cosh t : ℂ) ^ s‖ ≤ _
    rw [norm_div, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hc, Real.div_rpow zero_le_one hc.le,
      Real.one_rpow]
    apply le_of_eq; simp [div_eq_mul_inv]
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hG
  rw [compl_Ioi] at hsplit
  have hneg := integral_comp_neg_Iic 0 (fun t : ℝ => G (-t))
  simp only [neg_neg, neg_zero] at hneg
  rw [← hsplit, hneg, ← integral_add hG.integrableOn (hG.comp_neg.integrableOn)]
  have h57 := dlmf_5_12_7 (a := s / 2) (b := ν / 2) (by simp; rw [abs_div]; norm_num; linarith)
  rw [show 2 * (s / 2) = s by ring] at h57
  rw [← h57, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [G, Real.cosh_neg, ofReal_neg]
  rw [show 2 * (ν / 2) * (t : ℂ) = ν * t by ring, Complex.cosh, mul_neg, neg_neg]
  ring

/-- **The Mellin transform of `K`**: for `|ℜν| < ℜs`,
`∫₀^∞ y^{s−1} K(y) dy = 2 · 4^{s/2−1} Γ((s+ν)/2) Γ((s−ν)/2)`. -/
theorem mellin_hankelK {ν s : ℂ} (h : |ν.re| < s.re) :
    MellinConvergent (hankelK ν) s ∧
      mellin (hankelK ν) s = 2 * (4 : ℂ) ^ (s / 2 - 1) * (Gamma ((s + ν) / 2) * Gamma ((s - ν) / 2)) := by
  have hs : 0 < s.re := (abs_nonneg _).trans_lt h
  have hF := integrable_kF h
  have hrow : ∀ y : ℝ, (y : ℂ) ^ (s - 1) • hankelK ν y = ∫ t : ℝ, kF ν s t y := fun y => by
    rw [hankelK, smul_eq_mul, ← integral_const_mul]; rfl
  constructor
  · unfold MellinConvergent
    simp_rw [hrow]
    exact hF.integral_prod_right
  · rw [mellin]
    simp_rw [hrow]
    rw [← integral_integral_swap hF]
    have hin : ∀ t : ℝ, ∫ y in Ioi (0 : ℝ), kF ν s t y =
        Gamma s * (cexp (-(ν * t)) / (Real.cosh t : ℂ) ^ s) := fun t => by
      have hc := Real.cosh_pos t
      have e : ∀ y : ℝ, kF ν s t y = cexp (-(ν * t)) * ((y : ℂ) ^ (s - 1) * cexp (-(Real.cosh t * y))) :=
        fun y => by
          rw [kF, ← mul_assoc, mul_comm (cexp _), mul_assoc, ← Complex.exp_add]; congr 2; ring
      simp_rw [e]
      rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi hs hc, one_div,
        inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hc.le]; exact Real.pi_ne_zero.symm)]
      field_simp
    simp_rw [hin]
    rw [integral_const_mul, integral_exp_div_cosh_cpow h, dlmfBeta,
      show s / 2 + ν / 2 + (s / 2 - ν / 2) = s by ring,
      show s / 2 + ν / 2 = (s + ν) / 2 by ring, show s / 2 - ν / 2 = (s - ν) / 2 by ring]
    have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
    field_simp


/-! ### Mellin inversion on the ray -/

theorem verticalIntegrable_hankelK {ν : ℂ} {σ : ℝ} (h : |ν.re| < σ) :
    VerticalIntegrable (mellin (hankelK ν)) σ := by
  have hp : 0 < ((σ + ν) / 2 : ℂ).re := by simp; linarith [neg_abs_le ν.re]
  have hm : 0 < ((σ - ν) / 2 : ℂ).re := by simp; linarith [le_abs_self ν.re]
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_Gamma_line hp (ε := π / 4) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_bound_Gamma_line hm (ε := π / 4) (by positivity)
  have e : ∀ τ : ℝ, mellin (hankelK ν) (σ + τ * I) = 2 * (4 : ℂ) ^ ((σ + τ * I) / 2 - 1) *
      (Gamma ((σ + ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I) * Gamma ((σ - ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I)) :=
    fun τ => by
      rw [(mellin_hankelK (s := σ + τ * I) (by simpa using h)).2]
      congr 3 <;> push_cast <;> ring
  have hcont : Continuous fun τ : ℝ => 2 * (4 : ℂ) ^ ((σ + τ * I) / 2 - 1) *
      (Gamma ((σ + ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I) * Gamma ((σ - ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I)) := by
    refine Continuous.mul (continuous_const.mul ?_) (((continuous_Gamma_line hp).comp
      (continuous_id.div_const 2)).mul ((continuous_Gamma_line hm).comp (continuous_id.div_const 2)))
    exact Continuous.const_cpow (f := fun τ : ℝ => ((σ : ℂ) + τ * I) / 2 - 1)
      (by fun_prop) (Or.inl (by norm_num : (4 : ℂ) ≠ 0))
  unfold VerticalIntegrable
  simp_rw [e]
  refine ((integrable_exp_neg_mul_abs (c := π / 4) (by positivity)).const_mul
    (2 * 4 ^ (σ / 2 - 1) * (C₁ * C₂))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat]
  have h4 : ‖(4 : ℂ) ^ (((σ : ℂ) + τ * I) / 2 - 1)‖ = 4 ^ (σ / 2 - 1) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  rw [h4]
  have g1 := h₁ (τ / 2)
  have g2 := h₂ (τ / 2)
  have habs : |τ / 2| = |τ| / 2 := by rw [abs_div]; norm_num
  rw [habs] at g1 g2
  have hprod : ‖Gamma ((σ + ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I)‖ *
      ‖Gamma ((σ - ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I)‖ ≤ C₁ * C₂ * Real.exp (-(π / 4 * |τ|)) := by
    calc _ ≤ (C₁ * Real.exp (-((π / 2 - π / 4) * (|τ| / 2)))) *
          (C₂ * Real.exp (-((π / 2 - π / 4) * (|τ| / 2)))) :=
          mul_le_mul g1 g2 (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have h40 : (0 : ℝ) ≤ 2 * 4 ^ (σ / 2 - 1) := by positivity
  calc 2 * 4 ^ (σ / 2 - 1) * (‖Gamma ((σ + ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I)‖ *
        ‖Gamma ((σ - ν) / 2 + ((τ / 2 : ℝ) : ℂ) * I)‖)
      ≤ 2 * 4 ^ (σ / 2 - 1) * (C₁ * C₂ * Real.exp (-(π / 4 * |τ|))) :=
        mul_le_mul_of_nonneg_left hprod h40
    _ = _ := by ring

theorem continuousAt_hankelK (ν : ℂ) {y : ℝ} (hy : 0 < y) : ContinuousAt (hankelK ν) y := by
  have e : hankelK ν = (fun z => ∫ t : ℝ, cexp (I * z * Real.cosh t - ν * t)) ∘ fun y : ℝ => I * y :=
    funext fun y => hankelK_eq ν y
  rw [e]
  refine ContinuousAt.comp ?_ (by fun_prop)
  exact (differentiableOn_hankelInt ν).continuousOn.continuousAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds (by simpa using hy))

/-- `y^{−s} · 2 · 4^{s/2−1} = (y/2)^{−s} / 2`. -/
theorem cpow_mul_four_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ (-s) * (2 * (4 : ℂ) ^ (s / 2 - 1)) = ((y / 2 : ℝ) : ℂ) ^ (-s) / 2 := by
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h2 : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div hy.ne' (by norm_num)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'), cpow_def_of_ne_zero (by norm_num),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log hy.le,
    ← ofReal_log (by positivity), h2, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    ← ofReal_log (by norm_num), hl4]
  have e1 : cexp (((2 * Real.log 2 : ℝ) : ℂ) * (s / 2 - 1)) =
      cexp (s * Real.log 2) * cexp (-(2 * Real.log 2 : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (-(2 * Real.log 2 : ℝ) : ℂ) = 1 / 4 := by
    rw [← ofReal_neg, ← ofReal_exp, show -(2 * Real.log 2) = Real.log (1 / 4) by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
      Real.exp_log (by norm_num)]; push_cast; ring
  have e3 : cexp (((Real.log y - Real.log 2 : ℝ) : ℂ) * -s) =
      cexp ((Real.log y : ℂ) * -s) * cexp (s * Real.log 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2, e3]; ring

/-- `∫ g = 2 ∫ g(2τ − b)`. -/
theorem integral_eq_two_mul_comp (g : ℝ → ℂ) (b : ℝ) :
    ∫ τ, g τ = 2 * ∫ τ, g (2 * τ - b) := by
  have h1 := Measure.integral_comp_mul_left (fun x => g (x - b)) 2
  have h2 := integral_sub_right_eq_self (μ := volume) g b
  rw [h2] at h1
  rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Complex.real_smul]
  push_cast; ring

/-- **DLMF 10.9.24 on the ray** `z = iy`, `y > 0`, `c > max(ℜν, 0)`. -/
theorem hankelH1_mb_ray (ν : ℂ) {c : ℝ} (hc : 0 < c) (hcν : ν.re < c) {y : ℝ} (hy : 0 < y) :
    hankelH1 ν (I * y) = -(cexp (-(ν * π * I / 2)) / (2 * π ^ 2)) *
      (I * ∫ τ : ℝ, Gamma (c + τ * I) * Gamma (c + τ * I - ν) *
        (-(I * (I * y)) / 2) ^ (ν - 2 * (c + τ * I))) := by
  set σ : ℝ := 2 * c - ν.re
  have hσ : |ν.re| < σ := by simp only [σ]; rw [abs_lt]; constructor <;> linarith
  have hinv := dlmf_1_14_35 (mellin_hankelK (s := σ) (by simpa using hσ)).1
    (verticalIntegrable_hankelK hσ) hy (continuousAt_hankelK ν hy)
  rw [hankelH1_I_mul ν hy, hinv, integral_eq_two_mul_comp _ ν.im]
  have hw : -(I * (I * (y : ℂ))) / 2 = ((y / 2 : ℝ) : ℂ) := by
    rw [show -(I * (I * (y : ℂ))) = -(I ^ 2) * y by ring, I_sq]; push_cast; ring
  rw [hw]
  have hpt : ∀ τ : ℝ, (y : ℂ) ^ (-((σ : ℂ) + ((2 * τ - ν.im : ℝ) : ℂ) * I)) *
      mellin (hankelK ν) (σ + ((2 * τ - ν.im : ℝ) : ℂ) * I) =
      (Gamma (c + τ * I) * Gamma (c + τ * I - ν) *
        ((y / 2 : ℝ) : ℂ) ^ (ν - 2 * (c + τ * I))) / 2 := fun τ => by
    have hs : (σ : ℂ) + ((2 * τ - ν.im : ℝ) : ℂ) * I = 2 * (c + τ * I) - ν := by
      apply Complex.ext <;> simp [σ]
    rw [hs, (mellin_hankelK (s := 2 * (c + τ * I) - ν) (by
      rw [← hs]; simpa using hσ)).2, ← mul_assoc, cpow_mul_four_cpow hy,
      show -(2 * ((c : ℂ) + τ * I) - ν) = ν - 2 * (c + τ * I) by ring,
      show (2 * ((c : ℂ) + τ * I) - ν + ν) / 2 = c + τ * I by ring,
      show (2 * ((c : ℂ) + τ * I) - ν - ν) / 2 = c + τ * I - ν by ring]
    ring
  simp_rw [hpt]
  rw [integral_div]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring_nf
  rw [I_sq]; ring


/-! ### Holomorphy in `z` -/

theorem norm_cpow_le_of_arg {w q : ℂ} (hw : w ≠ 0) {a M θ : ℝ} (ha : 0 < a) (haw : a ≤ ‖w‖)
    (hwM : ‖w‖ ≤ M) (hθ : |arg w| ≤ θ) :
    ‖w ^ q‖ ≤ (a ^ q.re + M ^ q.re) * Real.exp (θ * |q.im|) := by
  rw [norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg]
  have h1 : ‖w‖ ^ q.re ≤ a ^ q.re + M ^ q.re := by
    rcases le_total 0 q.re with hq | hq
    · have := Real.rpow_le_rpow (norm_nonneg w) hwM hq
      linarith [Real.rpow_nonneg ha.le q.re]
    · have := Real.rpow_le_rpow_of_nonpos ha haw hq
      linarith [Real.rpow_nonneg (ha.le.trans (haw.trans hwM)) q.re]
  have h2 : Real.exp (-(arg w * q.im)) ≤ Real.exp (θ * |q.im|) := by
    apply Real.exp_le_exp.2
    have := neg_abs_le (arg w * q.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg q.im, abs_nonneg (arg w)]
  exact mul_le_mul h1 h2 (by positivity)
    (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (by linarith [norm_nonneg w]) _))

theorem linear_le_exp {η : ℝ} (hη : 0 < η) (A : ℝ) (hA : 0 ≤ A) (τ : ℝ) :
    A + 2 * |τ| ≤ (A + 4 / η) * Real.exp (η / 2 * |τ|) := by
  have h1 := Real.add_one_le_exp (η / 2 * |τ|)
  have h0 : 0 ≤ η / 2 * |τ| := by positivity
  have hE : 1 ≤ Real.exp (η / 2 * |τ|) := Real.one_le_exp h0
  have : 2 * |τ| ≤ 4 / η * Real.exp (η / 2 * |τ|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; nlinarith
  nlinarith

/-- The Mellin–Barnes integrand `Γ(c + iτ) Γ(c + iτ − ν) (−iz/2)^{ν − 2(c + iτ)}`. -/
noncomputable def mbH (ν : ℂ) (c : ℝ) (z : ℂ) (τ : ℝ) : ℂ :=
  Gamma (c + τ * I) * Gamma (c + τ * I - ν) * (-(I * z) / 2) ^ (ν - 2 * (c + τ * I))

theorem differentiableOn_mbH (ν : ℂ) {c : ℝ} (hc : 0 < c) (hcν : ν.re < c) :
    DifferentiableOn ℂ (fun z => ∫ τ : ℝ, mbH ν c z τ) {z | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.im := hz₀
  set w : ℂ → ℂ := fun z => -(I * z) / 2
  have hwre : ∀ z, (w z).re = z.im / 2 := fun z => by simp [w]
  have hw₀ : w z₀ ∈ slitPlane := by rw [mem_slitPlane_iff]; left; rw [hwre]; positivity
  have harg₀ : |arg (w z₀)| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hwre]; positivity))
  set η : ℝ := (π / 2 - |arg (w z₀)|) / 2
  have hη : 0 < η := by simp only [η]; linarith
  -- a ball on which `|arg w| ≤ π/2 − η`, `ℑz ≥ ℑz₀/2`, `‖z‖ ≤ ‖z₀‖ + 1`
  have hcarg : ContinuousAt (fun z => arg (w z)) z₀ :=
    (continuousAt_arg hw₀).comp (by fun_prop)
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.continuousAt_iff.1 hcarg η hη
  set r := min r₁ (min (z₀.im / 2) 1)
  have hr : 0 < r := lt_min hr₁ (lt_min (by positivity) one_pos)
  have hball : ∀ z ∈ Metric.ball z₀ r, |arg (w z)| ≤ π / 2 - η ∧ z₀.im / 4 ≤ ‖w z‖ ∧
      ‖w z‖ ≤ (‖z₀‖ + 1) / 2 ∧ w z ≠ 0 ∧ w z ∈ slitPlane := by
    intro z hz
    have hd : dist z z₀ < r := hz
    have h1 : dist z z₀ < r₁ := hd.trans_le (min_le_left _ _)
    have h2 : dist z z₀ < z₀.im / 2 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : dist z z₀ < 1 := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have himz : z₀.im / 2 ≤ z.im := by
      have := (abs_im_le_norm (z - z₀)).trans_lt
        (show ‖z - z₀‖ < z₀.im / 2 by rw [← dist_eq_norm]; exact h2)
      rw [sub_im, abs_lt] at this; linarith [this.1]
    have hre : z₀.im / 4 ≤ (w z).re := by rw [hwre]; linarith
    have hwn : ‖w z‖ = ‖z‖ / 2 := by simp [w]
    refine ⟨?_, hre.trans (re_le_norm _), ?_, ?_, ?_⟩
    · have := hr₁' h1
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (arg (w z)) (arg (w z₀))
      simp only [η] at *; linarith
    · rw [hwn]
      have := norm_sub_norm_le z z₀
      rw [← dist_eq_norm] at this; linarith
    · intro h; rw [h, zero_re] at hre; linarith
    · rw [mem_slitPlane_iff]; left; linarith
  set a := z₀.im / 4
  set M := (‖z₀‖ + 1) / 2
  have ha : 0 < a := by positivity
  obtain ⟨C₁, hC₁, hG₁⟩ := exists_bound_Gamma_line (w := (c : ℂ)) (by simpa using hc)
    (ε := η / 4) (by positivity)
  obtain ⟨C₂, hC₂, hG₂⟩ := exists_bound_Gamma_line (w := (c : ℂ) - ν) (by simp; linarith)
    (ε := η / 4) (by positivity)
  have hGam : ∀ τ : ℝ, ‖Gamma (c + τ * I) * Gamma (c + τ * I - ν)‖ ≤
      C₁ * C₂ * Real.exp (-((π - η / 2) * |τ|)) := fun τ => by
    rw [norm_mul, show (c : ℂ) + τ * I - ν = (c - ν) + τ * I by ring]
    calc _ ≤ (C₁ * Real.exp (-((π / 2 - η / 4) * |τ|))) * (C₂ * Real.exp (-((π / 2 - η / 4) * |τ|))) :=
          mul_le_mul (hG₁ τ) (hG₂ τ) (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  set p : ℝ → ℂ := fun τ => ν - 2 * (c + τ * I)
  have hpre : ∀ τ, (p τ).re = ν.re - 2 * c := fun τ => by simp [p]
  have hpim : ∀ τ, |(p τ).im| ≤ |ν.im| + 2 * |τ| := fun τ => by
    have : (p τ).im = ν.im - 2 * τ := by simp [p]
    rw [this]; refine (abs_sub _ _).trans ?_; rw [abs_mul]; norm_num
  have hpn : ∀ τ, ‖p τ‖ ≤ (‖ν‖ + 2 * c) + 2 * |τ| := fun τ => by
    simp only [p]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofNat]
    have : ‖(c : ℂ) + τ * I‖ ≤ c + |τ| := (norm_add_le _ _).trans (by simp [abs_of_pos hc])
    linarith
  set B₀ := (a ^ (ν.re - 2 * c) + M ^ (ν.re - 2 * c)) * Real.exp ((π / 2 - η) * |ν.im|)
  set B₁ := (a ^ (ν.re - 2 * c - 1) + M ^ (ν.re - 2 * c - 1)) * Real.exp ((π / 2 - η) * |ν.im|)
  have hwp : ∀ z ∈ Metric.ball z₀ r, ∀ τ : ℝ, ∀ q : ℂ, q.im = (p τ).im →
      ‖w z ^ q‖ ≤ (a ^ q.re + M ^ q.re) * Real.exp ((π / 2 - η) * |ν.im|) *
        Real.exp ((π - 2 * η) * |τ|) := by
    intro z hz τ q hq
    obtain ⟨h1, h2, h3, h4, -⟩ := hball z hz
    refine (norm_cpow_le_of_arg h4 ha h2 h3 h1).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rw [hq]
    have := hpim τ
    have hθ : 0 ≤ π / 2 - η := by simp only [η]; linarith [abs_nonneg (arg (w z₀))]
    nlinarith
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z₀)
    (F := fun z τ => mbH ν c z τ)
    (F' := fun z τ => Gamma (c + τ * I) * Gamma (c + τ * I - ν) *
      (p τ * w z ^ (p τ - 1) * (-I / 2)))
    (bound := fun τ => C₁ * C₂ * (B₁ * ((‖ν‖ + 2 * c + 4 / η))) / 2 *
      Real.exp (-(η / 2 * |τ|)))
    (Metric.ball_mem_nhds z₀ hr)
    (Eventually.of_forall fun z => ?_) ?_ ?_ ?_ ?_ ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  -- measurability of `F z`
  · have hp0 : ∀ τ, p τ ≠ 0 := fun τ h => by
      have := hpre τ; rw [h, zero_re] at this; linarith
    have hpc : Continuous p := by simp only [p]; fun_prop
    refine Continuous.aestronglyMeasurable ?_
    unfold mbH
    exact ((continuous_Gamma_line (w := (c : ℂ)) (by simpa using hc)).mul
      ((continuous_Gamma_line (w := (c : ℂ) - ν) (by simp; linarith)).congr fun τ => by ring)).mul
      (hpc.const_cpow (Or.inr hp0))
  -- integrability at `z₀`
  · have hb := hball z₀ (Metric.mem_ball_self hr)
    refine ((integrable_exp_neg_mul_abs (c := η) hη).const_mul (C₁ * C₂ * B₀)).mono'
      ?_ (Eventually.of_forall fun τ => ?_)
    · have hp0 : ∀ τ, p τ ≠ 0 := fun τ h => by
        have := hpre τ; rw [h, zero_re] at this; linarith
      have hpc : Continuous p := by simp only [p]; fun_prop
      refine Continuous.aestronglyMeasurable ?_
      unfold mbH
      exact ((continuous_Gamma_line (w := (c : ℂ)) (by simpa using hc)).mul
        ((continuous_Gamma_line (w := (c : ℂ) - ν) (by simp; linarith)).congr fun τ => by ring)).mul
        (hpc.const_cpow (Or.inr hp0))
    · have h1 := hwp z₀ (Metric.mem_ball_self hr) τ (p τ) rfl
      rw [hpre τ] at h1
      unfold mbH
      rw [norm_mul]
      calc ‖Gamma (c + τ * I) * Gamma (c + τ * I - ν)‖ * ‖w z₀ ^ p τ‖
          ≤ (C₁ * C₂ * Real.exp (-((π - η / 2) * |τ|))) *
            ((a ^ (ν.re - 2 * c) + M ^ (ν.re - 2 * c)) * Real.exp ((π / 2 - η) * |ν.im|) *
              Real.exp ((π - 2 * η) * |τ|)) :=
            mul_le_mul (hGam τ) h1 (norm_nonneg _) (by positivity)
        _ ≤ C₁ * C₂ * B₀ * Real.exp (-(η * |τ|)) := by
            simp only [B₀]
            rw [show C₁ * C₂ * Real.exp (-((π - η / 2) * |τ|)) *
              ((a ^ (ν.re - 2 * c) + M ^ (ν.re - 2 * c)) * Real.exp ((π / 2 - η) * |ν.im|) *
                Real.exp ((π - 2 * η) * |τ|)) = C₁ * C₂ * ((a ^ (ν.re - 2 * c) + M ^ (ν.re - 2 * c)) *
                Real.exp ((π / 2 - η) * |ν.im|)) * Real.exp (-((π - η / 2) * |τ|) + (π - 2 * η) * |τ|) by
              rw [Real.exp_add]; ring]
            gcongr
            nlinarith [abs_nonneg τ]
  -- measurability of `F' z₀`
  · have hpc : Continuous p := by simp only [p]; fun_prop
    have hw0 := (hball z₀ (Metric.mem_ball_self hr)).2.2.2.1
    refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_Gamma_line (w := (c : ℂ)) (by simpa using hc)).mul
      ((continuous_Gamma_line (w := (c : ℂ) - ν) (by simp; linarith)).congr fun τ => by ring)).mul
      ((hpc.mul ((hpc.sub continuous_const).const_cpow (Or.inl hw0))).mul continuous_const)
  -- the bound on `F'`
  · refine Eventually.of_forall fun τ z hz => ?_
    have h1 := hwp z hz τ (p τ - 1) (by simp)
    have hre1 : (p τ - 1).re = ν.re - 2 * c - 1 := by simp [p]
    rw [hre1] at h1
    have hlin := linear_le_exp hη (‖ν‖ + 2 * c) (by positivity) τ
    have hnorm : ‖Gamma (c + τ * I) * Gamma (c + τ * I - ν) * (p τ * w z ^ (p τ - 1) * (-I / 2))‖ =
        ‖Gamma (c + τ * I) * Gamma (c + τ * I - ν)‖ * (‖p τ‖ * ‖w z ^ (p τ - 1)‖ * (1 / 2)) := by
      simp only [norm_mul, norm_div, norm_neg, norm_I, RCLike.norm_ofNat]
    rw [hnorm]
    have hA : 0 ≤ (a ^ (ν.re - 2 * c - 1) + M ^ (ν.re - 2 * c - 1)) *
        Real.exp ((π / 2 - η) * |ν.im|) * Real.exp ((π - 2 * η) * |τ|) := by
      have : 0 ≤ M := by positivity
      positivity
    calc ‖Gamma (c + τ * I) * Gamma (c + τ * I - ν)‖ * (‖p τ‖ * ‖w z ^ (p τ - 1)‖ * (1 / 2))
        ≤ (C₁ * C₂ * Real.exp (-((π - η / 2) * |τ|))) *
          (((‖ν‖ + 2 * c + 4 / η) * Real.exp (η / 2 * |τ|)) *
            ((a ^ (ν.re - 2 * c - 1) + M ^ (ν.re - 2 * c - 1)) * Real.exp ((π / 2 - η) * |ν.im|) *
              Real.exp ((π - 2 * η) * |τ|)) * (1 / 2)) :=
          mul_le_mul (hGam τ) (mul_le_mul (mul_le_mul ((hpn τ).trans hlin) h1 (norm_nonneg _)
            (by positivity)) le_rfl (by norm_num) (by positivity)) (by positivity) (by positivity)
      _ = C₁ * C₂ * (B₁ * (‖ν‖ + 2 * c + 4 / η)) / 2 *
            Real.exp (-((π - η / 2) * |τ|) + η / 2 * |τ| + (π - 2 * η) * |τ|) := by
          simp only [B₁]; rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ C₁ * C₂ * (B₁ * (‖ν‖ + 2 * c + 4 / η)) / 2 * Real.exp (-(η / 2 * |τ|)) := by
          have hB : 0 ≤ C₁ * C₂ * (B₁ * (‖ν‖ + 2 * c + 4 / η)) / 2 := by
            have : 0 ≤ M := by positivity
            positivity
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
          nlinarith [abs_nonneg τ]
  -- integrability of the bound
  · exact (integrable_exp_neg_mul_abs (c := η / 2) (by positivity)).const_mul _
  -- the derivative
  · refine Eventually.of_forall fun τ z hz => ?_
    have hs := (hball z hz).2.2.2.2
    have hw' : HasDerivAt w (-I / 2) z := by
      have := ((hasDerivAt_id z).const_mul I).neg.div_const 2
      exact this.congr_deriv (by simp)
    have := (hw'.cpow_const (c := p τ) hs).const_mul (Gamma (c + τ * I) * Gamma (c + τ * I - ν))
    exact this


/-- **DLMF 10.9.24**: for `0 < ph z < π` and `c > max(ℜν, 0)`,
`H^{(1)}_ν(z) = −e^{−νπi/2}/(2π²) ∫_{c−i∞}^{c+i∞} Γ(t) Γ(t − ν) (−½iz)^{ν−2t} dt`
(`t = c + iτ`, `dt = i dτ`). -/
theorem dlmf_10_9_24 (ν : ℂ) {c : ℝ} (hc : 0 < c) (hcν : ν.re < c) {z : ℂ} (hz : 0 < z.im) :
    hankelH1 ν z = -(cexp (-(ν * π * I / 2)) / (2 * π ^ 2)) *
      (I * ∫ τ : ℝ, Gamma (c + τ * I) * Gamma (c + τ * I - ν) *
        (-(I * z) / 2) ^ (ν - 2 * (c + τ * I))) := by
  set U : Set ℂ := {z | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (hankelH1 ν) U := fun w hw =>
    analyticOnNhd_hankelH1 ν w (by rw [mem_slitPlane_iff]; right; exact ne_of_gt hw)
  have hg : AnalyticOnNhd ℂ (fun z => -(cexp (-(ν * π * I / 2)) / (2 * π ^ 2)) *
      (I * ∫ τ : ℝ, mbH ν c z τ)) U :=
    (((differentiableOn_mbH ν hc hcν).const_mul I).const_mul _).analyticOnNhd hUo
  have hφ : Tendsto (fun y : ℝ => I * y) (𝓝[≠] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc' : Continuous fun y : ℝ => I * y := by fun_prop
      exact (hc'.tendsto' 1 I (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      intro h; apply hy
      have : (y : ℂ) = 1 := by
        have := congrArg (· * (-I)) h
        rw [show I * (y : ℂ) * -I = -(I ^ 2) * y by ring, I_sq, show I * -I = -(I ^ 2) by ring,
          I_sq] at this
        simpa using this
      exact_mod_cast this
  have hfreq : ∃ᶠ w in 𝓝[≠] I, hankelH1 ν w = -(cexp (-(ν * π * I / 2)) / (2 * π ^ 2)) *
      (I * ∫ τ : ℝ, mbH ν c w τ) := by
    refine hφ.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y hy
    exact hankelH1_mb_ray ν hc hcν hy
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc (show I ∈ U by simp [U]) hfreq hz

open ComplexConjugate in
/-- **DLMF 10.9.25**: for `−π < ph z < 0` and `c > max(ℜν, 0)`,
`H^{(2)}_ν(z) = e^{νπi/2}/(2π²) ∫_{c−i∞}^{c+i∞} Γ(t) Γ(t − ν) (½iz)^{ν−2t} dt`. -/
theorem dlmf_10_9_25 (ν : ℂ) {c : ℝ} (hc : 0 < c) (hcν : ν.re < c) {z : ℂ} (hz : z.im < 0) :
    hankelH2 ν z = cexp (ν * π * I / 2) / (2 * π ^ 2) *
      (I * ∫ τ : ℝ, Gamma (c + τ * I) * Gamma (c + τ * I - ν) *
        (I * z / 2) ^ (ν - 2 * (c + τ * I))) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  have h := dlmf_10_9_24 (conj ν) (c := c) hc (by simpa using hcν) (z := conj z) (by simpa using hz)
  rw [hankelH1_conj_general ν (arg_ne_pi_of_im_ne hz.ne) hz0] at h
  have h2 := congrArg conj h
  rw [conj_conj] at h2
  rw [h2]
  have hx : (I * z / 2).arg ≠ π := fun h => by
    have := (arg_eq_pi_iff.1 h).1; simp at this; linarith
  have e : ∀ τ : ℝ, conj (Gamma (c + τ * I) * Gamma (c + τ * I - conj ν) *
      (-(I * conj z) / 2) ^ (conj ν - 2 * (c + τ * I))) =
      Gamma (c + ((-τ : ℝ) : ℂ) * I) * Gamma (c + ((-τ : ℝ) : ℂ) * I - ν) *
        (I * z / 2) ^ (ν - 2 * (c + ((-τ : ℝ) : ℂ) * I)) := fun τ => by
    have hw : -(I * conj z) / 2 = conj (I * z / 2) := by
      simp only [map_div₀, map_mul, conj_I, map_ofNat]; ring
    have hq : conj ν - 2 * (c + τ * I) = conj (ν - 2 * (c + ((-τ : ℝ) : ℂ) * I)) := by
      simp only [map_sub, map_mul, map_add, conj_ofReal, conj_I, map_ofNat]; push_cast; ring
    rw [hw, hq, conj_cpow _ _ hx]
    simp only [map_mul, conj_conj]
    rw [← Complex.Gamma_conj, ← Complex.Gamma_conj]
    congr 2 <;> congr 1 <;> simp only [map_sub, map_add, map_mul, conj_ofReal, conj_I,
      conj_conj] <;> push_cast <;> ring
  rw [map_mul, map_mul, ← integral_conj]
  simp_rw [e]
  rw [integral_neg_eq_self (fun τ : ℝ => Gamma (c + (τ : ℂ) * I) * Gamma (c + (τ : ℂ) * I - ν) *
    (I * z / 2) ^ (ν - 2 * (c + (τ : ℂ) * I)))]
  simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat, conj_conj, map_pow,
    ← Complex.exp_conj]
  ring_nf

end Azurite.DLMF
