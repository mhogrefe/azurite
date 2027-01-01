/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section43Gauss
public import Azurite.Texts.DLMF.Chapter10.Section32Prod
public import Azurite.Texts.DLMF.Chapter4.Section29InvHyp
public import Azurite.Texts.DLMF.Chapter4.Section38

@[expose] public section

/-!
# DLMF §10.43(iv): Integrals of products `K_μ(at)J_ν(bt)`

* **10.43.26** for complex `a`, `b` with `ℜa > |ℑb|`: for `a > |b|` integrate the series of `J_ν(bt)`
  termwise, then continue analytically in `a`. (`wsK` in `Section22WSK` has `b > 0` and `ℜν ≥ 0`.)
* **10.43.27** is the case in which the hypergeometric function is a power.
* **10.43.20**, **10.43.21** are the cases `μ = 0`, `ν = ∓½`; the second uses
  `z𝐅(1, 1; 3/2; −z²) ∝ arcsinh z/(1 + z²)^{1/2}` (15.4.5).

In 10.43.26 and 10.43.27 `b ≠ 0` (for `b = 0` the powers `b^ν` are degenerate).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### Bounds -/

/-- `‖K_ν(w)‖ ≤ e^{−β}K_{ℜν}(ρ)` for `ℜw ≥ β + ρ`, `β ≥ 0`, `ρ > 0`. -/
theorem norm_besselK_le_exp (ν : ℂ) {w : ℂ} {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hw : β + ρ ≤ w.re) :
    ‖besselK ν w‖ ≤ Real.exp (-β) * ‖besselK (ν.re : ℂ) (ρ : ℂ)‖ := by
  have hr : ∀ t : ℝ, besselKf ρ (ν.re : ℂ) t =
      ((Real.exp (-(ρ * Real.cosh t) - ν.re * t) : ℝ) : ℂ) := fun t => by
    rw [besselKf]; push_cast; rfl
  have hρ' : 0 < (ρ : ℂ).re := by simpa using hρ
  have hi := (integrable_besselKf hρ' (ν.re : ℂ)).norm
  have h1 := integral_besselKf (by linarith : 0 < w.re) ν
  have h2 := integral_besselKf hρ' (ν.re : ℂ)
  have hn : ∫ t : ℝ, ‖besselKf ρ (ν.re : ℂ) t‖ = 2 * ‖besselK (ν.re : ℂ) (ρ : ℂ)‖ := by
    have : ‖(2 : ℂ) * besselK (ν.re : ℂ) (ρ : ℂ)‖ = 2 * ‖besselK (ν.re : ℂ) (ρ : ℂ)‖ := by
      rw [norm_mul, RCLike.norm_ofNat]
    rw [← this, ← h2]
    simp only [hr]
    rw [integral_complex_ofReal, norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [norm_real]
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  have hb : ‖∫ t : ℝ, besselKf w ν t‖ ≤ ∫ t : ℝ, Real.exp (-β) * ‖besselKf ρ (ν.re : ℂ) t‖ := by
    refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun t => ?_)
    rw [besselKf, besselKf, norm_exp, norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hc := Real.one_le_cosh t
    have h3 := mul_le_mul_of_nonneg_right hw (Real.cosh_pos t).le
    simp only [sub_re, neg_re, re_mul_ofReal, ofReal_re]
    nlinarith
  rw [h1, norm_mul, RCLike.norm_ofNat, integral_const_mul, hn] at hb
  linarith

/-- `‖J_μ(bt)‖ ≤ K(t^{ℜμ} + t^{ℜμ+|ℜμ|})e^{|ℑb|t}`. -/
theorem exists_norm_besselJ_mul_le_im (μ : ℂ) {b : ℂ} (hb : b ≠ 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
    ‖besselJ μ (b * t)‖ ≤ K * ((t ^ μ.re + t ^ (μ.re + |μ.re|)) * Real.exp (|b.im| * t)) := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound hb (ρ := ‖μ‖) (norm_nonneg _)
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_mul_le_exp μ hb
  refine ⟨A + K, by positivity, fun t ht => ?_⟩
  have hexp : 1 ≤ Real.exp (|b.im| * t) := Real.one_le_exp (by positivity)
  have p1 : 0 < t ^ μ.re := Real.rpow_pos_of_pos ht _
  have p2 : 0 < t ^ (μ.re + |μ.re|) := Real.rpow_pos_of_pos ht _
  rcases le_total t 1 with h1 | h1
  · calc _ ≤ A * t ^ μ.re * 1 := by rw [mul_one]; exact hA μ le_rfl t ht h1
      _ ≤ (A + K) * (t ^ μ.re + t ^ (μ.re + |μ.re|)) * Real.exp (|b.im| * t) := by
          gcongr <;> linarith
      _ = _ := by ring
  · have h2 : 1 ≤ t ^ (μ.re + |μ.re|) :=
      Real.one_le_rpow h1 (by linarith [neg_abs_le μ.re])
    calc _ ≤ K * 1 * Real.exp (|b.im| * t) := by rw [mul_one]; exact hK t h1
      _ ≤ (A + K) * (t ^ μ.re + t ^ (μ.re + |μ.re|)) * Real.exp (|b.im| * t) := by
          gcongr <;> linarith
      _ = _ := by ring

/-! ### `K_ν(zt)J_μ(bt)` for complex `b` -/

/-- `t^{−λ}K_ν(zt)J_μ(bt)`. -/
noncomputable def kjF (b l μ ν z : ℂ) (t : ℝ) : ℂ :=
  besselK ν (z * t) * ((t : ℂ) ^ (-l) * besselJ μ (b * t))

/-- The value of `∫₀^∞ t^{−λ}K_ν(zt)J_μ(bt)dt`. -/
noncomputable def kjValue (b l μ ν z : ℂ) : ℂ :=
  1 / 4 * (b / 2) ^ μ * (1 / 2 * z) ^ (-(μ - l + 1)) *
    (Gamma ((μ - l + 1 + ν) / 2) * Gamma ((μ - l + 1 - ν) / 2)) *
      hyp2F1Reg ((μ - l + 1 + ν) / 2) ((μ - l + 1 - ν) / 2) (μ + 1) (-(b ^ 2 / z ^ 2))

/-- The case `x > |b|`: expand `J_μ(bt)` and integrate termwise. -/
theorem integral_kj_real (b : ℂ) {l μ ν : ℂ} (h : |ν.re| < (μ - l + 1).re) {x : ℝ}
    (hx : ‖b‖ < x) : ∫ t in Ioi (0 : ℝ), kjF b l μ ν x t = kjValue b l μ ν x := by
  have hx0 : 0 < x := (norm_nonneg b).trans_lt hx
  set s := μ - l + 1 with hs
  have hsk : ∀ k : ℕ, |ν.re| < (s + 2 * k).re := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : (s + 2 * k).re = s.re + 2 * k := by simp
    rw [e]; linarith
  have half : ∀ w : ℂ, (w / 2).re = w.re / 2 := fun w => by
    rw [show w / 2 = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring, re_ofReal_mul]; ring
  have h' := abs_lt.1 h
  have hA : 0 < ((s + ν) / 2).re := by rw [half, add_re]; linarith
  have hB : 0 < ((s - ν) / 2).re := by rw [half, sub_re]; linarith
  set P := (b / 2) ^ μ with hP
  set F : ℕ → ℝ → ℂ := fun k t => P * (besselC μ k * (b / 2) ^ (2 * k)) *
    (besselK ν (x * t) * (t : ℂ) ^ ((s + 2 * k) - 1)) with hF
  have hFi : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    (integral_besselK_mellin (hsk k) hx0).1.const_mul _
  have hGk : ∀ (σ ν : ℂ) (k : ℕ), 0 < ((σ + ν) / 2).re → 0 < ((σ - ν) / 2).re →
      Gamma ((σ + 2 * k + ν) / 2) * Gamma ((σ + 2 * k - ν) / 2) =
        Gamma ((σ + ν) / 2) * Gamma ((σ - ν) / 2) *
          (riseProd ((σ + ν) / 2) k * riseProd ((σ - ν) / 2) k) := fun σ ν k h1 h2 => by
    rw [show (σ + 2 * k + ν) / 2 = (σ + ν) / 2 + k by ring,
      show (σ + 2 * k - ν) / 2 = (σ - ν) / 2 + k by ring, Gamma_add_nat_eq_riseProd h1,
      Gamma_add_nat_eq_riseProd h2]; ring
  have hx2 : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hpk : ∀ (σ : ℂ) (k : ℕ), ((x / 2 : ℝ) : ℂ) ^ (-(σ + 2 * k)) =
      ((x / 2 : ℝ) : ℂ) ^ (-σ) * (((x / 2 : ℝ) : ℂ) ^ (2 * k))⁻¹ := fun σ k => by
    rw [neg_add, cpow_add _ _ hx2, cpow_neg _ (2 * (k : ℂ)),
      show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
  -- summability of the norms, through the real case
  set σ : ℝ := s.re with hσ
  have hr1 : 0 < (((σ : ℂ) + (ν.re : ℂ)) / 2).re := by
    rw [half, add_re, ofReal_re, ofReal_re]; linarith
  have hr2 : 0 < (((σ : ℂ) - (ν.re : ℂ)) / 2).re := by
    rw [half, sub_re, ofReal_re, ofReal_re]; linarith
  have hratio : ‖(((‖b‖ / x) ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hx0).2 hx) two_ne_zero
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    have hS := (summable_norm_hypReg (((σ : ℂ) + (ν.re : ℂ)) / 2) (((σ : ℂ) - (ν.re : ℂ)) / 2)
      (μ + 1) hratio).mul_left (‖P‖ * ‖1 / 4 * ((x / 2 : ℝ) : ℂ) ^ (-(σ : ℂ))‖ *
        ‖Gamma (((σ : ℂ) + (ν.re : ℂ)) / 2) * Gamma (((σ : ℂ) - (ν.re : ℂ)) / 2)‖)
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) hS
    have hm := integral_besselK_mellin (s := (σ : ℂ) + 2 * k) (ν := (ν.re : ℂ)) (by
      have := hsk k
      have e : (s + 2 * k).re = s.re + 2 * k := by simp
      have e2 : ((σ : ℂ) + 2 * k).re = σ + 2 * k := by simp
      rw [ofReal_re, e2]; rwa [e] at this) hx0
    -- the norm of the real Mellin integral
    have hreal : ∀ t ∈ Ioi (0 : ℝ), besselK (ν.re : ℂ) (x * t) * (t : ℂ) ^ ((σ : ℂ) + 2 * k - 1) =
        ((‖besselK (ν.re : ℂ) (x * t)‖ * t ^ (σ + 2 * k - 1) : ℝ) : ℂ) := fun t ht => by
      have h1 := norm_besselK_real ν.re (x * t) (mul_pos hx0 ht)
      rw [ofReal_mul x t] at h1
      rw [h1, ofReal_mul, ofReal_cpow (le_of_lt ht)]
      simp only [norm_real, norm_norm]
      push_cast; rfl
    have hmI : IntegrableOn (fun t : ℝ => ‖besselK (ν.re : ℂ) (x * t)‖ * t ^ (σ + 2 * k - 1))
        (Ioi 0) := by
      refine hm.1.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [hreal t ht, norm_real, Real.norm_of_nonneg (by positivity)]
    have hmv : ∫ t in Ioi (0 : ℝ), ‖besselK (ν.re : ℂ) (x * t)‖ * t ^ (σ + 2 * k - 1) =
        ‖1 / 4 * ((x / 2 : ℝ) : ℂ) ^ (-((σ : ℂ) + 2 * k)) *
          (Gamma (((σ : ℂ) + 2 * k + (ν.re : ℂ)) / 2) *
            Gamma (((σ : ℂ) + 2 * k - (ν.re : ℂ)) / 2))‖ := by
      rw [← hm.2, setIntegral_congr_fun measurableSet_Ioi hreal, integral_complex_ofReal, norm_real,
        Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht => by
          have ht0 : (0 : ℝ) < t := ht
          positivity)]
    have hle : ∫ t in Ioi (0 : ℝ), ‖F k t‖ ≤ ‖P * (besselC μ k * (b / 2) ^ (2 * k))‖ *
        ∫ t in Ioi (0 : ℝ), ‖besselK (ν.re : ℂ) (x * t)‖ * t ^ (σ + 2 * k - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hFi k).norm (hmI.const_mul _) measurableSet_Ioi fun t ht => ?_
      have ht0 : (0 : ℝ) < t := ht
      simp only [hF]
      rw [norm_mul _ (_ * _), norm_mul (besselK _ _), norm_cpow_ofReal_pos ht]
      have e3 : (s + 2 * (k : ℂ) - 1).re = σ + 2 * k - 1 := by simp [hσ]
      have h1 := norm_besselK_le ν (w := (x : ℂ) * t) (ρ := x * t) (by positivity)
        (by rw [← ofReal_mul, ofReal_re])
      rw [ofReal_mul] at h1
      rw [e3]
      gcongr
    refine hle.trans (le_of_eq ?_)
    rw [hmv, hGk _ _ k hr1 hr2, hpk, hypRegCoeff, besselC, show μ + 1 + (k : ℂ) = μ + k + 1 by ring]
    simp only [norm_mul, norm_div, norm_pow, norm_inv, norm_real, norm_neg, norm_one, one_pow, norm_norm]
    have n2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg two_pos.le, n2]
    have e5 : (‖b‖ / 2) ^ (2 * k) * ((x / 2) ^ (2 * k))⁻¹ = ((‖b‖ / x) ^ 2) ^ k := by
      rw [← div_eq_mul_inv, ← div_pow, ← pow_mul]; congr 1; field_simp
    rw [← e5]
    ring
  have hH := hasSum_integral_of_summable_integral_norm hFi hsum
  have hlhs : ∫ t in Ioi (0 : ℝ), ∑' k, F k t = ∫ t in Ioi (0 : ℝ), kjF b l μ ν x t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have e : ∀ k : ℕ, F k t = P * (t : ℂ) ^ (s - 1) * besselK ν (x * t) *
        (besselC μ k * (1 / 4 * (b * t) ^ 2) ^ k) := fun k => by
      simp only [hF]
      rw [show s + 2 * (k : ℂ) - 1 = (s - 1) + ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_add _ _ htc, cpow_natCast, show 1 / 4 * (b * t) ^ 2 =
          ((b / 2) * t) ^ 2 by ring, ← pow_mul, mul_pow (b / 2)]
      ring
    simp only [e]
    rw [tsum_mul_left, kjF, besselJ_eq_mul_besselE, besselE,
      show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (b / 2) by ring, ofReal_pos_mul_cpow ht, hs,
      show μ - l + 1 - 1 = -l + μ by ring, cpow_add _ _ htc]
    ring
  have hz : ‖-(b ^ 2 / (x : ℂ) ^ 2)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)] at hratio
    rwa [norm_neg, ← div_pow, norm_pow, norm_div, norm_real, Real.norm_of_nonneg hx0.le]
  rw [← hlhs, ← hH.tsum_eq, kjValue, hyp2F1Reg_eq_series _ _ _ hz, hypRegSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [hF]
  rw [integral_const_mul, (integral_besselK_mellin (hsk k) hx0).2, hGk _ _ k hA hB, hpk, hypRegCoeff,
    besselC, show μ + 1 + (k : ℂ) = μ + k + 1 by ring,
    show 1 / 2 * (x : ℂ) = ((x / 2 : ℝ) : ℂ) by push_cast; ring, neg_pow (b ^ 2 / (x : ℂ) ^ 2)]
  have e5 : (b / 2) ^ (2 * k) * (((x / 2 : ℝ) : ℂ) ^ (2 * k))⁻¹ =
      (b ^ 2 / (x : ℂ) ^ 2) ^ k := by
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
    rw [← div_eq_mul_inv, ← div_pow, ← div_pow b, ← pow_mul]; congr 1
    push_cast; field_simp
  rw [← e5]
  ring

theorem continuousOn_kjF {b : ℂ} (hb : b ≠ 0) (l μ ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (kjF b l μ ν z) (Ioi 0) :=
  (continuousOn_besselK_scaled ν hz).mul
    ((ws_continuousOn_cpow (-l)).mul (continuousOn_besselJ_mul_ofReal μ hb))

theorem exists_kjF_dom {b : ℂ} (hb : b ≠ 0) {l μ ν : ℂ} (h : |ν.re| < (μ - l + 1).re) {A : ℝ}
    (hA : |b.im| < A) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ z : ℂ, A ≤ z.re → ∀ t ∈ Ioi (0 : ℝ), ‖kjF b l μ ν z t‖ ≤ g t := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_mul_le_im μ hb
  have hδ : 0 < A - |b.im| := sub_pos.2 hA
  set δ := A - |b.im| with hδd
  set σ := (μ - l + 1).re with hσ
  have hσ' : σ = μ.re - l.re + 1 := by simp [hσ]
  have m1 := (integral_besselK_mellin (s := (σ : ℂ)) (ν := (ν.re : ℂ)) (by simpa using h) hδ).1.norm
  have m2 := (integral_besselK_mellin (s := ((σ + |μ.re| : ℝ) : ℂ)) (ν := (ν.re : ℂ)) (by
    rw [ofReal_re, ofReal_re]; linarith [abs_nonneg μ.re]) hδ).1.norm
  refine ⟨_, (m1.add m2).const_mul K, fun z hz t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  have h1 := norm_besselK_le_exp ν (w := z * t) (β := |b.im| * t) (ρ := δ * t) (by positivity)
    (by positivity) (by rw [re_mul_ofReal, ← add_mul, hδd]; gcongr; linarith)
  rw [ofReal_mul] at h1
  have e1 : ((σ : ℂ) - 1).re = -l.re + μ.re := by simp; linarith
  have e2 : (((σ + |μ.re| : ℝ) : ℂ) - 1).re = -l.re + (μ.re + |μ.re|) := by simp; linarith
  simp only [Pi.add_apply]
  rw [kjF, norm_mul, norm_mul, norm_mul (besselK _ _), norm_mul (besselK _ _),
    norm_cpow_ofReal_pos ht0, norm_cpow_ofReal_pos ht0, norm_cpow_ofReal_pos ht0, e1, e2, neg_re,
    Real.rpow_add ht0, Real.rpow_add ht0 (-l.re) (μ.re + |μ.re|)]
  have hE : Real.exp (-(|b.im| * t)) * Real.exp (|b.im| * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ ≤ Real.exp (-(|b.im| * t)) * ‖besselK (ν.re : ℂ) (δ * t)‖ * (t ^ (-l.re) *
        (K * ((t ^ μ.re + t ^ (μ.re + |μ.re|)) * Real.exp (|b.im| * t)))) := by
        gcongr
        exact hK t ht0
    _ = (Real.exp (-(|b.im| * t)) * Real.exp (|b.im| * t)) * (K * (‖besselK (ν.re : ℂ) (δ * t)‖ *
          (t ^ (-l.re) * t ^ μ.re) + ‖besselK (ν.re : ℂ) (δ * t)‖ *
            (t ^ (-l.re) * t ^ (μ.re + |μ.re|)))) := by ring
    _ = _ := by rw [hE, one_mul]

theorem integrableOn_kjF {b : ℂ} (hb : b ≠ 0) {l μ ν : ℂ} (h : |ν.re| < (μ - l + 1).re) {z : ℂ}
    (hz : |b.im| < z.re) : IntegrableOn (kjF b l μ ν z) (Ioi 0) := by
  obtain ⟨g, hg, hgb⟩ := exists_kjF_dom hb h hz
  exact Integrable.mono' hg ((continuousOn_kjF hb l μ ν ((abs_nonneg _).trans_lt hz)).aestronglyMeasurable
    measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hgb z le_rfl t ht)

theorem differentiableOn_integral_kjF {b : ℂ} (hb : b ≠ 0) {l μ ν : ℂ} (h : |ν.re| < (μ - l + 1).re) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), kjF b l μ ν z t) {z | |b.im| < z.re} := by
  have hKd := differentiableOn_besselK ν
  have hUo : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hJc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-l) * besselJ μ (b * t)) (Ioi 0) :=
    (ws_continuousOn_cpow (-l)).mul (continuousOn_besselJ_mul_ofReal μ hb)
  have hpos : ∀ z ∈ {z : ℂ | |b.im| < z.re}, 0 < z.re := fun z hz => (abs_nonneg _).trans_lt hz
  refine differentiableOn_integral_of_holo (F := fun z (t : ℝ) => kjF b l μ ν z t)
    (F' := fun z (t : ℝ) => deriv (besselK ν) (z * t) * t * ((t : ℂ) ^ (-l) * besselJ μ (b * t)))
    (fun z hz => (continuousOn_kjF hb l μ ν (hpos z hz)).aestronglyMeasurable measurableSet_Ioi)
    (fun z hz => ((((hKd.deriv hUo).continuousOn.comp (by fun_prop)
      fun t (ht : t ∈ Ioi (0 : ℝ)) => mem_halfPlane_mul (hpos z hz) ht).mul (by fun_prop)).mul
        hJc).aestronglyMeasurable measurableSet_Ioi) ?_
  intro z₀ hz₀
  have hz₀' : |b.im| < z₀.re := hz₀
  set r := (z₀.re - |b.im|) / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hre : ∀ z ∈ Metric.closedBall z₀ (2 * r), |b.im| + 2 * r ≤ z.re := fun z hz => by
    have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).1
    rw [mem_closedBall_iff_norm] at hz
    rw [sub_re] at h1; linarith
  obtain ⟨g, hg, hgb⟩ := exists_kjF_dom hb h (A := |b.im| + 2 * r) (by linarith)
  refine ⟨r, hr0, fun z hz => ?_, g, hg, ?_, ?_⟩
  · have := hre z (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hz)
    change |b.im| < z.re; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hzU : z * t ∈ {z : ℂ | 0 < z.re} :=
      mem_halfPlane_mul (by linarith [hre z hz, abs_nonneg b.im]) ht
    have h1 := (hKd.differentiableAt (hUo.mem_nhds hzU)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z * (t : ℂ)) (t : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (t : ℂ)
    exact (h1.comp z h2).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    exact hgb z (hre z hz) t ht

theorem integral_kjF {b : ℂ} (hb : b ≠ 0) {l μ ν : ℂ} (h : |ν.re| < (μ - l + 1).re) {z : ℂ}
    (hz : |b.im| < z.re) : ∫ t in Ioi (0 : ℝ), kjF b l μ ν z t = kjValue b l μ ν z := by
  set U : Set ℂ := {z | |b.im| < z.re} with hU
  have hUo : IsOpen U := isOpen_laplace_halfPlane _
  have hR : DifferentiableOn ℂ (kjValue b l μ ν) U := by
    refine DifferentiableOn.mul (DifferentiableOn.mul_const (DifferentiableOn.const_mul
      (fun z hz => ?_) _) _) ((differentiableOn_hyp2F1Reg _ _ _).comp (fun z hz => ?_)
        fun z hz => laplace_arg1_mem hz)
    · have hz2 : 1 / 2 * z ∈ slitPlane := by
        rw [mem_slitPlane_iff]; left
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
        have : 0 < z.re := (abs_nonneg _).trans_lt hz
        positivity
      exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 * z) z).cpow_const
        hz2).differentiableWithinAt
    · have hd : DifferentiableAt ℂ (fun z : ℂ => b ^ 2 / z ^ 2) z :=
        (differentiableAt_const _).div (differentiableAt_pow 2) (pow_ne_zero 2 (laplace_ne_zero hz))
      exact hd.neg.differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (((‖b‖ + 1 : ℝ)) : ℂ),
      (fun z => ∫ t in Ioi (0 : ℝ), kjF b l μ ν z t) z = kjValue b l μ ν z := by
    have hseq : Tendsto (fun n : ℕ => ((‖b‖ + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (((‖b‖ + 1 : ℝ)) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (‖b‖ + 1)
        rw [add_zero] at h1
        exact (continuous_ofReal.tendsto (‖b‖ + 1)).comp h1
      · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        change ((‖b‖ + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ ((‖b‖ + 1 : ℝ) : ℂ)
        rw [Ne, ofReal_inj]; linarith
    refine hseq.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact integral_kj_real b h (by linarith)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_integral_kjF hb h).analyticOnNhd hUo) (hR.analyticOnNhd hUo)
    (isPreconnected_laplace_halfPlane _)
    (show |b.im| < (((‖b‖ + 1 : ℝ)) : ℂ).re by rw [ofReal_re]; linarith [abs_im_le_norm b]) hfreq hz

/-! ### DLMF 10.43.26 -/

/-- **DLMF 10.43.26** (`ℜ(ν + 1 − λ) > |ℜμ|`, `ℜa > |ℑb|`, `b ≠ 0`):
`∫₀^∞ K_μ(at)J_ν(bt)/t^λ dt = b^νΓ(½ν−½λ+½μ+½)Γ(½ν−½λ−½μ+½)/(2^{λ+1}a^{ν−λ+1})·
𝐅((ν−λ+μ+1)/2, (ν−λ−μ+1)/2; ν+1; −b²/a²)`. -/
theorem dlmf_10_43_26 {μ ν l a b : ℂ} (h : |μ.re| < (ν + 1 - l).re) (hb : b ≠ 0) (hab : |b.im| < a.re) :
    IntegrableOn (fun t : ℝ => besselK μ (a * t) * besselJ ν (b * t) / (t : ℂ) ^ l) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), besselK μ (a * t) * besselJ ν (b * t) / (t : ℂ) ^ l =
      b ^ ν * Gamma (1 / 2 * ν - 1 / 2 * l + 1 / 2 * μ + 1 / 2) *
        Gamma (1 / 2 * ν - 1 / 2 * l - 1 / 2 * μ + 1 / 2) / (2 ^ (l + 1) * a ^ (ν - l + 1)) *
          hyp2F1Reg ((ν - l + μ + 1) / 2) ((ν - l - μ + 1) / 2) (ν + 1) (-(b ^ 2 / a ^ 2)) := by
  have h' : |μ.re| < (ν - l + 1).re := by rwa [show ν - l + 1 = ν + 1 - l by ring]
  have e : ∀ t : ℝ, kjF b l ν μ a t = besselK μ (a * t) * besselJ ν (b * t) / (t : ℂ) ^ l := fun t => by
    rw [kjF, cpow_neg]; ring
  have h1 := integrableOn_kjF hb h' hab
  have h2 := integral_kjF hb h' hab
  simp only [e] at h2
  refine ⟨h1.congr_fun (fun t _ => e t) measurableSet_Ioi, ?_⟩
  have hh : ∀ x c : ℂ, (1 / 2 * x) ^ c = ((1 / 2 : ℝ) : ℂ) ^ c * x ^ c := fun x c => by
    rw [show 1 / 2 * x = ((1 / 2 : ℝ) : ℂ) * x by push_cast; ring, ofReal_pos_mul_cpow (by norm_num)]
  have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by norm_num)
  have h2h : (2 : ℂ) ^ (l + 1) = (((1 / 2 : ℝ) : ℂ) ^ (l + 1))⁻¹ := by
    rw [show ((1 / 2 : ℝ) : ℂ) = 2⁻¹ by push_cast; ring, inv_cpow _ _ (by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]
      exact Real.pi_pos.ne), inv_inv]
  have hq : 1 / 4 * ((1 / 2 : ℝ) : ℂ) ^ ν * ((1 / 2 : ℝ) : ℂ) ^ (-(ν - l + 1)) =
      ((1 / 2 : ℝ) : ℂ) ^ (l + 1) := by
    rw [show (1 / 4 : ℂ) = ((1 / 2 : ℝ) : ℂ) ^ (2 : ℂ) by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; push_cast; norm_num,
      ← cpow_add _ _ hhalf, ← cpow_add _ _ hhalf]
    congr 1; ring
  rw [h2, kjValue, show b / 2 = 1 / 2 * b by ring, hh, hh, cpow_neg a, h2h, ← hq,
    show (ν - l + 1 + μ) / 2 = 1 / 2 * ν - 1 / 2 * l + 1 / 2 * μ + 1 / 2 by ring,
    show (ν - l + 1 - μ) / 2 = 1 / 2 * ν - 1 / 2 * l - 1 / 2 * μ + 1 / 2 by ring,
    show (ν - l + μ + 1) / 2 = 1 / 2 * ν - 1 / 2 * l + 1 / 2 * μ + 1 / 2 by ring,
    show (ν - l - μ + 1) / 2 = 1 / 2 * ν - 1 / 2 * l - 1 / 2 * μ + 1 / 2 by ring]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-! ### Two special cases of `𝐅` -/

theorem hyp2F1Reg_comm (a b c : ℂ) {z : ℂ} (hz : z ∈ cutOne) : hyp2F1Reg a b c z = hyp2F1Reg b a c z :=
  (isHypRegCont_hyp2F1Reg a b c).unique ⟨differentiableOn_hyp2F1Reg b a c, fun z hz => by
    rw [hyp2F1Reg_eq_series _ _ _ hz, hypRegSeries_comm]⟩ hz

/-- **DLMF 15.4.6**: `𝐅(c, β; c; z) = (1 − z)^{−β}/Γ(c)`, `ℜc > 0`. -/
theorem hyp2F1Reg_cancel {c : ℂ} (hc : 0 < c.re) (β : ℂ) {z : ℂ} (hz : z ∈ cutOne) :
    hyp2F1Reg c β c z = (1 - z) ^ (-β) / Gamma c :=
  (isHypRegCont_hyp2F1Reg c β c).unique (G := fun z => (1 - z) ^ (-β) / Gamma c)
    ⟨fun z hz => (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 - z) z).cpow_const hz).div_const
      _).differentiableWithinAt, fun _ hz => (hypRegSeries_cancel hc β hz).symm⟩ hz

/-- `(a² + b²)^c = a^{2c}(1 + b²/a²)^c` for `ℜa > |ℑb|`. -/
theorem sq_add_sq_cpow {a b : ℂ} (h : |b.im| < a.re) (c : ℂ) :
    (a ^ 2 + b ^ 2) ^ c = a ^ (2 * c) * (1 + b ^ 2 / a ^ 2) ^ c := by
  have hU := isOpen_laplace_halfPlane |b.im|
  have hd1 : DifferentiableOn ℂ (fun a : ℂ => (a ^ 2 + b ^ 2) ^ c) {a : ℂ | |b.im| < a.re} := fun a ha =>
    ((by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a ^ 2 + b ^ 2) a).cpow_const
      (laplace_sq_add_sq_mem ha)).differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun a : ℂ => a ^ (2 * c) * (1 + b ^ 2 / a ^ 2) ^ c)
      {a : ℂ | |b.im| < a.re} := fun a ha => by
    have hs : a ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left; exact (abs_nonneg _).trans_lt ha
    have hq0 : DifferentiableAt ℂ (fun a : ℂ => b ^ 2 / a ^ 2) a :=
      (differentiableAt_const (b ^ 2)).div (differentiableAt_pow 2) (pow_ne_zero 2 (laplace_ne_zero ha))
    have hq : DifferentiableAt ℂ (fun a : ℂ => 1 + b ^ 2 / a ^ 2) a := hq0.const_add 1
    exact ((differentiableAt_id.cpow_const hs).mul
      (hq.cpow_const (laplace_ratio_mem ha))).differentiableWithinAt
  set A : ℝ := 2 * ‖b‖ + 1 with hA
  have hb0 := norm_nonneg b
  have him : |b.im| ≤ ‖b‖ := abs_im_le_norm b
  have hAm : (A : ℂ) ∈ {a : ℂ | |b.im| < a.re} := by
    change |b.im| < (A : ℂ).re; rw [ofReal_re]; linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hd1.analyticOnNhd hU)
    (hd2.analyticOnNhd hU) (isPreconnected_laplace_halfPlane _) hAm ?_ h
  have e1 : ∀ᶠ a : ℂ in 𝓝 (A : ℂ), 2 * ‖b‖ < a.re :=
    (isOpen_laplace_halfPlane _).mem_nhds (show _ < (A : ℂ).re by rw [ofReal_re]; linarith)
  have e2 : ∀ᶠ a : ℂ in 𝓝 (A : ℂ), 0 < (a ^ 2).re :=
    ((by fun_prop : Continuous fun a : ℂ => (a ^ 2).re).continuousAt).eventually_const_lt
      (by beta_reduce; rw [← ofReal_pow, ofReal_re]; positivity)
  filter_upwards [e1, e2] with a ha1 ha2
  have ha0 : 0 < a.re := by linarith
  have hane : a ≠ 0 := by intro e; rw [e, zero_re] at ha0; exact lt_irrefl _ ha0
  have hna : 2 * ‖b‖ < ‖a‖ := ha1.trans_le (re_le_norm a)
  have hre1 : 0 < (1 + b ^ 2 / a ^ 2).re := by
    have h1 : ‖b ^ 2 / a ^ 2‖ < 1 := by
      rw [norm_div, norm_pow, norm_pow, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ (by linarith) hb0 two_ne_zero
    have h2 := (abs_le.1 (abs_re_le_norm (b ^ 2 / a ^ 2))).1
    rw [add_re, one_re]; linarith
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha2))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre1))
  rw [← sq_cpow ha0, ← mul_cpow ⟨by linarith, by linarith⟩]
  congr 1; field_simp

/-! ### DLMF 10.43.27 -/

/-- **DLMF 10.43.27** (`ℜ(ν + 1) > |ℜμ|`, `ℜa > |ℑb|`, `b ≠ 0`):
`∫₀^∞ t^{μ+ν+1}K_μ(at)J_ν(bt)dt = (2a)^μ(2b)^νΓ(μ+ν+1)/(a²+b²)^{μ+ν+1}`. -/
theorem dlmf_10_43_27 {μ ν a b : ℂ} (h : |μ.re| < (ν + 1).re) (hb : b ≠ 0) (hab : |b.im| < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ + ν + 1) * besselK μ (a * t) * besselJ ν (b * t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ + ν + 1) * besselK μ (a * t) * besselJ ν (b * t) =
      (2 * a) ^ μ * (2 * b) ^ ν * Gamma (μ + ν + 1) / (a ^ 2 + b ^ 2) ^ (μ + ν + 1) := by
  have h' := abs_lt.1 h
  have hν : 0 < (ν + 1).re := (abs_nonneg _).trans_lt h
  have h1 := dlmf_10_43_26 (μ := μ) (ν := ν) (l := -(μ + ν + 1)) (a := a) (b := b) (by
    have e : (ν + 1 - -(μ + ν + 1)).re = 2 * (ν + 1).re + μ.re := by simp; ring
    rw [e]; linarith [h'.1, neg_abs_le μ.re]) hb hab
  have e : ∀ t : ℝ, besselK μ (a * t) * besselJ ν (b * t) / (t : ℂ) ^ (-(μ + ν + 1)) =
      (t : ℂ) ^ (μ + ν + 1) * besselK μ (a * t) * besselJ ν (b * t) := fun t => by
    rw [cpow_neg, div_inv_eq_mul]; ring
  simp only [e] at h1
  refine ⟨h1.1, h1.2.trans ?_⟩
  have ha0 := laplace_ne_zero hab
  have hz := laplace_arg1_mem hab
  have h2a : ∀ x c : ℂ, (2 * x) ^ c = 2 ^ c * x ^ c := fun x c => by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ofReal_pos_mul_cpow two_pos]
  rw [show (ν - -(μ + ν + 1) + μ + 1) / 2 = μ + ν + 1 by ring,
    show (ν - -(μ + ν + 1) - μ + 1) / 2 = ν + 1 by ring, hyp2F1Reg_comm _ _ _ hz,
    hyp2F1Reg_cancel hν _ hz, sub_neg_eq_add 1, sq_add_sq_cpow hab, h2a, h2a,
    show 1 / 2 * ν - 1 / 2 * -(μ + ν + 1) + 1 / 2 * μ + 1 / 2 = μ + ν + 1 by ring,
    show 1 / 2 * ν - 1 / 2 * -(μ + ν + 1) - 1 / 2 * μ + 1 / 2 = ν + 1 by ring,
    show ν - -(μ + ν + 1) + 1 = 2 * (μ + ν + 1) + -μ by ring, cpow_add _ _ ha0, cpow_neg a μ,
    show -(μ + ν + 1) + 1 = -(μ + ν) by ring, cpow_neg 2, cpow_add μ ν two_ne_zero,
    cpow_neg (1 + b ^ 2 / a ^ 2)]
  have g1 := Gamma_ne_zero_of_re_pos hν
  have n1 : a ^ μ ≠ 0 := cpow_ne_zero_iff.2 (Or.inl ha0)
  have n2 : a ^ (2 * (μ + ν + 1)) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl ha0)
  have n3 : (1 + b ^ 2 / a ^ 2) ^ (μ + ν + 1) ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero (laplace_ratio_mem hab)))
  have n4 : (2 : ℂ) ^ μ ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have n5 : (2 : ℂ) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  generalize (1 + b ^ 2 / a ^ 2) ^ (μ + ν + 1) = X at *
  generalize Gamma (ν + 1) = Y at *
  field_simp

/-! ### DLMF 10.43.20 -/

theorem one_add_sq_mem_slitPlane {a : ℂ} (ha : |a.im| < 1) : 1 + a ^ 2 ∈ slitPlane := by
  have := laplace_sq_add_sq_mem (a := 1) (b := a) (by simpa using ha)
  rwa [one_pow] at this

/-- **DLMF 10.43.20** (`|ℑa| < 1`): `∫₀^∞ cos(at)K₀(t)dt = π/(2(1 + a²)^{1/2})`. -/
theorem dlmf_10_43_20 {a : ℂ} (ha : |a.im| < 1) :
    IntegrableOn (fun t : ℝ => Complex.cos (a * t) * besselK 0 t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.cos (a * t) * besselK 0 t = π / (2 * (1 + a ^ 2) ^ (1 / 2 : ℂ)) := by
  by_cases h0 : a = 0
  · subst h0
    have h := dlmf_10_43_18 (ν := 0) (by simp)
    simp only [zero_mul, Complex.cos_zero, one_mul]
    refine ⟨h.1, ?_⟩
    rw [h.2]; simp; ring
  have h := dlmf_10_43_26 (μ := 0) (ν := -1 / 2) (l := -1 / 2) (a := 1) (b := a) (by norm_num) h0
    (by simpa using ha)
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hh : (1 / 2 * a) ^ (-1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) h0))
  set κ := (1 / 2 * a) ^ (-1 / 2 : ℂ) * (1 / (√π : ℝ)) with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero hh (one_div_ne_zero hπ)
  have e : ∀ t ∈ Ioi (0 : ℝ), besselK 0 (1 * t) * besselJ (-1 / 2) (a * t) / (t : ℂ) ^ (-1 / 2 : ℂ) =
      κ * (Complex.cos (a * t) * besselK 0 t) := fun t ht => by
    have hp : (t : ℂ) ^ (-1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 (ne_of_gt ht)))
    rw [one_mul, besselJ_eq_mul_besselE, besselE_neg_half_eq,
      show 1 / 2 * (a * (t : ℂ)) = (t : ℂ) * (1 / 2 * a) by ring, ofReal_pos_mul_cpow ht, hκ]
    generalize (t : ℂ) ^ (-1 / 2 : ℂ) = P at hp ⊢
    generalize (1 / 2 * a) ^ (-1 / 2 : ℂ) = Q
    field_simp
  have hi := h.1.congr_fun e measurableSet_Ioi
  have hi' : IntegrableOn (fun t : ℝ => Complex.cos (a * t) * besselK 0 t) (Ioi 0) := by
    have hi2 : IntegrableOn (fun t : ℝ => κ⁻¹ * (κ * (Complex.cos (a * t) * besselK 0 t))) (Ioi 0) :=
      hi.const_mul κ⁻¹
    exact hi2.congr_fun (fun t _ => inv_mul_cancel_left₀ hκ0 _) measurableSet_Ioi
  refine ⟨hi', ?_⟩
  have h2 := h.2
  have hz := laplace_arg1_mem (a := 1) (b := a) (by simpa using ha)
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    show ((-1 / 2 : ℂ) - -1 / 2 + 0 + 1) / 2 = 1 / 2 by norm_num,
    show ((-1 / 2 : ℂ) - -1 / 2 - 0 + 1) / 2 = 1 / 2 by norm_num,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, hyp2F1Reg_cancel (by norm_num) _ hz,
    show (1 / 2 : ℂ) * (-1 / 2) - 1 / 2 * (-1 / 2) + 1 / 2 * 0 + 1 / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) * (-1 / 2) - 1 / 2 * (-1 / 2) - 1 / 2 * 0 + 1 / 2 = 1 / 2 by norm_num,
    one_cpow, one_pow, div_one, sub_neg_eq_add, Complex.Gamma_one_half_eq, cpow_neg] at h2
  have hs : (1 + a ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero (one_add_sq_mem_slitPlane ha)))
  have hsp : (π : ℂ) ^ (1 / 2 : ℂ) = (√π : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have hpp : ((√π : ℝ) : ℂ) * (√π : ℝ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have ha' : a ^ (-1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl h0)
  have e2 : (1 / 2 * a) ^ (-1 / 2 : ℂ) = 2 ^ (1 / 2 : ℂ) * a ^ (-1 / 2 : ℂ) := by
    rw [show 1 / 2 * a = ((1 / 2 : ℝ) : ℂ) * a by push_cast; ring, ofReal_pos_mul_cpow (by norm_num),
      show ((1 / 2 : ℝ) : ℂ) = 2⁻¹ by push_cast; ring, inv_cpow _ _ (by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]
        exact Real.pi_pos.ne), ← cpow_neg]
    norm_num
  have e3 : (2 : ℂ) ^ (1 / 2 : ℂ) * 2 ^ (1 / 2 : ℂ) = 2 := by
    rw [← cpow_add _ _ two_ne_zero]; norm_num
  have h2n : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  rw [hκ, e2, hsp] at h2
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2n ha') (one_div_ne_zero hπ)) (h2.trans ?_)
  generalize (2 : ℂ) ^ (1 / 2 : ℂ) = T at *
  generalize a ^ (-1 / 2 : ℂ) = B at ha' ⊢
  field_simp
  linear_combination 2 * hpp - (π : ℂ) * e3

/-! ### DLMF 10.43.21 -/

/-- The differential equation of `𝐅(1, 1; 3/2; z)`, once integrated. -/
theorem hypRegSeries_one_one_ode {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) * (hypRegSeries 1 1 (3 / 2) z + 2 * (z * deriv (hypRegSeries 1 1 (3 / 2)) z)) -
      z * hypRegSeries 1 1 (3 / 2) z = (Gamma (3 / 2))⁻¹ := by
  have h1 := hasSum_hypRegSeries 1 1 (3 / 2) hz
  have h2 := hasSum_nat_mul_hypReg 1 1 (3 / 2) hz
  have s1 := h1.add (h2.mul_left 2)
  have s2 := ((h1.mul_left 2).add (h2.mul_left 2)).mul_left z
  have s3 := (hasSum_nat_add_iff' 1).2 s1
  have hrec : ∀ n : ℕ, (2 * (n : ℂ) + 3) * hypRegCoeff 1 1 (3 / 2) (n + 1) =
      (2 * n + 2) * hypRegCoeff 1 1 (3 / 2) n := fun n => by
    have h := hypRegCoeff_succ 1 1 (3 / 2) n
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_left_cancel₀ hn ?_
    linear_combination 2 * h
  have hu := s3.unique (s2.congr_fun fun n => by
    have h := hrec n
    push_cast
    rw [pow_succ]
    linear_combination (z ^ n * z) * h)
  have hc : hypRegCoeff 1 1 (3 / 2) 0 = (Gamma (3 / 2))⁻¹ := by simp [hypRegCoeff, riseProd]
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_one,
    hc] at hu
  linear_combination hu

/-- **DLMF 15.4.5** (with `z = −a²`): `aΓ(3/2)𝐅(1, 1; 3/2; −a²) = arcsinh a/(1 + a²)^{1/2}`, `|ℑa| < 1`. -/
theorem mul_hyp2F1Reg_one_one {a : ℂ} (ha : |a.im| < 1) :
    a * hyp2F1Reg 1 1 (3 / 2) (-a ^ 2) =
      (Gamma (3 / 2))⁻¹ * (arcsinhD a * ((1 + a ^ 2) ^ (1 / 2 : ℂ))⁻¹) := by
  set U : Set ℂ := {a | |a.im| < 1} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUc : IsPreconnected U := by
    have : U = Complex.imCLM ⁻¹' Ioo (-1 : ℝ) 1 := by
      ext z; simp [hU, abs_lt]
    rw [this]
    exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hcut : ∀ a ∈ U, -a ^ 2 ∈ cutOne := fun a ha => by
    change 1 - -a ^ 2 ∈ slitPlane
    rw [sub_neg_eq_add]; exact one_add_sq_mem_slitPlane ha
  have hs0 : ∀ a ∈ U, (1 + a ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := fun a ha =>
    cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero (one_add_sq_mem_slitPlane ha)))
  have hroot : ∀ a ∈ U, DifferentiableAt ℂ (fun a : ℂ => (1 + a ^ 2) ^ (1 / 2 : ℂ)) a := fun a ha =>
    (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => 1 + a ^ 2) a).cpow_const (one_add_sq_mem_slitPlane ha)
  have hd1 : DifferentiableOn ℂ (fun a : ℂ => a * hyp2F1Reg 1 1 (3 / 2) (-a ^ 2)) U :=
    differentiableOn_id.mul ((differentiableOn_hyp2F1Reg _ _ _).comp (by fun_prop) hcut)
  have hd2 : DifferentiableOn ℂ (fun a : ℂ => (Gamma (3 / 2))⁻¹ *
      (arcsinhD a * ((1 + a ^ 2) ^ (1 / 2 : ℂ))⁻¹)) U := fun a ha =>
    (((hasDerivAt_arcsinhD (Or.inr ha)).differentiableAt.mul ((hroot a ha).inv
      (hs0 a ha))).const_mul _).differentiableWithinAt
  have h0U : (0 : ℂ) ∈ U := by simp [hU]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hd1.analyticOnNhd hUo)
    (hd2.analyticOnNhd hUo) hUc h0U ?_ ha
  -- on the unit disk
  have hball : ∀ a ∈ Metric.ball (0 : ℂ) 1, a ∈ U := fun a ha =>
    (abs_im_le_norm a).trans_lt (by simpa using ha)
  set H := hypRegSeries 1 1 (3 / 2) with hH
  set u : ℂ → ℂ := fun a => a * H (-a ^ 2) * (1 + a ^ 2) ^ (1 / 2 : ℂ) - (Gamma (3 / 2))⁻¹ * arcsinhD a
    with hu
  have hder : ∀ a ∈ Metric.ball (0 : ℂ) 1, HasDerivAt u 0 a := fun a ha => by
    have hn : ‖-a ^ 2‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by simpa using ha) two_ne_zero
    have d1 : HasDerivAt (fun a : ℂ => -a ^ 2) (-(2 * a)) a := by
      have d : HasDerivAt (fun a : ℂ => -a ^ 2) _ a := (hasDerivAt_pow 2 a).neg
      exact d.congr_deriv (by simp)
    have d2 : HasDerivAt (fun a : ℂ => H (-a ^ 2)) (deriv H (-a ^ 2) * -(2 * a)) a := by
      have d : HasDerivAt H (deriv H (-a ^ 2)) (-a ^ 2) :=
        (hasDerivAt_hypRegSeries 1 1 (3 / 2) hn).differentiableAt.hasDerivAt
      exact d.comp a d1
    have d6 : HasDerivAt (fun a : ℂ => a * H (-a ^ 2)) (1 * H (-a ^ 2) + a * (deriv H (-a ^ 2) * -(2 * a))) a :=
      (hasDerivAt_id' a).mul d2
    have d3 : HasDerivAt (fun a : ℂ => 1 + a ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_pow 2 a).const_add 1
    have hsl := one_add_sq_mem_slitPlane (hball a ha)
    have d4 := d3.cpow_const (c := 1 / 2) hsl
    have hne := slitPlane_ne_zero hsl
    have hr := hs0 a (hball a ha)
    have hr2 : (1 + a ^ 2) ^ (1 / 2 : ℂ) * (1 + a ^ 2) ^ (1 / 2 : ℂ) = 1 + a ^ 2 := by
      rw [← cpow_add _ _ hne]; norm_num
    have hr3 : (1 + a ^ 2) ^ (1 / 2 - 1 : ℂ) = ((1 + a ^ 2) ^ (1 / 2 : ℂ))⁻¹ := by
      rw [← cpow_neg]; norm_num
    have d5 : HasDerivAt u _ a := (d6.mul d4).sub
      ((hasDerivAt_arcsinhD (Or.inr (hball a ha))).const_mul (Gamma (3 / 2))⁻¹)
    refine d5.congr_deriv ?_
    have ode := hypRegSeries_one_one_ode hn
    rw [← hH] at ode
    rw [hr3, ← ode]
    generalize (1 + a ^ 2) ^ (1 / 2 : ℂ) = R at hr hr2 ⊢
    generalize deriv H (-a ^ 2) = H1
    generalize H (-a ^ 2) = H0
    field_simp
    linear_combination (H0 - 2 * a ^ 2 * H1) * hr2
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with a ha
  have hc := (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := u)
    (fun a ha => (hder a ha).differentiableAt.differentiableWithinAt) (fun a ha => by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball ha, (hder a ha).hasFDerivAt.fderiv]; ext; simp)
    ha (Metric.mem_ball_self one_pos)
  have hu0 : u 0 = 0 := by simp [hu, arcsinhD_zero]
  rw [hu0] at hc
  have hn : ‖-a ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by simpa using ha) two_ne_zero
  have hr := hs0 a (hball a ha)
  simp only [hu] at hc
  rw [hyp2F1Reg_eq_series _ _ _ hn, ← hH, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ hr]
  exact sub_eq_zero.1 hc

/-- **DLMF 10.43.21** (`|ℑa| < 1`): `∫₀^∞ sin(at)K₀(t)dt = arcsinh a/(1 + a²)^{1/2}`. -/
theorem dlmf_10_43_21 {a : ℂ} (ha : |a.im| < 1) :
    IntegrableOn (fun t : ℝ => Complex.sin (a * t) * besselK 0 t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.sin (a * t) * besselK 0 t = arcsinhD a / (1 + a ^ 2) ^ (1 / 2 : ℂ) := by
  by_cases h0 : a = 0
  · subst h0
    simp [arcsinhD_zero]
  have h := dlmf_10_43_26 (μ := 0) (ν := 1 / 2) (l := -1 / 2) (a := 1) (b := a) (by norm_num) h0
    (by simpa using ha)
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hh : (1 / 2 * a) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) h0))
  set κ := (1 / 2 * a) ^ (1 / 2 : ℂ) * (2 / ((√π : ℝ) * a)) with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero hh (div_ne_zero two_ne_zero (mul_ne_zero hπ h0))
  have e : ∀ t ∈ Ioi (0 : ℝ), besselK 0 (1 * t) * besselJ (1 / 2) (a * t) / (t : ℂ) ^ (-1 / 2 : ℂ) =
      κ * (Complex.sin (a * t) * besselK 0 t) := fun t ht => by
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have hp : (t : ℂ) ^ (-1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl htc)
    have hpt : (t : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) * (t : ℂ) ^ (-1 / 2 : ℂ) := by
      nth_rewrite 2 [← cpow_one (t : ℂ)]
      rw [← cpow_add _ _ htc]; norm_num
    rw [one_mul, besselJ_eq_mul_besselE, besselE_half_eq (mul_ne_zero h0 htc),
      show 1 / 2 * (a * (t : ℂ)) = (t : ℂ) * (1 / 2 * a) by ring, ofReal_pos_mul_cpow ht, hκ, hpt]
    generalize (t : ℂ) ^ (-1 / 2 : ℂ) = P at hp ⊢
    generalize (1 / 2 * a) ^ (1 / 2 : ℂ) = Q
    field_simp
  have hi := h.1.congr_fun e measurableSet_Ioi
  have hi' : IntegrableOn (fun t : ℝ => Complex.sin (a * t) * besselK 0 t) (Ioi 0) := by
    have hi2 : IntegrableOn (fun t : ℝ => κ⁻¹ * (κ * (Complex.sin (a * t) * besselK 0 t))) (Ioi 0) :=
      hi.const_mul κ⁻¹
    exact hi2.congr_fun (fun t _ => inv_mul_cancel_left₀ hκ0 _) measurableSet_Ioi
  refine ⟨hi', ?_⟩
  have h2 := h.2
  have hG : Gamma (3 / 2) = 1 / 2 * (√π : ℝ) := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast; rfl
  have hF := mul_hyp2F1Reg_one_one ha
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    show ((1 / 2 : ℂ) - -1 / 2 + 0 + 1) / 2 = 1 by norm_num,
    show ((1 / 2 : ℂ) - -1 / 2 - 0 + 1) / 2 = 1 by norm_num,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) * (1 / 2) - 1 / 2 * (-1 / 2) + 1 / 2 * 0 + 1 / 2 = 1 by norm_num,
    show (1 / 2 : ℂ) * (1 / 2) - 1 / 2 * (-1 / 2) - 1 / 2 * 0 + 1 / 2 = 1 by norm_num,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
    one_cpow, one_pow, div_one, Complex.Gamma_one, mul_one, mul_one, mul_one] at h2
  have hs : (1 + a ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero (one_add_sq_mem_slitPlane ha)))
  have ha' : a ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl h0)
  have h2n : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have e2 : (1 / 2 * a) ^ (1 / 2 : ℂ) = (2 ^ (1 / 2 : ℂ))⁻¹ * a ^ (1 / 2 : ℂ) := by
    rw [show 1 / 2 * a = ((1 / 2 : ℝ) : ℂ) * a by push_cast; ring, ofReal_pos_mul_cpow (by norm_num),
      show ((1 / 2 : ℝ) : ℂ) = 2⁻¹ by push_cast; ring, inv_cpow _ _ (by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]
        exact Real.pi_pos.ne)]
  rw [hG] at hF
  have hF' : hyp2F1Reg 1 1 (3 / 2) (-a ^ 2) = 2 / ((√π : ℝ) * a) *
      (arcsinhD a / (1 + a ^ 2) ^ (1 / 2 : ℂ)) := by
    refine mul_left_cancel₀ h0 (hF.trans ?_)
    field_simp
  rw [hF'] at h2
  refine mul_left_cancel₀ hκ0 (h2.trans ?_)
  rw [hκ, e2]
  ring

end Azurite.DLMF
