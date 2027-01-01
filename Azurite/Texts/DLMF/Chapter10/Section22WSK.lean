/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WSTail
public import Azurite.Texts.DLMF.Chapter10.Section22HypParam
public import Azurite.Texts.DLMF.Chapter10.Section22Laplace

@[expose] public section

/-!
# Weber–Schafheitlin integrals with `K_ν`, and their boundary values

* `integral_besselK_mellin`: `∫₀^∞ K_ν(xt)t^{s−1}dt = ¼(½x)^{−s}Γ(½(s + ν))Γ(½(s − ν))` (10.43.19);
* `integral_besselK_mul_besselJ`: `∫₀^∞ t^{−λ}K_ν(zt)J_μ(at)dt` through `𝐅(·; −a²/z²)`, `ℜz > 0`
  (termwise for real `z > a`, then by holomorphy);
* `integral_ws_base`: at `z = ∓ib`, `b > a`, this gives `H^{(1)}_ν`, `H^{(2)}_ν` and so 10.22.56 for
  `ν ∉ ℤ`, `ℜλ > 0`, `ℜμ ≥ 0` and `ℜ(μ − λ + 1) > |ℜν|`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### The Mellin transform of `K_ν` -/

theorem integral_cpow_mul_cexp_neg_inv_scaled {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-w - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u)))) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-w - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u))) =
      Gamma w * ((x / 2 : ℝ) : ℂ) ^ (-(2 * w)) := by
  have hval : ∀ w : ℂ, 0 < w.re → ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-w - 1) *
      cexp (-((x : ℂ) ^ 2 / (4 * u))) = Gamma w * ((x / 2 : ℝ) : ℂ) ^ (-(2 * w)) := by
    intro w hw
    have hx2 : 0 < x ^ 2 := by positivity
    have h := integral_comp_mul_left_Ioi (fun u : ℝ => (u : ℂ) ^ (-w - 1) *
      cexp (-((x : ℂ) ^ 2 / (4 * u)))) 0 hx2
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have e : ∀ v ∈ Ioi (0 : ℝ), ((x ^ 2 * v : ℝ) : ℂ) ^ (-w - 1) *
        cexp (-((x : ℂ) ^ 2 / (4 * ((x ^ 2 * v : ℝ) : ℂ)))) = ((x ^ 2 : ℝ) : ℂ) ^ (-w - 1) *
          ((v : ℂ) ^ (-w - 1) * cexp (-(1 / (4 * v)))) := fun v hv => by
      have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hv)
      rw [ofReal_mul, ofReal_pos_mul_cpow hx2, mul_assoc]
      congr 3; push_cast; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_cpow_mul_cexp_neg_inv hw, mul_zero, real_smul] at h
    have h3 : ((x ^ 2 : ℝ) : ℂ) ^ (-w - 1) = ((x ^ 2 : ℝ) : ℂ)⁻¹ * (x : ℂ) ^ (-(2 * w)) := by
      have hx2c : ((x ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx2.ne'
      rw [cpow_sub _ _ hx2c, cpow_one, div_eq_inv_mul]
      congr 1
      push_cast; rw [sq_cpow (by simpa using hx)]; congr 1; ring
    have h4 : ((x / 2 : ℝ) : ℂ) ^ (-(2 * w)) = (x : ℂ) ^ (-(2 * w)) * 4 ^ w := by
      rw [show (x / 2 : ℝ) = x * 2⁻¹ by ring, ofReal_mul, ofReal_pos_mul_cpow hx, ofReal_inv,
        inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos), cpow_neg _ (2 * w), cpow_neg _ (2 * w), inv_inv,
        show (4 : ℂ) = 2 ^ 2 by norm_num, sq_cpow (by norm_num)]
      push_cast; rfl
    have hx2c : ((x ^ 2 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 hx2.ne')
    rw [h3, ofReal_inv, mul_assoc] at h
    rw [← mul_left_cancel₀ hx2c h, h4]; ring
  refine ⟨?_, hval w hw⟩
  -- integrable because the integral of the norm is nonzero
  have hw' : 0 < ((w.re : ℝ) : ℂ).re := by simpa using hw
  have h1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-((w.re : ℝ) : ℂ) - 1) *
      cexp (-((x : ℂ) ^ 2 / (4 * u)))) (Ioi 0) := by
    by_contra hc
    have h2 := hval _ hw'
    rw [integral_undef hc] at h2
    refine mul_ne_zero (Gamma_ne_zero_of_re_pos hw') ?_ h2.symm
    rw [Ne, cpow_eq_zero_iff]; push Not
    intro h3; exact absurd h3 (ofReal_ne_zero.2 (by positivity))
  refine Integrable.mono' h1.norm ((continuousOn_cpow_mul_exp_inv _ x).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, norm_mul, norm_cpow_ofReal_pos hu, norm_cpow_ofReal_pos hu]
  simp

/-- `K_ν(xt)` from 10.32.10, in the form `½(½x)^{−ν}t^ν∫₀^∞ u^{ν−1}e^{−ut²−x²/(4u)}du`. -/
theorem besselK_eq_gauss (ν : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    besselK ν (x * t) = 1 / 2 * ((x / 2 : ℝ) : ℂ) ^ (-ν) * (t : ℂ) ^ ν *
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u))) *
        cexp (-(u * (t : ℂ) ^ 2)) := by
  have hx2 : 0 < x / 2 := by positivity
  have hc : 0 < x / 2 * t⁻¹ := by positivity
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have e2 : ∀ u ∈ Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u))) *
      cexp (-(u * (t : ℂ) ^ 2)) = (u : ℂ) ^ (ν - 1) *
        cexp (-(((x * t : ℝ) : ℂ) / 2 * (u / ((x / 2 * t⁻¹ : ℝ) : ℂ) +
          ((x / 2 * t⁻¹ : ℝ) : ℂ) / u))) := fun u hu => by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp; ring
  have h1 : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not
    intro h3; exact absurd h3 (ofReal_ne_zero.2 hx2.ne')
  have h2 : (t : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 htc
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_cpow_mul_exp_add_inv
    (mul_pos hx ht) hc, ofReal_mul (x / 2), ofReal_pos_mul_cpow hx2, ofReal_inv,
    inv_cpow _ _ (arg_ofReal_pos_ne_pi ht), cpow_neg, ofReal_mul x t]
  field_simp

theorem continuousOn_besselK_scaled (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (fun t : ℝ => besselK ν (z * t)) (Ioi 0) :=
  (differentiableOn_besselK ν).continuousOn.comp (by fun_prop) fun _ ht => mem_halfPlane_mul hz ht

theorem ws_continuousOn_cpow (e : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ e) (Ioi 0) :=
  fun _ ht => (hasDerivAt_cpow_ofReal e ht).continuousAt.continuousWithinAt

/-- **DLMF 10.43.19**: `∫₀^∞ K_ν(xt)t^{s−1}dt = ¼(½x)^{−s}Γ(½(s + ν))Γ(½(s − ν))`, `x > 0`,
`ℜs > |ℜν|`. -/
theorem integral_besselK_mellin {s ν : ℂ} (h : |ν.re| < s.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => besselK ν (x * t) * (t : ℂ) ^ (s - 1)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), besselK ν (x * t) * (t : ℂ) ^ (s - 1) =
      1 / 4 * ((x / 2 : ℝ) : ℂ) ^ (-s) * (Gamma ((s + ν) / 2) * Gamma ((s - ν) / 2)) := by
  rw [abs_lt] at h
  have hA : 0 < (s + ν).re := by rw [add_re]; linarith
  have half : ∀ w : ℂ, (w / 2).re = w.re / 2 := fun w => by
    rw [show w / 2 = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring, re_ofReal_mul]; ring
  have hB : 0 < ((s - ν) / 2).re := by rw [half, sub_re]; linarith
  have hx2 : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  set f : ℝ → ℝ → ℂ := fun t u => (t : ℂ) ^ (s + ν - 1) * cexp (-(u * (t : ℂ) ^ 2)) *
    ((u : ℂ) ^ (ν - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u)))) with hf
  -- the `t`-integral
  have ht : ∀ u ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f t u = 1 / 2 * Gamma ((s + ν) / 2) *
      ((u : ℂ) ^ (-((s - ν) / 2) - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u)))) := fun u hu => by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
    simp only [hf]
    rw [integral_mul_const, integral_cpow_mul_cexp_neg_sq hA (by simpa using hu),
      show -((s - ν) / 2) - 1 = -((s + ν) / 2) + (ν - 1) by ring, cpow_add _ _ hu0]
    ring
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s + ν - 1)) (Ioi 0 ×ˢ Ioi 0) :=
        ContinuousOn.comp (g := fun t : ℝ => (t : ℂ) ^ (s + ν - 1)) (t := Ioi 0)
          (ws_continuousOn_cpow _) continuousOn_fst fun p hp => hp.1
      have c2 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (ν - 1) *
          cexp (-((x : ℂ) ^ 2 / (4 * p.2)))) (Ioi 0 ×ˢ Ioi 0) :=
        ContinuousOn.comp (g := fun u : ℝ => (u : ℂ) ^ (ν - 1) *
          cexp (-((x : ℂ) ^ 2 / (4 * u)))) (t := Ioi 0)
          (continuousOn_cpow_mul_exp_inv (ν - 1) x) continuousOn_snd fun p hp => hp.2
      exact (c1.mul (by fun_prop)).mul c2
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (integrableOn_cpow_mul_cexp_neg_sq (q := (u : ℂ)) hA
        (by rw [ofReal_re]; exact hu)).mul_const
          ((u : ℂ) ^ (ν - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u))))
    · have h2 := (integral_cpow_mul_cexp_neg_inv_scaled hB hx).1.norm.const_mul
        (∫ v in Ioi (0 : ℝ), v ^ ((s + ν).re - 1) * Real.exp (-1 * v ^ (2 : ℝ)))
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      have e : ∀ t ∈ Ioi (0 : ℝ), ‖Function.uncurry f (t, u)‖ =
          ‖(u : ℂ) ^ (ν - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u)))‖ *
            (t ^ ((s + ν).re - 1) * Real.exp (-u * t ^ (2 : ℝ))) := fun t ht => by
        simp only [hf, Function.uncurry_apply_pair]
        rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht, norm_exp, ← ofReal_pow, ← ofReal_mul,
          ← ofReal_neg, ofReal_re, sub_re, one_re, Real.rpow_two]
        ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
        _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hu',
        _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) one_pos, Real.one_rpow,
        norm_mul, norm_mul, norm_cpow_ofReal_pos hu, norm_cpow_ofReal_pos hu]
      have e2 : u ^ (-((s - ν) / 2) - 1).re = u ^ (ν - 1).re *
          u ^ (-((s + ν).re - 1 + 1) / 2) := by
        rw [← Real.rpow_add hu']; congr 1
        rw [sub_re, neg_re, half, sub_re, sub_re, add_re, one_re]; ring
      rw [e2]; ring
  have hker : ∀ t ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f t u =
      2 * ((x / 2 : ℝ) : ℂ) ^ ν * (besselK ν (x * t) * (t : ℂ) ^ (s - 1)) := fun t ht => by
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h1 : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hx2
    have e : ∀ u : ℝ, f t u = (t : ℂ) ^ (s + ν - 1) * ((u : ℂ) ^ (ν - 1) *
        cexp (-((x : ℂ) ^ 2 / (4 * u))) * cexp (-(u * (t : ℂ) ^ 2))) := fun u => by
      simp only [hf]; ring
    simp only [e]
    rw [integral_const_mul, besselK_eq_gauss ν hx ht, cpow_neg,
      show s + ν - 1 = (s - 1) + ν by ring, cpow_add _ _ htc]
    generalize (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u))) *
      cexp (-(u * (t : ℂ) ^ 2))) = X
    field_simp
  have h2c : 2 * ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := mul_ne_zero two_ne_zero (by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hx2)
  constructor
  · have h1 := hfi.integral_prod_left
    have h3 : IntegrableOn (fun t : ℝ => 2 * ((x / 2 : ℝ) : ℂ) ^ ν *
        (besselK ν (x * t) * (t : ℂ) ^ (s - 1))) (Ioi 0) :=
      IntegrableOn.congr_fun (f := fun t => ∫ u in Ioi (0 : ℝ), f t u) h1 hker measurableSet_Ioi
    exact (h3.const_mul (2 * ((x / 2 : ℝ) : ℂ) ^ ν)⁻¹).congr
      (Eventually.of_forall fun t => inv_mul_cancel_left₀ h2c _)
  · have hswap := integral_integral_swap hfi
    rw [setIntegral_congr_fun measurableSet_Ioi hker, setIntegral_congr_fun measurableSet_Ioi ht,
      integral_const_mul, integral_const_mul, (integral_cpow_mul_cexp_neg_inv_scaled hB hx).2]
      at hswap
    refine mul_left_cancel₀ h2c (hswap.trans ?_)
    rw [show -(2 * ((s - ν) / 2)) = ν + -s by ring, cpow_add _ _ hx2]
    ring

/-! ### `K_ν(zt)J_μ(at)` -/

/-- `t^{−λ}K_ν(zt)J_μ(at)`. -/
noncomputable def wsK (a : ℝ) (l μ ν z : ℂ) (t : ℝ) : ℂ :=
  besselK ν (z * t) * ((t : ℂ) ^ (-l) * besselJ μ (a * t))

/-- The value of `∫₀^∞ t^{−λ}K_ν(zt)J_μ(at)dt`. -/
noncomputable def wsKValue (a : ℝ) (l μ ν z : ℂ) : ℂ :=
  1 / 4 * ((a / 2 : ℝ) : ℂ) ^ μ * (1 / 2 * z) ^ (-(μ - l + 1)) *
    (Gamma ((μ - l + 1 + ν) / 2) * Gamma ((μ - l + 1 - ν) / 2)) *
      hyp2F1Reg ((μ - l + 1 + ν) / 2) ((μ - l + 1 - ν) / 2) (μ + 1) (-((a : ℂ) ^ 2 / z ^ 2))

theorem norm_besselK_real (ν x : ℝ) (hx : 0 < x) :
    besselK (ν : ℂ) (x : ℂ) = ((‖besselK (ν : ℂ) (x : ℂ)‖ : ℝ) : ℂ) := by
  have hr : ∀ t : ℝ, cexp (-((x : ℂ) * Real.cosh t) - (ν : ℂ) * t) =
      ((Real.exp (-(x * Real.cosh t) - ν * t) : ℝ) : ℂ) := fun t => by push_cast; rfl
  have h : besselK (ν : ℂ) (x : ℂ) =
      ((1 / 2 * ∫ t : ℝ, Real.exp (-(x * Real.cosh t) - ν * t) : ℝ) : ℂ) := by
    rw [besselK_eq_integral _ (by simpa using hx)]
    simp only [hr]
    rw [integral_complex_ofReal]; push_cast; rfl
  rw [h, norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => (Real.exp_pos _).le))]

theorem integral_wsK_real {a : ℝ} (ha : 0 < a) {l μ ν : ℂ} (h : |ν.re| < (μ - l + 1).re) {x : ℝ}
    (hx : a < x) : ∫ t in Ioi (0 : ℝ), wsK a l μ ν x t = wsKValue a l μ ν x := by
  have hx0 : 0 < x := ha.trans hx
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
  set P := ((a / 2 : ℝ) : ℂ) ^ μ with hP
  set F : ℕ → ℝ → ℂ := fun k t => P * (besselC μ k * ((a / 2 : ℝ) : ℂ) ^ (2 * k)) *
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
  have hratio : ‖(((a / x) ^ 2 : ℝ) : ℂ)‖ < 1 := by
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
    have hle : ∫ t in Ioi (0 : ℝ), ‖F k t‖ ≤ ‖P * (besselC μ k * ((a / 2 : ℝ) : ℂ) ^ (2 * k))‖ *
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
    simp only [norm_mul, norm_div, norm_pow, norm_inv, norm_real, norm_neg, norm_one, one_pow]
    rw [Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg two_pos.le]
    have e5 : (a / 2) ^ (2 * k) * ((x / 2) ^ (2 * k))⁻¹ = ((a / x) ^ 2) ^ k := by
      rw [← div_eq_mul_inv, ← div_pow, ← pow_mul]; congr 1; field_simp
    rw [← e5]
    ring
  have hH := hasSum_integral_of_summable_integral_norm hFi hsum
  have hlhs : ∫ t in Ioi (0 : ℝ), ∑' k, F k t = ∫ t in Ioi (0 : ℝ), wsK a l μ ν x t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have e : ∀ k : ℕ, F k t = P * (t : ℂ) ^ (s - 1) * besselK ν (x * t) *
        (besselC μ k * (1 / 4 * ((a : ℂ) * t) ^ 2) ^ k) := fun k => by
      simp only [hF]
      rw [show s + 2 * (k : ℂ) - 1 = (s - 1) + ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_add _ _ htc, cpow_natCast, show 1 / 4 * ((a : ℂ) * t) ^ 2 =
          (((a / 2 : ℝ) : ℂ) * t) ^ 2 by push_cast; ring, ← pow_mul, mul_pow ((a / 2 : ℝ) : ℂ)]
      ring
    simp only [e]
    rw [tsum_mul_left, wsK, besselJ_eq_mul_besselE, besselE,
      show 1 / 2 * ((a : ℂ) * t) = ((a / 2 : ℝ) : ℂ) * t by push_cast; ring,
      ofReal_pos_mul_cpow (by positivity : 0 < a / 2), hs,
      show μ - l + 1 - 1 = -l + μ by ring, cpow_add _ _ htc]
    ring
  have hz : ‖-((a : ℂ) ^ 2 / (x : ℂ) ^ 2)‖ < 1 := by
    rw [norm_neg, ← div_pow, ← ofReal_div, ← ofReal_pow]; exact hratio
  rw [← hlhs, ← hH.tsum_eq, wsKValue, hyp2F1Reg_eq_series _ _ _ hz, hypRegSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [hF]
  rw [integral_const_mul, (integral_besselK_mellin (hsk k) hx0).2, hGk _ _ k hA hB, hpk, hypRegCoeff,
    besselC, show μ + 1 + (k : ℂ) = μ + k + 1 by ring,
    show 1 / 2 * (x : ℂ) = ((x / 2 : ℝ) : ℂ) by push_cast; ring, neg_pow ((a : ℂ) ^ 2 / (x : ℂ) ^ 2)]
  have e5 : ((a / 2 : ℝ) : ℂ) ^ (2 * k) * (((x / 2 : ℝ) : ℂ) ^ (2 * k))⁻¹ =
      ((a : ℂ) ^ 2 / (x : ℂ) ^ 2) ^ k := by
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
    rw [← div_eq_mul_inv, ← div_pow, ← div_pow (a : ℂ), ← pow_mul]; congr 1
    push_cast; field_simp
  rw [← e5]
  ring

/-! ### Complex `z` -/

/-- `‖t^{−λ}J_μ(at)‖ ≤ Ct^{ℜ(μ−λ)}` for `t > 0`, when `ℜμ ≥ 0`. -/
theorem exists_norm_cpow_mul_besselJ_le {a : ℝ} (ha : 0 < a) (l : ℂ) {μ : ℂ} (hμ : 0 ≤ μ.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖(t : ℂ) ^ (-l) * besselJ μ (a * t)‖ ≤ C * t ^ (μ.re - l.re) := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := ‖μ‖) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform ha ‖μ‖
  refine ⟨A + B, by positivity, fun t ht => ?_⟩
  have hp : 0 < t ^ μ.re := Real.rpow_pos_of_pos ht _
  have h1 : ‖besselJ μ (a * t)‖ ≤ (A + B) * t ^ μ.re := by
    rcases le_total t 1 with h | h
    · have := hA μ le_rfl t ht h
      nlinarith
    · have h2 := hB μ le_rfl t h
      have h3 : t ^ (-(1 / 2) : ℝ) ≤ t ^ μ.re :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hB0
      nlinarith
  rw [norm_mul, norm_cpow_ofReal_pos ht, neg_re]
  calc _ ≤ t ^ (-l.re) * ((A + B) * t ^ μ.re) := by gcongr
    _ = _ := by rw [show μ.re - l.re = -l.re + μ.re by ring, Real.rpow_add ht]; ring

theorem continuousOn_cpow_mul_besselJ_scaled {a : ℝ} (ha : 0 < a) (l μ : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-l) * besselJ μ (a * t)) (Ioi 0) :=
  (ws_continuousOn_cpow (-l)).mul (continuousOn_besselJ_scaled μ ha)

theorem exists_wsK_dom {a : ℝ} (ha : 0 < a) {l μ ν : ℂ} (hμ : 0 ≤ μ.re)
    (h : |ν.re| < (μ - l + 1).re) {ρ : ℝ} (hρ : 0 < ρ) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ z : ℂ, ρ ≤ z.re → ∀ t ∈ Ioi (0 : ℝ), ‖wsK a l μ ν z t‖ ≤ g t := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cpow_mul_besselJ_le ha l hμ
  have hm := integral_besselK_mellin (s := (((μ - l + 1).re : ℝ) : ℂ)) (ν := (ν.re : ℂ))
    (by rwa [ofReal_re, ofReal_re]) hρ
  refine ⟨_, hm.1.norm.const_mul C, fun z hz t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  have h1 := norm_besselK_le ν (w := z * t) (ρ := ρ * t) (by positivity)
    (by rw [re_mul_ofReal]; gcongr)
  rw [ofReal_mul] at h1
  have e : ((((μ - l + 1).re : ℝ) : ℂ) - 1).re = μ.re - l.re := by simp
  rw [wsK, norm_mul, norm_mul (besselK _ _), norm_cpow_ofReal_pos ht0, e]
  calc _ ≤ ‖besselK (ν.re : ℂ) (ρ * t)‖ * (C * t ^ (μ.re - l.re)) := by gcongr; exact hC t ht0
    _ = _ := by ring

theorem integral_wsK {a : ℝ} (ha : 0 < a) {l μ ν : ℂ} (hμ : 0 ≤ μ.re)
    (h : |ν.re| < (μ - l + 1).re) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (wsK a l μ ν z) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), wsK a l μ ν z t = wsKValue a l μ ν z := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hKd := differentiableOn_besselK ν
  have hJc := continuousOn_cpow_mul_besselJ_scaled ha l μ
  have hcont : ∀ z ∈ U, ContinuousOn (wsK a l μ ν z) (Ioi 0) := fun z hz =>
    (continuousOn_besselK_scaled ν hz).mul hJc
  constructor
  · obtain ⟨g, hg, hgb⟩ := exists_wsK_dom ha hμ h hz
    exact Integrable.mono' hg ((hcont z hz).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hgb z le_rfl t ht)
  have hL : DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), wsK a l μ ν z t) U := by
    refine differentiableOn_integral_of_holo (F := fun z (t : ℝ) => wsK a l μ ν z t)
      (F' := fun z (t : ℝ) => deriv (besselK ν) (z * t) * t *
        ((t : ℂ) ^ (-l) * besselJ μ (a * t)))
      (fun z hz => (hcont z hz).aestronglyMeasurable measurableSet_Ioi)
      (fun z hz => ((((hKd.deriv hUo).continuousOn.comp (by fun_prop)
        fun t (ht : t ∈ Ioi (0 : ℝ)) => mem_halfPlane_mul hz ht).mul (by fun_prop)).mul
          hJc).aestronglyMeasurable measurableSet_Ioi) ?_
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    have hre : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), z₀.re / 2 ≤ z.re := fun z hz => by
      have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).1
      rw [mem_closedBall_iff_norm] at hz
      rw [sub_re] at h1; linarith
    obtain ⟨g, hg, hgb⟩ := exists_wsK_dom ha hμ h (half_pos hz₀')
    refine ⟨z₀.re / 4, by positivity, fun z hz => ?_, g, hg, ?_, ?_⟩
    · have := hre z (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) hz)
      change 0 < z.re; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have hzU : z * t ∈ U := mem_halfPlane_mul (by linarith [hre z hz]) ht
      have h1 := (hKd.differentiableAt (hUo.mem_nhds hzU)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => z * (t : ℂ)) (t : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (t : ℂ)
      exact (h1.comp z h2).mul_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      exact hgb z (hre z hz) t ht
  have hR : DifferentiableOn ℂ (wsKValue a l μ ν) U := by
    have h1 : ∀ z ∈ U, -((a : ℂ) ^ 2 / z ^ 2) ∈ cutOne := fun z hz =>
      laplace_arg1_mem (a := z) (b := (a : ℂ)) (by rw [ofReal_im, abs_zero]; exact hz)
    refine DifferentiableOn.mul (DifferentiableOn.mul_const (DifferentiableOn.const_mul
      (fun z hz => ?_) _) _) ((differentiableOn_hyp2F1Reg _ _ _).comp (fun z hz => ?_) h1)
    · have hz2 : 1 / 2 * z ∈ slitPlane := by
        rw [mem_slitPlane_iff]; left
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
        have : 0 < z.re := hz
        positivity
      exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 * z) z).cpow_const
        hz2).differentiableWithinAt
    · have hz0 : z ≠ 0 := by
        intro e; have h2 : 0 < z.re := hz; rw [e, zero_re] at h2; exact lt_irrefl _ h2
      have hd : DifferentiableAt ℂ (fun z : ℂ => (a : ℂ) ^ 2 / z ^ 2) z :=
        (differentiableAt_const _).div (differentiableAt_pow 2) (pow_ne_zero 2 hz0)
      exact hd.neg.differentiableWithinAt
  -- agreement near `a + 1`
  have hfreq : ∃ᶠ z in 𝓝[≠] (((a + 1 : ℝ)) : ℂ),
      (fun z => ∫ t in Ioi (0 : ℝ), wsK a l μ ν z t) z = wsKValue a l μ ν z := by
    have hseq : Tendsto (fun n : ℕ => ((a + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (((a + 1 : ℝ)) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (a + 1)
        rw [add_zero] at h1
        exact (continuous_ofReal.tendsto (a + 1)).comp h1
      · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        change ((a + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ ((a + 1 : ℝ) : ℂ)
        rw [Ne, ofReal_inj]; linarith
    refine hseq.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact integral_wsK_real ha h (by linarith)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hUo)
    (hR.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
    (by change 0 < (((a + 1 : ℝ)) : ℂ).re; rw [ofReal_re]; linarith) hfreq hz

/-! ### Boundary values -/

/-- `t^{−λ}H^{(1)}_ν(ζt)J_μ(at)`. -/
noncomputable def wsH (a : ℝ) (l μ ν ζ : ℂ) (t : ℝ) : ℂ :=
  hankelH1 ν (ζ * t) * ((t : ℂ) ^ (-l) * besselJ μ (a * t))

/-- The value of `∫₀^∞ t^{−λ}H^{(1)}_ν(ζt)J_μ(at)dt`. -/
noncomputable def wsHValue (a : ℝ) (l μ ν ζ : ℂ) : ℂ :=
  2 / (π * I) * cexp (-(ν * π * I / 2)) * wsKValue a l μ ν (-I * ζ)

theorem integral_wsH_upper {a : ℝ} (ha : 0 < a) {l μ ν : ℂ} (hμ : 0 ≤ μ.re)
    (h : |ν.re| < (μ - l + 1).re) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∫ t in Ioi (0 : ℝ), wsH a l μ ν ζ t = wsHValue a l μ ν ζ := by
  have hzre : 0 < (-I * ζ).re := by simpa using hζ
  have hIz : I * (-I * ζ) = ζ := by rw [← mul_assoc, mul_neg, I_mul_I]; ring
  have h2 := (integral_wsK ha hμ h hzre).2
  have e1 : ∀ t ∈ Ioi (0 : ℝ), wsK a l μ ν (-I * ζ) t =
      π * I / 2 * cexp (ν * π * I / 2) * wsH a l μ ν ζ t := fun t ht => by
    rw [wsK, wsH, besselK_eq_hankelH1 ν (mem_halfPlane_mul hzre ht), ← mul_assoc I (-I * ζ), hIz]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul] at h2
  rw [wsHValue, ← h2, Complex.exp_neg]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hE := Complex.exp_ne_zero (ν * π * I / 2)
  have hI := I_ne_zero
  field_simp

/-- `‖H^{(1)}_ν(ζt)‖ ≤ C(t^{ℜν} + t^{−ℜν})` on `(0, 1]` for `ζ = x(1 + iε)`, `ν ∉ ℤ`. -/
theorem exists_norm_hankelH1_ray_head {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {x : ℝ} (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖hankelH1 ν (sonineRay x ε * t)‖ ≤ C * (t ^ ν.re + t ^ (-ν.re)) := by
  have hJ : ∀ e : ℂ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖besselJ e (sonineRay x ε * t)‖ ≤ M * t ^ e.re := fun e => by
    have c1 : ContinuousOn (fun p : ℝ × ℝ => (1 / 2 * sonineRay x p.1) ^ e *
        besselE e (sonineRay x p.1 * p.2)) (Icc 0 1 ×ˢ Icc 0 1) := by
      have c2 : Continuous fun p : ℝ × ℝ => 1 / 2 * sonineRay x p.1 := by unfold sonineRay; fun_prop
      have c3 : Continuous fun p : ℝ × ℝ => sonineRay x p.1 * p.2 := by unfold sonineRay; fun_prop
      refine ContinuousOn.mul (fun p _ => (c2.continuousAt.cpow continuousAt_const
        ?_).continuousWithinAt) ((continuous_besselE e).comp c3).continuousOn
      rw [mem_slitPlane_iff]; left
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, sonineRay_re]
      positivity
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn c1
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one⟩⟩)
    refine ⟨M, hM0, fun ε hε t ht => ?_⟩
    rw [besselJ_eq_mul_besselE, show 1 / 2 * (sonineRay x ε * (t : ℂ)) =
      (t : ℂ) * (1 / 2 * sonineRay x ε) by ring, ofReal_pos_mul_cpow ht.1, mul_assoc, norm_mul,
      norm_cpow_ofReal_pos ht.1, mul_comm]
    have := Real.rpow_nonneg ht.1.le e.re
    gcongr
    exact hM (ε, t) ⟨hε, ⟨ht.1.le, ht.2⟩⟩
  obtain ⟨M1, h10, h1⟩ := hJ ν
  obtain ⟨M2, h20, h2⟩ := hJ (-ν)
  set S := ‖I * (Complex.sin (ν * π))⁻¹‖
  set E := ‖cexp (-(ν * π * I))‖
  refine ⟨S * (E * M1 + M2), by positivity, fun ε hε t ht => ?_⟩
  have p1 := Real.rpow_nonneg ht.1.le ν.re
  have p2 := Real.rpow_nonneg ht.1.le (-ν.re)
  rw [dlmf_10_4_7_J hν, norm_mul]
  have h3 := h2 ε hε t ht
  rw [neg_re] at h3
  calc _ ≤ S * (E * (M1 * t ^ ν.re) + M2 * t ^ (-ν.re)) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        exact h1 ε hε t ht
    _ ≤ S * ((E * M1 + M2) * (t ^ ν.re + t ^ (-ν.re))) := by
        gcongr
        have hE : 0 ≤ E * M1 := by positivity
        nlinarith [mul_nonneg hE p2, mul_nonneg h20 p1]
    _ = _ := by ring

theorem exists_wsH_dom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l μ ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n)
    (hl : 0 < l.re) (hμ : 0 ≤ μ.re) (h : |ν.re| < (μ - l + 1).re) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioi (0 : ℝ),
      ‖wsH a l μ ν (sonineRay b ε) t‖ ≤ g t := by
  have e0 : (μ - l + 1).re = μ.re - l.re + 1 := by simp
  rw [e0] at h
  have h' := abs_lt.1 h
  obtain ⟨C, hC0, hC⟩ := exists_norm_cpow_mul_besselJ_le ha l hμ
  obtain ⟨D, hD0, hD⟩ := exists_norm_hankelH1_ray_head hν hb
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform ha ‖μ‖
  obtain ⟨E, hE0, hE⟩ := exists_norm_hankelH1_ray_le ν hb
  set g1 : ℝ → ℝ := fun t => D * C * (t ^ (ν.re + (μ.re - l.re)) + t ^ (-ν.re + (μ.re - l.re)))
    with hg1
  set g2 : ℝ → ℝ := fun t => E * B * t ^ (-l.re - 1) with hg2
  refine ⟨fun t => if t ≤ 1 then g1 t else g2 t, ?_, fun ε hε t ht => ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have i1 : ∀ e : ℝ, -1 < e → IntegrableOn (fun t : ℝ => t ^ e) (Ioc 0 1) := fun e he =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' he)
      refine IntegrableOn.congr_fun (f := g1) (((i1 _ (by linarith)).add
        (i1 _ (by linarith))).const_mul (D * C)) (fun t ht => ?_) measurableSet_Ioc
      simp only [ht.2, ↓reduceIte]
    · refine IntegrableOn.congr_fun (f := g2) ((integrableOn_Ioi_rpow_of_lt (by linarith)
        one_pos).const_mul (E * B)) (fun t ht => ?_) measurableSet_Ioi
      simp only [not_le.2 ht, ↓reduceIte]
  · have ht0 : (0 : ℝ) < t := ht
    rw [wsH, norm_mul]
    by_cases h1 : t ≤ 1
    · simp only [h1, ↓reduceIte, hg1]
      calc _ ≤ D * (t ^ ν.re + t ^ (-ν.re)) * (C * t ^ (μ.re - l.re)) := by
            gcongr
            · exact hD ε hε t ⟨ht0, h1⟩
            · exact hC t ht0
        _ = _ := by rw [Real.rpow_add ht0, Real.rpow_add ht0]; ring
    · have h2 : 1 ≤ t := (not_le.1 h1).le
      simp only [h1, ↓reduceIte, hg2]
      rw [norm_mul, norm_cpow_ofReal_pos ht0, neg_re]
      have e : t ^ (-l.re - 1) = t ^ (-(1 / 2) : ℝ) * (t ^ (-l.re) * t ^ (-(1 / 2) : ℝ)) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
      rw [e]
      calc _ ≤ E * t ^ (-(1 / 2) : ℝ) * (t ^ (-l.re) * (B * t ^ (-(1 / 2) : ℝ))) := by
            gcongr
            · exact hE ε hε t h2
            · exact hB μ le_rfl t h2
        _ = _ := by ring

theorem neg_I_cpow (e : ℂ) : (-I) ^ e = cexp (-(e * π * I / 2)) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I]; congr 1; ring

theorem integral_wsH_real {a b : ℝ} (ha : 0 < a) (hab : a < b) {l μ ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n)
    (hl : 0 < l.re) (hμ : 0 ≤ μ.re) (h : |ν.re| < (μ - l + 1).re) :
    IntegrableOn (wsH a l μ ν b) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), wsH a l μ ν b t = wsHValue a l μ ν b := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨g, hg, hgb⟩ := exists_wsH_dom ha hb hν hl hμ h
  have hcont : ∀ ε : ℝ, ContinuousOn (wsH a l μ ν (sonineRay b ε)) (Ioi 0) := fun ε =>
    (continuousOn_hankelH1_ray ν hb ε).mul (continuousOn_cpow_mul_besselJ_scaled ha l μ)
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  constructor
  · have h1 := hcont 0
    rw [sonineRay_zero] at h1
    refine Integrable.mono' hg (h1.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have := hgb 0 ⟨le_rfl, zero_le_one⟩ t ht
    rwa [sonineRay_zero] at this
  have hray : Tendsto (sonineRay b) (𝓝[>] 0) (𝓝 (b : ℂ)) := by
    have := ((continuous_sonineRay b).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [sonineRay_zero] at this
  have hL : Tendsto (fun ε => ∫ t in Ioi (0 : ℝ), wsH a l μ ν (sonineRay b ε) t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), wsH a l μ ν b t)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun ε => (hcont ε).aestronglyMeasurable measurableSet_Ioi) ?_ hg ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hgb ε ⟨hε.1.le, hε.2.le⟩ t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hm : (b : ℂ) * t ∈ slitPlane := ofReal_mul_ofReal_mem_slitPlane hb ht
      exact ((((continuousOn_hankelH1_slitPlane ν).continuousAt
        (isOpen_slitPlane.mem_nhds hm)).tendsto.comp (hray.mul_const _))).mul_const _
  have hR : Tendsto (fun ε => wsHValue a l μ ν (sonineRay b ε)) (𝓝[>] 0)
      (𝓝 (wsHValue a l μ ν b)) := by
    have hc : ContinuousAt (wsHValue a l μ ν) (b : ℂ) := by
      have c1 : ContinuousAt (fun ζ : ℂ => (1 / 2 * (-I * ζ)) ^ (-(μ - l + 1))) (b : ℂ) := by
        refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
        rw [mem_slitPlane_iff]; right
        rw [show 1 / 2 * (-I * (b : ℂ)) = ((1 / 2 * b : ℝ) : ℂ) * -I by push_cast; ring,
          im_ofReal_mul]
        simp [hb.ne']
      have harg : -((a : ℂ) ^ 2 / (-I * (b : ℂ)) ^ 2) = (((a / b) ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, neg_sq, I_sq]; push_cast; field_simp
      have hmem : -((a : ℂ) ^ 2 / (-I * (b : ℂ)) ^ 2) ∈ cutOne := by
        rw [harg]
        refine mem_cutOne_of_norm_lt ?_
        rw [norm_real, Real.norm_of_nonneg (by positivity)]
        exact pow_lt_one₀ (by positivity) ((div_lt_one hb).2 hab) two_ne_zero
      have c2 : ContinuousAt (fun ζ : ℂ => -((a : ℂ) ^ 2 / (-I * ζ) ^ 2)) (b : ℂ) :=
        (continuousAt_const.div (by fun_prop : ContinuousAt (fun ζ : ℂ => (-I * ζ) ^ 2) (b : ℂ))
          (pow_ne_zero 2
          (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hbc))).neg
      have c3 := ContinuousAt.comp (f := fun ζ : ℂ => -((a : ℂ) ^ 2 / (-I * ζ) ^ 2)) (x := (b : ℂ))
        ((differentiableOn_hyp2F1Reg ((μ - l + 1 + ν) / 2) ((μ - l + 1 - ν) / 2)
          (μ + 1)).continuousOn.continuousAt (isOpen_cutOne.mem_nhds hmem)) c2
      exact continuousAt_const.mul (((continuousAt_const.mul c1).mul continuousAt_const).mul c3)
    exact hc.tendsto.comp hray
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_wsH_upper ha hμ h (by rw [sonineRay_im]; exact mul_pos hb hε)).symm

/-! ### 10.22.56 in the base region -/

/-- The right-hand side of 10.22.56. -/
noncomputable def wsRhs (a b : ℝ) (l μ ν : ℂ) : ℂ :=
  (a : ℂ) ^ μ * Gamma (1 / 2 * ν + 1 / 2 * μ - 1 / 2 * l + 1 / 2) /
    (2 ^ l * (b : ℂ) ^ (μ - l + 1) * Gamma (1 / 2 * ν - 1 / 2 * μ + 1 / 2 * l + 1 / 2)) *
      hypRegSeries (1 / 2 * (μ + ν - l + 1)) (1 / 2 * (μ - ν - l + 1)) (μ + 1)
        (((a ^ 2 / b ^ 2 : ℝ)) : ℂ)

/-- The common factor of the `H^{(1)}` and `H^{(2)}` values. -/
noncomputable def wsQ (a b : ℝ) (l μ ν : ℂ) : ℂ :=
  ((a / 2 : ℝ) : ℂ) ^ μ * ((b / 2 : ℝ) : ℂ) ^ (-(μ - l + 1)) *
    (Gamma ((μ - l + 1 + ν) / 2) * Gamma ((μ - l + 1 - ν) / 2)) *
      hypRegSeries ((μ - l + 1 + ν) / 2) ((μ - l + 1 - ν) / 2) (μ + 1) ((a ^ 2 / b ^ 2 : ℝ) : ℂ)

theorem ws_ratio_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : ‖((a ^ 2 / b ^ 2 : ℝ) : ℂ)‖ < 1 := by
  have hb : 0 < b := ha.trans hab
  rw [norm_real, Real.norm_of_nonneg (by positivity), ← div_pow]
  exact pow_lt_one₀ (by positivity) ((div_lt_one hb).2 hab) two_ne_zero

theorem wsHValue_real {a b : ℝ} (ha : 0 < a) (hab : a < b) (l μ ν : ℂ) :
    wsHValue a l μ ν b = 1 / (2 * (π * I)) * cexp ((μ - l + 1 - ν) / 2 * π * I) *
      wsQ a b l μ ν := by
  have hb : 0 < b := ha.trans hab
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have harg : -((a : ℂ) ^ 2 / (-I * (b : ℂ)) ^ 2) = ((a ^ 2 / b ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, neg_sq, I_sq]; push_cast; field_simp
  have hp : (1 / 2 * (-I * (b : ℂ))) ^ (-(μ - l + 1)) = ((b / 2 : ℝ) : ℂ) ^ (-(μ - l + 1)) *
      cexp ((μ - l + 1) * π * I / 2) := by
    rw [show 1 / 2 * (-I * (b : ℂ)) = ((b / 2 : ℝ) : ℂ) * -I by push_cast; ring,
      ofReal_pos_mul_cpow (by positivity), neg_I_cpow]
    congr 2; ring
  have hE : cexp ((μ - l + 1 - ν) / 2 * π * I) =
      cexp ((μ - l + 1) * π * I / 2) * cexp (-(ν * π * I / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [wsHValue, wsKValue, harg, hyp2F1Reg_eq_series _ _ _ (ws_ratio_lt ha hab), hp, hE, wsQ]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  field_simp
  ring

theorem conj_wsQ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l μ ν : ℂ) :
    conj (wsQ a b (conj l) (conj μ) (conj ν)) = wsQ a b l μ ν := by
  have h2 : conj (2 : ℂ) = 2 := by have := conj_ofReal 2; push_cast at this; exact this
  have e1 : -(conj μ - conj l + 1) = conj (-(μ - l + 1)) := by simp
  have e2 : (conj μ - conj l + 1 + conj ν) / 2 = conj ((μ - l + 1 + ν) / 2) := by
    rw [map_div₀, h2]; simp
  have e3 : (conj μ - conj l + 1 - conj ν) / 2 = conj ((μ - l + 1 - ν) / 2) := by
    rw [map_div₀, h2]; simp
  have e4 : conj μ + 1 = conj (μ + 1) := by simp
  rw [wsQ, wsQ, e1, e2, e3, e4, map_mul, map_mul, map_mul, map_mul, conj_hypRegSeries,
    conj_ofReal_cpow (by positivity), conj_ofReal_cpow (by positivity), ← Gamma_conj, ← Gamma_conj,
    conj_conj, conj_conj]

theorem integral_ws_base {a b : ℝ} (ha : 0 < a) (hab : a < b) {l μ ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n)
    (hl : 0 < l.re) (hμ : 0 ≤ μ.re) (h : |ν.re| < (μ - l + 1).re) :
    wsValue a b l μ ν = wsRhs a b l μ ν := by
  have hb : 0 < b := ha.trans hab
  have h2 : conj (2 : ℂ) = 2 := by have := conj_ofReal 2; push_cast at this; exact this
  have hν' : ∀ n : ℤ, conj ν ≠ n := fun n e => hν n (by
    have := congrArg conj e; rwa [conj_conj, map_intCast] at this)
  have hc : |(conj ν).re| < (conj μ - conj l + 1).re := by simpa using h
  obtain ⟨i1, v1⟩ := integral_wsH_real ha hab hν hl hμ h
  obtain ⟨i2, v2⟩ := integral_wsH_real ha hab (l := conj l) (μ := conj μ) hν' (by simpa using hl)
    (by simpa using hμ) hc
  have i3 : IntegrableOn (fun t => conj (wsH a (conj l) (conj μ) (conj ν) b t)) (Ioi 0) :=
    Integrable.mono i2 (Complex.continuous_conj.comp_aestronglyMeasurable i2.1)
      (Eventually.of_forall fun t => (norm_conj _).le)
  have e : ∀ t ∈ Ioi (0 : ℝ), wsIntegrand a b l μ ν t =
      1 / 2 * (wsH a l μ ν b t + conj (wsH a (conj l) (conj μ) (conj ν) b t)) := fun t ht => by
    have hJ : conj (besselJ (conj μ) (a * t)) = besselJ μ (a * t) := by
      have h3 := besselJ_conj (z := ((a * t : ℝ) : ℂ)) (arg_ofReal_pos_ne_pi (mul_pos ha ht)) μ
      rw [conj_ofReal] at h3
      rw [← ofReal_mul, h3, conj_conj]
    have hH : conj (hankelH1 (conj ν) (b * t)) = hankelH2 ν (b * t) := by
      rw [← ofReal_mul]; exact conj_hankelH1_ofReal (mul_pos hb ht) ν
    rw [wsH, wsH, map_mul, map_mul, hJ, hH, show -conj l = conj (-l) by simp, conj_ofReal_cpow ht,
      wsIntegrand, dlmf_10_4_4_J ν]
    ring
  have hint : IntegrableOn (wsIntegrand a b l μ ν) (Ioi 0) :=
    IntegrableOn.congr_fun ((i1.add i3).const_mul (1 / 2)) (fun t ht => (e t ht).symm)
      measurableSet_Ioi
  have hcond : l.re < (μ + ν + 1).re := by
    have h3 := abs_lt.1 h
    simp only [sub_re, add_re, one_re] at h3 ⊢; linarith
  have hlim := tendsto_nhds_unique (tendsto_integral_ws ha hb hab.ne (by linarith) hcond)
    (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
  rw [hlim, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_add i1 i3,
    integral_conj, v1, v2, wsHValue_real ha hab, wsHValue_real ha hab]
  -- the constants
  set B := (μ - l + 1 - ν) / 2 with hB
  have hBre : 0 < B.re := by
    rw [hB, show (μ - l + 1 - ν) / 2 = ((1 / 2 : ℝ) : ℂ) * (μ - l + 1 - ν) by push_cast; ring,
      re_ofReal_mul, sub_re]
    linarith [(abs_lt.1 h).2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e5 : conj (1 / (2 * (π * I)) * cexp ((conj μ - conj l + 1 - conj ν) / 2 * π * I) *
      wsQ a b (conj l) (conj μ) (conj ν)) =
      -(1 / (2 * (π * I))) * cexp (-(B * π * I)) * wsQ a b l μ ν := by
    have e6 : (conj μ - conj l + 1 - conj ν) / 2 = conj B := by rw [hB, map_div₀, h2]; simp
    rw [e6, map_mul, map_mul, conj_wsQ ha hb, ← Complex.exp_conj]
    simp only [map_div₀, map_one, map_mul, h2, conj_ofReal, conj_I, conj_conj]
    congr 2
    · rw [mul_neg, mul_neg, div_neg]
    · congr 1; ring
  rw [e5]
  have hsin : cexp (B * π * I) - cexp (-(B * π * I)) = 2 * I * Complex.sin (π * B) := by
    rw [Complex.sin, show -(π * B) * I = -(B * π * I) by ring, show π * B * I = B * π * I by ring]
    linear_combination (cexp (B * π * I) - cexp (-(B * π * I))) * I_sq
  have hG := inv_Gamma_one_sub_eq hBre
  have hb2 : ((b / 2 : ℝ) : ℂ) ^ (-(μ - l + 1)) = ((b : ℂ) ^ (μ - l + 1))⁻¹ * 2 ^ (μ - l + 1) := by
    rw [show (b / 2 : ℝ) = b * 2⁻¹ by ring, ofReal_mul, ofReal_pos_mul_cpow hb, ofReal_inv,
      inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos), cpow_neg, cpow_neg, inv_inv]
    push_cast; rfl
  have ha2 : ((a / 2 : ℝ) : ℂ) ^ μ = (a : ℂ) ^ μ * (2 ^ μ)⁻¹ := by
    rw [show (a / 2 : ℝ) = a * 2⁻¹ by ring, ofReal_mul, ofReal_pos_mul_cpow ha, ofReal_inv,
      inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos)]
    push_cast; rfl
  have h2p : (2 : ℂ) ^ (μ - l + 1) = 2 ^ μ * (2 ^ l)⁻¹ * 2 := by
    rw [cpow_add _ _ two_ne_zero, cpow_sub _ _ two_ne_zero, cpow_one]; ring
  have h2μ : (2 : ℂ) ^ μ ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [wsRhs, show 1 / 2 * ν - 1 / 2 * μ + 1 / 2 * l + 1 / 2 = 1 - B by rw [hB]; ring,
    show 1 / 2 * ν + 1 / 2 * μ - 1 / 2 * l + 1 / 2 = (μ - l + 1 + ν) / 2 by ring,
    show 1 / 2 * (μ + ν - l + 1) = (μ - l + 1 + ν) / 2 by ring,
    show 1 / 2 * (μ - ν - l + 1) = B by rw [hB]; ring, div_eq_mul_inv _ (_ * Gamma (1 - B)),
    mul_inv, mul_inv, hG, wsQ, ← hB, hb2, ha2, h2p]
  have hfin : 1 / 2 * (1 / (2 * (π * I)) * cexp (B * π * I) + -(1 / (2 * (π * I))) *
      cexp (-(B * π * I))) = Complex.sin (π * B) / (2 * π) := by
    have h7 : 1 / 2 * (1 / (2 * (π * I)) * cexp (B * π * I) + -(1 / (2 * (π * I))) *
      cexp (-(B * π * I))) = 1 / (4 * (π * I)) * (cexp (B * π * I) - cexp (-(B * π * I))) := by
      ring
    rw [h7, hsin]
    have hI := I_ne_zero
    field_simp
    norm_num
  generalize hypRegSeries _ _ _ _ = X
  generalize Gamma ((μ - l + 1 + ν) / 2) = G1
  generalize Gamma B = G2
  generalize ((b : ℂ) ^ (μ - l + 1))⁻¹ = Y
  calc _ = 1 / 2 * (1 / (2 * (π * I)) * cexp (B * π * I) + -(1 / (2 * (π * I))) *
      cexp (-(B * π * I))) * ((a : ℂ) ^ μ * (2 ^ μ)⁻¹ * (Y * (2 ^ μ * (2 ^ l)⁻¹ * 2)) *
        (G1 * G2) * X) := by ring
    _ = _ := by rw [hfin]; field_simp

end Azurite.DLMF
