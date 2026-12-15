/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section6Ray
public import Azurite.Texts.DLMF.Chapter8.Section4
public import Azurite.Texts.DLMF.Chapter8.Section2Cont
public import Azurite.Texts.DLMF.Chapter5.Section9

@[expose] public section

/-!
# DLMF §8.14 Integrals

Everything goes through one Fubini lemma, `laplace_fubini`:
`∫₀^∞ x^{α−1} ∫_U w(u) e^{−σ(u)x} du dx = Γ(α) ∫_U w(u) σ(u)^{−α} du`, applied to
`Γ(b, x) = x^b ∫₀^∞ (1 + t)^{b−1} e^{−x(1+t)} dt` (8.6.5) and `γ(b, x) = x^b ∫₀¹ u^{b−1} e^{−xu} du`:

* `mellin_incGammaUpper`: `∫₀^∞ x^{a−1} e^{−sx} Γ(b, x) dx = Γ(a + b) ∫₀¹ v^{a−1} (1 + sv)^{−a−b} dv`
  (`ℜa > 0`, `ℜ(a + b) > 0`, `ℜs > −1`; after `t = 1/v − 1`);
* `mellin_incGammaLower`: `∫₀^∞ x^{a−1} e^{−sx} γ(b, x) dx = Γ(a + b) ∫₀¹ u^{b−1} (s + u)^{−a−b} du`;
* **`dlmf_8_14_1`** (with `γ(b, x)/Γ(b) = x^b γ*(b, x)`, all `ℜb > −1`), `dlmf_8_14_1_pos`;
  **`dlmf_8_14_2`**, `dlmf_8_14_2_b_zero` (`ln(1 + a)/a`), `dlmf_8_14_2_a_zero` (`Γ(b + 1)`);
  **`dlmf_8_14_3`**, **`dlmf_8_14_4`**.

8.14.5 and 8.14.6 (with `F(a, b; c; z)`) are in `Section14Hyp`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### A Fubini lemma for Laplace kernels -/

/-- `∫₀^∞ x^{α−1} ∫_U w(u) e^{−σ(u)x} du dx = Γ(α) ∫_U w(u) σ(u)^{−α} du` (`ℜα > 0`,
`ℜσ > 0` on `U`), with the outer integrand integrable. -/
theorem laplace_fubini {α : ℂ} (hα : 0 < α.re) {U : Set ℝ} (hU : MeasurableSet U)
    {w σ : ℝ → ℂ} (hw : Measurable w) (hσm : Measurable σ) (hσ : ∀ u ∈ U, 0 < (σ u).re)
    (hint : IntegrableOn (fun u => ‖w u‖ * (σ u).re ^ (-α.re)) U) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (α - 1) * ∫ u in U, w u * cexp (-(σ u * x))) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (α - 1) * ∫ u in U, w u * cexp (-(σ u * x)) =
      Gamma α * ∫ u in U, w u * σ u ^ (-α) := by
  set F : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (α - 1) * (w p.2 * cexp (-(σ p.2 * p.1))) with hF
  have hmeas : Measurable F := by
    have h1 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) ^ (α - 1) :=
      (measurable_ofReal.comp measurable_fst).pow_const _
    exact h1.mul ((hw.comp measurable_snd).mul
      (((hσm.comp measurable_snd).mul (measurable_ofReal.comp measurable_fst)).neg.cexp))
  have hFi : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict U)) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem hU] with u hu
      have := (integrableOn_cpow_mul_cexp_neg hα (hσ u hu)).const_mul (w u)
      refine this.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_)
      simp only [F]; ring
    · refine (hint.const_mul (Real.Gamma α.re)).congr
        (ae_restrict_of_forall_mem hU fun u hu => ?_)
      have hr := hσ u hu
      simp only [F]
      rw [show Real.Gamma α.re * (‖w u‖ * (σ u).re ^ (-α.re)) = ∫ x in Ioi (0 : ℝ),
          ‖w u‖ * (x ^ (α.re - 1) * Real.exp (-((σ u).re * x))) by
        rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr, one_div,
          Real.inv_rpow hr.le, Real.rpow_neg hr.le]; ring]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [show (x : ℂ) ^ (α - 1) * (w u * cexp (-(σ u * x))) =
        w u * ((x : ℂ) ^ (α - 1) * cexp (-(σ u * x))) by ring, norm_mul,
        norm_cpow_mul_cexp_neg hx]
  have hL : ∀ x : ℝ, (x : ℂ) ^ (α - 1) * ∫ u in U, w u * cexp (-(σ u * x)) =
      ∫ u in U, F (x, u) := fun x => by rw [← integral_const_mul]
  simp_rw [hL]
  refine ⟨hFi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun x u => F (x, u)) hFi, ← integral_const_mul]
  refine setIntegral_congr_fun hU fun u hu => ?_
  simp only [F]
  rw [show (fun x : ℝ => (x : ℂ) ^ (α - 1) * (w u * cexp (-(σ u * x)))) =
    fun x : ℝ => w u * ((x : ℂ) ^ (α - 1) * cexp (-(σ u * x))) by funext x; ring,
    integral_const_mul, integral_cpow_mul_cexp_neg hα (hσ u hu)]
  ring

/-! ### Two real-variable tools -/

/-- The substitution `t = 1/v − 1`: `∫₀^∞ g(t) dt = ∫₀¹ v^{−2} g(1/v − 1) dv`. -/
theorem integral_Ioi_eq_Ioo_inv (g : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), g t = ∫ v in Ioo (0 : ℝ) 1, (((v ^ 2)⁻¹ : ℝ) : ℂ) * g (v⁻¹ - 1) := by
  have himg : (fun v : ℝ => v⁻¹ - 1) '' Ioo 0 1 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨v, ⟨h0, h1⟩, rfl⟩
      simp only [mem_Ioi, sub_pos]
      exact (one_lt_inv₀ h0).2 h1
    · intro ht
      have ht' : 0 < t := ht
      refine ⟨(1 + t)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
      simp
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun v => -(v ^ 2)⁻¹) (fun v hv => ((hasDerivAt_inv hv.1.ne').sub_const 1).hasDerivWithinAt)
    (fun x _ y _ h => by simpa using h)]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have : 0 < (v ^ 2)⁻¹ := by have := hv.1; positivity
  rw [abs_neg, abs_of_pos this, Complex.real_smul]

/-- `(1 + t)^p` is integrable on `(0, ∞)` for `p < −1`. -/
theorem integrableOn_one_add_rpow {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ p) (Ioi 0) := by
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hc : ContinuousOn (fun t : ℝ => (1 + t) ^ p) (Ici 0) := fun t ht =>
    ((continuous_const.add continuous_id).continuousAt.rpow_const
      (Or.inl (by have : (0 : ℝ) ≤ t := ht; exact ne_of_gt (by show (0:ℝ) < 1 + t; linarith)))).continuousWithinAt
  rw [hu]
  refine IntegrableOn.union ?_ ?_
  · exact ((hc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine (integrableOn_Ioi_rpow_of_lt hp one_pos).mono'
      ((hc.mono (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht' : (1 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

theorem cpow_ofReal_inv {v : ℝ} (hv : 0 < v) (c : ℂ) : ((v⁻¹ : ℝ) : ℂ) ^ c = (v : ℂ) ^ (-c) := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hv.le]; exact Real.pi_pos.ne), cpow_neg]

/-! ### The Mellin–Laplace transform of `Γ(b, x)` -/

/-- `x^{a−1} e^{−sx} Γ(b, x) = x^{a+b−1} ∫₀^∞ (1 + t)^{b−1} e^{−(s+1+t)x} dt` (`x > 0`, 8.6.5). -/
theorem incGammaUpper_ofReal_eq_laplace (b : ℂ) {x : ℝ} (hx : 0 < x) (a s : ℂ) :
    (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaUpper b x =
      (x : ℂ) ^ (a + b - 1) * ∫ t in Ioi (0 : ℝ), ((1 + t : ℝ) : ℂ) ^ (b - 1) *
        cexp (-((s + 1 + t) * x)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [incGammaUpper_ofReal_eq_ray b hx, incGammaRayIntegral, show a + b - 1 = (a - 1) + b by ring,
    cpow_add _ _ hx0,
    ← integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) ((x : ℂ) ^ b * cexp (-(x : ℂ))),
    ← integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ)))
      ((x : ℂ) ^ (a - 1) * cexp (-(s * x))),
    ← integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) ((x : ℂ) ^ (a - 1) * (x : ℂ) ^ b)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [show -((s + 1 + (t : ℂ)) * x) = -(s * x) + -(x : ℂ) + -(x * t) by ring, exp_add, exp_add]
  ring

/-- **The master formula for `Γ`**: for `ℜa > 0`, `ℜ(a + b) > 0`, `ℜs > −1`,
`∫₀^∞ x^{a−1} e^{−sx} Γ(b, x) dx = Γ(a + b) ∫₀¹ v^{a−1} (1 + sv)^{−a−b} dv`. -/
theorem mellin_incGammaUpper {a b s : ℂ} (ha : 0 < a.re) (hab : 0 < (a + b).re)
    (hs : -1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaUpper b x)
        (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaUpper b x =
        Gamma (a + b) * ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (a - 1) * (1 + s * v) ^ (-(a + b)) := by
  set w : ℝ → ℂ := fun t => ((1 + t : ℝ) : ℂ) ^ (b - 1) with hw
  set σ : ℝ → ℂ := fun t => s + 1 + t with hσ
  have hwm : Measurable w := by
    simp only [hw]; exact (measurable_ofReal.comp (measurable_const.add measurable_id)).pow_const _
  have hσm : Measurable σ := measurable_const.add measurable_ofReal
  have hσre : ∀ t : ℝ, (σ t).re = s.re + 1 + t := fun t => by simp [σ]
  have hσp : ∀ t ∈ Ioi (0 : ℝ), 0 < (σ t).re := fun t ht => by
    rw [hσre]; have : (0 : ℝ) < t := ht; linarith
  set c : ℝ := min 1 (1 + s.re) with hc
  have hc0 : 0 < c := lt_min one_pos (by linarith)
  have hint : IntegrableOn (fun t => ‖w t‖ * (σ t).re ^ (-(a + b).re)) (Ioi 0) := by
    refine ((integrableOn_one_add_rpow (p := -a.re - 1) (by linarith)).const_mul
      (c ^ (-(a + b).re))).mono'
      ((hwm.norm.mul ((Complex.measurable_re.comp hσm).pow_const _)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have hw' : ‖w t‖ = (1 + t) ^ (b.re - 1) := by
      simp only [w]; rw [norm_cpow_eq_rpow_re_of_pos h1t]; simp
    have hle : c * (1 + t) ≤ s.re + 1 + t := by
      have h1 : c ≤ 1 := min_le_left _ _
      have h2 : c ≤ 1 + s.re := min_le_right _ _
      nlinarith
    have hpow : (s.re + 1 + t) ^ (-(a + b).re) ≤ c ^ (-(a + b).re) * (1 + t) ^ (-(a + b).re) := by
      rw [← Real.mul_rpow hc0.le h1t.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (hσp t ht).le _)), hw', hσre]
    calc (1 + t) ^ (b.re - 1) * (s.re + 1 + t) ^ (-(a + b).re)
        ≤ (1 + t) ^ (b.re - 1) * (c ^ (-(a + b).re) * (1 + t) ^ (-(a + b).re)) := by gcongr
      _ = c ^ (-(a + b).re) * (1 + t) ^ (-a.re - 1) := by
          rw [mul_left_comm, ← Real.rpow_add h1t, add_re]; ring_nf
  obtain ⟨hI, hV⟩ := laplace_fubini hab measurableSet_Ioi hwm hσm hσp hint
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (a + b - 1) * ∫ u in Ioi (0 : ℝ),
      w u * cexp (-(σ u * x))) (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) *
      incGammaUpper b x) (Ioi 0) := fun x hx =>
    (incGammaUpper_ofReal_eq_laplace b hx a s).symm
  refine ⟨hI.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, hV, integral_Ioi_eq_Ioo_inv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv.1.ne'
  have hvi : 0 < v⁻¹ := inv_pos.2 hv.1
  simp only [w, σ]
  rw [show (1 + (v⁻¹ - 1) : ℝ) = v⁻¹ by ring, cpow_ofReal_inv hv.1,
    show s + 1 + ((v⁻¹ - 1 : ℝ) : ℂ) = (1 + s * v) * ((v⁻¹ : ℝ) : ℂ) by
      push_cast; field_simp; ring,
    mul_ofReal_cpow _ _ hvi.le, cpow_ofReal_inv hv.1]
  have key : (((v ^ 2)⁻¹ : ℝ) : ℂ) * (v : ℂ) ^ (-(b - 1)) * (v : ℂ) ^ (-(-(a + b))) =
      (v : ℂ) ^ (a - 1) := by
    rw [ofReal_inv, ofReal_pow, ← cpow_natCast, ← cpow_neg, ← cpow_add _ _ hv0,
      ← cpow_add _ _ hv0]
    congr 1; push_cast; ring
  linear_combination (1 + s * v) ^ (-(a + b)) * key

/-! ### Elementary integrals over `(0, 1)` -/

theorem one_add_mul_mem_slitPlane_Icc {a : ℂ} (ha : -1 < a.re) {v : ℝ} (hv : v ∈ uIcc (0 : ℝ) 1) :
    1 + a * (v : ℂ) ∈ slitPlane := by
  rw [uIcc_of_le zero_le_one] at hv
  refine mem_slitPlane_of_re_pos ?_
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rcases le_or_gt 0 a.re with h | h
  · nlinarith [mul_nonneg h hv.1]
  · have : a.re * 1 ≤ a.re * v := mul_le_mul_of_nonpos_left hv.2 h.le
    linarith

theorem continuousOn_one_add_mul_cpow {a : ℂ} (ha : -1 < a.re) (c : ℂ) :
    ContinuousOn (fun v : ℝ => (1 + a * (v : ℂ)) ^ c) (uIcc 0 1) := fun _ hv =>
  ((continuousAt_const.add (continuousAt_const.mul continuous_ofReal.continuousAt)).cpow
    continuousAt_const (one_add_mul_mem_slitPlane_Icc ha hv)).continuousWithinAt

theorem integral_Ioo_eq_interval (f : ℝ → ℂ) :
    ∫ v in Ioo (0 : ℝ) 1, f v = ∫ v in (0 : ℝ)..1, f v := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- `∫₀¹ (1 + av)^c dv = ((1 + a)^{c+1} − 1)/(a(c + 1))` (`ℜa > −1`, `a ≠ 0`, `c ≠ −1`). -/
theorem integral_one_add_mul_cpow {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) {c : ℂ}
    (hc : c + 1 ≠ 0) :
    ∫ v in Ioo (0 : ℝ) 1, (1 + a * (v : ℂ)) ^ c = ((1 + a) ^ (c + 1) - 1) / (a * (c + 1)) := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => (1 + a * (v : ℂ)) ^ (c + 1) /
      (a * (c + 1))) ((1 + a * (v : ℂ)) ^ c) v := by
    intro v hv
    have h := ((((hasDerivAt_id (v : ℂ)).const_mul a).const_add 1).cpow_const (c := c + 1)
      (one_add_mul_mem_slitPlane_Icc ha hv)).comp_ofReal.div_const (a * (c + 1))
    refine h.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp
    simp
  rw [integral_Ioo_eq_interval, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_one_add_mul_cpow ha c).intervalIntegrable)]
  simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, add_zero, one_cpow]
  ring

/-- `∫₀¹ dv/(1 + av) = ln(1 + a)/a` (`ℜa > −1`, `a ≠ 0`). -/
theorem integral_one_add_mul_inv {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) :
    ∫ v in Ioo (0 : ℝ) 1, (1 + a * (v : ℂ)) ^ (-1 : ℂ) = log (1 + a) / a := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => log (1 + a * (v : ℂ)) / a)
      ((1 + a * (v : ℂ)) ^ (-1 : ℂ)) v := by
    intro v hv
    have h := ((((hasDerivAt_id (v : ℂ)).const_mul a).const_add 1).clog
      (one_add_mul_mem_slitPlane_Icc ha hv)).comp_ofReal.div_const a
    refine h.congr_deriv ?_
    rw [cpow_neg_one]
    have := slitPlane_ne_zero (one_add_mul_mem_slitPlane_Icc ha hv)
    field_simp
    simpa using this
  rw [integral_Ioo_eq_interval, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_one_add_mul_cpow ha _).intervalIntegrable)]
  simp

theorem integral_Ioo_cpow {r : ℂ} (hr : -1 < r.re) :
    ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ r = 1 / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  rw [integral_Ioo_eq_interval, integral_cpow (Or.inl hr)]
  simp [zero_cpow hr1]

/-! ### 8.14.2, 8.14.4 -/

/-- **DLMF 8.14.4**: `∫₀^∞ x^{a−1} Γ(b, x) dx = Γ(a + b)/a`, `ℜa > 0`, `ℜ(a + b) > 0`. -/
theorem dlmf_8_14_4 {a b : ℂ} (ha : 0 < a.re) (hab : 0 < (a + b).re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * incGammaUpper b x = Gamma (a + b) / a := by
  have h := (mellin_incGammaUpper ha hab (s := 0) (by simp)).2
  simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one, add_zero, one_cpow] at h
  rw [h, integral_Ioo_cpow (by simp; linarith), sub_add_cancel]
  ring

theorem integral_laplace_incGammaUpper {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) :
    IntegrableOn (fun x : ℝ => cexp (-(a * x)) * incGammaUpper b x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * incGammaUpper b x =
        Gamma (1 + b) * ∫ v in Ioo (0 : ℝ) 1, (1 + a * v) ^ (-(1 + b)) := by
  have h := mellin_incGammaUpper (a := 1) (b := b) (s := a) (by simp) (by simp; linarith) ha
  simp only [sub_self, cpow_zero, one_mul] at h
  exact h

/-- **DLMF 8.14.2**: `∫₀^∞ e^{−ax} Γ(b, x) dx = Γ(b) (1 − (1 + a)^{−b})/a`, `ℜa > −1`, `ℜb > −1`
(`a, b ≠ 0`; the limiting values are `dlmf_8_14_2_b_zero` and `dlmf_8_14_2_a_zero`). -/
theorem dlmf_8_14_2 {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * incGammaUpper b x =
      Gamma b * (1 - (1 + a) ^ (-b)) / a := by
  rw [(integral_laplace_incGammaUpper ha hb).2,
    integral_one_add_mul_cpow ha ha0 (by rw [show -(1 + b) + 1 = -b by ring]; exact neg_ne_zero.2 hb0),
    show -(1 + b) + 1 = -b by ring, add_comm 1 b, Gamma_add_one b hb0]
  field_simp
  ring

/-- **DLMF 8.14.2** at `b = 0` (the limiting value): `∫₀^∞ e^{−ax} Γ(0, x) dx = ln(1 + a)/a`. -/
theorem dlmf_8_14_2_b_zero {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * incGammaUpper 0 x = log (1 + a) / a := by
  rw [(integral_laplace_incGammaUpper ha (b := 0) (by simp)).2, add_zero, Gamma_one, one_mul,
    integral_one_add_mul_inv ha ha0]

/-- **DLMF 8.14.2** at `a = 0` (the limiting value): `∫₀^∞ Γ(b, x) dx = Γ(b + 1)`. -/
theorem dlmf_8_14_2_a_zero {b : ℂ} (hb : -1 < b.re) :
    ∫ x in Ioi (0 : ℝ), incGammaUpper b x = Gamma (b + 1) := by
  have h := (integral_laplace_incGammaUpper (a := 0) (by simp) hb).2
  simp only [zero_mul, neg_zero, Complex.exp_zero, one_mul, add_zero, one_cpow] at h
  rw [h, integral_const]
  simp [add_comm]

/-! ### 8.14.1 -/

theorem integral_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) = 1 / a := by
  have h := integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
  rw [h]; field_simp

/-- **DLMF 8.14.1**: `∫₀^∞ e^{−ax} γ(b, x)/Γ(b) dx = (1 + a)^{−b}/a`, `ℜa > 0`, `ℜb > −1`.  Here
`γ(b, x)/Γ(b) = x^b γ*(b, x)` (8.2.7) with the entire continuation `γ*` (`incGammaStarCont`);
at `b = 0` it is the limiting value `1`, which needs no special case. -/
theorem dlmf_8_14_1 {a b : ℂ} (ha : 0 < a.re) (hb : -1 < b.re) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * ((x : ℂ) ^ b * incGammaStarCont b x) =
      (1 + a) ^ (-b) / a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hI := (integral_laplace_incGammaUpper (a := a) (b := b) (by linarith) hb).1
  have heq : EqOn (fun x : ℝ => cexp (-(a * x)) * ((x : ℂ) ^ b * incGammaStarCont b x))
      (fun x : ℝ => cexp (-(a * x)) - (Gamma b)⁻¹ * (cexp (-(a * x)) * incGammaUpper b x))
      (Ioi 0) := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
    simp only [incGammaStarCont]
    rw [← mul_assoc ((x : ℂ) ^ b), ← cpow_add _ _ hx0, add_neg_cancel, cpow_zero]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub
    (integrableOn_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0 |>.congr_fun
      (fun x _ => by simp only [neg_mul]) measurableSet_Ioi) (hI.const_mul _),
    integral_const_mul, integral_cexp_neg_mul ha]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · rw [dlmf_8_14_2 (by linarith) hb ha0 hb0]
    have hG : Gamma b ≠ 0 := Gamma_ne_zero fun m hm => by
      rcases m with _ | m
      · exact hb0 (by simpa using hm)
      · have := congrArg re hm; simp at this; linarith
    field_simp
    ring

/-- **DLMF 8.14.1** for `ℜb > 0`, with `γ(b, x)/Γ(b)` literally. -/
theorem dlmf_8_14_1_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * (incGammaLower b x / Gamma b) = (1 + a) ^ (-b) / a := by
  rw [← dlmf_8_14_1 ha (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
  rw [incGammaStarCont_eq hb (ofReal_mem_slitPlane.2 hx), incGammaStar, incGammaP,
    ← mul_assoc ((x : ℂ) ^ b), ← cpow_add _ _ hx0, add_neg_cancel, cpow_zero, one_mul]

/-! ### The Mellin–Laplace transform of `γ(b, x)` and 8.14.3 -/

/-- `x^{a−1} e^{−sx} γ(b, x) = x^{a+b−1} ∫₀¹ u^{b−1} e^{−(s+u)x} du` (`x > 0`). -/
theorem incGammaLower_ofReal_eq_laplace (b : ℂ) {x : ℝ} (hx : 0 < x) (a s : ℂ) :
    (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLower b x =
      (x : ℂ) ^ (a + b - 1) * ∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (b - 1) * cexp (-((s + u) * x)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [incGammaLower, intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul (μ := volume.restrict (Ioc (0 : ℝ) 1))
      ((x : ℂ) ^ (a - 1) * cexp (-(s * x))),
    ← integral_const_mul (μ := volume.restrict (Ioc (0 : ℝ) 1)) ((x : ℂ) ^ (a + b - 1))]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have h1 : ((x : ℂ) * u) ^ (b - 1) = (x : ℂ) ^ (b - 1) * (u : ℂ) ^ (b - 1) := by
    rw [mul_cpow_ofReal_nonneg hx.le hu.1.le]
  rw [h1, show a + b - 1 = (a - 1) + (b - 1) + 1 by ring, cpow_add _ _ hx0, cpow_add _ _ hx0,
    cpow_one, show -((s + (u : ℂ)) * x) = -(s * x) + -(x * u) by ring, exp_add]
  ring

/-- **The master formula for `γ`**: for `ℜb > 0`, `ℜ(a + b) > 0`, `ℜs ≥ 0`, and `ℜs > 0` or
`ℜa < 0`: `∫₀^∞ x^{a−1} e^{−sx} γ(b, x) dx = Γ(a + b) ∫₀¹ u^{b−1} (s + u)^{−a−b} du`. -/
theorem mellin_incGammaLower {a b s : ℂ} (hb : 0 < b.re) (hab : 0 < (a + b).re)
    (hs : 0 ≤ s.re) (hsa : 0 < s.re ∨ a.re < 0) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLower b x)
        (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLower b x =
        Gamma (a + b) * ∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (b - 1) * (s + u) ^ (-(a + b)) := by
  set w : ℝ → ℂ := fun u => (u : ℂ) ^ (b - 1) with hw
  set σ : ℝ → ℂ := fun u => s + u with hσ
  have hwm : Measurable w := measurable_ofReal.pow_const _
  have hσm : Measurable σ := measurable_const.add measurable_ofReal
  have hσre : ∀ u : ℝ, (σ u).re = s.re + u := fun u => by simp [σ]
  have hσp : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < (σ u).re := fun u hu => by rw [hσre]; linarith [hu.1]
  have hmeas : AEStronglyMeasurable (fun u => ‖w u‖ * (σ u).re ^ (-(a + b).re))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hwm.norm.mul ((Complex.measurable_re.comp hσm).pow_const _)).aestronglyMeasurable
  have hrpow : ∀ {r : ℝ}, -1 < r → IntegrableOn (fun u : ℝ => u ^ r) (Ioc 0 1) := fun hr =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hr)
  have hnw : ∀ u ∈ Ioc (0 : ℝ) 1, ‖w u‖ = u ^ (b.re - 1) := fun u hu => by
    simp only [w]; rw [norm_cpow_eq_rpow_re_of_pos hu.1]; simp
  have hint : IntegrableOn (fun u => ‖w u‖ * (σ u).re ^ (-(a + b).re)) (Ioc 0 1) := by
    rcases hsa with hs0 | ha
    · refine ((hrpow (r := b.re - 1) (by linarith)).mul_const (s.re ^ (-(a + b).re))).mono'
        hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (hσp u hu).le _)), hnw u hu, hσre]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs0 (by linarith [hu.1]) (by linarith))
        (Real.rpow_nonneg hu.1.le _)
    · refine (hrpow (r := -a.re - 1) (by linarith)).mono' hmeas
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (hσp u hu).le _)), hnw u hu, hσre]
      calc u ^ (b.re - 1) * (s.re + u) ^ (-(a + b).re) ≤ u ^ (b.re - 1) * u ^ (-(a + b).re) := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hu.1 (by linarith) (by linarith))
              (Real.rpow_nonneg hu.1.le _)
        _ = u ^ (-a.re - 1) := by rw [← Real.rpow_add hu.1, add_re]; ring_nf
  obtain ⟨hI, hV⟩ := laplace_fubini hab measurableSet_Ioc hwm hσm hσp hint
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (a + b - 1) * ∫ u in Ioc (0 : ℝ) 1,
      w u * cexp (-(σ u * x))) (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) *
      incGammaLower b x) (Ioi 0) := fun x hx =>
    (incGammaLower_ofReal_eq_laplace b hx a s).symm
  exact ⟨hI.congr_fun heq measurableSet_Ioi, by
    rw [← setIntegral_congr_fun measurableSet_Ioi heq, hV]⟩

/-- **DLMF 8.14.3**: `∫₀^∞ x^{a−1} γ(b, x) dx = −Γ(a + b)/a`, `ℜa < 0`, `ℜ(a + b) > 0`. -/
theorem dlmf_8_14_3 {a b : ℂ} (ha : a.re < 0) (hab : 0 < (a + b).re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * incGammaLower b x = -Gamma (a + b) / a := by
  have hb : 0 < b.re := by have := add_re a b; linarith
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have h := (mellin_incGammaLower (s := 0) hb hab le_rfl (Or.inr ha)).2
  simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_add] at h
  rw [h, setIntegral_congr_fun measurableSet_Ioc (g := fun u : ℝ => (u : ℂ) ^ (-a - 1))
    (fun u hu => by
      simp only
      rw [← cpow_add _ _ (ofReal_ne_zero.2 hu.1.ne')]; ring_nf),
    integral_Ioc_eq_integral_Ioo, integral_Ioo_cpow (by simp; linarith)]
  rw [show -a - 1 + 1 = -a by ring]
  field_simp

end Azurite.DLMF
