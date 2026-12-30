/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32Prod
public import Azurite.Texts.DLMF.Chapter10.Section9Nicholson
public import Azurite.Texts.DLMF.Chapter10.Section34

@[expose] public section

/-!
# DLMF §10.37: Inequalities; monotonicity

* The monotonicity statements for real variables (`dlmf_10_37_x`, `dlmf_10_37_nu`) collect results of §10.26.
* **10.37.1**: `|K_ν(z)| < |K_μ(z)|` for `0 ≤ ν < μ`, `|ph z| ≤ ½π`, `z ≠ 0`. For `|ph z| < ½π`, 10.32.18 with `ζ = z̄` gives
  `|K_ν(z)|² = ½∫₀^∞ exp(−½t − ℜ(z²)/t) K_ν(|z|²/t) dt/t` (`norm_sq_besselK`), and `K_ν(y)`, `y > 0`, increases with `ν`.
  For `z = ∓ix`, `|K_ν(z)|² = ¼π²(J_ν²(x) + Y_ν²(x)) = 2∫₀^∞ cosh(2νt)K₀(2x sinh t)dt` by Nicholson's integral 10.9.30.
* "Note that previously we did mention that 10.37.1 holds for `|ph z| < π`. This is definitely not the case": since
  `K_{3/2}(z) = (1 + 1/z)K_{1/2}(z)`, the inequality is reversed for `ν = ½`, `μ = 3/2` at every nonreal `z` with `ℜz < −½`
  (`besselK_three_half_lt`), so it fails on every ray `½π < |ph z| < π` (`dlmf_10_37_1_sharp`).
-/

open Complex Set Filter Topology MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-! ### Real variables -/

/-- **§10.37**: for fixed `ν ≥ 0`, throughout `0 < x < ∞`, `I_ν(x)` is positive and increasing, `K_ν(x)` positive and
decreasing. -/
theorem dlmf_10_37_x {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ x, 0 < x → 0 < besselIr ν x ∧ 0 < besselKr ν x) ∧
    StrictMonoOn (besselIr ν) (Ioi 0) ∧ StrictAntiOn (besselKr ν) (Ioi 0) :=
  ⟨fun _ hx => ⟨besselIr_pos (by linarith) hx, besselKr_pos ν hx⟩, besselIr_strictMonoOn hν, besselKr_strictAntiOn ν⟩

/-- **§10.37**: for fixed `x > 0`, throughout `0 < ν < ∞` (and at `ν = 0`), `I_ν(x)` is decreasing and `K_ν(x)`
increasing. -/
theorem dlmf_10_37_nu {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun ν => besselIr ν x) (Ici 0) ∧ StrictMonoOn (fun ν => besselKr ν x) (Ici 0) :=
  ⟨fun _ hν _ _ h => besselIr_lt_order hν h hx, fun _ hν _ _ h => besselKr_lt_order hν h hx⟩

/-! ### 10.37.1 -/

theorem setIntegral_Ioi_lt {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t, 0 < t → f t < g t) : ∫ t in Ioi (0 : ℝ), f t < ∫ t in Ioi (0 : ℝ), g t := by
  rw [← sub_pos, ← integral_sub hg hf, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (sub_pos.2 (h t ht)).le) (hg.sub hf)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) fun t ht => ⟨(sub_pos.2 (h t ht)).ne', ht⟩)
  rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- The integrand of `norm_sq_besselK`. -/
noncomputable def besselKq (ν : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  Real.exp (-(t / 2) - (z ^ 2).re / t) * besselKr ν (‖z‖ ^ 2 / t) / t

/-- `|K_ν(z)|² = ½∫₀^∞ exp(−½t − ℜ(z²)/t) K_ν(|z|²/t) dt/t`, `ℜz > 0`, `ν` real. -/
theorem norm_sq_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ‖besselK ν z‖ ^ 2 = 1 / 2 * ∫ t in Ioi (0 : ℝ), besselKq ν z t := by
  have hπ := Real.pi_pos
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hzs : z ∈ slitPlane := Or.inl hz
  have harg : z.arg ≠ π := (mem_slitPlane_iff_arg.1 hzs).1
  have hsum : z + conj z = ((2 * z.re : ℝ) : ℂ) := by rw [add_conj]
  have h2 : 0 < 2 * z.re := by linarith
  have ha : arg (z + conj z) = 0 := by rw [hsum]; exact arg_ofReal_of_nonneg h2.le
  have hsa : arg z + arg (conj z) = 0 := by rw [arg_conj, ite_eq_right harg]; ring
  have h := dlmf_10_32_18_principal ν hzs (Or.inl (by rwa [conj_re])) (by rw [hsum]; exact ofReal_ne_zero.2 h2.ne')
    (by rw [ha, abs_zero]; linarith) (by rw [hsa]; linarith) (by rw [hsa]; exact hπ.le)
  rw [(dlmf_10_34_7 ν harg hz0).2, mul_conj, normSq_eq_norm_sq] at h
  have e : ∫ t in Ioi (0 : ℝ), cexp (-(t / 2 : ℂ) - (z ^ 2 + conj z ^ 2) / (2 * t)) * besselK ν (z * conj z / t) / t =
      ∫ t in Ioi (0 : ℝ), ((besselKq ν z t : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
    have hr : 0 < ‖z‖ ^ 2 / t := by have := norm_pos_iff.2 hz0; positivity
    have e1 : z * conj z / t = ((‖z‖ ^ 2 / t : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    have e2 : z ^ 2 + conj z ^ 2 = 2 * ((z ^ 2).re : ℂ) := by rw [← map_pow, add_conj]; push_cast; rfl
    simp only [besselKq]
    rw [e1, e2, ← besselKr_eq ν hr]
    push_cast
    congr 3
    field_simp
  rw [e, integral_complex_ofReal] at h
  refine ofReal_injective (h.trans ?_)
  push_cast; rfl

theorem continuousOn_besselKq (ν : ℝ) {z : ℂ} (hz : z ≠ 0) : ContinuousOn (besselKq ν z) (Ioi 0) := by
  have h0 : ∀ t ∈ Ioi (0 : ℝ), t ≠ 0 := fun t ht => (ne_of_gt ht)
  have h1 : ContinuousOn (fun t : ℝ => ‖z‖ ^ 2 / t) (Ioi 0) := continuousOn_const.div continuousOn_id h0
  have hK : ContinuousOn (besselKr ν) (Ioi 0) := fun x hx =>
    (hasDerivAt_besselKr ν hx).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun t : ℝ => (z ^ 2).re / t) (Ioi 0) := continuousOn_const.div continuousOn_id h0
  refine ContinuousOn.div (ContinuousOn.mul ?_ (hK.comp h1 fun t ht => ?_)) continuousOn_id h0
  · exact Real.continuous_exp.comp_continuousOn (((continuousOn_id.div_const 2).neg).sub h2)
  · have := norm_pos_iff.2 hz
    exact div_pos (by positivity) ht

theorem integrableOn_besselKq (ν : ℝ) {z : ℂ} (hz : 0 < z.re) : IntegrableOn (besselKq ν z) (Ioi 0) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hr0 : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
  obtain ⟨C, hC, hK⟩ := exists_norm_besselKL_le ν (δ := π / 2) (by positivity) le_rfl
  set m : ℝ := |ν| + 1 / 2 with hm
  set r : ℝ := ‖z‖ ^ 2 with hr
  have hc : 0 < 4 * z.re ^ 2 := by positivity
  have hsq : (z ^ 2).re + r = 2 * z.re ^ 2 := by
    rw [hr, ← normSq_eq_norm_sq, normSq_apply, pow_two z, mul_re]; ring
  have hi := (((integrableOn_rpow_mul_exp_inv hc (-m)).const_mul (C * r ^ m)).add
    ((integrableOn_rpow_mul_exp_inv hc m).const_mul (C * r ^ (-m))))
  refine Integrable.mono' hi ((continuousOn_besselKq ν hz0).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  have hy : 0 < r / t := by positivity
  have hb : besselKr ν (r / t) ≤ C * ((r / t) ^ m + (r / t) ^ (-m)) * Real.exp (-(r / t)) := by
    have h := hK ((Real.log (r / t) : ℝ) : ℂ) (by rw [ofReal_im, abs_zero]; linarith [Real.pi_pos])
    rw [ofReal_log hy.le, besselKL_log _ (ofReal_ne_zero.2 hy.ne'), Complex.exp_log (ofReal_ne_zero.2 hy.ne'),
      ← besselKr_eq ν hy, norm_real, Real.norm_of_nonneg (besselKr_pos ν hy).le, ← ofReal_log hy.le, ofReal_re,
      ofReal_re, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← hm] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (Real.exp_pos _).le)
    have p1 := Real.rpow_pos_of_pos hy m
    have p2 := Real.rpow_pos_of_pos hy (-m)
    have q1 : (r / t) ^ m = Real.exp (m * Real.log (r / t)) := by rw [Real.rpow_def_of_pos hy, mul_comm]
    have q2 : (r / t) ^ (-m) = Real.exp (m * -Real.log (r / t)) := by rw [Real.rpow_def_of_pos hy]; ring_nf
    rcases abs_choice (Real.log (r / t)) with h' | h' <;> rw [h']
    · rw [← q1]; linarith
    · rw [← q2]; linarith
  have hE : Real.exp (-(t / 2) - (z ^ 2).re / t) * Real.exp (-(r / t)) =
      Real.exp (-(t / 2) - 4 * z.re ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]; congr 1
    rw [show 4 * z.re ^ 2 = 2 * ((z ^ 2).re + r) by rw [hsq]; ring]
    field_simp; ring
  have hnn : 0 ≤ besselKq ν z t := by
    have := besselKr_pos ν hy; simp only [besselKq]; positivity
  rw [Real.norm_of_nonneg hnn]
  simp only [besselKq, Pi.add_apply]
  calc Real.exp (-(t / 2) - (z ^ 2).re / t) * besselKr ν (r / t) / t
      ≤ Real.exp (-(t / 2) - (z ^ 2).re / t) * (C * ((r / t) ^ m + (r / t) ^ (-m)) * Real.exp (-(r / t))) / t := by
        gcongr
    _ = C * ((r / t) ^ m + (r / t) ^ (-m)) / t * Real.exp (-(t / 2) - 4 * z.re ^ 2 / (2 * t)) := by rw [← hE]; ring
    _ = _ := by
        rw [Real.div_rpow hr0.le ht'.le, Real.div_rpow hr0.le ht'.le, Real.rpow_sub_one ht'.ne',
          Real.rpow_sub_one ht'.ne', Real.rpow_neg ht'.le]
        have := (Real.rpow_pos_of_pos ht' m).ne'
        field_simp

/-- 10.37.1 for `ℜz > 0`. -/
theorem norm_besselK_lt_of_re_pos {ν μ : ℝ} (hν : 0 ≤ ν) (h : ν < μ) {z : ℂ} (hz : 0 < z.re) :
    ‖besselK ν z‖ < ‖besselK μ z‖ := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_besselK ν hz, norm_sq_besselK μ hz]
  refine mul_lt_mul_of_pos_left (setIntegral_Ioi_lt (integrableOn_besselKq ν hz) (integrableOn_besselKq μ hz)
    fun t ht => ?_) (by norm_num)
  have hy : 0 < ‖z‖ ^ 2 / t := by have := norm_pos_iff.2 hz0; positivity
  have := besselKr_lt_order hν h hy
  simp only [besselKq]
  gcongr

/-- `|H^{(1)}_ν(x)|² = (8/π²)∫₀^∞ cosh(2νt)K₀(2x sinh t)dt`, `ν` real, `x > 0`, with the integrand integrable. -/
theorem norm_sq_hankelH1_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.cosh (2 * ν * t) * besselKr 0 (2 * x * Real.sinh t)) (Ioi 0) ∧
    ‖hankelH1 ν x‖ ^ 2 = 8 / π ^ 2 * ∫ t in Ioi (0 : ℝ), Real.cosh (2 * ν * t) * besselKr 0 (2 * x * Real.sinh t) := by
  have hs : ∀ t, 0 < t → 0 < 2 * x * Real.sinh t := fun t ht => by
    have := Real.sinh_pos_iff.2 ht; positivity
  constructor
  · refine Integrable.mono' (integrableOn_nicholson (ν : ℂ) hx) (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · have hK : ContinuousOn (besselKr 0) (Ioi 0) := fun x hx =>
        (hasDerivAt_besselKr 0 hx).continuousAt.continuousWithinAt
      have c1 := Real.continuous_cosh
      have c2 := Real.continuous_sinh
      exact ContinuousOn.mul (by fun_prop) (hK.comp (by fun_prop) fun t ht => hs t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) < t := ht
      have hp := besselKr_pos 0 (hs t ht)
      have e := besselKr_eq 0 (hs t ht)
      rw [ofReal_zero] at e
      rw [abs_of_pos (Real.sinh_pos_iff.2 ht'), ← e, norm_real, Real.norm_of_nonneg hp.le, ofReal_re,
        Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le hp.le)]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      rw [← Real.cosh_abs, Real.cosh_eq, abs_mul, abs_mul, abs_two]
      have : Real.exp (-(2 * |ν| * |t|)) ≤ Real.exp (2 * |ν| * |t|) :=
        Real.exp_le_exp.2 (by have : 0 ≤ 2 * |ν| * |t| := by positivity
                              linarith)
      linarith
  · have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hx' : arg (x : ℂ) ≠ π := by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne
    have h2 := (dlmf_10_11_9 ν hx' hxc).2.2.2
    rw [conj_ofReal] at h2
    have h1 : ((‖hankelH1 ν x‖ ^ 2 : ℝ) : ℂ) = besselJ ν x ^ 2 + besselY ν x ^ 2 := by
      rw [← normSq_eq_norm_sq, ← mul_conj, ← h2, hankelH1, hankelH2]
      linear_combination (-(besselY ν x ^ 2)) * I_sq
    rw [nicholson_real ν hx] at h1
    have e : ∫ t in Ioi (0 : ℝ), Complex.cosh (2 * ν * t) * besselK 0 (2 * x * Real.sinh t) =
        ∫ t in Ioi (0 : ℝ), ((Real.cosh (2 * ν * t) * besselKr 0 (2 * x * Real.sinh t) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have e := besselKr_eq 0 (hs t ht)
      rw [ofReal_mul, e]; push_cast; rfl
    rw [e, integral_complex_ofReal] at h1
    exact_mod_cast h1

/-- 10.37.1 at `z = −ix`, `x > 0`. -/
theorem norm_besselK_lt_neg_I {ν μ : ℝ} (hν : 0 ≤ ν) (h : ν < μ) {x : ℝ} (hx : 0 < x) :
    ‖besselK ν (-I * x)‖ < ‖besselK μ (-I * x)‖ := by
  have hπ := Real.pi_pos
  have hz0 : -I * (x : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ofReal_ne_zero.2 hx.ne')
  have ha : arg (-I * (x : ℂ)) ≤ π / 2 := by
    rw [mul_comm, arg_ofReal_mul hx _, arg_neg_I]; linarith
  have e : I * (-I * (x : ℂ)) = x := by linear_combination (-(x : ℂ)) * I_sq
  rw [(norm_besselI_besselK ν hz0 ha).2, (norm_besselI_besselK μ hz0 ha).2, e]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  obtain ⟨i1, k1⟩ := norm_sq_hankelH1_ofReal ν hx
  obtain ⟨i2, k2⟩ := norm_sq_hankelH1_ofReal μ hx
  rw [k1, k2]
  refine mul_lt_mul_of_pos_left (setIntegral_Ioi_lt i1 i2 fun t ht => ?_) (by positivity)
  have := Real.sinh_pos_iff.2 ht
  refine mul_lt_mul_of_pos_right (Real.cosh_lt_cosh.2 ?_) (besselKr_pos 0 (by positivity))
  have hμ := hν.trans h.le
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  gcongr

theorem norm_besselK_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) (hz0 : z ≠ 0) :
    ‖besselK ν (conj z)‖ = ‖besselK ν z‖ := by
  rw [(dlmf_10_34_7 ν hz hz0).2, RCLike.norm_conj]

/-- **DLMF 10.37.1**: `|K_ν(z)| < |K_μ(z)|`, `0 ≤ ν < μ`, `|ph z| ≤ ½π` (`z ≠ 0`). -/
theorem dlmf_10_37_1 {ν μ : ℝ} (hν : 0 ≤ ν) (h : ν < μ) {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| ≤ π / 2) :
    ‖besselK ν z‖ < ‖besselK μ z‖ := by
  have hπ := Real.pi_pos
  rcases (abs_arg_le_pi_div_two_iff.1 hz).lt_or_eq with hre | hre
  · exact norm_besselK_lt_of_re_pos hν h hre
  have him : z.im ≠ 0 := fun hi => hz0 (Complex.ext hre.symm hi)
  rcases lt_or_gt_of_ne him with hi | hi
  · have e : z = -I * ((-z.im : ℝ) : ℂ) := Complex.ext (by simp [← hre]) (by simp)
    rw [e]; exact norm_besselK_lt_neg_I hν h (by linarith)
  · have e : z = conj (-I * (z.im : ℂ)) := Complex.ext (by simp [← hre]) (by simp)
    have h0 : -I * (z.im : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ofReal_ne_zero.2 hi.ne')
    have ha : arg (-I * (z.im : ℂ)) ≠ π := by
      rw [mul_comm, arg_ofReal_mul hi _, arg_neg_I]; linarith
    rw [e, norm_besselK_conj ν ha h0, norm_besselK_conj μ ha h0]
    exact norm_besselK_lt_neg_I hν h hi

/-! ### The sector cannot be enlarged -/

/-- `K_{3/2}(z) = (1 + 1/z)K_{1/2}(z)`. -/
theorem besselK_three_half {z : ℂ} (hz : z ≠ 0) : besselK (3 / 2) z = (1 + 1 / z) * besselK (1 / 2) z := by
  have h := besselK_rec (1 / 2) hz
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, dlmf_10_27_3 _ hz] at h
  linear_combination -h

/-- For nonreal `z` with `ℜz < −½` the inequality 10.37.1 is reversed for `ν = ½`, `μ = 3/2`. -/
theorem besselK_three_half_lt {z : ℂ} (hre : z.re < -1 / 2) (him : z.im ≠ 0) :
    ‖besselK (3 / 2 : ℝ) z‖ < ‖besselK (1 / 2 : ℝ) z‖ := by
  have key : ∀ z : ℂ, z.re < -1 / 2 → z.im < 0 → ‖besselK (3 / 2 : ℝ) z‖ < ‖besselK (1 / 2 : ℝ) z‖ := by
    intro z hre him
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_im] at him; exact lt_irrefl _ him
    have hs : I * z ∈ slitPlane := by rw [mem_slitPlane_iff]; left; rw [I_mul_re]; linarith
    have hiz := slitPlane_ne_zero hs
    have hK : besselK (1 / 2) z ≠ 0 := by
      have ha : arg z ≤ π / 2 := by linarith [arg_neg_iff.2 him, Real.pi_pos]
      rw [besselK_eq_hankelH1_of_arg _ hz0 ha, (dlmf_10_16_2 hs).1.1, (dlmf_10_16_2 hs).1.2]
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have h2 : (2 / (π * (I * z))) ^ (1 / 2 : ℂ) ≠ 0 :=
        cpow_ne_zero_iff.2 (Or.inl (div_ne_zero two_ne_zero (mul_ne_zero hπ hiz)))
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hπ I_ne_zero) two_ne_zero) (Complex.exp_ne_zero _))
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) h2) (Complex.exp_ne_zero _))
    have hn : ‖1 + 1 / z‖ < 1 := by
      rw [show 1 + 1 / z = (z + 1) / z by field_simp, norm_div, div_lt_one (norm_pos_iff.2 hz0)]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]
      nlinarith
    push_cast
    rw [besselK_three_half hz0, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 hK) hn
  rcases lt_or_gt_of_ne him with hi | hi
  · exact key z hre hi
  · have hz0 : z ≠ 0 := fun h => by rw [h, zero_im] at hi; exact lt_irrefl _ hi
    have ha : arg z ≠ π := fun h => hi.ne' (arg_eq_pi_iff.1 h).2
    rw [← norm_besselK_conj _ ha hz0, ← norm_besselK_conj _ ha hz0]
    exact key _ (by simpa using hre) (by simpa using hi)

/-- **§10.37**, "10.37.1 holds for `|ph z| < π`. This is definitely not the case": 10.37.1 fails on every ray
`ph z = θ`, `½π < |θ| < π`, already for `ν = ½`, `μ = 3/2`. -/
theorem dlmf_10_37_1_sharp {θ : ℝ} (h1 : π / 2 < |θ|) (h2 : |θ| < π) :
    ∃ z : ℂ, z ≠ 0 ∧ arg z = θ ∧ ‖besselK (3 / 2 : ℝ) z‖ < ‖besselK (1 / 2 : ℝ) z‖ := by
  have hπ := Real.pi_pos
  have hc : Real.cos θ < 0 := by
    rw [← Real.cos_abs]; exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
  have hs : Real.sin θ ≠ 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < |θ|) h2
    rcases abs_choice θ with e | e <;> rw [e] at h
    · exact h.ne'
    · rw [Real.sin_neg] at h; linarith
  obtain ⟨l, u⟩ := abs_lt.1 h2
  set r : ℝ := -1 / Real.cos θ with hr
  have hr0 : 0 < r := div_pos_of_neg_of_neg (by norm_num) hc
  have hrc : r * Real.cos θ = -1 := div_mul_cancel₀ _ hc.ne
  refine ⟨r * (Complex.cos θ + Complex.sin θ * I), ?_, arg_mul_cos_add_sin_mul_I hr0 ⟨l, u.le⟩, ?_⟩
  · refine mul_ne_zero (ofReal_ne_zero.2 hr0.ne') ?_
    rw [← Complex.exp_mul_I]; exact Complex.exp_ne_zero _
  · rw [← ofReal_cos, ← ofReal_sin]
    refine besselK_three_half_lt ?_ ?_
    · have : ((r : ℂ) * (Real.cos θ + Real.sin θ * I)).re = r * Real.cos θ := by
        rw [re_ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      rw [this, hrc]; norm_num
    · have : ((r : ℂ) * (Real.cos θ + Real.sin θ * I)).im = r * Real.sin θ := by
        rw [im_ofReal_mul, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
      rw [this]; exact mul_ne_zero hr0.ne' hs

end Azurite.DLMF
