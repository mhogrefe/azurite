/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14Mellin
public import Azurite.Texts.DLMF.Chapter10.Section32MB
public import Azurite.Texts.DLMF.Chapter12.Section5Contour

@[expose] public section

/-!
# DLMF §12.5(iii): the Mellin–Barnes integrals 12.5.8, 12.5.9

"The contour separates the poles of `Γ(t)` from those of `Γ(½ + a − 2t)`": as in 10.32.14, the contour is the line `ℜt = c`, `2c < ½ + ℜa`, to the left of the poles of
`Γ(½ + a − 2t)`, together with positive circles of radius `r` around the poles `0, −1, …, −(M − 1)` of `Γ(t)` to the right of the line; no circle contains a pole of
`Γ(½ + a − 2t)`. Such a contour exists for every `a ≠ −½, −3/2, …` (`exists_pcf_contour`); for `ℜa > −½` the line alone does (`M = 0`, `0 < c`).

Proof of 12.5.8 (`s = ½ + a`, `J_s(x) = Γ(s)e^{¼x²}U(s − ½, x)`): for `c > 0`, `M = 0`, `x > 0`, put `e^{−q} = (2πi)⁻¹∫Γ(t)q^{−t}dt` into 12.5.1. As functions of `x`, both `x^sJ_s(x)` and the
contour integral satisfy `f_s′ = x^{−3}f_{s+2}` (12.8.1, 12.8.2), where `t ↦ t + 1` removes one circle, and tend to `Γ(s)` as `x → ∞`; this gives every `s`, `M` by induction
on `M` (`pcfMB_real`). Both sides are holomorphic in `ln z` for `|ph z| < ¾π`. 12.5.9 is 12.5.8 for `U(−a, ±iz)` with 12.2.20.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The integrand -/

/-- `Γ(t)Γ(s − 2t)`. -/
noncomputable def mbPcf (s t : ℂ) : ℂ := Gamma t * Gamma (s - 2 * t)

theorem mbPcf_line_arg (s : ℂ) (c t : ℝ) : s - 2 * ((c : ℂ) + t * I) = s - 2 * c + ((-2 * t : ℝ) : ℂ) * I := by push_cast; ring

theorem mbPcf_re {s : ℂ} {c : ℝ} (hcs : 2 * c < s.re) : 0 < (s - 2 * (c : ℂ)).re := by
  rw [sub_re, show (2 * (c : ℂ)) = ((2 * c : ℝ) : ℂ) by push_cast; rfl, ofReal_re]; linarith

theorem continuous_mbPcf_line {s : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcs : 2 * c < s.re) : Continuous fun t : ℝ => mbPcf s (c + t * I) := by
  have h := (continuous_Gamma_line (mbPcf_re hcs)).comp (by fun_prop : Continuous fun t : ℝ => -2 * t)
  refine (continuous_Gamma_line_of_ne hc).mul (h.congr fun t => ?_)
  simp only [Function.comp]; rw [mbPcf_line_arg]

theorem exists_bound_mbPcf {s : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcs : 2 * c < s.re) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖mbPcf s (c + t * I)‖ ≤ C * Real.exp (-((3 * π / 2 - η) * |t|)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-c)
  obtain ⟨C₁, hC₁, b₁⟩ := exists_bound_Gamma_line_of_ne (ε := η / 3) (by positivity) n c (by linarith) hc
  obtain ⟨C₂, hC₂, b₂⟩ := exists_bound_Gamma_line (mbPcf_re hcs) (ε := η / 3) (by positivity)
  refine ⟨C₁ * C₂, by positivity, fun t => ?_⟩
  have h2 := b₂ (-2 * t)
  rw [← mbPcf_line_arg, abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at h2
  rw [mbPcf, norm_mul]
  calc _ ≤ C₁ * Real.exp (-((π / 2 - η / 3) * |t|)) * (C₂ * Real.exp (-((π / 2 - η / 3) * (2 * |t|)))) := mul_le_mul (b₁ t) h2 (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * (Real.exp (-((π / 2 - η / 3) * |t|)) * Real.exp (-((π / 2 - η / 3) * (2 * |t|)))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem integrable_mbPcf {s : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcs : 2 * c < s.re) : Integrable fun t : ℝ => mbPcf s (c + t * I) := by
  have hπ := Real.pi_pos
  obtain ⟨C, _, h⟩ := exists_bound_mbPcf hc hcs (η := π) hπ
  exact ((integrable_exp_neg_mul_abs (c := 3 * π / 2 - π) (by linarith)).const_mul C).mono' (continuous_mbPcf_line hc hcs).aestronglyMeasurable (Eventually.of_forall h)

/-! ### Real variable -/

/-- `∫Γ(c + iτ)Γ(s − 2(c + iτ))v^{−(c+iτ)}dτ`. -/
noncomputable def mbPcfL (s : ℂ) (c v : ℝ) : ℂ := ∫ t : ℝ, mbPcf s (c + t * I) * (v : ℂ) ^ (-((c : ℂ) + t * I))

theorem hasDerivAt_mbPcfL {s : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcs : 2 * c < s.re) {x : ℝ} (hx : 0 < x) : HasDerivAt (mbPcfL s c) (-mbPcfL (s + 2) (c + 1) x) x := by
  have hc1 : ∀ m : ℕ, c + 1 ≠ -m := fun m h => hc (m + 1) (by push_cast; linarith)
  have hcs1 : 2 * (c + 1) < (s + 2).re := by simp; linarith
  have hi := integrable_mbPcf hc hcs
  have hi1 := integrable_mbPcf hc1 hcs1
  have hcont := continuous_mbPcf_line hc hcs
  have hcont1 := continuous_mbPcf_line hc1 hcs1
  have hF : Integrable fun t : ℝ => mbPcf s (c + t * I) * (x : ℂ) ^ (-((c : ℂ) + t * I)) :=
    (hi.norm.mul_const (x ^ (-c))).mono' (hcont.mul (continuous_cpow_neg_line hx c)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [norm_mul, norm_ofReal_cpow_neg_line hx])
  set B := (x / 2) ^ (-(c + 1)) + (2 * x) ^ (-(c + 1)) with hB
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (x₀ := x) (s := Ioo (x / 2) (2 * x))
    (F := fun (x : ℝ) (t : ℝ) => mbPcf s (c + t * I) * (x : ℂ) ^ (-((c : ℂ) + t * I)))
    (F' := fun (x : ℝ) (t : ℝ) => -(mbPcf (s + 2) (((c + 1 : ℝ) : ℂ) + t * I) * (x : ℂ) ^ (-(((c + 1 : ℝ) : ℂ) + t * I))))
    (bound := fun t : ℝ => ‖mbPcf (s + 2) (((c + 1 : ℝ) : ℂ) + t * I)‖ * B)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hcont.mul (continuous_cpow_neg_line hy c)).aestronglyMeasurable)
    hF ((hcont1.mul (continuous_cpow_neg_line hx (c + 1))).neg).aestronglyMeasurable
    (Eventually.of_forall fun t y hy => by
      have hy0 : 0 < y := by linarith [hy.1]
      rw [norm_neg, norm_mul, norm_ofReal_cpow_neg_line hy0]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hB]
      rcases le_total 0 (-(c + 1)) with h | h
      · have h1 := Real.rpow_le_rpow hy0.le hy.2.le h
        have h2 : 0 ≤ (x / 2) ^ (-(c + 1)) := by positivity
        linarith
      · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x / 2) hy.1.le h
        have h2 : 0 ≤ (2 * x) ^ (-(c + 1)) := by positivity
        linarith)
    (hi1.norm.mul_const B)
    (Eventually.of_forall fun t y hy => by
      have hy0 : 0 < y := by linarith [hy.1]
      have hne : (c : ℂ) + t * I ≠ 0 := by simpa using Gamma_line_ne_pole hc t 0
      have h1 : HasDerivAt (fun w : ℂ => w ^ (-((c : ℂ) + t * I))) (-((c : ℂ) + t * I) * (y : ℂ) ^ (-((c : ℂ) + t * I) - 1)) (y : ℂ) := by
        have := (hasDerivAt_id (y : ℂ)).cpow_const (c := -((c : ℂ) + t * I)) (Complex.ofReal_mem_slitPlane.2 hy0)
        simpa using this
      refine ((h1.comp_ofReal).const_mul _).congr_deriv ?_
      rw [show (((c + 1 : ℝ) : ℂ) + t * I) = (c : ℂ) + t * I + 1 by push_cast; ring, mbPcf, mbPcf, Complex.Gamma_add_one _ hne,
        show s + 2 - 2 * ((c : ℂ) + t * I + 1) = s - 2 * (c + t * I) by ring, show -((c : ℂ) + t * I + 1) = -((c : ℂ) + t * I) - 1 by ring]
      ring)
  have h := hd.2
  rw [integral_neg] at h
  exact h

theorem tendsto_mbPcfL_zero {s : ℂ} {c : ℝ} (hc0 : c < 0) : Tendsto (mbPcfL s c) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun y : ℝ => (∫ t : ℝ, ‖mbPcf s (c + t * I)‖) * y ^ (-c)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (-c) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul (∫ t : ℝ, ‖mbPcf s (c + t * I)‖)
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [mbPcfL, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun t => ?_)))
  simp only
  rw [norm_mul, norm_ofReal_cpow_neg_line hy]

/-- `∑_{n<M}((−1)ⁿ/n!)Γ(s + 2n)vⁿ`, the residues. -/
noncomputable def mbPcfR (s : ℂ) (M : ℕ) (v : ℂ) : ℂ := ∑ n ∈ Finset.range M, (-1) ^ n / n ! * Gamma (s + 2 * n) * v ^ n

theorem hasDerivAt_mbPcfR (s : ℂ) (M : ℕ) (v : ℝ) : HasDerivAt (fun v : ℝ => mbPcfR s (M + 1) v) (-mbPcfR (s + 2) M v) v := by
  have h2 : HasDerivAt (fun w : ℂ => mbPcfR s (M + 1) w) (∑ n ∈ Finset.range (M + 1), (-1) ^ n / n ! * Gamma (s + 2 * n) * (n * (v : ℂ) ^ (n - 1))) (v : ℂ) :=
    HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n (v : ℂ)).const_mul _
  refine h2.comp_ofReal.congr_deriv ?_
  rw [Finset.sum_range_succ', mbPcfR, ← Finset.sum_neg_distrib]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [Nat.add_sub_cancel, Nat.factorial_succ, show s + 2 * ((n + 1 : ℕ) : ℂ) = s + 2 + 2 * n by push_cast; ring, pow_succ]
  push_cast; field_simp

/-! ### `x^sΓ(s)e^{¼x²}U(s − ½, x)` -/

/-- `Γ(s)e^{¼z²}U(s − ½, z)`; `= ∫₀^∞t^{s−1}e^{−½t²−zt}dt` for `ℜs > 0`. -/
noncomputable def pcfJc (s z : ℂ) : ℂ := Gamma s * (cexp (1 / 4 * z ^ 2) * pcfU (s - 1 / 2) z)

theorem pcfJc_eq {s : ℂ} (hs : 0 < s.re) (z : ℂ) : pcfJc s z = pcfJ s z := by
  have hG := Complex.Gamma_ne_zero_of_re_pos hs
  have h := dlmf_12_5_1 (a := s - 1 / 2) (by rw [sub_re]; norm_num; linarith) z
  rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1 / 2 - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))) = pcfJ s z by rw [pcfJ, show s - 1 / 2 - 1 / 2 = s - 1 by ring],
    show 1 / 2 + (s - 1 / 2) = s by ring] at h
  have hE := exp_quarter_mul z
  rw [pcfJc, h]
  generalize cexp (-(1 / 4 * z ^ 2)) = E' at hE ⊢
  generalize cexp (1 / 4 * z ^ 2) = E at hE ⊢
  field_simp; linear_combination pcfJ s z * hE

theorem hasDerivAt_pcfJc {s : ℂ} (hs : s ≠ 0) (z : ℂ) : HasDerivAt (pcfJc s) (-pcfJc (s + 1) z) z := by
  have h1 : HasDerivAt (fun z : ℂ => cexp (1 / 4 * z ^ 2)) (z / 2 * cexp (1 / 4 * z ^ 2)) z := (hasDerivAt_quarter_sq z).cexp.congr_deriv (by ring)
  refine ((h1.mul (isPCFOn_pcfU (s - 1 / 2) z (mem_univ z)).1).const_mul (Gamma s)).congr_deriv ?_
  have h := pcfU_raise (s - 1 / 2) z
  rw [pcfJc, Complex.Gamma_add_one s hs, show s + 1 - 1 / 2 = s - 1 / 2 + 1 by ring]
  linear_combination Gamma s * cexp (1 / 4 * z ^ 2) * h

theorem pcfJc_rec {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) (z : ℂ) : pcfJc (s + 2) z = s * pcfJc s z - z * pcfJc (s + 1) z := by
  have h1 := pcfU_raise (s + 1 - 1 / 2) z
  have h2 := pcfU_lower (s + 1 - 1 / 2) z
  rw [show s + 1 - 1 / 2 - 1 = s - 1 / 2 by ring] at h2
  rw [pcfJc, pcfJc, pcfJc, show s + 2 = s + 1 + 1 by ring, Complex.Gamma_add_one _ hs1, Complex.Gamma_add_one s hs, show s + 1 + 1 - 1 / 2 = s + 1 - 1 / 2 + 1 by ring, h2]
  linear_combination (s * Gamma s * cexp (1 / 4 * z ^ 2)) * h1

theorem hasDerivAt_rpow_mul_pcfJc {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ s * pcfJc s x) (((x : ℂ) ^ 3)⁻¹ * ((x : ℂ) ^ (s + 2) * pcfJc (s + 2) x)) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  refine ((hasDerivAt_cpow_ofReal s hx).mul (hasDerivAt_pcfJc hs (x : ℂ)).comp_ofReal).congr_deriv ?_
  have e1 : (x : ℂ) ^ (s - 1) = (x : ℂ) ^ s / x := by rw [cpow_sub _ _ hx0, cpow_one]
  have e2 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ s * (x : ℂ) ^ 2 := by rw [cpow_add _ _ hx0, cpow_two]
  rw [pcfJc_rec hs hs1, e1, e2]; field_simp; ring

/-- `x^sJ_s(x) = ∫₀^∞r^{s−1}e^{−r−r²/(2x²)}dr`, `ℜs > 0`. -/
theorem rpow_mul_pcfJ {s : ℂ} {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ s * pcfJ s x = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * cexp (-r) * cexp (-(((1 / (2 * x ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ 2)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := integral_comp_mul_left_Ioi (fun r : ℝ => (r : ℂ) ^ (s - 1) * cexp (-r) * cexp (-(((1 / (2 * x ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ 2))) 0 hx
  rw [mul_zero] at h
  have h2 : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * cexp (-r) * cexp (-(((1 / (2 * x ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ 2)) =
      x * ∫ t in Ioi (0 : ℝ), ((x * t : ℝ) : ℂ) ^ (s - 1) * cexp (-((x * t : ℝ) : ℂ)) * cexp (-(((1 / (2 * x ^ 2) : ℝ) : ℂ) * ((x * t : ℝ) : ℂ) ^ 2)) := by
    rw [h, Complex.real_smul]; push_cast; field_simp
  rw [h2, pcfJ, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have e1 : ((x * t : ℝ) : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) := by rw [ofReal_mul]; exact ofReal_mul_cpow hx.le _ _
  have e2 : (x : ℂ) ^ s = (x : ℂ) ^ (s - 1) * x := by
    have := cpow_add (s - 1) 1 hx0
    rwa [sub_add_cancel, cpow_one] at this
  have e3 : cexp (-((x * t : ℝ) : ℂ)) * cexp (-(((1 / (2 * x ^ 2) : ℝ) : ℂ) * ((x * t : ℝ) : ℂ) ^ 2)) = cexp (-(1 / 2 * (t : ℂ) ^ 2 + x * t)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [e1, e2, mul_assoc ((x : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1)), e3]; ring

/-- `x^sJ_s(x) → Γ(s)` as `x → ∞`, `s ≠ 0, −1, −2, …`. -/
theorem tendsto_rpow_mul_pcfJc {s : ℂ} (hs : ∀ j : ℕ, s ≠ -j) : Tendsto (fun x : ℝ => (x : ℂ) ^ s * pcfJc s x) atTop (𝓝 (Gamma s)) := by
  have base {s : ℂ} (hs : 0 < s.re) : Tendsto (fun x : ℝ => (x : ℂ) ^ s * pcfJc s x) atTop (𝓝 (Gamma s)) := by
    have hG : Gamma s = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * cexp (-r) := by
      rw [Complex.Gamma_eq_integral hs, GammaIntegral]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only; push_cast; ring
    have hi : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * cexp (-r)) (Ioi 0) := by
      have := integrableOn_cpow_sub_one_mul_cexp_neg hs (z := 1) (by simp)
      simpa only [one_mul] using this
    have h : Tendsto (fun x : ℝ => ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * cexp (-r) * cexp (-(((1 / (2 * x ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ 2))) atTop (𝓝 (Gamma s)) := by
      rw [hG]
      refine tendsto_integral_filter_of_dominated_convergence (fun r : ℝ => ‖(r : ℂ) ^ (s - 1) * cexp (-r)‖) (Eventually.of_forall fun x =>
        hi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun x => Eventually.of_forall fun r => ?_) hi.norm
        (Eventually.of_forall fun r => ?_)
      · rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [norm_exp, show -(((1 / (2 * x ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ 2) = ((-(1 / (2 * x ^ 2) * r ^ 2) : ℝ) : ℂ) by push_cast; ring, ofReal_re, Real.exp_le_one_iff]
        have : 0 ≤ 1 / (2 * x ^ 2) * r ^ 2 := by positivity
        linarith
      · have t1 : Tendsto (fun x : ℝ => 1 / (2 * x ^ 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos)
        have t2 := (continuous_ofReal.tendsto' (0 : ℝ) 0 ofReal_zero).comp t1
        have hc : Continuous fun w : ℂ => (r : ℂ) ^ (s - 1) * cexp (-r) * cexp (-(w * (r : ℂ) ^ 2)) := by fun_prop
        have := (hc.tendsto 0).comp t2
        simpa [Function.comp_def] using this
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [pcfJc_eq hs, rpow_mul_pcfJ hx]
  have key : ∀ n : ℕ, ∀ s : ℂ, (∀ j : ℕ, s ≠ -j) → -(n : ℝ) < s.re → Tendsto (fun x : ℝ => (x : ℂ) ^ s * pcfJc s x) atTop (𝓝 (Gamma s)) := by
    intro n
    induction n with
    | zero => intro s _ h; exact base (by simpa using h)
    | succ n ih =>
      intro s hs h
      push_cast at h
      have hs0 : s ≠ 0 := by simpa using hs 0
      have hs1 : s + 1 ≠ 0 := fun h => hs 1 (by push_cast; linear_combination h)
      have t1 := ih (s + 1) (fun j h => hs (j + 1) (by push_cast; linear_combination h)) (by rw [add_re, one_re]; linarith)
      have t2 := ih (s + 2) (fun j h => hs (j + 2) (by push_cast; linear_combination h)) (by simp; linarith)
      have t3 : Tendsto (fun x : ℝ => ((x : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
        have h1 := (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop
        refine ((continuous_ofReal.tendsto' (0 : ℝ) 0 ofReal_zero).comp h1).congr fun x => ?_
        simp
      have t := ((t3.mul t2).add t1).const_mul s⁻¹
      rw [zero_mul, zero_add, Complex.Gamma_add_one s hs0, inv_mul_cancel_left₀ hs0] at t
      refine t.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      rw [pcfJc_rec hs0 hs1, cpow_add _ _ hx0, cpow_add _ _ hx0, cpow_one, cpow_two]; field_simp; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (-s.re)
  exact key n s hs (by linarith)

/-! ### 12.5.8 for `z = x > 0` -/

/-- `e^{−q} = (2π)⁻¹∫q^{−(c+iτ)}Γ(c + iτ)dτ`, `c, q > 0`. -/
theorem exp_neg_eq_mellin {c q : ℝ} (hc : 0 < c) (hq : 0 < q) : cexp (-q) = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, (q : ℂ) ^ (-((c : ℂ) + t * I)) * Gamma (c + t * I) := by
  have hmel : ∀ s : ℂ, 0 < s.re → mellin (fun x : ℝ => cexp (-x)) s = Gamma s := fun s hs => by
    rw [Complex.Gamma_eq_integral hs, GammaIntegral, mellin]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]; push_cast; ring
  have hre (t : ℝ) : 0 < ((c : ℂ) + t * I).re := by simpa using hc
  have hconv : MellinConvergent (fun x : ℝ => cexp (-x)) c := by
    have := integrableOn_cpow_sub_one_mul_cexp_neg (a := (c : ℂ)) (by simpa using hc) (z := 1) (by simp)
    simpa only [MellinConvergent, one_mul, smul_eq_mul] using this
  have hv : VerticalIntegrable (mellin fun x : ℝ => cexp (-x)) c := by
    have hπ := Real.pi_pos
    have hcp : 0 < (c : ℂ).re := by simpa using hc
    obtain ⟨C, _, h⟩ := exists_bound_Gamma_line hcp (ε := π / 4) (by positivity)
    refine (((integrable_exp_neg_mul_abs (c := π / 2 - π / 4) (by linarith)).const_mul C).mono' (continuous_Gamma_line hcp).aestronglyMeasurable (Eventually.of_forall h)).congr
      (Eventually.of_forall fun t => (hmel _ (hre t)).symm)
  have h := dlmf_1_14_35 hconv hv hq (by fun_prop)
  rw [h]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only; rw [hmel _ (hre t)])

theorem pcfMB_base {s : ℂ} {c : ℝ} (hc : 0 < c) (hcs : 2 * c < s.re) {v : ℝ} (hv : 0 < v) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * cexp (-r) * cexp (-((v : ℂ) * (r : ℂ) ^ 2)) = (2 * π : ℂ)⁻¹ * mbPcfL s c v := by
  have hcp : 0 < (c : ℂ).re := by simpa using hc
  have hs2 := mbPcf_re hcs
  have hπ := Real.pi_pos
  set F : ℝ → ℝ → ℂ := fun r t => (r : ℂ) ^ (s - 1) * cexp (-r) * (((v * r ^ 2 : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) * Gamma (c + t * I)) with hF
  have hGi : Integrable fun t : ℝ => Gamma ((c : ℂ) + t * I) := by
    obtain ⟨C, _, h⟩ := exists_bound_Gamma_line hcp (ε := π / 4) (by positivity)
    exact ((integrable_exp_neg_mul_abs (c := π / 2 - π / 4) (by linarith)).const_mul C).mono' (continuous_Gamma_line hcp).aestronglyMeasurable (Eventually.of_forall h)
  have hri : Integrable (fun r : ℝ => v ^ (-c) * (r ^ (s.re - 2 * c - 1) * Real.exp (-1 * r ^ (1 : ℝ)))) (volume.restrict (Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos one_pos).const_mul _
  have hmeas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) * cexp (-p.1) * ((v * p.1 ^ 2 : ℝ) : ℂ) ^ (-((c : ℂ) + p.2 * I)) := by fun_prop
    have h2 : Continuous fun p : ℝ × ℝ => Gamma ((c : ℂ) + p.2 * I) := (continuous_Gamma_line hcp).comp continuous_snd
    refine (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).congr (Eventually.of_forall fun p => ?_)
    simp only [hF, Function.uncurry, Pi.mul_apply]; ring
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (hri.mul_prod hGi.norm).mono' hmeas ?_
    have h0 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 < r := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0] with p hp
    simp only [hF, Function.uncurry]
    have e1 : (p.1 ^ 2 : ℝ) ^ (-c) = p.1 ^ (-(2 * c)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
    rw [norm_mul, norm_mul, norm_mul, norm_cpow_ofReal_pos hp, norm_exp, sub_re, one_re, neg_re, ofReal_re, norm_ofReal_cpow_neg_line (by positivity), Real.mul_rpow hv.le (by positivity), e1,
      Real.rpow_one, show s.re - 2 * c - 1 = s.re - 1 + -(2 * c) by ring, Real.rpow_add hp, neg_one_mul]
    refine le_of_eq (by ring)
  have hswap := integral_integral_swap hint
  have hL : ∫ r in Ioi (0 : ℝ), ∫ t : ℝ, F r t = 2 * π * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * cexp (-r) * cexp (-((v : ℂ) * (r : ℂ) ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have h := exp_neg_eq_mellin hc (show 0 < v * r ^ 2 by positivity)
    have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have e : ∀ X J : ℂ, (2 * π : ℂ) * (X * ((2 * π : ℂ)⁻¹ * J)) = X * J := fun X J => by rw [mul_left_comm, mul_inv_cancel_left₀ h2π]
    simp only [hF]
    rw [integral_const_mul, show -((v : ℂ) * (r : ℂ) ^ 2) = -((v * r ^ 2 : ℝ) : ℂ) by push_cast; ring, h, e]
  have hR : ∫ t : ℝ, ∫ r in Ioi (0 : ℝ), F r t = mbPcfL s c v := by
    rw [mbPcfL]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hsr : 0 < (s - 2 * ((c : ℂ) + t * I)).re := by rw [mbPcf_line_arg, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; exact hs2
    have e1 : ∀ r ∈ Ioi (0 : ℝ), F r t = (v : ℂ) ^ (-((c : ℂ) + t * I)) * Gamma (c + t * I) * ((Real.exp (-r) : ℝ) * (r : ℂ) ^ (s - 2 * ((c : ℂ) + t * I) - 1)) := fun r hr => by
      have hr0 : (0 : ℝ) < r := hr
      have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
      have e2 : ((v * r ^ 2 : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) = (v : ℂ) ^ (-((c : ℂ) + t * I)) * (r : ℂ) ^ (-(2 * ((c : ℂ) + t * I))) := by
        rw [show ((v * r ^ 2 : ℝ) : ℂ) = (v : ℂ) * ((r : ℂ) * (r : ℂ)) by push_cast; ring, ofReal_mul_cpow hv.le, ofReal_mul_cpow hr0.le, ← cpow_add _ _ hrc]
        congr 2; ring
      simp only [hF]
      rw [e2, show s - 2 * ((c : ℂ) + t * I) - 1 = s - 1 + -(2 * ((c : ℂ) + t * I)) by ring, cpow_add _ _ hrc]; push_cast; ring
    simp only
    rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul, mbPcf, Complex.Gamma_eq_integral hsr, GammaIntegral]
    push_cast; ring
  rw [hL, hR] at hswap
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← hswap, ← mul_assoc, inv_mul_cancel₀ h2π, one_mul]

theorem contour_ne_pole {c : ℝ} {M : ℕ} (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M) (m : ℕ) : c ≠ -m := fun h => by
  rw [h] at hcM hM
  have h3 : m < M := by have : (m : ℝ) < M := by linarith
                        exact_mod_cast this
  rcases hM with h0 | h1
  · omega
  · have : (M : ℝ) < m + 1 := by linarith
    have h4 : M < m + 1 := by exact_mod_cast this
    omega

/-- `x^sJ_s(x) = (2π)⁻¹∫Γ(t)Γ(s − 2t)(2x²)^tdτ + residues`, `x > 0`. -/
theorem pcfMB_real (M : ℕ) : ∀ (s : ℂ) (c : ℝ), (∀ j : ℕ, s ≠ -j) → 2 * c < s.re → -(M : ℝ) < c → (M = 0 ∨ c < 1 - M) → ∀ x : ℝ, 0 < x →
    (x : ℂ) ^ s * pcfJc s x = (2 * π : ℂ)⁻¹ * mbPcfL s c (1 / (2 * x ^ 2)) + mbPcfR s M ((1 / (2 * x ^ 2) : ℝ) : ℂ) := by
  induction M with
  | zero =>
    intro s c _ hcs hc _ x hx
    have hc0 : 0 < c := by simpa using hc
    have hs : 0 < s.re := by linarith
    rw [mbPcfR, Finset.sum_range_zero, add_zero, pcfJc_eq hs, rpow_mul_pcfJ hx, pcfMB_base hc0 hcs (by positivity)]
  | succ M ih =>
    intro s c hs hcs hc hc' x hx
    have hne := contour_ne_pole hc hc'
    push_cast at hc
    have hcM : c < -(M : ℝ) := by
      rcases hc' with h | h
      · exact absurd h (Nat.succ_ne_zero M)
      · push_cast at h; linarith
    have hc0 : c < 0 := hcM.trans_le (by simp)
    have hs0 : s ≠ 0 := by simpa using hs 0
    have hs1 : s + 1 ≠ 0 := fun h => hs 1 (by push_cast; linear_combination h)
    have ih' := ih (s + 2) (c + 1) (fun j h => hs (j + 2) (by push_cast; linear_combination h)) (by simp; linarith) (by linarith) (Or.inr (by linarith))
    set G : ℝ → ℂ := fun x => (x : ℂ) ^ s * pcfJc s x - ((2 * π : ℂ)⁻¹ * mbPcfL s c (1 / (2 * x ^ 2)) + mbPcfR s (M + 1) ((1 / (2 * x ^ 2) : ℝ) : ℂ)) with hG
    have hv : ∀ y : ℝ, 0 < y → HasDerivAt (fun x : ℝ => 1 / (2 * x ^ 2)) (-(y ^ 3)⁻¹) y := fun y hy => by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * y) y := ((hasDerivAt_pow 2 y).const_mul 2).congr_deriv (by push_cast; ring)
      have h2 := h1.inv (by positivity : 2 * y ^ 2 ≠ 0)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => one_div _)).congr_deriv ?_
      field_simp; ring
    have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt G 0 y := fun y hy => by
      have hy0 : (0 : ℝ) < y := hy
      have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
      have hv0 : (0 : ℝ) < 1 / (2 * y ^ 2) := by positivity
      have d1 := (hasDerivAt_mbPcfL hne hcs hv0).scomp y (hv y hy0)
      have d2 := (hasDerivAt_mbPcfR s M (1 / (2 * y ^ 2))).scomp y (hv y hy0)
      refine ((hasDerivAt_rpow_mul_pcfJc hs0 hs1 hy0).sub ((d1.const_mul (2 * π : ℂ)⁻¹).add d2)).congr_deriv ?_
      rw [ih' y hy0, Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hconst : ∀ y ∈ Ioi (0 : ℝ), G y = G x := fun y hy =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv) hy hx
    have tv : Tendsto (fun x : ℝ => 1 / (2 * x ^ 2)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos), ?_⟩
      filter_upwards [eventually_gt_atTop 0] with y hy
      exact show (0 : ℝ) < 1 / (2 * y ^ 2) by positivity
    have t1 := tendsto_rpow_mul_pcfJc hs
    have t2 := (tendsto_mbPcfL_zero (s := s) hc0).comp tv
    have t3 : Tendsto (fun x : ℝ => mbPcfR s (M + 1) ((1 / (2 * x ^ 2) : ℝ) : ℂ)) atTop (𝓝 (Gamma s)) := by
      have h := (hasDerivAt_mbPcfR s M 0).continuousAt.tendsto
      have h0 : mbPcfR s (M + 1) ((0 : ℝ) : ℂ) = Gamma s := by rw [mbPcfR, Finset.sum_range_succ']; simp
      rw [h0] at h
      exact (h.mono_left nhdsWithin_le_nhds).comp tv
    have t : Tendsto G atTop (𝓝 0) := by
      have h := t1.sub ((t2.const_mul (2 * π : ℂ)⁻¹).add t3)
      rw [mul_zero, zero_add, sub_self] at h
      exact h
    have h0 : G x = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with y hy using (hconst y hy).symm)) t
    exact sub_eq_zero.1 h0

/-! ### The sector `|ph z| < ¾π` -/

theorem norm_mbPcf_exp_le {s : ℂ} {c η C : ℝ} (hb : ∀ t : ℝ, ‖mbPcf s (c + t * I)‖ ≤ C * Real.exp (-((3 * π / 2 - η) * |t|))) (hC : 0 ≤ C) {X Y : ℝ} {w : ℂ} (hre : |w.re| ≤ X)
    (him : |w.im| ≤ Y) (τ : ℝ) : ‖mbPcf s (c + τ * I) * cexp ((c + τ * I) * w)‖ ≤ C * Real.exp (|c| * X) * Real.exp (-((3 * π / 2 - η - Y) * |τ|)) := by
  rw [norm_mul, norm_exp]
  have e : (((c : ℂ) + τ * I) * w).re = c * w.re - τ * w.im := by simp
  have h1 : c * w.re ≤ |c| * X := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre (abs_nonneg c))
  have h2 : -(τ * w.im) ≤ Y * |τ| := (neg_le_abs _).trans (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right him (abs_nonneg _))
  calc _ ≤ C * Real.exp (-((3 * π / 2 - η) * |τ|)) * Real.exp (|c| * X + Y * |τ|) := mul_le_mul (hb τ) (Real.exp_le_exp.2 (by rw [e]; linarith)) (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (|c| * X) * (Real.exp (-((3 * π / 2 - η) * |τ|)) * Real.exp (Y * |τ|)) := by rw [Real.exp_add]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- `Γ(t)Γ(s − 2t)e^{tw}` is integrable on `ℜt = c` for `|ℑw| < 3π/2`. -/
theorem integrable_mbPcf_exp {s : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcs : 2 * c < s.re) {w : ℂ} (hw : |w.im| < 3 * π / 2) :
    Integrable fun τ : ℝ => mbPcf s (c + τ * I) * cexp ((c + τ * I) * w) := by
  set η := (3 * π / 2 - |w.im|) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨C, hC, hb⟩ := exists_bound_mbPcf hc hcs hη0
  refine ((integrable_exp_neg_mul_abs (c := 3 * π / 2 - η - |w.im|) (by rw [hη]; linarith)).const_mul (C * Real.exp (|c| * |w.re|))).mono'
    ((continuous_mbPcf_line hc hcs).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun τ => norm_mbPcf_exp_le hb hC le_rfl le_rfl τ)

theorem differentiableOn_mbPcf_line {s : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcs : 2 * c < s.re) :
    DifferentiableOn ℂ (fun w => ∫ τ : ℝ, mbPcf s (c + τ * I) * cexp ((c + τ * I) * w)) {w | |w.im| < 3 * π / 2} := by
  have h := differentiableOn_param_integral (S := univ) MeasurableSet.univ (F := fun w (τ : ℝ) => mbPcf s (c + τ * I) * cexp ((c + τ * I) * w))
    (U := {w | |w.im| < 3 * π / 2}) (isOpen_lt continuous_im.abs continuous_const)
    (fun w => ((continuous_mbPcf_line hc hcs).mul (by fun_prop)).aestronglyMeasurable) (fun τ _ => by fun_prop) (fun w₀ hw₀ => by
      have hw₀' : |w₀.im| < 3 * π / 2 := hw₀
      set η := (3 * π / 2 - |w₀.im|) / 3 with hη
      have hη0 : 0 < η := by rw [hη]; linarith
      obtain ⟨C, hC, hb⟩ := exists_bound_mbPcf hc hcs hη0
      refine ⟨η, hη0, _, ((integrable_exp_neg_mul_abs (c := 3 * π / 2 - η - (|w₀.im| + η)) (by linarith)).const_mul
        (C * Real.exp (|c| * (|w₀.re| + η)))).integrableOn, fun w hw τ _ => norm_mbPcf_exp_le hb hC ?_ ?_ τ⟩
      · have := (abs_re_le_norm _).trans hw
        rw [sub_re] at this
        linarith [abs_sub_abs_le_abs_sub w.re w₀.re]
      · have := (abs_im_le_norm _).trans hw
        rw [sub_im] at this
        linarith [abs_sub_abs_le_abs_sub w.im w₀.im])
  simpa only [Measure.restrict_univ] using h

/-- The contour integral of `(2πi)⁻¹Γ(t)Γ(s − 2t)2^tz^{2t}`, `z = e^w`, with residues for the circles, is `z^sΓ(s)e^{¼z²}U(s − ½, z)`, `|ph z| < ¾π`. -/
theorem pcfMB_log {s : ℂ} (hs : ∀ j : ℕ, s ≠ -j) {c : ℝ} {M : ℕ} (hcs : 2 * c < s.re) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M) {w : ℂ} (hw : |w.im| < 3 * π / 4) :
    cexp (s * w) * pcfJc s (cexp w) = (2 * π : ℂ)⁻¹ * (∫ τ : ℝ, mbPcf s (c + τ * I) * cexp ((c + τ * I) * (2 * w + Real.log 2))) + mbPcfR s M (cexp (-(2 * w + Real.log 2))) := by
  have hne := contour_ne_pole hcM hM
  set U : Set ℂ := {w | |w.im| < 3 * π / 4} with hU
  have hUo : IsOpen U := isOpen_lt continuous_im.abs continuous_const
  have hUc : IsPreconnected U := by
    have : U = {w : ℂ | -(3 * π / 4) < w.im} ∩ {w | w.im < 3 * π / 4} := by
      ext w; simp only [hU, mem_ofPred_eq, mem_inter_iff, abs_lt]
    rw [this]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hdJ : Differentiable ℂ (pcfJc s) := fun z =>
    ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => cexp (1 / 4 * z ^ 2)) z).mul (isPCFOn_pcfU (s - 1 / 2) z (mem_univ z)).1.differentiableAt).const_mul _
  have hL : DifferentiableOn ℂ (fun w => cexp (s * w) * pcfJc s (cexp w)) U :=
    ((by fun_prop : Differentiable ℂ fun w : ℂ => cexp (s * w)).mul (hdJ.comp Complex.differentiable_exp)).differentiableOn
  have hR : DifferentiableOn ℂ (fun w => (2 * π : ℂ)⁻¹ * (∫ τ : ℝ, mbPcf s (c + τ * I) * cexp ((c + τ * I) * (2 * w + Real.log 2))) + mbPcfR s M (cexp (-(2 * w + Real.log 2)))) U := by
    refine (((differentiableOn_mbPcf_line hne hcs).comp (f := fun w : ℂ => 2 * w + Real.log 2) (by fun_prop) fun w hw => ?_).const_mul _).add ?_
    · have hw' : |w.im| < 3 * π / 4 := hw
      show |(2 * w + Real.log 2).im| < 3 * π / 2
      rw [add_im, ofReal_im, add_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, abs_mul, abs_of_pos two_pos]; linarith
    · unfold mbPcfR; fun_prop
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hUo) (hR.analyticOnNhd hUo) hUc (z₀ := 1) (by simp [hU]; positivity)
    (frequently_real_near_one fun y _ => ?_) hw
  have hx := Real.exp_pos y
  have hxc : ((Real.exp y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := pcfMB_real M s c hs hcs hcM hM (Real.exp y) hx
  have e1 : ((Real.exp y : ℝ) : ℂ) ^ s = cexp (s * y) := by rw [cpow_def_of_ne_zero hxc, ← ofReal_log hx.le, Real.log_exp, mul_comm]
  have hv0 : (0 : ℝ) < 1 / (2 * Real.exp y ^ 2) := by positivity
  have hlog : Real.log (1 / (2 * Real.exp y ^ 2)) = -(2 * y + Real.log 2) := by
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (by positivity), Real.log_pow, Real.log_exp]; push_cast; ring
  have e2 : ((1 / (2 * Real.exp y ^ 2) : ℝ) : ℂ) = cexp (-(2 * (y : ℂ) + Real.log 2)) := by
    rw [← Real.exp_log hv0, hlog]; push_cast; rfl
  have e3 : ∀ t : ℂ, ((1 / (2 * Real.exp y ^ 2) : ℝ) : ℂ) ^ (-t) = cexp (t * (2 * (y : ℂ) + Real.log 2)) := fun t => by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hv0.ne'), ← ofReal_log hv0.le, hlog]; congr 1; push_cast; ring
  rw [e1, mbPcfL] at h
  simp only [e3] at h
  rw [e2, ofReal_exp] at h
  exact h

/-! ### The contour -/

/-- A circle around the pole `−n` of `Γ(t)`, containing no pole of `Γ(s − 2t)`. -/
theorem circleIntegral_mbPcf {s : ℂ} {h : ℂ → ℂ} (hh : Differentiable ℂ h) (n : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (h1 : ∀ m : ℕ, r < ‖(s + m) / 2 + n‖) :
    ∮ t in C(-(n : ℂ), r), mbPcf s t * h t = 2 * π * I * ((-1) ^ n / n ! * Gamma (s + 2 * n) * h (-(n : ℂ))) := by
  set A : ℂ → ℂ := fun t => GammaNum n t * Gamma (s - 2 * t) * h t with hA
  have hball : Metric.closedBall (-(n : ℂ)) r ⊆ Metric.ball (-(n : ℂ)) 1 := Metric.closedBall_subset_ball hr1
  have hAd : DifferentiableOn ℂ A (Metric.closedBall (-(n : ℂ)) r) := by
    refine (((differentiableOn_GammaNum n).mono hball).mul fun t ht => ?_).mul hh.differentiableOn
    rw [mem_closedBall_iff_norm, sub_neg_eq_add] at ht
    have p1 : ∀ m : ℕ, s - 2 * t ≠ -m := fun m h => by
      have e : t + n = (s + m) / 2 + n := by linear_combination -h / 2
      rw [e] at ht; exact absurd ht (not_le.2 (h1 m))
    exact ((Complex.differentiableAt_Gamma _ p1).comp t (f := fun t : ℂ => s - 2 * t) (by fun_prop)).differentiableWithinAt
  have hC := hAd.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
  have hcongr : ∮ t in C(-(n : ℂ), r), mbPcf s t * h t = ∮ t in C(-(n : ℂ), r), (t - -(n : ℂ))⁻¹ • A t := by
    refine circleIntegral.integral_congr hr.le fun t ht => ?_
    have htn : ‖t + n‖ = r := by rwa [mem_sphere_iff_norm, sub_neg_eq_add] at ht
    have ht0 : t ≠ -(n : ℂ) := fun h => by
      rw [h, neg_add_cancel, norm_zero] at htn; exact hr.ne htn
    have hG : Gamma t = GammaNum n t / (t + n) := Gamma_eq_GammaNum_div fun j _ hj => by
      have hj' : t = -(j : ℂ) := by linear_combination hj
      by_cases h : j = n
      · subst h; exact ht0 hj'
      · have h3 := one_le_norm_natCast_sub h
        rw [hj', show -(j : ℂ) + n = (n : ℂ) - j by ring] at htn
        linarith
    simp only [hA, mbPcf, smul_eq_mul]
    rw [hG, sub_neg_eq_add, div_eq_mul_inv]; ring
  rw [hcongr, hC, smul_eq_mul]
  simp only [hA]
  rw [GammaNum_neg_nat, show s - 2 * -(n : ℂ) = s + 2 * n by ring]

/-- Contours as in `dlmf_12_5_8` exist for every `s ≠ 0, −1, −2, …`. -/
theorem exists_pcf_contour {s : ℂ} (hs : ∀ j : ℕ, s ≠ -j) : ∃ (c : ℝ) (M : ℕ) (r : ℝ), 2 * c < s.re ∧ -(M : ℝ) < c ∧ (M = 0 ∨ c < 1 - M) ∧ 0 < r ∧ r < 1 ∧
    ∀ n m : ℕ, r < ‖(s + m) / 2 + n‖ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 - s.re)
  -- the distance from the poles
  obtain ⟨N, hN⟩ := exists_nat_gt (‖s‖ + 2)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image (Finset.range (N + 1)) (fun k : ℕ => ‖s + k‖) ⟨0, by simp⟩
  have hpos : 0 < ‖s + k₀‖ := norm_pos_iff.2 fun h => hs k₀ (by linear_combination h)
  set d := min ‖s + k₀‖ 1 with hd
  have hd0 : 0 < d := lt_min hpos one_pos
  have hall : ∀ k : ℕ, d ≤ ‖s + k‖ := fun k => by
    by_cases h : k < N + 1
    · exact (min_le_left _ _).trans (hk₀ k (Finset.mem_range.2 h))
    · push Not at h
      have h1 : (N : ℝ) + 1 ≤ k := by exact_mod_cast h
      have h2 := norm_sub_norm_le (k : ℂ) (-s)
      rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm (k : ℂ)] at h2
      exact (min_le_right _ _).trans (by linarith)
  have hMr : (0 : ℝ) ≤ M := M.cast_nonneg
  refine ⟨-(M : ℝ) + 1 / 2, M, d / 4, by linarith, by linarith, Or.inr (by linarith), by positivity, by linarith [min_le_right ‖s + k₀‖ 1], fun n m => ?_⟩
  have h1 := hall (m + 2 * n)
  have e : (s + m) / 2 + n = (s + ((m + 2 * n : ℕ) : ℂ)) / ((2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_div, norm_real, Real.norm_of_nonneg two_pos.le]; linarith

theorem two_cpow_mul_cpow_eq {z : ℂ} (hz : z ≠ 0) (t : ℂ) : (2 : ℂ) ^ t * z ^ (2 * t) = cexp (t * (2 * log z + Real.log 2)) := by
  rw [cpow_def_of_ne_zero two_ne_zero, cpow_def_of_ne_zero hz, ← Complex.exp_add, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, ofReal_log two_pos.le]
  congr 1; push_cast; ring

/-- The contour integral `∫Γ(t)Γ(s − 2t)2^tz^{2t}h(t)dt`: the line `ℜt = c` and the circles. -/
noncomputable def pcfContour (s z : ℂ) (h : ℂ → ℂ) (c : ℝ) (M : ℕ) (r : ℝ) : ℂ :=
  I * (∫ τ : ℝ, Gamma (c + τ * I) * Gamma (s - 2 * (c + τ * I)) * 2 ^ ((c : ℂ) + τ * I) * z ^ (2 * ((c : ℂ) + τ * I)) * h (c + τ * I)) +
    ∑ n ∈ Finset.range M, ∮ t in C(-(n : ℂ), r), Gamma t * Gamma (s - 2 * t) * 2 ^ t * z ^ (2 * t) * h t

/-- **DLMF 12.5.8**: `U(a, z) = (e^{−¼z²}z^{−a−½}/(2πiΓ(½ + a)))∫Γ(t)Γ(½ + a − 2t)2^tz^{2t}dt`, `a ≠ −½, −3/2, …`, `|ph z| < ¾π`; the contour separates the poles of
`Γ(t)` from those of `Γ(½ + a − 2t)`. -/
theorem dlmf_12_5_8 {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 + a ≠ -n) {c : ℝ} {M : ℕ} {r : ℝ} (hcs : 2 * c < 1 / 2 + a.re) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M)
    (hr : 0 < r) (hr1 : r < 1) (h1 : ∀ n < M, ∀ m : ℕ, r < ‖(1 / 2 + a + m) / 2 + n‖) {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 3 / 4 * π) :
    pcfU a z = cexp (-(1 / 4 * z ^ 2)) * z ^ (-a - 1 / 2) / (2 * π * I * Gamma (1 / 2 + a)) * pcfContour (1 / 2 + a) z (fun _ => 1) c M r := by
  have hcs' : 2 * c < (1 / 2 + a).re := by rw [add_re]; norm_num; linarith
  have h := pcfMB_log ha hcs' hcM hM (w := log z) (by rw [log_im]; linarith)
  rw [Complex.exp_log hz0] at h
  have hG := Complex.Gamma_ne_zero ha
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hE := exp_quarter_mul z
  have hsum : ∑ n ∈ Finset.range M, (∮ t in C(-(n : ℂ), r), Gamma t * Gamma (1 / 2 + a - 2 * t) * 2 ^ t * z ^ (2 * t) * 1) =
      2 * π * I * mbPcfR (1 / 2 + a) M (cexp (-(2 * log z + Real.log 2))) := by
    rw [mbPcfR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h2 := circleIntegral_mbPcf (h := fun t => cexp (t * (2 * log z + Real.log 2))) (by fun_prop) n hr hr1 (h1 n (Finset.mem_range.1 hn))
    rw [← Complex.exp_natCast_mul, show (n : ℂ) * -(2 * log z + Real.log 2) = -(n : ℂ) * (2 * log z + Real.log 2) by ring, ← h2]
    refine circleIntegral.integral_congr hr.le fun t _ => ?_
    simp only [mbPcf]; rw [mul_one, mul_assoc _ ((2 : ℂ) ^ t), two_cpow_mul_cpow_eq hz0]
  have hline : (∫ τ : ℝ, Gamma (c + τ * I) * Gamma (1 / 2 + a - 2 * (c + τ * I)) * 2 ^ ((c : ℂ) + τ * I) * z ^ (2 * ((c : ℂ) + τ * I)) * 1) =
      ∫ τ : ℝ, mbPcf (1 / 2 + a) (c + τ * I) * cexp ((c + τ * I) * (2 * log z + Real.log 2)) :=
    integral_congr_ae (Eventually.of_forall fun τ => by simp only [mbPcf]; rw [mul_one, mul_assoc _ ((2 : ℂ) ^ ((c : ℂ) + τ * I)), two_cpow_mul_cpow_eq hz0])
  have hzp : z ^ (-a - 1 / 2) * cexp ((1 / 2 + a) * log z) = 1 := by rw [cpow_def_of_ne_zero hz0, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  rw [pcfContour, hsum, hline]
  have h3 : I * (∫ τ : ℝ, mbPcf (1 / 2 + a) (c + τ * I) * cexp ((c + τ * I) * (2 * log z + Real.log 2))) + 2 * π * I * mbPcfR (1 / 2 + a) M (cexp (-(2 * log z + Real.log 2))) =
      2 * π * I * (cexp ((1 / 2 + a) * log z) * pcfJc (1 / 2 + a) z) := by
    have e (A R : ℂ) : I * A + 2 * π * I * R = 2 * π * I * ((2 * π : ℂ)⁻¹ * A + R) := by field_simp
    rw [h]; exact e _ _
  rw [h3, pcfJc, show 1 / 2 + a - 1 / 2 = a by ring]
  generalize cexp (-(1 / 4 * z ^ 2)) = E' at hE ⊢
  generalize cexp (1 / 4 * z ^ 2) = E at hE ⊢
  generalize Gamma (1 / 2 + a) = g at hG ⊢
  generalize z ^ (-a - 1 / 2) = p at hzp ⊢
  generalize cexp ((1 / 2 + a) * log z) = q at hzp ⊢
  field_simp; linear_combination (-pcfU a z * E * E') * hzp - pcfU a z * hE

/-- 12.5.8 for `ℜa > −½`, where the line `ℜt = c`, `0 < 2c < ½ + ℜa`, separates the poles. -/
theorem dlmf_12_5_8_line {a : ℂ} {c : ℝ} (hc : 0 < c) (hcs : 2 * c < 1 / 2 + a.re) {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 3 / 4 * π) :
    pcfU a z = cexp (-(1 / 4 * z ^ 2)) * z ^ (-a - 1 / 2) / (2 * π * I * Gamma (1 / 2 + a)) *
      (I * ∫ τ : ℝ, Gamma (c + τ * I) * Gamma (1 / 2 + a - 2 * (c + τ * I)) * 2 ^ ((c : ℂ) + τ * I) * z ^ (2 * ((c : ℂ) + τ * I))) := by
  have ha : ∀ n : ℕ, 1 / 2 + a ≠ -n := fun n h => by
    have h1 := congrArg re h
    rw [add_re, neg_re, natCast_re] at h1; norm_num at h1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h := dlmf_12_5_8 ha (M := 0) (r := 1 / 2) hcs (by simpa using hc) (Or.inl rfl) (by norm_num) (by norm_num) (fun n hn => absurd hn (Nat.not_lt_zero n)) hz0 hz
  simpa only [pcfContour, Finset.sum_range_zero, add_zero, mul_one] using h

/-- **DLMF 12.5.9**: `V(a, z) = √(2/π)(e^{¼z²}z^{a−½}/(2πiΓ(½ − a)))∫Γ(t)Γ(½ − a − 2t)2^tz^{2t}cos(πt)dt`, `a ≠ ½, 3/2, …`, `|ph z| < ¼π`; the contour separates the poles of
`Γ(t)` from those of `Γ(½ − a − 2t)`. -/
theorem dlmf_12_5_9 {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 - a ≠ -n) {c : ℝ} {M : ℕ} {r : ℝ} (hcs : 2 * c < 1 / 2 - a.re) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M)
    (hr : 0 < r) (hr1 : r < 1) (h1 : ∀ n < M, ∀ m : ℕ, r < ‖(1 / 2 - a + m) / 2 + n‖) {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 1 / 4 * π) :
    pcfV a z = √(2 / π) * (cexp (1 / 4 * z ^ 2) * z ^ (a - 1 / 2) / (2 * π * I * Gamma (1 / 2 - a))) *
      pcfContour (1 / 2 - a) z (fun t => Complex.cos (π * t)) c M r := by
  have hπ := Real.pi_pos
  have hcs' : 2 * c < (1 / 2 - a).re := by rw [sub_re]; norm_num; linarith
  have hne := contour_ne_pole hcM hM
  have hG := Complex.Gamma_ne_zero ha
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hE := exp_quarter_mul z
  have haz := abs_lt.1 hz
  -- `w = ln z ± ½πi`
  have hw (σ : ℝ) (hσ : |σ| = 1) : |(log z + σ * (π / 2 * I)).im| < 3 * π / 4 := by
    have e : (log z + σ * (π / 2 * I)).im = arg z + σ * (π / 2) := by
      rw [add_im, log_im, show (σ : ℂ) * (π / 2 * I) = ((σ * (π / 2) : ℝ) : ℂ) * I by push_cast; ring, mul_I_im, ofReal_re]
    rw [e]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity : 0 < π / 2)]; linarith
  have hexp1 : cexp (log z + ((1 : ℝ) : ℂ) * (π / 2 * I)) = 1 * I * z := by rw [Complex.exp_add, Complex.exp_log hz0, ofReal_one, one_mul, Complex.exp_pi_div_two_mul_I]; ring
  have hexp2 : cexp (log z + ((-1 : ℝ) : ℂ) * (π / 2 * I)) = -1 * I * z := by
    rw [Complex.exp_add, Complex.exp_log hz0, show ((-1 : ℝ) : ℂ) * (π / 2 * I) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]; ring
  have k1 := pcfMB_log ha hcs' hcM hM (hw 1 (by norm_num))
  have k2 := pcfMB_log ha hcs' hcM hM (hw (-1) (by norm_num))
  rw [hexp1] at k1
  rw [hexp2] at k2
  set L : ℂ := 2 * log z + Real.log 2 with hL
  set L₁ : ℂ := 2 * (log z + ((1 : ℝ) : ℂ) * (π / 2 * I)) + Real.log 2 with hL₁
  set L₂ : ℂ := 2 * (log z + ((-1 : ℝ) : ℂ) * (π / 2 * I)) + Real.log 2 with hL₂
  have hcos (t : ℂ) : cexp (t * L) * Complex.cos (π * t) = 1 / 2 * (cexp (t * L₁) + cexp (t * L₂)) := by
    rw [show t * L₁ = t * L + π * t * I by simp only [hL, hL₁]; push_cast; ring, show t * L₂ = t * L + -(π * t) * I by simp only [hL, hL₂]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.cos]; ring
  have him (σ : ℝ) (hσ : |σ| = 1) : |(2 * (log z + σ * (π / 2 * I)) + Real.log 2).im| < 3 * π / 2 := by
    rw [add_im, ofReal_im, add_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, abs_mul, abs_of_pos two_pos]
    have := hw σ hσ
    push_cast at this ⊢; linarith
  have hline : (∫ τ : ℝ, Gamma (c + τ * I) * Gamma (1 / 2 - a - 2 * (c + τ * I)) * 2 ^ ((c : ℂ) + τ * I) * z ^ (2 * ((c : ℂ) + τ * I)) * Complex.cos (π * (c + τ * I))) =
      1 / 2 * ((∫ τ : ℝ, mbPcf (1 / 2 - a) (c + τ * I) * cexp ((c + τ * I) * L₁)) + ∫ τ : ℝ, mbPcf (1 / 2 - a) (c + τ * I) * cexp ((c + τ * I) * L₂)) := by
    rw [← integral_add (integrable_mbPcf_exp hne hcs' (him 1 (by norm_num))) (integrable_mbPcf_exp hne hcs' (him (-1) (by norm_num))), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [mbPcf]
    rw [mul_assoc _ ((2 : ℂ) ^ ((c : ℂ) + τ * I)), two_cpow_mul_cpow_eq hz0, mul_assoc, hcos]; ring
  have hsum : ∑ n ∈ Finset.range M, (∮ t in C(-(n : ℂ), r), Gamma t * Gamma (1 / 2 - a - 2 * t) * 2 ^ t * z ^ (2 * t) * Complex.cos (π * t)) =
      2 * π * I * (1 / 2 * (mbPcfR (1 / 2 - a) M (cexp (-L₁)) + mbPcfR (1 / 2 - a) M (cexp (-L₂)))) := by
    rw [mbPcfR, mbPcfR, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h2 := circleIntegral_mbPcf (h := fun t => cexp (t * L) * Complex.cos (π * t)) (by fun_prop) n hr hr1 (h1 n (Finset.mem_range.1 hn))
    simp only [hcos (-(n : ℂ))] at h2
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, show (n : ℂ) * -L₁ = -(n : ℂ) * L₁ by ring, show (n : ℂ) * -L₂ = -(n : ℂ) * L₂ by ring]
    refine Eq.trans ?_ (h2.trans (by ring))
    refine circleIntegral.integral_congr hr.le fun t _ => ?_
    simp only [mbPcf]; rw [mul_assoc _ ((2 : ℂ) ^ t), two_cpow_mul_cpow_eq hz0, mul_assoc]
  have hzp : z ^ (a - 1 / 2) * cexp ((1 / 2 - a) * log z) = 1 := by rw [cpow_def_of_ne_zero hz0, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have p1 : cexp ((1 / 2 - a) * (log z + ((1 : ℝ) : ℂ) * (π / 2 * I))) = cexp ((1 / 2 - a) * log z) * cexp (-1 * (π * (a / 2 - 1 / 4) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have p2 : cexp ((1 / 2 - a) * (log z + ((-1 : ℝ) : ℂ) * (π / 2 * I))) = cexp ((1 / 2 - a) * log z) * cexp (- -1 * (π * (a / 2 - 1 / 4) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have q1 : cexp (1 / 4 * (1 * I * z) ^ 2) = cexp (-(1 / 4 * z ^ 2)) := by congr 1; linear_combination (1 / 4 * z ^ 2) * I_sq
  have q2 : cexp (1 / 4 * (-1 * I * z) ^ 2) = cexp (-(1 / 4 * z ^ 2)) := by congr 1; linear_combination (1 / 4 * z ^ 2) * I_sq
  rw [pcfJc, p1, q1, show 1 / 2 - a - 1 / 2 = -a by ring] at k1
  rw [pcfJc, p2, q2, show 1 / 2 - a - 1 / 2 = -a by ring] at k2
  have v1 := dlmf_12_2_20 a z (σ := 1) (Or.inl rfl)
  have v2 := dlmf_12_2_20 a z (σ := -1) (Or.inr rfl)
  have h3 : pcfContour (1 / 2 - a) z (fun t => Complex.cos (π * t)) c M r = 2 * π * I * (1 / 2 * (cexp ((1 / 2 - a) * log z) * cexp (-1 * (π * (a / 2 - 1 / 4) * I)) *
      (Gamma (1 / 2 - a) * (cexp (-(1 / 4 * z ^ 2)) * pcfU (-a) (1 * I * z))) + cexp ((1 / 2 - a) * log z) * cexp (- -1 * (π * (a / 2 - 1 / 4) * I)) *
      (Gamma (1 / 2 - a) * (cexp (-(1 / 4 * z ^ 2)) * pcfU (-a) (-1 * I * z))))) := by
    have e (A B R₁ R₂ : ℂ) : I * (1 / 2 * (A + B)) + 2 * π * I * (1 / 2 * (R₁ + R₂)) = 2 * π * I * (1 / 2 * (((2 * π : ℂ)⁻¹ * A + R₁) + ((2 * π : ℂ)⁻¹ * B + R₂))) := by
      field_simp; ring
    rw [pcfContour, hsum, hline, k1, k2]; exact e _ _ _ _
  rw [h3]
  generalize cexp (-1 * (π * (a / 2 - 1 / 4) * I)) = A at *
  generalize cexp (- -1 * (π * (a / 2 - 1 / 4) * I)) = B at *
  generalize pcfU (-a) (1 * I * z) = X at *
  generalize pcfU (-a) (-1 * I * z) = Y at *
  generalize cexp (-(1 / 4 * z ^ 2)) = E' at *
  generalize cexp (1 / 4 * z ^ 2) = E at *
  generalize Gamma (1 / 2 - a) = g at *
  generalize z ^ (a - 1 / 2) = p at *
  generalize cexp ((1 / 2 - a) * log z) = q at *
  generalize ((√(2 / π) : ℝ) : ℂ) = ρ at *
  have v3 : 2 * pcfV a z = ρ * A * X + ρ * B * Y := by linear_combination v1 + v2
  have hg : g / g = 1 := div_self hG
  field_simp
  linear_combination v3 - (ρ * A * X + ρ * B * Y) * (hE + E * E' * hzp)

end Azurite.DLMF
