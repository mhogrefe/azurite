/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section21Lower
public import Azurite.Texts.DLMF.Chapter2.Section11Terminant
public import Azurite.Texts.DLMF.Chapter5.Section9

@[expose] public section

/-!
# DLMF §8.22: Mathematical applications

* **8.22.1** (`terminantF`, `dlmf_8_22_1`): `F_p(z) = (Γ(p)/(2π)) z^{1−p} E_p(z) = (Γ(p)/(2π)) Γ(1 − p, z)`,
  principal values, every `p`; on the principal sheet it is the terminant of §2.11(iii)
  (`terminantF_eq_terminant`).
* **8.22.2** (`incZeta`): `ζ_x(s) = (1/Γ(s)) ∫_0^x t^{s−1}/(eᵗ − 1) dt`, `ℜs > 1`;
  `ζ_x(s) → ζ(s)` as `x → ∞` (`tendsto_incZeta`).
* **8.22.3** (`dlmf_8_22_3`): `ζ_x(s) = ∑_{k≥1} k^{−s} P(s, kx)`, `ℜs > 1`, `x > 0`, by
  `1/(eᵗ − 1) = ∑_{k≥1} e^{−kt}` and termwise integration.

The connection of `Γ(a, z)` on `ph z = π/2` with `ζ` on the critical line, and the Debye functions,
are references only.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-! ### 8.22.1 -/

/-- **DLMF 8.22.1**: the terminant function `F_p(z) = (Γ(p)/(2π)) z^{1−p} E_p(z)`. -/
noncomputable def terminantF (p z : ℂ) : ℂ := Gamma p / (2 * π) * z ^ (1 - p) * genExpIntE p z

/-- **DLMF 8.22.1**: `F_p(z) = (Γ(p)/(2π)) z^{1−p} E_p(z) = (Γ(p)/(2π)) Γ(1 − p, z)`, `z ≠ 0`. -/
theorem dlmf_8_22_1 (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    terminantF p z = Gamma p / (2 * π) * z ^ (1 - p) * genExpIntE p z ∧
      terminantF p z = Gamma p / (2 * π) * incGammaUpper (1 - p) z := by
  refine ⟨rfl, ?_⟩
  have h : z ^ (1 - p) * z ^ (p - 1) = 1 := by
    rw [← cpow_add _ _ hz, show 1 - p + (p - 1) = 0 by ring, cpow_zero]
  rw [terminantF, genExpIntE]
  linear_combination (Gamma p / (2 * π) * incGammaUpper (1 - p) z) * h

/-- On the principal sheet `F_p` is the terminant `Γ(p)/(2π) ∫_z^∞ e^{−t}t^{−p} dt` of §2.11(iii). -/
theorem terminantF_eq_terminant (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    terminantF p z = terminant p (log z) := by
  rw [(dlmf_8_22_1 p (slitPlane_ne_zero hz)).2, terminant, ← incGammaUpperW_log (1 - p) hz,
    incGammaUpperW, sub_sub_cancel]

/-! ### 8.22.2, 8.22.3 -/

/-- **DLMF 8.22.2**: the incomplete Riemann zeta function
`ζ_x(s) = (1/Γ(s)) ∫_0^x t^{s−1}/(eᵗ − 1) dt`. -/
noncomputable def incZeta (x : ℝ) (s : ℂ) : ℂ :=
  1 / Gamma s * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (s - 1) / (cexp t - 1)

/-- The terms `t^{s−1} e^{−(k+1)t}`. -/
noncomputable def zetaTerm (s : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) * cexp (-(((k : ℂ) + 1) * t))

theorem norm_zetaTerm (s : ℂ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖zetaTerm s k t‖ = t ^ (s.re - 1) * Real.exp (-(((k : ℝ) + 1) * t)) := by
  rw [zetaTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

/-- `∑_{k≥0} e^{−(k+1)t} = 1/(eᵗ − 1)` for `t > 0`. -/
theorem hasSum_exp_neg_succ {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => cexp (-(((k : ℂ) + 1) * t))) (1 / (cexp t - 1)) := by
  set q : ℂ := cexp (-(t : ℂ)) with hq
  have hq1 : ‖q‖ < 1 := by
    rw [hq, Complex.norm_exp]; simpa using ht
  have he : cexp t * q = 1 := by rw [hq, ← Complex.exp_add]; simp
  have hden : cexp (t : ℂ) - 1 ≠ 0 := by
    intro h0
    have h1 : cexp (t : ℂ) = 1 := by linear_combination h0
    rw [h1, one_mul] at he
    rw [he, norm_one] at hq1
    exact lt_irrefl _ hq1
  have hq0 : (1 : ℂ) - q ≠ 0 := by
    intro h0
    have h1 : q = 1 := by linear_combination -h0
    rw [h1, norm_one] at hq1
    exact lt_irrefl _ hq1
  have h := (hasSum_geometric_of_norm_lt_one hq1).mul_left q
  have e1 : (fun k : ℕ => cexp (-(((k : ℂ) + 1) * t))) = fun k : ℕ => q * q ^ k := by
    funext k
    rw [hq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  have e2 : 1 / (cexp (t : ℂ) - 1) = q * (1 - q)⁻¹ := by
    rw [eq_comm, ← div_eq_mul_inv, div_eq_div_iff hq0 hden]
    linear_combination he
  rw [e1, e2]
  exact h

/-- `∑_{k≥0} t^{σ−1} e^{−(k+1)t} = t^{σ−1}/(eᵗ − 1)` for `t > 0`. -/
theorem hasSum_rpow_exp_neg_succ (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => t ^ (σ - 1) * Real.exp (-(((k : ℝ) + 1) * t)))
      (t ^ (σ - 1) / (Real.exp t - 1)) := by
  set q : ℝ := Real.exp (-t) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have he : Real.exp t * q = 1 := by rw [hq, ← Real.exp_add]; simp
  have h := ((hasSum_geometric_of_lt_one hq0 hq1).mul_left q).mul_left (t ^ (σ - 1))
  have e1 : (fun k : ℕ => t ^ (σ - 1) * Real.exp (-(((k : ℝ) + 1) * t))) =
      fun k : ℕ => t ^ (σ - 1) * (q * q ^ k) := by
    funext k
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  have hden : Real.exp t - 1 ≠ 0 := by
    have := Real.add_one_lt_exp ht.ne'; linarith
  have e2 : t ^ (σ - 1) / (Real.exp t - 1) = t ^ (σ - 1) * (q * (1 - q)⁻¹) := by
    rw [div_eq_mul_inv]
    congr 1
    have hq0' : 1 - q ≠ 0 := by linarith
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_eq_div_iff hden hq0']
    linear_combination -he
  rw [e1, e2]
  exact h

theorem continuousOn_zetaTerm (s : ℂ) (k : ℕ) : ContinuousOn (zetaTerm s k) (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun t ht =>
    (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
      (by fun_prop)

theorem integrableOn_zetaTerm {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (zetaTerm s k) (Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-(((k : ℝ) + 1) * t)))
      (Ioi 0) := integrableOn_rpow_mul_exp_neg_mul (by linarith) (by positivity)
  refine hb.mono' ((continuousOn_zetaTerm s k).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (norm_zetaTerm s k ht).le

/-- `∫_0^∞ |t^{s−1} e^{−(k+1)t}| dt = Γ(ℜs)/(k + 1)^{ℜs}`. -/
theorem integral_norm_zetaTerm {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖zetaTerm s k t‖ = (1 / ((k : ℝ) + 1)) ^ s.re * Real.Gamma s.re := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => norm_zetaTerm s k ht

/-- `∫_0^∞ t^{s−1} e^{−(k+1)t} dt = Γ(s)/(k + 1)^s`. -/
theorem integral_zetaTerm {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), zetaTerm s k t = Gamma s / ((k : ℂ) + 1) ^ s := by
  have h := integral_cpow_mul_exp_neg_mul_Ioi hs (r := (k : ℝ) + 1) (by positivity)
  have hr : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
  have hk : ((k : ℂ) + 1).arg ≠ π := by
    rw [← hr, Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_ne_zero.symm
  rw [hr, one_div, inv_cpow _ _ hk] at h
  rw [div_eq_inv_mul, ← h]
  rfl

/-- `t^{s−1}/(eᵗ − 1) = ∑_{k≥0} t^{s−1} e^{−(k+1)t}`, `t > 0`. -/
theorem hasSum_zetaTerm (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k => zetaTerm s k t) ((t : ℂ) ^ (s - 1) / (cexp t - 1)) := by
  have h := (hasSum_exp_neg_succ ht).mul_left ((t : ℂ) ^ (s - 1))
  rw [mul_one_div] at h
  exact h

/-- `t^{σ−1}/(eᵗ − 1) ≤ t^{σ−2}` for `t > 0`. -/
theorem rpow_div_exp_sub_one_le (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    t ^ (σ - 1) / (Real.exp t - 1) ≤ t ^ (σ - 2) := by
  have h1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  calc t ^ (σ - 1) / (Real.exp t - 1) ≤ t ^ (σ - 1) / t :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) ht h1
    _ = t ^ (σ - 2) := by
        rw [show σ - 2 = σ - 1 - 1 by ring, Real.rpow_sub_one ht.ne' (σ - 1)]

theorem integrableOn_Ioc_rpow_div_exp_sub_one {σ : ℝ} (hσ : 1 < σ) (x : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) / (Real.exp t - 1)) (Ioc 0 x) := by
  have hb : IntegrableOn (fun t : ℝ => t ^ (σ - 2)) (Ioc 0 x) := by
    rcases le_or_gt x 0 with hx | hx
    · rw [Ioc_eq_empty (not_lt.2 hx)]; exact integrableOn_empty
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hpos : ∀ t ∈ Ioc (0 : ℝ) x, 0 < Real.exp t - 1 := fun t ht => by
    have := Real.add_one_lt_exp (ne_of_gt ht.1); linarith [ht.1]
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.div ?_ (by fun_prop) fun t ht => (hpos t ht).ne'
    exact continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht.1)
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1.le _) (hpos t ht).le)]
    exact rpow_div_exp_sub_one_le σ ht.1

/-- Termwise integration: `∫_0^x t^{s−1}/(eᵗ − 1) dt = ∑_{k≥0} ∫_0^x t^{s−1}e^{−(k+1)t} dt`. -/
theorem hasSum_integral_zetaTerm {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k => ∫ t in (0 : ℝ)..x, zetaTerm s k t)
      (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (s - 1) / (cexp t - 1)) := by
  have hI : Ι (0 : ℝ) x = Ioc 0 x := uIoc_of_le hx.le
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k t => ‖zetaTerm s k t‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
  · rw [hI]
    exact ((continuousOn_zetaTerm s k).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc
  · exact Eventually.of_forall fun t _ => le_rfl
  · refine Eventually.of_forall fun t ht => ?_
    rw [hI] at ht
    exact ((hasSum_rpow_exp_neg_succ s.re ht.1).congr_fun
      fun k => norm_zetaTerm s k ht.1).summable
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    refine (integrableOn_Ioc_rpow_div_exp_sub_one hs x).congr_fun (fun t ht => ?_)
      measurableSet_Ioc
    exact (((hasSum_rpow_exp_neg_succ s.re ht.1).congr_fun
      fun k => norm_zetaTerm s k ht.1).tsum_eq).symm
  · refine Eventually.of_forall fun t ht => ?_
    rw [hI] at ht
    exact hasSum_zetaTerm s ht.1

/-- `∫_0^x t^{s−1} e^{−(k+1)t} dt = (k + 1)^{−s} γ(s, (k + 1)x)`, `x > 0`. -/
theorem integral_zetaTerm_eq_incGammaLower (s : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, zetaTerm s k t =
      ((k : ℂ) + 1) ^ (-s) * incGammaLower s (((k : ℂ) + 1) * x) := by
  have hr : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
  have hk0 : (k : ℂ) + 1 ≠ 0 := by rw [← hr]; exact ofReal_ne_zero.2 (by positivity)
  have hz : ((k : ℂ) + 1) * x ≠ 0 := mul_ne_zero hk0 (ofReal_ne_zero.2 hx.ne')
  have h := integral_cpow_mul_cexp (s - 1) ((k : ℂ) + 1) hx
  rw [sub_add_cancel] at h
  have hm : (((k : ℂ) + 1) * x) ^ s = ((k : ℂ) + 1) ^ s * (x : ℂ) ^ s := by
    rw [← hr]
    exact mul_cpow_ofReal_nonneg (by positivity) hx.le s
  have hp : ((k : ℂ) + 1) ^ (-s) * ((k : ℂ) + 1) ^ s = 1 := by
    rw [← cpow_add _ _ hk0, neg_add_cancel, cpow_zero]
  rw [incGammaLower_eq_cpow_mul hz, hm]
  change ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (s - 1) * cexp (-(((k : ℂ) + 1) * t)) = _
  rw [h]
  linear_combination (-((x : ℂ) ^ s * incGammaJ (s - 1) (((k : ℂ) + 1) * x))) * hp

/-- **DLMF 8.22.3**: `ζ_x(s) = ∑_{k≥1} k^{−s} P(s, kx)`, `ℜs > 1`, `x > 0` (here `k + 1` for
`k ≥ 0`). -/
theorem dlmf_8_22_3 {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => ((k : ℂ) + 1) ^ (-s) * incGammaP s (((k : ℂ) + 1) * x))
      (incZeta x s) := by
  have h := (hasSum_integral_zetaTerm hs hx).mul_left (1 / Gamma s)
  refine h.congr_fun fun k => ?_
  rw [integral_zetaTerm_eq_incGammaLower s k hx, incGammaP]
  ring

/-- `ζ_x(s) → ζ(s)` as `x → ∞`, `ℜs > 1`. -/
theorem tendsto_incZeta {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x : ℝ => incZeta x s) atTop (𝓝 (riemannZeta s)) := by
  have hs0 : 0 < s.re := by linarith
  have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  set bound : ℕ → ℝ := fun k => (1 / ((k : ℝ) + 1)) ^ s.re * Real.Gamma s.re with hbound
  have hsum : Summable bound := by
    have h1 := (Real.summable_nat_rpow_inv.2 hs)
    have h2 := (summable_nat_add_iff 1).2 h1
    refine (h2.mul_right (Real.Gamma s.re)).congr fun k => ?_
    simp only [hbound]
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, one_div]
    push_cast
    ring
  have hlim : Tendsto (fun x : ℝ => ∑' k, ∫ t in (0 : ℝ)..x, zetaTerm s k t) atTop
      (𝓝 (∑' k : ℕ, Gamma s / ((k : ℂ) + 1) ^ s)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) ?_
    · rw [← integral_zetaTerm hs0 k]
      exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_zetaTerm hs0 k) tendsto_id
    · filter_upwards [eventually_ge_atTop 0] with x hx k
      refine (intervalIntegral.norm_integral_le_integral_norm hx).trans ?_
      rw [show bound k = _ from (integral_norm_zetaTerm hs0 k).symm,
        intervalIntegral.integral_of_le hx]
      exact setIntegral_mono_set (integrableOn_zetaTerm hs0 k).norm
        (Eventually.of_forall fun t => norm_nonneg _) (Eventually.of_forall (fun t ht => Ioc_subset_Ioi_self ht))
  have e : ∑' k : ℕ, Gamma s / ((k : ℂ) + 1) ^ s = Gamma s * riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  rw [e] at hlim
  have h := hlim.const_mul (1 / Gamma s)
  rw [show 1 / Gamma s * (Gamma s * riemannZeta s) = riemannZeta s by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [incZeta, (hasSum_integral_zetaTerm hs hx).tsum_eq]

end Azurite.DLMF
