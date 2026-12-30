/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Rep
public import Azurite.Texts.DLMF.Chapter2.Section4WatsonRotation

@[expose] public section

/-!
# DLMF §10.17(i): Hankel's expansions

The Laplace integrands `q_ε(t) = t^{ν−½}(1 + εit/2)^{ν−½}` (`ε = ±1`) satisfy the hypotheses of
Watson's lemma in a sector (`WatsonSector`, §2.4) with the binomial coefficients
`\binom{ν−½}{s}(εi/2)^s`; `Γ(ν+½+s)\binom{ν−½}{s}(εi/2)^s / Γ(ν+½) = (εi)^s a_s(ν)`.
-/

open Complex Filter Topology Set MeasureTheory Metric Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Binomial coefficients -/

theorem factorial_mul_choose_eq (a : ℂ) (k : ℕ) :
    (k ! : ℂ) * Ring.choose a k = (-1) ^ k * (ascPochhammer ℂ k).eval (-a) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a k
  have h2 := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer a k
  rw [Polynomial.ascPochhammer_smeval_eq_eval, h1] at h2
  rw [h2, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- `(1 + w)^a − ∑_{k<n} \binom{a}{k} w^k = O(|w|ⁿ)` as `w → 0`. -/
theorem one_add_cpow_sub_sum_isBigO (a : ℂ) (n : ℕ) :
    (fun w : ℂ => (1 + w) ^ a - ∑ k ∈ Finset.range n, Ring.choose a k * w ^ k) =O[𝓝 0]
      fun w => ‖w‖ ^ n := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := a)).isBigO_sub_partialSum_pow n
  refine h.congr_left fun w => ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum, binomialSeries_apply, List.ofFn_const,
    List.prod_replicate, smul_eq_mul]


/-! ### The integrands and the coefficients -/

/-- `q_ε(t) = t^{ν−½} (1 + εit/2)^{ν−½}`. -/
noncomputable def hankInt (ε : ℝ) (ν t : ℂ) : ℂ := t ^ (ν - 1 / 2) * (1 + ε * I * t / 2) ^ (ν - 1 / 2)

/-- `\binom{ν−½}{s} (εi/2)^s`. -/
noncomputable def hankCoef (ε : ℝ) (ν : ℂ) (s : ℕ) : ℂ := Ring.choose (ν - 1 / 2) s * (ε * I / 2) ^ s

theorem ne_neg_nat_of_re_pos_hank {b : ℂ} (hb : 0 < b.re) : ∀ n : ℕ, b ≠ -n := fun n h => by
  have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `Γ(ν+½+s) \binom{ν−½}{s} (εi/2)^s / Γ(ν+½) = (εi)^s a_s(ν)`. -/
theorem gamma_mul_hankCoef {ν : ℂ} (hν : -1 / 2 < ν.re) (ε : ℝ) (s : ℕ) :
    Gamma (ν + 1 / 2 + s) * hankCoef ε ν s / Gamma (ν + 1 / 2) = (ε * I) ^ s * hankelA ν s := by
  have hb : 0 < (ν + 1 / 2).re := by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  have hG := Gamma_add_natCast_eq (ne_neg_nat_of_re_pos_hank hb) s
  have hG0 : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb
  have hc := factorial_mul_choose_eq (ν - 1 / 2) s
  have hf : (s ! : ℂ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  rw [show -(ν - 1 / 2) = 1 / 2 - ν by ring] at hc
  have hch : Ring.choose (ν - 1 / 2) s = (-1) ^ s * (ascPochhammer ℂ s).eval (1 / 2 - ν) / (s ! : ℂ) := by
    rw [eq_div_iff hf, mul_comm]; exact hc
  rw [hG, hankCoef, dlmf_10_17_1, hch, show ν + 1 / 2 = 1 / 2 + ν by ring]
  have h2 : ((-2 : ℂ)) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show ν + 1 / 2 = 1 / 2 + ν by ring] at hG0
  field_simp
  rw [mul_pow, div_pow, show (-2 : ℂ) ^ s = (-1) ^ s * 2 ^ s by rw [← mul_pow]; norm_num]
  ring_nf
  have e2 : ((-1 : ℂ)) ^ (s * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  have e1 : (2 : ℂ)⁻¹ ^ s * 2 ^ s = 1 := by rw [← mul_pow]; norm_num
  set P := Polynomial.eval (1 / 2 + ν) (ascPochhammer ℂ s)
  set Q := Polynomial.eval (1 / 2 - ν) (ascPochhammer ℂ s)
  calc _ = (Gamma (1 / 2 + ν) * (Gamma (1 / 2 + ν))⁻¹) * ((2 : ℂ)⁻¹ ^ s * 2 ^ s) *
        (-1) ^ (s * 2) * (P * Q * (ε : ℂ) ^ s * I ^ s) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hG0, e1, e2]; ring


/-! ### The Watson-sector hypotheses -/

theorem watson_exp_eq (ν : ℂ) (s : ℕ) :
    ((s : ℂ) + (ν + 1 / 2) - ((1 : ℝ) : ℂ)) / ((1 : ℝ) : ℂ) = (ν - 1 / 2) + s := by
  push_cast; ring

theorem rpow_le_of_one_le {x y r : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : x ^ r ≤ y ^ |r| := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow (by linarith) hxy h
  · calc x ^ r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx h
      _ ≤ y ^ |r| := Real.one_le_rpow (by linarith) (abs_nonneg _)

theorem hankelWatson {ε : ℝ} (hε : |ε| = 1) {ν : ℂ} (hν : -1 / 2 < ν.re) {α₁ α₂ : ℝ}
    (h1 : -π < α₁) (h2 : α₁ < 0) (h3 : 0 < α₂) (h4 : α₂ < π)
    (hsl : ∀ t ∈ openSectorC α₁ α₂, (1 + ε * I * t / 2 : ℂ) ∈ slitPlane) :
    WatsonSector (hankInt ε ν) (hankCoef ε ν) (ν + 1 / 2) 1 (2 * |(ν - 1 / 2).re|) α₁ α₂ where
  lam_re := by simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  μ_pos := one_pos
  α₁_gt := h1
  α₁_neg := h2
  α₂_pos := h3
  α₂_le := h4.le
  differentiableOn := fun t ht => by
    have hts : t ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by linarith [ht.2.2], ht.1⟩
    exact ((differentiableAt_id.cpow_const hts).mul
      ((by fun_prop : DifferentiableAt ℂ (fun t : ℂ => (1 + ε * I * t / 2 : ℂ)) t).cpow_const
        (hsl t ht))).differentiableWithinAt
  expansion := fun β₁ β₂ hβ₁ hβ₂ => by
    set l := 𝓝[closedSectorC β₁ β₂] (0 : ℂ)
    have hne : ∀ᶠ t in l, t ≠ 0 := eventually_nhdsWithin_of_forall fun t ht => ht.1
    have h0 : Tendsto (fun t : ℂ => t) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨fun s => ?_, fun n => ?_⟩
    · unfold IsLittleODLMF
      refine h0.congr' (hne.mono fun t ht => ?_)
      simp only [watson_exp_eq]
      rw [← cpow_sub _ _ ht, show (ν - 1 / 2 + ((s + 1 : ℕ) : ℂ)) - (ν - 1 / 2 + s) = 1 by
        push_cast; ring, cpow_one]
    · simp only [watson_exp_eq]
      obtain ⟨C, hCpos, hCw⟩ := (one_add_cpow_sub_sum_isBigO (ν - 1 / 2) n).exists_pos
      have hC := hCw.bound
      have hw : Tendsto (fun t : ℂ => (ε * I * t / 2 : ℂ)) (𝓝 0) (𝓝 0) := by
        have : Continuous fun t : ℂ => (ε * I * t / 2 : ℂ) := by fun_prop
        simpa using this.tendsto 0
      have hC' : ∀ᶠ t in l, ‖(1 + ε * I * t / 2 : ℂ) ^ (ν - 1 / 2) -
          ∑ k ∈ Finset.range n, Ring.choose (ν - 1 / 2) k * (ε * I * t / 2) ^ k‖ ≤
          C * ‖‖(ε * I * t / 2 : ℂ)‖ ^ n‖ :=
        (hw.eventually hC).filter_mono nhdsWithin_le_nhds
      refine isBigODLMF_of_bound (K := C) ?_ (hne.mono fun t ht => cpow_ne_zero_of_ne_zero ht _)
      filter_upwards [hC', hne] with t ht htne
      have hsplit : ∀ k : ℕ, t ^ (ν - 1 / 2 + (k : ℂ)) = t ^ (ν - 1 / 2) * t ^ k := fun k => by
        rw [cpow_add _ _ htne, cpow_natCast]
      have hE : hankInt ε ν t - ∑ s ∈ Finset.range n, hankCoef ε ν s * t ^ (ν - 1 / 2 + (s : ℂ)) =
          t ^ (ν - 1 / 2) * ((1 + ε * I * t / 2) ^ (ν - 1 / 2) -
            ∑ k ∈ Finset.range n, Ring.choose (ν - 1 / 2) k * (ε * I * t / 2) ^ k) := by
        simp only [hankInt, hankCoef, hsplit, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (ε * I * t / 2 : ℂ) = (ε * I / 2) * t by ring, mul_pow]; ring
      rw [hE, hsplit, norm_mul, norm_mul]
      have hn : ‖(ε * I * t / 2 : ℂ)‖ ≤ ‖t‖ := by
        rw [show (ε * I * t / 2 : ℂ) = (ε / 2 : ℝ) * (I * t) by push_cast; ring, norm_mul,
          norm_real, norm_mul, norm_I, one_mul, Real.norm_eq_abs, abs_div, hε]
        norm_num; nlinarith [norm_nonneg t]
      rw [norm_pow] at ht ⊢
      have hC0 : 0 ≤ C := hCpos.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ht
      calc ‖t ^ (ν - 1 / 2)‖ * ‖(1 + ε * I * t / 2) ^ (ν - 1 / 2) -
            ∑ k ∈ Finset.range n, Ring.choose (ν - 1 / 2) k * (ε * I * t / 2) ^ k‖
          ≤ ‖t ^ (ν - 1 / 2)‖ * (C * ‖t‖ ^ n) := by
            gcongr
            exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn n) hC0)
        _ = C * (‖t ^ (ν - 1 / 2)‖ * ‖t‖ ^ n) := by ring
  growth := fun β₁ β₂ _ _ => by
    set a := ν - 1 / 2
    have hev : ∀ᶠ t in Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorC β₁ β₂), 4 ≤ ‖t‖ :=
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop 4).filter_mono inf_le_left
    refine isBigODLMF_of_bound (K := Real.exp (π * |a.im|) * Real.exp (π * |a.im|)) ?_
      (Eventually.of_forall fun t => by simp)
    filter_upwards [hev] with t ht
    have hw1 : 1 ≤ ‖(1 + ε * I * t / 2 : ℂ)‖ := by
      have := norm_sub_norm_le (ε * I * t / 2 : ℂ) (-1)
      rw [sub_neg_eq_add, add_comm] at this
      have hn : ‖(ε * I * t / 2 : ℂ)‖ = ‖t‖ / 2 := by
        rw [show (ε * I * t / 2 : ℂ) = (ε / 2 : ℝ) * (I * t) by push_cast; ring, norm_mul,
          norm_real, norm_mul, norm_I, one_mul, Real.norm_eq_abs, abs_div, hε]; norm_num; ring
      rw [hn, norm_neg, norm_one] at this; linarith
    have hw2 : ‖(1 + ε * I * t / 2 : ℂ)‖ ≤ 1 + ‖t‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, show (ε * I * t / 2 : ℂ) = (ε / 2 : ℝ) * (I * t) by push_cast; ring, norm_mul,
        norm_real, norm_mul, norm_I, one_mul, Real.norm_eq_abs, abs_div, hε]; norm_num
      linarith [norm_nonneg t]
    have hb1 : ‖t ^ a‖ ≤ (1 + ‖t‖) ^ |a.re| * Real.exp (π * |a.im|) :=
      (norm_cpow_le_exp t a).trans (by gcongr; exact rpow_le_of_one_le (by linarith) (by linarith))
    have hb2 : ‖(1 + ε * I * t / 2 : ℂ) ^ a‖ ≤ (1 + ‖t‖) ^ |a.re| * Real.exp (π * |a.im|) :=
      (norm_cpow_le_exp _ a).trans (by gcongr; exact rpow_le_of_one_le hw1 hw2)
    have hexp : (1 + ‖t‖) ^ |a.re| * (1 + ‖t‖) ^ |a.re| ≤ Real.exp (2 * |a.re| * ‖t‖) := by
      rw [← Real.rpow_add (by positivity), show |a.re| + |a.re| = 2 * |a.re| by ring,
        show 2 * |a.re| * ‖t‖ = ‖t‖ * (2 * |a.re|) by ring, Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp ‖t‖]) (by positivity)
    rw [hankInt, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖t ^ a‖ * ‖(1 + ε * I * t / 2 : ℂ) ^ a‖
        ≤ ((1 + ‖t‖) ^ |a.re| * Real.exp (π * |a.im|)) * ((1 + ‖t‖) ^ |a.re| * Real.exp (π * |a.im|)) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = Real.exp (π * |a.im|) * Real.exp (π * |a.im|) * ((1 + ‖t‖) ^ |a.re| * (1 + ‖t‖) ^ |a.re|) := by
          ring
      _ ≤ _ := by gcongr


theorem hankelWatson_plus {ν : ℂ} (hν : -1 / 2 < ν.re) :
    WatsonSector (hankInt 1 ν) (hankCoef 1 ν) (ν + 1 / 2) 1 (2 * |(ν - 1 / 2).re|)
      (-(3 * π / 4)) (π / 2) := by
  have hπ := Real.pi_pos
  refine hankelWatson (by norm_num) hν (by linarith) (by linarith) (by linarith) (by linarith)
    fun t ht => ?_
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  simp only [add_re, one_re, div_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    zero_sub, sub_zero, add_im, one_im, div_im, mul_im, zero_add, zero_mul] at hc
  norm_num at hc
  have h2 : arg t = π / 2 := arg_eq_pi_div_two_iff.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
  linarith [ht.2.2]

theorem hankelWatson_minus {ν : ℂ} (hν : -1 / 2 < ν.re) :
    WatsonSector (hankInt (-1) ν) (hankCoef (-1) ν) (ν + 1 / 2) 1 (2 * |(ν - 1 / 2).re|)
      (-(π / 2)) (3 * π / 4) := by
  have hπ := Real.pi_pos
  refine hankelWatson (by norm_num) hν (by linarith) (by linarith) (by linarith) (by linarith)
    fun t ht => ?_
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  simp only [add_re, one_re, div_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    zero_sub, sub_zero, add_im, one_im, div_im, mul_im, zero_add, zero_mul] at hc
  norm_num at hc
  have h2 : arg t = -(π / 2) := arg_eq_neg_pi_div_two_iff.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
  linarith [ht.2.1]

/-! ### Holomorphy of the ray transforms -/

theorem WatsonSector.differentiableOn_rayIntegral {q : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ}
    {μ σ α₁ α₂ : ℝ} (h : WatsonSector q a lam μ σ α₁ α₂) {θ : ℝ} (hθ : θ ∈ Ioo α₁ α₂) :
    DifferentiableOn ℂ (fun z => ∫ r in Ioi (0 : ℝ), cexp (-(z * cexp (θ * I)) * r) * rayFun q θ r)
      {z | max σ 0 + 1 < (z * cexp (θ * I)).re} := by
  intro z₀ hz₀
  set e := cexp (θ * I)
  have he : ‖e‖ = 1 := norm_exp_ofReal_mul_I θ
  set σ' := max σ 0
  set ε := ((z₀ * e).re - σ' - 1) / 2
  have hε : 0 < ε := by simp only [ε]; have : σ' + 1 < (z₀ * e).re := hz₀; linarith
  obtain ⟨C, hC, hb⟩ := h.norm_rayFun_le hθ
  have i1 := integrableOn_rpow_mul_exp_neg' (β := beta lam μ + 1) (by linarith [h.beta_pos])
    (by positivity : 0 < σ' + 1 + ε)
  have i2 := integrableOn_rpow_mul_exp_neg' (β := 2) two_pos (by positivity : 0 < 1 + ε)
  simp only [add_sub_cancel_right] at i1
  norm_num at i2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (r : ℝ) => cexp (-(z * e) * r) * rayFun q θ r)
    (F' := fun (z : ℂ) (r : ℝ) => cexp (-(z * e) * r) * (-(e * r)) * rayFun q θ r)
    (x₀ := z₀) (bound := fun r => C * (r ^ beta lam μ * Real.exp (-((σ' + 1 + ε) * r)) +
      r ^ (1 : ℝ) * Real.exp (-((1 + ε) * r))))
    (ball_mem_nhds z₀ hε)
    (Eventually.of_forall fun z => ((by fun_prop : Measurable fun r : ℝ => cexp (-(z * e) * r)).mul
      (h.measurable_rayFun hθ)).aestronglyMeasurable)
    (h.integrableOn_ray hθ (by have : σ' + 1 < (z₀ * e).re := hz₀; linarith))
    (((by fun_prop : Measurable fun r : ℝ => cexp (-(z₀ * e) * r) * (-(e * r)))).mul
      (h.measurable_rayFun hθ)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr (z : ℂ) (hz : z ∈ ball z₀ ε) => by
      have hr' : 0 < r := hr
      have hzre : σ' + 1 + ε ≤ (z * e).re := by
        have h1 : ‖z * e - z₀ * e‖ < ε := by
          rw [← sub_mul, norm_mul, he, mul_one]; exact mem_ball_iff_norm.1 hz
        have := (Complex.abs_re_le_norm (z * e - z₀ * e)).trans h1.le
        rw [sub_re, abs_le] at this
        simp only [ε] at this ⊢; linarith [this.1]
      rw [norm_mul, norm_mul, norm_neg, norm_mul, he, one_mul, norm_real,
        Real.norm_of_nonneg hr'.le, norm_cexp_neg_mul_ofReal]
      have hexp : Real.exp (-((z * e).re * r)) ≤ Real.exp (-((σ' + 1 + ε) * r)) := by
        gcongr
      have hrb := hb r hr'
      have e1 : r ^ (beta lam μ - 1) * r = r ^ beta lam μ := by
        rw [← Real.rpow_add_one hr'.ne']; ring_nf
      have e2 : Real.exp (σ' * r) * Real.exp (-((σ' + 1 + ε) * r)) = Real.exp (-((1 + ε) * r)) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (-((z * e).re * r)) * r * ‖rayFun q θ r‖
          ≤ Real.exp (-((σ' + 1 + ε) * r)) * r * (C * (r ^ (beta lam μ - 1) + Real.exp (σ' * r))) := by
            gcongr
        _ = C * ((r ^ (beta lam μ - 1) * r) * Real.exp (-((σ' + 1 + ε) * r)) +
            r * (Real.exp (σ' * r) * Real.exp (-((σ' + 1 + ε) * r)))) := by ring
        _ = _ := by rw [e1, e2, Real.rpow_one])
    ((i1.add (by simpa using i2)).const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ (z : ℂ) _ => by
      have := ((((hasDerivAt_id z).mul_const e).neg.mul_const (r : ℂ)).cexp).mul_const (rayFun q θ r)
      simpa using this)
  exact key.2.differentiableAt.differentiableWithinAt


/-! ### Continuation of a Laplace representation to rotated half-planes -/

/-- The ray integral `∫₀^∞ e^{−z e^{iθ} r} e^{iθ} q(r e^{iθ}) dr`. -/
noncomputable def hankRayInt (q : ℂ → ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp (-(z * cexp (θ * I)) * r) * WatsonSector.rayFun q θ r

theorem convex_rotHalf (c θ : ℝ) : Convex ℝ {z : ℂ | c < (z * cexp (θ * I)).re} := by
  intro x hx y hy a b ha hb hab
  show c < ((a • x + b • y) * cexp (θ * I)).re
  have hx' : c < (x * cexp (θ * I)).re := hx
  have hy' : c < (y * cexp (θ * I)).re := hy
  have : ((a • x + b • y) * cexp (θ * I)).re = a * (x * cexp (θ * I)).re + b * (y * cexp (θ * I)).re := by
    simp [Complex.real_smul, add_mul, mul_assoc]
  rw [this]
  set m := min ((x * cexp (θ * I)).re - c) ((y * cexp (θ * I)).re - c)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  have h1 : a * m ≤ a * ((x * cexp (θ * I)).re - c) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
  have h2 : b * m ≤ b * ((y * cexp (θ * I)).re - c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have e1 : a * m + b * m = m := by rw [← add_mul, hab, one_mul]
  have e2 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  have e3 : a * ((x * cexp (θ * I)).re - c) = a * (x * cexp (θ * I)).re - a * c := by ring
  have e4 : b * ((y * cexp (θ * I)).re - c) = b * (y * cexp (θ * I)).re - b * c := by ring
  linarith

theorem rotHalf_subset_slitPlane {c θ : ℝ} (hc : 0 ≤ c) (hθ : |θ| ≤ π / 2) :
    {z : ℂ | c < (z * cexp (θ * I)).re} ⊆ slitPlane := by
  intro z hz
  have hz' : c < (z * cexp (θ * I)).re := hz
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩
  have : (z * cexp (θ * I)).re = z.re * Real.cos θ - z.im * Real.sin θ := by
    rw [mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [this, hcon.2, zero_mul, sub_zero] at hz'
  nlinarith [hcon.1]

/-- If `Φ` is holomorphic on the slit plane and equals the Laplace transform of `q` on `ℜz > σ' + 1`,
then it equals the transform along the ray `ph t = θ` (`|θ| ≤ π/2`) on its half-plane. -/
theorem eq_hankRayInt_of_eq {q : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {μ σ α₁ α₂ : ℝ}
    (h : WatsonSector q a lam μ σ α₁ α₂) {θ : ℝ} (hθ : θ ∈ Ioo α₁ α₂) (hθπ : |θ| ≤ π / 2)
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ slitPlane)
    (hrep : ∀ z : ℂ, max σ 0 + 1 < z.re → Φ z = hankRayInt q 0 z) {z : ℂ}
    (hz : max σ 0 + 1 < (z * cexp (θ * I)).re) : Φ z = hankRayInt q θ z := by
  set σ' := max σ 0
  set U := {z : ℂ | σ' + 1 < (z * cexp (θ * I)).re}
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hUs : U ⊆ slitPlane := rotHalf_subset_slitPlane (by positivity) hθπ
  have hf : AnalyticOnNhd ℂ Φ U := (hΦ.mono hUs).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (hankRayInt q θ) U := (h.differentiableOn_rayIntegral hθ).analyticOnNhd hUo
  have h0 : (0 : ℝ) ∈ Ioo α₁ α₂ := ⟨h.α₁_neg, h.α₂_pos⟩
  set R := 2 * (σ' + 3)
  set z₀ : ℂ := R * cexp (-(θ / 2) * I)
  -- on `ball z₀ 1`, every ray between `0` and `θ` gives a convergent transform
  have hre : ∀ w ∈ ball z₀ 1, ∀ ψ : ℝ, |ψ - θ / 2| ≤ π / 4 → σ' + 2 ≤ (w * cexp (ψ * I)).re := by
    intro w hw ψ hψ
    have h1 : (z₀ * cexp (ψ * I)).re = R * Real.cos (ψ - θ / 2) := by
      rw [show z₀ * cexp (ψ * I) = R * cexp ((ψ - θ / 2 : ℝ) * I) by
        simp only [z₀]; rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf]
      rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcos : 1 / 2 ≤ Real.cos (ψ - θ / 2) := by
      rw [← Real.cos_abs]
      have := Real.cos_pi_div_three
      calc 1 / 2 = Real.cos (π / 3) := this.symm
        _ ≤ Real.cos |ψ - θ / 2| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have h2 : |((w - z₀) * cexp (ψ * I)).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]; exact (mem_ball_iff_norm.1 hw).le
    have h3 : (w * cexp (ψ * I)).re = (z₀ * cexp (ψ * I)).re + ((w - z₀) * cexp (ψ * I)).re := by
      rw [← add_re]; ring_nf
    rw [h3, h1]
    have hR : 0 ≤ R := by positivity
    nlinarith [abs_le.1 h2, mul_le_mul_of_nonneg_left hcos hR]
  have hθ2 : |θ - θ / 2| ≤ π / 4 := by
    rw [show θ - θ / 2 = θ / 2 by ring, abs_div, abs_two]; linarith
  have h02 : |(0 : ℝ) - θ / 2| ≤ π / 4 := by
    rw [zero_sub, abs_neg, abs_div, abs_two]; linarith
  have hz₀U : z₀ ∈ U := by
    have := hre z₀ (mem_ball_self one_pos) θ hθ2
    show σ' + 1 < _
    linarith
  have heq : Φ =ᶠ[𝓝 z₀] hankRayInt q θ := by
    filter_upwards [ball_mem_nhds z₀ one_pos] with w hw
    have hw0 : σ' + 1 < w.re := by
      have := hre w hw 0 h02
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this; linarith
    rw [hrep w hw0]
    have e0 := h.laplaceRay_eq_integral h0 (z := w) (by simp; linarith)
    have eθ := h.laplaceRay_eq_integral hθ (z := w) (by
      have := hre w hw θ hθ2
      linarith)
    have e := h.laplaceRay_eq h0 hθ (z := w) fun ψ hψ => by
      have hψ' : |ψ - θ / 2| ≤ π / 4 := by
        rcases le_total 0 θ with hθ0 | hθ0
        · rw [uIcc_of_le hθ0] at hψ
          rw [abs_le]; constructor <;> linarith [hψ.1, hψ.2, abs_le.1 hθπ]
        · rw [uIcc_of_ge hθ0] at hψ
          rw [abs_le]; constructor <;> linarith [hψ.1, hψ.2, abs_le.1 hθπ]
      linarith [hre w hw ψ hψ']
    unfold hankRayInt
    rw [← e0, e, eθ]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_rotHalf _ θ).isPreconnected hz₀U heq hz


/-- **Watson's lemma for `Φ`** in `|ph z| ≤ π − δ`: if `Φ` (holomorphic on the slit plane) is the
Laplace transform of `q` on `ℜz > σ' + 1`, the expansion of `dlmf_2_4_1_sector` holds for `Φ`,
using the rays `ph t = ∓(π/2 − δ/2)`. -/
theorem expansion_of_eq_laplace {q : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {μ σ α₁ α₂ : ℝ}
    (h : WatsonSector q a lam μ σ α₁ α₂) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2)
    (hφ₁ : -α₂ - π / 2 < -π + δ) (hφ₂ : π - δ < -α₁ + π / 2)
    (hθ₁ : -(π / 2) + δ / 2 ∈ Ioo α₁ α₂) (hθ₂ : π / 2 - δ / 2 ∈ Ioo α₁ α₂)
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ slitPlane)
    (hrep : ∀ z : ℂ, max σ 0 + 1 < z.re → Φ z = hankRayInt q 0 z) :
    IsGenAsympExpansionDLMF (Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ})
      (fun s z => z ^ (-watsonExpC lam μ s)) Φ
      (fun s z => Complex.Gamma (watsonExpC lam μ s) * a s * z ^ (-watsonExpC lam μ s)) := by
  obtain ⟨η, hη, hexp, hray⟩ := h.dlmf_2_4_1_sector hφ₁ hφ₂
  refine hexp.congr' (fun _ => EventuallyEq.rfl) ?_ (fun _ => EventuallyEq.rfl)
  set σ' := max σ 0
  set κ := δ / 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hsin : 0 < Real.sin κ := Real.sin_pos_of_pos_of_lt_pi hκ (by rw [hκdef]; linarith [Real.pi_pos])
  have hbig : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ},
      (σ' + 2) / Real.sin κ ≤ ‖z‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop _).filter_mono inf_le_left
  -- one ray
  have hone : ∀ θ : ℝ, θ ∈ Ioo α₁ α₂ → |θ| ≤ π / 2 →
      ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ},
        |arg z + θ| ≤ π / 2 - κ → WatsonSector.laplaceCont q α₁ α₂ η z = Φ z := by
    intro θ hθ hθπ
    have h1 := hray θ hθ κ hκ
    rw [Set.ofPred_and, ← inf_principal, ← inf_assoc, eventually_inf_principal] at h1
    filter_upwards [h1, hbig] with z hz hzbig
    intro harg
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hzbig
      have : 0 < (σ' + 2) / Real.sin κ := by positivity
      linarith
    have hre := WatsonSector.re_ge_of_abs_arg_add hz0 hκ.le harg
    have hre' : σ' + 2 ≤ (z * cexp (θ * I)).re := by
      have := (div_le_iff₀ hsin).1 hzbig; linarith
    rw [hz harg, h.laplaceRay_eq_integral hθ (by linarith)]
    exact (eq_hankRayInt_of_eq h hθ hθπ hΦ hrep (by linarith)).symm
  have hθ₁π : |-(π / 2) + δ / 2| ≤ π / 2 := by rw [abs_le]; constructor <;> linarith
  have hθ₂π : |π / 2 - δ / 2| ≤ π / 2 := by rw [abs_le]; constructor <;> linarith
  filter_upwards [hone _ hθ₁ hθ₁π, hone _ hθ₂ hθ₂π,
    mem_inf_of_right (mem_principal_self {z : ℂ | -π + δ ≤ arg z ∧ arg z ≤ π - δ})] with z h1 h2 hS
  obtain ⟨hl, hu⟩ := hS
  rcases le_total 0 (arg z) with ha | ha
  · exact h1 (by rw [abs_le, hκdef]; constructor <;> linarith)
  · exact h2 (by rw [abs_le, hκdef]; constructor <;> linarith)


/-! ### Normalization -/

theorem watsonExpC_one (b : ℂ) (s : ℕ) : watsonExpC b 1 s = b + s := by
  simp [watsonExpC]; ring

theorem zpow_neg_eq_cpow {z : ℂ} (k : ℕ) : z ^ (-(k : ℤ)) = z ^ (-(k : ℂ)) := by
  rw [← cpow_intCast]; push_cast; rfl

theorem normalize_expansion {ν : ℂ} (hν : -1 / 2 < ν.re) (ε : ℝ) {l : Filter ℂ}
    (hl : l ≤ Bornology.cobounded ℂ) {Φ f : ℂ → ℂ}
    (hE : IsGenAsympExpansionDLMF l (fun s z => z ^ (-watsonExpC (ν + 1 / 2) 1 s)) Φ
      (fun s z => Complex.Gamma (watsonExpC (ν + 1 / 2) 1 s) * hankCoef ε ν s *
        z ^ (-watsonExpC (ν + 1 / 2) 1 s)))
    (hf : ∀ᶠ z in l, f z = z ^ (ν + 1 / 2) * Φ z / Gamma (ν + 1 / 2)) (n : ℕ) :
    IsBigODLMF l (fun z => f z - ∑ k ∈ Finset.range n, (ε * I) ^ k * hankelA ν k * z ^ (-(k : ℤ)))
      (fun z => z ^ (-(n : ℤ))) := by
  set b := ν + 1 / 2
  have hb : 0 < b.re := by
    simp only [b, add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  have hG : Gamma b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb
  have hGn : 0 < ‖Gamma b‖ := norm_pos_iff.2 hG
  obtain ⟨K, hK⟩ := hE.2 n
  refine ⟨K / ‖Gamma b‖, eventually_map.2 ?_⟩
  have hne : ∀ᶠ z in l, z ≠ 0 := (eventually_ne_zero_atInf (Set.univ : Set ℂ)).filter_mono
    (le_inf hl le_top |>.trans (by simp))
  filter_upwards [eventually_map.1 hK, hf, hne] with z hz hfz hz0
  simp only [watsonExpC_one] at hz
  have hzb : z ^ b * z ^ (-b) = 1 := by rw [cpow_neg, mul_inv_cancel₀ (cpow_ne_zero_of_ne_zero hz0 _)]
  have hsplit : ∀ k : ℕ, z ^ (-(b + k)) = z ^ (-(k : ℂ)) * z ^ (-b) := fun k => by
    rw [← cpow_add _ _ hz0]; ring_nf
  have hcoef : ∀ k : ℕ, Gamma (b + k) * hankCoef ε ν k = Gamma b * ((ε * I) ^ k * hankelA ν k) :=
    fun k => by
      have := gamma_mul_hankCoef hν ε k
      rw [div_eq_iff hG] at this; rw [this]; ring
  have key : f z - ∑ k ∈ Finset.range n, (ε * I) ^ k * hankelA ν k * z ^ (-(k : ℤ)) =
      z ^ b / Gamma b * (Φ z - ∑ k ∈ Finset.range n, Gamma (b + k) * hankCoef ε ν k * z ^ (-(b + k))) := by
    rw [hfz, mul_sub, Finset.mul_sum]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [zpow_neg_eq_cpow, hsplit, hcoef]
      field_simp
      linear_combination (-((ε * I) ^ k * hankelA ν k * z ^ (-(k : ℂ)))) * hzb
  rw [key, zpow_neg_eq_cpow]
  rw [hsplit] at hz
  have hzn : z ^ (-(n : ℂ)) ≠ 0 := cpow_ne_zero_of_ne_zero hz0 _
  have hzm : z ^ (-b) ≠ 0 := cpow_ne_zero_of_ne_zero hz0 _
  have e : z ^ b / Gamma b * (Φ z - ∑ k ∈ Finset.range n, Gamma (b + k) * hankCoef ε ν k *
      z ^ (-(b + k))) / z ^ (-(n : ℂ)) = ((Φ z - ∑ k ∈ Finset.range n, Gamma (b + k) *
      hankCoef ε ν k * z ^ (-(b + k))) / (z ^ (-(n : ℂ)) * z ^ (-b))) / Gamma b := by
    field_simp
    linear_combination (Φ z - ∑ k ∈ Finset.range n, Gamma (b + k) * hankCoef ε ν k *
      z ^ (-(b + k))) * hzb
  rw [e, norm_div]
  exact div_le_div_of_nonneg_right hz hGn.le


/-! ### Hankel's expansions in `|ph z| ≤ π − δ`, `ℜν > −½` -/

/-- `√(πz/2) e^{−iω} H⁽¹⁾_ν(z)` (principal `z^{1/2}`). -/
noncomputable def hankNorm1 (ν z : ℂ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * cexp (-(I * hankelOmega ν z)) * hankelH1 ν z

/-- `√(πz/2) e^{iω} H⁽²⁾_ν(z)`. -/
noncomputable def hankNorm2 (ν z : ℂ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * cexp (I * hankelOmega ν z) * hankelH2 ν z

theorem sqrt_pi_half_mul_sqrt_two_div_pi : ((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = 1 := by
  rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by
    field_simp, Real.sqrt_one, ofReal_one]

theorem hankRayInt_zero_eq_hankLap {ε : ℝ} (ν z : ℂ) : hankRayInt (hankInt ε ν) 0 z = hankLapK ε ν 0 z := by
  unfold hankRayInt hankLapK
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [WatsonSector.rayFun_of_pos _ _ hr]
  simp [hankInt, hankF]; ring

theorem differentiableOn_hank_denom (c : ℂ) (ν : ℂ) (κ : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => c * z ^ ν * cexp (κ * z)) slitPlane := fun z hz =>
  (((differentiableAt_const c).mul (differentiableAt_id.cpow_const hz)).mul
    (by fun_prop)).differentiableWithinAt

theorem cpow_half_mul_cpow {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    z ^ (1 / 2 : ℂ) * z ^ ν = z ^ (ν + 1 / 2) := by
  rw [← cpow_add _ _ hz]; ring_nf

theorem hankel_sector_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    (-(π / 2) - π / 2 < -π + δ ∧ π - δ < -(-(3 * π / 4)) + π / 2 ∧
      -(π / 2) + δ / 2 ∈ Ioo (-(3 * π / 4)) (π / 2) ∧ π / 2 - δ / 2 ∈ Ioo (-(3 * π / 4)) (π / 2)) ∧
    (-(3 * π / 4) - π / 2 < -π + δ ∧ π - δ < -(-(π / 2)) + π / 2 ∧
      -(π / 2) + δ / 2 ∈ Ioo (-(π / 2)) (3 * π / 4) ∧ π / 2 - δ / 2 ∈ Ioo (-(π / 2)) (3 * π / 4)) := by
  have hπ := Real.pi_pos
  refine ⟨⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

theorem eventually_ne_zero_sector (S : Set ℂ) : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 S, z ≠ 0 :=
  eventually_ne_zero_atInf S

/-- **10.17.5, principal sector, `ℜν > −½`**. -/
theorem hankelH1_expansion_aux {ν : ℂ} (hν : -1 / 2 < ν.re) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2)
    (n : ℕ) :
    IsBigODLMF (Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ})
      (fun z => hankNorm1 ν z - ∑ k ∈ Finset.range n, I ^ k * hankelA ν k * z ^ (-(k : ℤ)))
      (fun z => z ^ (-(n : ℤ))) := by
  set D := fun z : ℂ => hankCp ν * z ^ ν * cexp (I * z)
  have hD0 : ∀ z : ℂ, z ≠ 0 → D z ≠ 0 := fun z hz =>
    mul_ne_zero (mul_ne_zero (hankCp_ne_zero hν) (cpow_ne_zero_of_ne_zero hz _)) (Complex.exp_ne_zero _)
  set Φ := fun z : ℂ => hankelH1 ν z / D z
  have hΦ : DifferentiableOn ℂ Φ slitPlane :=
    (isODESolution_hankelH1 ν).1.div (differentiableOn_hank_denom _ _ _)
      (fun z hz => hD0 z (slitPlane_ne_zero hz))
  have hrep : ∀ z : ℂ, max (2 * |(ν - 1 / 2).re|) 0 + 1 < z.re → Φ z = hankRayInt (hankInt 1 ν) 0 z := by
    intro z hz
    have hz0 : 0 < z.re := by linarith [le_max_right (2 * |(ν - 1 / 2).re|) 0]
    rw [hankRayInt_zero_eq_hankLap]
    simp only [Φ, D]
    rw [(hankel_eq_lap hν hz0).1, hankW]
    have h1 := hankCp_ne_zero hν
    have h2 := cpow_ne_zero_of_ne_zero (slitPlane_ne_zero (mem_slitPlane_of_hank_re hz0)) ν
    have h3 := Complex.exp_ne_zero (I * z)
    push_cast
    field_simp
  obtain ⟨⟨b1, b2, b3, b4⟩, -⟩ := hankel_sector_bounds hδ hδ'
  have E := expansion_of_eq_laplace (hankelWatson_plus hν) hδ hδ' b1 b2 b3 b4 hΦ hrep
  have := normalize_expansion hν 1 inf_le_left E (f := hankNorm1 ν) ?_ n
  · simpa using this
  · filter_upwards [eventually_ne_zero_sector {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ},
      mem_inf_of_right (mem_principal_self {z : ℂ | -π + δ ≤ arg z ∧ arg z ≤ π - δ})] with z hz hS
    have hzs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by linarith [hS.2, Real.pi_pos], hz⟩
    have hD := hD0 z hz
    have hG := Gamma_half_ne_zero hν
    simp only [Φ, D, hankNorm1, hankCp] at hD ⊢
    have hexp : cexp (-(I * hankelOmega ν z)) * cexp (-(I * (ν * π / 2 + π / 4))) * cexp (I * z) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, hankelOmega]; ring_nf; exact Complex.exp_zero
    have hc := sqrt_pi_half_mul_sqrt_two_div_pi
    have hp := cpow_half_mul_cpow hz ν
    set G := Gamma (ν + 1 / 2)
    set E1 := cexp (-(I * hankelOmega ν z))
    set E2 := cexp (-(I * (ν * π / 2 + π / 4)))
    set E3 := cexp (I * z)
    set A := ((√(π / 2) : ℝ) : ℂ)
    set B := ((√(2 / π) : ℝ) : ℂ)
    set P := z ^ (1 / 2 : ℂ)
    set Q := z ^ ν
    set Rb := z ^ (ν + 1 / 2)
    have hB : B ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hE2 : E2 ≠ 0 := Complex.exp_ne_zero _
    have hE3 : E3 ≠ 0 := Complex.exp_ne_zero _
    have hQ : Q ≠ 0 := cpow_ne_zero_of_ne_zero hz _
    field_simp
    linear_combination (hankelH1 ν z * A * B * P * Q) * hexp + (hankelH1 ν z * P * Q) * hc +
      hankelH1 ν z * hp


/-- **10.17.6, principal sector, `ℜν > −½`**. -/
theorem hankelH2_expansion_aux {ν : ℂ} (hν : -1 / 2 < ν.re) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2)
    (n : ℕ) :
    IsBigODLMF (Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ})
      (fun z => hankNorm2 ν z - ∑ k ∈ Finset.range n, (-I) ^ k * hankelA ν k * z ^ (-(k : ℤ)))
      (fun z => z ^ (-(n : ℤ))) := by
  set D := fun z : ℂ => hankCm ν * z ^ ν * cexp (-I * z)
  have hD0 : ∀ z : ℂ, z ≠ 0 → D z ≠ 0 := fun z hz =>
    mul_ne_zero (mul_ne_zero (hankCm_ne_zero hν) (cpow_ne_zero_of_ne_zero hz _)) (Complex.exp_ne_zero _)
  set Φ := fun z : ℂ => hankelH2 ν z / D z
  have hΦ : DifferentiableOn ℂ Φ slitPlane :=
    (isODESolution_hankelH2 ν).1.div (differentiableOn_hank_denom _ _ _)
      (fun z hz => hD0 z (slitPlane_ne_zero hz))
  have hrep : ∀ z : ℂ, max (2 * |(ν - 1 / 2).re|) 0 + 1 < z.re → Φ z = hankRayInt (hankInt (-1) ν) 0 z := by
    intro z hz
    have hz0 : 0 < z.re := by linarith [le_max_right (2 * |(ν - 1 / 2).re|) 0]
    rw [hankRayInt_zero_eq_hankLap]
    simp only [Φ, D]
    rw [(hankel_eq_lap hν hz0).2, hankW]
    have h1 := hankCm_ne_zero hν
    have h2 := cpow_ne_zero_of_ne_zero (slitPlane_ne_zero (mem_slitPlane_of_hank_re hz0)) ν
    have h3 := Complex.exp_ne_zero (-I * z)
    push_cast
    field_simp
  obtain ⟨-, ⟨b1, b2, b3, b4⟩⟩ := hankel_sector_bounds hδ hδ'
  have E := expansion_of_eq_laplace (hankelWatson_minus hν) hδ hδ' b1 b2 b3 b4 hΦ hrep
  have := normalize_expansion hν (-1) inf_le_left E (f := hankNorm2 ν) ?_ n
  · simpa using this
  · filter_upwards [eventually_ne_zero_sector {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ},
      mem_inf_of_right (mem_principal_self {z : ℂ | -π + δ ≤ arg z ∧ arg z ≤ π - δ})] with z hz hS
    have hD := hD0 z hz
    have hG := Gamma_half_ne_zero hν
    simp only [Φ, D, hankNorm2, hankCm] at hD ⊢
    have hexp : cexp (I * hankelOmega ν z) * cexp (I * (ν * π / 2 + π / 4)) * cexp (-I * z) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, hankelOmega]; ring_nf; exact Complex.exp_zero
    have hc := sqrt_pi_half_mul_sqrt_two_div_pi
    have hp := cpow_half_mul_cpow hz ν
    set G := Gamma (ν + 1 / 2)
    set E1 := cexp (I * hankelOmega ν z)
    set E2 := cexp (I * (ν * π / 2 + π / 4))
    set E3 := cexp (-I * z)
    set A := ((√(π / 2) : ℝ) : ℂ)
    set B := ((√(2 / π) : ℝ) : ℂ)
    set P := z ^ (1 / 2 : ℂ)
    set Q := z ^ ν
    set Rb := z ^ (ν + 1 / 2)
    have hB : B ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hE2 : E2 ≠ 0 := Complex.exp_ne_zero _
    have hE3 : E3 ≠ 0 := Complex.exp_ne_zero _
    have hQ : Q ≠ 0 := cpow_ne_zero_of_ne_zero hz _
    field_simp
    linear_combination (hankelH2 ν z * A * B * P * Q) * hexp + (hankelH2 ν z * P * Q) * hc +
      hankelH2 ν z * hp


/-! ### All orders `ν` (via `H_{−ν} = e^{±νπi} H_ν`) -/

theorem hankNorm1_neg (ν z : ℂ) : hankNorm1 (-ν) z = hankNorm1 ν z := by
  unfold hankNorm1
  rw [dlmf_10_4_6_H1]
  have he : cexp (-(I * hankelOmega (-ν) z)) * cexp (ν * π * I) = cexp (-(I * hankelOmega ν z)) := by
    rw [← Complex.exp_add]; congr 1; simp only [hankelOmega]; ring
  linear_combination (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH1 ν z) * he

theorem hankNorm2_neg (ν z : ℂ) : hankNorm2 (-ν) z = hankNorm2 ν z := by
  unfold hankNorm2
  rw [dlmf_10_4_6_H2]
  have he : cexp (I * hankelOmega (-ν) z) * cexp (-(ν * π * I)) = cexp (I * hankelOmega ν z) := by
    rw [← Complex.exp_add]; congr 1; simp only [hankelOmega]; ring
  linear_combination (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH2 ν z) * he

/-- Hankel's expansion of `H⁽¹⁾_ν` in `|ph z| ≤ π − δ`, all `ν`. -/
theorem hankelH1_expansion_principal (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    IsBigODLMF (Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ})
      (fun z => hankNorm1 ν z - ∑ k ∈ Finset.range n, I ^ k * hankelA ν k * z ^ (-(k : ℤ)))
      (fun z => z ^ (-(n : ℤ))) := by
  by_cases hν : -1 / 2 < ν.re
  · exact hankelH1_expansion_aux hν hδ hδ' n
  · have h' : -1 / 2 < (-ν).re := by rw [neg_re]; push Not at hν; linarith
    have := hankelH1_expansion_aux h' hδ hδ' n
    simpa only [hankNorm1_neg, hankelA_neg] using this

theorem hankelH2_expansion_principal (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    IsBigODLMF (Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≤ π - δ})
      (fun z => hankNorm2 ν z - ∑ k ∈ Finset.range n, (-I) ^ k * hankelA ν k * z ^ (-(k : ℤ)))
      (fun z => z ^ (-(n : ℤ))) := by
  by_cases hν : -1 / 2 < ν.re
  · exact hankelH2_expansion_aux hν hδ hδ' n
  · have h' : -1 / 2 < (-ν).re := by rw [neg_re]; push Not at hν; linarith
    have := hankelH2_expansion_aux h' hδ hδ' n
    simpa only [hankNorm2_neg, hankelA_neg] using this

/-- An `O(z^{−n})` statement on a sector as an explicit bound for `|z| ≥ R`. -/
theorem exists_bound_of_isBigODLMF {S : Set ℂ} {g : ℂ → ℂ} {n : ℕ}
    (h : IsBigODLMF (Bornology.cobounded ℂ ⊓ 𝓟 S) g (fun z => z ^ (-(n : ℤ)))) :
    ∃ C R, 0 < R ∧ ∀ z ∈ S, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖z‖ ^ (-(n : ℤ)) := by
  obtain ⟨K, hK⟩ := h
  rw [eventually_map, eventually_inf_principal] at hK
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 hK
  refine ⟨K, max R 1, by positivity, fun z hz hzR => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hzR; linarith [le_max_right R 1]
  have := hR ((le_max_left _ _).trans hzR) hz
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (zpow_ne_zero _ hz0)), norm_zpow] at this
  exact this


/-! ### On the Riemann surface of `ln z` (`z = eʷ`, `z^{1/2} = e^{w/2}`, 10.17.7) -/

/-- `√(π/2) e^{w/2} e^{−iω} H⁽¹⁾_ν(eʷ)` on the logarithmic surface. -/
noncomputable def hankNorm1L (ν w : ℂ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * cexp (w / 2) * cexp (-(I * hankelOmega ν (cexp w))) * hankelH1L ν w

noncomputable def hankNorm2L (ν w : ℂ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * cexp (w / 2) * cexp (I * hankelOmega ν (cexp w)) * hankelH2L ν w

theorem cexp_half_eq_cpow {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    cexp (w / 2) = cexp w ^ (1 / 2 : ℂ) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero w), log_exp h1 h2]; ring_nf

theorem hankNorm1L_eq {ν w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    hankNorm1L ν w = hankNorm1 ν (cexp w) := by
  unfold hankNorm1L hankNorm1
  rw [cexp_half_eq_cpow h1 h2, ← hankelH1L_log ν (Complex.exp_ne_zero w), log_exp h1 h2]

theorem hankNorm2L_eq {ν w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    hankNorm2L ν w = hankNorm2 ν (cexp w) := by
  unfold hankNorm2L hankNorm2
  rw [cexp_half_eq_cpow h1 h2, ← hankelH2L_log ν (Complex.exp_ne_zero w), log_exp h1 h2]

theorem cexp_add_pi_I (u : ℂ) : cexp (u + π * I) = -cexp u := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem cexp_sub_pi_I (u : ℂ) : cexp (u - π * I) = -cexp u := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

/-- `H⁽¹⁾_ν(z e^{πi})` in normalized form is `H⁽²⁾_ν(z)` in normalized form (10.11.5). -/
theorem hankNorm1L_add_pi (ν u : ℂ) : hankNorm1L ν (u + π * I) = hankNorm2L ν u := by
  unfold hankNorm1L hankNorm2L
  rw [(dlmf_10_11_5 ν u).1, cexp_add_pi_I]
  have hhalf : cexp ((u + π * I) / 2) = cexp (u / 2) * I := by
    rw [show (u + π * I) / 2 = u / 2 + π / 2 * I by ring, Complex.exp_add, cexp_pi_div_two_mul_I]
  have he : I * cexp (-(I * hankelOmega ν (-cexp u))) * (-cexp (-(ν * π * I))) =
      cexp (I * hankelOmega ν (cexp u)) := by
    have : cexp (-(I * hankelOmega ν (-cexp u))) * cexp (-(ν * π * I)) =
        cexp (I * hankelOmega ν (cexp u)) * cexp (π / 2 * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [hankelOmega]; ring
    rw [cexp_pi_div_two_mul_I] at this
    linear_combination (-I) * this - cexp (I * hankelOmega ν (cexp u)) * I_sq
  rw [hhalf]
  linear_combination (((√(π / 2) : ℝ) : ℂ) * cexp (u / 2) * hankelH2L ν u) * he

/-- `H⁽²⁾_ν(z e^{−πi})` in normalized form is `H⁽¹⁾_ν(z)` in normalized form (10.11.5). -/
theorem hankNorm2L_sub_pi (ν u : ℂ) : hankNorm2L ν (u - π * I) = hankNorm1L ν u := by
  unfold hankNorm1L hankNorm2L
  rw [(dlmf_10_11_5 ν u).2, cexp_sub_pi_I]
  have hhalf : cexp ((u - π * I) / 2) = cexp (u / 2) * (-I) := by
    rw [show (u - π * I) / 2 = u / 2 + -(π / 2 * I) by ring, Complex.exp_add, Complex.exp_neg,
      cexp_pi_div_two_mul_I, inv_I]
  have he : (-I) * cexp (I * hankelOmega ν (-cexp u)) * (-cexp (ν * π * I)) =
      cexp (-(I * hankelOmega ν (cexp u))) := by
    have : cexp (I * hankelOmega ν (-cexp u)) * cexp (ν * π * I) =
        cexp (-(I * hankelOmega ν (cexp u))) * cexp (-(π / 2 * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [hankelOmega]; ring
    rw [show cexp (-(π / 2 * I)) = -I by rw [Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I] ] at this
    linear_combination I * this - cexp (-(I * hankelOmega ν (cexp u))) * I_sq
  rw [hhalf]
  linear_combination (((√(π / 2) : ℝ) : ℂ) * cexp (u / 2) * hankelH1L ν u) * he


theorem arg_cexp {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) : arg (cexp w) = w.im := by
  rw [← log_im, log_exp h1 h2]

theorem cexp_zpow_neg (w : ℂ) (k : ℕ) : cexp w ^ (-(k : ℤ)) = cexp (-(k : ℂ) * w) := by
  rw [← Complex.exp_intCast_mul]; push_cast; ring_nf

theorem norm_cexp_zpow (w : ℂ) (n : ℕ) : ‖cexp w‖ ^ (-(n : ℤ)) = Real.exp (-(n * w.re)) := by
  rw [Complex.norm_exp, zpow_neg, zpow_natCast, ← Real.exp_natCast_mul, ← Real.exp_neg]

theorem cexp_neg_mul_add_pi (k : ℕ) (u : ℂ) :
    cexp (-(k : ℂ) * (u + π * I)) = (-1) ^ k * cexp (-(k : ℂ) * u) := by
  rw [show -(k : ℂ) * (u + π * I) = -(k : ℂ) * u + k * (-(π * I)) by ring, Complex.exp_add,
    Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num; ring

theorem cexp_neg_mul_sub_pi (k : ℕ) (u : ℂ) :
    cexp (-(k : ℂ) * (u - π * I)) = (-1) ^ k * cexp (-(k : ℂ) * u) := by
  rw [show -(k : ℂ) * (u - π * I) = -(k : ℂ) * u + k * (π * I) by ring, Complex.exp_add,
    Complex.exp_natCast_mul, Complex.exp_pi_mul_I]; ring

/-- **DLMF 10.17.5** (normalized form): for every `n`, as `z → ∞` in `−π + δ ≤ ph z ≤ 2π − δ`
(`z = eʷ` on the logarithmic surface),
`√(πz/2) e^{−iω} H⁽¹⁾_ν(z) = ∑_{k<n} iᵏ a_k(ν) z^{−k} + O(|z|^{−n})`. -/
theorem hankelH1_expansion (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -π + δ ≤ w.im → w.im ≤ 2 * π - δ → R ≤ w.re →
      ‖hankNorm1L ν w - ∑ k ∈ Finset.range n, I ^ k * hankelA ν k * cexp (-(k : ℂ) * w)‖ ≤
        C * Real.exp (-(n * w.re)) := by
  have hπ := Real.pi_pos
  obtain ⟨C1, R1, hR1, h1⟩ := exists_bound_of_isBigODLMF (hankelH1_expansion_principal ν hδ hδ' n)
  obtain ⟨C2, R2, hR2, h2⟩ := exists_bound_of_isBigODLMF (hankelH2_expansion_principal ν hδ hδ' n)
  refine ⟨max C1 C2, max (Real.log R1) (Real.log R2), fun w hlo hhi hre => ?_⟩
  have hE : 0 ≤ Real.exp (-(n * w.re)) := (Real.exp_pos _).le
  rcases le_or_gt w.im (π - δ) with hw | hw
  · have hz := h1 (cexp w) ⟨by rw [arg_cexp (by linarith) (by linarith)]; exact hlo,
      by rw [arg_cexp (by linarith) (by linarith)]; exact hw⟩ (by
        rw [Complex.norm_exp]
        calc R1 = Real.exp (Real.log R1) := (Real.exp_log hR1).symm
          _ ≤ Real.exp w.re := Real.exp_le_exp.2 ((le_max_left _ _).trans hre))
    rw [hankNorm1L_eq (by linarith) (by linarith)]
    simp only [cexp_zpow_neg] at hz
    rw [norm_cexp_zpow] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  · set u := w - π * I
    have hu : w = u + π * I := by simp [u]
    have huim : u.im = w.im - π := by simp [u]
    have hure : u.re = w.re := by simp [u]
    have hz := h2 (cexp u) ⟨by rw [arg_cexp (by linarith) (by linarith)]; linarith,
      by rw [arg_cexp (by linarith) (by linarith)]; linarith⟩ (by
        rw [Complex.norm_exp, hure]
        calc R2 = Real.exp (Real.log R2) := (Real.exp_log hR2).symm
          _ ≤ Real.exp w.re := Real.exp_le_exp.2 ((le_max_right _ _).trans hre))
    rw [hu, hankNorm1L_add_pi, hankNorm2L_eq (by linarith) (by linarith)]
    simp only [cexp_zpow_neg] at hz
    rw [norm_cexp_zpow, hure] at hz
    have hsum : ∑ k ∈ Finset.range n, I ^ k * hankelA ν k * cexp (-(k : ℂ) * (u + π * I)) =
        ∑ k ∈ Finset.range n, (-I) ^ k * hankelA ν k * cexp (-(k : ℂ) * u) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cexp_neg_mul_add_pi, neg_pow I k]; ring
    rw [hsum, show (u + π * I).re = w.re by rw [← hu] ]
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)

/-- **DLMF 10.17.6** (normalized form): in `−2π + δ ≤ ph z ≤ π − δ`,
`√(πz/2) e^{iω} H⁽²⁾_ν(z) = ∑_{k<n} (−i)ᵏ a_k(ν) z^{−k} + O(|z|^{−n})`. -/
theorem hankelH2_expansion (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -2 * π + δ ≤ w.im → w.im ≤ π - δ → R ≤ w.re →
      ‖hankNorm2L ν w - ∑ k ∈ Finset.range n, (-I) ^ k * hankelA ν k * cexp (-(k : ℂ) * w)‖ ≤
        C * Real.exp (-(n * w.re)) := by
  have hπ := Real.pi_pos
  obtain ⟨C1, R1, hR1, h1⟩ := exists_bound_of_isBigODLMF (hankelH1_expansion_principal ν hδ hδ' n)
  obtain ⟨C2, R2, hR2, h2⟩ := exists_bound_of_isBigODLMF (hankelH2_expansion_principal ν hδ hδ' n)
  refine ⟨max C1 C2, max (Real.log R1) (Real.log R2), fun w hlo hhi hre => ?_⟩
  have hE : 0 ≤ Real.exp (-(n * w.re)) := (Real.exp_pos _).le
  rcases le_or_gt (-π + δ) w.im with hw | hw
  · have hz := h2 (cexp w) ⟨by rw [arg_cexp (by linarith) (by linarith)]; exact hw,
      by rw [arg_cexp (by linarith) (by linarith)]; exact hhi⟩ (by
        rw [Complex.norm_exp]
        calc R2 = Real.exp (Real.log R2) := (Real.exp_log hR2).symm
          _ ≤ Real.exp w.re := Real.exp_le_exp.2 ((le_max_right _ _).trans hre))
    rw [hankNorm2L_eq (by linarith) (by linarith)]
    simp only [cexp_zpow_neg] at hz
    rw [norm_cexp_zpow] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
  · set u := w + π * I
    have hu : w = u - π * I := by simp [u]
    have huim : u.im = w.im + π := by simp [u]
    have hure : u.re = w.re := by simp [u]
    have hz := h1 (cexp u) ⟨by rw [arg_cexp (by linarith) (by linarith)]; linarith,
      by rw [arg_cexp (by linarith) (by linarith)]; linarith⟩ (by
        rw [Complex.norm_exp, hure]
        calc R1 = Real.exp (Real.log R1) := (Real.exp_log hR1).symm
          _ ≤ Real.exp w.re := Real.exp_le_exp.2 ((le_max_left _ _).trans hre))
    rw [hu, hankNorm2L_sub_pi, hankNorm1L_eq (by linarith) (by linarith)]
    simp only [cexp_zpow_neg] at hz
    rw [norm_cexp_zpow, hure] at hz
    have hsum : ∑ k ∈ Finset.range n, (-I) ^ k * hankelA ν k * cexp (-(k : ℂ) * (u - π * I)) =
        ∑ k ∈ Finset.range n, I ^ k * hankelA ν k * cexp (-(k : ℂ) * u) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cexp_neg_mul_sub_pi, neg_pow I k]; ring_nf; rw [mul_comm k 2, pow_mul]; norm_num
    rw [hsum, show (u - π * I).re = w.re by rw [← hu] ]
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)


theorem hankelH1L_eq_norm (ν w : ℂ) :
    hankelH1L ν w = ((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (I * hankelOmega ν (cexp w)) *
      hankNorm1L ν w := by
  have hc := sqrt_pi_half_mul_sqrt_two_div_pi
  have e1 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add]; simp
  have e2 : cexp (I * hankelOmega ν (cexp w)) * cexp (-(I * hankelOmega ν (cexp w))) = 1 := by
    rw [← Complex.exp_add]; simp
  calc hankelH1L ν w = (((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ)) *
        (cexp (-(w / 2)) * cexp (w / 2)) *
        (cexp (I * hankelOmega ν (cexp w)) * cexp (-(I * hankelOmega ν (cexp w)))) *
        hankelH1L ν w := by rw [hc, e1, e2]; ring
    _ = _ := by unfold hankNorm1L; ring

theorem hankelH2L_eq_norm (ν w : ℂ) :
    hankelH2L ν w = ((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-(I * hankelOmega ν (cexp w))) *
      hankNorm2L ν w := by
  have hc := sqrt_pi_half_mul_sqrt_two_div_pi
  have e1 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add]; simp
  have e2 : cexp (-(I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc hankelH2L ν w = (((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ)) *
        (cexp (-(w / 2)) * cexp (w / 2)) *
        (cexp (-(I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w))) *
        hankelH2L ν w := by rw [hc, e1, e2]; ring
    _ = _ := by unfold hankNorm2L; ring

/-- **DLMF 10.17.5**: as `z → ∞` in `−π + δ ≤ ph z ≤ 2π − δ` (`z = eʷ`, so `z^{1/2} = e^{w/2}` as in
10.17.7 and `(2/(πz))^{1/2} = √(2/π) e^{−w/2}`),
`H⁽¹⁾_ν(z) = (2/(πz))^{1/2} e^{iω} (∑_{k<n} iᵏ a_k(ν)/zᵏ + ρ)` with `|ρ| ≤ C|z|^{−n}`. -/
theorem dlmf_10_17_5 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -π + δ ≤ w.im → w.im ≤ 2 * π - δ → R ≤ w.re → ∃ ρ : ℂ,
      ‖ρ‖ ≤ C * Real.exp (-(n * w.re)) ∧
      hankelH1L ν w = ((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (I * hankelOmega ν (cexp w)) *
        (∑ k ∈ Finset.range n, I ^ k * hankelA ν k * cexp (-(k : ℂ) * w) + ρ) := by
  obtain ⟨C, R, h⟩ := hankelH1_expansion ν hδ hδ' n
  exact ⟨C, R, fun w h1 h2 h3 => ⟨_, h w h1 h2 h3, by rw [hankelH1L_eq_norm]; ring⟩⟩

/-- **DLMF 10.17.6**: as `z → ∞` in `−2π + δ ≤ ph z ≤ π − δ`,
`H⁽²⁾_ν(z) = (2/(πz))^{1/2} e^{−iω} (∑_{k<n} (−i)ᵏ a_k(ν)/zᵏ + ρ)` with `|ρ| ≤ C|z|^{−n}`. -/
theorem dlmf_10_17_6 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -2 * π + δ ≤ w.im → w.im ≤ π - δ → R ≤ w.re → ∃ ρ : ℂ,
      ‖ρ‖ ≤ C * Real.exp (-(n * w.re)) ∧
      hankelH2L ν w = ((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-(I * hankelOmega ν (cexp w))) *
        (∑ k ∈ Finset.range n, (-I) ^ k * hankelA ν k * cexp (-(k : ℂ) * w) + ρ) := by
  obtain ⟨C, R, h⟩ := hankelH2_expansion ν hδ hδ' n
  exact ⟨C, R, fun w h1 h2 h3 => ⟨_, h w h1 h2 h3, by rw [hankelH2L_eq_norm]; ring⟩⟩

/-- **DLMF 10.2.5** (deferred from §10.2): `H⁽¹⁾_ν(z) ∼ (2/(πz))^{1/2} e^{i(z − νπ/2 − π/4)}` as
`z → ∞` in `−π + δ ≤ ph z ≤ 2π − δ`: the normalized quotient is `1 + O(1/z)`. -/
theorem dlmf_10_2_5 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C R : ℝ, ∀ w : ℂ, -π + δ ≤ w.im → w.im ≤ 2 * π - δ → R ≤ w.re →
      ‖hankNorm1L ν w - 1‖ ≤ C * Real.exp (-w.re) := by
  obtain ⟨C, R, h⟩ := hankelH1_expansion ν hδ hδ' 1
  refine ⟨C, R, fun w h1 h2 h3 => ?_⟩
  have := h w h1 h2 h3
  simpa [hankelA_zero] using this

/-- **DLMF 10.2.6** (deferred from §10.2): `H⁽²⁾_ν(z) ∼ (2/(πz))^{1/2} e^{−i(z − νπ/2 − π/4)}` as
`z → ∞` in `−2π + δ ≤ ph z ≤ π − δ`. -/
theorem dlmf_10_2_6 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C R : ℝ, ∀ w : ℂ, -2 * π + δ ≤ w.im → w.im ≤ π - δ → R ≤ w.re →
      ‖hankNorm2L ν w - 1‖ ≤ C * Real.exp (-w.re) := by
  obtain ⟨C, R, h⟩ := hankelH2_expansion ν hδ hδ' 1
  refine ⟨C, R, fun w h1 h2 h3 => ?_⟩
  have := h w h1 h2 h3
  simpa [hankelA_zero] using this

end Azurite.DLMF
