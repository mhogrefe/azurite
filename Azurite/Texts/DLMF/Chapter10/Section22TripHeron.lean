/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Trip
public import Azurite.Texts.DLMF.Chapter10.Section16
public import Azurite.Texts.DLMF.Chapter4.Section26

@[expose] public section

/-!
# DLMF §10.22(iv): 10.22.73 and 10.22.74

**10.22.74** is `μ = ν` in the values of `tripJ`; for `A = 0`, `ℜν > ½` it follows by continuity in
`a`. For `A = 0`, `ν = ½` the integral is half of the `A > 0` expression, not `0`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### DLMF 10.22.73 and 10.22.74 -/

/-- **DLMF 10.22.73**: `A = s(s−a)(s−b)(s−c)`, `s = ½(a+b+c)`. -/
noncomputable def heronA (a b c : ℝ) : ℝ :=
  1 / 2 * (a + b + c) * (1 / 2 * (a + b + c) - a) * (1 / 2 * (a + b + c) - b) *
    (1 / 2 * (a + b + c) - c)

theorem heronA_eq (a b c : ℝ) :
    16 * heronA a b c = ((b + c) ^ 2 - a ^ 2) * (a ^ 2 - (b - c) ^ 2) := by
  unfold heronA; ring

theorem heronA_eq_tripU {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    heronA a b c = (b * c) ^ 2 * ((1 + tripU a b c) * (1 - tripU a b c)) / 4 := by
  unfold heronA tripU; field_simp; ring

theorem sq_lt_abs_iff {a b c : ℝ} (ha : 0 < a) : a ^ 2 < (b - c) ^ 2 ↔ a < |b - c| := by
  rw [sq_lt_sq, abs_of_pos ha]

theorem heronA_pos_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < heronA a b c ↔ |b - c| < a ∧ a < b + c := by
  have e := heronA_eq a b c
  have hbc : (b - c) ^ 2 < (b + c) ^ 2 := by nlinarith [mul_pos hb hc]
  have e1 : (b - c) ^ 2 < a ^ 2 ↔ |b - c| < a := by rw [sq_lt_sq, abs_of_pos ha]
  have e2 : a ^ 2 < (b + c) ^ 2 ↔ a < b + c := by
    rw [sq_lt_sq, abs_of_pos ha, abs_of_pos (by positivity)]
  rw [← e1, ← e2]
  constructor
  · intro h
    have h1 : 0 < ((b + c) ^ 2 - a ^ 2) * (a ^ 2 - (b - c) ^ 2) := by rw [← e]; linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with h2 | h2
    · exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · exfalso; linarith [h2.1, h2.2]
  · intro h
    have := mul_pos (sub_pos.2 h.2) (sub_pos.2 h.1)
    linarith

/-- **DLMF 10.22.74**, `A > 0` (`ℜν > −½`): `∫₀^∞ J_ν(at)J_ν(bt)J_ν(ct)t^{1−ν}dt =
2^{ν−1}A^{ν−½}/(π^{½}(abc)^νΓ(ν+½))` (limit of `∫₀^R`). -/
theorem dlmf_10_22_74_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < heronA a b c) {ν : ℂ} (hν : -(1 / 2) < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselJ ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 - ν)) atTop
      (𝓝 (2 ^ (ν - 1) * (heronA a b c : ℂ) ^ (ν - 1 / 2) /
        ((√π : ℝ) * ((a * b * c : ℝ) : ℂ) ^ ν * Gamma (ν + 1 / 2)))) := by
  obtain ⟨h1, h2⟩ := (heronA_pos_iff ha hb hc).1 hA
  obtain ⟨u1, u2⟩ := tripU_mid hb hc h1 h2
  have hbc : 0 < b * c := mul_pos hb hc
  have hν' : 0 < (ν + 1 / 2).re := by
    rw [show (ν + 1 / 2 : ℂ) = ν + ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]; linarith
  have h := tendsto_tripJ ha hb hc h2.ne h1.ne' hν (by linarith : -1 < ν.re)
  rw [tripJ_mid hb hc h1 h2 hν (by linarith)] at h
  have hAu := heronA_eq_tripU (a := a) hb hc
  set u := tripU a b c with hu
  have p1 : 0 < 1 + u := by linarith
  have p2 : 0 < 1 - (1 + u) / 2 := by linarith
  have hx : ‖(((1 + u) / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hlog : Real.log (heronA a b c) = 2 * Real.log (b * c) + Real.log (1 + u) +
      Real.log (1 - (1 + u) / 2) - Real.log 2 := by
    rw [hAu, show (b * c) ^ 2 * ((1 + u) * (1 - u)) / 4 =
      (b * c) ^ 2 * (1 + u) * (1 - (1 + u) / 2) / 2 by ring, Real.log_div (by positivity)
      two_ne_zero, Real.log_mul (by positivity) p2.ne', Real.log_mul (by positivity) p1.ne',
      Real.log_pow]; push_cast; ring
  have hs2 : ((√(2 * π) : ℝ) : ℂ)⁻¹ = cexp (-(Real.log 2 * (1 / 2))) * ((√π : ℝ) : ℂ)⁻¹ := by
    rw [Real.sqrt_mul two_pos.le, ofReal_mul, mul_inv, Complex.exp_neg, Real.sqrt_eq_rpow 2,
      ofReal_cpow two_pos.le, ofReal_cpow_exp two_pos]; push_cast; rfl
  have h' := h.congr fun R => (intervalIntegral.integral_congr (g := fun t : ℝ =>
    besselJ ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 - ν))
      fun t _ => by simp only [tripJf]; ring)
  have key : ((2 : ℝ) : ℂ) ^ (ν - 1) * (heronA a b c : ℂ) ^ (ν - 1 / 2) *
      (((a * b * c : ℝ) : ℂ) ^ ν)⁻¹ = (a : ℂ) ^ (-ν) * ((b * c : ℝ) : ℂ) ^ (ν - 1) *
        cexp (-(Real.log 2 * (1 / 2))) * ((1 + u : ℝ) : ℂ) ^ (ν - 1 / 2) *
          ((1 - (1 + u) / 2 : ℝ) : ℂ) ^ (-(1 / 2 - ν)) := by
    rw [show a * b * c = a * (b * c) by ring, ofReal_cpow_exp two_pos, ofReal_cpow_exp hA,
      ofReal_cpow_exp (mul_pos ha hbc), ofReal_cpow_exp ha, ofReal_cpow_exp hbc, ofReal_cpow_exp p1,
      ofReal_cpow_exp p2, hlog, Real.log_mul ha.ne' hbc.ne', ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at key
  convert h' using 2
  rw [tripMid, ← hu, hypRegSeries_comm, hypRegSeries_cancel hν' _ hx, hs2,
    show (1 : ℂ) - (((1 + u) / 2 : ℝ) : ℂ) = ((1 - (1 + u) / 2 : ℝ) : ℂ) by push_cast; ring]
  linear_combination (((√π : ℝ) : ℂ)⁻¹ * (Gamma (ν + 1 / 2))⁻¹) * key

/-- **DLMF 10.22.74**, `A < 0` (`ℜν > −½`): the value is `0`. -/
theorem dlmf_10_22_74_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : heronA a b c < 0) {ν : ℂ} (hν : -(1 / 2) < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselJ ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 - ν)) atTop
      (𝓝 0) := by
  have e := heronA_eq a b c
  have hbc : |b - c| < b + c := by rw [abs_lt]; constructor <;> linarith
  have hne : a ≠ b + c ∧ a ≠ |b - c| := by
    constructor
    · rintro rfl; rw [sub_self, zero_mul] at e; linarith
    · intro h; rw [show a ^ 2 = (b - c) ^ 2 by rw [h, sq_abs], sub_self, mul_zero] at e; linarith
  have h := tendsto_tripJ ha hb hc hne.1 hne.2 hν (by linarith : -1 < ν.re)
  have h0 : tripJ a b c ν ν = 0 := by
    rcases lt_or_gt_of_ne hne.2 with h1 | h1
    · exact tripJ_low ha hb hc h1 hν (by linarith)
    · have h2 : b + c < a := by
        by_contra h3; push Not at h3
        exact absurd ((heronA_pos_iff ha hb hc).2 ⟨h1, lt_of_le_of_ne h3 hne.1⟩) (by linarith)
      rw [tripJ_big hb hc h2 hν (by linarith), tripBig, sub_self, Gamma_zero]; simp
  rw [h0] at h
  refine h.congr fun R => ?_
  exact intervalIntegral.integral_congr fun t _ => by simp only [tripJf]; ring

theorem exists_norm_besselJ_neg_half {ν : ℂ} (hν : 0 ≤ ν.re) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y →
    ‖besselJ ν y‖ ≤ C * y ^ (-(1 / 2) : ℝ) := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := ((1 : ℝ) : ℂ))
    (by simp) (ρ := ‖ν‖) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform one_pos ‖ν‖
  refine ⟨A + B, by positivity, fun y hy => ?_⟩
  have hp : 0 < y ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hy _
  rcases le_total y 1 with h1 | h1
  · have h2 := hA ν le_rfl y hy h1
    rw [ofReal_one, one_mul] at h2
    have h3 : y ^ ν.re ≤ y ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hy h1 (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 hA0
    nlinarith
  · have h2 := hB ν le_rfl y h1
    rw [ofReal_one, one_mul] at h2
    nlinarith

/-- Absolute convergence and continuity in `a` for `ℜν > ½`. -/
theorem exists_tripJf_diag_dom {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {ν : ℂ} (hν : 1 / 2 < ν.re)
    {r : ℝ} (hr : 0 < r) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ a : ℝ, r ≤ a →
      ∀ t ∈ Ioi (0 : ℝ), ‖tripJf a b c ν ν t‖ ≤ g t := by
  have hν0 : 0 < ν.re := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_neg_half hν0.le
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_scaled_le_rpow hb (ν := ν) (by linarith)
  obtain ⟨E, hE0, hE⟩ := exists_norm_besselJ_bounded hν0
  set K := C * r ^ (-(1 / 2) : ℝ) with hK
  set K1 := K * B * E
  set K2 := K * (C * b ^ (-(1 / 2) : ℝ)) * (C * c ^ (-(1 / 2) : ℝ))
  have hk1 : 0 ≤ K1 := by positivity
  have hk2 : 0 ≤ K2 := by positivity
  refine ⟨fun t => (Ioc (0 : ℝ) 1).indicator (fun t => K1 * t ^ (1 / 2 : ℝ)) t +
    (Ioi (1 : ℝ)).indicator (fun t => K2 * t ^ (-ν.re - 1 / 2)) t, ?_, fun a ha t ht => ?_⟩
  · refine Integrable.integrableOn (Integrable.add ?_ ?_)
    · rw [integrable_indicator_iff measurableSet_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
    · rw [integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have ht0 : (0 : ℝ) < t := ht
  have ha0 : 0 < a := hr.trans_le ha
  have hp : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hs : ∀ {x : ℝ}, 0 < x → ‖besselJ ν (x * t)‖ ≤ C * x ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) :=
    fun {x} hx => by
      have := hC (x * t) (mul_pos hx ht0)
      rwa [ofReal_mul, Real.mul_rpow hx.le ht0.le, ← mul_assoc] at this
  have h1 : ‖besselJ ν (a * t)‖ ≤ K * t ^ (-(1 / 2) : ℝ) := by
    refine (hs ha0).trans ?_
    have : a ^ (-(1 / 2) : ℝ) ≤ r ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr ha (by norm_num)
    rw [hK]; gcongr
  rw [tripJf, norm_mul, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re]
  beta_reduce
  rcases le_or_gt t 1 with h | h
  · rw [indicator_of_mem (⟨ht0, h⟩ : t ∈ Ioc (0 : ℝ) 1), indicator_of_notMem (by simpa using h),
      add_zero]
    have h2 := hE (c * t) (by positivity)
    rw [ofReal_mul] at h2
    calc _ ≤ t ^ (1 - ν.re) * (K * t ^ (-(1 / 2) : ℝ) * (B * t ^ ν.re) * E) := by
          gcongr
          exact hB t ht0
      _ = K1 * (t ^ (1 - ν.re) * t ^ (-(1 / 2) : ℝ) * t ^ ν.re) := by ring
      _ = _ := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
  · rw [indicator_of_notMem (fun h' : t ∈ Ioc (0 : ℝ) 1 => absurd h'.2 (not_le.2 h)), indicator_of_mem (by exact h : t ∈ Ioi (1 : ℝ)), zero_add]
    calc _ ≤ t ^ (1 - ν.re) * (K * t ^ (-(1 / 2) : ℝ) *
          (C * b ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) *
            (C * c ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ))) := by
          gcongr
          · exact hs hb
          · exact hs hc
      _ = K2 * (t ^ (1 - ν.re) * t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
          ring
      _ = _ := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring

/-- **DLMF 10.22.74**, `A = 0`: the value is `0` when `ℜν > ½` (absolutely convergent). DLMF states
`0` for `A ≤ 0` and `ℜν > −½`; at `ν = ½`, `A = 0` see `dlmf_10_22_74_half`. -/
theorem dlmf_10_22_74_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : heronA a b c = 0) {ν : ℂ} (hν : 1 / 2 < ν.re) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) *
      (t : ℂ) ^ (1 - ν) = 0 := by
  have hbc : |b - c| < b + c := by rw [abs_lt]; constructor <;> linarith
  have hr : 0 < a / 2 := by positivity
  obtain ⟨g, hg, hgb⟩ := exists_tripJf_diag_dom hb hc hν hr
  have hc1 : ContinuousAt (fun x : ℝ => ∫ t in Ioi (0 : ℝ), tripJf x b c ν ν t) a := by
    refine continuousAt_of_dominated (bound := g) ?_ ?_ hg ?_
    · filter_upwards [lt_mem_nhds ha] with x hx
      exact (continuousOn_tripJf hx hb hc ν ν).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [lt_mem_nhds (by linarith : a / 2 < a)] with x hx
      exact ae_restrict_of_forall_mem measurableSet_Ioi (hgb x hx.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : ContinuousAt (fun x : ℝ => besselJ ν (t * x)) a :=
        (continuousOn_besselJ_scaled ν ht).continuousAt (Ioi_mem_nhds ha)
      have h2 : ContinuousAt (fun x : ℝ => besselJ ν (x * t)) a := by
        simpa only [mul_comm] using h1
      exact continuousAt_const.mul ((h2.mul continuousAt_const).mul continuousAt_const)
  -- values nearby
  have hval : ∀ x : ℝ, a / 2 ≤ x → heronA x b c < 0 →
      ∫ t in Ioi (0 : ℝ), tripJf x b c ν ν t = 0 := fun x hx hAx => by
    have hx0 : 0 < x := hr.trans_le hx
    have hi : IntegrableOn (tripJf x b c ν ν) (Ioi 0) :=
      hg.mono' ((continuousOn_tripJf hx0 hb hc ν ν).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi (hgb x hx))
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) ?_
    refine (dlmf_10_22_74_neg hx0 hb hc hAx (ν := ν) (by linarith)).congr fun R => ?_
    exact intervalIntegral.integral_congr fun t _ => by simp only [tripJf]; ring
  have hev : ∃ᶠ x in 𝓝 a, ∫ t in Ioi (0 : ℝ), tripJf x b c ν ν t = 0 := by
    have e0 := heronA_eq a b c
    rw [hA, mul_zero] at e0
    rcases mul_eq_zero.1 e0.symm with h | h
    · have hab : a = b + c := by
        have h2 : (b + c) ^ 2 = a ^ 2 := by linarith
        exact ((sq_eq_sq₀ (by positivity) ha.le).1 h2).symm
      have : ∃ᶠ x in 𝓝[>] a, ∫ t in Ioi (0 : ℝ), tripJf x b c ν ν t = 0 := by
        refine Eventually.frequently ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : a < x := hx
        refine hval x (by linarith) ?_
        have e1 := heronA_eq x b c
        have h3 : (b + c) ^ 2 < x ^ 2 := by rw [← hab]; nlinarith
        have h4 : (b - c) ^ 2 < x ^ 2 := by nlinarith [mul_pos hb hc]
        nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h4)]
      exact this.filter_mono nhdsWithin_le_nhds
    · have hab : a ^ 2 = (b - c) ^ 2 := by linarith
      have : ∃ᶠ x in 𝓝[<] a, ∫ t in Ioi (0 : ℝ), tripJf x b c ν ν t = 0 := by
        refine Eventually.frequently ?_
        filter_upwards [Ioo_mem_nhdsLT (by linarith : a / 2 < a)] with x hx
        refine hval x hx.1.le ?_
        have e1 := heronA_eq x b c
        have h3 : x ^ 2 < (b - c) ^ 2 := by rw [← hab]; nlinarith [hx.1, hx.2]
        have h4 : x ^ 2 < (b + c) ^ 2 := by nlinarith [mul_pos hb hc]
        nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h4)]
      exact this.filter_mono nhdsWithin_le_nhds
  have h0 : ∫ t in Ioi (0 : ℝ), tripJf a b c ν ν t = 0 := by
    by_contra hne
    exact hev ((hc1.eventually_ne hne).mono fun x hx => hx)
  rw [← h0]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [tripJf]; ring

/-- At `A = 0`, `ν = ½` the integral of 10.22.74 is `1/(2√(2πabc))`, half of the `A > 0` expression
(`= 1/√(2πabc)` at `ν = ½`), not `0`. -/
theorem dlmf_10_22_74_half {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselJ (1 / 2) ((b + c : ℝ) * t) * besselJ (1 / 2) (b * t) * besselJ (1 / 2) (c * t) *
          (t : ℂ) ^ (1 - 1 / 2 : ℂ)) atTop
      (𝓝 ((1 / (2 * √(2 * π * ((b + c) * b * c))) : ℝ) : ℂ)) := by
  have ha : 0 < b + c := by positivity
  have hπ := Real.pi_pos
  set N : ℝ := (b + c) * b * c with hN
  have hN0 : 0 < N := by positivity
  have hJ : ∀ {x t : ℝ}, 0 < x → 0 < t → besselJ (1 / 2) ((x : ℂ) * t) =
      ((√(2 / (π * (x * t))) * Real.sin (x * t) : ℝ) : ℂ) := fun {x t} hx ht => by
    have h1 := (dlmf_10_16_1 (z := (x : ℂ) * t) (ofReal_mul_ofReal_mem_slitPlane hx ht)).1
    rw [h1.1, h1.2, Real.sqrt_eq_rpow, ofReal_mul, ofReal_cpow (by positivity)]
    push_cast; rfl
  set k : ℝ := 2 / π * √(2 / π) / √N with hk
  have hI : ∀ t : ℝ, 0 < t → besselJ (1 / 2) ((b + c : ℝ) * t) * besselJ (1 / 2) (b * t) *
      besselJ (1 / 2) (c * t) * (t : ℂ) ^ (1 - 1 / 2 : ℂ) =
      ((k / 4 * (Real.sin (2 * c * t) / t + Real.sin (2 * b * t) / t -
        Real.sin (2 * (b + c) * t) / t) : ℝ) : ℂ) := fun t ht => by
    have e1 : (t : ℂ) ^ (1 - 1 / 2 : ℂ) = ((√t : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le]; congr 1; push_cast; norm_num
    rw [hJ ha ht, hJ hb ht, hJ hc ht, e1]
    simp only [← ofReal_mul]
    congr 1
    have e2 : √(2 / (π * ((b + c) * t))) * √(2 / (π * (b * t))) * √(2 / (π * (c * t))) * √t =
        k / t := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity),
        show 2 / (π * ((b + c) * t)) * (2 / (π * (b * t))) * (2 / (π * (c * t))) * t =
          (2 / π) ^ 2 * (2 / π) / N / t ^ 2 by rw [hN]; field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have e3 : Real.sin ((b + c) * t) * Real.sin (b * t) * Real.sin (c * t) =
        (Real.sin (2 * c * t) + Real.sin (2 * b * t) - Real.sin (2 * (b + c) * t)) / 4 := by
      rw [show 2 * c * t = 2 * (c * t) by ring, show 2 * b * t = 2 * (b * t) by ring,
        show 2 * (b + c) * t = 2 * (b * t + c * t) by ring,
        show (b + c) * t = b * t + c * t by ring, Real.sin_two_mul, Real.sin_two_mul,
        Real.sin_two_mul, Real.sin_add, Real.cos_add]
      linear_combination (1 / 2 * Real.sin (b * t) * Real.cos (b * t)) *
        Real.sin_sq_add_cos_sq (c * t) + (1 / 2 * Real.sin (c * t) * Real.cos (c * t)) *
        Real.sin_sq_add_cos_sq (b * t)
    calc _ = (√(2 / (π * ((b + c) * t))) * √(2 / (π * (b * t))) * √(2 / (π * (c * t))) * √t) *
          (Real.sin ((b + c) * t) * Real.sin (b * t) * Real.sin (c * t)) := by ring
      _ = _ := by rw [e2, e3]; ring
  have hint : ∀ m R : ℝ, IntervalIntegrable (fun t => Real.sin (m * t) / t) volume 0 R := fun m R => by
    have h1 : Continuous fun t : ℝ => m * Real.sinc (m * t) := by
      have := Real.continuous_sinc
      fun_prop
    refine (h1.intervalIntegrable 0 R).congr_ae ?_
    have h2 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    refine ae_restrict_of_ae (h2.mono fun t ht => ?_)
    beta_reduce
    by_cases hm : m = 0
    · simp [hm]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hm ht)]; field_simp
  have hlim : Tendsto (fun R : ℝ => k / 4 * ((∫ t in (0 : ℝ)..R, Real.sin (2 * c * t) / t) +
      (∫ t in (0 : ℝ)..R, Real.sin (2 * b * t) / t) -
        ∫ t in (0 : ℝ)..R, Real.sin (2 * (b + c) * t) / t)) atTop (𝓝 (k / 4 * (π / 2 + π / 2 - π / 2))) :=
    ((((dlmf_4_26_12 _).1 (by positivity)).add ((dlmf_4_26_12 _).1 (by positivity))).sub
      ((dlmf_4_26_12 _).1 (by positivity))).const_mul _
  have hv : k / 4 * (π / 2 + π / 2 - π / 2) = 1 / (2 * √(2 * π * N)) := by
    have e1 : √(2 / π) = 2 / √(2 * π) := by
      rw [show 2 / π = 2 ^ 2 / (2 * π) by field_simp, Real.sqrt_div (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hk, e1, Real.sqrt_mul (by positivity) N]; field_simp; norm_num
  rw [hv] at hlim
  refine ((continuous_ofReal.tendsto _).comp hlim).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_add (hint _ _) (hint _ _), ← intervalIntegral.integral_sub
    ((hint _ _).add (hint _ _)) (hint _ _), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le hR]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => (hI t ht.1).symm

end Azurite.DLMF
