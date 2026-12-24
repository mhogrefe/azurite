/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22TripH
public import Azurite.Texts.DLMF.Chapter10.Section22TripHeron

@[expose] public section

/-!
# DLMF §10.22(iv): 10.22.75

The boundary value `ζ → a` of `∫₀^∞ t^{1+ν}H^{(1)}_ν(ζt)J_ν(bt)J_ν(ct)dt` (`tripHR_value`), and
`Y_ν = (H^{(1)}_ν − H^{(2)}_ν)/(2i)` with `H^{(2)}_ν(at) = conj H^{(1)}_{ν̄}(at)`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

theorem cpow_of_im_neg {w : ℂ} (h : w.im < 0) (e : ℂ) :
    w ^ e = cexp (-(π * I * e)) * (-w) ^ e := by
  have hw : w ≠ 0 := by intro e; rw [e, zero_im] at h; exact lt_irrefl _ h
  have hlog : log (-w) = log w + π * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring
  rw [cpow_def_of_ne_zero hw, cpow_def_of_ne_zero (neg_ne_zero.2 hw), hlog, ← Complex.exp_add]
  congr 1; ring

theorem tendsto_ray_factor_lt {a r : ℝ} (h : a ^ 2 < r ^ 2) (e : ℂ) :
    Tendsto (fun ε => ((-I * sonineRay a ε) ^ 2 + (r : ℂ) ^ 2) ^ e) (𝓝[>] 0)
      (𝓝 (((r ^ 2 - a ^ 2 : ℝ) : ℂ) ^ e)) := by
  have hv : (-I * (a : ℂ)) ^ 2 + (r : ℂ) ^ 2 = ((r ^ 2 - a ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, neg_sq, I_sq]; push_cast; ring
  have hc : ContinuousAt (fun ζ : ℂ => ((-I * ζ) ^ 2 + (r : ℂ) ^ 2) ^ e) (a : ℂ) :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const (by
      rw [hv]; exact Complex.ofReal_mem_slitPlane.2 (by linarith))
  have := hc.tendsto.comp (tendsto_ray (a := a))
  rwa [hv] at this

theorem tendsto_ray_factor_gt {a r : ℝ} (ha : 0 < a) (h : r ^ 2 < a ^ 2) (e : ℂ) :
    Tendsto (fun ε => ((-I * sonineRay a ε) ^ 2 + (r : ℂ) ^ 2) ^ e) (𝓝[>] 0)
      (𝓝 (cexp (-(π * I * e)) * ((a ^ 2 - r ^ 2 : ℝ) : ℂ) ^ e)) := by
  have hv : -((-I * (a : ℂ)) ^ 2 + (r : ℂ) ^ 2) = ((a ^ 2 - r ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, neg_sq, I_sq]; push_cast; ring
  have hc : ContinuousAt (fun ζ : ℂ => (-((-I * ζ) ^ 2 + (r : ℂ) ^ 2)) ^ e) (a : ℂ) :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const (by
      rw [hv]; exact Complex.ofReal_mem_slitPlane.2 (by linarith))
  have h1 := (hc.tendsto.comp (tendsto_ray (a := a))).const_mul (cexp (-(π * I * e)))
  rw [hv] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  refine (cpow_of_im_neg ?_ e).symm
  rw [mul_pow, neg_sq, I_sq, sonineRay_sq, ← ofReal_pow r]
  have : (-1 * (((a ^ 2 * (1 - ε ^ 2) : ℝ) : ℂ) + ((2 * a ^ 2 * ε : ℝ) : ℂ) * I) +
      ((r ^ 2 : ℝ) : ℂ)).im = -(2 * a ^ 2 * ε) := by
    simp only [add_im, mul_im, neg_im, neg_re, one_re, one_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [this]
  have : 0 < 2 * a ^ 2 * ε := by positivity
  linarith

/-- The regularized value at `ζ = a`, from the limits of the two factors. -/
theorem tripHR_value {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) {ν : ℂ} (hν : -(1 / 2) < ν.re) (hν2 : ν.re < 1 / 2) {P Q : ℂ}
    (hP : Tendsto (fun ε => ((-I * sonineRay a ε) ^ 2 + ((b + c : ℝ) : ℂ) ^ 2) ^ (-ν - 1 / 2)) (𝓝[>] 0)
      (𝓝 P))
    (hQ : Tendsto (fun ε => ((-I * sonineRay a ε) ^ 2 + ((b - c : ℝ) : ℂ) ^ 2) ^ (-ν - 1 / 2)) (𝓝[>] 0)
      (𝓝 Q)) :
    tripHR b c ν a = 2 / (π * I) * cexp (-(ν * π * I)) * (tripD b c ν * (a : ℂ) ^ ν * P * Q) := by
  have hL := tendsto_tripHR_ray ha hb hc h1 h2 hν hν2
  have hz : Tendsto (fun ε => (-I * sonineRay a ε) ^ ν) (𝓝[>] 0)
      (𝓝 ((a : ℂ) ^ ν * cexp (-(ν * π * I / 2)))) := by
    have hc : ContinuousAt (fun ζ : ℂ => (-I * ζ) ^ ν) (a : ℂ) :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (by
        rw [mem_slitPlane_iff]; right; simp [ha.ne'])
    have h3 := hc.tendsto.comp (tendsto_ray (a := a))
    rwa [mul_comm (-I) (a : ℂ), ofReal_pos_mul_cpow ha, neg_I_cpow] at h3
  have hR := (((hz.const_mul (tripD b c ν)).mul hP).mul hQ).const_mul
    (2 / (π * I) * cexp (-(ν * π * I / 2)))
  have he : cexp (-(ν * π * I)) = cexp (-(ν * π * I / 2)) * cexp (-(ν * π * I / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [tendsto_nhds_unique hL (hR.congr' ?_), he]
  · ring
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  obtain ⟨i1, i2⟩ := integral_tripH_upper hb hc hν (ζ := sonineRay a ε)
    (by rw [sonineRay_im]; exact mul_pos ha hε.1)
  have h4 := tendsto_nhds_unique (tendsto_tripHR ha hb hc h1 h2 hν hν2 ⟨hε.1.le, hε.2.le⟩)
    (intervalIntegral_tendsto_integral_Ioi 0 i1 tendsto_id)
  rw [h4, i2, tripHv, tripKv]

/-! ### Conjugation -/

theorem conj_besselJ_ofReal {x : ℝ} (hx : 0 < x) (e : ℂ) :
    conj (besselJ (conj e) (x : ℂ)) = besselJ e x := by
  have h1 := conj_hankelH1_ofReal hx e
  have h2 := conj_hankelH1_ofReal hx (conj e)
  rw [conj_conj] at h2
  have h3 : conj (hankelH2 (conj e) (x : ℂ)) = hankelH1 e x := by rw [← h2, conj_conj]
  rw [dlmf_10_4_4_J (conj e), dlmf_10_4_4_J e, map_mul, map_add, h1, h3]
  simp only [map_div₀, map_one, map_ofNat]; ring

theorem conj_tripHf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ν : ℂ) {t : ℝ} (ht : 0 < t) :
    conj (tripHf b c (conj ν) a t) =
      (t : ℂ) ^ (1 + ν) * (hankelH2 ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t)) := by
  have e1 : conj ((t : ℂ) ^ (1 + conj ν)) = (t : ℂ) ^ (1 + ν) := by
    rw [← conj_ofReal_cpow ht (1 + ν)]; simp
  have e2 := conj_hankelH1_ofReal (mul_pos ha ht) ν
  have e3 := conj_besselJ_ofReal (mul_pos hb ht) ν
  have e4 := conj_besselJ_ofReal (mul_pos hc ht) ν
  rw [ofReal_mul] at e2 e3 e4
  rw [tripHf, map_mul, map_mul, map_mul, e1, e2, e3, e4]

theorem integrableOn_tripHf_Ioc {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {ν : ℂ}
    (hν : -(1 / 2) < ν.re) (R : ℝ) : IntegrableOn (tripHf b c ν a) (Ioc 0 R) := by
  obtain ⟨g, hg, hgb⟩ := exists_tripHf_dom ha hb hc hν
  have hf := continuousOn_tripHf ha hb hc ν 0
  have hb' := hgb 0 ⟨le_rfl, zero_le_one⟩
  rw [sonineRay_zero] at hf hb'
  have i1 : IntegrableOn (tripHf b c ν a) (Ioc 0 1) :=
    hg.mono' ((hf.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc hb')
  have i2 : IntegrableOn (tripHf b c ν a) (Icc 1 R) :=
    (hf.mono fun t (ht : t ∈ Icc 1 R) => one_pos.trans_le ht.1).integrableOn_Icc
  refine (i1.union i2).mono_set fun t ht => ?_
  rcases le_total t 1 with h | h
  · exact Or.inl ⟨ht.1, h⟩
  · exact Or.inr ⟨h, ht.2⟩

/-- `∫₀^R t^{1+ν}Y_νJ_νJ_ν dt` converges to `(V(ν) − conj V(ν̄))/(2i)`, `V` the `H^{(1)}` value. -/
theorem tendsto_tripY {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) {ν : ℂ} (hν : -(1 / 2) < ν.re) (hν2 : ν.re < 1 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselY ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 + ν)) atTop
      (𝓝 ((tripHR b c ν a - conj (tripHR b c (conj ν) a)) / (2 * I))) := by
  have hν' : -(1 / 2) < (conj ν).re := by rwa [conj_re]
  have hν2' : (conj ν).re < 1 / 2 := by rwa [conj_re]
  have l1 := tendsto_tripHR ha hb hc h1 h2 hν hν2 (ε := 0) ⟨le_rfl, zero_le_one⟩
  have l2 := tendsto_tripHR ha hb hc h1 h2 hν' hν2' (ε := 0) ⟨le_rfl, zero_le_one⟩
  rw [sonineRay_zero] at l1 l2
  have l3 := (Complex.continuous_conj.tendsto _).comp l2
  refine ((l1.sub l3).div_const (2 * I)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hi : IntegrableOn (fun t => conj (tripHf b c (conj ν) a t)) (Ioc 0 R) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrableOn_tripHf_Ioc ha hb hc hν' R)
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le hR, ← integral_conj, ← integral_sub
      (integrableOn_tripHf_Ioc ha hb hc hν R)
      hi, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  beta_reduce
  rw [conj_tripHf ha hb hc ν ht.1, tripHf, dlmf_10_4_3_H1, dlmf_10_4_3_H2]
  have := I_ne_zero
  field_simp; ring

/-! ### The constants -/

/-- `𝒟(ν)a^ν|X₁|^{−ν−½}|X₂|^{−ν−½}`. -/
noncomputable def tripMv (a b c X1 X2 : ℝ) (ν : ℂ) : ℂ :=
  tripD b c ν * (a : ℂ) ^ ν * (X1 : ℂ) ^ (-ν - 1 / 2) * (X2 : ℂ) ^ (-ν - 1 / 2)

theorem conj_tripMv {a b c X1 X2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : 0 < X1)
    (h2 : 0 < X2) (ν : ℂ) : conj (tripMv a b c X1 X2 (conj ν)) = tripMv a b c X1 X2 ν := by
  have e1 : ∀ {x : ℝ}, 0 < x → conj ((x : ℂ) ^ (-conj ν - 1 / 2)) = (x : ℂ) ^ (-ν - 1 / 2) :=
    fun {x} hx => by
      rw [← conj_ofReal_cpow hx (-ν - 1 / 2)]
      simp only [map_sub, map_neg, map_div₀, map_one, map_ofNat]
  have g1 : conj (Gamma (2 * conj ν + 1)) = Gamma (2 * ν + 1) := by
    rw [← Complex.Gamma_conj]; simp only [map_add, map_mul, map_ofNat, map_one, conj_conj]
  have g2 : conj (Gamma (conj ν + 1)) = Gamma (ν + 1) := by
    rw [← Complex.Gamma_conj]; simp only [map_add, map_mul, map_ofNat, map_one, conj_conj]
  rw [tripMv, tripMv, tripD, tripD]
  simp only [map_mul, map_div₀, e1 h1, e1 h2, g1, g2, conj_ofReal_cpow ha,
    conj_ofReal_cpow two_pos, conj_ofReal_cpow (mul_pos hb hc)]

theorem tripMv_eq {a b c X1 X2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : 0 < X1)
    (h2 : 0 < X2) (hX : X1 * X2 = -(16 * heronA a b c)) {ν : ℂ} (hν : -(1 / 2) < ν.re)
    (hν2 : ν.re < 1 / 2) :
    2 / π * Complex.cos (ν * π) * tripMv a b c X1 X2 ν =
      ((a * b * c : ℝ) : ℂ) ^ ν * ((-heronA a b c : ℝ) : ℂ) ^ (-ν - 1 / 2) /
        ((√π : ℝ) * 2 ^ (ν + 1) * Gamma (1 / 2 - ν)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hbc : 0 < b * c := mul_pos hb hc
  have hA : 0 < -heronA a b c := by have := mul_pos h1 h2; linarith
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  have g2 : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have g4 : Gamma (1 / 2 - ν) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [← hhalf, sub_re, ofReal_re]; linarith)
  have d1 : Gamma (ν + 1 / 2) * Gamma (ν + 1) =
      Gamma (2 * ν + 1) * ((2 : ℝ) : ℂ) ^ (-(2 * ν)) * ((√π : ℝ) : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_add_half (ν + 1 / 2)
    rw [show ν + 1 / 2 + 1 / 2 = ν + 1 by ring, show 2 * (ν + 1 / 2) = 2 * ν + 1 by ring,
      show 1 - (2 * ν + 1) = -(2 * ν) by ring] at h
    push_cast; exact h
  have d2 : Complex.cos (ν * π) * Gamma (ν + 1 / 2) * Gamma (1 / 2 - ν) = π := by
    have h := Complex.Gamma_mul_Gamma_one_sub (ν + 1 / 2)
    rw [show 1 - (ν + 1 / 2) = 1 / 2 - ν by ring, show (π : ℂ) * (ν + 1 / 2) = ν * π + π / 2 by ring,
      Complex.sin_add_pi_div_two] at h
    have hcos : Complex.cos (ν * π) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      exact mul_ne_zero (Gamma_ne_zero_of_re_pos (by
        rw [← hhalf, add_re, ofReal_re]; linarith)) g4 h
    rw [mul_assoc, h]; field_simp
  have hlog : Real.log X1 + Real.log X2 = 4 * Real.log 2 + Real.log (-heronA a b c) := by
    rw [← Real.log_mul h1.ne' h2.ne', hX, show -(16 * heronA a b c) = 2 ^ 4 * -heronA a b c by ring,
      Real.log_mul (by norm_num) hA.ne', Real.log_pow]; norm_num
  have key : 2 * (((2 : ℝ) : ℂ) ^ ν * ((b * c : ℝ) : ℂ) ^ ν * (a : ℂ) ^ ν * (X1 : ℂ) ^ (-ν - 1 / 2) *
      (X2 : ℂ) ^ (-ν - 1 / 2) * (((2 : ℝ) : ℂ) ^ (-(2 * ν)))⁻¹ * ((2 : ℝ) : ℂ) ^ (ν + 1)) =
      ((a * b * c : ℝ) : ℂ) ^ ν * ((-heronA a b c : ℝ) : ℂ) ^ (-ν - 1 / 2) := by
    have h2e : (2 : ℂ) = cexp (Real.log 2 : ℝ) := by
      rw [← ofReal_exp, Real.exp_log two_pos]; norm_num
    have hlogc : (Real.log X1 : ℂ) + Real.log X2 = 4 * Real.log 2 + Real.log (-heronA a b c) := by
      exact_mod_cast congrArg ofReal hlog
    rw [show a * b * c = a * (b * c) by ring]
    nth_rewrite 1 [h2e]
    rw [ofReal_cpow_exp two_pos, ofReal_cpow_exp two_pos, ofReal_cpow_exp two_pos, ofReal_cpow_exp hbc,
      ofReal_cpow_exp ha, ofReal_cpow_exp h1, ofReal_cpow_exp h2, ofReal_cpow_exp (mul_pos ha hbc),
      ofReal_cpow_exp hA, Real.log_mul ha.ne' hbc.ne', ← Complex.exp_neg]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-ν - 1 / 2) * hlogc
  have n1 := ofReal_cpow_ne two_pos (-(2 * ν))
  have n2 := ofReal_cpow_ne two_pos (ν + 1)
  rw [← key, tripMv, tripD, show (2 : ℂ) ^ (ν + 1) = ((2 : ℝ) : ℂ) ^ (ν + 1) by norm_num]
  generalize ((2 : ℝ) : ℂ) ^ (-(2 * ν)) = Y at *
  generalize ((2 : ℝ) : ℂ) ^ (ν + 1) = Y1 at *
  generalize ((2 : ℝ) : ℂ) ^ ν = Y2 at *
  generalize ((b * c : ℝ) : ℂ) ^ ν = Y3 at *
  generalize (a : ℂ) ^ ν = Y4 at *
  generalize (X1 : ℂ) ^ (-ν - 1 / 2) = Y5 at *
  generalize (X2 : ℂ) ^ (-ν - 1 / 2) = Y6 at *
  generalize Gamma (ν + 1 / 2) = G3 at *
  generalize Gamma (1 / 2 - ν) = G4 at *
  generalize Gamma (2 * ν + 1) = G1 at *
  generalize Gamma (ν + 1) = G2 at *
  generalize Complex.cos (ν * π) = C at *
  field_simp
  linear_combination (Y2 * Y3 * Y4 * Y5 * Y6) * (G2 * d2 - C * G4 * d1)

/-- **DLMF 10.22.75** (`|ν| < ½`; here `|ℜν| < ½`): `∫₀^∞ Y_ν(at)J_ν(bt)J_ν(ct)t^{1+ν}dt` is
`−(abc)^ν(−A)^{−ν−½}/(π^{½}2^{ν+1}Γ(½−ν))` for `0 < a < |b − c|`, `0` for `|b − c| < a < b + c`, and
`(abc)^ν(−A)^{−ν−½}/(π^{½}2^{ν+1}Γ(½−ν))` for `a > b + c` (limits of `∫₀^R`). -/
theorem dlmf_10_22_75 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {ν : ℂ}
    (hν : -(1 / 2) < ν.re) (hν2 : ν.re < 1 / 2) :
    (a < |b - c| → Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselY ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 + ν)) atTop
      (𝓝 (-(((a * b * c : ℝ) : ℂ) ^ ν * ((-heronA a b c : ℝ) : ℂ) ^ (-ν - 1 / 2) /
        ((√π : ℝ) * 2 ^ (ν + 1) * Gamma (1 / 2 - ν)))))) ∧
    (|b - c| < a → a < b + c → Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselY ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 + ν)) atTop
      (𝓝 0)) ∧
    (b + c < a → Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselY ν (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 + ν)) atTop
      (𝓝 (((a * b * c : ℝ) : ℂ) ^ ν * ((-heronA a b c : ℝ) : ℂ) ^ (-ν - 1 / 2) /
        ((√π : ℝ) * 2 ^ (ν + 1) * Gamma (1 / 2 - ν))))) := by
  have hbc : |b - c| < b + c := by rw [abs_lt]; constructor <;> linarith
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hν' : -(1 / 2) < (conj ν).re := by rwa [conj_re]
  have hν2' : (conj ν).re < 1 / 2 := by rwa [conj_re]
  have q1 : ∀ {x y : ℝ}, 0 < x → 0 < y → x < y → x ^ 2 < y ^ 2 := fun hx hy h => by nlinarith
  have hsq : |b - c| ^ 2 = (b - c) ^ 2 := sq_abs _
  -- `e^{−πi(−ν−½)} = ie^{νπi}`
  have hph : ∀ ν : ℂ, cexp (-(π * I * (-ν - 1 / 2))) = I * cexp (ν * π * I) := fun ν => by
    rw [show -((π : ℂ) * I * (-ν - 1 / 2)) = π / 2 * I + ν * π * I by ring, Complex.exp_add,
      cexp_pi_div_two_mul_I]
  have hexp : ∀ ν : ℂ, cexp (-(ν * π * I)) * cexp (ν * π * I) = 1 := fun ν => by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hc1 : conj (cexp (-(conj ν * π * I))) = cexp (ν * π * I) := by
    rw [← Complex.exp_conj]; simp
  have hc2 : conj (cexp (conj ν * π * I)) = cexp (-(ν * π * I)) := by
    rw [← Complex.exp_conj]; simp
  have hcos : 2 * Complex.cos (ν * π) = cexp (ν * π * I) + cexp (-(ν * π * I)) := by
    rw [Complex.cos, neg_mul]; ring
  have hA := heronA_eq a b c
  have hi : 2 / (π * I) / (2 * I) = -(1 / (π : ℂ)) := by
    rw [div_div, show (π : ℂ) * I * (2 * I) = 2 * π * I ^ 2 by ring, I_sq]; field_simp
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · have s1 : a ^ 2 < (b - c) ^ 2 := by rw [← hsq]; exact q1 ha (ha.trans h) h
    have s2 : a ^ 2 < (b + c) ^ 2 := q1 ha (by positivity) (h.trans hbc)
    have hv : ∀ ν : ℂ, -(1 / 2) < ν.re → ν.re < 1 / 2 → tripHR b c ν a =
        2 / (π * I) * cexp (-(ν * π * I)) *
          tripMv a b c ((b + c) ^ 2 - a ^ 2) ((b - c) ^ 2 - a ^ 2) ν := fun ν h1 h2 =>
      tripHR_value ha hb hc (h.trans hbc).ne h.ne h1 h2 (tendsto_ray_factor_lt s2 _)
        (tendsto_ray_factor_lt s1 _)
    have p1 : 0 < (b + c) ^ 2 - a ^ 2 := by linarith
    have p2 : 0 < (b - c) ^ 2 - a ^ 2 := by linarith
    have hT := tendsto_tripY ha hb hc (h.trans hbc).ne h.ne hν hν2
    rw [hv ν hν hν2, hv _ hν' hν2', map_mul, map_mul, conj_tripMv ha hb hc p1 p2, hc1] at hT
    rw [← tripMv_eq ha hb hc p1 p2 (by linear_combination hA) hν hν2]
    convert hT using 2
    simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
    generalize tripMv _ _ _ _ _ ν = M
    calc _ = -(1 / π) * (2 * Complex.cos (ν * π)) * M := by ring
      _ = 2 / (π * I) / (2 * I) * (cexp (ν * π * I) + cexp (-(ν * π * I))) * M := by rw [hcos, hi]
      _ = _ := by rw [mul_neg, div_neg]; ring
  · have s1 : (b - c) ^ 2 < a ^ 2 := by
      rw [← hsq]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    have s2 : a ^ 2 < (b + c) ^ 2 := q1 ha (by positivity) h'
    have hv : ∀ ν : ℂ, -(1 / 2) < ν.re → ν.re < 1 / 2 → tripHR b c ν a =
        2 / π * tripMv a b c ((b + c) ^ 2 - a ^ 2) (a ^ 2 - (b - c) ^ 2) ν := fun ν h1 h2 => by
      rw [tripHR_value ha hb hc h'.ne h.ne' h1 h2 (tendsto_ray_factor_lt s2 _)
        (tendsto_ray_factor_gt ha s1 _), hph, tripMv]
      calc _ = (cexp (-(ν * π * I)) * cexp (ν * π * I)) * (2 / (π * I) * I) * (tripD b c ν *
            (a : ℂ) ^ ν * (((b + c) ^ 2 - a ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2) *
              ((a ^ 2 - (b - c) ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2)) := by ring
        _ = _ := by rw [hexp]; field_simp
    have p1 : 0 < (b + c) ^ 2 - a ^ 2 := by linarith
    have p2 : 0 < a ^ 2 - (b - c) ^ 2 := by linarith
    have hT := tendsto_tripY ha hb hc h'.ne h.ne' hν hν2
    rw [hv ν hν hν2, hv _ hν' hν2', map_mul, conj_tripMv ha hb hc p1 p2] at hT
    convert hT using 2
    simp only [map_div₀, map_ofNat, conj_ofReal, sub_self, zero_div]
  · have h0 : |b - c| < a := hbc.trans h
    have s1 : (b - c) ^ 2 < a ^ 2 := by
      rw [← hsq]; exact pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
    have s2 : (b + c) ^ 2 < a ^ 2 := q1 (by positivity) ha h
    have hv : ∀ ν : ℂ, -(1 / 2) < ν.re → ν.re < 1 / 2 → tripHR b c ν a =
        -(2 / (π * I)) * cexp (ν * π * I) *
          tripMv a b c (a ^ 2 - (b + c) ^ 2) (a ^ 2 - (b - c) ^ 2) ν := fun ν h1 h2 => by
      rw [tripHR_value ha hb hc h.ne' h0.ne' h1 h2 (tendsto_ray_factor_gt ha s2 _)
        (tendsto_ray_factor_gt ha s1 _), hph, tripMv]
      calc _ = (cexp (-(ν * π * I)) * cexp (ν * π * I)) * (I ^ 2 * (2 / (π * I))) *
            cexp (ν * π * I) * (tripD b c ν *
            (a : ℂ) ^ ν * ((a ^ 2 - (b + c) ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2) *
              ((a ^ 2 - (b - c) ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2)) := by ring
        _ = _ := by rw [hexp, I_sq]; ring
    have p1 : 0 < a ^ 2 - (b + c) ^ 2 := by linarith
    have p2 : 0 < a ^ 2 - (b - c) ^ 2 := by linarith
    have hT := tendsto_tripY ha hb hc h.ne' h0.ne' hν hν2
    rw [hv ν hν hν2, hv _ hν' hν2', map_mul, map_mul, conj_tripMv ha hb hc p1 p2, hc2] at hT
    rw [← tripMv_eq ha hb hc p1 p2 (by linear_combination hA) hν hν2]
    convert hT using 2
    simp only [map_div₀, map_neg, map_mul, map_ofNat, conj_ofReal, conj_I]
    generalize tripMv _ _ _ _ _ ν = M
    calc _ = -(-(1 / π)) * (2 * Complex.cos (ν * π)) * M := by ring
      _ = -(2 / (π * I) / (2 * I)) * (cexp (ν * π * I) + cexp (-(ν * π * I))) * M := by
        rw [hcos, hi]
      _ = _ := by rw [mul_neg, div_neg]; ring

end Azurite.DLMF
