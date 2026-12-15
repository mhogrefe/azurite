/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19
public import Azurite.Texts.DLMF.Chapter5.Section9

@[expose] public section

/-!
# DLMF §8.19(ix): inequalities for `Eₙ(x)`

For real `p` and `x > 0`, `genExpIntR p x = ∫_1^∞ e^{−xt} t^{−p} dt` is `E_p(x)`
(`genExpIntE_ofReal`, from 8.19.3), with `dE_p/dx = −E_{p−1}` and `p E_{p+1} + x E_p = e^{−x}`.

* `genExpIntR_sq_lt`: `E_p² < E_{p−1} E_{p+1}` for every real `p`, from
  `∫_1^∞ e^{−xt} t^{−p−1}(t − λ)² dt > 0`.
* **8.19.19–8.19.22** (`dlmf_8_19_19`, `dlmf_8_19_20`, `dlmf_8_19_21`, `dlmf_8_19_22`),
  `n = 1, 2, 3, …`, `x > 0`. In 8.19.21 the upper bound is in fact strict
  (`genExpIntR_upper`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `E_p(x) = ∫_1^∞ e^{−xt} t^{−p} dt` for real `p`, `x > 0`. -/
noncomputable def genExpIntR (p x : ℝ) : ℝ := ∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) * t ^ (-p)

theorem integrableOn_genExpIntR (p : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * t ^ (-p)) (Ioi 1) := by
  have hb := (integrableOn_rpow_mul_exp_neg_mul (s := max (-p) 0) (b := x)
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hx).mono_set
    (Ioi_subset_Ioi (zero_le_one' ℝ))
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt.mul
      (Real.continuousAt_rpow_const t (-p) (Or.inl ht0.ne'))).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)) (Real.exp_pos _).le

/-- The principal value `E_p(x)` at real `p`, `x > 0`. -/
theorem genExpIntE_ofReal (p : ℝ) {x : ℝ} (hx : 0 < x) :
    genExpIntE (p : ℂ) (x : ℂ) = (genExpIntR p x : ℂ) := by
  rw [dlmf_8_19_3 (p : ℂ) (by simpa using hx), genExpIntR, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  rw [← ofReal_cpow ht0.le, Real.rpow_neg ht0.le]
  push_cast
  rw [div_eq_mul_inv]

theorem hasDerivAt_genExpIntR (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (genExpIntR p) (-genExpIntR (p - 1) x) x := by
  have h := (dlmf_8_19_13 (p : ℂ) (ofReal_mem_slitPlane.2 hx)).real_of_complex
  have hv : (-genExpIntE ((p : ℂ) - 1) (x : ℂ)).re = -genExpIntR (p - 1) x := by
    rw [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring, genExpIntE_ofReal _ hx]
    simp
  rw [hv] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [genExpIntE_ofReal _ hy, ofReal_re]

/-- The recurrence 8.19.12 for real arguments. -/
theorem genExpIntR_rec (p : ℝ) {x : ℝ} (hx : 0 < x) :
    p * genExpIntR (p + 1) x + x * genExpIntR p x = Real.exp (-x) := by
  have h := dlmf_8_19_12 (p : ℂ) (ofReal_mem_slitPlane.2 hx)
  rw [show (p : ℂ) + 1 = ((p + 1 : ℝ) : ℂ) by push_cast; ring, genExpIntE_ofReal _ hx,
    genExpIntE_ofReal _ hx] at h
  exact_mod_cast h

theorem setIntegral_Ioi_pos {f : ℝ → ℝ} {a c : ℝ} (hf : IntegrableOn f (Ioi a))
    (h0 : ∀ t ∈ Ioi a, 0 ≤ f t) (hc : a ≤ c) (hpos : ∀ t ∈ Ioi c, 0 < f t) :
    0 < ∫ t in Ioi a, f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ h0)) hf]
  have hsub : Ioi c ⊆ Function.support f ∩ Ioi a := fun t ht =>
    ⟨(hpos t ht).ne', lt_of_le_of_lt hc ht⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsub)

theorem genExpIntR_pos (p : ℝ) {x : ℝ} (hx : 0 < x) : 0 < genExpIntR p x := by
  refine setIntegral_Ioi_pos (integrableOn_genExpIntR p hx) (fun t ht => ?_) le_rfl fun t ht => ?_
  · exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (lt_trans one_pos ht).le _)
  · exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (lt_trans one_pos ht) _)

/-- `E_{p+1}(x) < E_p(x)`. -/
theorem genExpIntR_succ_lt (p : ℝ) {x : ℝ} (hx : 0 < x) :
    genExpIntR (p + 1) x < genExpIntR p x := by
  have h1 := integrableOn_genExpIntR p hx
  have h2 := integrableOn_genExpIntR (p + 1) hx
  have hpos : 0 < ∫ t in Ioi (1 : ℝ), (Real.exp (-(x * t)) * t ^ (-p) -
      Real.exp (-(x * t)) * t ^ (-(p + 1))) := by
    have key : ∀ t ∈ Ioi (1 : ℝ), 0 < Real.exp (-(x * t)) * t ^ (-p) -
        Real.exp (-(x * t)) * t ^ (-(p + 1)) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      have e : t ^ (-(p + 1)) = t ^ (-p) / t := by
        rw [show -(p + 1) = -p - 1 by ring, Real.rpow_sub_one ht0.ne']
      have hlt : t ^ (-p) / t < t ^ (-p) := div_lt_self (Real.rpow_pos_of_pos ht0 _) ht
      rw [e, ← mul_sub]
      exact mul_pos (Real.exp_pos _) (by linarith)
    exact setIntegral_Ioi_pos (h1.sub h2) (fun t ht => (key t ht).le) le_rfl key
  rw [integral_sub (f := fun t : ℝ => Real.exp (-(x * t)) * t ^ (-p))
    (g := fun t : ℝ => Real.exp (-(x * t)) * t ^ (-(p + 1))) h1 h2] at hpos
  unfold genExpIntR
  linarith

/-- `E_{p−1} − 2λ E_p + λ² E_{p+1} > 0`: the integral of `e^{−xt} t^{−p−1}(t − λ)²`. -/
theorem genExpIntR_quad (p lam : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < genExpIntR (p - 1) x - 2 * lam * genExpIntR p x + lam ^ 2 * genExpIntR (p + 1) x := by
  have h0 := integrableOn_genExpIntR (p - 1) hx
  have h1 := integrableOn_genExpIntR p hx
  have h2 := integrableOn_genExpIntR (p + 1) hx
  have hint := (h0.sub (h1.const_mul (2 * lam))).add (h2.const_mul (lam ^ 2))
  have hval : ∫ t in Ioi (1 : ℝ), (Real.exp (-(x * t)) * t ^ (-(p - 1)) -
      2 * lam * (Real.exp (-(x * t)) * t ^ (-p)) +
      lam ^ 2 * (Real.exp (-(x * t)) * t ^ (-(p + 1)))) =
      genExpIntR (p - 1) x - 2 * lam * genExpIntR p x + lam ^ 2 * genExpIntR (p + 1) x := by
    rw [integral_add (f := fun t : ℝ => Real.exp (-(x * t)) * t ^ (-(p - 1)) -
        2 * lam * (Real.exp (-(x * t)) * t ^ (-p)))
        (g := fun t : ℝ => lam ^ 2 * (Real.exp (-(x * t)) * t ^ (-(p + 1))))
        (h0.sub (h1.const_mul (2 * lam))) (h2.const_mul (lam ^ 2)),
      integral_sub (f := fun t : ℝ => Real.exp (-(x * t)) * t ^ (-(p - 1)))
        (g := fun t : ℝ => 2 * lam * (Real.exp (-(x * t)) * t ^ (-p))) h0
        (h1.const_mul (2 * lam)), integral_const_mul, integral_const_mul]
    rfl
  rw [← hval]
  have key : ∀ t ∈ Ioi (1 : ℝ), Real.exp (-(x * t)) * t ^ (-(p - 1)) -
      2 * lam * (Real.exp (-(x * t)) * t ^ (-p)) +
      lam ^ 2 * (Real.exp (-(x * t)) * t ^ (-(p + 1))) =
      Real.exp (-(x * t)) * t ^ (-(p + 1)) * (t - lam) ^ 2 := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have e1 : t ^ (-(p - 1)) = t ^ (-(p + 1)) * t ^ 2 := by
      rw [show -(p - 1) = -(p + 1) + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast ht0.ne']
    have e2 : t ^ (-p) = t ^ (-(p + 1)) * t := by
      rw [show -p = -(p + 1) + 1 by ring, Real.rpow_add_one ht0.ne']
    rw [e1, e2]; ring
  refine setIntegral_Ioi_pos hint (fun t ht => ?_) (le_max_left 1 lam) fun t ht => ?_
  · rw [key t ht]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (lt_trans one_pos ht).le _)) (sq_nonneg _)
  · have ht1 : (1 : ℝ) < t := lt_of_le_of_lt (le_max_left 1 lam) ht
    have htl : lam < t := lt_of_le_of_lt (le_max_right 1 lam) ht
    rw [key t ht1]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (lt_trans one_pos ht1) _))
      (pow_pos (by linarith) 2)

/-- `E_p(x)² < E_{p−1}(x) E_{p+1}(x)` for every real `p`. -/
theorem genExpIntR_sq_lt (p : ℝ) {x : ℝ} (hx : 0 < x) :
    genExpIntR p x ^ 2 < genExpIntR (p - 1) x * genExpIntR (p + 1) x := by
  have hE := genExpIntR_pos (p + 1) hx
  have h := genExpIntR_quad p (genExpIntR p x / genExpIntR (p + 1) x) hx
  have e : genExpIntR (p - 1) x - 2 * (genExpIntR p x / genExpIntR (p + 1) x) * genExpIntR p x +
      (genExpIntR p x / genExpIntR (p + 1) x) ^ 2 * genExpIntR (p + 1) x =
      (genExpIntR (p - 1) x * genExpIntR (p + 1) x - genExpIntR p x ^ 2) /
        genExpIntR (p + 1) x := by
    field_simp; ring
  rw [e] at h
  have := (div_pos_iff_of_pos_right hE).1 h
  linarith

/-- `1/(x + p) < e^x E_p(x)` (`p > 0`). -/
theorem genExpIntR_lower {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    1 / (x + p) < Real.exp x * genExpIntR p x := by
  have hrec := genExpIntR_rec p hx
  have hlt := genExpIntR_succ_lt p hx
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [div_lt_iff₀ (by linarith)]
  have h1 : Real.exp (-x) < (x + p) * genExpIntR p x := by nlinarith
  have := mul_lt_mul_of_pos_left h1 (Real.exp_pos x)
  nlinarith

/-- `e^x E_p(x) < 1/(x + p − 1)` (`p > 0`, `x + p > 1`). -/
theorem genExpIntR_upper {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (hxp : 0 < x + p - 1) :
    Real.exp x * genExpIntR p x < 1 / (x + p - 1) := by
  have hrec := genExpIntR_rec p hx
  have hrec' := genExpIntR_rec (p - 1) hx
  rw [sub_add_cancel] at hrec'
  have hsq := genExpIntR_sq_lt p hx
  have hE := genExpIntR_pos p hx
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have ha := Real.exp_pos (-x)
  -- `p x E² < (x E_{p−1})(p E_{p+1})`
  have h1 : p * x * genExpIntR p x ^ 2 <
      (x * genExpIntR (p - 1) x) * (p * genExpIntR (p + 1) x) := by
    have := mul_lt_mul_of_pos_left hsq (mul_pos hp hx)
    nlinarith
  have e1 : x * genExpIntR (p - 1) x = Real.exp (-x) - (p - 1) * genExpIntR p x := by linarith
  have e2 : p * genExpIntR (p + 1) x = Real.exp (-x) - x * genExpIntR p x := by linarith
  rw [e1, e2] at h1
  have h2 : (x + p - 1) * genExpIntR p x < Real.exp (-x) := by
    have hpos : 0 < x * genExpIntR p x ^ 2 := by positivity
    have h3 : Real.exp (-x) * ((x + p - 1) * genExpIntR p x) < Real.exp (-x) * Real.exp (-x) := by
      nlinarith
    exact lt_of_mul_lt_mul_left h3 ha.le
  rw [lt_div_iff₀ hxp]
  have := mul_lt_mul_of_pos_left h2 (Real.exp_pos x)
  nlinarith

/-- **DLMF 8.19.19**: `((n − 1)/n) Eₙ(x) < E_{n+1}(x) < Eₙ(x)`. -/
theorem dlmf_8_19_19 {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    ((n : ℝ) - 1) / n * genExpIntR n x < genExpIntR (n + 1) x ∧
      genExpIntR (n + 1) x < genExpIntR n x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, genExpIntR_succ_lt _ hx⟩
  have hrec := genExpIntR_rec (n : ℝ) hx
  have hup := genExpIntR_upper hn0 hx (by linarith)
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [lt_div_iff₀ (by linarith)] at hup
  have h2 : (x + n - 1) * genExpIntR n x < Real.exp (-x) := by
    have h3 : Real.exp x * ((x + n - 1) * genExpIntR n x) < Real.exp x * Real.exp (-x) := by
      rw [he]; linarith
    exact lt_of_mul_lt_mul_left h3 (Real.exp_pos x).le
  rw [div_mul_eq_mul_div, div_lt_iff₀ hn0]
  nlinarith

/-- **DLMF 8.19.20**: `Eₙ(x)² < E_{n−1}(x) E_{n+1}(x)`. -/
theorem dlmf_8_19_20 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    genExpIntR n x ^ 2 < genExpIntR (n - 1) x * genExpIntR (n + 1) x :=
  genExpIntR_sq_lt _ hx

/-- **DLMF 8.19.21**: `1/(x + n) < e^x Eₙ(x) ≤ 1/(x + n − 1)`. -/
theorem dlmf_8_19_21 {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    1 / (x + n) < Real.exp x * genExpIntR n x ∧
      Real.exp x * genExpIntR n x ≤ 1 / (x + n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨genExpIntR_lower hn0 hx, (genExpIntR_upper hn0 hx (by linarith)).le⟩

/-- **DLMF 8.19.22**: `d/dx (Eₙ(x)/E_{n−1}(x)) > 0`. -/
theorem dlmf_8_19_22 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun y => genExpIntR n y / genExpIntR (n - 1) y) x := by
  have hE := genExpIntR_pos ((n : ℝ) - 1) hx
  have h : HasDerivAt (fun y => genExpIntR n y / genExpIntR (n - 1) y)
      ((-genExpIntR ((n : ℝ) - 1) x * genExpIntR ((n : ℝ) - 1) x -
        genExpIntR (n : ℝ) x * -genExpIntR ((n : ℝ) - 1 - 1) x) /
        genExpIntR ((n : ℝ) - 1) x ^ 2) x :=
    (hasDerivAt_genExpIntR (n : ℝ) hx).div (hasDerivAt_genExpIntR ((n : ℝ) - 1) hx) hE.ne'
  rw [h.deriv]
  have hsq := genExpIntR_sq_lt ((n : ℝ) - 1) hx
  rw [sub_add_cancel] at hsq
  refine div_pos ?_ (by positivity)
  nlinarith

end Azurite.DLMF
