/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section8
public import Azurite.Texts.DLMF.Chapter2.Section4Watson
public import Azurite.Texts.DLMF.Chapter10.Section22Gauss
public import Azurite.Texts.DLMF.Chapter2.Section11Terminant

@[expose] public section

/-!
# DLMF §12.9: Asymptotic expansions for large variable; 12.9.1 with an explicit bound

`z = eʷ`, so that `ph z = ℑw` may take any value and `z^α = e^{αw}`. `pcfUN a w = e^{¼z²}z^{a+½}U(a, z)`, `pcfAs a N z` is the sum of the first `N` terms of 12.9.1.

* `pcfJ_rotate`: in 12.5.1 the path can be turned by any angle `θ`, `|θ| < ¼π`. Both sides are power series in `z` with the same coefficients.
* `pcfUN_sub_le` (`ℜa > −½`): with `e^{−τ} = ∑_{k<N}(−τ)ᵏ/k! + ρ`, `|ρ| ≤ |τ|ᴺ/N!` for `ℜτ ≥ 0`, term-by-term integration gives 12.9.1 with
  the error at most
  `Γ(ℜa + ½ + 2N)/(|Γ(½ + a)|2ᴺN!)e^{−(ph z + θ)ℑa}cos(ph z + θ)^{−ℜa−½−2N}|z|^{−2N}`, for every `z ≠ 0`, `|ph z + θ| < ½π`.
* **§12.9(ii)**: for real `a > −½` and `|ph z| ≤ ¼π` the error is at most the absolute value of the first neglected term (`dlmf_12_9_ii`).
* **12.9.1** for every `a` (`dlmf_12_9_1_L`, `dlmf_12_9_1`): downward induction on `ℜa` with 12.8.1.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The exponential series with remainder -/

/-- `|e^{−τ} − ∑_{k<N}(−τ)ᵏ/k!| ≤ |τ|ᴺ/N!`, `ℜτ ≥ 0`. -/
theorem norm_cexp_neg_sub_taylor_le (N : ℕ) {τ : ℂ} (hτ : 0 ≤ τ.re) : ‖cexp (-τ) - ∑ k ∈ Finset.range N, (-τ) ^ k / (k ! : ℂ)‖ ≤ ‖τ‖ ^ N / N ! := by
  induction N generalizing τ with
  | zero => simpa [norm_exp] using hτ
  | succ N ih =>
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => cexp (-(t * τ)) - ∑ k ∈ Finset.range (N + 1), (-(t * τ)) ^ k / (k ! : ℂ))
        (-τ * (cexp (-(t * τ)) - ∑ k ∈ Finset.range N, (-(t * τ)) ^ k / (k ! : ℂ))) t := by
      have h1 : HasDerivAt (fun t : ℂ => -(t * τ)) (-τ) (t : ℂ) := (hasDerivAt_mul_const τ).neg
      have h2 : HasDerivAt (fun t : ℂ => ∑ k ∈ Finset.range (N + 1), (-(t * τ)) ^ k / (k ! : ℂ)) (∑ k ∈ Finset.range N, -τ * ((-(t * τ)) ^ k / (k ! : ℂ))) (t : ℂ) := by
        simp only [Finset.sum_range_succ' _ N, pow_zero]
        refine (HasDerivAt.add_const _ (HasDerivAt.fun_sum fun k _ => ?_))
        have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
        have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
        refine ((h1.pow (k + 1)).div_const ((k + 1)! : ℂ)).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
      refine (h1.cexp.sub h2).comp_ofReal.congr_deriv ?_
      rw [mul_sub, Finset.mul_sum]; ring
    have hc : Continuous fun t : ℝ => -τ * (cexp (-(t * τ)) - ∑ k ∈ Finset.range N, (-(t * τ)) ^ k / (k ! : ℂ)) := by fun_prop
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable _ _)
    have h0 : (cexp (-(((0 : ℝ) : ℂ) * τ)) - ∑ k ∈ Finset.range (N + 1), (-(((0 : ℝ) : ℂ) * τ)) ^ k / (k ! : ℂ)) = 0 := by
      rw [Finset.sum_range_succ']; simp
    rw [h0, sub_zero, ofReal_one, one_mul] at hI
    rw [← hI]
    have hb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖-τ * (cexp (-(t * τ)) - ∑ k ∈ Finset.range N, (-(t * τ)) ^ k / (k ! : ℂ))‖ ≤ ‖τ‖ ^ (N + 1) / N ! * t ^ N := fun t ht => by
      have := ih (τ := t * τ) (by rw [re_ofReal_mul]; exact mul_nonneg ht.1.le hτ)
      rw [norm_mul, norm_neg]
      refine (mul_le_mul_of_nonneg_left this (norm_nonneg τ)).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, mul_pow]; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hb) (by fun_prop : Continuous fun t : ℝ => ‖τ‖ ^ (N + 1) / N ! * t ^ N).continuousOn.intervalIntegrable).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    have hf : (N ! : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    field_simp; simp

/-! ### Turning the path -/

/-- `∫₀^∞t^{s−1}e^{−qt²−zt}dt` as a power series in `z`, `ℜq > 0`, `ℜs > 0`. -/
theorem hasSum_gauss_linear {s q : ℂ} (hs : 0 < s.re) (hq : 0 < q.re) (z : ℂ) :
    HasSum (fun n : ℕ => (-z) ^ n / n ! * (1 / 2 * Gamma ((s + n) / 2) * q ^ (-((s + n) / 2)))) (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(q * (t : ℂ) ^ 2 + z * t))) := by
  have hsn (n : ℕ) : 0 < (s + n).re := by rw [add_re, natCast_re]; positivity
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (n : ℕ) (t : ℝ) => (-z) ^ n / n ! * ((t : ℂ) ^ (s + n - 1) * cexp (-(q * (t : ℂ) ^ 2))))
    (f := fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(q * (t : ℂ) ^ 2 + z * t)))
    (fun (n : ℕ) (t : ℝ) => t ^ (s.re - 1) * Real.exp (-(q.re * t ^ 2)) * ((‖z‖ * t) ^ n / n !))
    (fun n => ((integrableOn_cpow_mul_cexp_neg_sq (hsn n) hq).const_mul _).aestronglyMeasurable)
    (fun n => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (Real.summable_pow_div_factorial _).mul_left _)) ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · refine h.congr_fun fun n => ?_
    rw [integral_const_mul, integral_cpow_mul_cexp_neg_sq (hsn n) hq]
  · have ht0 : (0 : ℝ) < t := ht
    have e : (-(q * (t : ℂ) ^ 2)).re = -(q.re * t ^ 2) := by rw [← ofReal_pow, neg_re, re_mul_ofReal]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, norm_cpow_ofReal_pos ht0, norm_exp, e,
      show (s + n - 1).re = s.re - 1 + n by simp; ring, Real.rpow_add ht0, Real.rpow_natCast, mul_pow]
    exact le_of_eq (by ring)
  · have he : ∀ t ∈ Ioi (0 : ℝ), (∑' n : ℕ, t ^ (s.re - 1) * Real.exp (-(q.re * t ^ 2)) * ((‖z‖ * t) ^ n / n !)) = t ^ (s.re - 1) * Real.exp (-(q.re * t ^ 2)) * Real.exp (‖z‖ * t) := fun t _ => by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hb := integrableOn_rpow_mul_exp_neg_mul_sq (b := q.re / 2) (by positivity) (show -1 < s.re - 1 by linarith)
    refine Integrable.mono' (hb.const_mul (Real.exp (‖z‖ ^ 2 / (2 * q.re)))) ?_ ?_
    · refine AEStronglyMeasurable.congr (f := fun t : ℝ => t ^ (s.re - 1) * Real.exp (-(q.re * t ^ 2)) * Real.exp (‖z‖ * t)) ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (he t ht).symm))
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := ht
      rw [he t ht, Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add,
        mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : ‖z‖ ^ 2 / (2 * q.re) + -(q.re / 2) * t ^ 2 - (-(q.re * t ^ 2) + ‖z‖ * t) = (‖z‖ - q.re * t) ^ 2 / (2 * q.re) := by field_simp; ring
      have h2 : 0 ≤ (‖z‖ - q.re * t) ^ 2 / (2 * q.re) := by positivity
      linarith
  · have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (-(z * t))).mul_left ((t : ℂ) ^ (s - 1) * cexp (-(q * (t : ℂ) ^ 2)))
    rw [← Complex.exp_eq_exp_ℂ, mul_assoc, ← Complex.exp_add, ← neg_add] at h1
    refine h1.congr_fun fun n => ?_
    rw [show s + n - 1 = s - 1 + n by ring, cpow_add _ _ htc, cpow_natCast, show -(z * (t : ℂ)) = -z * t by ring, mul_pow]; ring

/-- `(eˣ)^p = e^{px}`, `|ℑx| < π`. -/
theorem exp_cpow_of_abs_im {x : ℂ} (hx : |x.im| < π) (p : ℂ) : cexp x ^ p = cexp (p * x) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero x), Complex.log_exp (abs_lt.1 hx).1 (abs_lt.1 hx).2.le, mul_comm]

/-- 12.5.1 along the ray `ph t = θ`, `|θ| < ¼π`. -/
theorem pcfJ_rotate {s : ℂ} (hs : 0 < s.re) (z : ℂ) {θ : ℝ} (hθ : |θ| < π / 4) :
    pcfJ s z = cexp (s * (θ * I)) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * cexp (2 * (θ * I)) * (t : ℂ) ^ 2 + z * cexp (θ * I) * t)) := by
  have hπ := Real.pi_pos
  obtain ⟨l, u⟩ := abs_lt.1 hθ
  have hq : 0 < (1 / 2 * cexp (2 * (θ * I))).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, show 2 * ((θ : ℂ) * I) = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ) ⟨by linarith, by linarith⟩
    positivity
  have h1 := hasSum_gauss_linear hs (q := 1 / 2) (by norm_num) z
  have h2 := (hasSum_gauss_linear hs hq (z * cexp (θ * I))).mul_left (cexp (s * (θ * I)))
  refine h1.unique (h2.congr_fun fun n => ?_)
  have e : (1 / 2 * cexp (2 * (θ * I))) ^ (-((s + n) / 2)) = (1 / 2 : ℂ) ^ (-((s + n) / 2)) * cexp (-(s + n) * (θ * I)) := by
    have := ofReal_mul_cpow (show (0 : ℝ) ≤ 1 / 2 by norm_num) (cexp (2 * (θ * I))) (-((s + n) / 2))
    push_cast at this
    rw [this, exp_cpow_of_abs_im (by simp only [mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]; rw [abs_lt]; constructor <;> norm_num <;> linarith)]
    congr 2; ring
  have e2 : cexp (s * (θ * I)) * cexp (θ * I) ^ n * cexp (-(s + n) * (θ * I)) = 1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add, show s * (θ * I) + n * (θ * I) + -(s + n) * (θ * I) = 0 by ring, Complex.exp_zero]
  rw [e, neg_mul_eq_neg_mul, mul_pow]
  linear_combination (-((-z) ^ n / n ! * (1 / 2 * Gamma ((s + n) / 2) * (1 / 2 : ℂ) ^ (-((s + n) / 2))))) * e2

/-! ### Term-by-term integration -/

/-- `∫₀^∞t^{s−1}e^{−qt²−ζt}dt = ∑_{k<N}((−q)ᵏ/k!)Γ(s + 2k)ζ^{−s−2k} + R`, `|R| ≤ (|q|ᴺ/N!)Γ(ℜs + 2N)(ℜζ)^{−ℜs−2N}`. -/
theorem gauss_linear_expansion {s q ζ : ℂ} (hs : 0 < s.re) (hq : 0 < q.re) (hζ : 0 < ζ.re) (N : ℕ) :
    ‖(∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(q * (t : ℂ) ^ 2 + ζ * t))) - ∑ k ∈ Finset.range N, (-q) ^ k / k ! * ((1 / ζ) ^ (s + 2 * k) * Gamma (s + 2 * k))‖ ≤
      ‖q‖ ^ N / N ! * ((1 / ζ.re) ^ (s.re + 2 * N) * Real.Gamma (s.re + 2 * N)) := by
  have hsk (k : ℕ) : 0 < (s + 2 * k).re := by
    rw [add_re, show (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) by push_cast; ring, natCast_re]; positivity
  have hik (k : ℕ) := (integrableOn_cpow_mul_cexp_neg (hsk k) hζ).const_mul ((-q) ^ k / k !)
  have hsum : ∑ k ∈ Finset.range N, (-q) ^ k / k ! * ((1 / ζ) ^ (s + 2 * k) * Gamma (s + 2 * k)) =
      ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range N, (-q) ^ k / k ! * ((t : ℂ) ^ (s + 2 * k - 1) * cexp (-(ζ * t))) := by
    rw [integral_finsetSum _ fun k _ => hik k]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_cpow_mul_cexp_neg_complex (hsk k) hζ]
  have hsN : 0 < s.re + 2 * N := by positivity
  have hF : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(q * (t : ℂ) ^ 2 + ζ * t))) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_cpow_mul_cexp_neg hs hζ).norm ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      exact ((hasDerivAt_cpow_ofReal (s - 1) ht).continuousAt.mul (by fun_prop)).continuousWithinAt
    · refine Eventually.of_forall fun t => ?_
      rw [norm_mul, norm_mul, norm_exp, norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      rw [neg_re, neg_re, add_re, ← ofReal_pow, re_mul_ofReal]
      nlinarith [mul_nonneg hq.le (sq_nonneg t)]
  rw [hsum, ← integral_sub hF (integrable_finsetSum _ fun k _ => hik k), ← Real.integral_rpow_mul_exp_neg_mul_Ioi hsN hζ, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (show -1 < s.re + 2 * N - 1 by linarith) one_pos hζ
    refine Integrable.const_mul (h.congr_fun (fun t _ => ?_) measurableSet_Ioi) _
    simp only [Real.rpow_one, neg_mul]
  · have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have e : (t : ℂ) ^ (s - 1) * cexp (-(q * (t : ℂ) ^ 2 + ζ * t)) - ∑ k ∈ Finset.range N, (-q) ^ k / k ! * ((t : ℂ) ^ (s + 2 * k - 1) * cexp (-(ζ * t))) =
        (t : ℂ) ^ (s - 1) * cexp (-(ζ * t)) * (cexp (-(q * (t : ℂ) ^ 2)) - ∑ k ∈ Finset.range N, (-(q * (t : ℂ) ^ 2)) ^ k / k !) := by
      rw [mul_sub, Finset.mul_sum, mul_assoc ((t : ℂ) ^ (s - 1)), ← Complex.exp_add, show -(ζ * (t : ℂ)) + -(q * (t : ℂ) ^ 2) = -(q * (t : ℂ) ^ 2 + ζ * t) by ring]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show s + 2 * k - 1 = s - 1 + ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ htc, cpow_natCast, pow_mul, show -(q * (t : ℂ) ^ 2) = -q * (t : ℂ) ^ 2 by ring, mul_pow]; ring
    rw [e, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, norm_exp, neg_re, re_mul_ofReal, sub_re, one_re]
    have hT := norm_cexp_neg_sub_taylor_le N (τ := q * (t : ℂ) ^ 2) (by rw [← ofReal_pow, re_mul_ofReal]; positivity)
    refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, show s.re + 2 * N - 1 = s.re - 1 + ((2 * N : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add ht0, Real.rpow_natCast, pow_mul, mul_pow]
    ring

/-! ### 12.9.1 -/

/-- The first `N` terms of the series in 12.9.1: `∑_{s<N}(−1)ˢ(½ + a)₂ₛ/(s!(2z²)ˢ)`. -/
noncomputable def pcfAs (a : ℂ) (N : ℕ) (z : ℂ) : ℂ := ∑ s ∈ Finset.range N, (-1) ^ s * ((ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * (2 * z ^ 2) ^ s))

/-- `e^{¼z²}z^{a+½}U(a, z)`, `z = eʷ`. -/
noncomputable def pcfUN (a w : ℂ) : ℂ := cexp (1 / 4 * cexp w ^ 2) * cexp ((a + 1 / 2) * w) * pcfU a (cexp w)

/-- 12.9.1 with an explicit bound, `ℜa > −½`, every `w`, `|θ| < ¼π`, `|ℑw + θ| < ½π`. -/
theorem pcfUN_sub_le {a : ℂ} (ha : -1 / 2 < a.re) {w : ℂ} {θ : ℝ} (hθ : |θ| < π / 4) (hw : |w.im + θ| < π / 2) (N : ℕ) :
    ‖pcfUN a w - pcfAs a N (cexp w)‖ ≤ Real.Gamma (a.re + 1 / 2 + 2 * N) / (‖Gamma (1 / 2 + a)‖ * (2 ^ N * N !)) *
      Real.exp (-((w.im + θ) * a.im)) * Real.cos (w.im + θ) ^ (-(a.re + 1 / 2 + 2 * N)) * Real.exp (-(2 * N * w.re)) := by
  have hπ := Real.pi_pos
  have hsr : (a + 1 / 2).re = a.re + 1 / 2 := by rw [add_re]; norm_num
  have hs : 0 < (a + 1 / 2).re := by rw [hsr]; linarith
  have hG : Gamma (1 / 2 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rwa [add_comm])
  have hcos : 0 < Real.cos (w.im + θ) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hw)
  obtain ⟨l, u⟩ := abs_lt.1 hθ
  have hqn : ‖1 / 2 * cexp (2 * (θ * I))‖ = 1 / 2 := by
    rw [norm_mul, show 2 * ((θ : ℂ) * I) = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]; norm_num
  have hq : 0 < (1 / 2 * cexp (2 * (θ * I))).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, show 2 * ((θ : ℂ) * I) = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ) ⟨by linarith, by linarith⟩
    positivity
  have him : (w + θ * I).im = w.im + θ := by simp
  have hre : (w + θ * I).re = w.re := by simp
  have hζe : cexp w * cexp (θ * I) = cexp (w + θ * I) := (Complex.exp_add _ _).symm
  have hζ : (cexp (w + θ * I)).re = Real.exp w.re * Real.cos (w.im + θ) := by rw [exp_re, him, hre]
  have hζ0 : 0 < (cexp (w + θ * I)).re := by rw [hζ]; positivity
  have hE := gauss_linear_expansion hs hq hζ0 N
  have hJ := pcfJ_rotate hs (cexp w) hθ
  rw [hζe] at hJ
  set K := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(1 / 2 * cexp (2 * (θ * I)) * (t : ℂ) ^ 2 + cexp (w + θ * I) * t)) with hK
  have hpow (k : ℕ) : (1 / cexp (w + θ * I)) ^ (a + 1 / 2 + 2 * k) = cexp (-((a + 1 / 2 + 2 * k) * (w + θ * I))) := by
    rw [one_div, ← Complex.exp_neg, exp_cpow_of_abs_im (by rw [neg_im, abs_neg, him]; linarith)]; congr 1; ring
  -- the sum
  have hsum : cexp ((a + 1 / 2) * (w + θ * I)) * ∑ k ∈ Finset.range N, (-(1 / 2 * cexp (2 * (θ * I)))) ^ k / k ! *
      ((1 / cexp (w + θ * I)) ^ (a + 1 / 2 + 2 * k) * Gamma (a + 1 / 2 + 2 * k)) = Gamma (1 / 2 + a) * pcfAs a N (cexp w) := by
    rw [pcfAs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hP := ascPochhammer_eval_eq_Gamma (p := 1 / 2 + a) (fun m h => hG (by rw [h, Complex.Gamma_neg_nat_eq_zero])) (2 * k)
    rw [eq_div_iff hG] at hP
    push_cast at hP
    have e1 : cexp ((a + 1 / 2) * (w + θ * I)) * cexp (2 * (θ * I)) ^ k * cexp (-((a + 1 / 2 + 2 * k) * (w + θ * I))) * (cexp w ^ 2) ^ k = 1 := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1; push_cast; ring
    have hw0 : (cexp w ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero w))
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h1 : (-(1 / 2 * cexp (2 * (θ * I)))) ^ k = (-1) ^ k * ((2 ^ k)⁻¹ * cexp (2 * (θ * I)) ^ k) := by
      rw [← inv_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    rw [hpow, show Gamma (a + 1 / 2 + 2 * k) = (ascPochhammer ℂ (2 * k)).eval (1 / 2 + a) * Gamma (1 / 2 + a) by rw [hP]; congr 1; ring, h1, mul_pow 2 (cexp w ^ 2)]
    generalize cexp ((a + 1 / 2) * (w + θ * I)) = x at *
    generalize cexp (2 * (θ * I)) ^ k = y at *
    generalize cexp (-((a + 1 / 2 + 2 * k) * (w + θ * I))) = v at *
    generalize (cexp w ^ 2) ^ k = u at *
    generalize (ascPochhammer ℂ (2 * k)).eval (1 / 2 + a) = P at *
    generalize Gamma (1 / 2 + a) = G at *
    field_simp
    linear_combination P * e1
  have hU : pcfUN a w - pcfAs a N (cexp w) = cexp ((a + 1 / 2) * (w + θ * I)) / Gamma (1 / 2 + a) * (K - ∑ k ∈ Finset.range N, (-(1 / 2 * cexp (2 * (θ * I)))) ^ k / k ! *
      ((1 / cexp (w + θ * I)) ^ (a + 1 / 2 + 2 * k) * Gamma (a + 1 / 2 + 2 * k))) := by
    have h1 := dlmf_12_5_1 ha (cexp w)
    rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + cexp w * t))) = pcfJ (a + 1 / 2) (cexp w) by
      rw [pcfJ, show a + 1 / 2 - 1 = a - 1 / 2 by ring], hJ] at h1
    have h2 : cexp ((a + 1 / 2) * (w + θ * I)) = cexp ((a + 1 / 2) * w) * cexp ((a + 1 / 2) * (θ * I)) := by rw [← Complex.exp_add]; congr 1; ring
    have h3 := exp_quarter_mul (cexp w)
    rw [mul_sub, div_mul_eq_mul_div (cexp ((a + 1 / 2) * (w + θ * I))) _ (∑ k ∈ _, _), hsum, mul_div_cancel_left₀ _ hG, pcfUN, h1, h2]
    linear_combination (cexp ((a + 1 / 2) * w) * cexp ((a + 1 / 2) * (θ * I)) * K / Gamma (1 / 2 + a)) * h3
  have hn : ‖cexp ((a + 1 / 2) * (w + θ * I))‖ = Real.exp ((a.re + 1 / 2) * w.re) * Real.exp (-((w.im + θ) * a.im)) := by
    rw [norm_exp, mul_re, him, hre, hsr, ← Real.exp_add]; congr 1
    rw [show (a + 1 / 2).im = a.im by simp]; ring
  have hm : (1 / (cexp (w + θ * I)).re) ^ ((a + 1 / 2).re + 2 * N) = Real.exp (-((a.re + 1 / 2 + 2 * N) * w.re)) * Real.cos (w.im + θ) ^ (-(a.re + 1 / 2 + 2 * N)) := by
    rw [hζ, hsr, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), Real.mul_rpow (Real.exp_pos _).le hcos.le, ← Real.exp_mul]; congr 2; ring
  rw [hU, norm_mul, norm_div, hn]
  rw [hqn, hm, hsr] at hE
  have hGn : 0 < ‖Gamma (1 / 2 + a)‖ := norm_pos_iff.2 hG
  have he : Real.exp ((a.re + 1 / 2) * w.re) * Real.exp (-((a.re + 1 / 2 + 2 * N) * w.re)) = Real.exp (-(2 * N * w.re)) := by rw [← Real.exp_add]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_
  rw [← he, one_div, inv_pow]
  field_simp

/-! ### Every `a` -/

theorem pcfAs_succ (a : ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ 0) : pcfAs (a - 1) (N + 1) z = pcfAs a (N + 1) z + (a + 1 / 2) * (z ^ 2)⁻¹ * pcfAs (a + 1) N z := by
  rw [pcfAs, pcfAs, pcfAs, Finset.sum_range_succ', Finset.sum_range_succ' _ N, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := ascPochhammer_eval_shift (1 / 2 + (a - 1)) (2 * k + 1)
    have h2 := ascPochhammer_eval_shift (1 / 2 + (a - 1) + 1) (2 * k)
    have h3 := ascPochhammer_succ_eval (2 * k + 1) (1 / 2 + (a - 1))
    have h4 := ascPochhammer_succ_eval (2 * k + 1) (1 / 2 + a)
    have h5 := ascPochhammer_succ_eval (2 * k) (1 / 2 + a)
    rw [show 1 / 2 + (a - 1) + 1 = 1 / 2 + a by ring] at h1 h2
    rw [show 1 / 2 + a + 1 = 1 / 2 + (a + 1) by ring] at h2
    have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, h3, ← h1, h4, h5, ← h2, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    generalize (ascPochhammer ℂ (2 * k)).eval (1 / 2 + (a + 1)) = P
    field_simp
    ring
  · simp

theorem pcfUN_sub_one (a w : ℂ) : pcfUN (a - 1) w = pcfUN a w + (a + 1 / 2) * (cexp w ^ 2)⁻¹ * pcfUN (a + 1) w := by
  have h := pcfU_three_term a (cexp w)
  have e1 : cexp ((a + 1 / 2) * w) = cexp ((a - 1 + 1 / 2) * w) * cexp w := by rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp ((a + 1 + 1 / 2) * w) = cexp ((a - 1 + 1 / 2) * w) * cexp w ^ 2 := by rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hw := Complex.exp_ne_zero w
  rw [pcfUN, pcfUN, pcfUN, e1, e2]
  field_simp
  linear_combination (-2) * h

theorem norm_inv_exp_sq (w : ℂ) : ‖(cexp w ^ 2)⁻¹‖ = Real.exp (-(2 * w.re)) := by
  rw [norm_inv, norm_pow, norm_exp, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1

/-- **DLMF 12.9.1**, uniform bound: for every `a`, `δ > 0`, `N` there is `C` with `|e^{¼z²}z^{a+½}U(a, z) − ∑_{s<N}| ≤ C|z|^{−2N}` for `|ph z| ≤ ¾π − δ`, `|z| ≥ 1`. -/
theorem exists_pcfUN_bound (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ 3 / 4 * π - δ → 0 ≤ w.re →
    ‖pcfUN a w - pcfAs a N (cexp w)‖ ≤ C * Real.exp (-(2 * N * w.re)) := by
  have hπ := Real.pi_pos
  suffices H : ∀ n : ℕ, ∀ a : ℂ, -1 / 2 - (n : ℝ) < a.re → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ 3 / 4 * π - δ → 0 ≤ w.re →
      ‖pcfUN a w - pcfAs a N (cexp w)‖ ≤ C * Real.exp (-(2 * N * w.re)) by
    obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a.re)
    exact H n a (by linarith) N
  intro n
  induction n with
  | zero =>
    intro a ha N
    rw [Nat.cast_zero, sub_zero] at ha
    have hsN : 0 < a.re + 1 / 2 + 2 * N := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
    have hΓ := Real.Gamma_pos_of_pos hsN
    rcases lt_or_ge (3 / 4 * π) δ with h | h
    · exact ⟨0, le_rfl, fun w hw => absurd (abs_nonneg w.im) (by linarith)⟩
    set κ := Real.sin (2 / 3 * δ)
    have hκ : 0 < κ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨Real.Gamma (a.re + 1 / 2 + 2 * N) / (‖Gamma (1 / 2 + a)‖ * (2 ^ N * N !)) * Real.exp (π * |a.im|) * κ ^ (-(a.re + 1 / 2 + 2 * N)), by positivity, fun w hw _ => ?_⟩
    obtain ⟨l, u⟩ := abs_le.1 hw
    have hc : κ ≤ Real.cos (w.im + -(w.im / 3)) := by
      rw [show κ = Real.cos (π / 2 - 2 / 3 * δ) from (Real.cos_pi_div_two_sub _).symm, ← Real.cos_abs (w.im + _)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine (pcfUN_sub_le ha (w := w) (θ := -(w.im / 3)) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) N).trans ?_
    have h1 : Real.exp (-((w.im + -(w.im / 3)) * a.im)) ≤ Real.exp (π * |a.im|) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have h2 : Real.cos (w.im + -(w.im / 3)) ^ (-(a.re + 1 / 2 + 2 * N)) ≤ κ ^ (-(a.re + 1 / 2 + 2 * N)) := Real.rpow_le_rpow_of_nonpos hκ hc (by linarith)
    have h3 := (Real.rpow_pos_of_pos (lt_of_lt_of_le hκ hc) (-(a.re + 1 / 2 + 2 * N))).le
    gcongr
  | succ n ih =>
    intro a ha N
    push_cast at ha
    obtain ⟨C₁, h1, b1⟩ := ih (a + 1) (by rw [add_re, one_re]; linarith) N
    have ha2 : -1 / 2 - (n : ℝ) < (a + 1 + 1).re := by rw [add_re, add_re, one_re]; linarith
    have hstep (w : ℂ) := pcfUN_sub_one (a + 1) w
    simp only [add_sub_cancel_right] at hstep
    cases N with
    | zero =>
      obtain ⟨C₂, h2, b2⟩ := ih (a + 1 + 1) ha2 0
      refine ⟨C₁ + ‖a + 1 + 1 / 2‖ * C₂, by positivity, fun w hw hr => ?_⟩
      have k1 := b1 w hw hr
      have k2 := b2 w hw hr
      simp only [pcfAs, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at k1 k2 ⊢
      rw [hstep]
      refine (norm_add_le _ _).trans (add_le_add k1 ?_)
      rw [norm_mul, norm_mul, norm_inv_exp_sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc _ ≤ 1 * C₂ := mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) k2 (norm_nonneg _) zero_le_one
        _ = C₂ := one_mul _
    | succ N =>
      obtain ⟨C₂, h2, b2⟩ := ih (a + 1 + 1) ha2 N
      refine ⟨C₁ + ‖a + 1 + 1 / 2‖ * C₂, by positivity, fun w hw hr => ?_⟩
      have k1 := b1 w hw hr
      have k2 := b2 w hw hr
      have hA := pcfAs_succ (a + 1) N (Complex.exp_ne_zero w)
      rw [add_sub_cancel_right] at hA
      rw [hstep, hA, show pcfUN (a + 1) w + (a + 1 + 1 / 2) * (cexp w ^ 2)⁻¹ * pcfUN (a + 1 + 1) w - (pcfAs (a + 1) (N + 1) (cexp w) + (a + 1 + 1 / 2) * (cexp w ^ 2)⁻¹ * pcfAs (a + 1 + 1) N (cexp w)) =
        (pcfUN (a + 1) w - pcfAs (a + 1) (N + 1) (cexp w)) + (a + 1 + 1 / 2) * (cexp w ^ 2)⁻¹ * (pcfUN (a + 1 + 1) w - pcfAs (a + 1 + 1) N (cexp w)) by ring, add_mul C₁]
      refine (norm_add_le _ _).trans (add_le_add k1 ?_)
      rw [norm_mul, norm_mul, norm_inv_exp_sq, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left k2 (Real.exp_pos _).le).trans_eq ?_) (norm_nonneg _)
      rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring

theorem pcfU_eq_pcfUN (a w : ℂ) : pcfU a (cexp w) = cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) * pcfUN a w := by
  have h1 := exp_quarter_mul (cexp w)
  have h2 : cexp ((a + 1 / 2) * w) * cexp (-((a + 1 / 2) * w)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [pcfUN]
  linear_combination (-pcfU a (cexp w)) * h1 - (pcfU a (cexp w) * (cexp (1 / 4 * cexp w ^ 2) * cexp (-(1 / 4 * cexp w ^ 2)))) * h2

/-- **DLMF 12.9.1**, `z = eʷ`: `U(a, z) = e^{−¼z²}z^{−a−½}(∑_{s<N}(−1)ˢ(½ + a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N}))`, uniformly in `|ph z| ≤ ¾π − δ`. -/
theorem dlmf_12_9_1_L (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 3 / 4 * π - δ → 0 ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧
    pcfU a (cexp w) = cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) *
      (∑ s ∈ Finset.range N, (-1) ^ s * ((ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * (2 * cexp w ^ 2) ^ s)) + ρ) := by
  obtain ⟨C, -, h⟩ := exists_pcfUN_bound a hδ N
  refine ⟨C, fun w hw hr => ⟨_, h w hw hr, ?_⟩⟩
  rw [pcfU_eq_pcfUN]; unfold pcfAs; rw [add_sub_cancel]

/-- **DLMF 12.9.1**, principal values: uniformly in `|ph z| ≤ ¾π − δ`, `|z| ≥ 1`. -/
theorem dlmf_12_9_1 (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, ∀ z : ℂ, |arg z| ≤ 3 / 4 * π - δ → 1 ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖z‖ ^ (-(2 * N : ℤ)) ∧
    pcfU a z = cexp (-(1 / 4 * z ^ 2)) * z ^ (-a - 1 / 2) *
      (∑ s ∈ Finset.range N, (-1) ^ s * ((ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * (2 * z ^ 2) ^ s)) + ρ) := by
  obtain ⟨C, h⟩ := dlmf_12_9_1_L a hδ N
  refine ⟨C, fun z hz h1 => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨ρ, hρ, e⟩ := h (log z) (by rwa [log_im]) (by rw [log_re]; exact Real.log_nonneg h1)
  rw [Complex.exp_log hz0] at e
  refine ⟨ρ, hρ.trans_eq ?_, ?_⟩
  · rw [log_re, show -(2 * (N : ℝ) * Real.log ‖z‖) = Real.log ‖z‖ * ((-(2 * N : ℤ) : ℤ) : ℝ) by push_cast; ring, ← Real.rpow_def_of_pos (by linarith), Real.rpow_intCast]
  · rw [e, cpow_def_of_ne_zero hz0]; congr 3; ring

/-- **DLMF §12.9(ii)**, bound for the remainder in 12.9.1: for real `a > −½` and `|ph z| ≤ ¼π` it does not exceed the first neglected term in absolute value,
`|ρ| ≤ (½ + a)₂ₙ/(N!(2|z|²)ᴺ)`; every `z ≠ 0`. -/
theorem dlmf_12_9_ii {a : ℝ} (ha : -1 / 2 < a) (N : ℕ) {w : ℂ} (hw : |w.im| ≤ π / 4) :
    ‖pcfUN a w - pcfAs a N (cexp w)‖ ≤ (ascPochhammer ℝ (2 * N)).eval (1 / 2 + a) / (N ! * (2 * ‖cexp w‖ ^ 2) ^ N) := by
  have hπ := Real.pi_pos
  have hG : 0 < Real.Gamma (1 / 2 + a) := Real.Gamma_pos_of_pos (by linarith)
  have hP : Real.Gamma (a + 1 / 2 + 2 * N) = (ascPochhammer ℝ (2 * N)).eval (1 / 2 + a) * Real.Gamma (1 / 2 + a) := by
    have h := ascPochhammer_eval_eq_Gamma (p := 1 / 2 + (a : ℂ)) (fun m h => by
      have := congrArg re h; simp at this; have h2 : (0 : ℝ) ≤ m := m.cast_nonneg; linarith) (2 * N)
    have e1 : (1 / 2 + (a : ℂ)) = ((1 / 2 + a : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, show (((1 / 2 + a : ℝ) : ℂ) + ((2 * N : ℕ) : ℂ)) = ((a + 1 / 2 + 2 * N : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      eq_div_iff (ofReal_ne_zero.2 hG.ne'), show (ascPochhammer ℂ (2 * N)).eval ((1 / 2 + a : ℝ) : ℂ) = (((ascPochhammer ℝ (2 * N)).eval (1 / 2 + a) : ℝ) : ℂ) by
        rw [← ascPochhammer_map (algebraMap ℝ ℂ), Polynomial.eval_map_algebraMap]; exact (Polynomial.aeval_algebraMap_apply ℂ (1 / 2 + a) (ascPochhammer ℝ (2 * N)))] at h
    exact_mod_cast h.symm
  have key (w : ℂ) (hw : |w.im| < π / 4) : ‖pcfUN a w - pcfAs a N (cexp w)‖ ≤ (ascPochhammer ℝ (2 * N)).eval (1 / 2 + a) / (N ! * (2 * ‖cexp w‖ ^ 2) ^ N) := by
    have h := pcfUN_sub_le (a := a) (by rwa [ofReal_re]) (w := w) (θ := -w.im) (by rwa [abs_neg]) (by rw [add_neg_cancel, abs_zero]; positivity) N
    rw [add_neg_cancel, zero_mul, neg_zero, Real.exp_zero, Real.cos_zero, Real.one_rpow, mul_one, mul_one, ofReal_re, hP,
      show (1 / 2 + (a : ℂ)) = ((1 / 2 + a : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le] at h
    refine h.trans_eq ?_
    have e : Real.exp (-(2 * N * w.re)) = ((‖cexp w‖ ^ 2) ^ N)⁻¹ := by
      rw [norm_exp, ← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 2; push_cast; ring
    rw [e, mul_pow]
    generalize Real.Gamma (1 / 2 + a) = G at hG ⊢
    generalize (ascPochhammer ℝ (2 * N)).eval (1 / 2 + a) = P
    field_simp
  -- the boundary rays by continuity
  have hcl : Tendsto (fun t : ℝ => (w.re : ℂ) + ((t * w.im : ℝ) : ℂ) * I) (𝓝[<] 1) (𝓝 w) := by
    have : Continuous fun t : ℝ => (w.re : ℂ) + ((t * w.im : ℝ) : ℂ) * I := by fun_prop
    have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [one_mul, re_add_im] at h
  have hUc : Continuous (pcfUN a) := by
    have := (dlmf_12_2_i_entire a 0 0).1.1.continuous
    unfold pcfUN; fun_prop
  have hAc : Continuous fun w => pcfAs a N (cexp w) := by
    unfold pcfAs
    refine continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_const.div (by fun_prop) fun w => ?_)
    exact mul_ne_zero (by exact_mod_cast s.factorial_ne_zero) (pow_ne_zero _ (mul_ne_zero two_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero w))))
  have hBc : Continuous fun w : ℂ => (ascPochhammer ℝ (2 * N)).eval (1 / 2 + a) / (N ! * (2 * ‖cexp w‖ ^ 2) ^ N) := by
    refine continuous_const.div (by fun_prop) fun w => ?_
    have := norm_pos_iff.2 (Complex.exp_ne_zero w)
    positivity
  refine le_of_tendsto_of_tendsto (((hUc.sub hAc).norm.tendsto w).comp hcl) ((hBc.tendsto w).comp hcl) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht
  refine key _ ?_
  have him : ((w.re : ℂ) + ((t * w.im : ℝ) : ℂ) * I).im = t * w.im := by simp
  rw [him, abs_mul, abs_of_pos ht.1]
  calc t * |w.im| ≤ t * (π / 4) := mul_le_mul_of_nonneg_left hw ht.1.le
    _ < 1 * (π / 4) := mul_lt_mul_of_pos_right ht.2 (by positivity)
    _ = π / 4 := one_mul _

end Azurite.DLMF
