/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransContour
public import Azurite.Texts.DLMF.Chapter10.Section9Contour
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The far part of the transition-region contour

The integrand `e^{x sinh t − νt}`, `x = ν + aν^{1/3}`, satisfies
`|e^{x sinh t − νt}| ≤ exp(|ν| ℜE₀(t) + |a||ν|^{1/3} cosh ℜt)` (`norm_transInt_le`), with
`E₀ = e^{iφ}(sinh t − t)`, `φ = ph ν`. So on a finite piece where `ℜE₀ ≤ −c₀` the integral is
`O(e^{−c₀|ν|/2})` (`norm_piece_le`), and on a tail along `ℑt = π` (or the negative real axis) where
`ℜE₀ ≤ −c₀ − c₁ sinh v` it is `O(e^{−c₀|ν|/2})` too (`trans_tail_bound`), once `|a||ν|^{1/3}` is small
compared with `|ν|`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `x = ν + aν^{1/3}`. -/
noncomputable def transX (ν a : ℂ) : ℂ := ν + a * ν ^ (1 / 3 : ℂ)

/-- The integrand `e^{x sinh t − νt}`. -/
noncomputable def transInt (ν a t : ℂ) : ℂ := cexp (transX ν a * Complex.sinh t - ν * t)

theorem continuous_transInt (ν a : ℂ) : Continuous (transInt ν a) := by
  unfold transInt; fun_prop

theorem differentiable_transInt (ν a : ℂ) : Differentiable ℂ (transInt ν a) := by
  unfold transInt; fun_prop

theorem norm_sinh_le_cosh_re (t : ℂ) : ‖Complex.sinh t‖ ≤ Real.cosh t.re := by
  have ht : t = (t.re : ℂ) + t.im * I := (re_add_im t).symm
  have hs : Complex.sinh t = ((Real.sinh t.re * Real.cos t.im : ℝ) : ℂ) +
      ((Real.cosh t.re * Real.sin t.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [ht]
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
      ← ofReal_cos, ← ofReal_sin]
    push_cast; ring
  have hc : 0 ≤ Real.cosh t.re := (Real.cosh_pos _).le
  rw [← abs_of_nonneg hc, ← Real.sqrt_sq_eq_abs, hs, Complex.norm_add_mul_I]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.sin_sq_add_cos_sq t.im
  have h2 := Real.cosh_sq_sub_sinh_sq t.re
  nlinarith [sq_nonneg (Real.sinh t.re), sq_nonneg (Real.cos t.im), sq_nonneg (Real.sin t.im),
    mul_nonneg (sq_nonneg (Real.sinh t.re)) (sq_nonneg (Real.sin t.im))]

theorem norm_cbrt (ν : ℂ) : ‖ν ^ (1 / 3 : ℂ)‖ = ‖ν‖ ^ (1 / 3 : ℝ) := by
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]

/-- **The pointwise bound** `|e^{x sinh t − νt}| ≤ exp(|ν| ℜE₀ + |a||ν|^{1/3} cosh ℜt)`. -/
theorem norm_transInt_le (ν a t : ℂ) :
    ‖transInt ν a t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t +
      ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) * Real.cosh t.re) := by
  rw [transInt, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have hsplit : transX ν a * Complex.sinh t - ν * t =
      (‖ν‖ : ℂ) * (cexp (arg ν * I) * (Complex.sinh t - t)) + a * ν ^ (1 / 3 : ℂ) * Complex.sinh t := by
    have := norm_mul_exp_arg_mul_I ν
    rw [transX]
    linear_combination (Complex.sinh t - t) * this.symm
  rw [hsplit, add_re, re_ofReal_mul]
  have h2 : (a * ν ^ (1 / 3 : ℂ) * Complex.sinh t).re ≤ ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) * Real.cosh t.re := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_cbrt]
    gcongr
    exact norm_sinh_le_cosh_re t
  unfold transE0
  linarith

/-! ### Generic piece bounds -/

/-- **A finite piece**: if `|F| ≤ exp(−c₀|ν| + A)` on `[α, β]` then `|∫F| ≤ (β − α) exp(−c₀|ν| + A)`. -/
theorem norm_piece_le {F : ℝ → ℂ} {α β K : ℝ} (hαβ : α ≤ β) (hF : ∀ u ∈ Icc α β, ‖F u‖ ≤ K) :
    ‖∫ u in α..β, F u‖ ≤ (β - α) * K := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β) (f := F) (C := K)
    (fun u hu => hF u (by rw [uIoc_of_le hαβ] at hu; exact ⟨hu.1.le, hu.2⟩))
  rwa [abs_of_nonneg (by linarith), mul_comm] at h

/-- **A tail**: if `|G(v)| ≤ exp(−c₀|ν| − c₁|ν| sinh v + A(1 + sinh v))` for `v > v₀ ≥ 0`, with
`A ≤ c₀|ν|/2`, `A ≤ c₁|ν|/2` and `|ν| ≥ 1`, then `G` is integrable on `(v₀, ∞)` and
`|∫G| ≤ (2/c₁) e^{−c₀|ν|/2}`. -/
theorem trans_tail_bound {G : ℝ → ℂ} (hG : Continuous G) {v₀ c₀ c₁ A n : ℝ} (hv₀ : 0 ≤ v₀)
    (hc₁ : 0 < c₁) (hn : 1 ≤ n) (hA0 : A ≤ c₀ * n / 2) (hA1 : A ≤ c₁ * n / 2)
    (hb : ∀ v, v₀ < v → ‖G v‖ ≤ Real.exp (-(c₀ * n) - c₁ * n * Real.sinh v + A * (1 + Real.sinh v))) :
    IntegrableOn G (Ioi v₀) ∧ ‖∫ v in Ioi v₀, G v‖ ≤ 2 / c₁ * Real.exp (-(c₀ * n / 2)) := by
  have hbound : ∀ v, v₀ < v → ‖G v‖ ≤ Real.exp (-(c₀ * n / 2)) * Real.exp (-(c₁ / 2) * v) := by
    intro v hv
    refine (hb v hv).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hv0 : 0 ≤ v := by linarith
    have hs : v ≤ Real.sinh v := Real.self_le_sinh_iff.2 hv0
    have hsn : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.2 hv0
    have : c₁ / 2 * v ≤ c₁ * n / 2 * Real.sinh v := by
      have : v ≤ n * Real.sinh v := by nlinarith
      nlinarith
    nlinarith
  have hgi : IntegrableOn (fun v => Real.exp (-(c₀ * n / 2)) * Real.exp (-(c₁ / 2) * v)) (Ioi v₀) :=
    (integrableOn_exp_mul_Ioi (by linarith) v₀).const_mul _
  have hint : IntegrableOn G (Ioi v₀) :=
    hgi.mono' hG.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbound))
  refine ⟨hint, ?_⟩
  refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall hbound))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have h1 : Real.exp (-(c₁ / 2) * v₀) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : -Real.exp (-(c₁ / 2) * v₀) / -(c₁ / 2) ≤ 2 / c₁ := by
    rw [neg_div_neg_eq, div_le_div_iff₀ (by linarith) hc₁]; nlinarith [Real.exp_pos (-(c₁ / 2) * v₀)]
  calc Real.exp (-(c₀ * n / 2)) * (-Real.exp (-(c₁ / 2) * v₀) / -(c₁ / 2))
      ≤ Real.exp (-(c₀ * n / 2)) * (2 / c₁) := by gcongr
    _ = _ := by ring

/-! ### Large `|ν|` -/

/-- `K n^{1/3} ≤ k n` once `n ≥ 1` and `n ≥ (K/k)³`. -/
theorem cbrt_small {K k n : ℝ} (hk : 0 < k) (_hK : 0 ≤ K) (hn1 : 1 ≤ n) (hn : (K / k) ^ 3 ≤ n) :
    K * n ^ (1 / 3 : ℝ) ≤ k * n := by
  set m := n ^ (1 / 3 : ℝ)
  have hn0 : 0 ≤ n := by linarith
  have hm3 : m ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hm1 : 1 ≤ m := Real.one_le_rpow hn1 (by norm_num)
  have hmK : K / k ≤ m := by
    by_contra h
    push Not at h
    have : m ^ 3 < (K / k) ^ 3 := by gcongr
    linarith
  rw [← hm3]
  have h0 : K ≤ k * m := by rw [div_le_iff₀ hk] at hmK; linarith
  have h1 : K * m ≤ k * m * m := mul_le_mul_of_nonneg_right h0 (by linarith)
  have h2 : k * m * m ≤ k * m ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hk.le (show (0:ℝ) ≤ m by linarith)) (show (0:ℝ) ≤ m - 1 by linarith)]
  linarith

/-- `sinh u ≥ u + u³/6` for `u ≥ 0`. -/
theorem sinh_ge_cubic {u : ℝ} (hu : 0 ≤ u) : u + u ^ 3 / 6 ≤ Real.sinh u := by
  have h := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) (Real.hasSum_sinh u)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `ℜE₀(−u) ≤ −(sin δ/4) − (sin δ/4) sinh u` for `u ≥ 3` (`cos φ ≥ sin δ`). -/
theorem re_E0_neg_far {φ δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ π / 2) (h1 : -(π / 2 - δ) ≤ φ)
    (h2 : φ ≤ π / 2 - δ) (hu : 3 ≤ u) :
    transE0 φ (-(u : ℂ)) ≤ -(Real.sin δ / 4) - Real.sin δ / 4 * Real.sinh u := by
  rw [re_E0_neg]
  have hc := cos_ge_sin_delta hδ0 hδ h1 h2
  have hsδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  have hs := sinh_ge_cubic (show 0 ≤ u by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have hu3 : 6 * u ≤ u ^ 3 := by nlinarith
  have h2u : 2 * u ≤ Real.sinh u := by linarith
  have hsh1 : 1 ≤ Real.sinh u := by linarith
  have : Real.sin δ * (Real.sinh u - u) ≤ Real.cos φ * (Real.sinh u - u) := by gcongr; linarith
  nlinarith

/-- `ℜE₀(−u) ≤ −sin δ (sinh ρ − ρ)` for `u ≥ ρ ≥ 0`. -/
theorem re_E0_neg_mid {φ δ u ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ π / 2) (h1 : -(π / 2 - δ) ≤ φ)
    (h2 : φ ≤ π / 2 - δ) (hρ : 0 ≤ ρ) (hu : ρ ≤ u) :
    transE0 φ (-(u : ℂ)) ≤ -(Real.sin δ * (Real.sinh ρ - ρ)) := by
  rw [re_E0_neg]
  have hc := cos_ge_sin_delta hδ0 hδ h1 h2
  have hsδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  have hmono : Real.sinh ρ - ρ ≤ Real.sinh u - u := by
    have hm : MonotoneOn (fun x => Real.sinh x - x) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ => ?_
      have : deriv (fun x => Real.sinh x - x) x = Real.cosh x - 1 :=
        ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).deriv
      rw [this]; linarith [Real.one_le_cosh x]
    exact hm hρ (show (0 : ℝ) ≤ u by linarith) hu
  have h0 : 0 ≤ Real.sinh ρ - ρ := by linarith [Real.self_le_sinh_iff.2 hρ]
  have : Real.sin δ * (Real.sinh ρ - ρ) ≤ Real.cos φ * (Real.sinh u - u) :=
    mul_le_mul hc hmono h0 (by linarith)
  linarith

/-! ### The pieces for the actual integrand -/

theorem norm_transInt_le_of {ν t : ℂ} {g : ℂ → ℂ} {A c Ch : ℝ}
    (hgb : ∀ t, ‖g t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t + A * Real.cosh t.re)) (hA0 : 0 ≤ A) (hE : transE0 (arg ν) t ≤ -c)
    (hC : Real.cosh t.re ≤ Ch) (hA : A * Ch ≤ c * ‖ν‖ / 2) :
    ‖g t‖ ≤ Real.exp (-(c * ‖ν‖ / 2)) := by
  refine (hgb t).trans (Real.exp_le_exp.2 ?_)
  have h1 : ‖ν‖ * transE0 (arg ν) t ≤ ‖ν‖ * -c := mul_le_mul_of_nonneg_left hE (norm_nonneg _)
  have h2 : A * Real.cosh t.re ≤ A * Ch :=
    mul_le_mul_of_nonneg_left hC hA0
  linarith

theorem cosh_le_one_add_sinh {v : ℝ} (hv : 0 ≤ v) : Real.cosh v ≤ 1 + Real.sinh v := by
  have := Real.cosh_sub_sinh v
  have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

/-- The generic tail bound for a path `v ↦ γ v` with `ℜγ(v) = ±v`. -/
theorem tail_transInt {ν : ℂ} {g : ℂ → ℂ} {A : ℝ} (hg : Differentiable ℂ g)
    (hgb : ∀ t, ‖g t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t + A * Real.cosh t.re)) (hAn : 0 ≤ A)
    {γ : ℝ → ℂ} (hγ : Continuous γ) (hre : ∀ v, |(γ v).re| = |v|)
    {v₀ c₀ c₁ : ℝ} (hv₀ : 0 ≤ v₀) (hc₁ : 0 < c₁) (hn : 1 ≤ ‖ν‖)
    (hA0 : A ≤ c₀ * ‖ν‖ / 2) (hA1 : A ≤ c₁ * ‖ν‖ / 2)
    (hE : ∀ v, v₀ < v → transE0 (arg ν) (γ v) ≤ -c₀ - c₁ * Real.sinh v) :
    IntegrableOn (fun v => g (γ v)) (Ioi v₀) ∧
      ‖∫ v in Ioi v₀, g (γ v)‖ ≤ 2 / c₁ * Real.exp (-(c₀ * ‖ν‖ / 2)) := by
  refine trans_tail_bound ((hg.continuous).comp hγ) hv₀ hc₁ hn hA0 hA1 fun v hv => ?_
  refine (hgb (γ v)).trans (Real.exp_le_exp.2 ?_)
  have hv0 : 0 ≤ v := by linarith
  have hch : Real.cosh (γ v).re ≤ 1 + Real.sinh v := by
    rw [← Real.cosh_abs, hre, abs_of_nonneg hv0]; exact cosh_le_one_add_sinh hv0
  have h1 : ‖ν‖ * transE0 (arg ν) (γ v) ≤ ‖ν‖ * (-c₀ - c₁ * Real.sinh v) :=
    mul_le_mul_of_nonneg_left (hE v hv) (norm_nonneg _)
  have h2 : A * Real.cosh (γ v).re ≤
      A * (1 + Real.sinh v) := mul_le_mul_of_nonneg_left hch hAn
  nlinarith

/-- The local integrals `∫_{−ρ}^0` and `∫_0^ρ` along the steepest ray `arg t = ψ`,
`ψ = π/3 − ph ν/3`. -/
noncomputable def transPsi (ν : ℂ) : ℝ := π / 3 - arg ν / 3

noncomputable def transLocL (ν a : ℂ) (ρ : ℝ) : ℂ := ∫ u in (0 : ℝ)..ρ, transInt ν a (-(u : ℂ))

noncomputable def transLocR (ν a : ℂ) (ρ : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..ρ, transInt ν a (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I)

/-- **The left part**: `∫_{−∞}^0 = ∫_{−ρ}^0 + O(e^{−c|ν|})`. -/
theorem left_far {ν : ℂ} {g : ℂ → ℂ} {A δ ρ cm K : ℝ} (hg : Differentiable ℂ g)
    (hgb : ∀ t, ‖g t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t + A * Real.cosh t.re)) (hA0 : 0 ≤ A) (hδ0 : 0 < δ) (hδ : δ ≤ π / 2)
    (hφ : |arg ν| ≤ π / 2 - δ) (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3) (hn : 1 ≤ ‖ν‖)
    (_hcm : 0 < cm) (hcm1 : cm ≤ Real.sin δ * (Real.sinh ρ - ρ)) (hcm2 : cm ≤ Real.sin δ / 4)
    (hK : Real.cosh 3 ≤ K) (hA : A * K ≤ cm * ‖ν‖ / 2) :
    IntegrableOn (fun u : ℝ => g (-(u : ℂ))) (Ioi 0) ∧
      ‖(∫ u in Iic (0 : ℝ), g u) - (∫ u in (0 : ℝ)..ρ, g (-(u : ℂ)))‖ ≤
        (3 + 8 / Real.sin δ) * Real.exp (-(cm * ‖ν‖ / 2)) := by
  have hφ1 : -(π / 2 - δ) ≤ arg ν := by linarith [neg_abs_le (arg ν)]
  have hφ2 : arg ν ≤ π / 2 - δ := (le_abs_self _).trans hφ
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hK1 : 1 ≤ K := (Real.one_le_cosh 3).trans hK
  have hA' : A ≤ cm * ‖ν‖ / 2 :=
    (le_mul_of_one_le_right hA0 hK1).trans hA
  -- the tail `(3, ∞)`
  have ht := tail_transInt hg hgb hA0 (ν := ν) (γ := fun v : ℝ => -(v : ℂ)) (by fun_prop)
    (fun v => by simp) (v₀ := 3) (c₀ := Real.sin δ / 4) (c₁ := Real.sin δ / 4) (by norm_num)
    (by positivity) hn (hA'.trans (by gcongr)) (hA'.trans (by gcongr))
    (fun v hv => re_E0_neg_far hδ0.le hδ hφ1 hφ2 hv.le)
  have hc : Continuous fun u : ℝ => g (-(u : ℂ)) :=
    (hg.continuous).comp (by fun_prop)
  have hint0 : IntegrableOn (fun u : ℝ => g (-(u : ℂ))) (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ => g (-(u : ℂ))) (Ioc 0 3) :=
      hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 3 by norm_num)]
    exact h1.union ht.1
  refine ⟨hint0, ?_⟩
  have hL : ∫ u in Iic (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g (-(u : ℂ)) := by
    have := integral_comp_neg_Ioi (0 : ℝ) (fun u : ℝ => g u)
    simp only [neg_zero, ofReal_neg] at this
    exact this.symm
  rw [hL, ← intervalIntegral.integral_interval_add_Ioi hint0 ht.1,
    ← intervalIntegral.integral_add_adjacent_intervals (b := ρ) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [show ∀ x y z : ℂ, x + y + z - x = y + z from fun x y z => by ring]
  have hmid : ‖∫ u in ρ..3, g (-(u : ℂ))‖ ≤ (3 - ρ) * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine norm_piece_le hρ3 fun u hu => ?_
    refine norm_transInt_le_of hgb hA0 (c := cm) (Ch := K) ?_ ?_ hA
    · exact (re_E0_neg_mid hδ0.le hδ hφ1 hφ2 hρ0.le hu.1).trans (by linarith)
    · simp only [neg_re, ofReal_re, Real.cosh_neg]
      refine le_trans ?_ hK
      rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [hu.1]), abs_of_pos (by norm_num : (0:ℝ) < 3)]
      exact hu.2
  have htail : ‖∫ u in Ioi (3 : ℝ), g (-(u : ℂ))‖ ≤
      8 / Real.sin δ * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine ht.2.trans ?_
    rw [show 2 / (Real.sin δ / 4) = 8 / Real.sin δ by field_simp; ring]
    gcongr
  calc _ ≤ ‖∫ u in ρ..3, g (-(u : ℂ))‖ + ‖∫ u in Ioi (3 : ℝ), g (-(u : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ (3 - ρ) * Real.exp (-(cm * ‖ν‖ / 2)) + 8 / Real.sin δ * Real.exp (-(cm * ‖ν‖ / 2)) :=
        add_le_add hmid htail
    _ ≤ _ := by
        have := Real.exp_pos (-(cm * ‖ν‖ / 2))
        nlinarith

theorem cosh_re_ray_le {u ψ : ℝ} (hu : 0 ≤ u) :
    Real.cosh (((u : ℂ) * cexp (ψ * I)).re) ≤ Real.cosh u := by
  rw [show (((u : ℂ) * cexp (ψ * I)).re) = u * Real.cos ψ by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]]
  rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg hu]
  exact mul_le_of_le_one_right hu (Real.abs_cos_le_one ψ)

/-- **The right part for `φ ≤ 0`**: `i∫_0^π + ∫_{πi}^{∞+πi} = ∫_0^ρ (ray) + O(e^{−c|ν|})`. -/
theorem right_far_neg {ν : ℂ} {g : ℂ → ℂ} {A δ ρ cm K : ℝ} (hg : Differentiable ℂ g)
    (hgb : ∀ t, ‖g t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t + A * Real.cosh t.re)) (hA0 : 0 ≤ A) (hδ0 : 0 < δ) (hδ : δ ≤ π / 2)
    (hφ1 : -(π / 2 - δ) ≤ arg ν) (hφ0 : arg ν ≤ 0) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hn : 1 ≤ ‖ν‖)
    (hcm : 0 < cm) (hcm1 : cm ≤ ρ ^ 3 / 20) (hcm2 : cm ≤ 1 / 8) (hcm3 : cm ≤ Real.sin δ / 4)
    (hK : Real.cosh 3 ≤ K) (hA : A * K ≤ cm * ‖ν‖ / 2) :
    IntegrableOn (fun u : ℝ => g (u + π * I)) (Ioi 0) ∧
      ‖(I * (∫ y in (0 : ℝ)..π, g (y * I)) +
          ∫ u in Ioi (0 : ℝ), g (u + π * I)) - (∫ u in (0 : ℝ)..ρ, g (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I))‖ ≤
        (2 + π + 4 / Real.sin δ) * Real.exp (-(cm * ‖ν‖ / 2)) := by
  set ψ := transPsi ν with hψdef
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hK1 : 1 ≤ K := (Real.one_le_cosh 3).trans hK
  have hA' : A ≤ cm * ‖ν‖ / 2 :=
    (le_mul_of_one_le_right hA0 hK1).trans hA
  have hψ1 : π / 3 ≤ ψ := by simp only [ψ, transPsi]; linarith
  have hψ2 : ψ ≤ π / 2 := by simp only [ψ, transPsi]; linarith
  have hcψ0 : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hψ2
  have hcψ1 : Real.cos ψ ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hψ1
  have hsψ : √3 / 2 ≤ Real.sin ψ := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ2 hψ1
  have hs2 : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
  -- the tail
  have ht := tail_transInt hg hgb hA0 (ν := ν) (γ := fun v : ℝ => (v : ℂ) + π * I) (by fun_prop)
    (fun v => by simp) (v₀ := 2 * Real.cos ψ) (c₀ := cm) (c₁ := Real.sin δ / 2) (by positivity)
    (by positivity) hn hA' (hA'.trans (by gcongr; linarith))
    (fun v hv => (re_E0_tail_neg hδ0.le hδ hφ1 hφ0 hv.le).trans (by gcongr))
  have hcπ : Continuous fun u : ℝ => g (u + π * I) :=
    (hg.continuous).comp (by fun_prop)
  have hint : IntegrableOn (fun u : ℝ => g (u + π * I)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 * Real.cos ψ by positivity)]
    exact (hcπ.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ht.1
  refine ⟨hint, ?_⟩
  rw [deform_neg (hg) ψ hcψ0 hint]
  have hcr : Continuous fun u : ℝ => g (u * cexp (ψ * I)) * cexp (ψ * I) :=
    ((hg.continuous).comp (by fun_prop)).mul continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ρ) (hcr.intervalIntegrable _ _)
    (hcr.intervalIntegrable _ _)]
  rw [show ∀ x y z w : ℂ, x + y + z + w - x = y + z + w from fun x y z w => by ring]
  -- the far ray
  have hray : ‖∫ u in ρ..2, g (u * cexp (ψ * I)) * cexp (ψ * I)‖ ≤
      (2 - ρ) * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine norm_piece_le (by linarith) fun u hu => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine norm_transInt_le_of hgb hA0 (c := cm) (Ch := K) ?_ ?_ hA
    · have h := re_E0_ray_le (arg ν) (le_trans hρ0.le hu.1) (hu.2.trans (by linarith [Real.pi_gt_three]))
      have hu3 : ρ ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hρ0.le hu.1 3
      simp only [ψ, transPsi] at *
      linarith
    · refine (cosh_re_ray_le (le_trans hρ0.le hu.1)).trans (le_trans ?_ hK)
      rw [Real.cosh_le_cosh, abs_of_nonneg (le_trans hρ0.le hu.1), abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith [hu.2]
  -- the vertical piece
  have hvert : ‖∫ y in (2 * Real.sin ψ)..π, g ((2 * Real.cos ψ : ℝ) + y * I) * I‖ ≤
      π * Real.exp (-(cm * ‖ν‖ / 2)) := by
    have hle : 2 * Real.sin ψ ≤ π := by linarith [Real.pi_gt_three]
    refine (norm_piece_le (K := Real.exp (-(cm * ‖ν‖ / 2))) hle fun y hy => ?_).trans ?_
    · rw [norm_mul, Complex.norm_I, mul_one]
      refine norm_transInt_le_of hgb hA0 (c := cm) (Ch := K) ?_ ?_ hA
      · have h3 : √3 ≤ y := by linarith [hy.1]
        have h := re_E0_vert_neg (v := 2 * Real.cos ψ) hφ0 (by linarith) (by positivity) (by linarith) h3 hy.2
        have hm := vert_neg_margin (by linarith) hφ0 (le_refl (2 * Real.cos ψ))
        simp only [ψ, transPsi] at *
        linarith
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        refine le_trans ?_ hK
        rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_pos (by norm_num : (0:ℝ) < 3)]
        linarith
    · have : π - 2 * Real.sin ψ ≤ π := by linarith [Real.sqrt_nonneg 3]
      gcongr
  have htail : ‖∫ u in Ioi (2 * Real.cos ψ), g (u + π * I)‖ ≤
      4 / Real.sin δ * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine ht.2.trans (le_of_eq ?_)
    field_simp
    norm_num
  calc _ ≤ ‖∫ u in ρ..2, g (u * cexp (ψ * I)) * cexp (ψ * I)‖ +
        ‖∫ y in (2 * Real.sin ψ)..π, g ((2 * Real.cos ψ : ℝ) + y * I) * I‖ +
        ‖∫ u in Ioi (2 * Real.cos ψ), g (u + π * I)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _) |>.trans (le_of_eq (by ring))
    _ ≤ (2 - ρ) * Real.exp (-(cm * ‖ν‖ / 2)) + π * Real.exp (-(cm * ‖ν‖ / 2)) +
        4 / Real.sin δ * Real.exp (-(cm * ‖ν‖ / 2)) := by gcongr
    _ ≤ _ := by
        have := Real.exp_pos (-(cm * ‖ν‖ / 2))
        nlinarith

/-- `U(δ) = 2(π + 1)/sin δ + 4`. -/
noncomputable def transU (δ : ℝ) : ℝ := 2 * (π + 1) / Real.sin δ + 4

theorem transU_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) : 4 ≤ transU δ := by
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  unfold transU
  have : 0 ≤ 2 * (π + 1) / Real.sin δ := by positivity
  linarith

theorem sinh_transU {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) :
    2 * (π + 1) ≤ Real.sinh (transU δ) * Real.sin δ := by
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hU := transU_ge hδ0 hδ
  have h1 : transU δ ≤ Real.sinh (transU δ) := Real.self_le_sinh_iff.2 (by linarith)
  have h2 : 2 * (π + 1) / Real.sin δ ≤ transU δ := by unfold transU; linarith
  rw [div_le_iff₀ hsδ] at h2
  nlinarith

/-- **The right part for `φ ≥ 0`**. -/
theorem right_far_pos {ν : ℂ} {g : ℂ → ℂ} {A δ ρ cm K : ℝ} (hg : Differentiable ℂ g)
    (hgb : ∀ t, ‖g t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t + A * Real.cosh t.re)) (hA0 : 0 ≤ A) (hδ0 : 0 < δ) (hδ : δ ≤ π / 2)
    (hφ0 : 0 ≤ arg ν) (hφ1 : arg ν ≤ π / 2 - δ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hn : 1 ≤ ‖ν‖)
    (hcm : 0 < cm) (hcm1 : cm ≤ ρ ^ 3 / 20) (hcm2 : cm ≤ 1 / 8) (hcm3 : cm ≤ Real.sin δ / 4)
    (hK : Real.cosh (transU δ) ≤ K) (hA : A * K ≤ cm * ‖ν‖ / 2) :
    IntegrableOn (fun u : ℝ => g (u + π * I)) (Ioi 0) ∧
      ‖(I * (∫ y in (0 : ℝ)..π, g (y * I)) +
          ∫ u in Ioi (0 : ℝ), g (u + π * I)) - (∫ u in (0 : ℝ)..ρ, g (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I))‖ ≤
        (2 * π + transU δ + 4 / Real.sin δ) * Real.exp (-(cm * ‖ν‖ / 2)) := by
  set ψ := transPsi ν with hψdef
  set U := transU δ
  have hU4 : 4 ≤ U := transU_ge hδ0 hδ
  have hUs := sinh_transU hδ0 hδ
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hsδ1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  have hK1 : 1 ≤ K := (Real.one_le_cosh _).trans hK
  have hKπ : Real.cosh π ≤ K := (Real.cosh_le_cosh.2 (by
    rw [abs_of_pos Real.pi_pos, abs_of_pos (by linarith)]; linarith [Real.pi_lt_d2])).trans hK
  have hA' : A ≤ cm * ‖ν‖ / 2 :=
    (le_mul_of_one_le_right hA0 hK1).trans hA
  have hψ1 : π / 6 ≤ ψ := by simp only [ψ, transPsi]; linarith
  have hψ2 : ψ ≤ π / 3 := by simp only [ψ, transPsi]; linarith
  have hsψ : 1 / 2 ≤ Real.sin ψ := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hψ1
  have hsψ' : Real.sin ψ ≤ √3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hψ2
  have hcψ : 1 / 2 ≤ Real.cos ψ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hψ2
  have hcψ1 : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hspos : 0 < Real.sin ψ := by linarith
  set uh := π / 2 / Real.sin ψ
  set v₁ := π / 2 * Real.cos ψ / Real.sin ψ
  have huh : uh ≤ π := by
    simp only [uh]; rw [div_le_iff₀ hspos]; nlinarith [Real.pi_pos]
  have huh1 : 1 ≤ uh := by
    simp only [uh]; rw [le_div_iff₀ hspos]; linarith [Real.pi_gt_three, Real.sin_le_one ψ]
  have hv₁U : v₁ ≤ U := by
    have : v₁ ≤ π := by
      simp only [v₁]; rw [div_le_iff₀ hspos]; nlinarith [Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have hv₁9 : 0.9 ≤ v₁ := by
    have h3 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [v₁]
    rw [le_div_iff₀ hspos]
    nlinarith [Real.pi_gt_d2]
  have hv₁4 : π / 4 ≤ arg ν → π / 2 ≤ v₁ := fun h => by
    have hψ4 : ψ ≤ π / 4 := by simp only [ψ, transPsi]; linarith
    have hcs : Real.sin ψ ≤ Real.cos ψ := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    simp only [v₁]; rw [le_div_iff₀ hspos]; nlinarith [Real.pi_pos]
  -- the tail
  have ht := tail_transInt hg hgb hA0 (ν := ν) (γ := fun v : ℝ => (v : ℂ) + π * I) (by fun_prop)
    (fun v => by simp) (v₀ := U) (c₀ := cm) (c₁ := Real.sin δ / 2) (by linarith)
    (by positivity) hn hA' (hA'.trans (by gcongr; linarith))
    (fun v hv => (re_E0_tail_pos hδ0 hδ hφ0 hφ1 (by linarith) hUs hv.le).trans (by gcongr; linarith))
  have hcπ : Continuous fun u : ℝ => g (u + π * I) :=
    (hg.continuous).comp (by fun_prop)
  have hint : IntegrableOn (fun u : ℝ => g (u + π * I)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ U by linarith)]
    exact (hcπ.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ht.1
  refine ⟨hint, ?_⟩
  rw [deform_pos (hg) hspos (U := U) (by linarith) hint]
  have hcr : Continuous fun u : ℝ => g (u * cexp (ψ * I)) * cexp (ψ * I) :=
    ((hg.continuous).comp (by fun_prop)).mul continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ρ) (hcr.intervalIntegrable _ _)
    (hcr.intervalIntegrable _ _)]
  rw [show ∀ x y z w q : ℂ, x + y + z + w + q - x = y + z + w + q from fun x y z w q => by ring]
  have e := Real.exp_pos (-(cm * ‖ν‖ / 2))
  have hray : ‖∫ u in ρ..uh, g (u * cexp (ψ * I)) * cexp (ψ * I)‖ ≤
      π * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine (norm_piece_le (K := Real.exp (-(cm * ‖ν‖ / 2))) (by linarith) fun u hu => ?_).trans
      (by gcongr; linarith)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine norm_transInt_le_of hgb hA0 (c := cm) (Ch := K) ?_ ?_ hA
    · have h := re_E0_ray_le (arg ν) (le_trans hρ0.le hu.1) (hu.2.trans huh)
      have hu3 : ρ ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hρ0.le hu.1 3
      simp only [ψ, transPsi] at *
      linarith
    · refine (cosh_re_ray_le (le_trans hρ0.le hu.1)).trans (le_trans ?_ hKπ)
      rw [Real.cosh_le_cosh, abs_of_nonneg (le_trans hρ0.le hu.1), abs_of_pos Real.pi_pos]
      linarith [hu.2]
  have hhor : ‖∫ v in v₁..U, g (v + (π / 2 : ℝ) * I) * 1‖ ≤
      U * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine (norm_piece_le (K := Real.exp (-(cm * ‖ν‖ / 2))) hv₁U fun v hv => ?_).trans
      (by gcongr; linarith)
    rw [mul_one]
    refine norm_transInt_le_of hgb hA0 (c := cm) (Ch := K) ?_ ?_ hA
    · exact (re_E0_half_pi_le hφ0 (by linarith) (by linarith [hv.1])
        (fun h => (hv₁4 h).trans hv.1)).trans (by linarith)
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      refine le_trans ?_ hK
      rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [hv.1]), abs_of_nonneg (by linarith)]
      exact hv.2
  have hvert : ‖∫ y in (π / 2)..π, g (U + y * I) * I‖ ≤
      π * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine (norm_piece_le (K := Real.exp (-(cm * ‖ν‖ / 2))) (by linarith [Real.pi_pos])
      fun y hy => ?_).trans (by gcongr; linarith [Real.pi_pos])
    rw [norm_mul, Complex.norm_I, mul_one]
    refine norm_transInt_le_of hgb hA0 (c := cm) (Ch := K) ?_ ?_ hA
    · exact (re_E0_vert_U hδ0 hδ hφ0 hφ1 (by linarith) (by linarith) hy.1 hy.2).trans (by linarith)
    · simpa using hK
  have htail : ‖∫ u in Ioi U, g (u + π * I)‖ ≤
      4 / Real.sin δ * Real.exp (-(cm * ‖ν‖ / 2)) := by
    refine ht.2.trans (le_of_eq ?_)
    field_simp
    norm_num
  calc _ ≤ ‖∫ u in ρ..uh, g (u * cexp (ψ * I)) * cexp (ψ * I)‖ +
        ‖∫ v in v₁..U, g (v + (π / 2 : ℝ) * I) * 1‖ +
        ‖∫ y in (π / 2)..π, g (U + y * I) * I‖ +
        ‖∫ u in Ioi U, g (u + π * I)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr ?_ + _
        refine (norm_add_le _ _).trans ?_
        gcongr ?_ + _
        exact norm_add_le _ _
    _ ≤ π * Real.exp (-(cm * ‖ν‖ / 2)) + U * Real.exp (-(cm * ‖ν‖ / 2)) +
        π * Real.exp (-(cm * ‖ν‖ / 2)) + 4 / Real.sin δ * Real.exp (-(cm * ‖ν‖ / 2)) := by gcongr
    _ = _ := by ring

/-- The exponent rate `c_m(δ, ρ)` of the far part. -/
noncomputable def transCm (δ ρ : ℝ) : ℝ :=
  min (min (Real.sin δ * (Real.sinh ρ - ρ)) (Real.sin δ / 4)) (min (ρ ^ 3 / 20) (1 / 8))

/-- The constant of the far part. -/
noncomputable def transCf (δ : ℝ) : ℝ :=
  (3 + 8 / Real.sin δ) + ((2 + π + 4 / Real.sin δ) + (2 * π + transU δ + 4 / Real.sin δ))

theorem transCm_pos {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (hρ0 : 0 < ρ) : 0 < transCm δ ρ := by
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hshρ : 0 < Real.sinh ρ - ρ := by linarith [Real.self_lt_sinh_iff.2 hρ0]
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))

/-- **The far part, for any entire integrand** `g` with
`|g(t)| ≤ exp(|ν| ℜE₀(t) + A cosh ℜt)` and `A cosh U(δ) ≤ c_m|ν|/2`: the 10.9.18 contour equals the
two local integrals up to `C_f e^{−c_m|ν|/2}`. -/
theorem trans_far_generic {ν : ℂ} {g : ℂ → ℂ} {A δ ρ : ℝ} (hg : Differentiable ℂ g)
    (hgb : ∀ t, ‖g t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t + A * Real.cosh t.re)) (hA0 : 0 ≤ A)
    (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hφ : |arg ν| ≤ π / 2 - δ)
    (hn : 1 ≤ ‖ν‖) (hA : A * Real.cosh (transU δ) ≤ transCm δ ρ * ‖ν‖ / 2) :
    ‖((∫ u in Iic (0 : ℝ), g u) + ((I * ∫ y in (0 : ℝ)..π, g (y * I)) +
        ∫ u in Ioi (0 : ℝ), g (u + π * I))) -
      ((∫ u in (0 : ℝ)..ρ, g (-(u : ℂ))) +
        ∫ u in (0 : ℝ)..ρ, g (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I))‖ ≤
      transCf δ * Real.exp (-(transCm δ ρ / 2 * ‖ν‖)) := by
  set cm := transCm δ ρ
  have hcm : 0 < cm := transCm_pos hδ0 hδ hρ0
  have hcm1 : cm ≤ Real.sin δ * (Real.sinh ρ - ρ) := (min_le_left _ _).trans (min_le_left _ _)
  have hcm2 : cm ≤ Real.sin δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hcm3 : cm ≤ ρ ^ 3 / 20 := (min_le_right _ _).trans (min_le_left _ _)
  have hcm4 : cm ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  set K := Real.cosh (transU δ)
  have hU4 := transU_ge hδ0 hδ
  have hK3 : Real.cosh 3 ≤ K := Real.cosh_le_cosh.2 (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_pos (by linarith)]; linarith)
  have hφ1 : -(π / 2 - δ) ≤ arg ν := by linarith [neg_abs_le (arg ν)]
  have hφ2 : arg ν ≤ π / 2 - δ := (le_abs_self _).trans hφ
  obtain ⟨-, hL⟩ := left_far hg hgb hA0 hδ0 hδ hφ hρ0 (by linarith) hn hcm hcm1 hcm2 hK3 (hA.trans' (by
    gcongr))
  rw [show ∀ x y z w : ℂ, x + y - (z + w) = (x - z) + (y - w) from fun x y z w => by ring]
  have he := Real.exp_pos (-(cm * ‖ν‖ / 2))
  have hexp : Real.exp (-(cm * ‖ν‖ / 2)) = Real.exp (-(cm / 2 * ‖ν‖)) := by ring_nf
  unfold transCf
  rcases le_total (arg ν) 0 with h | h
  · obtain ⟨-, hRt⟩ := right_far_neg hg hgb hA0 hδ0 hδ hφ1 h hρ0 hρ1 hn hcm hcm3 hcm4 hcm2 hK3
      (hA.trans' (by gcongr))
    refine (norm_add_le _ _).trans ?_
    rw [← hexp]
    have : 0 ≤ (2 * π + transU δ + 4 / Real.sin δ) * Real.exp (-(cm * ‖ν‖ / 2)) := by
      have := Real.pi_pos; positivity
    nlinarith
  · obtain ⟨-, hRt⟩ := right_far_pos hg hgb hA0 hδ0 hδ h hφ2 hρ0 hρ1 hn hcm hcm3 hcm4 hcm2 le_rfl hA
    refine (norm_add_le _ _).trans ?_
    rw [← hexp]
    have : 0 ≤ (2 + π + 4 / Real.sin δ) * Real.exp (-(cm * ‖ν‖ / 2)) := by
      have := Real.pi_pos; positivity
    nlinarith

/-- **Item 1: the far part of the contour**. For `|ph ν| ≤ ½π − δ` and `|ν|` large,
`πi H⁽¹⁾_ν(ν + aν^{1/3})` equals the two local integrals `∫_{−ρ}^0 + ∫_0^{ρe^{iψ}}` up to
`O(e^{−c|ν|})`, uniformly for `‖a‖ ≤ A`. -/
theorem transH1_far_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C c R : ℝ, 0 < c ∧ ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * hankelH1 ν (transX ν a) - (transLocL ν a ρ + transLocR ν a ρ)‖ ≤
        C * Real.exp (-(c * ‖ν‖)) := by
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  set cm := transCm δ ρ
  have hcm : 0 < cm := transCm_pos hδ0 hδ hρ0
  set K := Real.cosh (transU δ)
  have hK0 : 0 ≤ K := (Real.cosh_pos _).le
  refine ⟨transCf δ, cm / 2,
    max 1 (max ((A * K / (cm / 2)) ^ 3) ((A / (Real.sin δ / 2)) ^ 3)), by positivity,
    fun a ha ν hφ hR => ?_⟩
  have hR' : max 1 (max ((‖a‖ * K / (cm / 2)) ^ 3) ((‖a‖ / (Real.sin δ / 2)) ^ 3)) ≤ ‖ν‖ := by
    refine le_trans ?_ hR
    gcongr
  clear hR
  have hR := hR'
  have hn : 1 ≤ ‖ν‖ := (le_max_left _ _).trans hR
  have hν0 : ν ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
  have hA : ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) * K ≤ cm * ‖ν‖ / 2 := by
    have := cbrt_small (K := ‖a‖ * K) (k := cm / 2) (by positivity) (by positivity) hn
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
    linarith
  have hφ1 : -(π / 2 - δ) ≤ arg ν := by linarith [neg_abs_le (arg ν)]
  have hφ2 : arg ν ≤ π / 2 - δ := (le_abs_self _).trans hφ
  -- `ℜx > 0`
  have hx : 0 < (transX ν a).re := by
    have h1 : ‖ν‖ * Real.sin δ ≤ ν.re := by
      have hc := cos_ge_sin_delta hδ0.le hδ hφ1 hφ2
      rw [Complex.cos_arg hν0] at hc
      have : 0 < ‖ν‖ := by linarith
      rw [le_div_iff₀ this] at hc; linarith
    have h2 : ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) ≤ Real.sin δ / 2 * ‖ν‖ :=
      cbrt_small (by positivity) (norm_nonneg _) hn ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
    have h3 : -(‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ)) ≤ (a * ν ^ (1 / 3 : ℂ)).re := by
      have := Complex.abs_re_le_norm (a * ν ^ (1 / 3 : ℂ))
      rw [norm_mul, norm_cbrt] at this
      linarith [neg_abs_le (a * ν ^ (1 / 3 : ℂ)).re]
    rw [transX, add_re]
    nlinarith
  have hrep : π * I * hankelH1 ν (transX ν a) = (∫ u in Iic (0 : ℝ), transInt ν a u) +
      ((I * ∫ y in (0 : ℝ)..π, transInt ν a (y * I)) + ∫ u in Ioi (0 : ℝ), transInt ν a (u + π * I)) := by
    rw [dlmf_10_9_18_H1 ν hx]
    have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    simp only [transInt]
    field_simp
    ring
  rw [hrep, transLocL, transLocR]
  exact trans_far_generic (differentiable_transInt ν a) (norm_transInt_le ν a) (by positivity)
    hδ0 hδ hρ0 hρ1 hφ hn hA

theorem transH1_far {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ C c R : ℝ, 0 < c ∧ ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * hankelH1 ν (transX ν a) - (transLocL ν a ρ + transLocR ν a ρ)‖ ≤
        C * Real.exp (-(c * ‖ν‖)) := by
  obtain ⟨C, c, R, hc, h⟩ := transH1_far_unif hδ0 hδ (A := ‖a‖) hρ0 hρ1
  exact ⟨C, c, R, hc, h a le_rfl⟩

end Azurite.DLMF
