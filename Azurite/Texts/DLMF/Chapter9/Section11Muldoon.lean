/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

/-!
# DLMF 9.11.4 (Muldoon's integral)

`Ai²(z) + Bi²(z) = π^{−3/2} ∫_0^∞ exp(zt − t³/12) t^{−1/2} dt` for every complex `z`.

Method. The moments `I_k(z) = ∫_0^∞ t^{k−1/2} e^{zt − t³/12} dt` (`muldoonI`) are entire with
`I_k′ = I_{k+1}` (differentiation under the integral sign, dominated by
`t^{k+1/2} e^{(ℜz₀+1)t − t³/12}`), and `I₃ − 4zI₁ − 2I₀ = 0`, because the integrand is
`−4 d/dt[t^{1/2} e^{zt − t³/12}]`. So `I₀` and `Ai² + Bi²` both solve 9.11.1. Their values and first
two derivatives at `0` agree: `I_k(0) = 12^{(2k+1)/6} Γ((2k+1)/6)/3`, compared with `4c₁²`, `4c₁c₂`,
`8c₂²` by Legendre's duplication formula and the reflection formula. An entire solution of 9.11.1
with zero initial data vanishes: differentiating the equation `n` times gives
`w^{(n+3)}(0) = (4n + 2) w^{(n)}(0)`, so every Taylor coefficient at `0` is zero (`ode3_eq_zero`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Uniqueness for 9.11.1 -/

/-- An entire solution of `w‴ = 4zw′ + 2w` (9.11.1) with `w(0) = w′(0) = w″(0) = 0` vanishes. -/
theorem ode3_eq_zero {f f₁ f₂ : ℂ → ℂ} (h₀ : ∀ z, HasDerivAt f (f₁ z) z)
    (h₁ : ∀ z, HasDerivAt f₁ (f₂ z) z) (h₂ : ∀ z, HasDerivAt f₂ (4 * z * f₁ z + 2 * f z) z)
    (i₀ : f 0 = 0) (i₁ : f₁ 0 = 0) (i₂ : f₂ 0 = 0) (z : ℂ) : f z = 0 := by
  have hf : Differentiable ℂ f := fun z => (h₀ z).differentiableAt
  have e1 : deriv f = f₁ := funext fun z => (h₀ z).deriv
  have e2 : deriv f₁ = f₂ := funext fun z => (h₁ z).deriv
  have d1 : iteratedDeriv 1 f = f₁ := by rw [iteratedDeriv_one, e1]
  have d2 : iteratedDeriv 2 f = f₂ := by rw [iteratedDeriv_succ, d1, e2]
  have d3 : iteratedDeriv 3 f = fun z => 4 * z * f₁ z + 2 * f z := by
    rw [iteratedDeriv_succ, d2]; exact funext fun z => (h₂ z).deriv
  have hd : ∀ k z, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f z) z := fun k z => by
    rw [iteratedDeriv_succ]
    exact (hf.contDiff.differentiable_iteratedDeriv' k z).hasDerivAt
  have hrec : ∀ n : ℕ, iteratedDeriv (n + 3) f =
      fun z => 4 * z * iteratedDeriv (n + 1) f z + (4 * n + 2) * iteratedDeriv n f z := by
    intro n
    induction n with
    | zero =>
      rw [d3, zero_add, d1]
      funext z
      simp
    | succ n ih =>
      funext z
      rw [show n + 1 + 3 = n + 3 + 1 by ring, iteratedDeriv_succ, ih]
      have h : HasDerivAt
          (fun z => 4 * z * iteratedDeriv (n + 1) f z + (4 * n + 2) * iteratedDeriv n f z)
          (4 * iteratedDeriv (n + 1) f z + 4 * z * iteratedDeriv (n + 1 + 1) f z
            + (4 * n + 2) * iteratedDeriv (n + 1) f z) z :=
        ((((hasDerivAt_id z).const_mul (4 : ℂ)).mul (hd (n + 1) z)).add
          ((hd n z).const_mul ((4 * n + 2 : ℂ)))).congr_deriv (by simp only [id_eq]; ring)
      rw [h.deriv]
      push_cast
      ring
  have a : ∀ n, iteratedDeriv n f 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simpa using i₀
      | 1 => rw [d1]; exact i₁
      | 2 => rw [d2]; exact i₂
      | m + 3 => rw [hrec m]; simp [ih m (by omega)]
  rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf]
  simp [a]

/-! ### Bounds -/

theorem muldoon_exp_le (B : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (B * t - t ^ 3 / 12) ≤
      Real.exp (4 * (B ^ 2 + |B|)) * Real.exp (-(1 / 24) * t ^ (3 : ℝ)) := by
  rw [← Real.exp_add, Real.exp_le_exp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set s := |B|
  have hs : 0 ≤ s := abs_nonneg B
  have hB : B * t ≤ s * t := mul_le_mul_of_nonneg_right (le_abs_self B) ht
  have hB2 : B ^ 2 = s ^ 2 := (sq_abs B).symm
  suffices s * t ≤ 4 * (s ^ 2 + s) + t ^ 3 / 24 by rw [hB2]; linarith
  rcases le_or_gt (24 * s) (t ^ 2) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h ht]
  · have hK : 0 ≤ 4 * (s ^ 2 + s) := by positivity
    have hst : (s * t) ^ 2 ≤ (4 * (s ^ 2 + s)) ^ 2 := by
      have : (s * t) ^ 2 = s ^ 2 * t ^ 2 := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left h.le (sq_nonneg s), pow_nonneg hs 3, pow_nonneg hs 4,
        sq_nonneg s]
    have := (pow_le_pow_iff_left₀ (mul_nonneg hs ht) hK (by norm_num : (2 : ℕ) ≠ 0)).1 hst
    have : 0 ≤ t ^ 3 / 24 := by positivity
    linarith

theorem integrableOn_muldoon {a : ℝ} (ha : -1 < a) (B : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ a * Real.exp (B * t - t ^ 3 / 12)) (Ioi 0) := by
  have hI := (integrableOn_rpow_mul_exp_neg_mul_rpow ha (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 1 / 24)).const_mul (Real.exp (4 * (B ^ 2 + |B|)))
  refine hI.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht : (0 : ℝ) < t := ht
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')).mul
      (Real.continuous_exp.continuousAt.comp (by fun_prop))).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : (0 : ℝ) < t := ht
    have h1 := Real.rpow_pos_of_pos ht a
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc t ^ a * Real.exp (B * t - t ^ 3 / 12)
        ≤ t ^ a * (Real.exp (4 * (B ^ 2 + |B|)) * Real.exp (-(1 / 24) * t ^ (3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (muldoon_exp_le B ht.le) h1.le
      _ = _ := by ring

/-! ### The moments `I_k(z)` -/

/-- `t^{k−1/2} e^{zt − t³/12}`. -/
noncomputable def muldoonF (k : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ((t ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * cexp (z * t - (t : ℂ) ^ 3 / 12)

/-- `I_k(z) = ∫_0^∞ t^{k−1/2} e^{zt − t³/12} dt`. -/
noncomputable def muldoonI (k : ℕ) (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), muldoonF k z t

theorem norm_muldoonF (k : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖muldoonF k z t‖ = t ^ ((k : ℝ) - 1 / 2) * Real.exp (z.re * t - t ^ 3 / 12) := by
  rw [muldoonF, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht _), Complex.norm_exp]
  congr 2
  simp [← ofReal_pow]

theorem continuousOn_muldoonF (k : ℕ) (z : ℂ) : ContinuousOn (muldoonF k z) (Ioi 0) := by
  intro t ht
  have ht : (0 : ℝ) < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  unfold muldoonF
  exact (continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne'))).mul
    (by fun_prop)

theorem integrableOn_muldoonF (k : ℕ) (z : ℂ) : IntegrableOn (muldoonF k z) (Ioi 0) := by
  refine (integrableOn_muldoon (a := (k : ℝ) - 1 / 2) (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith) z.re).mono' ((continuousOn_muldoonF k z).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [norm_muldoonF k z ht]

theorem hasDerivAt_muldoonF (k : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun z => muldoonF k z t) (muldoonF (k + 1) z t) z := by
  have h := ((((hasDerivAt_id z).mul_const (t : ℂ)).sub_const ((t : ℂ) ^ 3 / 12)).cexp).const_mul
    (((t ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ))
  refine h.congr_deriv ?_
  simp only [id_eq, one_mul, muldoonF]
  have : t ^ (((k + 1 : ℕ) : ℝ) - 1 / 2) = t ^ ((k : ℝ) - 1 / 2) * t := by
    rw [show ((k + 1 : ℕ) : ℝ) - 1 / 2 = ((k : ℝ) - 1 / 2) + 1 by push_cast; ring,
      Real.rpow_add_one ht.ne']
  rw [this]
  push_cast
  ring

/-- `I_k′ = I_{k+1}`. -/
theorem hasDerivAt_muldoonI (k : ℕ) (z₀ : ℂ) :
    HasDerivAt (muldoonI k) (muldoonI (k + 1) z₀) z₀ := by
  set bound : ℝ → ℝ := fun t =>
    t ^ (((k + 1 : ℕ) : ℝ) - 1 / 2) * Real.exp ((z₀.re + 1) * t - t ^ 3 / 12)
  have hbound : IntegrableOn bound (Ioi 0) := integrableOn_muldoon (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    push_cast; linarith) _
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z t => muldoonF k z t) (F' := fun z t => muldoonF (k + 1) z t) (x₀ := z₀)
    (bound := bound) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z =>
      (continuousOn_muldoonF k z).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_muldoonF k z₀)
    ((continuousOn_muldoonF (k + 1) z₀).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht z hz => by
      have ht : (0 : ℝ) < t := ht
      rw [norm_muldoonF _ _ ht]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_pos_of_pos ht _).le
      have : z.re ≤ z₀.re + 1 := by
        have h1 := Metric.mem_ball.1 hz
        rw [dist_eq_norm] at h1
        have := abs_re_le_norm (z - z₀)
        rw [sub_re] at this
        linarith [le_abs_self (z.re - z₀.re)]
      nlinarith))
    hbound
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht z _ =>
      hasDerivAt_muldoonF k ht z))
  exact this.2

/-- `I₃ − 4zI₁ − 2I₀ = 0`: the integrand is `−4 d/dt[t^{1/2} e^{zt − t³/12}]`. -/
theorem muldoonI_ode (z : ℂ) : muldoonI 3 z - 4 * z * muldoonI 1 z - 2 * muldoonI 0 z = 0 := by
  set g : ℝ → ℂ := fun t => ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (z * t - (t : ℂ) ^ 3 / 12)
  set g' : ℝ → ℂ := fun t =>
    -(1 / 4 : ℂ) * (muldoonF 3 z t - 4 * z * muldoonF 1 z t - 2 * muldoonF 0 z t)
  have hcont : Continuous g := by
    refine (continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num))).mul ?_
    fun_prop
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')).ofReal_comp
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := ((hc.const_mul z).sub ((hc.pow 3).div_const 12)).cexp
    refine (h1.mul h2).congr_deriv ?_
    simp only [g', muldoonF]
    have r0 : t ^ ((0 : ℕ) - 1 / 2 : ℝ) = t ^ (-(1 / 2) : ℝ) := by norm_num
    have r1 : t ^ ((1 : ℕ) - 1 / 2 : ℝ) = t * t ^ (-(1 / 2) : ℝ) := by
      rw [show ((1 : ℕ) : ℝ) - 1 / 2 = 1 + -(1 / 2) by norm_num, Real.rpow_add ht, Real.rpow_one]
    have r3 : t ^ ((3 : ℕ) - 1 / 2 : ℝ) = t ^ 3 * t ^ (-(1 / 2) : ℝ) := by
      rw [show ((3 : ℕ) : ℝ) - 1 / 2 = 3 + -(1 / 2) by norm_num, Real.rpow_add ht,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have rh : t ^ (1 / 2 - 1 : ℝ) = t ^ (-(1 / 2) : ℝ) := by norm_num
    have rh2 : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
    rw [r0, r1, r3, rh, rh2]
    simp only [Pi.sub_apply, Pi.pow_apply]
    push_cast
    ring
  have hint : IntegrableOn g' (Ioi 0) :=
    (((integrableOn_muldoonF 3 z).sub ((integrableOn_muldoonF 1 z).const_mul (4 * z))).sub
      ((integrableOn_muldoonF 0 z).const_mul 2)).const_mul (-(1 / 4 : ℂ))
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hK : Tendsto (fun t : ℝ => Real.exp (4 * (z.re ^ 2 + |z.re|)) *
        (24 * ((t / 24) ^ 1 * Real.exp (-(t / 24))))) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 24))
      simpa using (this.const_mul 24).const_mul (Real.exp (4 * (z.re ^ 2 + |z.re|)))
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hn : ‖g t‖ = t ^ (1 / 2 : ℝ) * Real.exp (z.re * t - t ^ 3 / 12) := by
      simp only [g]
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
        Complex.norm_exp]
      congr 2
      simp [← ofReal_pow]
    rw [hn]
    have e1 := muldoon_exp_le z.re ht0.le
    have e2 : t ^ (1 / 2 : ℝ) ≤ t := by
      calc t ^ (1 / 2 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
        _ = t := Real.rpow_one t
    have e3 : Real.exp (-(1 / 24) * t ^ (3 : ℝ)) ≤ Real.exp (-(t / 24)) := by
      refine Real.exp_le_exp.2 ?_
      have : t ≤ t ^ (3 : ℝ) := by
        calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      linarith
    have hE := Real.exp_pos (4 * (z.re ^ 2 + |z.re|))
    calc t ^ (1 / 2 : ℝ) * Real.exp (z.re * t - t ^ 3 / 12)
        ≤ t * (Real.exp (4 * (z.re ^ 2 + |z.re|)) * Real.exp (-(t / 24))) :=
          mul_le_mul e2 (e1.trans (mul_le_mul_of_nonneg_left e3 hE.le)) (Real.exp_pos _).le
            ht0.le
      _ = _ := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd hint hlim
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at h
  simp only [g'] at h
  have i3 := integrableOn_muldoonF 3 z
  have i1 := (integrableOn_muldoonF 1 z).const_mul (4 * z)
  have i0 := (integrableOn_muldoonF 0 z).const_mul 2
  rw [integral_const_mul,
    integral_sub (f := fun a => muldoonF 3 z a - 4 * z * muldoonF 1 z a)
      (g := fun a => 2 * muldoonF 0 z a) (i3.sub i1) i0,
    integral_sub (f := fun a => muldoonF 3 z a) (g := fun a => 4 * z * muldoonF 1 z a) i3 i1,
    integral_const_mul, integral_const_mul] at h
  unfold muldoonI
  linear_combination (-4 : ℂ) * h

/-- `I_k(0) = 12^{(k+1/2)/3} Γ((k+1/2)/3)/3`. -/
theorem muldoonI_zero (k : ℕ) :
    muldoonI k 0 = (((1 / 12 : ℝ) ^ (-((k : ℝ) - 1 / 2 + 1) / 3) * (1 / 3) *
      Real.Gamma (((k : ℝ) - 1 / 2 + 1) / 3) : ℝ) : ℂ) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := (k : ℝ) - 1 / 2) (b := 1 / 12)
    (by norm_num) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith) (by norm_num)
  rw [← h, muldoonI, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [muldoonF, zero_mul, zero_sub]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  congr 2
  ring

/-! ### 9.11.4 -/

theorem one_div_twelve_rpow_neg (x : ℝ) : (1 / 12 : ℝ) ^ (-x) = (12 : ℝ) ^ x := by
  rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]

theorem twelve_rpow_sixth :
    (12 : ℝ) ^ (1 / 6 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 6 : ℝ) := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem twelve_rpow_nat_sixth (n : ℕ) :
    (12 : ℝ) ^ ((n : ℝ) / 6) = ((2 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 6 : ℝ)) ^ n := by
  rw [← twelve_rpow_sixth, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- The Γ facts used below, with `a = 2^{1/3}`, `b = 3^{1/6}`. -/
theorem muldoon_gamma_facts :
    ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 ∧ ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 3 ∧
    Real.sqrt 3 = ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 3 ∧
    (3 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 4 ∧
    (3 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 2 ∧
    Real.Gamma (1 / 6) * Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * Real.sqrt π ∧
    Real.Gamma (1 / 3) * Real.Gamma (5 / 6) =
      Real.Gamma (2 / 3) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt π := by
  have pw : ∀ (x y : ℝ) (n : ℕ), 0 ≤ x → (x ^ y) ^ n = x ^ (y * n) := fun x y n hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pw _ _ _ (by norm_num)]; norm_num
  · rw [pw _ _ _ (by norm_num)]; norm_num
  · rw [pw _ _ _ (by norm_num), Real.sqrt_eq_rpow]; norm_num
  · rw [pw _ _ _ (by norm_num), Real.rpow_neg (by norm_num), one_div]; norm_num
  · rw [pw _ _ _ (by norm_num), Real.rpow_neg (by norm_num), one_div]; norm_num
  · have h := Real.Gamma_mul_Gamma_add_half (1 / 6)
    rw [pw _ _ _ (by norm_num)]
    norm_num at h ⊢
    rw [h]
  · have h := Real.Gamma_mul_Gamma_add_half (1 / 3)
    norm_num at h ⊢
    rw [h]

theorem muldoon_const_zero :
    (1 / 12 : ℝ) ^ (-(((0 : ℕ) : ℝ) - 1 / 2 + 1) / 3) * (1 / 3) *
      Real.Gamma ((((0 : ℕ) : ℝ) - 1 / 2 + 1) / 3) = 4 * Airy.c₁ ^ 2 * (π * Real.sqrt π) := by
  obtain ⟨ha, hb, h3, hb4, -, hd, -⟩ := muldoon_gamma_facts
  have hr := gamma_third_mul_gamma_two_thirds
  rw [show -(((0 : ℕ) : ℝ) - 1 / 2 + 1) / 3 = -((1 : ℕ) / 6 : ℝ) by norm_num,
    show (((0 : ℕ) : ℝ) - 1 / 2 + 1) / 3 = 1 / 6 by norm_num, one_div_twelve_rpow_neg,
    twelve_rpow_nat_sixth, Airy.c₁, hb4]
  set a := (2 : ℝ) ^ (1 / 3 : ℝ)
  set b := (3 : ℝ) ^ (1 / 6 : ℝ)
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have g2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have g16 : Real.Gamma (1 / 6) =
      Real.Gamma (1 / 3) * a ^ 2 * Real.sqrt π / Real.Gamma (2 / 3) := by
    rw [eq_div_iff g2, hd]
  have g1 : Real.Gamma (1 / 3) = 2 * π / b ^ 3 / Real.Gamma (2 / 3) := by
    rw [eq_div_iff g2, hr, h3]
  rw [g16, g1]
  field_simp
  linear_combination 2 * b ^ 6 * ha + 4 * hb

theorem muldoon_const_one :
    (1 / 12 : ℝ) ^ (-(((1 : ℕ) : ℝ) - 1 / 2 + 1) / 3) * (1 / 3) *
      Real.Gamma ((((1 : ℕ) : ℝ) - 1 / 2 + 1) / 3) = 4 * Airy.c₁ * Airy.c₂ * (π * Real.sqrt π) := by
  obtain ⟨ha, hb, h3, hb4, hb2, -, -⟩ := muldoon_gamma_facts
  have hr := gamma_third_mul_gamma_two_thirds
  rw [show -(((1 : ℕ) : ℝ) - 1 / 2 + 1) / 3 = -((3 : ℕ) / 6 : ℝ) by norm_num,
    show (((1 : ℕ) : ℝ) - 1 / 2 + 1) / 3 = 1 / 2 by norm_num, one_div_twelve_rpow_neg,
    twelve_rpow_nat_sixth, Airy.c₁, Airy.c₂, hb4, hb2, Real.Gamma_one_half_eq]
  set a := (2 : ℝ) ^ (1 / 3 : ℝ)
  set b := (3 : ℝ) ^ (1 / 6 : ℝ)
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have g2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have g1 : Real.Gamma (1 / 3) = 2 * π / b ^ 3 / Real.Gamma (2 / 3) := by
    rw [eq_div_iff g2, hr, h3]
  rw [g1]
  field_simp
  linear_combination 2 * b ^ 6 * ha + 4 * hb

theorem muldoon_const_two :
    (1 / 12 : ℝ) ^ (-(((2 : ℕ) : ℝ) - 1 / 2 + 1) / 3) * (1 / 3) *
      Real.Gamma ((((2 : ℕ) : ℝ) - 1 / 2 + 1) / 3) = 8 * Airy.c₂ ^ 2 * (π * Real.sqrt π) := by
  obtain ⟨ha, hb, h3, -, hb2, -, hd⟩ := muldoon_gamma_facts
  have hr := gamma_third_mul_gamma_two_thirds
  rw [show -(((2 : ℕ) : ℝ) - 1 / 2 + 1) / 3 = -((5 : ℕ) / 6 : ℝ) by norm_num,
    show (((2 : ℕ) : ℝ) - 1 / 2 + 1) / 3 = 5 / 6 by norm_num, one_div_twelve_rpow_neg,
    twelve_rpow_nat_sixth, Airy.c₂, hb2]
  set a := (2 : ℝ) ^ (1 / 3 : ℝ)
  set b := (3 : ℝ) ^ (1 / 6 : ℝ)
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have g1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have g56 : Real.Gamma (5 / 6) = Real.Gamma (2 / 3) * a * Real.sqrt π / Real.Gamma (1 / 3) := by
    rw [eq_div_iff g1, mul_comm, hd]
  have g2 : Real.Gamma (2 / 3) = 2 * π / b ^ 3 / Real.Gamma (1 / 3) := by
    rw [eq_div_iff g1, mul_comm, hr, h3]
  rw [g56, g2]
  field_simp
  linear_combination 2 * b ^ 6 * (a ^ 3 + 2) * ha + 8 * hb

theorem pi_rpow_three_halves : (π : ℝ) ^ (3 / 2 : ℝ) = π * Real.sqrt π := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- **DLMF 9.11.4**: `Ai²(z) + Bi²(z) = π^{−3/2} ∫_0^∞ exp(zt − t³/12) t^{−1/2} dt`. -/
theorem dlmf_9_11_4 (z : ℂ) :
    airyAi z ^ 2 + airyBi z ^ 2 = 1 / ((π ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), cexp (z * t - (t : ℂ) ^ 3 / 12) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hI : (∫ t in Ioi (0 : ℝ), cexp (z * t - (t : ℂ) ^ 3 / 12) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      = muldoonI 0 z := by
    unfold muldoonI muldoonF
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [CharP.cast_eq_zero, zero_sub]
    ring
  rw [hI, pi_rpow_three_halves]
  set c : ℂ := 1 / ((π * Real.sqrt π : ℝ) : ℂ)
  set S : ℂ → ℂ := fun z => airyAi z ^ 2 + airyBi z ^ 2
  set S₁ : ℂ → ℂ := fun z => 2 * airyAi z * airyAiD z + 2 * airyBi z * airyBiD z
  set S₂ : ℂ → ℂ := fun z => 2 * airyAiD z ^ 2 + 2 * z * airyAi z ^ 2 + 2 * airyBiD z ^ 2 +
    2 * z * airyBi z ^ 2
  have hS : ∀ z, HasDerivAt S (S₁ z) z := fun z => by
    have := ((hasDerivAt_airyAi z).pow 2).add ((hasDerivAt_airyBi z).pow 2)
    refine this.congr_deriv ?_
    simp only [S₁]; push_cast; ring
  have hS₁ : ∀ z, HasDerivAt S₁ (S₂ z) z := fun z => by
    have := ((((hasDerivAt_airyAi z).const_mul 2).mul (hasDerivAt_airyAiD z))).add
      (((hasDerivAt_airyBi z).const_mul 2).mul (hasDerivAt_airyBiD z))
    refine this.congr_deriv ?_
    simp only [S₂]; ring
  have hS₂ : ∀ z, HasDerivAt S₂ (4 * z * S₁ z + 2 * S z) z := fun z => by
    have a := ((hasDerivAt_airyAiD z).pow 2).const_mul 2
    have b := (((hasDerivAt_id z).const_mul 2).mul ((hasDerivAt_airyAi z).pow 2))
    have c' := ((hasDerivAt_airyBiD z).pow 2).const_mul 2
    have d := (((hasDerivAt_id z).const_mul 2).mul ((hasDerivAt_airyBi z).pow 2))
    refine (((a.add b).add c').add d).congr_deriv ?_
    simp only [S, S₁, id_eq, Pi.pow_apply]; push_cast; ring
  have h := ode3_eq_zero (f := fun z => S z - c * muldoonI 0 z)
    (f₁ := fun z => S₁ z - c * muldoonI 1 z) (f₂ := fun z => S₂ z - c * muldoonI 2 z)
    (fun z => (hS z).sub ((hasDerivAt_muldoonI 0 z).const_mul c))
    (fun z => (hS₁ z).sub ((hasDerivAt_muldoonI 1 z).const_mul c))
    (fun z => ((hS₂ z).sub ((hasDerivAt_muldoonI 2 z).const_mul c)).congr_deriv (by
      linear_combination (-c) * muldoonI_ode z))
    ?_ ?_ ?_ z
  · exact sub_eq_zero.1 h
  all_goals
    have hπ : ((π * Real.sqrt π : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (mul_pos Real.pi_pos (Real.sqrt_pos.2 Real.pi_pos)).ne'
    have hA : airyAi 0 = Airy.c₁ := by simpa using airyAi_ofReal 0
    have hB : airyBi 0 = Real.sqrt 3 * Airy.c₁ := by simpa using airyBi_ofReal 0
    have hA' : airyAiD 0 = -Airy.c₂ := by simpa using airyAiD_ofReal 0
    have hB' : airyBiD 0 = Real.sqrt 3 * Airy.c₂ := by simpa using airyBiD_ofReal 0
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := sqrt_three_sq
    simp only [S, S₁, S₂, c, hA, hB, hA', hB', muldoonI_zero, muldoon_const_zero,
      muldoon_const_one, muldoon_const_two]
    field_simp
    push_cast
    simp only [h3]
    ring
