/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section5Reid

@[expose] public section

/-!
# DLMF 9.5.8

**9.5.8** (`dlmf_9_5_8`, `dlmf_9_5_8_real`):
`Ai(z) = e^{−ζ}ζ^{−1/6}/(√π (48)^{1/6} Γ(5/6)) ∫_0^∞ e^{−t} t^{−1/6} (2 + t/ζ)^{−1/6} dt`,
`|ph z| < 2π/3`, `ζ = (2/3)z^{3/2}`.

For real `x > 0`, with `t = ζs`, `e^{−ζ}ζ^{−1/6}∫ … = ζ^{2/3} M₀(ζ)`, where
`M_k(ζ) = ∫_0^∞ (1 + s)^k e^{−ζ(1+s)} (s(2 + s))^{−1/6} ds` (`bessM`): `M_k′ = −M_{k+1}` and,
integrating `d/ds[(s(2 + s))^{5/6} e^{−ζ(1+s)}]`, `ζ(M₂ − M₀) = (5/3)M₁` (`bessM_rel`). So
`w(x) = x M₀(ζ)` solves `w″ = xw`; it is bounded, with `w(0⁺) = (3/2)^{2/3}Γ(2/3)`, hence a
multiple of `Ai` (`airy_eq_of_bounded`). The constant is Legendre's duplication formula and the
reflection formula.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The moments `M_k(ζ)` -/

/-- `(s(2 + s))^{−1/6}`. -/
noncomputable def bessW (s : ℝ) : ℝ := (s * (2 + s)) ^ (-(1 / 6 : ℝ))

/-- `(1 + s)^k e^{−ζ(1+s)} (s(2 + s))^{−1/6}`. -/
noncomputable def bessF (k : ℕ) (ζ s : ℝ) : ℝ := (1 + s) ^ k * Real.exp (-(ζ * (1 + s))) * bessW s

/-- `M_k(ζ) = ∫_0^∞ (1 + s)^k e^{−ζ(1+s)} (s(2 + s))^{−1/6} ds`. -/
noncomputable def bessM (k : ℕ) (ζ : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), bessF k ζ s

theorem bessW_pos {s : ℝ} (hs : 0 < s) : 0 < bessW s := Real.rpow_pos_of_pos (by positivity) _

theorem bessW_le {s : ℝ} (hs : 0 < s) : bessW s ≤ s ^ (-(1 / 6 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos hs (by nlinarith) (by norm_num)

theorem continuousOn_bessW : ContinuousOn bessW (Ioi 0) := fun s hs =>
  (Real.continuousAt_rpow_const _ _ (Or.inl (by have : (0 : ℝ) < s := hs; positivity))).comp
    (f := fun s : ℝ => s * (2 + s)) (by fun_prop : Continuous fun s : ℝ => s * (2 + s)).continuousAt
    |>.continuousWithinAt

theorem continuousOn_bessF (k : ℕ) (ζ : ℝ) : ContinuousOn (bessF k ζ) (Ioi 0) := by
  unfold bessF
  exact ((by fun_prop : Continuous fun s : ℝ => (1 + s) ^ k * Real.exp (-(ζ * (1 + s)))).continuousOn).mul
    continuousOn_bessW

theorem bessF_nonneg (k : ℕ) (ζ : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ bessF k ζ s := by
  unfold bessF; have := bessW_pos hs; positivity

/-- `M_k` integrand bound: `(k!/(c/2)^k) s^{−1/6} e^{−(c/2)s}` for `ζ ≥ c > 0`. -/
theorem bessF_le {c ζ : ℝ} (hc : 0 < c) (hζ : c ≤ ζ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    bessF k ζ s ≤ k ! / (c / 2) ^ k * (s ^ (-(1 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) := by
  have h1 : 0 ≤ 1 + s := by linarith
  have hp := pow_mul_exp_neg_le (by positivity : 0 < c / 2) h1 k
  have hE : Real.exp (-(ζ * (1 + s))) ≤
      Real.exp (-(c / 2 * (1 + s))) * Real.exp (-(c / 2 * s)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hW := bessW_le hs
  have hW0 := (bessW_pos hs).le
  unfold bessF
  calc (1 + s) ^ k * Real.exp (-(ζ * (1 + s))) * bessW s
      ≤ (1 + s) ^ k * (Real.exp (-(c / 2 * (1 + s))) * Real.exp (-(c / 2 * s))) *
          s ^ (-(1 / 6 : ℝ)) := by
        gcongr
    _ = ((1 + s) ^ k * Real.exp (-(c / 2 * (1 + s)))) *
          (s ^ (-(1 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) := by ring
    _ ≤ k ! / (c / 2) ^ k * (s ^ (-(1 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) :=
        mul_le_mul_of_nonneg_right hp (by positivity)

theorem integrableOn_bess_bound {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul (by norm_num) (by positivity)

theorem integrableOn_bessF (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : IntegrableOn (bessF k ζ) (Ioi 0) := by
  refine ((integrableOn_bess_bound hζ).const_mul (k ! / (ζ / 2) ^ k)).mono'
    ((continuousOn_bessF k ζ).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  rw [Real.norm_of_nonneg (bessF_nonneg k ζ hs0)]
  exact bessF_le hζ le_rfl k hs0

/-- `M_k′(ζ) = −M_{k+1}(ζ)`. -/
theorem hasDerivAt_bessM (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (bessM k) (-bessM (k + 1) ζ) ζ := by
  have hd : ∀ (y s : ℝ), HasDerivAt (fun y => bessF k y s) (-bessF (k + 1) y s) y := by
    intro y s
    have h : HasDerivAt (fun y : ℝ => -(y * (1 + s))) (-(1 * (1 + s))) y :=
      ((hasDerivAt_id y).mul_const (1 + s)).neg
    have h2 := ((h.exp).const_mul ((1 + s) ^ k)).mul_const (bessW s)
    refine h2.congr_deriv ?_
    simp only [bessF]; ring
  set c := ζ / 2 with hc
  have hc0 : 0 < c := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y s => bessF k y s) (F' := fun y s => -bessF (k + 1) y s)
    (x₀ := ζ) (bound := fun s => (k + 1)! / (c / 2) ^ (k + 1) *
      (s ^ (-(1 / 6 : ℝ)) * Real.exp (-(c / 2 * s))))
    (Metric.ball_mem_nhds ζ hc0)
    (Eventually.of_forall fun y => (continuousOn_bessF k y).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_bessF k hζ)
    ((continuousOn_bessF (k + 1) ζ).aestronglyMeasurable measurableSet_Ioi).neg
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs y hy => by
      have hs0 : (0 : ℝ) < s := hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      rw [norm_neg, Real.norm_of_nonneg (bessF_nonneg _ _ hs0)]
      exact bessF_le hc0 (by rw [hc]; linarith) (k + 1) hs0)
    ((integrableOn_bess_bound hc0).const_mul _)
    (Eventually.of_forall fun s y _ => hd y s)
  rw [integral_neg] at key
  exact key.2

/-- `ζ(M₂ − M₀) = (5/3) M₁`. -/
theorem bessM_rel {ζ : ℝ} (hζ : 0 < ζ) : ζ * (bessM 2 ζ - bessM 0 ζ) = 5 / 3 * bessM 1 ζ := by
  set f : ℝ → ℝ := fun s => (s * (2 + s)) ^ (5 / 6 : ℝ) * Real.exp (-(ζ * (1 + s))) with hf
  set f' : ℝ → ℝ := fun s => 5 / 3 * bessF 1 ζ s - ζ * (bessF 2 ζ s - bessF 0 ζ s) with hf'
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have hb : 0 < s * (2 + s) := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s * (2 + s)) (1 * (2 + s) + s * 1) s :=
      (hasDerivAt_id s).mul ((hasDerivAt_id s).const_add 2)
    have h2 := h1.rpow_const (p := 5 / 6) (Or.inl hb.ne')
    have h3 : HasDerivAt (fun s : ℝ => -(ζ * (1 + s))) (-(ζ * 1)) s :=
      (((hasDerivAt_id s).const_add 1).const_mul ζ).neg
    refine (h2.mul h3.exp).congr_deriv ?_
    simp only [hf', bessF, bessW]
    have e : (s * (2 + s)) ^ (5 / 6 - 1 : ℝ) = (s * (2 + s)) ^ (-(1 / 6 : ℝ)) := by norm_num
    have e2 : (s * (2 + s)) ^ (5 / 6 : ℝ) = s * (2 + s) * (s * (2 + s)) ^ (-(1 / 6 : ℝ)) := by
      rw [show (5 / 6 : ℝ) = 1 + -(1 / 6) by norm_num, Real.rpow_add hb, Real.rpow_one]
    rw [e, e2]
    ring
  have hint : IntegrableOn f' (Ioi 0) :=
    ((integrableOn_bessF 1 hζ).const_mul _).sub
      (((integrableOn_bessF 2 hζ).sub (integrableOn_bessF 0 hζ)).const_mul _)
  have hf0 : f 0 = 0 := by simp [hf, Real.zero_rpow (by norm_num : (5 / 6 : ℝ) ≠ 0)]
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp
      (f := fun s : ℝ => s * (2 + s)) (by fun_prop : Continuous fun s : ℝ => s * (2 + s)).continuousAt).mul
      (by fun_prop : Continuous fun s : ℝ => Real.exp (-(ζ * (1 + s)))).continuousAt
  have htop : Tendsto f atTop (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ => 6 / ζ ^ 3 / (1 + s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with s hs
      simp only [hf]; positivity
    · filter_upwards [eventually_gt_atTop 0] with s hs
      have h1 : 0 < 1 + s := by linarith
      have hP : (s * (2 + s)) ^ (5 / 6 : ℝ) ≤ (1 + s) ^ 2 := by
        have hb : 0 ≤ s * (2 + s) := by positivity
        rcases le_or_gt (s * (2 + s)) 1 with h | h
        · exact (Real.rpow_le_one hb h (by norm_num)).trans (by nlinarith)
        · calc (s * (2 + s)) ^ (5 / 6 : ℝ) ≤ (s * (2 + s)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
            _ ≤ (1 + s) ^ 2 := by rw [Real.rpow_one]; nlinarith
      have hb := pow_mul_exp_neg_le hζ h1.le 3
      simp only [hf]
      rw [le_div_iff₀ h1]
      calc (s * (2 + s)) ^ (5 / 6 : ℝ) * Real.exp (-(ζ * (1 + s))) * (1 + s)
          ≤ (1 + s) ^ 2 * Real.exp (-(ζ * (1 + s))) * (1 + s) := by gcongr
        _ = (1 + s) ^ 3 * Real.exp (-(ζ * (1 + s))) := by ring
        _ ≤ 3 ! / ζ ^ 3 := hb
        _ = 6 / ζ ^ 3 := by norm_num
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  rw [hf0, sub_zero] at key
  have key' : ∫ s in Ioi (0 : ℝ), (5 / 3 * bessF 1 ζ s - ζ * (bessF 2 ζ s - bessF 0 ζ s)) = 0 :=
    key
  rw [integral_sub (f := fun s => 5 / 3 * bessF 1 ζ s)
    (g := fun s => ζ * (bessF 2 ζ s - bessF 0 ζ s)) ((integrableOn_bessF 1 hζ).const_mul _)
    (((integrableOn_bessF 2 hζ).sub (integrableOn_bessF 0 hζ)).const_mul _), integral_const_mul,
    integral_const_mul, integral_sub (f := fun s => bessF 2 ζ s) (g := fun s => bessF 0 ζ s)
    (integrableOn_bessF 2 hζ) (integrableOn_bessF 0 hζ)] at key'
  simp only [bessM]
  linarith

/-! ### The solution `w(x) = x M₀(ζ)` -/

/-- `ζ = (2/3) x^{3/2}`. -/
noncomputable def bessZeta (x : ℝ) : ℝ := 2 / 3 * x * Real.sqrt x

theorem bessZeta_pos {x : ℝ} (hx : 0 < x) : 0 < bessZeta x := by
  unfold bessZeta; have := Real.sqrt_pos.2 hx; positivity

theorem hasDerivAt_bessZeta {x : ℝ} (hx : 0 < x) :
    HasDerivAt bessZeta (Real.sqrt x) x := by
  have hs := Real.sqrt_pos.2 hx
  have h := ((hasDerivAt_id x).const_mul (2 / 3)).mul (Real.hasDerivAt_sqrt hx.ne')
  refine h.congr_deriv ?_
  have e := Real.sq_sqrt hx.le
  field_simp
  simp only [id]
  linear_combination (-1 : ℝ) * e

/-- `w(x) = x M₀(ζ)`. -/
noncomputable def bessWsol (x : ℝ) : ℝ := x * bessM 0 (bessZeta x)

/-- `w′(x) = M₀(ζ) − x^{3/2} M₁(ζ)`. -/
noncomputable def bessWsolD (x : ℝ) : ℝ :=
  bessM 0 (bessZeta x) - x * Real.sqrt x * bessM 1 (bessZeta x)

theorem hasDerivAt_bessWsol {x : ℝ} (hx : 0 < x) : HasDerivAt bessWsol (bessWsolD x) x := by
  have h0 := (hasDerivAt_bessM 0 (bessZeta_pos hx)).comp x (hasDerivAt_bessZeta hx)
  have h := (hasDerivAt_id x).mul h0
  refine h.congr_deriv ?_
  simp only [bessWsolD, id, Function.comp]
  ring

theorem hasDerivAt_bessWsolD {x : ℝ} (hx : 0 < x) :
    HasDerivAt bessWsolD (x * bessWsol x) x := by
  have hz := hasDerivAt_bessZeta hx
  have h0 := (hasDerivAt_bessM 0 (bessZeta_pos hx)).comp x hz
  have h1 := (hasDerivAt_bessM 1 (bessZeta_pos hx)).comp x hz
  have hs := Real.sqrt_pos.2 hx
  have hxs : HasDerivAt (fun x => x * Real.sqrt x) (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
  have h := h0.sub (hxs.mul h1)
  refine h.congr_deriv ?_
  have hrel := bessM_rel (bessZeta_pos hx)
  have e := Real.sq_sqrt hx.le
  have hz' : bessZeta x = 2 / 3 * x * Real.sqrt x := rfl
  have hq : x * (1 / (2 * Real.sqrt x)) = Real.sqrt x / 2 := by
    field_simp; linarith
  rw [hz'] at hrel
  simp only [bessWsol, Function.comp, show (0 + 1 : ℕ) = 1 from rfl,
    show (1 + 1 : ℕ) = 2 from rfl, hq, hz']
  linear_combination (3 / 2 * Real.sqrt x) * hrel +
    (x * bessM 0 (2 / 3 * x * Real.sqrt x)) * e

/-! ### The `t`-form -/

/-- `T(ζ) = ∫_0^∞ e^{−t} t^{−1/6} (2ζ + t)^{−1/6} dt`. -/
noncomputable def bessT (ζ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (2 * ζ + t) ^ (-(1 / 6 : ℝ))

theorem bessT_integrand_le {ζ t : ℝ} (hζ : 0 ≤ ζ) (ht : 0 < t) :
    Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (2 * ζ + t) ^ (-(1 / 6 : ℝ)) ≤
      Real.exp (-t) * t ^ ((2 / 3 : ℝ) - 1) := by
  have h1 : (2 * ζ + t) ^ (-(1 / 6 : ℝ)) ≤ t ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
  have h2 : t ^ (-(1 / 6 : ℝ)) * t ^ (-(1 / 6 : ℝ)) = t ^ ((2 / 3 : ℝ) - 1) := by
    rw [← Real.rpow_add ht]; norm_num
  rw [mul_assoc, ← h2]
  gcongr

theorem bessT_integrand_nonneg {ζ t : ℝ} (hζ : 0 ≤ ζ) (ht : 0 < t) :
    0 ≤ Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (2 * ζ + t) ^ (-(1 / 6 : ℝ)) := by
  have : 0 < 2 * ζ + t := by linarith
  positivity

theorem continuousOn_bessT_integrand {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ContinuousOn (fun t : ℝ => Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (2 * ζ + t) ^ (-(1 / 6 : ℝ)))
      (Ioi 0) := fun t ht => by
  have ht0 : (0 : ℝ) < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  refine ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousAt.mul
    (Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne'))).mul ?_
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp
    (f := fun t : ℝ => 2 * ζ + t) (by fun_prop : Continuous fun t : ℝ => 2 * ζ + t).continuousAt

theorem integrableOn_bessT {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (2 * ζ + t) ^ (-(1 / 6 : ℝ)))
      (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2 / 3)).mono'
    ((continuousOn_bessT_integrand hζ).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  rw [Real.norm_of_nonneg (bessT_integrand_nonneg hζ ht)]
  exact bessT_integrand_le hζ ht

theorem bessT_le {ζ : ℝ} (hζ : 0 ≤ ζ) : bessT ζ ≤ Real.Gamma (2 / 3) := by
  rw [Real.Gamma_eq_integral (by norm_num)]
  exact setIntegral_mono_on (integrableOn_bessT hζ)
    (Real.GammaIntegral_convergent (by norm_num)) measurableSet_Ioi
    fun t ht => bessT_integrand_le hζ ht

theorem bessT_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 ≤ bessT ζ :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => bessT_integrand_nonneg hζ ht

theorem tendsto_bessT : Tendsto bessT (𝓝[>] 0) (𝓝 (Real.Gamma (2 / 3))) := by
  have hv : Real.Gamma (2 / 3) = ∫ t in Ioi (0 : ℝ),
      Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (2 * 0 + t) ^ (-(1 / 6 : ℝ)) := by
    rw [Real.Gamma_eq_integral (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [mul_zero, zero_add, mul_assoc, ← Real.rpow_add ht0]
    norm_num
  rw [hv]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t) * t ^ ((2 / 3 : ℝ) - 1))
    ?_ ?_ (Real.GammaIntegral_convergent (by norm_num)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (continuousOn_bessT_integrand (le_of_lt hζ)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    rw [Real.norm_of_nonneg (bessT_integrand_nonneg (le_of_lt hζ) ht)]
    exact bessT_integrand_le (le_of_lt hζ) ht
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have hc : ContinuousAt (fun ζ : ℝ => Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) *
        (2 * ζ + t) ^ (-(1 / 6 : ℝ))) 0 :=
      continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl (by simpa using ht0.ne'))).comp
        (f := fun ζ : ℝ => 2 * ζ + t) (by fun_prop : Continuous fun ζ : ℝ => 2 * ζ + t).continuousAt)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- `e^{−ζ} T(ζ) = ζ^{2/3} M₀(ζ)` (substitute `t = ζs`). -/
theorem bessT_eq {ζ : ℝ} (hζ : 0 < ζ) :
    Real.exp (-ζ) * bessT ζ = ζ ^ (2 / 3 : ℝ) * bessM 0 ζ := by
  have h1 := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) *
    (2 * ζ + t) ^ (-(1 / 6 : ℝ))) 0 hζ
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : ∫ s in Ioi (0 : ℝ), Real.exp (-(ζ * s)) * (ζ * s) ^ (-(1 / 6 : ℝ)) *
      (2 * ζ + ζ * s) ^ (-(1 / 6 : ℝ)) = ζ ^ (-(1 / 3 : ℝ)) * Real.exp ζ * bessM 0 ζ := by
    rw [bessM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    rw [show 2 * ζ + ζ * s = ζ * (2 + s) by ring, Real.mul_rpow hζ.le hs0.le,
      Real.mul_rpow hζ.le (by linarith), bessF, bessW, Real.mul_rpow hs0.le (by linarith),
      show ζ ^ (-(1 / 3 : ℝ)) = ζ ^ (-(1 / 6 : ℝ)) * ζ ^ (-(1 / 6 : ℝ)) by
        rw [← Real.rpow_add hζ]; norm_num,
      show Real.exp (-(ζ * s)) = Real.exp ζ * Real.exp (-(ζ * (1 + s))) by
        rw [← Real.exp_add]; ring_nf]
    ring
  rw [h2] at h1
  have hI : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (2 * ζ + t) ^ (-(1 / 6 : ℝ)) =
      ζ * (ζ ^ (-(1 / 3 : ℝ)) * Real.exp ζ * bessM 0 ζ) := by
    rw [h1]; field_simp
  rw [bessT, hI, show (2 / 3 : ℝ) = 1 + -(1 / 3) by norm_num, Real.rpow_add hζ, Real.rpow_one]
  have hE : Real.exp (-ζ) * Real.exp ζ = 1 := by rw [← Real.exp_add]; simp
  linear_combination (ζ * ζ ^ (-(1 / 3 : ℝ)) * bessM 0 ζ) * hE

/-- `ζ^{2/3} = (2/3)^{2/3} x` for `ζ = (2/3) x^{3/2}`. -/
theorem bessZeta_rpow {x : ℝ} (hx : 0 < x) :
    bessZeta x ^ (2 / 3 : ℝ) = (2 / 3 : ℝ) ^ (2 / 3 : ℝ) * x := by
  have h32 : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one]
  rw [bessZeta, mul_assoc, h32, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hx.le]
  norm_num

/-- `w(x) = (2/3)^{−2/3} e^{−ζ} T(ζ)`. -/
theorem bessWsol_eq {x : ℝ} (hx : 0 < x) :
    bessWsol x = (2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.exp (-bessZeta x) * bessT (bessZeta x)) := by
  rw [bessT_eq (bessZeta_pos hx), bessZeta_rpow hx, bessWsol, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add (by norm_num)]
  norm_num

theorem tendsto_bessZeta : Tendsto bessZeta (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous bessZeta := by unfold bessZeta; fun_prop
    have := hc.tendsto 0
    simpa [bessZeta] using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact bessZeta_pos hx

/-! ### The constant -/

/-- `√π (48)^{1/6} Γ(5/6) = 3^{2/3} Γ(2/3)²`. -/
theorem bessel_const :
    Real.sqrt π * (48 : ℝ) ^ (1 / 6 : ℝ) * Real.Gamma (5 / 6) =
      (3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3) ^ 2 := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 3)
  rw [show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num, show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num,
    show 1 - 2 / 3 = (1 / 3 : ℝ) by norm_num] at hdup
  have hrefl := gamma_third_mul_gamma_two_thirds
  have h48 : (48 : ℝ) ^ (1 / 6 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 3 =
      2 * (3 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    have e2 : (2 : ℝ) ^ ((4 : ℕ) * (1 / 6) : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have e3 : (3 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc (2 : ℝ) ^ ((4 : ℕ) * (1 / 6) : ℝ) * (3 : ℝ) ^ (1 / 6 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
          (3 : ℝ) ^ (1 / 2 : ℝ)
        = ((2 : ℝ) ^ ((4 : ℕ) * (1 / 6) : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
          ((3 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * (3 : ℝ) ^ (2 / 3 : ℝ) := by rw [e2, e3]
  have g1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsp : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hp := Real.pi_ne_zero
  have h5 : Real.Gamma (5 / 6) = Real.Gamma (2 / 3) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt π /
      Real.Gamma (1 / 3) := by
    rw [eq_div_iff g1]; linear_combination hdup
  have h1 : Real.Gamma (1 / 3) = 2 * π / Real.sqrt 3 / Real.Gamma (2 / 3) := by
    have g2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
    rw [eq_div_iff g2]; exact hrefl
  rw [h5, h1]
  have g2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  field_simp
  linear_combination π * h48 + ((48 : ℝ) ^ (1 / 6 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 3) * hsp

/-! ### 9.5.8 for real `x > 0` -/

/-- `Ai(x) = (c₁/Γ(2/3)) e^{−ζ} T(ζ)`, `ζ = (2/3)x^{3/2}`. -/
theorem airyAi_bessel_real {x : ℝ} (hx : 0 < x) :
    Airy.Ai x = Airy.c₁ / Real.Gamma (2 / 3) * (Real.exp (-bessZeta x) * bessT (bessZeta x)) := by
  set K : ℝ := (2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hB : ∀ y, 1 ≤ y → |bessWsol y| ≤ K * Real.Gamma (2 / 3) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith
    have hz := (bessZeta_pos hy0).le
    rw [bessWsol_eq hy0, abs_of_nonneg (by have := bessT_nonneg hz; positivity)]
    have h1 : Real.exp (-bessZeta y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := bessT_le hz
    have h3 := bessT_nonneg hz
    have h4 : Real.exp (-bessZeta y) * bessT (bessZeta y) ≤ Real.Gamma (2 / 3) := by
      calc Real.exp (-bessZeta y) * bessT (bessZeta y) ≤ 1 * Real.Gamma (2 / 3) :=
            mul_le_mul h1 h2 h3 zero_le_one
        _ = Real.Gamma (2 / 3) := one_mul _
    exact mul_le_mul_of_nonneg_left h4 hK0.le
  have hL : Tendsto bessWsol (𝓝[>] 0) (𝓝 (K * Real.Gamma (2 / 3))) := by
    have hexp : Tendsto (fun y => Real.exp (-bessZeta y)) (𝓝[>] 0) (𝓝 1) := by
      have := ((Real.continuous_exp.comp continuous_neg).tendsto 0).comp
        (tendsto_bessZeta.mono_right nhdsWithin_le_nhds)
      have h1 : ((Real.exp ∘ fun a : ℝ => -a) 0) = 1 := by simp
      rw [h1] at this
      exact this
    have h := (hexp.mul (tendsto_bessT.comp tendsto_bessZeta)).const_mul K
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (bessWsol_eq hy).symm
  have h := airy_eq_of_bounded (fun y hy => hasDerivAt_bessWsol hy)
    (fun y hy => hasDerivAt_bessWsolD hy) hB hL hx
  have hc1 := Airy.c₁_pos.ne'
  have hg := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  rw [bessWsol_eq hx, ← hK] at h
  field_simp at h ⊢
  linear_combination -h

theorem bessZeta_eq {x : ℝ} (hx : 0 < x) : bessZeta x = 2 / 3 * x ^ (3 / 2 : ℝ) := by
  rw [bessZeta, mul_assoc, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hx, Real.rpow_one]

/-- **DLMF 9.5.8 for real `x > 0`**: `Ai(x) = e^{−ζ}ζ^{−1/6}/(√π 48^{1/6} Γ(5/6)) ∫_0^∞ e^{−t}
t^{−1/6} (2 + t/ζ)^{−1/6} dt`, `ζ = (2/3)x^{3/2}`. -/
theorem dlmf_9_5_8_real {x : ℝ} (hx : 0 < x) :
    Airy.Ai x = Real.exp (-(2 / 3 * x ^ (3 / 2 : ℝ))) * (2 / 3 * x ^ (3 / 2 : ℝ)) ^ (-(1 / 6 : ℝ)) /
      (Real.sqrt π * (48 : ℝ) ^ (1 / 6 : ℝ) * Real.Gamma (5 / 6)) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) *
        (2 + t / (2 / 3 * x ^ (3 / 2 : ℝ))) ^ (-(1 / 6 : ℝ)) := by
  rw [← bessZeta_eq hx, airyAi_bessel_real hx, bessel_const]
  set ζ := bessZeta x with hζ
  have hζ0 : 0 < ζ := bessZeta_pos hx
  have hT : ζ ^ (-(1 / 6 : ℝ)) * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) *
      (2 + t / ζ) ^ (-(1 / 6 : ℝ)) = bessT ζ := by
    rw [← integral_const_mul, bessT]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have h2 : 0 ≤ 2 + t / ζ := by positivity
    rw [show 2 * ζ + t = ζ * (2 + t / ζ) by field_simp, Real.mul_rpow hζ0.le h2]
    ring
  have hc1 : Airy.c₁ = (3 : ℝ) ^ (-(2 / 3 : ℝ)) / Real.Gamma (2 / 3) := rfl
  have hg := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have h3 : (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h3' : (3 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc, ← hT, hc1]
  generalize (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) *
    (2 + t / ζ) ^ (-(1 / 6 : ℝ))) = I
  field_simp
  linear_combination I * h3

/-! ### The complex case -/

/-- `|2 + tω| ≥ 1 + ℜω/|ω|` for `t ≥ 0`, `ω ≠ 0`. -/
theorem norm_two_add_mul_ge {ω : ℂ} (hω : ω ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    1 + ω.re / ‖ω‖ ≤ ‖2 + (t : ℂ) * ω‖ := by
  set r := ‖ω‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hω
  have hr2 : r ^ 2 = ω.re ^ 2 + ω.im ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]; ring
  have hra : |ω.re| ≤ r := Complex.abs_re_le_norm ω
  have hra1 := (abs_le.1 hra).1
  have hra2 := (abs_le.1 hra).2
  set N := ‖2 + (t : ℂ) * ω‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hN2 : N ^ 2 = 4 + 4 * t * ω.re + t ^ 2 * r ^ 2 := by
    rw [hN, Complex.sq_norm, Complex.normSq_apply, hr2]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero]
    norm_num
    ring
  have key : (r + ω.re) ^ 2 ≤ r ^ 2 * N ^ 2 := by
    rw [hN2]
    have e : r ^ 2 * (4 + 4 * t * ω.re + t ^ 2 * r ^ 2) =
        (t * r ^ 2 + 2 * ω.re) ^ 2 + 4 * ω.im ^ 2 := by rw [hr2]; ring
    rw [e]
    rcases le_or_gt 0 ω.re with ha | ha
    · have h1 : (2 * ω.re) ^ 2 ≤ (t * r ^ 2 + 2 * ω.re) ^ 2 := by
        have : 0 ≤ t * r ^ 2 := by positivity
        nlinarith
      nlinarith
    · have hb : ω.im ^ 2 = (r - ω.re) * (r + ω.re) := by nlinarith
      have h2 : 0 ≤ r + ω.re := by linarith
      nlinarith [sq_nonneg (t * r ^ 2 + 2 * ω.re)]
  have hk : 0 ≤ r + ω.re := by linarith
  rw [show 1 + ω.re / r = (r + ω.re) / r by field_simp, div_le_iff₀ hr0]
  by_contra h
  push Not at h
  have := mul_lt_mul'' h h (by positivity) (by positivity)
  nlinarith

theorem two_add_mul_mem_slitPlane {ω : ℂ} (hω : ω ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    2 + (t : ℂ) * ω ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hω ⊢
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rcases ht.eq_or_lt with rfl | ht'
  · left; norm_num
  · rcases hω with h | h
    · left; norm_num; positivity
    · right; simpa using mul_ne_zero ht'.ne' h

theorem one_add_re_div_pos {ω : ℂ} (hω : ω ∈ slitPlane) : 0 < 1 + ω.re / ‖ω‖ := by
  have h0 := slitPlane_ne_zero hω
  have hr0 : 0 < ‖ω‖ := norm_pos_iff.2 h0
  rw [show 1 + ω.re / ‖ω‖ = (‖ω‖ + ω.re) / ‖ω‖ by field_simp]
  refine div_pos ?_ hr0
  rcases (lt_or_ge 0 ω.re) with h | h
  · linarith
  · have him : ω.im ≠ 0 := by
      rw [mem_slitPlane_iff] at hω; rcases hω with h' | h'; · linarith
      · exact h'
    have : |ω.re| < ‖ω‖ := by
      have h2 : ω.re ^ 2 < ‖ω‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have := pow_pos (abs_pos.2 him) 2
        rw [sq_abs] at this
        nlinarith
      exact abs_lt_of_sq_lt_sq h2 hr0.le
    linarith [neg_abs_le ω.re]

/-- The integrand `e^{−t} t^{−1/6} (2 + tω)^{−1/6}`, `ω = 1/ζ`. -/
noncomputable def bessKF (ω : ℂ) (t : ℝ) : ℂ :=
  cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 6 : ℂ)) * (2 + (t : ℂ) * ω) ^ (-(1 / 6 : ℂ))

/-- `K(ω) = ∫_0^∞ e^{−t} t^{−1/6} (2 + tω)^{−1/6} dt`. -/
noncomputable def bessK (ω : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), bessKF ω t

theorem bess_norm_cpow_real {w : ℂ} (hw : w ≠ 0) (r : ℝ) : ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [norm_cpow_of_ne_zero hw]; simp

theorem continuousOn_bessKF {ω : ℂ} (hω : ω ∈ slitPlane) : ContinuousOn (bessKF ω) (Ioi 0) :=
  fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    refine ((by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ))).continuousAt.mul ?_).mul ?_
    · exact (continuousAt_cpow_const (ofReal_mem_slitPlane.2 ht0)).comp
        continuous_ofReal.continuousAt
    · exact (continuousAt_cpow_const (two_add_mul_mem_slitPlane hω ht0.le)).comp
        (f := fun t : ℝ => 2 + (t : ℂ) * ω) (by fun_prop : Continuous fun t : ℝ => 2 + (t : ℂ) * ω).continuousAt

/-- `|e^{−t} t^{−1/6} (2 + tω)^{−1/6}| ≤ m^{−1/6} e^{−t} t^{−1/6}` when `|2 + tω| ≥ m > 0`. -/
theorem norm_bessKF_le {ω : ℂ} (hω : ω ∈ slitPlane) {m : ℝ} (hm : 0 < m)
    (hb : m ≤ 1 + ω.re / ‖ω‖) {t : ℝ} (ht : 0 < t) :
    ‖bessKF ω t‖ ≤ m ^ (-(1 / 6 : ℝ)) * (Real.exp (-t) * t ^ ((5 / 6 : ℝ) - 1)) := by
  have h2 := two_add_mul_mem_slitPlane hω ht.le
  have hn := (norm_two_add_mul_ge (slitPlane_ne_zero hω) ht.le)
  rw [bessKF, norm_mul, norm_mul, Complex.norm_exp, show (-(1 / 6 : ℂ)) = ((-(1 / 6) : ℝ) : ℂ) by
    push_cast; ring, bess_norm_cpow_real (ofReal_ne_zero.2 ht.ne'),
    bess_norm_cpow_real (slitPlane_ne_zero h2), Complex.norm_real, Real.norm_of_nonneg ht.le]
  simp only [neg_re, ofReal_re]
  have h3 : ‖2 + (t : ℂ) * ω‖ ^ (-(1 / 6 : ℝ)) ≤ m ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hm (hb.trans hn) (by norm_num)
  have e : (5 / 6 : ℝ) - 1 = -(1 / 6) := by norm_num
  rw [e]
  calc Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * ‖2 + (t : ℂ) * ω‖ ^ (-(1 / 6 : ℝ))
      ≤ Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * m ^ (-(1 / 6 : ℝ)) := by gcongr
    _ = _ := by ring

theorem differentiableOn_bessK : DifferentiableOn ℂ bessK slitPlane := by
  intro ω₀ hω₀
  have hk0 := one_add_re_div_pos hω₀
  set m := (1 + ω₀.re / ‖ω₀‖) / 2 with hm
  have hm0 : 0 < m := by positivity
  have hcont : ContinuousAt (fun ω : ℂ => 1 + ω.re / ‖ω‖) ω₀ :=
    continuousAt_const.add (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 (slitPlane_ne_zero hω₀)))
  have hV : ∀ᶠ ω in 𝓝 ω₀, ω ∈ slitPlane ∧ m < 1 + ω.re / ‖ω‖ :=
    Filter.Eventually.and (isOpen_slitPlane.mem_nhds hω₀) (hcont.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hV
  have hd : ∀ (ω : ℂ) (t : ℝ), ω ∈ slitPlane → 0 < t → HasDerivAt (fun ω => bessKF ω t)
      (cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 6 : ℂ)) *
        (-(1 / 6 : ℂ) * (2 + (t : ℂ) * ω) ^ (-(1 / 6 : ℂ) - 1) * t)) ω := by
    intro ω t hω ht
    have h := (((hasDerivAt_id ω).const_mul (t : ℂ)).const_add 2).cpow_const
      (c := -(1 / 6 : ℂ)) (by simpa using two_add_mul_mem_slitPlane hω ht.le)
    have h2 := h.const_mul (cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 6 : ℂ)))
    simpa [bessKF] using h2
  set C : ℝ := (1 / 6) * m ^ (-(7 / 6 : ℝ)) with hC
  have hbound : ∀ ω ∈ Metric.ball ω₀ ε, ∀ t : ℝ, 0 < t →
      ‖cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 6 : ℂ)) *
        (-(1 / 6 : ℂ) * (2 + (t : ℂ) * ω) ^ (-(1 / 6 : ℂ) - 1) * t)‖ ≤
        C * (Real.exp (-t) * t ^ ((11 / 6 : ℝ) - 1)) := by
    intro ω hω t ht
    obtain ⟨hωs, hωm⟩ := hball ω hω
    have h2 := two_add_mul_mem_slitPlane hωs ht.le
    have hn := norm_two_add_mul_ge (slitPlane_ne_zero hωs) ht.le
    rw [show (-(1 / 6 : ℂ) - 1) = ((-(7 / 6) : ℝ) : ℂ) by push_cast; ring,
      show (-(1 / 6 : ℂ)) = ((-(1 / 6) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
      bess_norm_cpow_real (ofReal_ne_zero.2 ht.ne'), bess_norm_cpow_real (slitPlane_ne_zero h2),
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le]
    simp only [neg_re, ofReal_re, norm_neg]
    have h3 : ‖2 + (t : ℂ) * ω‖ ^ (-(7 / 6 : ℝ)) ≤ m ^ (-(7 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hm0 (hωm.le.trans hn) (by norm_num)
    have e : t ^ (-(1 / 6 : ℝ)) * t = t ^ ((11 / 6 : ℝ) - 1) := by
      rw [show (11 / 6 : ℝ) - 1 = -(1 / 6) + 1 by norm_num, Real.rpow_add ht, Real.rpow_one]
    simp only [norm_div, norm_one, RCLike.norm_ofNat]
    rw [hC, ← e]
    have : 0 ≤ Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * t := by positivity
    calc Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * (1 / 6 * ‖2 + (t : ℂ) * ω‖ ^ (-(7 / 6 : ℝ)) * t)
        = 1 / 6 * ‖2 + (t : ℂ) * ω‖ ^ (-(7 / 6 : ℝ)) * (Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * t) := by
          ring
      _ ≤ 1 / 6 * m ^ (-(7 / 6 : ℝ)) * (Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) * t) := by gcongr
      _ = _ := by ring
  have hF : IntegrableOn (bessKF ω₀) (Ioi 0) := by
    refine ((Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5 / 6)).const_mul
      (m ^ (-(1 / 6 : ℝ)))).mono' ((continuousOn_bessKF hω₀).aestronglyMeasurable measurableSet_Ioi)
      ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      norm_bessKF_le hω₀ hm0 (by linarith) ht
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun ω t => bessKF ω t)
    (F' := fun ω t => cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 6 : ℂ)) *
        (-(1 / 6 : ℂ) * (2 + (t : ℂ) * ω) ^ (-(1 / 6 : ℂ) - 1) * t))
    (x₀ := ω₀) (bound := fun t => C * (Real.exp (-t) * t ^ ((11 / 6 : ℝ) - 1)))
    (Metric.ball_mem_nhds ω₀ hε)
    ((Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun ω hω =>
      (continuousOn_bessKF (hball ω hω).1).aestronglyMeasurable measurableSet_Ioi⟩))
    hF ?_
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ω hω => hbound ω hω t ht)
    ((Real.GammaIntegral_convergent (by norm_num)).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ω hω => hd ω t (hball ω hω).1 ht)
  · exact key.2.differentiableAt.differentiableWithinAt
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (((by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ))).continuousAt.mul
      ((continuousAt_cpow_const (ofReal_mem_slitPlane.2 ht0)).comp
        continuous_ofReal.continuousAt)).mul ?_)
    refine (continuousAt_const.mul ((continuousAt_cpow_const
      (two_add_mul_mem_slitPlane hω₀ ht0.le)).comp (f := fun t : ℝ => 2 + (t : ℂ) * ω₀)
      (by fun_prop : Continuous fun t : ℝ => 2 + (t : ℂ) * ω₀).continuousAt)).mul
      continuous_ofReal.continuousAt

/-! ### The sector `|ph z| < 2π/3` -/

/-- `|ph z| < 2π/3`, `z ≠ 0`. -/
noncomputable def bessV : Set ℂ := slitPlane ∩ arg ⁻¹' Ioo (-(2 * π / 3)) (2 * π / 3)

theorem isOpen_bessV : IsOpen bessV :=
  continuousOn_arg.isOpen_inter_preimage isOpen_slitPlane isOpen_Ioo

theorem exp_mem_slitPlane_of_abs_im_lt {w : ℂ} (hw : |w.im| < π) : cexp w ∈ slitPlane := by
  rw [mem_slitPlane_iff, Complex.exp_re, Complex.exp_im]
  have h := abs_lt.1 hw
  by_cases hs : Real.sin w.im = 0
  · left
    rw [(Real.sin_eq_zero_iff_of_lt_of_lt h.1 h.2).1 hs, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  · right; exact mul_ne_zero (Real.exp_pos _).ne' hs

theorem isPreconnected_bessV : IsPreconnected bessV := by
  set S : Set ℂ := Complex.im ⁻¹' Ioo (-(2 * π / 3)) (2 * π / 3) with hS
  have hSc : Convex ℝ S := (convex_Ioo _ _).linear_preimage Complex.imLm
  have hπ := Real.pi_pos
  have heq : cexp '' S = bessV := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w.im ∈ Ioo (-(2 * π / 3)) (2 * π / 3) := hw
      have habs : |w.im| < π := abs_lt.2 ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
      refine ⟨exp_mem_slitPlane_of_abs_im_lt habs, ?_⟩
      show arg (cexp w) ∈ Ioo (-(2 * π / 3)) (2 * π / 3)
      rw [Complex.arg_exp, (toIocMod_eq_self _).2 ⟨by linarith [hw'.1], by linarith [hw'.2]⟩]
      exact hw'
    · rintro ⟨hz, harg⟩
      exact ⟨log z, by simpa [hS, Complex.log_im] using harg, exp_log (slitPlane_ne_zero hz)⟩
  rw [← heq]
  exact hSc.isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem one_mem_bessV : (1 : ℂ) ∈ bessV :=
  ⟨one_mem_slitPlane, by simp only [mem_preimage, arg_one]; constructor <;> linarith [Real.pi_pos]⟩

/-- `ζ = (2/3) z^{3/2}`. -/
noncomputable def bessZetaC (z : ℂ) : ℂ := 2 / 3 * z ^ (3 / 2 : ℂ)

theorem bessZetaC_mem {z : ℂ} (hz : z ∈ bessV) : bessZetaC z ∈ slitPlane := by
  obtain ⟨hz, harg⟩ := hz
  have hπ := Real.pi_pos
  have hc : z ^ (3 / 2 : ℂ) ∈ slitPlane := by
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
    refine exp_mem_slitPlane_of_abs_im_lt ?_
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, mul_comm, im_ofReal_mul,
      Complex.log_im, abs_mul, abs_of_pos (by norm_num)]
    have := abs_lt.2 ⟨harg.1, harg.2⟩
    linarith
  rw [bessZetaC]
  rw [mem_slitPlane_iff] at hc ⊢
  simp only [mul_re, mul_im, div_ofNat_re, div_ofNat_im]
  norm_num
  rcases hc with h | h
  · left; positivity
  · right; exact h

theorem inv_mem_slitPlane' {ζ : ℂ} (h : ζ ∈ slitPlane) : ζ⁻¹ ∈ slitPlane := by
  rw [mem_slitPlane_iff] at h ⊢
  have h0 : 0 < normSq ζ := normSq_pos.2 (by rintro rfl; simp at h)
  simp only [inv_re, inv_im]
  rcases h with h | h
  · left; positivity
  · right; exact div_ne_zero (neg_ne_zero.2 h) h0.ne'

/-- The right side of 9.5.8. -/
noncomputable def bessG (z : ℂ) : ℂ :=
  cexp (-bessZetaC z) * bessZetaC z ^ (-(1 / 6 : ℂ)) /
    ((Real.sqrt π * (48 : ℝ) ^ (1 / 6 : ℝ) * Real.Gamma (5 / 6) : ℝ) : ℂ) * bessK (bessZetaC z)⁻¹

theorem differentiableOn_bessG : DifferentiableOn ℂ bessG bessV := by
  intro z hz
  have hζ := bessZetaC_mem hz
  have h1 : DifferentiableAt ℂ bessZetaC z :=
    (differentiableAt_id.cpow_const hz.1).const_mul _
  have h2 : DifferentiableAt ℂ (fun z => bessZetaC z ^ (-(1 / 6 : ℂ))) z := h1.cpow_const hζ
  have hK : DifferentiableAt ℂ bessK (bessZetaC z)⁻¹ :=
    (differentiableOn_bessK _ (inv_mem_slitPlane' hζ)).differentiableAt
      (isOpen_slitPlane.mem_nhds (inv_mem_slitPlane' hζ))
  have hinv : DifferentiableAt ℂ (fun z => (bessZetaC z)⁻¹) z := h1.inv (slitPlane_ne_zero hζ)
  have h3 : DifferentiableAt ℂ (fun z => bessK (bessZetaC z)⁻¹) z :=
    DifferentiableAt.comp (g := bessK) (f := fun z => (bessZetaC z)⁻¹) z hK hinv
  exact ((((h1.neg.cexp).mul h2).div_const _).mul h3).differentiableWithinAt

theorem bessG_ofReal {x : ℝ} (hx : 0 < x) :
    bessG x = ((Real.exp (-(2 / 3 * x ^ (3 / 2 : ℝ))) * (2 / 3 * x ^ (3 / 2 : ℝ)) ^ (-(1 / 6 : ℝ)) /
      (Real.sqrt π * (48 : ℝ) ^ (1 / 6 : ℝ) * Real.Gamma (5 / 6)) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) *
        (2 + t / (2 / 3 * x ^ (3 / 2 : ℝ))) ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) := by
  set ζ := 2 / 3 * x ^ (3 / 2 : ℝ) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hz : bessZetaC x = (ζ : ℂ) := by
    rw [bessZetaC, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le,
      hζ]
    push_cast; ring
  have hK : bessK (ζ : ℂ)⁻¹ = ((∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(1 / 6 : ℝ)) *
      (2 + t / ζ) ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) := by
    rw [bessK, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have h2 : 0 ≤ 2 + t / ζ := by positivity
    rw [bessKF, show (-(1 / 6 : ℂ)) = ((-(1 / 6) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow ht0.le, show (2 : ℂ) + (t : ℂ) * (ζ : ℂ)⁻¹ = ((2 + t / ζ : ℝ) : ℂ) by
        push_cast; ring, ← ofReal_cpow h2, ← ofReal_neg, ← ofReal_exp]
    push_cast
    ring
  rw [bessG, hz, hK, show (-(1 / 6 : ℂ)) = ((-(1 / 6) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hζ0.le, ← ofReal_neg, ← ofReal_exp]
  push_cast
  ring

/-- **DLMF 9.5.8**: `Ai(z) = e^{−ζ}ζ^{−1/6}/(√π (48)^{1/6} Γ(5/6)) ∫_0^∞ e^{−t} t^{−1/6}
(2 + t/ζ)^{−1/6} dt`, `|ph z| < 2π/3`, `ζ = (2/3)z^{3/2}`. -/
theorem dlmf_9_5_8 {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 2 * π / 3) :
    airyAi z = cexp (-(2 / 3 * z ^ (3 / 2 : ℂ))) * (2 / 3 * z ^ (3 / 2 : ℂ)) ^ (-(1 / 6 : ℂ)) /
      ((Real.sqrt π * (48 : ℝ) ^ (1 / 6 : ℝ) * Real.Gamma (5 / 6) : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 6 : ℂ)) *
        (2 + t / (2 / 3 * z ^ (3 / 2 : ℂ))) ^ (-(1 / 6 : ℂ)) := by
  have hπ := Real.pi_pos
  have hV : z ∈ bessV := by
    refine ⟨?_, abs_lt.1 hz⟩
    rw [mem_slitPlane_iff_arg]
    exact ⟨by linarith [(abs_lt.1 hz).2], hz0⟩
  have e : bessG z = cexp (-(2 / 3 * z ^ (3 / 2 : ℂ))) * (2 / 3 * z ^ (3 / 2 : ℂ)) ^ (-(1 / 6 : ℂ)) /
      ((Real.sqrt π * (48 : ℝ) ^ (1 / 6 : ℝ) * Real.Gamma (5 / 6) : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 6 : ℂ)) *
        (2 + t / (2 / 3 * z ^ (3 / 2 : ℂ))) ^ (-(1 / 6 : ℂ)) := by
    rw [bessG, bessK, bessZetaC]
    congr 1
  rw [← e]
  refine eqOn_of_eq_on_pos_reals
    (differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_bessV)
    (differentiableOn_bessG.analyticOnNhd isOpen_bessV) isPreconnected_bessV isOpen_bessV
    one_mem_bessV (fun x hx _ => ?_) hV
  rw [airyAi_ofReal, dlmf_9_5_8_real hx, bessG_ofReal hx]

end Azurite.DLMF
