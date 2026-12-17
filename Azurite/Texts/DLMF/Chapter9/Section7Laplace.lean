/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section5Bessel

@[expose] public section

/-!
# A second Laplace form of `Ai` (the `K_{−1/3}` form)

For `x > 0`, `ξ = ⅔x^{3/2}`,

  `Ai(x) = (Ai(0)/L) M₀(ξ)`,  `M_k(ξ) = ∫₀^∞ (1 + v)^k e^{−ξ(1+v)} (v(2 + v))^{−5/6} dv`,

`L = ∫₀^∞ (v(2+v))^{−5/6} dv`, and `Ai′(x) = −(Ai(0)/L) x^{1/2} M₁(ξ)` (the representation
`K_{1/3} = K_{−1/3}` of 10.32.8 with `ν = −1/3`; cf. `Section5Bessel` for the `ν = 1/3` form).
Proof: `w(x) = M₀(ξ)` solves Airy's equation (`ξ(M₂ − M₀) = M₁/3` by one integration by parts),
is bounded on `[1, ∞)` and tends to `L` at `0⁺`, so `w = (L/Ai(0)) Ai` (`airy_eq_of_bounded`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `(v(2 + v))^{−5/6}`. -/
noncomputable def lapW (v : ℝ) : ℝ := (v * (2 + v)) ^ (-(5 / 6 : ℝ))

/-- `(1 + v)^k e^{−ξ(1+v)} (v(2 + v))^{−5/6}`. -/
noncomputable def airyLapF (k : ℕ) (ξ v : ℝ) : ℝ := (1 + v) ^ k * Real.exp (-(ξ * (1 + v))) * lapW v

/-- `M_k(ξ) = ∫₀^∞ (1 + v)^k e^{−ξ(1+v)} (v(2 + v))^{−5/6} dv`. -/
noncomputable def lapM (k : ℕ) (ξ : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), airyLapF k ξ v

theorem lapW_pos {v : ℝ} (hv : 0 < v) : 0 < lapW v := Real.rpow_pos_of_pos (by positivity) _

theorem lapW_le {v : ℝ} (hv : 0 < v) : lapW v ≤ v ^ (-(5 / 6 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos hv (by nlinarith) (by norm_num)

theorem lapW_le_sq {v : ℝ} (hv : 0 < v) : lapW v ≤ v ^ (-(5 / 3 : ℝ)) := by
  rw [show -(5 / 3 : ℝ) = 2 * -(5 / 6) by norm_num, Real.rpow_mul hv.le]
  rw [show v ^ (2 : ℝ) = v * v by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)

theorem continuousOn_lapW : ContinuousOn lapW (Ioi 0) := fun s hs =>
  (Real.continuousAt_rpow_const _ _ (Or.inl (by have : (0 : ℝ) < s := hs; positivity))).comp
    (f := fun s : ℝ => s * (2 + s)) (by fun_prop : Continuous fun s : ℝ => s * (2 + s)).continuousAt
    |>.continuousWithinAt

theorem continuousOn_lapF (k : ℕ) (ξ : ℝ) : ContinuousOn (airyLapF k ξ) (Ioi 0) := by
  unfold airyLapF
  exact ((by fun_prop : Continuous fun s : ℝ => (1 + s) ^ k * Real.exp (-(ξ * (1 + s)))).continuousOn).mul
    continuousOn_lapW

theorem airyLapF_nonneg (k : ℕ) (ξ : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ airyLapF k ξ s := by
  unfold airyLapF; have := lapW_pos hs; positivity

theorem airyLapF_le {c ξ : ℝ} (hc : 0 < c) (hξ : c ≤ ξ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    airyLapF k ξ s ≤ k ! / (c / 2) ^ k * (s ^ (-(5 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) := by
  have h1 : 0 ≤ 1 + s := by linarith
  have hp := pow_mul_exp_neg_le (by positivity : 0 < c / 2) h1 k
  have hE : Real.exp (-(ξ * (1 + s))) ≤
      Real.exp (-(c / 2 * (1 + s))) * Real.exp (-(c / 2 * s)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hW := lapW_le hs
  have hW0 := (lapW_pos hs).le
  unfold airyLapF
  calc (1 + s) ^ k * Real.exp (-(ξ * (1 + s))) * lapW s
      ≤ (1 + s) ^ k * (Real.exp (-(c / 2 * (1 + s))) * Real.exp (-(c / 2 * s))) *
          s ^ (-(5 / 6 : ℝ)) := by
        gcongr
    _ = ((1 + s) ^ k * Real.exp (-(c / 2 * (1 + s)))) *
          (s ^ (-(5 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) := by ring
    _ ≤ k ! / (c / 2) ^ k * (s ^ (-(5 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) :=
        mul_le_mul_of_nonneg_right hp (by positivity)

theorem integrableOn_lap_bound {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ (-(5 / 6 : ℝ)) * Real.exp (-(c / 2 * s))) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul (by norm_num) (by positivity)

theorem integrableOn_lapF (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : IntegrableOn (airyLapF k ξ) (Ioi 0) := by
  refine ((integrableOn_lap_bound hξ).const_mul (k ! / (ξ / 2) ^ k)).mono'
    ((continuousOn_lapF k ξ).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  rw [Real.norm_of_nonneg (airyLapF_nonneg k ξ hs0)]
  exact airyLapF_le hξ le_rfl k hs0

theorem lapM_nonneg (k : ℕ) (ξ : ℝ) : 0 ≤ lapM k ξ :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => airyLapF_nonneg k ξ hs

/-- `M_k′(ξ) = −M_{k+1}(ξ)`. -/
theorem hasDerivAt_lapM (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (lapM k) (-lapM (k + 1) ξ) ξ := by
  have hd : ∀ (y s : ℝ), HasDerivAt (fun y => airyLapF k y s) (-airyLapF (k + 1) y s) y := by
    intro y s
    have h : HasDerivAt (fun y : ℝ => -(y * (1 + s))) (-(1 * (1 + s))) y :=
      ((hasDerivAt_id y).mul_const (1 + s)).neg
    have h2 := ((h.exp).const_mul ((1 + s) ^ k)).mul_const (lapW s)
    refine h2.congr_deriv ?_
    simp only [airyLapF]; ring
  set c := ξ / 2 with hc
  have hc0 : 0 < c := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y s => airyLapF k y s) (F' := fun y s => -airyLapF (k + 1) y s)
    (x₀ := ξ) (bound := fun s => (k + 1)! / (c / 2) ^ (k + 1) *
      (s ^ (-(5 / 6 : ℝ)) * Real.exp (-(c / 2 * s))))
    (Metric.ball_mem_nhds ξ hc0)
    (Eventually.of_forall fun y => (continuousOn_lapF k y).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_lapF k hξ)
    ((continuousOn_lapF (k + 1) ξ).aestronglyMeasurable measurableSet_Ioi).neg
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs y hy => by
      have hs0 : (0 : ℝ) < s := hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      rw [norm_neg, Real.norm_of_nonneg (airyLapF_nonneg _ _ hs0)]
      exact airyLapF_le hc0 (by rw [hc]; linarith) (k + 1) hs0)
    ((integrableOn_lap_bound hc0).const_mul _)
    (Eventually.of_forall fun s y _ => hd y s)
  rw [integral_neg] at key
  exact key.2

/-- `ξ(M₂ − M₀) = M₁/3`. -/
theorem lapM_rel {ξ : ℝ} (hξ : 0 < ξ) : ξ * (lapM 2 ξ - lapM 0 ξ) = 1 / 3 * lapM 1 ξ := by
  set f : ℝ → ℝ := fun s => (s * (2 + s)) ^ (1 / 6 : ℝ) * Real.exp (-(ξ * (1 + s))) with hf
  set f' : ℝ → ℝ := fun s => 1 / 3 * airyLapF 1 ξ s - ξ * (airyLapF 2 ξ s - airyLapF 0 ξ s) with hf'
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have hb : 0 < s * (2 + s) := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s * (2 + s)) (1 * (2 + s) + s * 1) s :=
      (hasDerivAt_id s).mul ((hasDerivAt_id s).const_add 2)
    have h2 := h1.rpow_const (p := 1 / 6) (Or.inl hb.ne')
    have h3 : HasDerivAt (fun s : ℝ => -(ξ * (1 + s))) (-(ξ * 1)) s :=
      (((hasDerivAt_id s).const_add 1).const_mul ξ).neg
    refine (h2.mul h3.exp).congr_deriv ?_
    simp only [hf', airyLapF, lapW]
    have e : (s * (2 + s)) ^ (1 / 6 - 1 : ℝ) = (s * (2 + s)) ^ (-(5 / 6 : ℝ)) := by norm_num
    have e2 : (s * (2 + s)) ^ (1 / 6 : ℝ) = s * (2 + s) * (s * (2 + s)) ^ (-(5 / 6 : ℝ)) := by
      rw [show (1 / 6 : ℝ) = 1 + -(5 / 6) by norm_num, Real.rpow_add hb, Real.rpow_one]
    rw [e, e2]
    ring
  have hint : IntegrableOn f' (Ioi 0) :=
    ((integrableOn_lapF 1 hξ).const_mul _).sub
      (((integrableOn_lapF 2 hξ).sub (integrableOn_lapF 0 hξ)).const_mul _)
  have hf0 : f 0 = 0 := by simp [hf]
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp
      (f := fun s : ℝ => s * (2 + s)) (by fun_prop : Continuous fun s : ℝ => s * (2 + s)).continuousAt).mul
      (by fun_prop : Continuous fun s : ℝ => Real.exp (-(ξ * (1 + s)))).continuousAt
  have htop : Tendsto f atTop (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ => 6 / ξ ^ 3 / (1 + s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with s hs
      simp only [hf]; positivity
    · filter_upwards [eventually_gt_atTop 0] with s hs
      have h1 : 0 < 1 + s := by linarith
      have hP : (s * (2 + s)) ^ (1 / 6 : ℝ) ≤ (1 + s) ^ 2 := by
        have hb : 0 ≤ s * (2 + s) := by positivity
        rcases le_or_gt (s * (2 + s)) 1 with h | h
        · exact (Real.rpow_le_one hb h (by norm_num)).trans (by nlinarith)
        · calc (s * (2 + s)) ^ (1 / 6 : ℝ) ≤ (s * (2 + s)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
            _ ≤ (1 + s) ^ 2 := by rw [Real.rpow_one]; nlinarith
      have hb := pow_mul_exp_neg_le hξ h1.le 3
      simp only [hf]
      rw [le_div_iff₀ h1]
      calc (s * (2 + s)) ^ (1 / 6 : ℝ) * Real.exp (-(ξ * (1 + s))) * (1 + s)
          ≤ (1 + s) ^ 2 * Real.exp (-(ξ * (1 + s))) * (1 + s) := by gcongr
        _ = (1 + s) ^ 3 * Real.exp (-(ξ * (1 + s))) := by ring
        _ ≤ 3 ! / ξ ^ 3 := hb
        _ = 6 / ξ ^ 3 := by norm_num
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  rw [hf0, sub_zero] at key
  have key' : ∫ s in Ioi (0 : ℝ), (1 / 3 * airyLapF 1 ξ s - ξ * (airyLapF 2 ξ s - airyLapF 0 ξ s)) = 0 :=
    key
  rw [integral_sub (f := fun s => 1 / 3 * airyLapF 1 ξ s)
    (g := fun s => ξ * (airyLapF 2 ξ s - airyLapF 0 ξ s)) ((integrableOn_lapF 1 hξ).const_mul _)
    (((integrableOn_lapF 2 hξ).sub (integrableOn_lapF 0 hξ)).const_mul _), integral_const_mul,
    integral_const_mul, integral_sub (f := fun s => airyLapF 2 ξ s) (g := fun s => airyLapF 0 ξ s)
    (integrableOn_lapF 2 hξ) (integrableOn_lapF 0 hξ)] at key'
  simp only [lapM]
  linarith

/-! ### The solution `w(x) = M₀(ξ)` -/

/-- `w(x) = M₀(ξ)`. -/
noncomputable def lapWsol (x : ℝ) : ℝ := lapM 0 (bessZeta x)

/-- `w′(x) = −x^{1/2} M₁(ξ)`. -/
noncomputable def lapWsolD (x : ℝ) : ℝ := -(Real.sqrt x * lapM 1 (bessZeta x))

theorem hasDerivAt_lapWsol {x : ℝ} (hx : 0 < x) : HasDerivAt lapWsol (lapWsolD x) x := by
  have h0 := (hasDerivAt_lapM 0 (bessZeta_pos hx)).comp x (hasDerivAt_bessZeta hx)
  refine h0.congr_deriv ?_
  simp only [lapWsolD]; ring

theorem hasDerivAt_lapWsolD {x : ℝ} (hx : 0 < x) :
    HasDerivAt lapWsolD (x * lapWsol x) x := by
  have hz := hasDerivAt_bessZeta hx
  have h1 := (hasDerivAt_lapM 1 (bessZeta_pos hx)).comp x hz
  have hs := Real.sqrt_pos.2 hx
  have h := ((Real.hasDerivAt_sqrt hx.ne').mul h1).neg
  refine h.congr_deriv ?_
  have hrel := lapM_rel (bessZeta_pos hx)
  have e := Real.sq_sqrt hx.le
  have hz' : bessZeta x = 2 / 3 * x * Real.sqrt x := rfl
  simp only [lapWsol, Function.comp, show (1 + 1 : ℕ) = 2 from rfl]
  rw [hz'] at hrel ⊢
  generalize lapM 0 (2 / 3 * x * Real.sqrt x) = A at *
  generalize lapM 1 (2 / 3 * x * Real.sqrt x) = B at *
  generalize lapM 2 (2 / 3 * x * Real.sqrt x) = C at *
  have hs0 : Real.sqrt x ≠ 0 := hs.ne'
  field_simp
  linear_combination 3 * hrel + (2 * Real.sqrt x * C) * e

/-! ### The constant and the identification -/

theorem integrableOn_lapW : IntegrableOn lapW (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(5 / 6)) (by norm_num))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    refine h.mono' ((continuousOn_lapW.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
        fun v hv => ?_))
    rw [Real.norm_of_nonneg (lapW_pos hv.1).le]
    exact lapW_le hv.1
  · refine (integrableOn_Ioi_rpow_of_lt (a := -(5 / 3)) (by norm_num) one_pos).mono'
      ((continuousOn_lapW.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
          fun v hv => ?_))
    have hv0 : (0 : ℝ) < v := lt_trans one_pos hv
    rw [Real.norm_of_nonneg (lapW_pos hv0).le]
    exact lapW_le_sq hv0

/-- `L = ∫₀^∞ (v(2+v))^{−5/6} dv`. -/
noncomputable def lapL : ℝ := ∫ v in Ioi (0 : ℝ), lapW v

theorem lapL_pos : 0 < lapL := by
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ integrableOn_lapW |>.2 ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => (lapW_pos hv).le)
  · have : Ioi (0 : ℝ) ⊆ Function.support lapW := fun v hv => (lapW_pos hv).ne'
    rw [inter_eq_right.2 this]
    simp

theorem airyLapF_zero_le {ξ : ℝ} (hξ : 0 ≤ ξ) {v : ℝ} (hv : 0 < v) : airyLapF 0 ξ v ≤ lapW v := by
  have := lapW_pos hv
  unfold airyLapF
  rw [pow_zero, one_mul]
  exact mul_le_of_le_one_left this.le (Real.exp_le_one_iff.2 (by nlinarith))

theorem lapM_zero_le {ξ : ℝ} (hξ : 0 < ξ) : lapM 0 ξ ≤ lapL :=
  setIntegral_mono_on (integrableOn_lapF 0 hξ) integrableOn_lapW measurableSet_Ioi
    fun _ hv => airyLapF_zero_le hξ.le hv

theorem tendsto_lapM_zero : Tendsto (lapM 0) (𝓝[>] 0) (𝓝 lapL) := by
  refine tendsto_integral_filter_of_dominated_convergence lapW ?_ ?_ integrableOn_lapW ?_
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact (integrableOn_lapF 0 hξ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_of_nonneg (airyLapF_nonneg 0 ξ hv)]
    exact airyLapF_zero_le (le_of_lt hξ) hv
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v _ => ?_)
    have hc : Continuous fun ξ : ℝ => airyLapF 0 ξ v := by unfold airyLapF; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [airyLapF] using this

/-- **The `K_{−1/3}` Laplace form of `Ai`**: `Ai(x) = (Ai(0)/L) M₀(ξ)` for `x > 0`. -/
theorem airyAi_eq_lapM {x : ℝ} (hx : 0 < x) :
    Airy.Ai x = Airy.c₁ / lapL * lapM 0 (bessZeta x) := by
  have hB : ∀ y, 1 ≤ y → |lapWsol y| ≤ lapL := fun y hy => by
    have hy0 : (0 : ℝ) < y := by linarith
    rw [lapWsol, abs_of_nonneg (lapM_nonneg 0 _)]
    exact lapM_zero_le (bessZeta_pos hy0)
  have hL : Tendsto lapWsol (𝓝[>] 0) (𝓝 lapL) := tendsto_lapM_zero.comp tendsto_bessZeta
  have h := airy_eq_of_bounded (fun y hy => hasDerivAt_lapWsol hy)
    (fun y hy => hasDerivAt_lapWsolD hy) hB hL hx
  have hc1 := Airy.c₁_pos.ne'
  have hL0 := lapL_pos.ne'
  rw [lapWsol] at h
  rw [h]; field_simp

/-- `Ai′(x) = −(Ai(0)/L) x^{1/2} M₁(ξ)` for `x > 0`. -/
theorem airyAiD_eq_lapM {x : ℝ} (hx : 0 < x) :
    Airy.AiD x = -(Airy.c₁ / lapL * (Real.sqrt x * lapM 1 (bessZeta x))) := by
  have heq : lapWsol =ᶠ[𝓝 x] fun y => lapL / Airy.c₁ * Airy.Ai y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hc1 := Airy.c₁_pos.ne'
    have hL0 := lapL_pos.ne'
    rw [airyAi_eq_lapM hy, lapWsol]; field_simp
  have h1 := (hasDerivAt_lapWsol hx).congr_of_eventuallyEq heq.symm
  have h2 := (Airy.hasDerivAt_Ai x).const_mul (lapL / Airy.c₁)
  have := h2.unique h1
  have hc1 := Airy.c₁_pos.ne'
  have hL0 := lapL_pos.ne'
  rw [lapWsolD] at this
  field_simp at this ⊢
  linarith

end Azurite.DLMF
