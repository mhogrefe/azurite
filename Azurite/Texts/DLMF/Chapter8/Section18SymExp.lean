/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18SymBound
public import Azurite.Texts.DLMF.Chapter8.Section12Asymp

@[expose] public section

/-!
# DLMF 8.18.9: the uniform erfc expansion of `I_x(a, b)`, symmetric case

`dlmf_8_18_9`: as `a + b → ∞`, uniformly for `x ∈ (0, 1)` and `a/(a + b) ∈ [δ, 1 − δ]`,
`I_x(a, b) = ½ erfc(−η√((a + b)/2)) + (2π(a + b))^{−1/2} (x/x₀)^a ((1 − x)/(1 − x₀))^b
  (c₀(η) + O((a + b)^{−1}))`
(the `k = 0` term of 8.18.9; DLMF gives no formula for `c_k`, `k ≥ 1`).

The proof needs no Stirling formula. With `N = a + b`, `E = e^{−Nη²/2}`, `r = √(2πN)`,
`R = I − ½erfc(−η√(N/2)) − E c₀/r` satisfies (`hasDerivAt_symR`)
`dR/dx = E η′ (τ η/(x − x₀) − D/r)`, `D = c₀′ − β(1 − ηc₀)`, `τ = K − sN/r − βs/r` a constant
(`K = x₀^a(1 − x₀)^b/B(a, b)`). The normalization `R(0+) = R(1−) = 0` bounds `τ`
(`symTau_bound`, comparing `R − (τ/K)I` with `±E`), and comparison of `±R` with
`A ½erfc(|η|√(N/2)) + B E` gives `|R| ≤ (A/2 + B)E` with `A, B = O(N^{−3/2})`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### One-sided comparison lemmas -/

theorem le_of_deriv_nonpos_Ico {F F' : ℝ → ℝ} {p L : ℝ} (hc : ContinuousOn F (Ico p 1))
    (hd : ∀ y ∈ Ioo p 1, HasDerivAt F (F' y) y) (hneg : ∀ y ∈ Ioo p 1, F' y ≤ 0)
    (hlim : Tendsto F (𝓝[<] 1) (𝓝 L)) : ∀ y ∈ Ico p 1, L ≤ F y := by
  have hanti : AntitoneOn F (Ico p 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico p 1) hc ?_ ?_
    · intro y hy; rw [interior_Ico] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Ico] at hy
      rw [(hd y hy).deriv]; exact hneg y hy
  intro y hy
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hy.2] with x hx
  exact hanti hy ⟨hy.1.trans hx.1.le, hx.2⟩ hx.1.le

theorem le_of_deriv_nonneg_Ioc {F F' : ℝ → ℝ} {p L : ℝ} (hc : ContinuousOn F (Ioc 0 p))
    (hd : ∀ y ∈ Ioo 0 p, HasDerivAt F (F' y) y) (hpos : ∀ y ∈ Ioo 0 p, 0 ≤ F' y)
    (hlim : Tendsto F (𝓝[>] 0) (𝓝 L)) : ∀ y ∈ Ioc 0 p, L ≤ F y := by
  have hmono : MonotoneOn F (Ioc 0 p) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 p) hc ?_ ?_
    · intro y hy; rw [interior_Ioc] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Ioc] at hy
      rw [(hd y hy).deriv]; exact hpos y hy
  intro y hy
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
  exact hmono ⟨hx.1, hx.2.le.trans hy.2⟩ hy hx.2.le

/-! ### `η`, `E` and their derivatives -/

/-- `E = e^{Nψ} = e^{−Nη²/2}`. -/
noncomputable def symE (N p x : ℝ) : ℝ := Real.exp (N * symPsi p x)

/-- `c₀` with its limiting value at `x = x₀` (8.18.12). -/
noncomputable def symC0f (p x : ℝ) : ℝ :=
  if x = p then (1 - 2 * p) / (3 * Real.sqrt (p * (1 - p))) else symC0 p x

theorem symPsi_self {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : symPsi p p = 0 := by
  simp [symPsi, div_self hp.1.ne', div_self (show 1 - p ≠ 0 by linarith [hp.2])]

theorem abs_symEta {p x : ℝ} : |symEta p x| = Real.sqrt (-2 * symPsi p x) := by
  unfold symEta; split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]

theorem symEta_sq {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    symEta p x ^ 2 = -2 * symPsi p x := by
  linarith [(dlmf_8_18_10 hp hx).1]

theorem symEta_pos {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (h : p < x) :
    0 < symEta p x := by
  have := (dlmf_8_18_10 hp hx).2 h.ne'
  exact (div_pos_iff_of_pos_right (by linarith)).1 this

theorem symEta_neg {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (h : x < p) :
    symEta p x < 0 := by
  have := (dlmf_8_18_10 hp hx).2 h.ne
  rw [div_pos_iff] at this
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · exact h1

theorem hasDerivAt_symEta {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ p) :
    HasDerivAt (symEta p) ((x - p) / (x * (1 - x) * symEta p x)) x := by
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hg := (hasDerivAt_symPsi hp hx).const_mul (-2)
  have hgpos : 0 < -2 * symPsi p x := by linarith [symPsi_neg hp hx hxp]
  have hsq := hg.sqrt hgpos.ne'
  have hsq0 : 0 < Real.sqrt (-2 * symPsi p x) := Real.sqrt_pos.2 hgpos
  have hval : ∀ e : ℝ, e ^ 2 = -2 * symPsi p x → e ≠ 0 →
      (x - p) / (x * (1 - x) * e) = -2 * (p / x - (1 - p) / (1 - x)) / (2 * e) := by
    intro e _ he
    have := hx.1.ne'; have := hx1.ne'
    field_simp
    ring
  rcases lt_or_gt_of_ne hxp with h | h
  · -- `η = −√(−2ψ)` near `x`
    have hev : (fun y => -Real.sqrt (-2 * symPsi p y)) =ᶠ[𝓝 x] symEta p := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [symEta, show y < p from hy]
    have hη : symEta p x = -Real.sqrt (-2 * symPsi p x) := by simp [symEta, h]
    refine (hsq.neg.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [hval (symEta p x) (symEta_sq hp hx) (symEta_neg hp hx h).ne, hη]
    have := hsq0.ne'
    field_simp
  · have hev : (fun y => Real.sqrt (-2 * symPsi p y)) =ᶠ[𝓝 x] symEta p := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [symEta, not_lt.2 (le_of_lt (show p < y from hy))]
    have hη : symEta p x = Real.sqrt (-2 * symPsi p x) := by simp [symEta, not_lt.2 h.le]
    refine (hsq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [hval (symEta p x) (symEta_sq hp hx) (symEta_pos hp hx h).ne', hη]

theorem continuousAt_symEta_self {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (symEta p) p := by
  have hψ : Tendsto (symPsi p) (𝓝 p) (𝓝 0) := by
    have := (hasDerivAt_symPsi hp hp).continuousAt.tendsto
    rwa [symPsi_self hp] at this
  have h0 : symEta p p = 0 := by
    rw [← abs_eq_zero, abs_symEta, symPsi_self hp]; simp
  rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
  have : Tendsto (fun y => Real.sqrt (-2 * symPsi p y)) (𝓝 p) (𝓝 (Real.sqrt (-2 * 0))) :=
    (hψ.const_mul (-2)).sqrt
  simp only [mul_zero, Real.sqrt_zero] at this
  refine this.congr fun y => ?_
  rw [Real.norm_eq_abs, abs_symEta]

theorem continuousAt_symEta {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (symEta p) x := by
  rcases eq_or_ne x p with rfl | hxp
  · exact continuousAt_symEta_self hp
  · exact (hasDerivAt_symEta hp hx hxp).continuousAt

theorem hasDerivAt_symE (N : ℝ) {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (symE N p) (symE N p x * (N * (p / x - (1 - p) / (1 - x)))) x :=
  ((hasDerivAt_symPsi hp hx).const_mul N).exp

theorem symE_self (N : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : symE N p p = 1 := by
  simp [symE, symPsi_self hp]

theorem symE_pos (N p x : ℝ) : 0 < symE N p x := Real.exp_pos _

/-- `e^{−η²N/2} = E`. -/
theorem exp_symEta_sq {N p x : ℝ} (hN : 0 ≤ N) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-(symEta p x * Real.sqrt (N / 2)) ^ 2) = symE N p x := by
  rw [mul_pow, Real.sq_sqrt (by positivity), symEta_sq hp hx, symE]
  congr 1; ring

/-! ### Limits at the endpoints -/

theorem tendsto_symPsi_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (symPsi p) (𝓝[<] 1) atBot := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h1 : Tendsto (fun x => p * Real.log (x / p)) (𝓝[<] 1) (𝓝 (p * Real.log (1 / p))) := by
    have : ContinuousAt (fun x => p * Real.log (x / p)) 1 :=
      continuousAt_const.mul ((continuousAt_id.div_const p).log (by simp [hp.1.ne']))
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => (1 - x) / (1 - p)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => (1 - x) / (1 - p)) (𝓝 1) (𝓝 ((1 - 1) / (1 - p))) :=
        ((continuous_const.sub continuous_id).div_const _).tendsto 1
      rw [sub_self, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_pos (sub_pos.2 hx) hp1
  have h3 := (Real.tendsto_log_nhdsGT_zero.comp h2).const_mul_atBot hp1
  exact h1.add_atBot h3

theorem tendsto_symPsi_zero {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (symPsi p) (𝓝[>] 0) atBot := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h1 : Tendsto (fun x => (1 - p) * Real.log ((1 - x) / (1 - p))) (𝓝[>] 0)
      (𝓝 ((1 - p) * Real.log ((1 - 0) / (1 - p)))) := by
    have : ContinuousAt (fun x => (1 - p) * Real.log ((1 - x) / (1 - p))) 0 :=
      continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).div_const _).log
        (by simp [hp1.ne']))
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => x / p) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => x / p) (𝓝 0) (𝓝 (0 / p)) :=
        (continuous_id.div_const _).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_pos hx hp.1
  have h3 := (Real.tendsto_log_nhdsGT_zero.comp h2).const_mul_atBot hp.1
  exact h3.atBot_add h1

theorem tendsto_symE_one {N p : ℝ} (hN : 0 < N) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (symE N p) (𝓝[<] 1) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_symPsi_one hp).const_mul_atBot hN)

theorem tendsto_symE_zero {N p : ℝ} (hN : 0 < N) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (symE N p) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_symPsi_zero hp).const_mul_atBot hN)

theorem tendsto_symEta_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (symEta p) (𝓝[<] 1) atTop := by
  have h := Real.tendsto_sqrt_atTop.comp ((tendsto_symPsi_one hp).const_mul_atBot_of_neg
    (by norm_num : (-2 : ℝ) < 0))
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hp.2] with x hx
  simp [symEta, not_lt.2 hx.1.le]

theorem tendsto_symEta_zero {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (symEta p) (𝓝[>] 0) atBot := by
  have h := tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp
    ((tendsto_symPsi_zero hp).const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)))
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hp.1] with x hx
  simp [symEta, hx.2]

/-! ### The incomplete beta function as a function of `x` -/

theorem hasDerivAt_incBeta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (incBeta a b) (x ^ (a - 1) * (1 - x) ^ (b - 1)) x := by
  have hc : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) y :=
    fun y hy => (continuousAt_id.rpow_const (Or.inl hy.1.ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.2 hy.2).ne'))
  have hcon : ContinuousOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) :=
    fun y hy => (hc y hy).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_beta ha hb ⟨hx.1.le, hx.2.le⟩)
    (hcon.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc x hx)

theorem continuousOn_incBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (incBeta a b) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (f := fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1))
    (by
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
        (intervalIntegrable_beta ha hb ⟨zero_le_one, le_rfl⟩))
  rw [uIcc_of_le zero_le_one] at h
  exact h

theorem tendsto_regIncBeta_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (regIncBeta a b) (𝓝[<] 1) (𝓝 1) := by
  have h := ((continuousOn_incBeta ha hb) 1 ⟨zero_le_one, le_rfl⟩).tendsto
  have h' : Tendsto (incBeta a b) (𝓝[<] 1) (𝓝 (incBeta a b 1)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact h.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have := h'.div_const (betaR a b)
  rwa [← betaR_eq_incBeta_one ha hb, div_self (betaR_pos ha hb).ne'] at this

theorem tendsto_regIncBeta_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (regIncBeta a b) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuousOn_incBeta ha hb) 0 ⟨le_rfl, zero_le_one⟩).tendsto
  have h' : Tendsto (incBeta a b) (𝓝[>] 0) (𝓝 (incBeta a b 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact h.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have := h'.div_const (betaR a b)
  rwa [incBeta_zero, zero_div] at this

/-! ### The remainder and its derivative -/

theorem symX0_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : symX0 a b ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos ha (by linarith), by rw [symX0, div_lt_one (by linarith)]; linarith⟩

theorem one_sub_symX0 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 - symX0 a b = b / (a + b) := by
  have : a + b ≠ 0 := by linarith
  unfold symX0; field_simp; ring

theorem symE_eq_rpow {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    symE (a + b) (symX0 a b) x =
      (x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b := by
  have hN : 0 < a + b := by linarith
  have hp0 := (symX0_mem ha hb).1
  have hq0 : 0 < 1 - symX0 a b := by linarith [(symX0_mem ha hb).2]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  rw [Real.rpow_def_of_pos (div_pos hx.1 hp0), Real.rpow_def_of_pos (div_pos hx1 hq0),
    ← Real.exp_add, symE, symPsi]
  congr 1
  generalize Real.log (x / symX0 a b) = L1
  generalize Real.log ((1 - x) / (1 - symX0 a b)) = L2
  rw [one_sub_symX0 ha hb]
  unfold symX0
  field_simp

theorem beta_integrand_eq {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ (a - 1) * (1 - x) ^ (b - 1) = symX0 a b ^ a * (1 - symX0 a b) ^ b *
      symE (a + b) (symX0 a b) x / (x * (1 - x)) := by
  have hp0 := (symX0_mem ha hb).1
  have hq0 : 0 < 1 - symX0 a b := by linarith [(symX0_mem ha hb).2]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  rw [symE_eq_rpow ha hb hx, Real.div_rpow hx.1.le hp0.le, Real.div_rpow hx1.le hq0.le,
    Real.rpow_sub_one hx.1.ne', Real.rpow_sub_one hx1.ne']
  have := (Real.rpow_pos_of_pos hp0 a).ne'
  have := (Real.rpow_pos_of_pos hq0 b).ne'
  have := hx.1.ne'; have := hx1.ne'
  field_simp

theorem hasDerivAt_symC0 {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ p) :
    HasDerivAt (symC0 p) (symC0D p x * ((x - p) / (x * (1 - x) * symEta p x))) x := by
  have hη := hasDerivAt_symEta hp hx hxp
  have hη0 : symEta p x ≠ 0 := by
    rcases lt_or_gt_of_ne hxp with h | h
    · exact (symEta_neg hp hx h).ne
    · exact (symEta_pos hp hx h).ne'
  have hv : x - p ≠ 0 := sub_ne_zero.2 hxp
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h := ((hasDerivAt_const x (1 : ℝ)).div hη hη0).sub
    ((hasDerivAt_const x (Real.sqrt (p * (1 - p)))).div ((hasDerivAt_id x).sub_const p) hv)
  refine h.congr_deriv ?_
  simp only [symC0D, id]
  have := hx.1.ne'
  field_simp
  ring

theorem hasDerivAt_symC0f {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ p) :
    HasDerivAt (symC0f p) (symC0D p x * ((x - p) / (x * (1 - x) * symEta p x))) x := by
  refine (hasDerivAt_symC0 hp hx hxp).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hxp] with y hy
  simp [symC0f, hy]

/-- `K = x₀^a(1 − x₀)^b/B(a, b)`. -/
noncomputable def symK (a b : ℝ) : ℝ := symX0 a b ^ a * (1 - symX0 a b) ^ b / betaR a b

/-- The constant `τ = K − sN/r − βs/r`, `r = √(2πN)`. -/
noncomputable def symTau (a b : ℝ) : ℝ :=
  symK a b - Real.sqrt (symX0 a b * (1 - symX0 a b)) * (a + b) / Real.sqrt (2 * π * (a + b)) -
    symBeta (symX0 a b) * Real.sqrt (symX0 a b * (1 - symX0 a b)) / Real.sqrt (2 * π * (a + b))

/-- The remainder `R = I − ½erfc(−η√(N/2)) − E c₀/√(2πN)`. -/
noncomputable def symR (a b x : ℝ) : ℝ :=
  regIncBeta a b x - BZ.erfc (-(symEta (symX0 a b) x * Real.sqrt ((a + b) / 2))) / 2 -
    symE (a + b) (symX0 a b) x * symC0f (symX0 a b) x / Real.sqrt (2 * π * (a + b))

/-- `D = c₀′ − β(1 − ηc₀)`. -/
noncomputable def symD (p x : ℝ) : ℝ := symC0D p x - symBeta p * (1 - symEta p x * symC0 p x)

theorem hasDerivAt_symR {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ symX0 a b) :
    HasDerivAt (symR a b)
      (symE (a + b) (symX0 a b) x *
        ((x - symX0 a b) / (x * (1 - x) * symEta (symX0 a b) x)) *
        (symTau a b * (symEta (symX0 a b) x / (x - symX0 a b)) -
          symD (symX0 a b) x / Real.sqrt (2 * π * (a + b)))) x := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  set p := symX0 a b with hpdef
  set N := a + b with hNdef
  have hη := hasDerivAt_symEta hpI hx hxp
  have hη0 : symEta p x ≠ 0 := by
    rcases lt_or_gt_of_ne hxp with h | h
    · exact (symEta_neg hpI hx h).ne
    · exact (symEta_pos hpI hx h).ne'
  have hI := (hasDerivAt_incBeta ha hb hx).div_const (betaR a b)
  have hErf := ((hasDerivAt_BZ_erfc (-(symEta p x * Real.sqrt (N / 2)))).comp x
    (hη.mul_const (Real.sqrt (N / 2))).neg).div_const 2
  have hEC := ((hasDerivAt_symE N hpI hx).mul (hasDerivAt_symC0f hpI hx hxp)).div_const
    (Real.sqrt (2 * π * N))
  have h := (hI.sub hErf).sub hEC
  refine h.congr_deriv ?_
  -- the algebra
  have hexp : Real.exp (-(-(symEta p x * Real.sqrt (N / 2))) ^ 2) = symE N p x := by
    rw [neg_sq]; exact exp_symEta_sq hN.le hpI hx
  have hc : Real.sqrt (N / 2) = N / Real.sqrt (2 * π * N) * Real.sqrt π := by
    have h1 := sqrt_half_div_sqrt_pi N hN.le
    have h2 := sqrt_two_pi_mul_mul_sqrt hN
    have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    have hr : 0 < Real.sqrt (2 * π * N) := Real.sqrt_pos.2 (by positivity)
    rw [div_eq_iff hpi.ne'] at h1
    have h3 : Real.sqrt (N / (2 * π)) = N / Real.sqrt (2 * π * N) := by
      rw [eq_div_iff hr.ne', mul_comm]; exact h2
    rw [h1, h3]
  have hint := beta_integrand_eq ha hb hx
  have hc0 : symC0f p x = 1 / symEta p x - Real.sqrt (p * (1 - p)) / (x - p) := by
    simp [symC0f, hxp, symC0]
  rw [hexp, hint, hc0, ← hNdef, ← hpdef]
  rw [hc]
  simp only [symTau, symK, symD, symC0]
  rw [← hpdef, ← hNdef]
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hr : 0 < Real.sqrt (2 * π * N) := Real.sqrt_pos.2 (by positivity)
  have hv : x - p ≠ 0 := sub_ne_zero.2 hxp
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hB := (betaR_pos ha hb).ne'
  have := hx.1.ne'
  field_simp
  ring

/-! ### Continuity and limits of the remainder -/

theorem continuousAt_symC0f {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (symC0f p) x := by
  rcases eq_or_ne x p with rfl | hxp
  · rw [continuousAt_iff_punctured_nhds]
    have hv : symC0f x x = (1 - 2 * x) / (3 * Real.sqrt (x * (1 - x))) := by simp [symC0f]
    rw [hv]
    refine (dlmf_8_18_12 hp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [symC0f, show y ≠ x from hy]
  · exact (hasDerivAt_symC0f hp hx hxp).continuousAt

theorem continuousAt_symR {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (symR a b) x := by
  have hpI := symX0_mem ha hb
  have hI := ((hasDerivAt_incBeta ha hb hx).div_const (betaR a b)).continuousAt
  have hEr : ContinuousAt (fun y => BZ.erfc (-(symEta (symX0 a b) y *
      Real.sqrt ((a + b) / 2)))) x :=
    ContinuousAt.comp (g := BZ.erfc) (hasDerivAt_BZ_erfc _).continuousAt
      ((continuousAt_symEta hpI hx).mul_const _).neg
  have hE := (hasDerivAt_symE (a + b) hpI hx).continuousAt
  have hC := continuousAt_symC0f hpI hx
  exact (hI.sub (hEr.div_const 2)).sub ((hE.mul hC).div_const _)

theorem tendsto_symR_one {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ symX0 a b → |symC0 (symX0 a b) x| ≤ M) :
    Tendsto (symR a b) (𝓝[<] 1) (𝓝 0) := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  have hc : 0 < Real.sqrt ((a + b) / 2) := Real.sqrt_pos.2 (by positivity)
  have h1 := tendsto_regIncBeta_one ha hb
  have h2 : Tendsto (fun x => BZ.erfc (-(symEta (symX0 a b) x * Real.sqrt ((a + b) / 2))))
      (𝓝[<] 1) (𝓝 2) :=
    dlmf_7_3_F1_bot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_symEta_one hpI).atTop_mul_const hc))
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[<] 1) (norm ∘ symC0f (symX0 a b)) := by
    refine isBoundedUnder_of_eventually_le (a := M) ?_
    filter_upwards [Ioo_mem_nhdsLT hpI.2] with x hx
    have hxp : x ≠ symX0 a b := hx.1.ne'
    simp only [Function.comp, Real.norm_eq_abs, symC0f, hxp, ↓reduceIte]
    exact hM x ⟨lt_trans hpI.1 hx.1, hx.2⟩ hxp
  have h3 := ((tendsto_symE_one hN hpI).zero_mul_isBoundedUnder_le hbd).div_const
    (Real.sqrt (2 * π * (a + b)))
  have := (h1.sub (h2.div_const 2)).sub h3
  rw [show (1 : ℝ) - 2 / 2 - 0 / Real.sqrt (2 * π * (a + b)) = 0 by ring] at this
  exact this

theorem tendsto_symR_zero {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ symX0 a b → |symC0 (symX0 a b) x| ≤ M) :
    Tendsto (symR a b) (𝓝[>] 0) (𝓝 0) := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  have hc : 0 < Real.sqrt ((a + b) / 2) := Real.sqrt_pos.2 (by positivity)
  have h1 := tendsto_regIncBeta_zero ha hb
  have h2 : Tendsto (fun x => BZ.erfc (-(symEta (symX0 a b) x * Real.sqrt ((a + b) / 2))))
      (𝓝[>] 0) (𝓝 0) :=
    dlmf_7_3_F1_top.comp (tendsto_neg_atBot_atTop.comp
      ((tendsto_symEta_zero hpI).atBot_mul_const hc))
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ symC0f (symX0 a b)) := by
    refine isBoundedUnder_of_eventually_le (a := M) ?_
    filter_upwards [Ioo_mem_nhdsGT hpI.1] with x hx
    have hxp : x ≠ symX0 a b := hx.2.ne
    simp only [Function.comp, Real.norm_eq_abs, symC0f, hxp, ↓reduceIte]
    exact hM x ⟨hx.1, lt_trans hx.2 hpI.2⟩ hxp
  have h3 := ((tendsto_symE_zero hN hpI).zero_mul_isBoundedUnder_le hbd).div_const
    (Real.sqrt (2 * π * (a + b)))
  have := (h1.sub (h2.div_const 2)).sub h3
  rw [show (0 : ℝ) - 0 / 2 - 0 / Real.sqrt (2 * π * (a + b)) = 0 by ring] at this
  exact this

/-! ### Signs -/

theorem symEtaD_pos {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hxp : x ≠ p) :
    0 < (x - p) / (x * (1 - x) * symEta p x) := by
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have h := (dlmf_8_18_10 hp hx).2 hxp
  have hxx : 0 < x * (1 - x) := mul_pos hx.1 hx1
  rw [mul_comm, ← div_div]
  refine div_pos ?_ hxx
  have hη0 : symEta p x ≠ 0 := by
    intro h0; rw [h0, zero_div] at h; exact lt_irrefl _ h
  have : (x - p) / symEta p x = 1 / (symEta p x / (x - p)) := by
    rw [one_div_div]
  rw [this]; exact one_div_pos.2 h

/-- `ψ′ = −η dη/dx`. -/
theorem symPsiD_eq {p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hη : symEta p x ≠ 0) :
    p / x - (1 - p) / (1 - x) = -(symEta p x * ((x - p) / (x * (1 - x) * symEta p x))) := by
  have := hx.1.ne'; have : 1 - x ≠ 0 := by linarith [hx.2]
  field_simp
  ring

theorem symK_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < symK a b := by
  have hpI := symX0_mem ha hb
  unfold symK
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hpI.1 a)
    (Real.rpow_pos_of_pos (by linarith [hpI.2]) b)) (betaR_pos ha hb)

theorem symEta_ne_zero {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ p) : symEta p x ≠ 0 := by
  rcases lt_or_gt_of_ne hxp with h | h
  · exact (symEta_neg hp hx h).ne
  · exact (symEta_pos hp hx h).ne'

/-- `W = R − (τ/K) I` has derivative `−E η′ D/r`. -/
theorem hasDerivAt_symW {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ symX0 a b) :
    HasDerivAt (fun y => symR a b y - symTau a b / symK a b * regIncBeta a b y)
      (-(symE (a + b) (symX0 a b) x *
        ((x - symX0 a b) / (x * (1 - x) * symEta (symX0 a b) x)) *
        symD (symX0 a b) x / Real.sqrt (2 * π * (a + b)))) x := by
  have hpI := symX0_mem ha hb
  have h := (hasDerivAt_symR ha hb hx hxp).sub
    (((hasDerivAt_incBeta ha hb hx).div_const (betaR a b)).const_mul (symTau a b / symK a b))
  refine h.congr_deriv ?_
  rw [beta_integrand_eq ha hb hx]
  have hK := (symK_pos ha hb).ne'
  have hη := symEta_ne_zero hpI hx hxp
  have hv : x - symX0 a b ≠ 0 := sub_ne_zero.2 hxp
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have := hx.1.ne'
  have hB := (betaR_pos ha hb).ne'
  have hsymK : symK a b * betaR a b = symX0 a b ^ a * (1 - symX0 a b) ^ b := by
    unfold symK; field_simp
  rw [← hsymK]
  generalize symTau a b = τ
  generalize symD (symX0 a b) x = D
  generalize Real.sqrt (2 * π * (a + b)) = r
  field_simp
  ring

/-- **The normalization bound**: `|τ| ≤ 2MK/(N√(2πN))`. -/
theorem symTau_bound {a b Mc M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hMc : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ symX0 a b → |symC0 (symX0 a b) x| ≤ Mc)
    (hMD : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ symX0 a b →
      |symD (symX0 a b) x| ≤ M * |symEta (symX0 a b) x|) :
    |symTau a b| ≤ 2 * (M / ((a + b) * Real.sqrt (2 * π * (a + b)))) * symK a b := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  set p := symX0 a b with hpdef
  set N := a + b with hNdef
  set r := Real.sqrt (2 * π * N) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  set c := M / (N * r) with hcdef
  have hK := symK_pos ha hb
  set τ := symTau a b
  set K := symK a b
  set W : ℝ → ℝ := fun y => symR a b y - τ / K * regIncBeta a b y with hWdef
  have hWd : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ p → HasDerivAt W
      (-(symE N p x * ((x - p) / (x * (1 - x) * symEta p x)) * symD p x / r)) x :=
    fun x hx hxp => hasDerivAt_symW ha hb hx hxp
  have hWc : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousAt W x := fun x hx =>
    (continuousAt_symR ha hb hx).sub (continuousAt_const.mul
      ((hasDerivAt_incBeta ha hb hx).div_const (betaR a b)).continuousAt)
  have hEc : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousAt (symE N p) x := fun x hx =>
    (hasDerivAt_symE N hpI hx).continuousAt
  -- `G_σ = σ W + c E`
  have hGd : ∀ σ : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ p → HasDerivAt (fun y => σ * W y + c * symE N p y)
      (-(symE N p x * ((x - p) / (x * (1 - x) * symEta p x)) / r) *
        (σ * symD p x + M * symEta p x)) x := by
    intro σ x hx hxp
    have h := ((hWd x hx hxp).const_mul σ).add ((hasDerivAt_symE N hpI hx).const_mul c)
    refine h.congr_deriv ?_
    rw [symPsiD_eq hx (symEta_ne_zero hpI hx hxp)]
    simp only [c]
    have := hr.ne'; have := hN.ne'
    field_simp
    ring
  have hGc : ∀ σ : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      ContinuousAt (fun y => σ * W y + c * symE N p y) x := fun σ x hx =>
    (continuousAt_const.mul (hWc x hx)).add (continuousAt_const.mul (hEc x hx))
  have hlim1 : ∀ σ : ℝ, Tendsto (fun y => σ * W y + c * symE N p y) (𝓝[<] 1)
      (𝓝 (σ * (0 - τ / K * 1) + c * 0)) := fun σ =>
    (((tendsto_symR_one ha hb hMc).sub ((tendsto_regIncBeta_one ha hb).const_mul _)).const_mul
      σ).add ((tendsto_symE_one hN hpI).const_mul c)
  have hlim0 : ∀ σ : ℝ, Tendsto (fun y => σ * W y + c * symE N p y) (𝓝[>] 0)
      (𝓝 (σ * (0 - τ / K * 0) + c * 0)) := fun σ =>
    (((tendsto_symR_zero ha hb hMc).sub ((tendsto_regIncBeta_zero ha hb).const_mul _)).const_mul
      σ).add ((tendsto_symE_zero hN hpI).const_mul c)
  have hGp : ∀ σ : ℝ, σ * W p + c * symE N p p = σ * W p + c := by
    intro σ; rw [symE_self N hpI, mul_one]
  have hIo : ∀ x ∈ Ico p 1, x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨lt_of_lt_of_le hpI.1 hx.1, hx.2⟩
  have hIc : ∀ x ∈ Ioc 0 p, x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hpI.2⟩
  have habs : ∀ σ : ℝ, σ ^ 2 = 1 → |σ| = 1 := fun σ hσ => by
    have := (sq_eq_sq_iff_abs_eq_abs σ 1).1 (by rw [hσ]; norm_num)
    rwa [abs_one] at this
  -- the right side
  have hright : ∀ σ : ℝ, σ ^ 2 = 1 → σ * (0 - τ / K * 1) + c * 0 ≤ σ * W p + c := by
    intro σ hσ
    have := le_of_deriv_nonpos_Ico (p := p) (F := fun y => σ * W y + c * symE N p y)
      (fun x hx => (hGc σ x (hIo x hx)).continuousWithinAt)
      (fun x hx => hGd σ x ⟨lt_trans hpI.1 hx.1, hx.2⟩ hx.1.ne')
      (fun x hx => by
        have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hpI.1 hx.1, hx.2⟩
        have hη := symEta_pos hpI hxI hx.1
        have hd := hMD x hxI hx.1.ne'
        rw [abs_of_pos hη] at hd
        have hσD : |σ * symD p x| ≤ M * symEta p x := by
          rw [abs_mul, habs σ hσ, one_mul]; exact hd
        have h0 : 0 ≤ σ * symD p x + M * symEta p x := by linarith [(abs_le.1 hσD).1]
        have hpos : 0 ≤ symE N p x * ((x - p) / (x * (1 - x) * symEta p x)) / r :=
          div_nonneg (mul_nonneg (symE_pos _ _ _).le (symEtaD_pos hpI hxI hx.1.ne').le) hr.le
        have := mul_nonneg hpos h0
        linarith)
      (hlim1 σ) p ⟨le_rfl, hpI.2⟩
    rwa [hGp] at this
  have hleft : ∀ σ : ℝ, σ ^ 2 = 1 → σ * (0 - τ / K * 0) + c * 0 ≤ σ * W p + c := by
    intro σ hσ
    have := le_of_deriv_nonneg_Ioc (p := p) (F := fun y => σ * W y + c * symE N p y)
      (fun x hx => (hGc σ x (hIc x hx)).continuousWithinAt)
      (fun x hx => hGd σ x ⟨hx.1, lt_trans hx.2 hpI.2⟩ hx.2.ne)
      (fun x hx => by
        have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hpI.2⟩
        have hη := symEta_neg hpI hxI hx.2
        have hd := hMD x hxI hx.2.ne
        rw [abs_of_neg hη] at hd
        have hσD : |σ * symD p x| ≤ -(M * symEta p x) := by
          rw [abs_mul, habs σ hσ, one_mul]; linarith
        have h0 : σ * symD p x + M * symEta p x ≤ 0 := by linarith [(abs_le.1 hσD).2]
        have hpos : 0 ≤ symE N p x * ((x - p) / (x * (1 - x) * symEta p x)) / r :=
          div_nonneg (mul_nonneg (symE_pos _ _ _).le (symEtaD_pos hpI hxI hx.2.ne).le) hr.le
        have := mul_nonpos_of_nonneg_of_nonpos hpos h0
        linarith)
      (hlim0 σ) p ⟨hpI.1, le_rfl⟩
    rwa [hGp] at this
  have h1 := hright 1 (by norm_num)
  have h2 := hright (-1) (by norm_num)
  have h3 := hleft 1 (by norm_num)
  have h4 := hleft (-1) (by norm_num)
  have hτK : |τ / K| ≤ 2 * c := abs_le.2 ⟨by linarith, by linarith⟩
  calc |τ| = |τ / K| * K := by rw [abs_div, abs_of_pos hK]; field_simp
    _ ≤ 2 * c * K := by gcongr

/-! ### The comparison functions -/

/-- `F = A ½erfc(κη√(N/2)) + B E − σR` and its derivative. -/
theorem hasDerivAt_symF {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ symX0 a b) (A B κ σ : ℝ) (hκ : κ ^ 2 = 1) :
    HasDerivAt (fun y => A * (BZ.erfc (κ * symEta (symX0 a b) y * Real.sqrt ((a + b) / 2)) / 2) +
        B * symE (a + b) (symX0 a b) y - σ * symR a b y)
      (symE (a + b) (symX0 a b) x * ((x - symX0 a b) / (x * (1 - x) * symEta (symX0 a b) x)) *
        (-κ * A * (a + b) / Real.sqrt (2 * π * (a + b)) -
          B * (a + b) * symEta (symX0 a b) x -
          σ * (symTau a b * (symEta (symX0 a b) x / (x - symX0 a b)) -
            symD (symX0 a b) x / Real.sqrt (2 * π * (a + b))))) x := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  set p := symX0 a b with hpdef
  set N := a + b with hNdef
  have hη := hasDerivAt_symEta hpI hx hxp
  have hη0 := symEta_ne_zero hpI hx hxp
  have hErf := (((hasDerivAt_BZ_erfc (κ * symEta p x * Real.sqrt (N / 2))).comp x
    ((hη.const_mul κ).mul_const (Real.sqrt (N / 2)))).div_const 2).const_mul A
  have hE := (hasDerivAt_symE N hpI hx).const_mul B
  have hR := (hasDerivAt_symR ha hb hx hxp).const_mul σ
  have h := (hErf.add hE).sub hR
  refine h.congr_deriv ?_
  have hexp : Real.exp (-(κ * symEta p x * Real.sqrt (N / 2)) ^ 2) = symE N p x := by
    rw [show (κ * symEta p x * Real.sqrt (N / 2)) ^ 2 = (symEta p x * Real.sqrt (N / 2)) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, hκ]; ring]
    exact exp_symEta_sq hN.le hpI hx
  have hc : Real.sqrt (N / 2) = N / Real.sqrt (2 * π * N) * Real.sqrt π := by
    have h1 := sqrt_half_div_sqrt_pi N hN.le
    have h2 := sqrt_two_pi_mul_mul_sqrt hN
    have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    have hr : 0 < Real.sqrt (2 * π * N) := Real.sqrt_pos.2 (by positivity)
    rw [div_eq_iff hpi.ne'] at h1
    have h3 : Real.sqrt (N / (2 * π)) = N / Real.sqrt (2 * π * N) := by
      rw [eq_div_iff hr.ne', mul_comm]; exact h2
    rw [h1, h3]
  rw [hexp, symPsiD_eq hx hη0, hc]
  simp only [← hpdef, ← hNdef]
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hr : 0 < Real.sqrt (2 * π * N) := Real.sqrt_pos.2 (by positivity)
  have hv : x - p ≠ 0 := sub_ne_zero.2 hxp
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have := hx.1.ne'
  generalize symTau a b = τ
  generalize symD p x = D
  field_simp
  ring

/-- `s f = 1 − ηc₀` with `f = η/(x − x₀)`. -/
theorem symF_eq {p x : ℝ} (hx : x ≠ p) (hη : symEta p x ≠ 0) :
    Real.sqrt (p * (1 - p)) * (symEta p x / (x - p)) = 1 - symEta p x * symC0 p x := by
  have hv : x - p ≠ 0 := sub_ne_zero.2 hx
  unfold symC0
  field_simp
  ring

/-- **The remainder estimate** for fixed `a, b`: `|R| ≤ (A/2 + B)E`. -/
theorem symR_bound {a b Mc M : ℝ} (ha : 0 < a) (hb : 0 < b) (hMc0 : 0 ≤ Mc) (hM0 : 0 ≤ M)
    (hMc : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ symX0 a b → |symC0 (symX0 a b) x| ≤ Mc)
    (hMD : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ symX0 a b →
      |symD (symX0 a b) x| ≤ M * |symEta (symX0 a b) x|) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |symR a b x| ≤
      (|symTau a b| * Real.sqrt (2 * π * (a + b)) /
          (Real.sqrt (symX0 a b * (1 - symX0 a b)) * (a + b)) / 2 +
        (|symTau a b| * Mc / Real.sqrt (symX0 a b * (1 - symX0 a b)) +
          M / Real.sqrt (2 * π * (a + b))) / (a + b)) * symE (a + b) (symX0 a b) x := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  set p := symX0 a b with hpdef
  set N := a + b with hNdef
  set r := Real.sqrt (2 * π * N) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  set s := Real.sqrt (p * (1 - p)) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hpI.1 (by linarith [hpI.2]))
  set τ := symTau a b
  set A := |τ| * r / (s * N)
  set B := (|τ| * Mc / s + M / r) / N
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hc : 0 < Real.sqrt (N / 2) := Real.sqrt_pos.2 (by positivity)
  -- the key inequality on the bracket
  have hbr : ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ p →
      |τ * (symEta p y / (y - p)) - symD p y / r| ≤ A * N / r + B * N * |symEta p y| := by
    intro y hy hyp
    have hη0 := symEta_ne_zero hpI hy hyp
    have hf : 0 < symEta p y / (y - p) := (dlmf_8_18_10 hpI hy).2 hyp
    have hfs := symF_eq hyp hη0
    have hc0 := hMc y hy hyp
    have hf' : symEta p y / (y - p) ≤ (1 + Mc * |symEta p y|) / s := by
      rw [← hsdef] at hfs
      rw [le_div_iff₀ hs, mul_comm, hfs]
      have := abs_mul (symEta p y) (symC0 p y)
      have h2 : |symEta p y| * |symC0 p y| ≤ |symEta p y| * Mc :=
        mul_le_mul_of_nonneg_left hc0 (abs_nonneg _)
      have h3 := neg_abs_le (symEta p y * symC0 p y)
      nlinarith
    have hD := hMD y hy hyp
    have e1 : A * N / r = |τ| / s := by
      simp only [A]; field_simp
    have e2 : B * N = |τ| * Mc / s + M / r := by
      simp only [B]; field_simp
    rw [e1, e2]
    calc |τ * (symEta p y / (y - p)) - symD p y / r|
        ≤ |τ| * (symEta p y / (y - p)) + |symD p y| / r := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos hf, abs_div, abs_of_pos hr]
      _ ≤ |τ| * ((1 + Mc * |symEta p y|) / s) + M * |symEta p y| / r := by gcongr
      _ = |τ| / s + (|τ| * Mc / s + M / r) * |symEta p y| := by ring
  have hIo : ∀ y ∈ Ico p 1, y ∈ Ioo (0 : ℝ) 1 := fun y hy => ⟨lt_of_lt_of_le hpI.1 hy.1, hy.2⟩
  have hIc : ∀ y ∈ Ioc 0 p, y ∈ Ioo (0 : ℝ) 1 := fun y hy => ⟨hy.1, lt_of_le_of_lt hy.2 hpI.2⟩
  have hFc : ∀ κ σ : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun y => A * (BZ.erfc
      (κ * symEta p y * Real.sqrt (N / 2)) / 2) + B * symE N p y - σ * symR a b y) y := by
    intro κ σ y hy
    have hEr : ContinuousAt (fun y => BZ.erfc (κ * symEta p y * Real.sqrt (N / 2))) y :=
      ContinuousAt.comp (g := BZ.erfc) (hasDerivAt_BZ_erfc _).continuousAt
        ((continuousAt_const.mul (continuousAt_symEta hpI hy)).mul_const _)
    exact ((continuousAt_const.mul (hEr.div_const 2)).add
      (continuousAt_const.mul (hasDerivAt_symE N hpI hy).continuousAt)).sub
      (continuousAt_const.mul (continuousAt_symR ha hb hy))
  have habs : ∀ σ : ℝ, σ ^ 2 = 1 → |σ| = 1 := fun σ hσ => by
    have := (sq_eq_sq_iff_abs_eq_abs σ 1).1 (by rw [hσ]; norm_num)
    rwa [abs_one] at this
  rcases le_total p x with hpx | hxp
  · -- right side, `κ = 1`
    have key : ∀ σ : ℝ, σ ^ 2 = 1 →
        0 ≤ A * (BZ.erfc (1 * symEta p x * Real.sqrt (N / 2)) / 2) + B * symE N p x -
          σ * symR a b x := by
      intro σ hσ
      have hlim : Tendsto (fun y => A * (BZ.erfc (1 * symEta p y * Real.sqrt (N / 2)) / 2) +
          B * symE N p y - σ * symR a b y) (𝓝[<] 1) (𝓝 (A * (0 / 2) + B * 0 - σ * 0)) := by
        have h1 : Tendsto (fun y => BZ.erfc (1 * symEta p y * Real.sqrt (N / 2))) (𝓝[<] 1)
            (𝓝 0) := by
          simp only [one_mul]
          exact dlmf_7_3_F1_top.comp ((tendsto_symEta_one hpI).atTop_mul_const hc)
        exact (((h1.div_const 2).const_mul A).add ((tendsto_symE_one hN hpI).const_mul B)).sub
          ((tendsto_symR_one ha hb hMc).const_mul σ)
      have := le_of_deriv_nonpos_Ico (p := p) (L := A * (0 / 2) + B * 0 - σ * 0)
        (fun y hy => (hFc 1 σ y (hIo y hy)).continuousWithinAt)
        (fun y hy => hasDerivAt_symF ha hb ⟨lt_trans hpI.1 hy.1, hy.2⟩ hy.1.ne' A B 1 σ
          (by norm_num))
        (fun y hy => by
          have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hpI.1 hy.1, hy.2⟩
          have hη := symEta_pos hpI hyI hy.1
          have hb' := hbr y hyI hy.1.ne'
          rw [abs_of_pos hη] at hb'
          have hσ' : |σ * (τ * (symEta p y / (y - p)) - symD p y / r)| ≤
              A * N / r + B * N * symEta p y := by
            rw [abs_mul, habs σ hσ, one_mul]; exact hb'
          have h0 : 0 ≤ A * N / r + B * N * symEta p y +
              σ * (τ * (symEta p y / (y - p)) - symD p y / r) := by
            linarith [(abs_le.1 hσ').1]
          have hpos : 0 ≤ symE N p y * ((y - p) / (y * (1 - y) * symEta p y)) :=
            mul_nonneg (symE_pos _ _ _).le (symEtaD_pos hpI hyI hy.1.ne').le
          have := mul_nonneg hpos h0
          have e : -1 * A * N / r - B * N * symEta p y -
              σ * (τ * (symEta p y / (y - p)) - symD p y / r) =
              -(A * N / r + B * N * symEta p y +
                σ * (τ * (symEta p y / (y - p)) - symD p y / r)) := by ring
          rw [e]; nlinarith)
        hlim x ⟨hpx, hx.2⟩
      simpa using this
    have hη0 : 0 ≤ symEta p x := by
      rcases eq_or_lt_of_le hpx with h | h
      · rw [← h]; simp [symEta, symPsi_self hpI]
      · exact (symEta_pos hpI hx h).le
    have hk1 := key 1 (by norm_num)
    have hk2 := key (-1) (by norm_num)
    have herfc : BZ.erfc (1 * symEta p x * Real.sqrt (N / 2)) ≤ symE N p x := by
      rw [one_mul, ← exp_symEta_sq hN.le hpI hx]
      exact BZerfc_le_exp (mul_nonneg hη0 hc.le)
    rw [abs_le]; constructor <;> nlinarith
  · -- left side, `κ = −1`
    have key : ∀ σ : ℝ, σ ^ 2 = 1 →
        0 ≤ A * (BZ.erfc (-1 * symEta p x * Real.sqrt (N / 2)) / 2) + B * symE N p x -
          σ * symR a b x := by
      intro σ hσ
      have hlim : Tendsto (fun y => A * (BZ.erfc (-1 * symEta p y * Real.sqrt (N / 2)) / 2) +
          B * symE N p y - σ * symR a b y) (𝓝[>] 0) (𝓝 (A * (0 / 2) + B * 0 - σ * 0)) := by
        have h1 : Tendsto (fun y => BZ.erfc (-1 * symEta p y * Real.sqrt (N / 2))) (𝓝[>] 0)
            (𝓝 0) := by
          simp only [neg_mul, one_mul]
          exact dlmf_7_3_F1_top.comp (tendsto_neg_atBot_atTop.comp
            ((tendsto_symEta_zero hpI).atBot_mul_const hc))
        exact (((h1.div_const 2).const_mul A).add ((tendsto_symE_zero hN hpI).const_mul B)).sub
          ((tendsto_symR_zero ha hb hMc).const_mul σ)
      have := le_of_deriv_nonneg_Ioc (p := p) (L := A * (0 / 2) + B * 0 - σ * 0)
        (fun y hy => (hFc (-1) σ y (hIc y hy)).continuousWithinAt)
        (fun y hy => hasDerivAt_symF ha hb ⟨hy.1, lt_trans hy.2 hpI.2⟩ hy.2.ne A B (-1) σ
          (by norm_num))
        (fun y hy => by
          have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_trans hy.2 hpI.2⟩
          have hη := symEta_neg hpI hyI hy.2
          have hb' := hbr y hyI hy.2.ne
          rw [abs_of_neg hη] at hb'
          have hσ' : |σ * (τ * (symEta p y / (y - p)) - symD p y / r)| ≤
              A * N / r + B * N * -symEta p y := by
            rw [abs_mul, habs σ hσ, one_mul]; exact hb'
          have h0 : 0 ≤ A * N / r - B * N * symEta p y -
              σ * (τ * (symEta p y / (y - p)) - symD p y / r) := by
            linarith [(abs_le.1 hσ').2]
          have hpos : 0 ≤ symE N p y * ((y - p) / (y * (1 - y) * symEta p y)) :=
            mul_nonneg (symE_pos _ _ _).le (symEtaD_pos hpI hyI hy.2.ne).le
          have := mul_nonneg hpos h0
          have e : -(-1) * A * N / r - B * N * symEta p y -
              σ * (τ * (symEta p y / (y - p)) - symD p y / r) =
              A * N / r - B * N * symEta p y -
                σ * (τ * (symEta p y / (y - p)) - symD p y / r) := by ring
          rw [e]; exact this)
        hlim x ⟨hx.1, hxp⟩
      simpa using this
    have hη0 : symEta p x ≤ 0 := by
      rcases eq_or_lt_of_le hxp with h | h
      · rw [h]; simp [symEta, symPsi_self hpI]
      · exact (symEta_neg hpI hx h).le
    have hk1 := key 1 (by norm_num)
    have hk2 := key (-1) (by norm_num)
    have herfc : BZ.erfc (-1 * symEta p x * Real.sqrt (N / 2)) ≤ symE N p x := by
      rw [← exp_symEta_sq hN.le hpI hx,
        show -1 * symEta p x * Real.sqrt (N / 2) = -(symEta p x * Real.sqrt (N / 2)) by ring]
      have := BZerfc_le_exp (x := -(symEta p x * Real.sqrt (N / 2)))
        (by have := hc.le; nlinarith)
      rwa [neg_sq] at this
    rw [abs_le]; constructor <;> nlinarith

/-! ### DLMF 8.18.9 -/

theorem symS_bounds {δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hp : p ∈ Icc δ (1 - δ)) :
    δ / 2 ≤ p * (1 - p) ∧ p * (1 - p) ≤ 1 / 4 := by
  constructor
  · nlinarith [hp.1, hp.2]
  · nlinarith [sq_nonneg (p - 1 / 2)]

/-- From `|τ| ≤ 2(M/(Nr))K`, `K = τ + sN/r + βs/r`: `|τ| ≤ M(1 + B)/N`. -/
theorem symTau_le_arith {τ K s N r M β Bβ : ℝ} (hKeq : K = τ + s * N / r + β * s / r)
    (hτ : |τ| ≤ 2 * (M / (N * r)) * K) (hN1 : 1 ≤ N) (hr0 : 0 < r) (hr2 : r ^ 2 = 2 * π * N)
    (hNr : 4 * M ≤ N * r) (hs : 0 < s) (hs2 : s ≤ 1 / 2) (hβ : |β| ≤ Bβ) (hM0 : 0 ≤ M) :
    |τ| ≤ M * (1 + Bβ) / N := by
  have hN : 0 < N := by linarith
  have hq : 2 * (M / (N * r)) ≤ 1 / 2 := by
    rw [show 2 * (M / (N * r)) = 2 * M / (N * r) by ring, div_le_iff₀ (by positivity)]
    linarith
  have hK0 : K ≤ |τ| + (s * N / r + |β| * s / r) := by
    rw [hKeq]
    have : β * s / r ≤ |β| * s / r := by gcongr; exact le_abs_self _
    linarith [le_abs_self τ]
  have hq0 : 0 ≤ 2 * (M / (N * r)) := by positivity
  have h1 : |τ| ≤ 2 * (M / (N * r)) * (|τ| + (s * N / r + |β| * s / r)) :=
    hτ.trans (mul_le_mul_of_nonneg_left hK0 hq0)
  have h2 : |τ| ≤ 2 * (2 * (M / (N * r))) * (s * N / r + |β| * s / r) := by
    generalize 2 * (M / (N * r)) = q at h1 hq hq0 ⊢
    generalize s * N / r + |β| * s / r = X at h1 ⊢
    have hqτ : q * |τ| ≤ 1 / 2 * |τ| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    have : |τ| ≤ q * |τ| + q * X := by rw [← mul_add]; exact h1
    linarith
  have h3 : 2 * (2 * (M / (N * r))) * (s * N / r + |β| * s / r) =
      4 * M * s / (2 * π) / N + 4 * M * s * |β| / (2 * π) / N ^ 2 := by
    field_simp
    rw [hr2]; ring
  rw [h3] at h2
  have hpi : (1 : ℝ) ≤ 2 * π / 2 := by nlinarith [Real.pi_gt_three]
  have hB0 : 0 ≤ Bβ := (abs_nonneg _).trans hβ
  have e1 : 4 * M * s / (2 * π) / N ≤ M / N := by
    gcongr
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e2 : 4 * M * s * |β| / (2 * π) / N ^ 2 ≤ M * Bβ / N := by
    have h4 : 4 * M * s * |β| / (2 * π) ≤ M * Bβ := by
      rw [div_le_iff₀ (by positivity)]
      have : M * s * |β| ≤ M * (1 / 2) * Bβ := by gcongr
      have hMB : 0 ≤ M * Bβ := mul_nonneg hM0 hB0
      nlinarith [Real.pi_gt_three]
    calc 4 * M * s * |β| / (2 * π) / N ^ 2 ≤ M * Bβ / N ^ 2 := by gcongr
      _ ≤ M * Bβ / N := by
        gcongr
        nlinarith
  rw [mul_add, mul_one, add_div]
  linarith

/-- The final arithmetic: `A/2 + B ≤ C/t³` with `N = t²`, `r = √(2π) t`. -/
theorem symFinal_arith {τ r s N M Cτ s0 t : ℝ} (hτ : |τ| ≤ Cτ / N) (ht1 : 1 ≤ t)
    (ht2 : t ^ 2 = N) (hr : r = Real.sqrt (2 * π) * t) (hs0p : 0 < s0) (hss0 : s0 ≤ s)
    (hCτ0 : 0 ≤ Cτ) (hM0 : 0 ≤ M) :
    |τ| * r / (s * N) / 2 + (|τ| * M / s + M / r) / N ≤
      (Cτ * Real.sqrt (2 * π) / (2 * s0) + Cτ * M / s0 + M) / t ^ 3 := by
  have hpi1 : 1 ≤ Real.sqrt (2 * π) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have hs : 0 < s := lt_of_lt_of_le hs0p hss0
  have ht0 : 0 < t := by linarith
  have hτ' : |τ| ≤ Cτ / t ^ 2 := by rw [ht2]; exact hτ
  subst hr ht2
  have e1 : |τ| * (Real.sqrt (2 * π) * t) / (s * t ^ 2) / 2 ≤
      Cτ * Real.sqrt (2 * π) / (2 * s0) / t ^ 3 := by
    calc |τ| * (Real.sqrt (2 * π) * t) / (s * t ^ 2) / 2
        ≤ Cτ / t ^ 2 * (Real.sqrt (2 * π) * t) / (s0 * t ^ 2) / 2 := by gcongr
      _ = Cτ * Real.sqrt (2 * π) / (2 * s0) / t ^ 3 := by field_simp
  have e2 : |τ| * M / s / t ^ 2 ≤ Cτ * M / s0 / t ^ 3 := by
    calc |τ| * M / s / t ^ 2 ≤ Cτ / t ^ 2 * M / s0 / t ^ 2 := by gcongr
      _ = Cτ * M / s0 / t ^ 4 := by field_simp
      _ ≤ Cτ * M / s0 / t ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ ht1 (by norm_num))
  have e3 : M / (Real.sqrt (2 * π) * t) / t ^ 2 ≤ M / t ^ 3 := by
    calc M / (Real.sqrt (2 * π) * t) / t ^ 2 ≤ M / (1 * t) / t ^ 2 := by gcongr
      _ = M / t ^ 3 := by field_simp
  calc |τ| * (Real.sqrt (2 * π) * t) / (s * t ^ 2) / 2 +
        (|τ| * M / s + M / (Real.sqrt (2 * π) * t)) / t ^ 2
      = |τ| * (Real.sqrt (2 * π) * t) / (s * t ^ 2) / 2 + |τ| * M / s / t ^ 2 +
          M / (Real.sqrt (2 * π) * t) / t ^ 2 := by ring
    _ ≤ Cτ * Real.sqrt (2 * π) / (2 * s0) / t ^ 3 + Cτ * M / s0 / t ^ 3 + M / t ^ 3 := by
        linarith
    _ = _ := by ring

/-- **DLMF 8.18.9** (`k = 0`): as `a + b → ∞`, uniformly for `x ∈ (0, 1)` and
`x₀ = a/(a + b) ∈ [δ, 1 − δ]`,
`I_x(a, b) = ½erfc(−η√((a + b)/2)) + (2π(a + b))^{−1/2}(x/x₀)^a((1 − x)/(1 − x₀))^b c₀(η)
  + O((x/x₀)^a((1 − x)/(1 − x₀))^b (a + b)^{−3/2})`,
with `η` from 8.18.10 and `c₀` from 8.18.11 (its limiting value 8.18.12 at `x = x₀`). -/
theorem dlmf_8_18_9 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C N₀ : ℝ, 0 < N₀ ∧ ∀ a b : ℝ, 0 < a → 0 < b → N₀ ≤ a + b →
      symX0 a b ∈ Icc δ (1 - δ) → ∀ x ∈ Ioo (0 : ℝ) 1,
      |regIncBeta a b x - (BZ.erfc (-(symEta (symX0 a b) x * Real.sqrt ((a + b) / 2))) / 2 +
          (x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b /
            Real.sqrt (2 * π * (a + b)) * symC0f (symX0 a b) x)| ≤
        C * ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
          (a + b) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := symC0_bound hδ hδ1
  set Bβ := 1 / 12 + 1 / (6 * δ) with hBβ
  set Cτ := M * (1 + Bβ) with hCτ
  set s0 := Real.sqrt (δ / 2) with hs0
  have hs0p : 0 < s0 := Real.sqrt_pos.2 (by positivity)
  refine ⟨Cτ * Real.sqrt (2 * π) / (2 * s0) + Cτ * M / s0 + M, max 1 (4 * M), by positivity, ?_⟩
  intro a b ha hb hN0 hp x hx
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  have hN1 : 1 ≤ a + b := le_trans (le_max_left _ _) hN0
  have hN4 : 4 * M ≤ a + b := le_trans (le_max_right _ _) hN0
  have hMc : ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ symX0 a b → |symC0 (symX0 a b) y| ≤ M :=
    fun y hy hyp => (hM _ hp y hy hyp).1
  have hMD : ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ symX0 a b →
      |symD (symX0 a b) y| ≤ M * |symEta (symX0 a b) y| :=
    fun y hy hyp => (hM _ hp y hy hyp).2
  have hRb := symR_bound ha hb hM0 hM0 hMc hMD x hx
  have hτ := symTau_bound ha hb hMc hMD
  have hEr := symE_eq_rpow ha hb hx
  have hgoal : regIncBeta a b x - (BZ.erfc (-(symEta (symX0 a b) x *
      Real.sqrt ((a + b) / 2))) / 2 + (x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b /
      Real.sqrt (2 * π * (a + b)) * symC0f (symX0 a b) x) = symR a b x := by
    rw [symR, ← hEr]; ring
  rw [hgoal, ← hEr]
  have hKeq : symK a b = symTau a b +
      Real.sqrt (symX0 a b * (1 - symX0 a b)) * (a + b) / Real.sqrt (2 * π * (a + b)) +
      symBeta (symX0 a b) * Real.sqrt (symX0 a b * (1 - symX0 a b)) /
        Real.sqrt (2 * π * (a + b)) := by
    rw [symTau]; ring
  set p := symX0 a b with hpdef
  set N := a + b with hNdef
  set r := Real.sqrt (2 * π * N) with hrdef
  set s := Real.sqrt (p * (1 - p)) with hsdef
  set t := Real.sqrt N with htdef
  have ht1 : 1 ≤ t := by rw [htdef, Real.one_le_sqrt]; exact hN1
  have ht2 : t ^ 2 = N := Real.sq_sqrt hN.le
  have hr : r = Real.sqrt (2 * π) * t := by
    rw [hrdef, htdef, Real.sqrt_mul (by positivity)]
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 2 * π * N := Real.sq_sqrt (by positivity)
  obtain ⟨hS, hS4⟩ := symS_bounds hδ hδ1 hp
  have hss0 : s0 ≤ s := Real.sqrt_le_sqrt hS
  have hs : 0 < s := lt_of_lt_of_le hs0p hss0
  have hs2 : s ≤ 1 / 2 := by
    rw [hsdef, Real.sqrt_le_left (by norm_num)]; linarith
  have hβ : |symBeta p| ≤ Bβ := by
    have hS0 : 0 < p * (1 - p) := mul_pos hpI.1 (by linarith [hpI.2])
    have h1 : 1 / (12 * (p * (1 - p))) ≤ 1 / (6 * δ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc |symBeta p| ≤ |1 / 12| + |1 / (12 * (p * (1 - p)))| := abs_sub _ _
      _ = 1 / 12 + 1 / (12 * (p * (1 - p))) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12), abs_of_pos (by positivity)]
      _ ≤ Bβ := by rw [hBβ]; linarith
  have hNr : 4 * M ≤ N * r := by
    have h1 : 1 ≤ r := by
      rw [hr]
      have : 1 ≤ Real.sqrt (2 * π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
      exact one_le_mul_of_one_le_of_one_le this ht1
    calc 4 * M ≤ N := hN4
      _ = N * 1 := (mul_one N).symm
      _ ≤ N * r := mul_le_mul_of_nonneg_left h1 hN.le
  have hτC := symTau_le_arith hKeq hτ hN1 hr0 hr2 hNr hs hs2 hβ hM0
  have hfin := symFinal_arith hτC ht1 ht2 hr hs0p hss0 (by positivity) hM0
  have hNpow : N ^ (-(3 / 2 : ℝ)) = 1 / t ^ 3 := by
    rw [Real.rpow_neg hN.le, htdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hN.le]
    norm_num
  rw [hNpow]
  have hE0 := symE_pos N p x
  calc |symR a b x| ≤ _ := hRb
    _ ≤ (Cτ * Real.sqrt (2 * π) / (2 * s0) + Cτ * M / s0 + M) / t ^ 3 * symE N p x := by
        gcongr
    _ = _ := by ring

end Azurite.DLMF
