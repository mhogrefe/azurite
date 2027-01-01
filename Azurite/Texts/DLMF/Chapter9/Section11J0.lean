/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Kappa
public import Azurite.Texts.DLMF.Chapter9.Section5Real
public import Azurite.Texts.DLMF.Chapter10.Section9Sommerfeld
public import Azurite.Texts.DLMF.Chapter10.Section18Identities

@[expose] public section

/-!
# DLMF 9.11.3: `Ai²(x) = (1/(4π√3))∫₀^∞ J₀(t³/12 + xt)t dt`, `x ≥ 0`

The integral converges conditionally (the integrand is of order `t^{−1/2}`), so it is `lim_{R→∞}∫₀^R`. By 10.9.9,
`J₀(a) = (2/π)∫₀^∞ sin(a cosh u) du`, with `|∫₀^U sin(a cosh u) du| ≤ 3a^{−1/2}` for all `U` (`abs_sinCosh_le`), so
`∫₀^R tJ₀(g(t)) dt = (2/π)∫₀^∞ P_R(u) du`, `P_R(u) = ∫₀^R t sin(g(t)cosh u) dt`, `g(t) = t³/12 + xt`. As `R → ∞`,
`P_R(u) → −4πAi′(κx)/κ`, `κ³ = 4cosh²u` (`tendsto_oscP`, from 9.5.1 differentiated in `x`), with error at most
`8/(R cosh u)` (`abs_oscP_tail`). So the limit is `8∫₀^∞ −Ai′(κx)/κ du = 4π√3·Ai²(x)` (`airyKapG_eq`).

All tail estimates are one integration by parts (`abs_integral_osc_le`).
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `|∫_a^b vψ′ sin ψ| ≤ 2v(a)` for `v ≥ 0` decreasing. -/
theorem abs_integral_osc_le {a b : ℝ} (hab : a ≤ b) {v v' ψ ψ' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t) (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (cv : ContinuousOn v' (Icc a b)) (cψ : ContinuousOn ψ' (Icc a b)) (h0 : ∀ t ∈ Icc a b, 0 ≤ v t)
    (h1 : ∀ t ∈ Icc a b, v' t ≤ 0) : |∫ t in a..b, v t * (ψ' t * Real.sin (ψ t))| ≤ 2 * v a := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have cψ0 : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have iv : IntervalIntegrable v' volume a b := (hu ▸ cv).intervalIntegrable
  have is : IntervalIntegrable (fun t => ψ' t * Real.sin (ψ t)) volume a b :=
    (hu ▸ (cψ.mul (Real.continuous_sin.comp_continuousOn cψ0))).intervalIntegrable
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := v) (v := fun t => -Real.cos (ψ t)) (u' := v')
    (v' := fun t => ψ' t * Real.sin (ψ t)) (fun t ht => hv t (hu ▸ ht)) (fun t ht => by
      refine ((hψ t (hu ▸ ht)).cos.neg).congr_deriv ?_; ring) iv is
  have hd : ∫ t in a..b, v' t = v b - v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hv t (hu ▸ ht)) iv
  have hb : |∫ t in a..b, v' t * -Real.cos (ψ t)| ≤ v a - v b := by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le (g := fun t => -v' t)
      (f := fun t => v' t * -Real.cos (ψ t)) hab (Eventually.of_forall fun t ht => by
        have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
        rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (h1 t ht')]
        exact mul_le_of_le_one_right (by linarith [h1 t ht']) (Real.abs_cos_le_one _)) iv.neg
    rw [intervalIntegral.integral_neg, hd, Real.norm_eq_abs] at h2
    linarith
  have va := h0 a ma
  have vb := h0 b mb
  have c1 := abs_le.1 (Real.abs_cos_le_one (ψ a))
  have c2 := abs_le.1 (Real.abs_cos_le_one (ψ b))
  have hb' := abs_le.1 hb
  rw [h, abs_le]
  constructor <;> nlinarith

/-! ### `∫ sin(a cosh u) du` -/

theorem abs_sinCosh_tail {a : ℝ} (ha : 0 < a) {U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) :
    |∫ u in U..V, Real.sin (a * Real.cosh u)| ≤ 2 / (a * Real.sinh U) := by
  have hs : ∀ t ∈ Icc U V, 0 < Real.sinh t := fun t ht => Real.sinh_pos_iff.2 (hU.trans_le ht.1)
  have h := abs_integral_osc_le hUV (v := fun t => (a * Real.sinh t)⁻¹)
    (v' := fun t => -(a * Real.cosh t) / (a * Real.sinh t) ^ 2) (ψ := fun t => a * Real.cosh t)
    (ψ' := fun t => a * Real.sinh t)
    (fun t ht => ((Real.hasDerivAt_sinh t).const_mul a).inv (mul_pos ha (hs t ht)).ne')
    (fun t _ => (Real.hasDerivAt_cosh t).const_mul a)
    (by have := Real.continuous_sinh; have := Real.continuous_cosh
        exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (pow_pos (mul_pos ha (hs t ht)) 2).ne')
    (by have := Real.continuous_sinh; fun_prop) (fun t ht => (inv_pos.2 (mul_pos ha (hs t ht))).le)
    (fun t ht => div_nonpos_of_nonpos_of_nonneg (by have := mul_pos ha (Real.cosh_pos t); linarith) (sq_nonneg _))
  rw [show 2 / (a * Real.sinh U) = 2 * (a * Real.sinh U)⁻¹ by rw [div_eq_mul_inv]]
  refine le_of_eq_of_le ?_ h
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hUV] at ht
  have := mul_pos ha (hs t ht)
  rw [← mul_assoc, inv_mul_cancel₀ this.ne', one_mul]

theorem abs_integral_sin_le (f : ℝ → ℝ) {U : ℝ} (hU : 0 ≤ U) : |∫ u in (0 : ℝ)..U, Real.sin (f u)| ≤ U := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := U) (C := 1)
    (f := fun u => Real.sin (f u)) fun u _ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  rwa [one_mul, sub_zero, abs_of_nonneg hU, Real.norm_eq_abs] at this

/-- `|∫₀^U sin(a cosh u) du| ≤ 3/√a`, uniformly in `U`. -/
theorem abs_sinCosh_le {a : ℝ} (ha : 0 < a) {U : ℝ} (hU : 0 ≤ U) :
    |∫ u in (0 : ℝ)..U, Real.sin (a * Real.cosh u)| ≤ 3 / √a := by
  have hs := Real.sqrt_pos.2 ha
  have hs2 := Real.sq_sqrt ha.le
  set V := 1 / √a with hV
  have hV0 : 0 < V := by positivity
  have e : 3 / √a = V + 2 * V := by rw [hV]; ring
  rcases le_or_gt U V with h | h
  · exact (abs_integral_sin_le _ hU).trans (by rw [e]; linarith)
  · have hc : Continuous fun u => Real.sin (a * Real.cosh u) := by
      have := Real.continuous_cosh; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 V) (hc.intervalIntegrable V U)]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_integral_sin_le (fun u => a * Real.cosh u) hV0.le
    have h2 := abs_sinCosh_tail ha hV0 h.le
    have h3 : V ≤ Real.sinh V := Real.self_le_sinh_iff.2 hV0.le
    have h4 : 2 / (a * Real.sinh V) ≤ 2 * V := by
      calc 2 / (a * Real.sinh V) ≤ 2 / (a * V) := by gcongr
        _ = 2 * V := by rw [hV]; field_simp; linarith
    rw [e]; linarith

/-! ### `∫ t sin(…) dt` -/

/-- `P(R) = ∫₀^R t sin((t³/12 + xt)c) dt`. -/
noncomputable def oscP (x c R : ℝ) : ℝ := ∫ t in (0 : ℝ)..R, t * Real.sin ((t ^ 3 / 12 + x * t) * c)

theorem abs_osc_cubic_tail {p y c : ℝ} (hp : 0 < p) (hc : 0 < c) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hy : y ≤ 3 * p * a ^ 2) (hy' : 0 < 3 * p * a ^ 2 + y) :
    |∫ t in a..b, t * Real.sin ((p * t ^ 3 + y * t) * c)| ≤ 2 * (a / ((3 * p * a ^ 2 + y) * c)) := by
  have hm : ∀ t ∈ Icc a b, a ^ 2 ≤ t ^ 2 := fun t ht => pow_le_pow_left₀ ha.le ht.1 2
  have hq : ∀ t ∈ Icc a b, 0 < (3 * p * t ^ 2 + y) * c := fun t ht => by
    have := mul_le_mul_of_nonneg_left (hm t ht) (by positivity : 0 ≤ 3 * p)
    exact mul_pos (by linarith) hc
  have h := abs_integral_osc_le hab (v := fun t => t / ((3 * p * t ^ 2 + y) * c))
    (v' := fun t => (y - 3 * p * t ^ 2) * c / ((3 * p * t ^ 2 + y) * c) ^ 2)
    (ψ := fun t => (p * t ^ 3 + y * t) * c) (ψ' := fun t => (3 * p * t ^ 2 + y) * c)
    (fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => (3 * p * t ^ 2 + y) * c) (3 * p * (2 * t) * c) t := by
        simpa using ((((hasDerivAt_pow 2 t).const_mul (3 * p)).add_const y).mul_const c)
      refine ((hasDerivAt_id' t).div h1 (hq t ht).ne').congr_deriv ?_
      congr 1; ring)
    (fun t _ => by
      have h1 := (((hasDerivAt_pow 3 t).const_mul p).add ((hasDerivAt_id' t).const_mul y)).mul_const c
      refine h1.congr_deriv ?_
      rw [show (3 - 1 : ℕ) = 2 by norm_num]; push_cast; ring)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (pow_pos (hq t ht) 2).ne') (by fun_prop)
    (fun t ht => div_nonneg (ha.le.trans ht.1) (hq t ht).le)
    (fun t ht => div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by
      have := mul_le_mul_of_nonneg_left (hm t ht) (by positivity : 0 ≤ 3 * p)
      linarith) hc.le) (sq_nonneg _))
  refine le_of_eq_of_le ?_ h
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  have := (hq t ht).ne'
  rw [← mul_assoc, div_mul_cancel₀ _ this]

/-- **`Ai′(y) = −(1/π)∫₀^∞ t sin(t³/3 + yt) dt`** (conditionally convergent), `y ≥ 0`. -/
theorem tendsto_integral_mul_sin_airyAiD {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, t * Real.sin (t ^ 3 / 3 + y * t)) atTop (𝓝 (-(π * Airy.AiD y))) := by
  set F : ℝ → ℝ → ℝ := fun T z => ∫ t in (0 : ℝ)..T, t * Real.sin (t ^ 3 / 3 + z * t) with hF
  set s : Set ℝ := Ioo (-1) (y + 1) with hs
  have hcont : ∀ z : ℝ, Continuous fun t : ℝ => t * Real.sin (t ^ 3 / 3 + z * t) := fun z => by fun_prop
  set T₀ := y + 2 with hT₀
  have htail : ∀ z ∈ s, ∀ T, T₀ ≤ T → ∀ T', T ≤ T' → |F T' z - F T z| ≤ 4 / T := fun z hz T hT T' hTT' => by
    have hT2 : 2 ≤ T := by linarith
    have hTz : z ≤ 3 * (1 / 3) * T ^ 2 := by nlinarith [hz.2]
    have hTz' : 0 < 3 * (1 / 3) * T ^ 2 + z := by nlinarith [hz.1]
    have h := abs_osc_cubic_tail (p := 1 / 3) (y := z) (c := 1) (by norm_num) one_pos (by linarith) hTT' hTz hTz'
    have e : F T' z - F T z = ∫ t in T..T', t * Real.sin ((1 / 3 * t ^ 3 + z * t) * 1) := by
      simp only [hF]
      rw [intervalIntegral.integral_interval_sub_left ((hcont z).intervalIntegrable _ _)
        ((hcont z).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring_nf
    rw [e]
    refine h.trans ?_
    rw [mul_one, ← mul_div_assoc, div_le_div_iff₀ hTz' (by linarith)]
    nlinarith [hz.1]
  have hlim : ∀ z ∈ s, ∃ L, Tendsto (fun T => F T z) atTop (𝓝 L) := fun z hz => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    refine ⟨max T₀ (4 / ε + 1), fun n hn => ?_⟩
    have h1 : T₀ ≤ max T₀ (4 / ε + 1) := le_max_left _ _
    have h2 : 4 / ε < max T₀ (4 / ε + 1) := (lt_add_one _).trans_le (le_max_right _ _)
    have h3 : 0 < max T₀ (4 / ε + 1) := lt_of_lt_of_le (by linarith) h1
    rw [Real.dist_eq]
    refine (htail z hz _ h1 n hn).trans_lt ?_
    rw [div_lt_iff₀ hε] at h2
    rw [div_lt_iff₀ h3]; linarith
  choose! L hL using hlim
  have hunif : TendstoUniformlyOn F L atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (4 / ε)] with T h1 h2 z hz
    have h3 : 0 < T := by linarith
    have h4 : |L z - F T z| ≤ 4 / T := by
      refine le_of_tendsto (((hL z hz).sub_const (F T z)).abs) ?_
      filter_upwards [eventually_ge_atTop T] with T' hT' using htail z hz T h1 T' hT'
    rw [Real.dist_eq]
    refine h4.trans_lt ?_
    rw [div_lt_iff₀ hε] at h2
    rw [div_lt_iff₀ h3]; linarith
  have hder : ∀ᶠ T in atTop, ∀ z ∈ s, HasDerivAt (fun z => 1 / π * ∫ t in (0 : ℝ)..T, Real.cos (t ^ 3 / 3 + z * t))
      (-(1 / π) * F T z) z := by
    refine Eventually.of_forall fun T z _ => ?_
    have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := T)
      (F := fun z t => Real.cos (t ^ 3 / 3 + z * t)) (F' := fun z t => -(t * Real.sin (t ^ 3 / 3 + z * t)))
      (x₀ := z) (s := univ) (bound := fun t => |t|) univ_mem
      (Eventually.of_forall fun z => (by fun_prop : Continuous fun t : ℝ =>
        Real.cos (t ^ 3 / 3 + z * t)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun t : ℝ => Real.cos (t ^ 3 / 3 + z * t)).intervalIntegrable _ _)
      ((hcont z).neg.aestronglyMeasurable)
      (Eventually.of_forall fun t _ z _ => by
        rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      (continuous_abs.intervalIntegrable _ _)
      (Eventually.of_forall fun t _ z _ => by
        have h1 : HasDerivAt (fun z : ℝ => t ^ 3 / 3 + z * t) t z := by
          simpa using ((hasDerivAt_id z).mul_const t).const_add (t ^ 3 / 3)
        refine h1.cos.congr_deriv ?_; ring)).2
    refine (h.const_mul (1 / π)).congr_deriv ?_
    rw [intervalIntegral.integral_neg]; simp only [hF]; ring
  have hunif' : TendstoLocallyUniformlyOn (fun T z => -(1 / π) * F T z) (fun z => -(1 / π) * L z) atTop s := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif (ε * π) (by positivity)] with T hT z hz
    have := hT z hz
    rw [Real.dist_eq] at this ⊢
    rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_iff₀ Real.pi_pos]
    exact this
  have hy' : y ∈ s := ⟨by linarith, by linarith⟩
  have h := (hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioo hunif' hder (fun z _ => dlmf_9_5_1 z) hy').unique
    (Airy.hasDerivAt_Ai y)
  have e : L y = -(π * Airy.AiD y) := by
    rw [← h]; have := Real.pi_pos; field_simp
  rw [← e]; exact hL y hy'

/-- `P_R(u) → 4π·(−Ai′(κx))/κ`. -/
theorem tendsto_oscP {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    Tendsto (oscP x (Real.cosh u)) atTop (𝓝 (4 * π * (airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x)))) := by
  have hk := airyKap_pos u
  have hc := Real.cosh_pos u
  have h3 := airyKap_cube u
  set β := airyKap u / Real.cosh u with hβ
  have hβ0 : 0 < β := by positivity
  have h := (tendsto_integral_mul_sin_airyAiD (y := airyKap u * x) (by positivity)).const_mul (β ^ 2)
  have hb2 : β ^ 2 = 4 / airyKap u := by
    rw [hβ]; field_simp; linarith
  have e0 : 4 * π * (airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x)) = β ^ 2 * -(π * Airy.AiD (airyKap u * x)) := by
    rw [hb2, airyKapP0, zpow_neg_one]; field_simp
  rw [e0]
  refine (h.comp (tendsto_id.atTop_div_const hβ0)).congr fun R => ?_
  have h4 := intervalIntegral.integral_comp_mul_left (a := 0) (b := R / β) (c := β)
    (fun t => t * Real.sin ((t ^ 3 / 12 + x * t) * Real.cosh u)) hβ0.ne'
  rw [mul_zero, mul_div_cancel₀ _ hβ0.ne', smul_eq_mul] at h4
  have h5 : oscP x (Real.cosh u) R =
      β * ∫ t in (0 : ℝ)..(R / β), β * t * Real.sin (((β * t) ^ 3 / 12 + x * (β * t)) * Real.cosh u) := by
    rw [h4, ← mul_assoc, mul_inv_cancel₀ hβ0.ne', one_mul]; rfl
  simp only [Function.comp, id]
  rw [h5, pow_two, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : ((β * t) ^ 3 / 12 + x * (β * t)) * Real.cosh u = t ^ 3 / 3 + airyKap u * x * t := by
    rw [hβ]; field_simp; linear_combination (3 * t ^ 3) * h3
  rw [e]; ring

theorem continuous_oscP_integrand (x c : ℝ) :
    Continuous fun t : ℝ => t * Real.sin ((t ^ 3 / 12 + x * t) * c) := by fun_prop

/-- `|P_R(u) − lim| ≤ 8/(R cosh u)`. -/
theorem abs_oscP_tail {x : ℝ} (hx : 0 ≤ x) (u : ℝ) {R : ℝ} (hR : 0 < R) (hR2 : 4 * x ≤ R ^ 2) :
    |oscP x (Real.cosh u) R - 4 * π * (airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x))| ≤ 8 / R * (Real.cosh u)⁻¹ := by
  have hc := Real.cosh_pos u
  rw [abs_sub_comm]
  refine le_of_tendsto (((tendsto_oscP hx u).sub_const (oscP x (Real.cosh u) R)).abs) ?_
  filter_upwards [eventually_ge_atTop R] with R' hR'
  have h := abs_osc_cubic_tail (p := 1 / 12) (y := x) (c := Real.cosh u) (by norm_num) hc hR hR' (by linarith)
    (by positivity)
  have hi := continuous_oscP_integrand x (Real.cosh u)
  have e : oscP x (Real.cosh u) R' - oscP x (Real.cosh u) R =
      ∫ t in R..R', t * Real.sin ((1 / 12 * t ^ 3 + x * t) * Real.cosh u) := by
    rw [oscP, oscP, intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring_nf
  rw [e]
  refine h.trans ?_
  have : R / ((3 * (1 / 12) * R ^ 2 + x) * Real.cosh u) ≤ R / ((3 * (1 / 12) * R ^ 2) * Real.cosh u) := by
    gcongr; linarith
  calc _ ≤ 2 * (R / ((3 * (1 / 12) * R ^ 2) * Real.cosh u)) := by linarith
    _ = _ := by field_simp; norm_num

theorem integrableOn_inv_cosh : IntegrableOn (fun u => (Real.cosh u)⁻¹) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul 2).mono'
    ((Real.continuous_cosh.inv₀ fun u => (Real.cosh_pos u).ne').aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  have hc := Real.cosh_pos u
  have h : Real.exp u ≤ 2 * Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  rw [Real.norm_of_nonneg (by positivity), inv_le_iff_one_le_mul₀ hc, neg_mul, one_mul, Real.exp_neg]
  have := Real.exp_pos u
  calc (1 : ℝ) = (Real.exp u)⁻¹ * Real.exp u := by field_simp
    _ ≤ (Real.exp u)⁻¹ * (2 * Real.cosh u) := by gcongr
    _ = _ := by ring

theorem integrableOn_airyKapG {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u => airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x)) (Ioi 0) := by
  obtain ⟨M, hM0, hM⟩ := expDecay_airyKapP.1.bound 0
  rw [neg_zero] at hM
  refine (integrableOn_airyKap_inv.const_mul M).mono' (continuous_airyKapF _ expDecay_airyKapP.1.1 x).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have hk := airyKap_pos u
  have hkx : 0 ≤ airyKap u * x := by positivity
  have h1 := hM (airyKap u * x) hkx
  have h2 : Real.exp (-(airyKap u * x) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_of_le_one_right hM0 h2)) (by positivity)

theorem continuous_oscP_u (x R : ℝ) : Continuous fun u => oscP x (Real.cosh u) R := by
  have := Real.continuous_cosh
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (u : ℝ) t => t * Real.sin ((t ^ 3 / 12 + x * t) * Real.cosh u)) (by fun_prop) 0 R

theorem integrableOn_oscP {x : ℝ} (hx : 0 ≤ x) {R : ℝ} (hR : 0 < R) (hR2 : 4 * x ≤ R ^ 2) :
    IntegrableOn (fun u => oscP x (Real.cosh u) R) (Ioi 0) := by
  have hL := (integrableOn_airyKapG hx).const_mul (4 * π)
  have hE : IntegrableOn (fun u => oscP x (Real.cosh u) R -
      4 * π * (airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x))) (Ioi 0) :=
    (integrableOn_inv_cosh.const_mul (8 / R)).mono'
      ((continuous_oscP_u x R).sub (continuous_const.mul
        (continuous_airyKapF _ expDecay_airyKapP.1.1 x))).aestronglyMeasurable
      (Eventually.of_forall fun u => abs_oscP_tail hx u hR hR2)
  refine (hE.add hL).congr (Eventually.of_forall fun u => ?_)
  simp

/-- `J₀(a) = (2/π)∫₀^∞ sin(a cosh u) du` (10.9.9), real form. -/
theorem tendsto_sinCosh {a : ℝ} (ha : 0 < a) :
    Tendsto (fun U : ℝ => ∫ u in (0 : ℝ)..U, Real.sin (a * Real.cosh u)) atTop (𝓝 (π / 2 * besselJr 0 a)) := by
  have h := ((Complex.continuous_re.tendsto _).comp (dlmf_10_9_9_J ha)).const_mul (π / 2)
  have e0 : (besselJ 0 (a : ℂ)).re = besselJr 0 a := by rw [besselJr, Complex.ofReal_zero]
  rw [e0] at h
  refine h.congr fun U => ?_
  have e : ∫ t in (0 : ℝ)..U, Complex.sin (a * Real.cosh t) =
      ((∫ u in (0 : ℝ)..U, Real.sin (a * Real.cosh u) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; rfl
  simp only [Function.comp]
  rw [e, show (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  have := Real.pi_pos
  field_simp

/-- `(π/2)∫₀^R J₀(g(t))t dt = ∫₀^∞ P_R(u) du`. -/
theorem integral_besselJ0_cubic_eq {x : ℝ} (hx : 0 ≤ x) {R : ℝ} (hR : 0 < R) (hR2 : 4 * x ≤ R ^ 2) :
    ∫ t in (0 : ℝ)..R, t * (π / 2 * besselJr 0 (t ^ 3 / 12 + x * t)) = ∫ u in Ioi (0 : ℝ), oscP x (Real.cosh u) R := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_oscP hx hR hR2) tendsto_id
  have hswap : ∀ U : ℝ, ∫ u in (0 : ℝ)..U, oscP x (Real.cosh u) R =
      ∫ t in (0 : ℝ)..R, t * ∫ u in (0 : ℝ)..U, Real.sin ((t ^ 3 / 12 + x * t) * Real.cosh u) := fun U => by
    simp only [oscP]
    rw [intervalIntegral_intervalIntegral_swap (F := fun u t => t * Real.sin ((t ^ 3 / 12 + x * t) * Real.cosh u))]
    · simp only [intervalIntegral.integral_const_mul]
    · have := Real.continuous_cosh
      have hc : Continuous (Function.uncurry fun u t : ℝ => t * Real.sin ((t ^ 3 / 12 + x * t) * Real.cosh u)) := by
        unfold Function.uncurry; fun_prop
      exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hg : ∀ t : ℝ, 0 < t → 0 < t ^ 3 / 12 + x * t ∧ t ^ 3 / 12 ≤ t ^ 3 / 12 + x * t := fun t ht =>
    ⟨by positivity, by have := mul_nonneg hx ht.le; linarith⟩
  have h2 : Tendsto (fun U : ℝ => ∫ t in (0 : ℝ)..R, t * ∫ u in (0 : ℝ)..U,
      Real.sin ((t ^ 3 / 12 + x * t) * Real.cosh u)) atTop
      (𝓝 (∫ t in (0 : ℝ)..R, t * (π / 2 * besselJr 0 (t ^ 3 / 12 + x * t)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => 3 * √12 * t ^ (-(1 / 2) : ℝ)) (Eventually.of_forall fun U => ?_) ?_
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _) (Eventually.of_forall fun t ht => ?_)
    · have := Real.continuous_cosh
      exact (continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (t : ℝ) u => Real.sin ((t ^ 3 / 12 + x * t) * Real.cosh u)) (by fun_prop) 0 U)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with U hU
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hR.le] at ht
      have ht0 := ht.1
      obtain ⟨g1, g2⟩ := hg t ht0
      have hst := Real.sqrt_pos.2 ht0
      have hsg := Real.sqrt_pos.2 g1
      rw [norm_mul, Real.norm_of_nonneg ht0.le, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (abs_sinCosh_le g1 hU) ht0.le).trans ?_
      have h5 : t * √t ≤ √12 * √(t ^ 3 / 12 + x * t) := by
        rw [← Real.sqrt_mul (by norm_num)]
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt ht0.le]; linarith
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← mul_div_assoc,
        div_le_div_iff₀ hsg hst]
      linarith
    · rw [uIoc_of_le hR.le] at ht
      exact (tendsto_sinCosh (hg t ht.1).1).const_mul t
  exact tendsto_nhds_unique (h2.congr fun U => (hswap U).symm) h1

/-- **DLMF 9.11.3**: `Ai²(x) = (1/(4π√3))∫₀^∞ J₀(t³/12 + xt)t dt`, `x ≥ 0`, as `lim_{R→∞}∫₀^R` (the integral
converges conditionally). -/
theorem dlmf_9_11_3 {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun R : ℝ => 1 / (4 * π * √3) * ∫ t in (0 : ℝ)..R, besselJr 0 (1 / 12 * t ^ 3 + x * t) * t) atTop
      (𝓝 (Airy.Ai x ^ 2)) := by
  have hπ := Real.pi_pos
  set K := ∫ u in Ioi (0 : ℝ), (Real.cosh u)⁻¹
  have hE : Tendsto (fun R : ℝ => ∫ u in Ioi (0 : ℝ), oscP x (Real.cosh u) R) atTop (𝓝 (4 * π * airyKapG x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun R : ℝ => 8 / R * K) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const K
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_ge_atTop (4 * x + 1)] with R hR
    have hR0 : 0 < R := by linarith
    have hR2 : 4 * x ≤ R ^ 2 := by nlinarith
    rw [airyKapG, airyKapI, ← integral_const_mul, ← integral_sub (integrableOn_oscP hx hR0 hR2)
      ((integrableOn_airyKapG hx).const_mul _), ← integral_const_mul]
    exact norm_integral_le_of_norm_le (integrableOn_inv_cosh.const_mul _)
      (Eventually.of_forall fun u => abs_oscP_tail hx u hR0 hR2)
  have h := hE.const_mul (1 / (4 * π * √3) * (2 / π))
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  rw [airyKapG_eq hx, show 1 / (4 * π * √3) * (2 / π) * (4 * π * (π * √3 / 2 * Airy.Ai x ^ 2)) = Airy.Ai x ^ 2 by
    field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (4 * x + 1)] with R hR
  have hR0 : 0 < R := by linarith
  have hR2 : 4 * x ≤ R ^ 2 := by nlinarith
  rw [← integral_besselJ0_cubic_eq hx hR0 hR2, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show t ^ 3 / 12 = 1 / 12 * t ^ 3 by ring]
  field_simp

end Azurite.DLMF
