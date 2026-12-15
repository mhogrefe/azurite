/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Inverse

@[expose] public section

/-!
# DLMF §8.12: the median of the gamma distribution (8.12.22), groundwork

With `Q(a, x) = ½`, `λ = x/a`, `τ = aη` and `ε = 1/a`, 8.12.7 becomes
`(2a)^{1/2} e^{u²} ∫₀^u e^{−s²} ds = ∑_k c_k(η) a^{−k}` (`u = η (a/2)^{1/2}`). This file collects
the ingredients:

* `gaussInt u = ∫₀^u e^{−s²} ds`, with `abs_gaussInt_ge` (`≥ |u| e^{−u²}`, the a priori bound)
  and `abs_gaussInt_sub_le` (`= e^{−u²}(u + 2u³/3 + 4u⁵/15 + 8u⁷/105) + O(u⁹)`);
* `abs_sub_one_lt_of_etaR`: small `η` forces `λ` near `1` (`η` is strictly increasing);
* `taylor_bound_of_analyticAt`: Taylor polynomials with an `O(y^N)` remainder;
* `dCoeff_values_low`: the `d_{k,n}` with `k + n ≤ 3`;
* the polynomials `medF` (the equation for `τ`), `medTau` (its solution to `O(ε⁴)`), `medZ`
  (`x − a` in terms of `τ`) and `medT` (the expansion 8.12.22), and `med_algebra`: a bounded `τ`
  with `medF τ ε = O(ε⁴)` has `medZ τ ε = medT ε + O(ε⁴)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The error-function side -/

/-- `∫₀^u e^{−s²} ds`. -/
noncomputable def gaussInt (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2)

theorem hasDerivAt_gaussInt (u : ℝ) : HasDerivAt gaussInt (Real.exp (-u ^ 2)) u :=
  (continuous_exp_neg_sq.integral_hasStrictDerivAt 0 u).hasDerivAt

theorem gaussInt_zero : gaussInt 0 = 0 := by simp [gaussInt]

theorem BZ_erfc_eq_gaussInt (u : ℝ) : BZ.erfc u = 1 - 2 / √π * gaussInt u := BZ_erfc_eq u

/-- `|∫₀^u e^{−s²} ds| ≥ |u| e^{−u²}`. -/
theorem abs_gaussInt_ge (u : ℝ) : |u| * Real.exp (-u ^ 2) ≤ |gaussInt u| := by
  have hd : ∀ v : ℝ, HasDerivAt (fun v => gaussInt v - v * Real.exp (-v ^ 2))
      (2 * v ^ 2 * Real.exp (-v ^ 2)) v := fun v => by
    have h := (hasDerivAt_gaussInt v).sub ((hasDerivAt_id' v).mul (hasDerivAt_exp_neg_sq v))
    convert h using 1
    ring
  have hmono : Monotone fun v => gaussInt v - v * Real.exp (-v ^ 2) :=
    monotone_of_deriv_nonneg (fun v => (hd v).differentiableAt) fun v => by
      rw [(hd v).deriv]; positivity
  have he := Real.exp_pos (-u ^ 2)
  rcases le_total 0 u with h | h
  · have := hmono h
    simp only [gaussInt_zero, zero_mul, sub_zero] at this
    have h0 : 0 ≤ u * Real.exp (-u ^ 2) := by positivity
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    linarith
  · have := hmono h
    simp only [gaussInt_zero, zero_mul, sub_zero] at this
    have h0 : u * Real.exp (-u ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h he.le
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    linarith

/-- `u + 2u³/3 + 4u⁵/15 + 8u⁷/105`, the start of the series of `e^{u²} ∫₀^u e^{−s²} ds`. -/
noncomputable def medP (u : ℝ) : ℝ := u + 2 / 3 * u ^ 3 + 4 / 15 * u ^ 5 + 8 / 105 * u ^ 7

/-- `∫₀^u e^{−s²} ds = e^{−u²}(u + 2u³/3 + 4u⁵/15 + 8u⁷/105) + O(u⁹)`. -/
theorem abs_gaussInt_sub_le (u : ℝ) :
    |gaussInt u - Real.exp (-u ^ 2) * medP u| ≤ 16 / 105 * |u| ^ 9 := by
  have hP : ∀ v : ℝ, HasDerivAt medP (1 + 2 * v ^ 2 + 4 / 3 * v ^ 4 + 8 / 15 * v ^ 6) v := by
    intro v
    unfold medP
    have h := (((hasDerivAt_id' v).add ((hasDerivAt_pow 3 v).const_mul (2 / 3))).add
      ((hasDerivAt_pow 5 v).const_mul (4 / 15))).add ((hasDerivAt_pow 7 v).const_mul (8 / 105))
    convert h using 1
    ring
  have hd : ∀ v : ℝ, HasDerivAt (fun v => gaussInt v - Real.exp (-v ^ 2) * medP v)
      (Real.exp (-v ^ 2) * (16 / 105 * v ^ 8)) v := fun v => by
    have h := (hasDerivAt_gaussInt v).sub ((hasDerivAt_exp_neg_sq v).mul (hP v))
    convert h using 1
    unfold medP
    ring
  have hb : ∀ v ∈ uIcc 0 u, ‖Real.exp (-v ^ 2) * (16 / 105 * v ^ 8)‖ ≤ 16 / 105 * |u| ^ 8 := by
    intro v hv
    have hvu : |v| ≤ |u| := by
      rcases mem_uIcc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have he : Real.exp (-v ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
    have hv8 : v ^ 8 ≤ |u| ^ 8 := by
      rw [show v ^ 8 = |v| ^ 8 by rw [Even.pow_abs (by decide)]]
      exact pow_le_pow_left₀ (abs_nonneg v) hvu 8
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc Real.exp (-v ^ 2) * (16 / 105 * v ^ 8) ≤ 1 * (16 / 105 * |u| ^ 8) := by
          gcongr
      _ = 16 / 105 * |u| ^ 8 := one_mul _
  have h := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hd v).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  simp only [gaussInt_zero, medP, sub_zero, Real.norm_eq_abs] at h
  norm_num at h
  calc |gaussInt u - Real.exp (-u ^ 2) * medP u| ≤ 16 / 105 * |u| ^ 8 * |u| := by
        unfold medP; exact h
    _ = 16 / 105 * |u| ^ 9 := by ring

/-! ### Small `η` forces `λ` near `1` -/

theorem strictMonoOn_etaR : StrictMonoOn etaR (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_etaR ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_etaR ht).deriv]
  exact etaDR_pos ht

theorem etaR_one : etaR 1 = 0 := by rw [etaR_eq one_pos]; ring

/-- For `λ > 0`, a small `|η(λ)|` forces `λ` close to `1`. -/
theorem abs_sub_one_lt_of_etaR {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → |etaR t| < ρ → |t - 1| < δ := by
  set d := min δ (1 / 2) with hd
  have hd0 : 0 < d := lt_min hδ (by norm_num)
  have hd1 : d ≤ 1 / 2 := min_le_right _ _
  have hlo : etaR (1 - d) < 0 := by
    have := strictMonoOn_etaR (mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 - d)) (mem_Ioi.mpr one_pos)
      (by linarith)
    rwa [etaR_one] at this
  have hhi : 0 < etaR (1 + d) := by
    have := strictMonoOn_etaR (mem_Ioi.mpr one_pos) (mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + d))
      (by linarith)
    rwa [etaR_one] at this
  refine ⟨min (-etaR (1 - d)) (etaR (1 + d)), lt_min (by linarith) hhi, fun t ht h => ?_⟩
  have h1 := lt_of_lt_of_le h (min_le_left _ _)
  have h2 := lt_of_lt_of_le h (min_le_right _ _)
  rw [abs_lt] at h1 h2
  have ht1 : 1 - d < t := by
    by_contra hc
    have := strictMonoOn_etaR.monotoneOn (mem_Ioi.mpr ht)
      (mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 - d)) (not_lt.mp hc)
    linarith
  have ht2 : t < 1 + d := by
    by_contra hc
    have := strictMonoOn_etaR.monotoneOn (mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + d))
      (mem_Ioi.mpr ht) (not_lt.mp hc)
    linarith
  rw [abs_lt]
  have := min_le_left δ (1 / 2)
  constructor <;> linarith

/-- For `λ > 0` with `|η(λ)|` small, `λ` lies in the domain of the local inverse: `λ(η(λ)) = λ`
and `c_k(λ)` is `cEta k` at `η(λ)`. -/
theorem exists_etaR_small : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → |etaR t| < ρ →
    lamFun (etaR t : ℂ) = t ∧ ∀ k, cEta k (etaR t : ℂ) = etaC k t := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp etaHom.open_source 1 one_mem_etaHom_source
  obtain ⟨ρ, hρ, h⟩ := abs_sub_one_lt_of_etaR hδ
  refine ⟨ρ, hρ, fun t ht hη => ?_⟩
  have hmem : (t : ℂ) ∈ etaHom.source := by
    apply hsub
    rw [Metric.mem_ball, Complex.dist_eq, show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact h t ht hη
  rw [← etaFun_ofReal_eq ht]
  refine ⟨?_, fun k => cEta_etaFun k hmem⟩
  have := etaHom.left_inv hmem
  rwa [etaHom_coe] at this

/-! ### Taylor polynomials with remainder -/

/-- A function analytic at `0` is its Taylor polynomial of degree `< N` up to `O(y^N)`. -/
theorem taylor_bound_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ y : ℂ, ‖y‖ < r →
      ‖f y - ∑ n ∈ Finset.range N, iteratedDeriv n f 0 / n ! * y ^ n‖ ≤ C * ‖y‖ ^ N := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  obtain ⟨C, hC, hev⟩ := Asymptotics.isBigO_iff'.mp h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨C, r, hC.le, hr, fun y hy => ?_⟩
  have := hball (y := y) (by rwa [dist_zero_right])
  have hsum : ∑ n ∈ Finset.range N, iteratedDeriv n f 0 / n ! * y ^ n =
      (FormalMultilinearSeries.ofScalars ℂ fun n => iteratedDeriv n f 0 / n !).partialSum N y := by
    simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [hsum]
  simpa using this

theorem analyticAt_cEta (k : ℕ) : AnalyticAt ℂ (cEta k) 0 :=
  (differentiableOn_cEta k).analyticAt lamDom_mem_nhds_zero

theorem analyticAt_lamFun : AnalyticAt ℂ lamFun 0 :=
  differentiableOn_lamFun.analyticAt lamDom_mem_nhds_zero

/-! ### The coefficients `α_n` and `d_{k,n}` -/

theorem betaQ_values_low :
    betaQ 0 = 1 ∧ betaQ 1 = 1 ∧ betaQ 2 = 1 / 3 ∧ betaQ 3 = 1 / 36 ∧ betaQ 4 = -1 / 270 ∧
      betaQ 5 = 1 / 4320 ∧ betaQ 6 = 1 / 17010 ∧ betaQ 7 = -139 / 5443200 ∧
      betaQ 8 = 1 / 204120 := by
  decide +kernel

/-- The `d_{k,n}` of 8.12.11 with `k + n ≤ 3`. -/
theorem dCoeff_values_low :
    dCoeff 0 0 = -1 / 3 ∧ dCoeff 0 1 = 1 / 12 ∧ dCoeff 0 2 = -2 / 135 ∧ dCoeff 0 3 = 1 / 864 ∧
      dCoeff 1 0 = -1 / 540 ∧ dCoeff 1 1 = -1 / 288 ∧ dCoeff 1 2 = 1 / 378 ∧
      dCoeff 2 0 = 25 / 6048 ∧ dCoeff 2 1 = -139 / 51840 ∧ dCoeff 3 0 = 101 / 155520 := by
  obtain ⟨-, -, b2, b3, b4, b5, b6, b7, b8⟩ := betaQ_values_low
  obtain ⟨-, g1, g2, g3, -, -, -⟩ := dlmf_5_11_4
  have d_0_0 : dCoeff 0 0 = ((-1 / 3 : ℚ) : ℂ) := by
    rw [dlmf_8_12_12_zero, ite_eq_left rfl, b2]; push_cast; norm_num
  have d_0_1 : dCoeff 0 1 = ((1 / 12 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 1 _ (by norm_num) b3]; norm_num
  have d_0_2 : dCoeff 0 2 = ((-2 / 135 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 2 _ (by norm_num) b4]; norm_num
  have d_0_3 : dCoeff 0 3 = ((1 / 864 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 3 _ (by norm_num) b5]; norm_num
  have d_0_4 : dCoeff 0 4 = ((1 / 2835 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 4 _ (by norm_num) b6]; norm_num
  have d_0_5 : dCoeff 0 5 = ((-139 / 777600 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 5 _ (by norm_num) b7]; norm_num
  have d_0_6 : dCoeff 0 6 = ((1 / 25515 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 6 _ (by norm_num) b8]; norm_num
  have d_1_0 : dCoeff 1 0 = ((-1 / 540 : ℚ) : ℂ) :=
    dCoeff_step 0 0 _ _ _ _ g1 d_0_0 d_0_2 (by norm_num)
  have d_1_1 : dCoeff 1 1 = ((-1 / 288 : ℚ) : ℂ) :=
    dCoeff_step 0 1 _ _ _ _ g1 d_0_1 d_0_3 (by norm_num)
  have d_1_2 : dCoeff 1 2 = ((1 / 378 : ℚ) : ℂ) :=
    dCoeff_step 0 2 _ _ _ _ g1 d_0_2 d_0_4 (by norm_num)
  have d_1_3 : dCoeff 1 3 = ((-77 / 77760 : ℚ) : ℂ) :=
    dCoeff_step 0 3 _ _ _ _ g1 d_0_3 d_0_5 (by norm_num)
  have d_1_4 : dCoeff 1 4 = ((1 / 4860 : ℚ) : ℂ) :=
    dCoeff_step 0 4 _ _ _ _ g1 d_0_4 d_0_6 (by norm_num)
  have d_2_0 : dCoeff 2 0 = ((25 / 6048 : ℚ) : ℂ) :=
    dCoeff_step 1 0 _ _ _ _ g2 d_0_0 d_1_2 (by norm_num)
  have d_2_1 : dCoeff 2 1 = ((-139 / 51840 : ℚ) : ℂ) :=
    dCoeff_step 1 1 _ _ _ _ g2 d_0_1 d_1_3 (by norm_num)
  have d_2_2 : dCoeff 2 2 = ((1 / 1296 : ℚ) : ℂ) :=
    dCoeff_step 1 2 _ _ _ _ g2 d_0_2 d_1_4 (by norm_num)
  have d_3_0 : dCoeff 3 0 = ((101 / 155520 : ℚ) : ℂ) :=
    dCoeff_step 2 0 _ _ _ _ g3 d_0_0 d_2_2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d_0_0]; push_cast; norm_num
  · rw [d_0_1]; push_cast; norm_num
  · rw [d_0_2]; push_cast; norm_num
  · rw [d_0_3]; push_cast; norm_num
  · rw [d_1_0]; push_cast; norm_num
  · rw [d_1_1]; push_cast; norm_num
  · rw [d_1_2]; push_cast; norm_num
  · rw [d_2_0]; push_cast; norm_num
  · rw [d_2_1]; push_cast; norm_num
  · rw [d_3_0]; push_cast; norm_num

/-! ### The polynomial bootstrap -/

/-- The equation for `τ = aη` at `ε = 1/a`, to `O(ε⁴)`:
`τ + ετ³/3 + ε²τ⁵/15 + ε³τ⁷/105 − ∑_{k+n≤3} d_{k,n} τ^n ε^{k+n}`. -/
noncomputable def medF (τ ε : ℝ) : ℝ :=
  τ + ε * τ ^ 3 / 3 + ε ^ 2 * τ ^ 5 / 15 + ε ^ 3 * τ ^ 7 / 105
    - (-1 / 3 + 1 / 12 * (τ * ε) - 2 / 135 * (τ * ε) ^ 2 + 1 / 864 * (τ * ε) ^ 3)
    - ε * (-1 / 540 - 1 / 288 * (τ * ε) + 1 / 378 * (τ * ε) ^ 2)
    - ε ^ 2 * (25 / 6048 - 139 / 51840 * (τ * ε)) - ε ^ 3 * (101 / 155520)

/-- `medF τ ε = τ + 1/3 − ε · medG τ ε`. -/
noncomputable def medG (τ ε : ℝ) : ℝ :=
  -τ ^ 3 / 3 - ε * τ ^ 5 / 15 - ε ^ 2 * τ ^ 7 / 105 + τ / 12 - 2 / 135 * τ ^ 2 * ε
    + τ ^ 3 * ε ^ 2 / 864 - 1 / 540 - τ * ε / 288 + τ ^ 2 * ε ^ 2 / 378 + ε * (25 / 6048)
    - 139 / 51840 * τ * ε ^ 2 + ε ^ 2 * (101 / 155520)

/-- The solution of `medF τ ε = 0` to `O(ε⁴)`. -/
noncomputable def medTau (ε : ℝ) : ℝ :=
  -1 / 3 - 7 / 405 * ε + 449 / 102060 * ε ^ 2 + 319 / 183708 * ε ^ 3

/-- `x − a` in terms of `τ`, to `O(ε⁴)`: `a(λ − 1)` with `λ − 1 = η + η²/3 + η³/36 − η⁴/270`. -/
noncomputable def medZ (τ ε : ℝ) : ℝ :=
  τ + ε * τ ^ 2 / 3 + ε ^ 2 * τ ^ 3 / 36 - ε ^ 3 * τ ^ 4 / 270

/-- The expansion 8.12.22 of `x(a, ½) − a` in `ε = 1/a`. -/
noncomputable def medT (ε : ℝ) : ℝ :=
  -1 / 3 + 8 / 405 * ε + 184 / 25515 * ε ^ 2 + 2248 / 3444525 * ε ^ 3

/-- `medF (medTau ε) ε / ε⁴`. -/
noncomputable def medR1 (ε : ℝ) : ℝ :=
  (1111157 / 89282088000)
  + (190185917 / 6428310336000) * ε ^ 1
  + (20160697507 / 6074753267520000) * ε ^ 2
  + (-35482702640237 / 28703209189032000000) * ε ^ 3
  + (-34355585292571 / 258328882701288000000) * ε ^ 4
  + (-314404372573511 / 139497596658695520000000) * ε ^ 5
  + (574248356202062593 / 131825228842467266400000000) * ε ^ 6
  + (896583630228950791 / 1186427059582205397600000000) * ε ^ 7
  + (3763186998480338851 / 74744904753678940048800000000) * ε ^ 8
  + (-309589970809396469 / 33635207139155523021960000000) * ε ^ 9
  + (-65927284041918343 / 24217349140191976575811200000) * ε ^ 10
  + (-177142610366233765331 / 762846497916047262138052800000000) * ε ^ 11
  + (33163585125590038681 / 2288539493748141786414158400000000) * ε ^ 12
  + (26343677002140242803063 / 4036983666971722111234575417600000000) * ε ^ 13
  + (73795026644784922697 / 115342390484906346035273583360000000) * ε ^ 14
  + (-109895388973062380633 / 5605640177566448417314296151296000000) * ε ^ 15
  + (-21603121211959484021 / 2018030463923921430233146614466560000) * ε ^ 16
  + (-3019801594561894747 / 3632454835063058574419663906039808000) * ε ^ 17
  + (965180100232448617 / 32692093515567527169776975154358272000) * ε ^ 18
  + (473140843020962369 / 58845768328021548905598555277844889600) * ε ^ 19
  + (336151289362331839 / 741456680933071516210541796500845608960) * ε ^ 20

/-- `(medZ (medTau ε) ε − medT ε) / ε⁴`. -/
noncomputable def medR2 (ε : ℝ) : ℝ :=
  (-205159 / 496011600)
  + (970097 / 117182740500) * ε ^ 1
  + (644170339 / 84371573160000) * ε ^ 2
  + (8150751787 / 11390162376600000) * ε ^ 3
  + (-396269523281 / 2870320918903200000) * ε ^ 4
  + (-46037086727 / 3690412610018400000) * ε ^ 5
  + (174750519529 / 232495994431159200000) * ε ^ 6
  + (10146896188589 / 29294495298326059200000) * ε ^ 7
  + (446303582329 / 13182522884246726640000) * ε ^ 8
  + (2079689557 / 47457082383288215904000) * ε ^ 9
  + (-14575329791 / 42711374144959394313600) * ε ^ 10
  + (-10355301121 / 307521893843707639057920) * ε ^ 11

theorem medF_eq (τ ε : ℝ) : medF τ ε = τ + 1 / 3 - ε * medG τ ε := by
  unfold medF medG; ring

theorem medF_medTau (ε : ℝ) : medF (medTau ε) ε = ε ^ 4 * medR1 ε := by
  unfold medF medTau medR1; ring

theorem medZ_medTau (ε : ℝ) : medZ (medTau ε) ε - medT ε = ε ^ 4 * medR2 ε := by
  unfold medZ medTau medT medR2; ring

/-- A `C¹` function of `(τ, ε)` is Lipschitz in `τ`, uniformly for `|τ| ≤ M`, `0 ≤ ε ≤ 1`. -/
theorem lipschitz_fst_of_contDiff {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 fun q : ℝ × ℝ => g q.1 q.2) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ p ε : ℝ, |τ| ≤ M → |p| ≤ M → 0 ≤ ε → ε ≤ 1 →
      |g τ ε - g p ε| ≤ K * |τ - p| := by
  have hS : IsCompact (Icc (-M) M ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hg.locallyLipschitz.locallyLipschitzOn
  refine ⟨K, K.2, fun τ p ε hτ hp h0 h1 => ?_⟩
  have := hK.dist_le_mul (τ, ε) ⟨abs_le.mp hτ, h0, h1⟩ (p, ε) ⟨abs_le.mp hp, h0, h1⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
  simpa using this

theorem exists_bound_Icc {R : ℝ → ℝ} (hR : Continuous R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → |R ε| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hR.continuousOn
  exact ⟨|B|, abs_nonneg _, fun ε h0 h1 => (hB ε ⟨h0, h1⟩).trans (le_abs_self _)⟩

/-- **The bootstrap**: a bounded `τ` with `medF τ ε = O(ε⁴)` has `medZ τ ε = medT ε + O(ε⁴)`. -/
theorem med_algebra (M C : ℝ) :
    ∃ C' ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ ε : ℝ, |τ| ≤ M → 0 < ε → ε ≤ ε₀ → |medF τ ε| ≤ C * ε ^ 4 →
      |medZ τ ε - medT ε| ≤ C' * ε ^ 4 := by
  obtain ⟨KG, hKG0, hKG⟩ := lipschitz_fst_of_contDiff (g := medG)
    (by unfold medG; fun_prop) (max M 1)
  obtain ⟨KZ, hKZ0, hKZ⟩ := lipschitz_fst_of_contDiff (g := medZ)
    (by unfold medZ; fun_prop) (max M 1)
  obtain ⟨B1, hB10, hB1⟩ := exists_bound_Icc (R := medR1) (by unfold medR1; fun_prop)
  obtain ⟨B2, hB20, hB2⟩ := exists_bound_Icc (R := medR2) (by unfold medR2; fun_prop)
  refine ⟨KZ * (2 * (C + B1)) + B2, min 1 (1 / (2 * (KG + 1))), by positivity,
    fun τ ε hτ hε hε0 hF => ?_⟩
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hεK : ε * (2 * (KG + 1)) ≤ 1 := by
    have := hε0.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hε4 : 0 < ε ^ 4 := by positivity
  set p := medTau ε with hp
  have hp1 : |p| ≤ max M 1 := by
    refine le_trans ?_ (le_max_right _ _)
    have h2 : 0 ≤ ε ^ 2 := by positivity
    have h3 : 0 ≤ ε ^ 3 := by positivity
    have h2' : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h3' : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
    rw [hp, medTau, abs_le]
    constructor <;> linarith
  have hτ1 : |τ| ≤ max M 1 := hτ.trans (le_max_left _ _)
  have hG := hKG τ p ε hτ1 hp1 hε.le hε1
  have hZ := hKZ τ p ε hτ1 hp1 hε.le hε1
  have hFp : |medF p ε| ≤ B1 * ε ^ 4 := by
    rw [medF_medTau, abs_mul, abs_of_pos hε4, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB1 ε hε.le hε1) hε4.le
  -- `|τ − p| ≤ 2 (C + B₁) ε⁴`
  have hkey : τ - p = (medF τ ε - medF p ε) + ε * (medG τ ε - medG p ε) := by
    rw [medF_eq, medF_eq]; ring
  have hd : |τ - p| ≤ 2 * (C + B1) * ε ^ 4 := by
    have h1 : |τ - p| ≤ |medF τ ε| + |medF p ε| + ε * |medG τ ε - medG p ε| := by
      rw [hkey]
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_mul, abs_of_pos hε]
    have h2 : ε * |medG τ ε - medG p ε| ≤ 1 / 2 * |τ - p| := by
      have h3 : ε * |medG τ ε - medG p ε| ≤ ε * (KG * |τ - p|) :=
        mul_le_mul_of_nonneg_left hG hε.le
      have h4 : ε * KG ≤ 1 / 2 := by nlinarith
      nlinarith [abs_nonneg (τ - p)]
    linarith
  have hsplit : medZ τ ε - medT ε = (medZ τ ε - medZ p ε) + ε ^ 4 * medR2 ε := by
    rw [← medZ_medTau]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h5 : |ε ^ 4 * medR2 ε| ≤ B2 * ε ^ 4 := by
    rw [abs_mul, abs_of_pos hε4, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB2 ε hε.le hε1) hε4.le
  have h6 : KZ * |τ - p| ≤ KZ * (2 * (C + B1) * ε ^ 4) := mul_le_mul_of_nonneg_left hd hKZ0
  linarith

end Azurite.DLMF
