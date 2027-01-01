/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11Reversion
public import Azurite.Texts.DLMF.Chapter12.Section10ZetaSeries
public import Azurite.Texts.DLMF.Chapter9.AiryZeroOne

@[expose] public section

/-!
# DLMF 12.11.9: the first zero of `U(a, x)` in powers of `μ^{−4/3}`

`pcft_series`: `t(2^{⅓}w) = 1 + w − w²/10 + …` (12.10.41); `pczP1_series`: `p₁(2^{⅓}w) = 9/280 − (277/12600)w + (31487/1940400)w² + O(w³)`.
With `w = 2^{−⅓}a₁μ^{−4/3}` the coefficients of 12.11.9 are polynomials in `v = −2^{−⅓}a₁` (`dlmf_12_11_9`).
-/

open Filter Topology Set Asymptotics
open scoped Real ContDiff

namespace Azurite.DLMF

theorem two_third_facts : (0 : ℝ) < 2 ^ (1 / 3 : ℝ) ∧ (2 : ℝ) ^ (-(1 / 3) : ℝ) * 2 ^ (1 / 3 : ℝ) = 1 ∧ ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  refine ⟨by positivity, by rw [← Real.rpow_add two_pos]; norm_num, by rw [← Real.rpow_mul_natCast two_pos.le]; norm_num⟩

/-- `(t(2^{⅓}w) − 1)/w = 1 − w/10 + … + O(w⁵)`. -/
theorem pcft_series : (fun w : ℝ => pcft (2 ^ (1 / 3 : ℝ) * w) - (1 + w - 1 / 10 * w ^ 2 + 11 / 350 * w ^ 3 - 823 / 63000 * w ^ 4 + 150653 / 24255000 * w ^ 5)) =O[𝓝 0] fun w => w ^ 6 := by
  obtain ⟨hts, hti⟩ := contDiffAt_pcft
  obtain ⟨-, h2, -⟩ := two_third_facts
  have l0 : Tendsto (fun w : ℝ => 2 ^ (1 / 3 : ℝ) * w) (𝓝 0) (𝓝 0) := by
    have : Continuous fun w : ℝ => (2 : ℝ) ^ (1 / 3 : ℝ) * w := by fun_prop
    simpa using this.tendsto 0
  have l1 : Tendsto (fun w : ℝ => pcft (2 ^ (1 / 3 : ℝ) * w)) (𝓝 0) (𝓝 1) := by have := hts.continuousAt.tendsto.comp l0; rwa [pcft_zero] at this
  refine (dlmf_12_10_41.comp_tendsto l1).congr' ?_ ?_
  · filter_upwards [l0.eventually hti] with w hw
    simp only [Function.comp_apply]; rw [hw.1, ← mul_assoc, h2, one_mul]
  · filter_upwards [l0.eventually hti] with w hw
    simp only [Function.comp_apply]; rw [hw.1, ← mul_assoc, h2, one_mul]

/-- `p₁` near `0`. -/
theorem pczP1_series : (fun w : ℝ => pczP1 (2 ^ (1 / 3 : ℝ) * w) - (9 / 280 - 277 / 12600 * w + 31487 / 1940400 * w ^ 2)) =O[𝓝[≠] 0] fun w => w ^ 3 := by
  obtain ⟨-, -, hc3⟩ := two_third_facts
  set A : ℝ → ℝ := fun w => (pcft (2 ^ (1 / 3 : ℝ) * w) - 1) / w with hA
  set Ap : ℝ → ℝ := fun w => 150653*w^4/24255000 - 823*w^3/63000 + 11*w^2/350 - w/10 + 1 with hAp
  have hAA : (fun w => A w - Ap w) =O[𝓝[≠] 0] fun w => w ^ 5 := by
    have h1 := IsBigO.mul (pcft_series.mono (nhdsWithin_le_nhds (s := {0}ᶜ))) (isBigO_refl (fun w : ℝ => w⁻¹) (𝓝[≠] 0))
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 0 := hw
      simp only [hA, hAp]; field_simp; ring
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 0 := hw
      field_simp
  have hw0 : Tendsto (fun w : ℝ => w) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hAp1 : Tendsto Ap (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous Ap := by simp only [hAp]; fun_prop
    simpa [hAp] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hA1 : Tendsto A (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun w => A w - Ap w) (𝓝[≠] 0) (𝓝 0) := hAA.trans_tendsto (by
      have : Continuous fun w : ℝ => w ^ 5 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds)
    have := h1.add hAp1
    rw [zero_add] at this
    exact this.congr fun w => by ring
  -- a polynomial identity in `A_p` up to `O(w⁵)` holds for `A`
  have transfer {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {q : ℝ → ℝ} (hq : Continuous q) (h : ∀ w, G (Ap w, w) = w ^ 5 * q w) : (fun w => G (A w, w)) =O[𝓝[≠] 0] fun w => w ^ 5 := by
    have hS := (hG.contDiffAt (x := ((1 : ℝ), (0 : ℝ)))).hasStrictFDerivAt_fderiv (by decide)
    have hp : Tendsto (fun w => ((A w, w), (Ap w, w))) (𝓝[≠] 0) (𝓝 (((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)))) := (hA1.prodMk_nhds hw0).prodMk_nhds (hAp1.prodMk_nhds hw0)
    have h1 : (fun w => G (A w, w) - G (Ap w, w)) =O[𝓝[≠] 0] fun w => w ^ 5 := by
      refine (hS.isBigO_sub.comp_tendsto hp).trans (IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)) hAA)
      simp [Prod.norm_def]
    have h2 : (fun w => G (Ap w, w)) =O[𝓝[≠] 0] fun w => w ^ 5 := by
      have h3 : q =O[𝓝[≠] 0] fun _ => (1 : ℝ) := ((hq.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
      have := (isBigO_refl (fun w : ℝ => w ^ 5) (𝓝[≠] 0)).mul h3
      simpa [h] using this
    exact (h1.add h2).congr_left fun w => by ring
  set Ep : ℝ → ℝ := fun w => 194389*w^4/13305600 - 233*w^3/12096 + 61*w^2/2240 + w/96 - 5/96 with hEp
  set Rp : ℝ → ℝ := fun w => 150653*w^4/4851000 - 823*w^3/15750 + 33*w^2/350 - w/5 + 1 with hRp
  have t1 := transfer (G := fun p => (1 + p.2 * p.1) ^ 3 - 6 * (1 + p.2 * p.1) - Ep p.2 * (24 * p.1 ^ 2 * (2 + p.2 * p.1) ^ 2)) (q := fun w => -100134290035419387799438309*w^17/191879393672874946500000000000000000 + 738212213044317348472433*w^16/145363177024905262500000000000000 - 54379387893788998763031439*w^15/1744358124298863150000000000000000 + 113684434388718358192157*w^14/711982907877087000000000000000 - 2164064776486872947322133*w^13/2215057935617604000000000000000 + 625515419210568084241217*w^12/142396581575417400000000000000 - 690531285256085004803*w^11/41095694538360000000000000 + 320713430944997169593*w^10/5327219662380000000000000 - 1006944564403590206369*w^9/4109569453836000000000000 + 34696182994549913429*w^8/51369618172950000000000 - 283994840524434667*w^7/163078152930000000000 + 6620983102577863*w^6/1482528663000000000 - 10097679845152001*w^5/741264331500000000 + 97610826271649*w^4/10589490450000000 - 358973537399*w^3/29415251250000 + 4235918941*w^2/305613000000 - 25769347*w/636693750 - 297233/288750) (by simp only [hEp]; fun_prop) (by fun_prop) (fun w => by simp only [hAp, hEp]; ring)
  have t2 := transfer (G := fun p => Rp p.2 ^ 2 * (p.1 * (1 + p.2 * p.1 / 2)) - 1) (q := fun w => 515123232463870835281*w^12/27688224195220050000000000000 - 2814058932233448371*w^11/19977073733925000000000000 + 22868326047514303927*w^10/32689757019150000000000000 - 432643735897286321*w^9/142693383813750000000000 + 1095745538354873347*w^8/64212022716187500000000 - 173945157781287247*w^7/2853867676275000000000 + 349285632074849*w^6/1853160828750000000 - 262794479245181*w^5/463290207187500000 + 3071719388767*w^4/1512784350000000 - 462432851411*w^3/117661005000000 + 4773590597*w^2/611226000000 - 10486031*w/636693750 + 3362377/80850000) (by simp only [hRp]; fun_prop) (by fun_prop) (fun w => by simp only [hAp, hRp]; ring)
  -- the two terms
  set B : ℝ → ℝ := fun w => A w * (1 + w * A w / 2) with hB
  have hB1 : Tendsto B (𝓝[≠] 0) (𝓝 1) := by
    have := hA1.mul (((hw0.mul hA1).div_const 2).const_add 1)
    simpa using this
  have hRp1 : Tendsto Rp (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous Rp := by simp only [hRp]; fun_prop
    simpa [hRp] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hV1 : Tendsto (fun w => 1 / √(B w)) (𝓝[≠] 0) (𝓝 1) := by
    have h : Tendsto (fun w => 1 / √(B w)) (𝓝[≠] 0) (𝓝 (1 / √1)) := tendsto_const_nhds.div hB1.sqrt (by simp)
    simpa using h
  have hVR : (fun w => 1 / √(B w) - Rp w) =O[𝓝[≠] 0] fun w => w ^ 5 := by
    have hden : Tendsto (fun w => (Rp w + 1 / √(B w)) * B w) (𝓝[≠] 0) (𝓝 2) := by
      have h := (hRp1.add hV1).mul hB1; rwa [show ((1 : ℝ) + 1) * 1 = 2 by norm_num] at h
    have h1 : (fun w => ((Rp w + 1 / √(B w)) * B w)⁻¹) =O[𝓝[≠] 0] fun _ => (1 : ℝ) := (hden.inv₀ two_ne_zero).isBigO_one ℝ
    have h2 := (t2.mul h1).neg_left
    refine h2.congr' ?_ (Eventually.of_forall fun w => mul_one _)
    filter_upwards [hB1.eventually (lt_mem_nhds one_pos), hden.eventually_ne two_ne_zero] with w hw hd
    have hs := Real.sq_sqrt hw.le
    have hs0 := Real.sqrt_pos.2 hw
    rw [← div_eq_mul_inv, ← neg_div, div_eq_iff hd]
    have e : (1 / √(B w)) ^ 2 * B w = 1 := by rw [div_pow, hs]; field_simp
    show -(Rp w ^ 2 * B w - 1) = _
    linear_combination -e
  have hDE : (fun w => ((1 + w * A w) ^ 3 - 6 * (1 + w * A w)) / (24 * A w ^ 2 * (2 + w * A w) ^ 2) - Ep w) =O[𝓝[≠] 0] fun w => w ^ 5 := by
    have hden : Tendsto (fun w => 24 * A w ^ 2 * (2 + w * A w) ^ 2) (𝓝[≠] 0) (𝓝 96) := by
      have := ((hA1.pow 2).const_mul 24).mul (((hw0.mul hA1).const_add 2).pow 2); norm_num at this; exact this
    have h1 : (fun w => (24 * A w ^ 2 * (2 + w * A w) ^ 2)⁻¹) =O[𝓝[≠] 0] fun _ => (1 : ℝ) := (hden.inv₀ (by norm_num)).isBigO_one ℝ
    refine (t1.mul h1).congr' ?_ (Eventually.of_forall fun w => mul_one _)
    filter_upwards [hden.eventually_ne (by norm_num : (96 : ℝ) ≠ 0)] with w hd
    rw [← div_eq_mul_inv, sub_div, mul_div_assoc (Ep w), div_self hd, mul_one]
  have hsum := (hDE.add (hVR.const_mul_left (5 / 96))).mul (isBigO_refl (fun w : ℝ => (w ^ 2)⁻¹) (𝓝[≠] 0))
  refine hsum.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hB1.eventually (lt_mem_nhds one_pos), hA1.eventually (lt_mem_nhds one_pos), (hw0.mul hA1).eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0 * 1))] with w hw hBw hAw hwA
    have hw' : w ≠ 0 := hw
    have ht : pcft (2 ^ (1 / 3 : ℝ) * w) = 1 + w * A w := by simp only [hA]; field_simp; ring
    have hs0 := Real.sqrt_pos.2 hBw
    have hroot : √((pcft (2 ^ (1 / 3 : ℝ) * w) ^ 2 - 1) * (2 ^ (1 / 3 : ℝ) * w) ^ 3) = 2 * w ^ 2 * √(B w) := by
      have e : (pcft (2 ^ (1 / 3 : ℝ) * w) ^ 2 - 1) * (2 ^ (1 / 3 : ℝ) * w) ^ 3 = (2 * w ^ 2) ^ 2 * B w := by
        rw [ht, mul_pow, hc3]; simp only [hB]; ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h2A : 2 + w * A w ≠ 0 := by linarith
    have hq2 : (1 + w * A w) ^ 2 - 1 = w * A w * (2 + w * A w) := by ring
    rw [pczP1, hroot, ht, hq2]
    simp only [hEp, hRp]
    field_simp; ring
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ 0 := hw
    field_simp

/-- The coefficients of 12.11.9 as functions of `v = −2^{−⅓}a₁`. -/
noncomputable def pczV : ℝ := -(2 ^ (-(1 / 3) : ℝ) * airyZeroA 1)
noncomputable def pczC : ℕ → ℝ
  | 0 => 1
  | 1 => pczV
  | 2 => pczV ^ 2 / 10
  | 3 => 11 / 350 * pczV ^ 3 - 9 / 280
  | 4 => 823 / 63000 * pczV ^ 4 - 277 / 12600 * pczV
  | 5 => 150653 / 24255000 * pczV ^ 5 - 31487 / 1940400 * pczV ^ 2
  | _ => 0

/-- `1.855757081 < v < 1.855757082`. -/
theorem pczV_mem : pczV ∈ Ioo (1.855757081 : ℝ) 1.855757082 := by
  obtain ⟨h1, h2⟩ := airyZeroA_one_mem
  have hc0 : (0 : ℝ) < 2 ^ (-(1 / 3) : ℝ) := by positivity
  have hc3 : ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 = 1 / 2 := by rw [← Real.rpow_mul_natCast two_pos.le]; norm_num [Real.rpow_neg_one]
  have l1 : (0.79370052598 : ℝ) < 2 ^ (-(1 / 3) : ℝ) := by
    by_contra h; have := pow_le_pow_left₀ hc0.le (not_lt.1 h) 3; rw [hc3] at this; norm_num at this
  have l2 : (2 : ℝ) ^ (-(1 / 3) : ℝ) < 0.79370052599 := by
    by_contra h; have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 3; rw [hc3] at this; norm_num at this
  rw [pczV, ← mul_neg]
  constructor
  · calc (1.855757081 : ℝ) < 0.79370052598 * 2.3381074104 := by norm_num
      _ ≤ _ := mul_le_mul l1.le (by linarith) (by norm_num) hc0.le
  · calc _ ≤ (0.79370052599 : ℝ) * 2.3381074105 := mul_le_mul l2.le (by linarith) (by linarith) (by norm_num)
      _ < _ := by norm_num

/-- **DLMF 12.11.9**: `u_{a,1} = √2μ(1 − 1.85575 708μ^{−4/3} − 0.34438 34μ^{−8/3} − 0.16871 5μ^{−4} − 0.11414μ^{−16/3} − 0.0808μ^{−20/3} + O(μ^{−8}))`, the coefficients being correctly rounded. -/
theorem dlmf_12_11_9 : (∃ C : ℝ, ∀ᶠ μ : ℝ in atTop, ∀ u, IsNthZeroDesc (pcfUr (-(1 / 2 * μ ^ 2))) 1 u →
      |u / (√2 * μ) - (1 - pczC 1 / μ ^ (4 / 3 : ℝ) - pczC 2 / μ ^ (8 / 3 : ℝ) - pczC 3 / μ ^ 4 - pczC 4 / μ ^ (16 / 3 : ℝ) - pczC 5 / μ ^ (20 / 3 : ℝ))| ≤ C / μ ^ 8) ∧
    |pczC 1 - 1.85575708| < 5e-9 ∧ |pczC 2 - 0.3443834| < 5e-8 ∧ |pczC 3 - 0.168715| < 5e-7 ∧ |pczC 4 - 0.11414| < 5e-6 ∧ |pczC 5 - 0.0808| < 5e-5 := by
  constructor
  · obtain ⟨p, -, hp0, hp1, h⟩ := dlmf_12_11_4
    obtain ⟨C, hC⟩ := (h 1 le_rfl).2 2 (by norm_num)
    obtain ⟨hc0, hc1, -⟩ := two_third_facts
    set a := airyZeroA 1 with ha
    set om := (2 : ℝ) ^ (-(1 / 3) : ℝ) * a with hom
    have ha0 : a < 0 := (airyZeroA_spec le_rfl).1
    have hom0 : om ≠ 0 := mul_ne_zero (by positivity) ha0.ne
    have haom : a = 2 ^ (1 / 3 : ℝ) * om := by rw [hom, ← mul_assoc, mul_comm ((2 : ℝ) ^ (1 / 3 : ℝ)), hc1, one_mul]
    have m0 : Tendsto (fun μ : ℝ => (μ ^ (4 / 3 : ℝ))⁻¹) atTop (𝓝 0) := (tendsto_rpow_atTop (by norm_num)).inv_tendsto_atTop
    have lw : Tendsto (fun μ : ℝ => om * (μ ^ (4 / 3 : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using m0.const_mul om, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with μ hμ
      have := (mu_pow hμ).1
      exact mul_ne_zero hom0 (by positivity)
    have lz : Tendsto (fun μ : ℝ => a / μ ^ (4 / 3 : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa [div_eq_mul_inv] using m0.const_mul a, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with μ hμ
      have := (mu_pow hμ).1
      exact div_ne_zero ha0.ne this.ne'
    obtain ⟨K₁, hK₁⟩ := ((pcft_series.mono nhdsWithin_le_nhds).comp_tendsto lw).bound
    obtain ⟨K₂, hK₂⟩ := (pczP1_series.comp_tendsto lw).bound
    refine ⟨C + |K₁| * om ^ 6 + |K₂| * |om| ^ 3, ?_⟩
    filter_upwards [hC, hK₁, hK₂, lz.eventually (nhdsWithin_le_nhds hp0), lz.eventually hp1, eventually_gt_atTop 0] with μ k1 k2 k3 k4 k5 hμ u hu
    obtain ⟨g1, g2, g3⟩ := mu_pow hμ
    set m := μ ^ (4 / 3 : ℝ) with hm
    have g4 : μ ^ 4 = m ^ 3 := by simpa using g3 1
    have g8 : μ ^ 8 = m ^ 6 := by simpa using g3 2
    have g16 : μ ^ (16 / 3 : ℝ) = m ^ 4 := by rw [hm, ← Real.rpow_mul_natCast hμ.le]; norm_num
    have g20 : μ ^ (20 / 3 : ℝ) = m ^ 5 := by rw [hm, ← Real.rpow_mul_natCast hμ.le]; norm_num
    have k6 := k1 u hu
    have hz : a / m = 2 ^ (1 / 3 : ℝ) * (om * m⁻¹) := by rw [← mul_assoc, ← haom, div_eq_mul_inv]
    rw [Finset.sum_range_succ, Finset.sum_range_one, k4, k5, hz, mul_zero, pow_zero, div_one, mul_one, show 4 * 2 = 8 by norm_num] at k6
    simp only [Function.comp_apply, Real.norm_eq_abs] at k2 k3
    generalize pcft (2 ^ (1 / 3 : ℝ) * (om * m⁻¹)) = X at k2 k6
    generalize pczP1 (2 ^ (1 / 3 : ℝ) * (om * m⁻¹)) = Y at k3 k6
    have hV : pczV = -om := rfl
    set x := om * m⁻¹ with hx
    have e : u / (√2 * μ) - (1 - pczC 1 / m - pczC 2 / μ ^ (8 / 3 : ℝ) - pczC 3 / μ ^ 4 - pczC 4 / μ ^ (16 / 3 : ℝ) - pczC 5 / μ ^ (20 / 3 : ℝ)) =
        (u / (√2 * μ) - (X + Y / μ ^ 4)) + (X - (1 + x - 1 / 10 * x ^ 2 + 11 / 350 * x ^ 3 - 823 / 63000 * x ^ 4 + 150653 / 24255000 * x ^ 5)) +
          (Y - (9 / 280 - 277 / 12600 * x + 31487 / 1940400 * x ^ 2)) / μ ^ 4 := by
      rw [g2, g4, g16, g20]; simp only [pczC, hV, hx]; field_simp; ring
    rw [e]
    have b2 : |X - (1 + x - 1 / 10 * x ^ 2 + 11 / 350 * x ^ 3 - 823 / 63000 * x ^ 4 + 150653 / 24255000 * x ^ 5)| ≤ |K₁| * om ^ 6 / μ ^ 8 := by
      refine k2.trans ((mul_le_mul_of_nonneg_right (le_abs_self K₁) (abs_nonneg _)).trans_eq ?_)
      rw [abs_of_nonneg (show 0 ≤ x ^ 6 by positivity), hx, g8, mul_pow, inv_pow]; ring
    have b3 : |(Y - (9 / 280 - 277 / 12600 * x + 31487 / 1940400 * x ^ 2)) / μ ^ 4| ≤ |K₂| * |om| ^ 3 / μ ^ 8 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < μ ^ 4)]
      refine (div_le_div_of_nonneg_right (k3.trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) (abs_nonneg _))) (by positivity)).trans_eq ?_
      rw [abs_pow, hx, abs_mul, abs_of_pos (inv_pos.2 g1), g8, g4]; field_simp
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k6 b2)) b3).trans_eq ?_)
    ring
  · obtain ⟨l, r⟩ := pczV_mem
    have hv0 : (0 : ℝ) < pczV := by linarith
    have lo (k : ℕ) : (1.855757081 : ℝ) ^ k ≤ pczV ^ k := pow_le_pow_left₀ (by norm_num) l.le k
    have hi (k : ℕ) : pczV ^ k ≤ (1.855757082 : ℝ) ^ k := pow_le_pow_left₀ hv0.le r.le k
    have l2 := lo 2; have h2 := hi 2; have l3 := lo 3; have h3 := hi 3; have l4 := lo 4; have h4 := hi 4; have l5 := lo 5; have h5 := hi 5
    norm_num at l2 h2 l3 h3 l4 h4 l5 h5 l r
    simp only [pczC]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num <;> linarith

end Azurite.DLMF
