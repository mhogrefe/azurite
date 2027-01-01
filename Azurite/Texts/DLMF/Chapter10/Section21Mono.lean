/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Interlace

@[expose] public section

/-!
# §10.21(iv): `j_{ν,m}` is increasing in `ν ≥ 0`

Sturm comparison. For `0 ≤ ν < μ`, `W(x) = x(J_ν′J_μ − J_νJ_μ′)` has
`W′ = (ν² − μ²)J_νJ_μ/x` (`hasDerivAt_besselWr`) and `W(0+) = 0` (`tendsto_besselWr_zero`: with
`xJ_ν′ = νJ_ν − xJ_{ν+1}`, every term carries a factor tending to `0`). If `J_ν` had no zero in
`(0, j_{μ,1})`, then `W < 0` there, while `W(j_{μ,1}) = −j J_ν(j)J_μ′(j) ≥ 0`; likewise between
consecutive zeros of `J_μ` (`sturm_between`). A counting induction gives
**`dlmf_10_21_iv_J`**: `j_{ν,m} < j_{μ,m}`.

(The other monotonicity statements of §10.21(iv) — for `y_{ν,m}`, `j′_{ν,m}`, `y′_{ν,m}`, and
`j_{ν,m}/ν`, `j′_{ν,m}/ν` decreasing — rest on 10.21.17–18: `Section21Nu`, `Section21Ratio`.)
-/

open Filter Topology Set

namespace Azurite.DLMF

section sturm

/-- `W(x) = x(J_ν′J_μ − J_νJ_μ′)`. -/
noncomputable def besselWr (ν μ x : ℝ) : ℝ :=
  x * (besselJrD ν x * besselJr μ x - besselJr ν x * besselJrD μ x)

theorem hasDerivAt_besselWr (ν μ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselWr ν μ) ((ν ^ 2 - μ ^ 2) / x * besselJr ν x * besselJr μ x) x := by
  have h := (hasDerivAt_id' x).mul (((hasDerivAt_besselJrD (ν := ν) hx).mul
    (hasDerivAt_besselJr (ν := μ) hx)).sub ((hasDerivAt_besselJr (ν := ν) hx).mul
    (hasDerivAt_besselJrD (ν := μ) hx)))
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp; ring

theorem tendsto_besselJr_lim {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (besselJr ν) (𝓝[>] 0) (𝓝 ((Real.Gamma (ν + 1))⁻¹ * ((0 : ℝ) / 2) ^ ν)) := by
  have h2 : Tendsto (fun x : ℝ => (x / 2) ^ ν) (𝓝[>] 0) (𝓝 (((0 : ℝ) / 2) ^ ν)) := by
    have hc : ContinuousAt (fun x : ℝ => (x / 2) ^ ν) 0 :=
      (continuousAt_id.div_const 2).rpow_const (Or.inr hν)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ((tendsto_besselJ_re_div ν).mul h2).congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with x hx
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) _
  simp only [besselJr]; rw [div_mul_cancel₀ _ hp.ne']

theorem tendsto_besselWr_zero {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 < μ) :
    Tendsto (besselWr ν μ) (𝓝[>] 0) (𝓝 0) := by
  have hJν := tendsto_besselJr_lim hν
  have hJμ := tendsto_besselJr_zero hμ
  have hJν1 := tendsto_besselJr_zero (μ := ν + 1) (by linarith)
  have hJμ1 := tendsto_besselJr_zero (μ := μ + 1) (by linarith)
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((((hJν.const_mul (ν - μ)).mul hJμ).sub ((hx.mul hJν1).mul hJμ)).add
    ((hx.mul hJν).mul hJμ1))
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with x hx0
  have e1 : besselJrD ν x = ν / x * besselJr ν x - besselJr (ν + 1) x := deriv_besselJ_re ν hx0
  have e2 : besselJrD μ x = μ / x * besselJr μ x - besselJr (μ + 1) x := deriv_besselJ_re μ hx0
  simp only [besselWr, e1, e2]
  field_simp; ring

/-- A continuous function without zeros on `(a, b)` has constant sign there. -/
theorem sign_const_Ioo {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Ioo a b))
    (hne : ∀ x ∈ Ioo a b, f x ≠ 0) : (∀ x ∈ Ioo a b, 0 < f x) ∨ (∀ x ∈ Ioo a b, f x < 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := h
  have hfx' : f x < 0 := lt_of_le_of_ne hfx (hne x hx)
  have hfy' : 0 < f y := lt_of_le_of_ne hfy (hne y hy).symm
  obtain ⟨c, hc', hfc⟩ := isPreconnected_Ioo.intermediate_value hx hy hc ⟨hfx'.le, hfy'.le⟩
  exact hne c hc' hfc

/-- `f(a) = 0`, `f > 0` on `(a, b)` ⇒ `f′(a) ≥ 0`. -/
theorem deriv_nonneg_of_zero_left {f : ℝ → ℝ} {f' a b : ℝ} (h : HasDerivAt f f' a) (ha : f a = 0)
    (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f' := by
  by_contra hneg
  push Not at hneg
  have hs := h.tendsto_slope_zero_right
  obtain ⟨t, ⟨ht0, htb⟩, hts⟩ := ((Filter.eventually_mem_set.2
    (Ioo_mem_nhdsGT (show (0 : ℝ) < b - a by linarith))).and
    (hs.eventually (eventually_lt_nhds hneg))).exists
  have := hpos (a + t) ⟨by linarith, by linarith⟩
  rw [ha, sub_zero, smul_eq_mul] at hts
  have : 0 < t⁻¹ * f (a + t) := mul_pos (inv_pos.2 ht0) this
  linarith

/-- `f(b) = 0`, `f > 0` on `(a, b)` ⇒ `f′(b) ≤ 0`. -/
theorem deriv_nonpos_of_zero_right {f : ℝ → ℝ} {f' a b : ℝ} (h : HasDerivAt f f' b)
    (hb : f b = 0) (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < f x) : f' ≤ 0 := by
  by_contra hp
  push Not at hp
  have hs := h.tendsto_slope_zero_left
  obtain ⟨t, ⟨hta, ht0⟩, hts⟩ := ((Filter.eventually_mem_set.2
    (Ioo_mem_nhdsLT (show a - b < (0 : ℝ) by linarith))).and
    (hs.eventually (eventually_gt_nhds hp))).exists
  have := hpos (b + t) ⟨by linarith, by linarith⟩
  rw [hb, sub_zero, smul_eq_mul] at hts
  have : t⁻¹ * f (b + t) < 0 := mul_neg_of_neg_of_pos (inv_lt_zero.2 ht0) this
  linarith

/-- `f > 0` on `(a, b)`, `f` continuous at `a` ⇒ `f(a) ≥ 0`. -/
theorem nonneg_of_pos_right {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousAt f a) (hab : a < b)
    (hpos : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f a := by
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))) ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx using (hpos x hx).le

theorem nonneg_of_pos_left {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousAt f b) (hab : a < b)
    (hpos : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f b := by
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hpos x hx).le

variable {ν μ : ℝ}

/-- **Sturm**: `J_ν` vanishes strictly between consecutive zeros of `J_μ` (`0 ≤ ν < μ`). -/
theorem sturm_between (hνμ : ν < μ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hJa : besselJr μ a = 0) (hJb : besselJr μ b = 0) (hne : ∀ x ∈ Ioo a b, besselJr μ x ≠ 0)
    (hν : 0 ≤ ν) : ∃ c ∈ Ioo a b, besselJr ν c = 0 := by
  by_contra hno
  push Not at hno
  have hcont : ∀ ρ : ℝ, ContinuousOn (besselJr ρ) (Ioo a b) := fun ρ =>
    (continuousOn_besselJr' ρ).mono fun x hx => mem_Ioi.2 (ha.trans hx.1)
  -- signs
  obtain ⟨σ1, hσ1, hu⟩ : ∃ σ1 : ℝ, σ1 ^ 2 = 1 ∧ ∀ x ∈ Ioo a b, 0 < σ1 * besselJr ν x := by
    rcases sign_const_Ioo (hcont ν) hno with h | h
    · exact ⟨1, by norm_num, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, by norm_num, fun x hx => by have := h x hx; linarith⟩
  obtain ⟨σ2, hσ2, hv⟩ : ∃ σ2 : ℝ, σ2 ^ 2 = 1 ∧ ∀ x ∈ Ioo a b, 0 < σ2 * besselJr μ x := by
    rcases sign_const_Ioo (hcont μ) hne with h | h
    · exact ⟨1, by norm_num, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, by norm_num, fun x hx => by have := h x hx; linarith⟩
  set W := fun x => σ1 * σ2 * besselWr ν μ x
  have hW : ∀ x, 0 < x → HasDerivAt W
      ((ν ^ 2 - μ ^ 2) / x * (σ1 * besselJr ν x) * (σ2 * besselJr μ x)) x := fun x hx =>
    ((hasDerivAt_besselWr ν μ hx).const_mul (σ1 * σ2)).congr_deriv (by ring)
  have hanti : StrictAntiOn W (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b)
      (fun x hx => (hW x (ha.trans_le hx.1)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hW x (ha.trans hx.1)).deriv]
    have h1 : (ν ^ 2 - μ ^ 2) / x < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (ha.trans hx.1)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 (hu x hx)) (hv x hx)
  -- endpoint values
  have hJd : ∀ ρ x, 0 < x → HasDerivAt (fun y => σ2 * besselJr ρ y) (σ2 * besselJrD ρ x) x :=
    fun ρ x hx => (hasDerivAt_besselJr (ν := ρ) hx).const_mul σ2
  have hva : 0 ≤ σ2 * besselJrD μ a :=
    deriv_nonneg_of_zero_left (hJd μ a ha) (by simp [hJa]) hab hv
  have hvb : σ2 * besselJrD μ b ≤ 0 :=
    deriv_nonpos_of_zero_right (hJd μ b (ha.trans hab)) (by simp [hJb]) hab hv
  have hua : 0 ≤ σ1 * besselJr ν a :=
    nonneg_of_pos_right (f := fun x => σ1 * besselJr ν x)
      ((hasDerivAt_besselJr (ν := ν) ha).continuousAt.const_mul σ1) hab hu
  have hub : 0 ≤ σ1 * besselJr ν b :=
    nonneg_of_pos_left (f := fun x => σ1 * besselJr ν x)
      ((hasDerivAt_besselJr (ν := ν) (ha.trans hab)).continuousAt.const_mul σ1) hab hu
  have hWa : W a = -(a * (σ1 * besselJr ν a) * (σ2 * besselJrD μ a)) := by
    simp only [W, besselWr, hJa]; ring
  have hWb : W b = -(b * (σ1 * besselJr ν b) * (σ2 * besselJrD μ b)) := by
    simp only [W, besselWr, hJb]; ring
  have h1 : W a ≤ 0 := by rw [hWa]; have := mul_nonneg (mul_nonneg ha.le hua) hva; linarith
  have h2 : 0 ≤ W b := by
    rw [hWb]; have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha.trans hab).le hub) hvb
    linarith
  have := hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  linarith

/-- **Sturm** at the origin: `J_ν` vanishes in `(0, j_{μ,1})` (`0 ≤ ν < μ`). -/
theorem sturm_first (hν : 0 ≤ ν) (hνμ : ν < μ) :
    ∃ c ∈ Ioo 0 (besselJZero μ 1), besselJr ν c = 0 := by
  have hμ : 0 < μ := by linarith
  set b := besselJZero μ 1
  obtain ⟨hb, hJb⟩ := (dlmf_10_21_i_J hμ.le).1 1 le_rfl
  have hJb' : besselJr μ b = 0 := (besselJ_ofReal_eq_zero_iff hb).1 hJb
  by_contra hno
  push Not at hno
  have hv : ∀ x ∈ Ioo 0 b, 0 < besselJr μ x := fun x hx => besselJr_pos_of_lt hμ.le hx.1 hx.2
  have hu : ∀ x ∈ Ioo 0 b, 0 < besselJr ν x := by
    rcases sign_const_Ioo ((continuousOn_besselJr' ν).mono fun x hx => mem_Ioi.2 hx.1) hno with
      h | h
    · exact h
    · exfalso
      obtain ⟨x, hx, hpos⟩ := ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT hb)).and
        (eventually_besselJr_pos hν)).exists
      have := h x hx; linarith
  have hanti : StrictAntiOn (besselWr ν μ) (Ioc 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 b)
      (fun x hx => (hasDerivAt_besselWr ν μ hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_besselWr ν μ hx.1).deriv]
    have h1 : (ν ^ 2 - μ ^ 2) / x < 0 := div_neg_of_neg_of_pos (by nlinarith) hx.1
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 (hu x hx)) (hv x hx)
  have hb2 : 0 < b / 2 := by linarith
  have hWb : besselWr ν μ b < 0 := by
    have hlt := hanti ⟨hb2, by linarith⟩ ⟨hb, le_rfl⟩ (by linarith)
    have hle : besselWr ν μ (b / 2) ≤ 0 := by
      refine ge_of_tendsto (tendsto_besselWr_zero hν hμ) ?_
      filter_upwards [Ioo_mem_nhdsGT hb2] with y hy
      exact (hanti ⟨hy.1, by linarith [hy.2]⟩ ⟨hb2, by linarith⟩ hy.2).le
    linarith
  have hvb : besselJrD μ b ≤ 0 :=
    deriv_nonpos_of_zero_right (hasDerivAt_besselJr (ν := μ) hb) hJb' hb hv
  have hub : 0 ≤ besselJr ν b :=
    nonneg_of_pos_left (hasDerivAt_besselJr (ν := ν) hb).continuousAt hb hu
  have : besselWr ν μ b = -(b * besselJr ν b * besselJrD μ b) := by
    simp only [besselWr, hJb']; ring
  rw [this] at hWb
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le hub) hvb
  linarith

end sturm

/-- **§10.21(iv)**: `j_{ν,m}` is strictly increasing in `ν ≥ 0`: `j_{ν,m} < j_{μ,m}` for
`0 ≤ ν < μ`, `m ≥ 1`. -/
theorem dlmf_10_21_iv_J {ν μ : ℝ} (hν : 0 ≤ ν) (hνμ : ν < μ) :
    ∀ m : ℕ, 1 ≤ m → besselJZero ν m < besselJZero μ m := by
  have hμ : 0 ≤ μ := by linarith
  obtain ⟨Jν, Jνm, Jνz⟩ := dlmf_10_21_i_J hν
  obtain ⟨Jμ, Jμm, Jμz⟩ := dlmf_10_21_i_J hμ
  -- a zero `c` of `J_ν` is some `j_{ν,k}`
  have idx : ∀ c, 0 < c → besselJr ν c = 0 → ∃ k, 1 ≤ k ∧ c = besselJZero ν k := fun c hc h =>
    Jνz c hc ((besselJ_ofReal_eq_zero_iff hc).2 h)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨c, hc, h0⟩ := sturm_first hν hνμ
    obtain ⟨k, hk, rfl⟩ := idx c hc.1 h0
    exact lt_of_le_of_lt ((le_iff_of_strictMono Jνm le_rfl hk).2 hk) hc.2
  | succ m hm ih =>
    have ha := (Jμ m hm).1
    have hab := lt_succ_of_strictMono Jμm hm
    have hJa := (besselJ_ofReal_eq_zero_iff ha).1 (Jμ m hm).2
    have hJb := (besselJ_ofReal_eq_zero_iff (Jμ (m + 1) (by omega)).1).1 (Jμ (m + 1) (by omega)).2
    have hne : ∀ x ∈ Ioo (besselJZero μ m) (besselJZero μ (m + 1)), besselJr μ x ≠ 0 := by
      intro x hx h
      obtain ⟨k, hk, rfl⟩ := Jμz x (ha.trans hx.1) ((besselJ_ofReal_eq_zero_iff (ha.trans hx.1)).2 h)
      have h1 := (le_iff_of_strictMono Jμm hm hk).1 (le_of_lt hx.1)
      have h2 := (le_iff_of_strictMono Jμm hk (by omega)).1 (le_of_lt hx.2)
      rcases h1.lt_or_eq with h1 | h1
      · have : k = m + 1 := by omega
        subst this; exact lt_irrefl _ hx.2
      · subst h1; exact lt_irrefl _ hx.1
    obtain ⟨c, hc, h0⟩ := sturm_between hνμ ha hab hJa hJb hne hν
    obtain ⟨k, hk, rfl⟩ := idx c (ha.trans hc.1) h0
    have hkm : m + 1 ≤ k := by
      by_contra hcon
      have := (le_iff_of_strictMono Jνm hk hm).2 (by omega)
      linarith [hc.1]
    exact lt_of_le_of_lt ((le_iff_of_strictMono Jνm (by omega) hk).2 hkm) hc.2

end Azurite.DLMF
