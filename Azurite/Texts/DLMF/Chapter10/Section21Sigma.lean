/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Rho
public import Azurite.Texts.DLMF.Chapter10.Section18Phi
public import Azurite.Texts.DLMF.Chapter10.Section18Identities

@[expose] public section

/-!
# DLMF §10.21(i)–(ii): zeros of `𝒞′_ν` through the phase `φ_ν`

`J′_ν(x) + iY′_ν(x) = N_ν(x)e^{iφ_ν(x)}` (10.18.2), `φ_ν(0+) = π/2`, `φ_ν` decreasing on `(0, ν)`
and increasing on `(ν, ∞)` (10.18.8), `φ_ν → ∞`. **`besselSigma ν t`** `= σ_ν(t)` is the point
`x > ν` with `φ_ν(x) = πt + π/2` (`t ≥ 0`; `σ_0(0) = 0`), so `𝒞′_ν(σ_ν(t)) = 0`, and
`j′_{ν,m} = σ_ν(m − 1)`, `y′_{ν,m} = σ_ν(m − ½)` (10.21.9), `φ_ν(j′_{ν,m}) = (m − ½)π`,
`φ_ν(y′_{ν,m}) = mπ` (10.21.13).

That `j′_{ν,m}` is the `m`-th positive zero of `J′_ν` (`ν > 0`, `dlmf_10_21_i_Jd`) needs
`J′_ν > 0` on `(0, ν]` (`besselJrD_pos`): `(xJ′_ν)′ = (ν²/x − x)J_ν > 0` while `J_ν > 0`, and
`xJ′_ν → 0` at `0+`; on the way, `ν < j_{ν,1}`. Then `φ_ν ∈ (−π/2, π/2)` on `(0, ν]`.
(The analogue for `y′_{ν,m}` needs `Y′_ν > 0` on `(0, ν]`, part of 10.21.3: see `Section21Chain`.)

`φ_0 = θ_1 + π` (`besselPhiD_zero_eq`: `N_0 = M_1` by `J′_0 = −J_1`) gives **10.21.1**.
**10.21.10** (second part): `𝒞_ν(σ_ν) = 2/(πσN_ν(σ)) = ((σ² − ν²)/(2σ) dσ/dt)^{−1/2}`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-! ### `J_ν > 0` before `j_{ν,1}`, `J′_ν > 0` on `(0, ν]` -/

section jpos

variable {ν : ℝ}

theorem besselJ_ofReal_eq_zero_iff {x : ℝ} (hx : 0 < x) : besselJ ν x = 0 ↔ besselJr ν x = 0 := by
  constructor
  · intro h; simp [besselJr, h]
  · intro h; exact Complex.ext h (besselJ_ofReal_im ν hx)

theorem continuousOn_besselJr' (ν : ℝ) : ContinuousOn (besselJr ν) (Ioi 0) := fun _ hx =>
  (hasDerivAt_besselJr (ν := ν) hx).continuousAt.continuousWithinAt

theorem continuousOn_besselJrD' (ν : ℝ) : ContinuousOn (besselJrD ν) (Ioi 0) := fun _ hx =>
  (hasDerivAt_besselJrD (ν := ν) hx).continuousAt.continuousWithinAt

theorem besselJZero_one_le (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) : besselJZero ν 1 ≤ besselJZero ν m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact (dlmf_10_21_i_J hν).2.1.monotone (Nat.zero_le k)

theorem eventually_besselJr_pos (hν : 0 ≤ ν) : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < besselJr ν x := by
  have hG : 0 < (Real.Gamma (ν + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))
  filter_upwards [(tendsto_besselJ_re_div ν).eventually (eventually_gt_nhds hG), eventually_pos_nhdsGT]
    with x hr hx
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) _
  have := mul_pos hr hp
  rwa [div_mul_cancel₀ _ hp.ne'] at this

/-- `J_ν > 0` on `(0, j_{ν,1})`. -/
theorem besselJr_pos_of_lt (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) (hxj : x < besselJZero ν 1) :
    0 < besselJr ν x := by
  have hnz : ∀ y, 0 < y → y < besselJZero ν 1 → besselJr ν y ≠ 0 := by
    intro y hy hyj h
    obtain ⟨m, hm, rfl⟩ := (dlmf_10_21_i_J hν).2.2 y hy ((besselJ_ofReal_eq_zero_iff hy).2 h)
    exact absurd (besselJZero_one_le hν hm) (not_le.2 hyj)
  obtain ⟨a, ⟨ha0, hax⟩, ha⟩ : ∃ a, a ∈ Ioo 0 x ∧ 0 < besselJr ν a :=
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT hx)).and (eventually_besselJr_pos hν)).exists
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (besselJr ν) (Icc a x) :=
    (continuousOn_besselJr' ν).mono fun y hy => mem_Ioi.2 (ha0.trans_le hy.1)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hax.le hcont ⟨hle, ha.le⟩
  exact hnz c (ha0.trans_le hc.1) (lt_of_le_of_lt hc.2 hxj) hc0

theorem tendsto_besselJr_zero {μ : ℝ} (hμ : 0 < μ) : Tendsto (besselJr μ) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_besselJ_re_div μ).mul (tendsto_half_rpow hμ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with x hx
  have hp : 0 < (x / 2) ^ μ := Real.rpow_pos_of_pos (by linarith) _
  rw [div_mul_cancel₀ _ hp.ne']; rfl

theorem tendsto_mul_besselJrD (hν : 0 < ν) :
    Tendsto (fun x => x * besselJrD ν x) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_besselJr_zero hν).const_mul ν).sub
    ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul
      (tendsto_besselJr_zero (μ := ν + 1) (by linarith)))
  rw [mul_zero, id, zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with x hx
  simp only [besselJrD, besselJr, id]
  rw [deriv_besselJ_re ν hx]
  push_cast
  field_simp

/-- **`J′_ν > 0` on `(0, ν]`, and `ν < j_{ν,1}`** (`ν > 0`). -/
theorem besselJrD_pos (hν : 0 < ν) :
    ν < besselJZero ν 1 ∧ ∀ x, 0 < x → x ≤ ν → 0 < besselJrD ν x := by
  set j₁ := besselJZero ν 1
  have hj₁ : 0 < j₁ := ((dlmf_10_21_i_J hν.le).1 1 le_rfl).1
  set b := min ν j₁
  have hb : 0 < b := lt_min hν hj₁
  set g := fun x => x * besselJrD ν x
  have hg' : ∀ x, 0 < x → HasDerivAt g ((ν ^ 2 / x - x) * besselJr ν x) x := by
    intro x hx
    have h := (hasDerivAt_id x).mul (hasDerivAt_besselJrD (ν := ν) hx)
    refine h.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hgm : StrictMonoOn g (Ioc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 b) (fun x hx => (hg' x hx.1).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hg' x hx.1).deriv]
    have hxν : x < ν := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hxj : x < j₁ := lt_of_lt_of_le hx.2 (min_le_right _ _)
    have hJ := besselJr_pos_of_lt hν.le hx.1 hxj
    have : 0 < ν ^ 2 / x - x := by
      have h1 : x * x < ν * ν := mul_self_lt_mul_self hx.1.le hxν
      rw [div_sub' hx.1.ne', lt_div_iff₀ hx.1]; nlinarith
    positivity
  have hgpos : ∀ x, 0 < x → x ≤ b → 0 < g x := by
    intro x hx hxb
    have hx2 : 0 < x / 2 := by linarith
    have hlt := hgm ⟨hx2, by linarith⟩ ⟨hx, hxb⟩ (by linarith)
    have hle : 0 ≤ g (x / 2) := by
      refine le_of_tendsto (tendsto_mul_besselJrD hν) ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with y hy
      exact (hgm ⟨hy.1, by linarith [hy.2]⟩ ⟨hx2, by linarith⟩ hy.2).le
    linarith
  have hdpos : ∀ x, 0 < x → x ≤ b → 0 < besselJrD ν x := by
    intro x hx hxb
    have := hgpos x hx hxb
    simp only [g] at this
    exact pos_of_mul_pos_right this hx.le
  have hνj : ν < j₁ := by
    by_contra h
    push Not at h
    have hbj : b = j₁ := min_eq_right h
    have hJm : StrictMonoOn (besselJr ν) (Ioc 0 j₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 j₁)
        ((continuousOn_besselJr' ν).mono fun y hy => hy.1) fun x hx => ?_
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_besselJr (ν := ν) hx.1).deriv]
      exact hdpos x hx.1 (by rw [hbj]; exact hx.2.le)
    have h1 := hJm ⟨by linarith, by linarith⟩ ⟨hj₁, le_rfl⟩ (by linarith : j₁ / 2 < j₁)
    have h2 := besselJr_pos_of_lt hν.le (by linarith : 0 < j₁ / 2) (by linarith)
    have h3 : besselJr ν j₁ = 0 :=
      (besselJ_ofReal_eq_zero_iff hj₁).1 ((dlmf_10_21_i_J hν.le).1 1 le_rfl).2
    linarith
  refine ⟨hνj, fun x hx hxν => hdpos x hx (le_min hxν (le_trans hxν hνj.le))⟩

end jpos

/-! ### `φ_ν` -/

section phi

variable {ν : ℝ}

theorem continuousOn_besselPhiD' (hν : 0 ≤ ν) : ContinuousOn (besselPhiD ν) (Ioi 0) := fun _ hx =>
  (hasDerivAt_besselPhiD hν hx).continuousAt.continuousWithinAt

theorem tendsto_besselPhiD_atTop (hν : 0 ≤ ν) : Tendsto (besselPhiD ν) atTop atTop :=
  ((besselPhiD_expansion hν).1.add_atTop tendsto_id).congr fun _x => sub_add_cancel _ _

theorem strictMonoOn_besselPhiD (hν : 0 ≤ ν) : StrictMonoOn (besselPhiD ν) (Ioi ν) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi ν)
    ((continuousOn_besselPhiD' hν).mono fun y hy => mem_Ioi.2 (lt_of_le_of_lt hν hy)) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := lt_of_le_of_lt hν hx
  rw [(hasDerivAt_besselPhiD hν hx0).deriv]
  have hN := besselN_pos ν hx0
  have : 0 < x ^ 2 - ν ^ 2 := by nlinarith [mem_Ioi.1 hx]
  have := Real.pi_pos
  positivity

theorem strictAntiOn_besselPhiD (hν : 0 ≤ ν) : StrictAntiOn (besselPhiD ν) (Ioc 0 ν) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 ν)
    ((continuousOn_besselPhiD' hν).mono fun y hy => hy.1) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_besselPhiD hν hx.1).deriv]
  have hN := besselN_pos ν hx.1
  have h1 : x ^ 2 - ν ^ 2 < 0 := by nlinarith [hx.1, hx.2]
  have h2 : 0 < π * x ^ 3 * besselN ν x ^ 2 := by have := Real.pi_pos; have := hx.1; positivity
  exact div_neg_of_neg_of_pos (by linarith) h2

/-- `φ_ν < π/2` on `(0, ν]`. -/
theorem besselPhiD_lt_pi_div_two (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) (hxν : x ≤ ν) :
    besselPhiD ν x < π / 2 := by
  have hx2 : 0 < x / 2 := by linarith
  have hlt := strictAntiOn_besselPhiD hν ⟨hx2, by linarith⟩ ⟨hx, hxν⟩ (by linarith)
  have hle : besselPhiD ν (x / 2) ≤ π / 2 := by
    refine ge_of_tendsto (dlmf_10_18_3 hν).2 ?_
    filter_upwards [Ioo_mem_nhdsGT hx2] with y hy
    exact (strictAntiOn_besselPhiD hν ⟨hy.1, by linarith [hy.2]⟩ ⟨hx2, by linarith⟩ hy.2).le
  linarith

/-- `φ_ν > −π/2` on `(0, ν]` (`ν > 0`), since `J′_ν > 0` there. -/
theorem neg_pi_div_two_lt_besselPhiD (hν : 0 < ν) {x : ℝ} (hx : 0 < x) (hxν : x ≤ ν) :
    -(π / 2) < besselPhiD ν x := by
  by_contra hle
  push Not at hle
  obtain ⟨a, ⟨ha0, hax⟩, ha⟩ : ∃ a, a ∈ Ioo 0 x ∧ -(π / 2) < besselPhiD ν a :=
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT hx)).and
      ((dlmf_10_18_3 hν.le).2.eventually (eventually_gt_nhds (by linarith [Real.pi_pos])))).exists
  have hcont : ContinuousOn (besselPhiD ν) (Icc a x) :=
    (continuousOn_besselPhiD' hν.le).mono fun y hy => mem_Ioi.2 (ha0.trans_le hy.1)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hax.le hcont ⟨hle, ha.le⟩
  have hc0' : 0 < c := ha0.trans_le hc.1
  have hpos := (besselJrD_pos hν).2 c hc0' (hc.2.trans hxν)
  have hJ := congrArg Complex.re (dlmf_10_18_5 hν.le hc0').1
  rw [hc0, Real.cos_neg, Real.cos_pi_div_two, mul_zero, ofReal_re] at hJ
  exact hpos.ne' hJ

theorem exists_besselPhiD_eq (hν : 0 ≤ ν) {c : ℝ}
    (hc : (0 < ν ∧ π / 2 ≤ c) ∨ (ν = 0 ∧ π / 2 < c)) : ∃ x, ν < x ∧ besselPhiD ν x = c := by
  obtain ⟨a, hνa, hac⟩ : ∃ a, ν < a ∧ besselPhiD ν a < c := by
    rcases hc with ⟨hν0, hc⟩ | ⟨rfl, hc⟩
    · have hlt : besselPhiD ν ν < c := (besselPhiD_lt_pi_div_two hν hν0 le_rfl).trans_le hc
      have hca : ContinuousAt (besselPhiD ν) ν := (hasDerivAt_besselPhiD hν hν0).continuousAt
      obtain ⟨a, ha, hac⟩ := ((Filter.eventually_mem_set.2 (self_mem_nhdsWithin : Ioi ν ∈ 𝓝[>] ν)).and
        ((hca.eventually (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨a, mem_Ioi.1 ha, hac⟩
    · exact (eventually_pos_nhdsGT.and ((dlmf_10_18_3 le_rfl).2.eventually
        (eventually_lt_nhds hc))).exists
  obtain ⟨b, hab, hcb⟩ : ∃ b, a ≤ b ∧ c < besselPhiD ν b :=
    ((eventually_ge_atTop a).and
      ((tendsto_besselPhiD_atTop hν).eventually (eventually_gt_atTop c))).exists
  have hcont : ContinuousOn (besselPhiD ν) (Icc a b) :=
    (continuousOn_besselPhiD' hν).mono fun y hy => mem_Ioi.2 (by linarith [hy.1])
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc hab hcont ⟨hac.le, hcb.le⟩
  exact ⟨x, lt_of_lt_of_le hνa hx.1, hxc⟩

end phi

/-! ### `σ_ν(t)` -/

/-- The admissible `(ν, t)`: `ν > 0, t ≥ 0` or `ν = 0, t > 0`. -/
def SigmaAdm (ν t : ℝ) : Prop := (0 < ν ∧ 0 ≤ t) ∨ (ν = 0 ∧ 0 < t)

theorem sigmaAdm_c {ν t : ℝ} (h : SigmaAdm ν t) :
    (0 < ν ∧ π / 2 ≤ π * t + π / 2) ∨ (ν = 0 ∧ π / 2 < π * t + π / 2) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by have := mul_nonneg Real.pi_pos.le h2; linarith⟩
  · exact Or.inr ⟨h1, by have := mul_pos Real.pi_pos h2; linarith⟩

theorem sigmaAdm_nonneg {ν t : ℝ} (h : SigmaAdm ν t) : 0 ≤ ν := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1.le
  · exact le_of_eq h1.symm

open Classical in
/-- `σ_ν(t)`: the `x > ν` with `φ_ν(x) = πt + π/2` (`t ≥ 0`, `ν ≥ 0`); `σ_0(0) = 0`. -/
noncomputable def besselSigma (ν t : ℝ) : ℝ :=
  if h : SigmaAdm ν t then
    Classical.choose (exists_besselPhiD_eq (sigmaAdm_nonneg h) (sigmaAdm_c h))
  else 0

section sigma

variable {ν : ℝ}

theorem besselSigma_spec {t : ℝ} (h : SigmaAdm ν t) :
    ν < besselSigma ν t ∧ besselPhiD ν (besselSigma ν t) = π * t + π / 2 := by
  rw [besselSigma, dite_eq_left h]
  exact Classical.choose_spec (exists_besselPhiD_eq (sigmaAdm_nonneg h) (sigmaAdm_c h))

theorem besselSigma_pos {t : ℝ} (h : SigmaAdm ν t) : 0 < besselSigma ν t :=
  lt_of_le_of_lt (sigmaAdm_nonneg h) (besselSigma_spec h).1

theorem besselSigma_eq_iff {t x : ℝ} (h : SigmaAdm ν t) (hx : ν < x) :
    besselSigma ν t = x ↔ besselPhiD ν x = π * t + π / 2 := by
  obtain ⟨h0, h1⟩ := besselSigma_spec h
  constructor
  · rintro rfl; exact h1
  · intro h2
    exact (strictMonoOn_besselPhiD (sigmaAdm_nonneg h)).injOn (mem_Ioi.2 h0) (mem_Ioi.2 hx)
      (h1.trans h2.symm)

theorem besselSigma_lt {s t : ℝ} (hs : SigmaAdm ν s) (ht : SigmaAdm ν t) (hst : s < t) :
    besselSigma ν s < besselSigma ν t := by
  obtain ⟨hs1, hs2⟩ := besselSigma_spec hs
  obtain ⟨ht1, ht2⟩ := besselSigma_spec ht
  refine ((strictMonoOn_besselPhiD (sigmaAdm_nonneg hs)).lt_iff_lt (mem_Ioi.2 hs1)
    (mem_Ioi.2 ht1)).1 ?_
  rw [hs2, ht2]; have := mul_lt_mul_of_pos_left hst Real.pi_pos; linarith

end sigma

/-! ### `φ_0 = θ_1 + π` and 10.21.1 -/

theorem besselN_zero_eq {t : ℝ} (ht : 0 < t) : besselN 0 t = besselM 1 t := by
  have hs := ofReal_mem_slitPlane_pos ht
  rw [besselN, besselM, ofReal_zero, ofReal_one, (dlmf_10_6_3 hs).1, (dlmf_10_6_3 hs).2.1]
  simp [neg_re]

theorem besselPhiD_zero_eq {x : ℝ} (_hx : 0 < x) : besselPhiD 0 x = besselTheta 1 x + π := by
  rw [besselPhiD, besselTheta]
  have : ∫ t in Ioc 0 x, 2 * (t ^ 2 - (0 : ℝ) ^ 2) / (π * t ^ 3 * besselN 0 t ^ 2) =
      ∫ t in Ioc 0 x, 2 / (π * t * besselM 1 t ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := ht.1
    rw [besselN_zero_eq ht0, show t ^ 2 - (0 : ℝ) ^ 2 = t ^ 2 by ring]
    have := Real.pi_pos
    have := besselM_pos 1 ht0
    field_simp
  rw [this]; ring

/-! ### `j′_{ν,m}`, `y′_{ν,m}` -/

/-- `j′_{ν,m} = σ_ν(m − 1)` (10.21.9; `j′_{0,1} = 0`). -/
noncomputable def besselJdZero (ν : ℝ) (m : ℕ) : ℝ := besselSigma ν (m - 1)

/-- `y′_{ν,m} = σ_ν(m − ½)` (10.21.9). -/
noncomputable def besselYdZero (ν : ℝ) (m : ℕ) : ℝ := besselSigma ν (m - 1 / 2)

/-- **DLMF 10.21.7** (second part) and **10.21.9**. -/
theorem dlmf_10_21_9 (ν : ℝ) (m : ℕ) :
    besselSigma ν 0 = besselJdZero ν 1 ∧ besselJdZero ν m = besselSigma ν (m - 1) ∧
      besselYdZero ν m = besselSigma ν (m - 1 / 2) :=
  ⟨by simp [besselJdZero], rfl, rfl⟩

theorem cylinderCt_re_ofReal (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    cylinderCt ν t x = ((besselJr ν x * Real.cos (π * t) + besselYr ν x * Real.sin (π * t) : ℝ) : ℂ) := by
  rw [dlmf_10_21_4]
  apply Complex.ext <;> simp [besselJr, besselYr, besselJ_ofReal_im ν hx, besselY_ofReal_im ν hx]

theorem hasDerivAt_cylinderCt_ofReal (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cylinderCt ν t)
      (deriv (besselJ ν) x * Real.cos (π * t) + deriv (besselY ν) x * Real.sin (π * t)) x := by
  have h := ((hasDerivAt_besselJ_ofReal ν hx).mul_const (Real.cos (π * t) : ℂ)).add
    ((hasDerivAt_besselY_ofReal ν hx).mul_const (Real.sin (π * t) : ℂ))
  convert h using 1
  funext z; rw [dlmf_10_21_4]; rfl

/-- `𝒞′_ν(x) = N_ν(x)cos(φ_ν(x) − πt)`. -/
theorem deriv_cylinderCt_ofReal {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (cylinderCt ν t) x = ((besselN ν x * Real.cos (besselPhiD ν x - π * t) : ℝ) : ℂ) := by
  rw [(hasDerivAt_cylinderCt_ofReal ν t hx).deriv, (dlmf_10_18_5 hν hx).1, (dlmf_10_18_5 hν hx).2,
    Real.cos_sub]
  push_cast; ring

/-- `𝒞′_ν(σ_ν(t)) = 0`. -/
theorem deriv_cylinderCt_besselSigma {ν t : ℝ} (h : SigmaAdm ν t) :
    deriv (cylinderCt ν t) (besselSigma ν t) = 0 := by
  rw [deriv_cylinderCt_ofReal (sigmaAdm_nonneg h) t (besselSigma_pos h), (besselSigma_spec h).2,
    show π * t + π / 2 - π * t = π / 2 by ring, Real.cos_pi_div_two, mul_zero, ofReal_zero]

/-- **`j′_{ν,m}` is the `m`-th positive zero of `J′_ν`** (`ν > 0`), and `ν < j′_{ν,1}`. -/
theorem dlmf_10_21_i_Jd {ν : ℝ} (hν : 0 < ν) :
    (∀ m : ℕ, 1 ≤ m → 0 < besselJdZero ν m ∧ deriv (besselJ ν) (besselJdZero ν m) = 0) ∧
      StrictMono (fun m : ℕ => besselJdZero ν (m + 1)) ∧
      (∀ x : ℝ, 0 < x → deriv (besselJ ν) x = 0 → ∃ m : ℕ, 1 ≤ m ∧ x = besselJdZero ν m) ∧
      ν < besselJdZero ν 1 := by
  have hadm : ∀ m : ℕ, 1 ≤ m → SigmaAdm ν (m - 1) := fun m hm =>
    Or.inl ⟨hν, by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                   linarith⟩
  refine ⟨fun m hm => ⟨besselSigma_pos (hadm m hm), ?_⟩, fun a b hab => ?_, fun x hx h => ?_, ?_⟩
  · rw [besselJdZero, (dlmf_10_18_5 hν.le (besselSigma_pos (hadm m hm))).1,
      (besselSigma_spec (hadm m hm)).2]
    have hc : Real.cos (π * (m - 1) + π / 2) = 0 := by
      rw [Real.cos_eq_zero_iff]; exact ⟨m - 1, by push_cast; ring⟩
    rw [hc, mul_zero, ofReal_zero]
  · simp only [besselJdZero]
    refine besselSigma_lt (hadm _ (by omega)) (hadm _ (by omega)) ?_
    have : (a : ℝ) < b := by exact_mod_cast hab
    push_cast; linarith
  · have hJ := (dlmf_10_18_5 hν.le hx).1
    rw [h] at hJ
    have hN := besselN_pos ν hx
    have hcos : Real.cos (besselPhiD ν x) = 0 := by
      have := congrArg Complex.re hJ
      simp only [zero_re, ofReal_re] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hN.ne'
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hcos
    rcases le_or_gt x ν with hxν | hxν
    · exfalso
      have h1 := besselPhiD_lt_pi_div_two hν.le hx hxν
      have h2 := neg_pi_div_two_lt_besselPhiD hν hx hxν
      rw [hk] at h1 h2
      have h1' : ((2 * k + 1 : ℤ) : ℝ) < 1 := by
        push_cast; nlinarith [Real.pi_pos]
      have h2' : (-1 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
        push_cast; nlinarith [Real.pi_pos]
      have a1 : 2 * k + 1 < 1 := by exact_mod_cast h1'
      have a2 : -1 < 2 * k + 1 := by exact_mod_cast h2'
      omega
    · have hφν := neg_pi_div_two_lt_besselPhiD hν hν le_rfl
      have hmono := strictMonoOn_besselPhiD hν.le
      have hφx : besselPhiD ν ν < besselPhiD ν x := by
        have hν2 : ν < (ν + x) / 2 := by linarith
        have e1 := hmono (mem_Ioi.2 hν2) (mem_Ioi.2 hxν) (by linarith)
        have e2 : besselPhiD ν ν ≤ besselPhiD ν ((ν + x) / 2) := by
          have hca : ContinuousWithinAt (besselPhiD ν) (Ioi ν) ν :=
            (hasDerivAt_besselPhiD hν.le hν).continuousAt.continuousWithinAt
          refine le_of_tendsto hca ?_
          filter_upwards [Ioo_mem_nhdsGT hν2] with y hy
          exact (hmono (mem_Ioi.2 hy.1) (mem_Ioi.2 hν2) hy.2).le
        linarith
      have hk0 : 0 ≤ k := by
        have h2' : (-1 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
          push_cast; rw [hk] at hφx; nlinarith [Real.pi_pos]
        have : -1 < 2 * k + 1 := by exact_mod_cast h2'
        omega
      refine ⟨k.toNat + 1, by omega, ?_⟩
      have hadm' := hadm (k.toNat + 1) (by omega)
      refine ((besselSigma_eq_iff hadm' hxν).2 ?_).symm
      rw [hk]
      have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
      push_cast; rw [this]; ring
  · exact (besselSigma_spec (hadm 1 le_rfl)).1

/-- `Y′_ν(y′_{ν,m}) = 0`, `y′_{ν,m}` strictly increasing, `ν < y′_{ν,m}` (`ν ≥ 0`, `m ≥ 1`). That
these are all the positive zeros of `Y′_ν` is `dlmf_10_21_i_Yd` (with 10.21.3). -/
theorem besselYdZero_spec {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ m : ℕ, 1 ≤ m → ν < besselYdZero ν m ∧ deriv (besselY ν) (besselYdZero ν m) = 0) ∧
      StrictMono (fun m : ℕ => besselYdZero ν (m + 1)) := by
  have hadm : ∀ m : ℕ, 1 ≤ m → SigmaAdm ν (m - 1 / 2) := by
    intro m hm
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases hν.lt_or_eq with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h.symm, by linarith⟩
  refine ⟨fun m hm => ⟨(besselSigma_spec (hadm m hm)).1, ?_⟩, fun a b hab => ?_⟩
  · have hx := besselSigma_pos (hadm m hm)
    rw [besselYdZero, (dlmf_10_18_5 hν hx).2, (besselSigma_spec (hadm m hm)).2]
    have hs : Real.sin (π * (m - 1 / 2) + π / 2) = 0 := by
      rw [show π * (m - 1 / 2) + π / 2 = (m : ℤ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi m
    rw [hs, mul_zero, ofReal_zero]
  · simp only [besselYdZero]
    refine besselSigma_lt (hadm _ (by omega)) (hadm _ (by omega)) ?_
    have : (a : ℝ) < b := by exact_mod_cast hab
    push_cast; linarith

/-- **DLMF 10.21.1**: `j′_{0,1} = 0`, `j′_{0,m} = j_{1,m−1}` (`m ≥ 2`). -/
theorem dlmf_10_21_1 :
    besselJdZero 0 1 = 0 ∧ ∀ m : ℕ, 2 ≤ m → besselJdZero 0 m = besselJZero 1 (m - 1) := by
  refine ⟨?_, fun m hm => ?_⟩
  · rw [besselJdZero, besselSigma, dite_eq_right]
    rintro (⟨h, -⟩ | ⟨-, h⟩) <;> simp at h
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hadm : SigmaAdm 0 ((m : ℝ) - 1) := Or.inr ⟨rfl, by linarith⟩
    obtain ⟨hσ, hφ⟩ := besselSigma_spec hadm
    rw [besselJZero, besselJdZero]
    have hc : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
    refine ((besselRho_eq_iff zero_le_one (by linarith) hσ).2 ?_).symm
    rw [besselPhiD_zero_eq hσ] at hφ
    linarith

/-- **DLMF 10.21.13**: `φ_ν(j′_{ν,m}) = (m − ½)π`, `φ_ν(y′_{ν,m}) = mπ` (`ν > 0`, `m ≥ 1`;
for `ν = 0` the second holds for all `m ≥ 1`, the first for `m ≥ 2`). -/
theorem dlmf_10_21_13 {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 1 ≤ m) :
    besselPhiD ν (besselJdZero ν m) = (m - 1 / 2) * π ∧
      besselPhiD ν (besselYdZero ν m) = m * π := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [besselJdZero, besselYdZero, (besselSigma_spec (Or.inl ⟨hν, by linarith⟩)).2,
    (besselSigma_spec (Or.inl ⟨hν, by linarith⟩)).2]
  constructor <;> ring

/-! ### 10.21.10 for `σ_ν` -/

/-- `𝒞_ν(σ_ν(t)) = 2/(πσN_ν(σ))`. -/
theorem cylinderCt_besselSigma {ν t : ℝ} (h : SigmaAdm ν t) :
    cylinderCt ν t (besselSigma ν t) =
      ((2 / (π * besselSigma ν t * besselN ν (besselSigma ν t)) : ℝ) : ℂ) := by
  have hν := sigmaAdm_nonneg h
  have hx := besselSigma_pos h
  set σ := besselSigma ν t
  have hφ := (besselSigma_spec h).2
  have hJ := congrArg Complex.re (dlmf_10_18_5 hν hx).1
  have hY := congrArg Complex.re (dlmf_10_18_5 hν hx).2
  simp only [ofReal_re] at hJ hY
  change besselJrD ν σ = _ at hJ
  change besselYrD ν σ = _ at hY
  rw [hφ, Real.cos_add_pi_div_two] at hJ
  rw [hφ, Real.sin_add_pi_div_two] at hY
  have hW := besselJr_wronskian (ν := ν) hx
  rw [hJ, hY] at hW
  rw [cylinderCt_re_ofReal ν t hx]
  congr 1
  have hN := besselN_pos ν hx
  have := Real.pi_pos
  field_simp
  field_simp at hW
  linear_combination hW

theorem exists_besselSigma_eq {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : besselSigma ν 0 < x) :
    ∃ t, 0 < t ∧ besselSigma ν t = x := by
  have hνx : ν < x := by
    rcases hν.lt_or_eq with h | h
    · exact lt_trans (besselSigma_spec (Or.inl ⟨h, le_rfl⟩)).1 hx
    · rw [← h]
      have : besselSigma 0 0 = 0 := by
        rw [besselSigma, dite_eq_right]; rintro (⟨h, -⟩ | ⟨-, h⟩) <;> simp at h
      rw [← h, this] at hx; exact hx
  have hφ : π / 2 < besselPhiD ν x := by
    rcases hν.lt_or_eq with h | h
    · have h0 := besselSigma_spec (Or.inl ⟨h, le_rfl⟩)
      have := strictMonoOn_besselPhiD hν (mem_Ioi.2 h0.1) (mem_Ioi.2 hνx) hx
      rw [h0.2] at this; linarith
    · subst h
      rw [besselPhiD_zero_eq hνx]
      linarith [neg_pi_div_two_lt_besselTheta zero_le_one hνx]
  have ht : 0 < (besselPhiD ν x - π / 2) / π := div_pos (by linarith) Real.pi_pos
  have hadm : SigmaAdm ν ((besselPhiD ν x - π / 2) / π) := by
    rcases hν.lt_or_eq with h | h
    · exact Or.inl ⟨h, ht.le⟩
    · exact Or.inr ⟨h.symm, ht⟩
  refine ⟨_, ht, (besselSigma_eq_iff hadm hνx).2 ?_⟩
  field_simp; ring

theorem sigmaAdm_of_pos {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) : SigmaAdm ν t := by
  rcases hν.lt_or_eq with h | h
  · exact Or.inl ⟨h, ht.le⟩
  · exact Or.inr ⟨h.symm, ht⟩

theorem besselSigma_zero_lt {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    besselSigma ν 0 < besselSigma ν t := by
  rcases hν.lt_or_eq with h | h
  · exact besselSigma_lt (Or.inl ⟨h, le_rfl⟩) (sigmaAdm_of_pos hν ht) ht
  · have : besselSigma ν 0 = 0 := by
      rw [besselSigma, dite_eq_right]; rintro (⟨h', -⟩ | ⟨-, h'⟩) <;> simp_all
    rw [this]; exact besselSigma_pos (sigmaAdm_of_pos hν ht)

theorem strictMonoOn_besselSigma {ν : ℝ} (hν : 0 ≤ ν) : StrictMonoOn (besselSigma ν) (Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 ≤ s := hs
  rcases hs'.lt_or_eq with hs0 | hs0
  · exact besselSigma_lt (sigmaAdm_of_pos hν hs0) (sigmaAdm_of_pos hν (hs0.trans hst)) hst
  · rw [← hs0]; exact besselSigma_zero_lt hν (hs0 ▸ hst)

/-- `σ_ν` is continuous on `[0, ∞)`. -/
theorem continuousOn_besselSigma {ν : ℝ} (hν : 0 ≤ ν) : ContinuousOn (besselSigma ν) (Ici 0) := by
  intro t₀ ht₀
  have hmono := (strictMonoOn_besselSigma hν).monotoneOn
  rcases (show (0 : ℝ) ≤ t₀ from ht₀).lt_or_eq with h | h
  · have h0 := besselSigma_zero_lt hν h
    refine (continuousAt_of_monotoneOn_of_exists_between (s := Ioi 0)
      (hmono.mono Ioi_subset_Ici_self) (Ioi_mem_nhds h) (fun b hb => ?_)
      (fun b hb => ?_)).continuousWithinAt
    · have hm : max b (besselSigma ν 0) < besselSigma ν t₀ := max_lt hb h0
      obtain ⟨c, hc, hcx⟩ := exists_besselSigma_eq hν
        (show besselSigma ν 0 < (max b (besselSigma ν 0) + besselSigma ν t₀) / 2 by
          linarith [le_max_right b (besselSigma ν 0)])
      refine ⟨c, hc, ?_⟩
      rw [hcx]; constructor <;> linarith [le_max_left b (besselSigma ν 0)]
    · obtain ⟨c, hc, hcx⟩ := exists_besselSigma_eq hν
        (show besselSigma ν 0 < (besselSigma ν t₀ + b) / 2 by linarith)
      refine ⟨c, hc, ?_⟩
      rw [hcx]; constructor <;> linarith
  · subst h
    refine continuousWithinAt_right_of_monotoneOn_of_exists_between hmono self_mem_nhdsWithin
      fun b hb => ?_
    obtain ⟨c, hc, hcx⟩ := exists_besselSigma_eq hν
      (show besselSigma ν 0 < (besselSigma ν 0 + b) / 2 by linarith)
    exact ⟨c, mem_Ici.2 hc.le, by rw [hcx]; constructor <;> linarith⟩

/-- `dσ_ν/dt = π²σ³N_ν(σ)²/(2(σ² − ν²))` (`t > 0`). -/
theorem hasDerivAt_besselSigma {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselSigma ν)
      (π ^ 2 * besselSigma ν t ^ 3 * besselN ν (besselSigma ν t) ^ 2 /
        (2 * (besselSigma ν t ^ 2 - ν ^ 2))) t := by
  have hadm := sigmaAdm_of_pos hν ht
  obtain ⟨hνσ, hφ⟩ := besselSigma_spec hadm
  have hσ := besselSigma_pos hadm
  set σ := besselSigma ν t
  have hN := besselN_pos ν hσ
  have hd : 0 < σ ^ 2 - ν ^ 2 := by nlinarith
  have hf : HasDerivAt (fun x => (besselPhiD ν x - π / 2) / π)
      (2 * (σ ^ 2 - ν ^ 2) / (π * σ ^ 3 * besselN ν σ ^ 2) / π) σ :=
    ((hasDerivAt_besselPhiD hν hσ).sub_const _).div_const _
  have hg : ContinuousAt (besselSigma ν) t :=
    (continuousOn_besselSigma hν).continuousAt (Ici_mem_nhds ht)
  have hfg : ∀ᶠ s in 𝓝 t, (besselPhiD ν (besselSigma ν s) - π / 2) / π = s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(besselSigma_spec (sigmaAdm_of_pos hν hs)).2]; field_simp; ring
  have hne : 2 * (σ ^ 2 - ν ^ 2) / (π * σ ^ 3 * besselN ν σ ^ 2) / π ≠ 0 := by
    have := Real.pi_pos; positivity
  convert HasDerivAt.of_local_left_inverse hg hf hne hfg using 1
  field_simp

/-- **DLMF 10.21.10** (for `σ_ν`): `𝒞_ν(σ_ν) = ((σ_ν² − ν²)/(2σ_ν) dσ_ν/dt)^{−1/2}` (`t > 0`). -/
theorem dlmf_10_21_10_sigma {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    cylinderCt ν t (besselSigma ν t) =
      ((((besselSigma ν t ^ 2 - ν ^ 2) / (2 * besselSigma ν t) * deriv (besselSigma ν) t) ^
        (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hadm := sigmaAdm_of_pos hν ht
  rw [cylinderCt_besselSigma hadm, (hasDerivAt_besselSigma hν ht).deriv]
  obtain ⟨hνσ, -⟩ := besselSigma_spec hadm
  have hσ := besselSigma_pos hadm
  set σ := besselSigma ν t
  have hN := besselN_pos ν hσ
  have hd : 0 < σ ^ 2 - ν ^ 2 := by nlinarith
  congr 1
  have hsq : (σ ^ 2 - ν ^ 2) / (2 * σ) *
      (π ^ 2 * σ ^ 3 * besselN ν σ ^ 2 / (2 * (σ ^ 2 - ν ^ 2))) = (π * σ * besselN ν σ / 2) ^ 2 := by
    field_simp
  have hp : 0 < π * σ * besselN ν σ / 2 := by have := Real.pi_pos; positivity
  rw [hsq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp.le]
  field_simp

end Azurite.DLMF
