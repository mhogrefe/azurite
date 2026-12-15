/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18Sym

@[expose] public section

/-!
# DLMF §8.18(iv): the general case — `ζ` and `h₀` (8.18.15–8.18.17)

With `μ = b/a > 0` and `x₀ = a/(a + b) = 1/(1 + μ)`:

* `genPhi μ ζ = μ ln ζ − ζ` (maximal at `ζ = μ`) and
  `genR μ x = ln x + μ ln(1 − x) + (1 + μ) ln(1 + μ) − μ` (maximal at `x = x₀`) have the same
  maximum `μ ln μ − μ`; for `x ∈ (0, 1)` the equation 8.18.15 `genPhi μ ζ = genR μ x` with
  `(ζ − μ)/(x₀ − x) > 0` has exactly one solution `genZeta μ x` (**`dlmf_8_18_15`**).
* `genH0 μ x = μ (1/(ζ − μ) − (1 + μ)^{−3/2}/(x₀ − x))` (8.18.16) and its limiting value
  `(1/3)((1 − μ)/√(1 + μ) − 1)` at `x = x₀` (**`dlmf_8_18_17`**).
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

noncomputable def genPhi (μ ζ : ℝ) : ℝ := μ * Real.log ζ - ζ
noncomputable def genR (μ x : ℝ) : ℝ :=
  Real.log x + μ * Real.log (1 - x) + (1 + μ) * Real.log (1 + μ) - μ
noncomputable def genX0 (μ : ℝ) : ℝ := 1 / (1 + μ)

/-- The defining property of `ζ` in 8.18.15. -/
def GenZetaSpec (μ x ζ : ℝ) : Prop :=
  0 < ζ ∧ genPhi μ ζ = genR μ x ∧ (x ≠ genX0 μ → 0 < (ζ - μ) / (genX0 μ - x))

theorem genX0_mem {μ : ℝ} (hμ : 0 < μ) : genX0 μ ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold genX0; positivity, by unfold genX0; rw [div_lt_one (by linarith)]; linarith⟩

theorem genR_x0 {μ : ℝ} (hμ : 0 < μ) : genR μ (genX0 μ) = genPhi μ μ := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  unfold genR genPhi genX0
  rw [show 1 - 1 / (1 + μ) = μ / (1 + μ) by field_simp; ring, one_div, Real.log_inv,
    Real.log_div hμ.ne' h1.ne']
  ring

theorem genR_le {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    genR μ x ≤ genPhi μ μ ∧ (x ≠ genX0 μ → genR μ x < genPhi μ μ) := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have key : genR μ x - genPhi μ μ = Real.log (x * (1 + μ)) + μ * Real.log ((1 - x) * (1 + μ) / μ) := by
    unfold genR genPhi
    rw [Real.log_mul hx.1.ne' h1.ne', Real.log_div (mul_pos hx1 h1).ne' hμ.ne',
      Real.log_mul hx1.ne' h1.ne']
    ring
  have hlin : x * (1 + μ) - 1 + μ * ((1 - x) * (1 + μ) / μ - 1) = 0 := by field_simp; ring
  have a1 := Real.log_le_sub_one_of_pos (mul_pos hx.1 h1)
  have a2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx1 h1) hμ)
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left a2 hμ.le], fun hne => ?_⟩
  have hne' : x * (1 + μ) ≠ 1 := by
    intro h; apply hne; unfold genX0; field_simp; linarith
  have a1' := Real.log_lt_sub_one_of_pos (mul_pos hx.1 h1) hne'
  nlinarith [mul_le_mul_of_nonneg_left a2 hμ.le]

theorem hasDerivAt_genPhi (μ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (genPhi μ) (μ / ζ - 1) ζ := by
  have := ((Real.hasDerivAt_log hζ.ne').const_mul μ).sub (hasDerivAt_id ζ)
  refine this.congr_deriv ?_
  field_simp

theorem genPhi_strictMonoOn {μ : ℝ} (_hμ : 0 < μ) : StrictMonoOn (genPhi μ) (Ioc 0 μ) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 μ)
    (fun _ hζ => (hasDerivAt_genPhi μ hζ.1).continuousAt.continuousWithinAt) fun ζ hζ => ?_
  rw [interior_Ioc] at hζ
  rw [(hasDerivAt_genPhi μ hζ.1).deriv, sub_pos, one_lt_div hζ.1]; exact hζ.2

theorem genPhi_strictAntiOn {μ : ℝ} (hμ : 0 < μ) : StrictAntiOn (genPhi μ) (Ici μ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici μ)
    (fun ζ hζ => (hasDerivAt_genPhi μ (lt_of_lt_of_le hμ hζ)).continuousAt.continuousWithinAt)
    fun ζ hζ => ?_
  rw [interior_Ici] at hζ
  have hζ0 : 0 < ζ := lt_trans hμ hζ
  rw [(hasDerivAt_genPhi μ hζ0).deriv, sub_neg, div_lt_one hζ0]; exact hζ

theorem continuousOn_genPhi (μ : ℝ) : ContinuousOn (genPhi μ) (Ioi 0) := fun _ hζ =>
  (hasDerivAt_genPhi μ hζ).continuousAt.continuousWithinAt

/-- **DLMF 8.18.15**: for `μ > 0` and `x ∈ (0, 1)` there is exactly one `ζ` with
`μ ln ζ − ζ = ln x + μ ln(1 − x) + (1 + μ) ln(1 + μ) − μ` and `(ζ − μ)/(x₀ − x) > 0`. -/
theorem dlmf_8_18_15 {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃! ζ, GenZetaSpec μ x ζ := by
  set c := genR μ x
  obtain ⟨hle, hlt⟩ := genR_le hμ hx
  rcases lt_trichotomy x (genX0 μ) with h | h | h
  · -- `ζ > μ`
    have hc : c < genPhi μ μ := hlt h.ne
    set ζ1 := (2 * μ + |c| + 1) ^ 2
    have hζ1 : μ < ζ1 := by
      have : 2 * μ + |c| + 1 ≥ 1 := by linarith [abs_nonneg c]
      nlinarith [abs_nonneg c]
    have hφ1 : genPhi μ ζ1 < c := by
      have hsq : Real.sqrt ζ1 = 2 * μ + |c| + 1 := Real.sqrt_sq (by positivity)
      have hlog : Real.log ζ1 < 2 * Real.sqrt ζ1 := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < ζ1 by linarith))
        rw [Real.log_sqrt (by linarith)] at h1
        linarith
      unfold genPhi
      have hζ1' : ζ1 = Real.sqrt ζ1 * Real.sqrt ζ1 := (Real.mul_self_sqrt (by linarith)).symm
      rw [hsq] at hlog hζ1'
      nlinarith [abs_nonneg c, neg_abs_le c, mul_lt_mul_of_pos_left hlog hμ]
    obtain ⟨ζ, hζ, hζc⟩ := intermediate_value_Ioo' hζ1.le
      ((continuousOn_genPhi μ).mono fun t ht => lt_of_lt_of_le hμ ht.1) ⟨hφ1, hc⟩
    refine ⟨ζ, ⟨lt_trans hμ hζ.1, hζc, fun _ => div_pos (by linarith [hζ.1]) (by linarith)⟩, ?_⟩
    rintro ζ' ⟨hζ'0, hζ'c, hs⟩
    have hgt : μ < ζ' := by
      have := hs h.ne; rw [lt_div_iff₀ (by linarith)] at this; linarith
    exact (genPhi_strictAntiOn hμ).injOn hgt.le hζ.1.le (by rw [hζ'c, hζc])
  · -- `x = x₀`
    refine ⟨μ, ⟨hμ, by rw [h, genR_x0 hμ], fun hne => absurd h hne⟩, ?_⟩
    rintro ζ' ⟨hζ'0, hζ'c, _⟩
    rw [h, genR_x0 hμ] at hζ'c
    rcases le_total ζ' μ with h' | h'
    · exact (genPhi_strictMonoOn hμ).injOn ⟨hζ'0, h'⟩ ⟨hμ, le_rfl⟩ hζ'c
    · exact (genPhi_strictAntiOn hμ).injOn h' le_rfl hζ'c
  · -- `ζ < μ`
    have hc : c < genPhi μ μ := hlt h.ne'
    set ζ2 := min (μ / 2) (Real.exp ((c - 1) / μ))
    have hζ2 : 0 < ζ2 := lt_min (by positivity) (Real.exp_pos _)
    have hζ2μ : ζ2 < μ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hφ2 : genPhi μ ζ2 < c := by
      unfold genPhi
      have : Real.log ζ2 ≤ (c - 1) / μ := by
        rw [Real.log_le_iff_le_exp hζ2]; exact min_le_right _ _
      have := mul_le_mul_of_nonneg_left this hμ.le
      rw [mul_div_cancel₀ _ hμ.ne'] at this
      linarith
    obtain ⟨ζ, hζ, hζc⟩ := intermediate_value_Ioo hζ2μ.le
      ((continuousOn_genPhi μ).mono fun t ht => lt_of_lt_of_le hζ2 ht.1) ⟨hφ2, hc⟩
    refine ⟨ζ, ⟨lt_trans hζ2 hζ.1, hζc, fun _ =>
      div_pos_of_neg_of_neg (by linarith [hζ.2]) (by linarith)⟩, ?_⟩
    rintro ζ' ⟨hζ'0, hζ'c, hs⟩
    have hlt' : ζ' < μ := by
      have := hs h.ne'
      rw [div_pos_iff] at this
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    exact (genPhi_strictMonoOn hμ).injOn ⟨hζ'0, hlt'.le⟩ ⟨lt_trans hζ2 hζ.1, hζ.2.le⟩
      (by rw [hζ'c, hζc])

/-- **DLMF 8.18.15**: `ζ(μ, x)`, the solution of 8.18.15. -/
noncomputable def genZeta (μ x : ℝ) : ℝ := Classical.epsilon (GenZetaSpec μ x)

theorem genZeta_spec {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    GenZetaSpec μ x (genZeta μ x) := by
  have h := (dlmf_8_18_15 hμ hx).exists
  exact Classical.epsilon_spec h

/-- **DLMF 8.18.16**: `h₀(ζ, μ) = μ(1/(ζ − μ) − (1 + μ)^{−3/2}/(x₀ − x))`. -/
noncomputable def genH0 (μ x : ℝ) : ℝ :=
  μ * (1 / (genZeta μ x - μ) - (1 + μ) ^ (-(3 / 2 : ℝ)) / (genX0 μ - x))

theorem genR_sub {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    genR μ x - genPhi μ μ =
      Real.log (x * (1 + μ)) + μ * Real.log ((1 - x) * (1 + μ) / μ) := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  unfold genR genPhi
  rw [Real.log_mul hx.1.ne' h1.ne', Real.log_div (mul_pos hx1 h1).ne' hμ.ne',
    Real.log_mul hx1.ne' h1.ne']
  ring

/-- Cubic expansion of the left side of 8.18.15 at `ζ = μ`. -/
theorem genPhi_expand {μ w : ℝ} (hμ : 0 < μ) (hw : |w| ≤ μ / 2) :
    |genPhi μ (μ + w) - genPhi μ μ + w ^ 2 / (2 * μ) - w ^ 3 / (3 * μ ^ 2)| ≤
      2 / μ ^ 3 * w ^ 4 := by
  have ht : |w / μ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]; linarith
  have r := abs_log_one_add_sub_le ht
  have h1t : 0 < 1 + w / μ := by have := (abs_le.1 ht).1; linarith
  have e : genPhi μ (μ + w) - genPhi μ μ + w ^ 2 / (2 * μ) - w ^ 3 / (3 * μ ^ 2) =
      μ * (Real.log (1 + w / μ) - w / μ + (w / μ) ^ 2 / 2 - (w / μ) ^ 3 / 3) := by
    unfold genPhi
    rw [show μ + w = μ * (1 + w / μ) by field_simp, Real.log_mul hμ.ne' h1t.ne']
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hμ]
  calc μ * |Real.log (1 + w / μ) - w / μ + (w / μ) ^ 2 / 2 - (w / μ) ^ 3 / 3|
      ≤ μ * (2 * (w / μ) ^ 4) := by gcongr
    _ = 2 / μ ^ 3 * w ^ 4 := by field_simp

/-- Cubic expansion of the right side of 8.18.15 at `x = x₀`, in `u = (1 + μ)(x − x₀)`. -/
theorem genR_expand {μ u x : ℝ} (hμ : 0 < μ) (hu1 : |u| ≤ 1 / 2) (hu2 : |u| ≤ μ / 2)
    (hx : x * (1 + μ) = 1 + u) :
    |genR μ x - genPhi μ μ + (1 + μ) * u ^ 2 / (2 * μ) - (μ ^ 2 - 1) * u ^ 3 / (3 * μ ^ 2)| ≤
      2 * (1 + 1 / μ ^ 3) * u ^ 4 := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hu := abs_le.1 hu1
  have hu' := abs_le.1 hu2
  have hxe : x = (1 + u) / (1 + μ) := by field_simp; linarith
  have hxm : x ∈ Ioo (0 : ℝ) 1 := by
    rw [hxe]; exact ⟨div_pos (by linarith) h1, by rw [div_lt_one h1]; linarith⟩
  have ht : |-u / μ| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hμ, div_le_iff₀ hμ]; linarith
  have r1 := abs_log_one_add_sub_le hu1
  have r2 := abs_log_one_add_sub_le ht
  have e2 : (1 - x) * (1 + μ) / μ = 1 + -u / μ := by
    rw [hxe]; field_simp; ring
  rw [genR_sub hμ hxm, hx, e2]
  set R1 := Real.log (1 + u) - u + u ^ 2 / 2 - u ^ 3 / 3
  set R2 := Real.log (1 + -u / μ) - -u / μ + (-u / μ) ^ 2 / 2 - (-u / μ) ^ 3 / 3
  have hE : Real.log (1 + u) + μ * Real.log (1 + -u / μ) + (1 + μ) * u ^ 2 / (2 * μ) -
      (μ ^ 2 - 1) * u ^ 3 / (3 * μ ^ 2) = R1 + μ * R2 := by
    simp only [R1, R2]; field_simp; ring
  rw [hE]
  calc |R1 + μ * R2| ≤ |R1| + μ * |R2| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hμ]
    _ ≤ 2 * u ^ 4 + μ * (2 * (-u / μ) ^ 4) := by gcongr
    _ = 2 * (1 + 1 / μ ^ 3) * u ^ 4 := by field_simp

/-- **DLMF 8.18.17**: the limiting value `h₀(μ, μ) = (1/3)((1 − μ)/√(1 + μ) − 1)`, i.e. the
`h₀` of 8.18.16 tends to it as `x → x₀` (equivalently `ζ → μ`). -/
theorem dlmf_8_18_17 {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (genH0 μ) (𝓝[≠] (genX0 μ))
      (𝓝 ((1 / 3) * ((1 - μ) / Real.sqrt (1 + μ) - 1))) := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hx0m := genX0_mem hμ
  set s := Real.sqrt (1 + μ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h1
  have hs2 : s ^ 2 = 1 + μ := Real.sq_sqrt h1.le
  have hpow : (1 + μ) ^ (-(3 / 2 : ℝ)) = 1 / s ^ 3 := by
    rw [Real.rpow_neg h1.le, show (3 / 2 : ℝ) = 1 / 2 * ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast h1.le, ← Real.sqrt_eq_rpow, one_div]
  clear_value s
  set U : ℝ → ℝ := fun x => (1 + μ) * (x - genX0 μ) with hUdef
  set W : ℝ → ℝ := fun x => genZeta μ x - μ with hWdef
  have hx01 : ∀ᶠ x in 𝓝[≠] (genX0 μ), x ∈ Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds hx0m)
  have hU : Tendsto U (𝓝[≠] (genX0 μ)) (𝓝 0) := by
    have : Tendsto U (𝓝 (genX0 μ)) (𝓝 ((1 + μ) * (genX0 μ - genX0 μ))) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).tendsto _
    rw [sub_self, mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have hU0 : ∀ᶠ x in 𝓝[≠] (genX0 μ), U x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero h1.ne' (sub_ne_zero.2 hx)
  have hspec : ∀ᶠ x in 𝓝[≠] (genX0 μ), GenZetaSpec μ x (genZeta μ x) := by
    filter_upwards [hx01] with x hx; exact genZeta_spec hμ hx
  have hXneg : ∀ᶠ x in 𝓝[≠] (genX0 μ), W x / U x < 0 := by
    filter_upwards [hspec, self_mem_nhdsWithin, hU0] with x ⟨_, _, hsg⟩ hne hu
    have hd : genX0 μ - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hpos := hsg hne
    have e : W x / U x = -((genZeta μ x - μ) / (genX0 μ - x)) / (1 + μ) := by
      have hd' : x - genX0 μ ≠ 0 := fun h => hd (by linarith)
      simp only [W, U]; rw [show genX0 μ - x = -(x - genX0 μ) by ring]; field_simp
    rw [e]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) h1
  have hW0 : ∀ᶠ x in 𝓝[≠] (genX0 μ), W x ≠ 0 := by
    filter_upwards [hXneg] with x hx h; rw [h, zero_div] at hx; exact lt_irrefl _ hx
  have hEq : ∀ᶠ x in 𝓝[≠] (genX0 μ), genPhi μ (μ + W x) = genR μ x := by
    filter_upwards [hspec] with x ⟨_, hzc, _⟩
    simp only [W]; rw [add_sub_cancel]; exact hzc
  -- (a) `ζ → μ`
  have hgenR : Tendsto (genR μ) (𝓝[≠] (genX0 μ)) (𝓝 (genPhi μ μ)) := by
    have hc : ContinuousAt (fun x => Real.log x + μ * Real.log (1 - x) +
        (1 + μ) * Real.log (1 + μ) - μ) (genX0 μ) :=
      (((continuousAt_id.log hx0m.1.ne').add (continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).log (sub_pos.2 hx0m.2).ne'))).add
        continuousAt_const).sub continuousAt_const
    have := hc.tendsto
    rw [← genR_x0 hμ]
    exact this.mono_left nhdsWithin_le_nhds
  have hW : Tendsto W (𝓝[≠] (genX0 μ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set e := min ε (μ / 2)
    have he : 0 < e := lt_min hε (by positivity)
    have he2 : e ≤ μ / 2 := min_le_right _ _
    have hlo : genPhi μ (μ - e) < genPhi μ μ :=
      genPhi_strictMonoOn hμ ⟨by linarith, by linarith⟩ ⟨hμ, le_rfl⟩ (by linarith)
    have hhi : genPhi μ (μ + e) < genPhi μ μ :=
      genPhi_strictAntiOn hμ (show μ ∈ Ici μ from le_rfl) (show μ + e ∈ Ici μ by
        simp only [mem_Ici]; linarith) (by linarith)
    have hev := hgenR.eventually (lt_mem_nhds (max_lt hlo hhi))
    filter_upwards [hev, hspec] with x hx ⟨hz0, hzc, _⟩
    rw [Real.dist_eq, sub_zero]
    rw [← hzc] at hx
    have hlt : |W x| < e := by
      simp only [W]
      rw [abs_lt]; constructor
      · by_contra hc; push Not at hc
        have := (genPhi_strictMonoOn hμ).monotoneOn ⟨hz0, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith : genZeta μ x ≤ μ - e)
        linarith [le_max_left (genPhi μ (μ - e)) (genPhi μ (μ + e))]
      · by_contra hc; push Not at hc
        have := (genPhi_strictAntiOn hμ).antitoneOn (show μ + e ∈ Ici μ by
          simp only [mem_Ici]; linarith) (show genZeta μ x ∈ Ici μ by
          simp only [mem_Ici]; linarith) (by linarith : μ + e ≤ genZeta μ x)
        linarith [le_max_right (genPhi μ (μ - e)) (genPhi μ (μ + e))]
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  -- the error terms
  have hWsmall : ∀ᶠ x in 𝓝[≠] (genX0 μ), |W x| ≤ μ / 2 := by
    have := hW.eventually (Metric.closedBall_mem_nhds 0 (by positivity : (0 : ℝ) < μ / 2))
    filter_upwards [this] with x hx
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx
  have hUsmall : ∀ᶠ x in 𝓝[≠] (genX0 μ), |U x| ≤ 1 / 2 ∧ |U x| ≤ μ / 2 := by
    have := hU.eventually (Metric.closedBall_mem_nhds 0
      (by positivity : (0 : ℝ) < min (1 / 2) (μ / 2)))
    filter_upwards [this] with x hx
    simp only [Real.dist_eq, sub_zero] at hx
    exact ⟨hx.trans (min_le_left _ _), hx.trans (min_le_right _ _)⟩
  set E1 : ℝ → ℝ := fun x =>
    genPhi μ (μ + W x) - genPhi μ μ + W x ^ 2 / (2 * μ) - W x ^ 3 / (3 * μ ^ 2) with hE1def
  set E2 : ℝ → ℝ := fun x => genR μ x - genPhi μ μ + (1 + μ) * U x ^ 2 / (2 * μ) -
    (μ ^ 2 - 1) * U x ^ 3 / (3 * μ ^ 2) with hE2def
  set K1 : ℝ := 2 / μ ^ 3
  set K2 : ℝ := 2 * (1 + 1 / μ ^ 3)
  have hE1 : ∀ᶠ x in 𝓝[≠] (genX0 μ), |E1 x| ≤ K1 * W x ^ 4 := by
    filter_upwards [hWsmall] with x hx; exact genPhi_expand hμ hx
  have hE2 : ∀ᶠ x in 𝓝[≠] (genX0 μ), |E2 x| ≤ K2 * U x ^ 4 := by
    filter_upwards [hUsmall] with x ⟨hx1, hx2⟩
    refine genR_expand hμ hx1 hx2 ?_
    simp only [U, genX0]; field_simp; ring
  -- the equation in expanded form
  have hKey : ∀ᶠ x in 𝓝[≠] (genX0 μ), -W x ^ 2 / (2 * μ) + W x ^ 3 / (3 * μ ^ 2) + E1 x =
      -(1 + μ) * U x ^ 2 / (2 * μ) + (μ ^ 2 - 1) * U x ^ 3 / (3 * μ ^ 2) + E2 x := by
    filter_upwards [hEq] with x hx
    simp only [E1, E2, hx]; ring
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  -- (b) `W/U → −s`
  have hE1W2 : Tendsto (fun x => E1 x / W x ^ 2) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
    have hl : Tendsto (fun x => K1 * W x ^ 2) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
      simpa using (hW.pow 2).const_mul K1
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hE1, hW0] with x hx hw
    have hv : 0 < W x ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hv, div_le_iff₀ hv]
    nlinarith [hx]
  have hE2U2 : Tendsto (fun x => E2 x / U x ^ 2) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
    have hl : Tendsto (fun x => K2 * U x ^ 2) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
      simpa using (hU.pow 2).const_mul K2
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hE2, hU0] with x hx hu
    have hv : 0 < U x ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hv, div_le_iff₀ hv]
    nlinarith [hx]
  set D : ℝ → ℝ := fun x => 1 / (2 * μ) - W x / (3 * μ ^ 2) - E1 x / W x ^ 2
  set N : ℝ → ℝ := fun x => (1 + μ) / (2 * μ) - (μ ^ 2 - 1) * U x / (3 * μ ^ 2) - E2 x / U x ^ 2
  have hD : Tendsto D (𝓝[≠] (genX0 μ)) (𝓝 (1 / (2 * μ))) := by
    have := ((tendsto_const_nhds (x := 1 / (2 * μ))).sub (hW.div_const (3 * μ ^ 2))).sub hE1W2
    rw [zero_div, sub_zero, sub_zero] at this; exact this
  have hN : Tendsto N (𝓝[≠] (genX0 μ)) (𝓝 ((1 + μ) / (2 * μ))) := by
    have := ((tendsto_const_nhds (x := (1 + μ) / (2 * μ))).sub
      ((hU.const_mul (μ ^ 2 - 1)).div_const (3 * μ ^ 2))).sub hE2U2
    rw [mul_zero, zero_div, sub_zero, sub_zero] at this; exact this
  have hDpos : ∀ᶠ x in 𝓝[≠] (genX0 μ), 0 < D x :=
    hD.eventually (lt_mem_nhds (by positivity))
  have hZ : Tendsto (fun x => (W x / U x) ^ 2) (𝓝[≠] (genX0 μ)) (𝓝 (1 + μ)) := by
    have hND := hN.div hD (by positivity)
    have hv : (1 + μ) / (2 * μ) / (1 / (2 * μ)) = 1 + μ := by field_simp
    rw [hv] at hND
    refine hND.congr' ?_
    filter_upwards [hKey, hU0, hW0, hDpos] with x hk hu hw hd
    show N x / D x = _
    rw [div_eq_iff hd.ne']
    simp only [D, N]
    generalize W x = w at hk hw ⊢
    generalize U x = u at hk hu ⊢
    generalize E1 x = e1 at hk ⊢
    generalize E2 x = e2 at hk ⊢
    rw [← sub_eq_zero]
    have hid : (1 + μ) / (2 * μ) - (μ ^ 2 - 1) * u / (3 * μ ^ 2) - e2 / u ^ 2 -
        (w / u) ^ 2 * (1 / (2 * μ) - w / (3 * μ ^ 2) - e1 / w ^ 2) =
        ((-w ^ 2 / (2 * μ) + w ^ 3 / (3 * μ ^ 2) + e1) -
          (-(1 + μ) * u ^ 2 / (2 * μ) + (μ ^ 2 - 1) * u ^ 3 / (3 * μ ^ 2) + e2)) / u ^ 2 := by
      field_simp; ring
    rw [hid, sub_eq_zero.2 hk, zero_div]
  have hX : Tendsto (fun x => W x / U x) (𝓝[≠] (genX0 μ)) (𝓝 (-s)) := by
    have := hZ.sqrt.neg
    rw [← hs] at this
    refine this.congr' ?_
    filter_upwards [hXneg] with x hx
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hx, neg_neg]
  -- (c) `(W + sU)/U² → d`
  have hE2U3 : Tendsto (fun x => E2 x / U x ^ 3) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
    have hl : Tendsto (fun x => K2 * |U x|) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
      simpa using hU.abs.const_mul K2
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hE2, hU0] with x hx hu
    have hv : 0 < |U x| := abs_pos.2 hu
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
    calc |E2 x| ≤ K2 * U x ^ 4 := hx
      _ = K2 * |U x| * |U x| ^ 3 := by
          rw [show U x ^ 4 = |U x| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]; ring
  have hE1U3 : Tendsto (fun x => E1 x / U x ^ 3) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
    have hl : Tendsto (fun x => K1 * |W x / U x| ^ 3 * |W x|) (𝓝[≠] (genX0 μ)) (𝓝 0) := by
      simpa using ((hX.abs.pow 3).const_mul K1).mul hW.abs
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hE1, hU0] with x hx hu
    have hv : 0 < |U x| := abs_pos.2 hu
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
    calc |E1 x| ≤ K1 * W x ^ 4 := hx
      _ = K1 * |W x / U x| ^ 3 * |W x| * |U x| ^ 3 := by
          rw [abs_div, show W x ^ 4 = |W x| ^ 4 by
            rw [← abs_pow, abs_of_nonneg (by positivity)]]
          field_simp
  set M : ℝ → ℝ := fun x => (W x / U x) ^ 3 / (3 * μ ^ 2) - (μ ^ 2 - 1) / (3 * μ ^ 2) -
    E2 x / U x ^ 3 + E1 x / U x ^ 3
  set T : ℝ → ℝ := fun x => (W x + s * U x) / U x ^ 2
  have hM : Tendsto M (𝓝[≠] (genX0 μ))
      (𝓝 ((-s) ^ 3 / (3 * μ ^ 2) - (μ ^ 2 - 1) / (3 * μ ^ 2) - 0 + 0)) :=
    ((((hX.pow 3).div_const _).sub tendsto_const_nhds).sub hE2U3).add hE1U3
  have hT : Tendsto T (𝓝[≠] (genX0 μ))
      (𝓝 (2 * μ * ((-s) ^ 3 / (3 * μ ^ 2) - (μ ^ 2 - 1) / (3 * μ ^ 2) - 0 + 0) / (-s - s))) := by
    refine ((hM.const_mul (2 * μ)).div (hX.sub tendsto_const_nhds) (by linarith)).congr' ?_
    filter_upwards [hKey, hU0, hW0, hXneg] with x hk hu hw hxn
    have hXs : W x / U x - s ≠ 0 := by linarith
    show 2 * μ * M x / (W x / U x - s) = T x
    rw [div_eq_iff hXs]
    simp only [M, T]
    generalize W x = w at hk hw hXs ⊢
    generalize U x = u at hk hu hXs ⊢
    generalize E1 x = e1 at hk ⊢
    generalize E2 x = e2 at hk ⊢
    rw [← sub_eq_zero]
    have hid : 2 * μ * ((w / u) ^ 3 / (3 * μ ^ 2) - (μ ^ 2 - 1) / (3 * μ ^ 2) - e2 / u ^ 3 +
        e1 / u ^ 3) - (w + s * u) / u ^ 2 * (w / u - s) =
        2 * μ * ((-w ^ 2 / (2 * μ) + w ^ 3 / (3 * μ ^ 2) + e1) -
          (-(1 + μ) * u ^ 2 / (2 * μ) + (μ ^ 2 - 1) * u ^ 3 / (3 * μ ^ 2) + e2)) / u ^ 3 +
        (s ^ 2 - (1 + μ)) / u := by
      field_simp; ring
    rw [hid, sub_eq_zero.2 hk, hs2]; simp
  -- (d) `h₀ = μ T/(s X)`
  have hH : Tendsto (fun x => μ * T x / (s * (W x / U x))) (𝓝[≠] (genX0 μ))
      (𝓝 (μ * (2 * μ * ((-s) ^ 3 / (3 * μ ^ 2) - (μ ^ 2 - 1) / (3 * μ ^ 2) - 0 + 0) /
        (-s - s)) / (s * -s))) :=
    (hT.const_mul μ).div (hX.const_mul s) (by
      have : s * -s = -(s ^ 2) := by ring
      rw [this]; exact neg_ne_zero.2 (by positivity))
  have hval : μ * (2 * μ * ((-s) ^ 3 / (3 * μ ^ 2) - (μ ^ 2 - 1) / (3 * μ ^ 2) - 0 + 0) /
      (-s - s)) / (s * -s) = (1 / 3) * ((1 - μ) / s - 1) := by
    have hμs : μ = s ^ 2 - 1 := by linarith
    have hμ' : s ^ 2 - 1 ≠ 0 := by rw [← hμs]; exact hμ.ne'
    have hs' := hs0.ne'
    rw [hμs]
    field_simp
    ring
  rw [hval] at hH
  refine hH.congr' ?_
  filter_upwards [hU0, hW0, self_mem_nhdsWithin] with x hu hw hne
  have hd : genX0 μ - x = -U x / s ^ 2 := by
    simp only [U]; rw [hs2]; field_simp; ring
  rw [genH0, hpow, hd]
  simp only [T, W] at hw ⊢
  field_simp
  ring

end Azurite.DLMF
