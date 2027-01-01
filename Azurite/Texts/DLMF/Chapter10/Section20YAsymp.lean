/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20YWr
public import Azurite.Texts.DLMF.Chapter10.Section17Derivs

@[expose] public section

/-!
# `W_J` and `W_Y` as `ζ → −∞` (fixed `ν`)

With `ξ = (2/3)ν(−ζ)^{3/2} = ν(√(z² − 1) − arcsec z)` (10.20.3), the Hankel limits 10.7.8 give
`(−ζ)^{1/4}W_J − (2/(πν))^{1/2}cos(ξ − π/4) → 0` and `(−ζ)^{1/4}W_Y − (2/(πν))^{1/2}sin(ξ − π/4) → 0`:
the phase `νz − νπ/2 − π/4` of 10.7.8 differs from `ξ − π/4` by
`ν((z − √(z² − 1)) − arcsin(1/z)) → 0`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem tendsto_unifZOf_atBot : Tendsto unifZOf atBot atTop := by
  have h1 : Tendsto (fun ζ : ℝ => -ζ) atBot atTop := tendsto_neg_atBot_atTop
  have h2 : Tendsto unifIso.symm atTop atTop := unifIso.symm.tendsto_atTop
  exact Real.tendsto_exp_atTop.comp (h2.comp h1)

/-- `ξ(ζ) = (2/3)(−ζ)^{3/2}`. -/
noncomputable def unifXiN (ζ : ℝ) : ℝ := 2 / 3 * (-ζ) ^ (3 / 2 : ℝ)

theorem unifXiN_eq {ζ : ℝ} (hζ : ζ < 0) :
    unifXiN ζ = √(unifZOf ζ ^ 2 - 1) - Real.arccos (1 / unifZOf ζ) := by
  have h1 := (one_lt_unifZOf hζ).le
  obtain ⟨e1, e2⟩ := dlmf_10_20_3 h1
  rw [unifZeta_unifZOf] at e1
  rw [unifXiN, e1, e2]

/-- The phase defect `z − π/2 − (√(z² − 1) − arccos(1/z)) → 0` as `z → ∞`. -/
theorem tendsto_phase_defect :
    Tendsto (fun z : ℝ => z - π / 2 - (√(z ^ 2 - 1) - Real.arccos (1 / z))) atTop (𝓝 0) := by
  have e : ∀ z : ℝ, 1 ≤ z → z - π / 2 - (√(z ^ 2 - 1) - Real.arccos (1 / z)) =
      1 / (z + √(z ^ 2 - 1)) - Real.arcsin (1 / z) := by
    intro z hz
    have hs : √(z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hp : 0 < z + √(z ^ 2 - 1) := by positivity
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    linear_combination (-2) * hs
  have t1 : Tendsto (fun z : ℝ => 1 / (z + √(z ^ 2 - 1))) atTop (𝓝 0) := by
    exact Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_mono (fun z => le_add_of_nonneg_right (Real.sqrt_nonneg _)) tendsto_id)
  have t2 : Tendsto (fun z : ℝ => Real.arcsin (1 / z)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ => 1 / z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have := (Real.continuous_arcsin.tendsto 0).comp h0
    rw [Real.arcsin_zero] at this
    exact this
  have := t1.sub t2
  rw [sub_zero] at this
  exact this.congr' (eventually_ge_atTop 1 |>.mono fun z hz => (e z hz).symm)

/-- `ν z − νπ/2 − π/4 − (νξ(ζ) − π/4) → 0` as `ζ → −∞`. -/
theorem tendsto_phase (ν : ℝ) :
    Tendsto (fun ζ => ν * unifZOf ζ - ν * π / 2 - π / 4 - (ν * unifXiN ζ - π / 4)) atBot (𝓝 0) := by
  have h := (tendsto_phase_defect.comp tendsto_unifZOf_atBot).const_mul ν
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with ζ hζ
  simp only [Function.comp_apply]
  rw [unifXiN_eq hζ]; ring

/-- The amplitude: `(−ζ)^{1/4} q^{−1/2} z^{−1/2} → 1` as `ζ → −∞`. -/
theorem tendsto_amplitude :
    Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * unifQ ζ ^ (-(1 / 2 : ℝ)) * (unifZOf ζ) ^ (-(1 / 2 : ℝ)))
      atBot (𝓝 1) := by
  -- equals `((z² − 1)/z²)^{1/4}`
  have e : ∀ ζ < 0, (-ζ) ^ (1 / 4 : ℝ) * unifQ ζ ^ (-(1 / 2 : ℝ)) * unifZOf ζ ^ (-(1 / 2 : ℝ)) =
      (1 - (unifZOf ζ ^ 2)⁻¹) ^ (1 / 4 : ℝ) := by
    intro ζ hζ
    have hz := one_lt_unifZOf hζ
    have hz0 : 0 < unifZOf ζ := by linarith
    have hq := unifQ_pos ζ
    have hsq := unifQ_sq_mul ζ
    have hm : 0 < -ζ := by linarith
    have hz2 : 0 < unifZOf ζ ^ 2 - 1 := by nlinarith
    -- `q² = (−ζ)/(z² − 1)`
    have hq2 : unifQ ζ ^ 2 = -ζ / (unifZOf ζ ^ 2 - 1) := by
      rw [eq_div_iff hz2.ne']; linear_combination -hsq
    have hq' : unifQ ζ ^ (-(1 / 2 : ℝ)) = ((-ζ) / (unifZOf ζ ^ 2 - 1)) ^ (-(1 / 4 : ℝ)) := by
      rw [← hq2, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
    rw [hq', Real.div_rpow hm.le hz2.le, Real.rpow_neg hm.le, Real.rpow_neg hz2.le,
      show unifZOf ζ ^ (-(1 / 2 : ℝ)) = (unifZOf ζ ^ 2) ^ (-(1 / 4 : ℝ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num,
      Real.rpow_neg (by positivity),
      show 1 - (unifZOf ζ ^ 2)⁻¹ = (unifZOf ζ ^ 2 - 1) / unifZOf ζ ^ 2 by field_simp,
      Real.div_rpow hz2.le (by positivity)]
    have h1 : 0 < (-ζ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hm _
    have h2 : 0 < (unifZOf ζ ^ 2 - 1) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hz2 _
    have h3 : 0 < (unifZOf ζ ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    field_simp
  have hlim : Tendsto (fun ζ => (1 - (unifZOf ζ ^ 2)⁻¹) ^ (1 / 4 : ℝ)) atBot (𝓝 1) := by
    have h0 : Tendsto (fun ζ => (unifZOf ζ ^ 2)⁻¹) atBot (𝓝 0) :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_unifZOf_atBot).inv_tendsto_atTop
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).rpow_const
      (p := (1 / 4 : ℝ)) (Or.inl (by norm_num))
    simpa using this
  exact hlim.congr' (eventually_lt_atBot 0 |>.mono fun ζ hζ => (e ζ hζ).symm)

/-! ### Hankel's limits on the real axis -/

theorem besselYr_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) : (besselYr ν x : ℂ) = besselY ν x :=
  Complex.ext (by simp [besselYr]) (by simp [besselY_ofReal_im ν hx])

/-- **10.7.8 on the real axis**: `(πx/2)^{1/2}J_ν(x) − cos(x − νπ/2 − π/4) → 0` and the same for
`Y_ν` with `sin`. -/
theorem hankel_real (ν : ℝ) :
    Tendsto (fun x => √(π / 2) * √x * besselJr ν x - Real.cos (x - ν * π / 2 - π / 4)) atTop
        (𝓝 0) ∧
      Tendsto (fun x => √(π / 2) * √x * besselYr ν x - Real.sin (x - ν * π / 2 - π / 4)) atTop
        (𝓝 0) := by
  obtain ⟨hJ, hY⟩ := dlmf_10_7_8 (ν : ℂ)
  have hcp : ∀ x : ℝ, 0 < x → (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := fun x hx => by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; push_cast; rfl
  have hΩ : ∀ x : ℝ, hankelOmega (ν : ℂ) (x : ℂ) = ((x - ν * π / 2 - π / 4 : ℝ) : ℂ) := fun x => by
    simp [hankelOmega]
  simp only [Complex.ofReal_im, abs_zero, Real.exp_zero, div_one] at hJ hY
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hJ.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
    rw [hcp x hx, hΩ, ← besselJR_eq hx, ← Complex.ofReal_cos]
    have e : besselJR ν x = besselJr ν x := rfl
    rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hY.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
    rw [hcp x hx, hΩ, ← besselYr_eq ν hx, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]

/-- `A·B − D → 0` when `A → 1`, `B − C → 0`, `C − D → 0`, `|C| ≤ 1`. -/
theorem tendsto_comb {l : Filter ℝ} {A B C D : ℝ → ℝ} (hA : Tendsto A l (𝓝 1))
    (hB : Tendsto (fun ζ => B ζ - C ζ) l (𝓝 0)) (hC : Tendsto (fun ζ => C ζ - D ζ) l (𝓝 0))
    (hCb : ∀ ζ, |C ζ| ≤ 1) : Tendsto (fun ζ => A ζ * B ζ - D ζ) l (𝓝 0) := by
  have hA0 : Tendsto (fun ζ => A ζ - 1) l (𝓝 0) := by
    simpa using hA.sub_const 1
  have hBb : IsBoundedUnder (· ≤ ·) l fun ζ => ‖B ζ‖ := by
    refine ⟨2, ?_⟩
    simp only [eventually_map]
    filter_upwards [(hB.eventually (Metric.ball_mem_nhds 0 one_pos))] with ζ hζ
    simp only [dist_zero_right, Real.norm_eq_abs] at hζ ⊢
    have := hCb ζ
    calc |B ζ| = |(B ζ - C ζ) + C ζ| := by ring_nf
      _ ≤ |B ζ - C ζ| + |C ζ| := abs_add_le _ _
      _ ≤ 2 := by linarith
  have h1 := hA0.zero_mul_isBoundedUnder_le hBb
  have := (h1.add hB).add hC
  simp only [add_zero] at this
  refine this.congr fun ζ => ?_
  ring

theorem tendsto_cos_sub {l : Filter ℝ} {a b : ℝ → ℝ} (h : Tendsto (fun ζ => a ζ - b ζ) l (𝓝 0)) :
    Tendsto (fun ζ => Real.cos (a ζ) - Real.cos (b ζ)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ζ => ?_) h
  simp only [Real.norm_eq_abs]
  exact Real.abs_cos_sub_cos_le _ _

theorem tendsto_sin_sub {l : Filter ℝ} {a b : ℝ → ℝ} (h : Tendsto (fun ζ => a ζ - b ζ) l (𝓝 0)) :
    Tendsto (fun ζ => Real.sin (a ζ) - Real.sin (b ζ)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ζ => ?_) h
  simp only [Real.norm_eq_abs]
  exact Real.abs_sin_sub_sin_le _ _

/-- The factorisation `(−ζ)^{1/4}q^{−1/2}u(νz) = (2/(πν))^{1/2}·A(ζ)·(πνz/2)^{1/2}u(νz)`. -/
theorem liouville_factor {ν : ℝ} (hν : 0 < ν) (u : ℝ → ℝ) (ζ : ℝ) :
    (-ζ) ^ (1 / 4 : ℝ) * (unifQ ζ ^ (-(1 / 2 : ℝ)) * u (ν * unifZOf ζ)) =
      √(2 / (π * ν)) * (((-ζ) ^ (1 / 4 : ℝ) * unifQ ζ ^ (-(1 / 2 : ℝ)) *
        unifZOf ζ ^ (-(1 / 2 : ℝ))) *
        (√(π / 2) * √(ν * unifZOf ζ) * u (ν * unifZOf ζ))) := by
  have hz := unifZOf_pos ζ
  have h1 : unifZOf ζ ^ (-(1 / 2 : ℝ)) * √(unifZOf ζ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz]; norm_num
  have h2 : √(2 / (π * ν)) * √(π / 2) * √ν = 1 := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    rw [show 2 / (π * ν) * (π / 2) * ν = 1 by field_simp]; simp
  rw [Real.sqrt_mul hν.le]
  linear_combination (-ζ) ^ (1 / 4 : ℝ) * unifQ ζ ^ (-(1 / 2 : ℝ)) * u (ν * unifZOf ζ) *
    (-(√(2 / (π * ν)) * √(π / 2) * √ν * h1) - h2)

/-- **`(−ζ)^{1/4}W_J(ζ) − (2/(πν))^{1/2}cos(νξ − π/4) → 0`** as `ζ → −∞`. -/
theorem besselWJ_atBot {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * besselWJ ν ζ -
      √(2 / (π * ν)) * Real.cos (ν * unifXiN ζ - π / 4)) atBot (𝓝 0) := by
  have hx : Tendsto (fun ζ => ν * unifZOf ζ) atBot atTop :=
    tendsto_unifZOf_atBot.const_mul_atTop hν
  have hB := (hankel_real ν).1.comp hx
  have h := tendsto_comb tendsto_amplitude hB (tendsto_cos_sub (tendsto_phase ν))
    (fun _ => Real.abs_cos_le_one _)
  have := h.const_mul √(2 / (π * ν))
  rw [mul_zero] at this
  refine this.congr fun ζ => ?_
  simp only [besselWJ, liouvilleW, besselJs]
  rw [liouville_factor hν (besselJR ν)]
  have e : besselJR ν (ν * unifZOf ζ) = besselJr ν (ν * unifZOf ζ) := rfl
  rw [e]; ring

/-- **`(−ζ)^{1/4}W_Y(ζ) − (2/(πν))^{1/2}sin(νξ − π/4) → 0`** as `ζ → −∞`. -/
theorem besselWY_atBot {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * besselWY ν ζ -
      √(2 / (π * ν)) * Real.sin (ν * unifXiN ζ - π / 4)) atBot (𝓝 0) := by
  have hx : Tendsto (fun ζ => ν * unifZOf ζ) atBot atTop :=
    tendsto_unifZOf_atBot.const_mul_atTop hν
  have hB := (hankel_real ν).2.comp hx
  have h := tendsto_comb tendsto_amplitude hB (tendsto_sin_sub (tendsto_phase ν))
    (fun _ => Real.abs_sin_le_one _)
  have := h.const_mul √(2 / (π * ν))
  rw [mul_zero] at this
  refine this.congr fun ζ => ?_
  simp only [besselWY, liouvilleW, besselYs]
  rw [liouville_factor hν (besselYr ν)]
  ring

end Azurite.DLMF
