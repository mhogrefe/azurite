/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Zeta
public import Azurite.Texts.DLMF.Chapter10.Section19Coord

@[expose] public section

/-!
# The inverse `z(ζ)` of DLMF 10.20.2–10.20.3 and `q = (ζ/(1 − z²))^{1/2}`

`ζ(z)` (`unifZeta`) is a `C^∞` decreasing bijection `(0, ∞) → ℝ`; its inverse `z(ζ)` (`unifZOf`) is
`C^∞` on `ℝ` (`contDiff_unifZOf`). The function `q(ζ) = −1/(z ζ′(z))` (`unifQ`) is positive and `C^∞`
on `ℝ`, with `q² = ζ/(1 − z²)` for `ζ ≠ 0` (by 10.20.1) and `q(0) = 2^{−1/3}`; then
`dz/dζ = −zq` (`hasDerivAt_unifZOf`) and `ζ dq/dζ = q/2 + ζq² − q⁴` (`unifQ_ode`).
-/

open Filter Topology Set
open scoped ContDiff

namespace Azurite.DLMF

/-- `s ↦ −ζ(eˢ)`, increasing. -/
noncomputable def unifZetaExp (s : ℝ) : ℝ := -unifZeta (Real.exp s)

theorem strictMono_unifZetaExp : StrictMono unifZetaExp := fun a b hab =>
  neg_lt_neg (strictAntiOn_unifZeta (Real.exp_pos a) (Real.exp_pos b) (Real.exp_lt_exp.2 hab))

theorem continuous_unifZetaExp : Continuous unifZetaExp :=
  ((contDiffOn_unifZeta (n := 0)).continuousOn.comp_continuous Real.continuous_exp
    fun s => Real.exp_pos s).neg

theorem tendsto_unifZetaExp_atBot : Tendsto unifZetaExp atBot atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_unifZeta_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_atBot
      (Eventually.of_forall fun s => Real.exp_pos s)))

theorem tendsto_unifZetaExp_atTop : Tendsto unifZetaExp atTop atTop :=
  tendsto_neg_atBot_atTop.comp (tendsto_unifZeta_atTop.comp Real.tendsto_exp_atTop)

/-- `s = log z` as an order isomorphism of `ℝ`. -/
noncomputable def unifIso : ℝ ≃o ℝ :=
  orderIsoOfTendsto strictMono_unifZetaExp continuous_unifZetaExp tendsto_unifZetaExp_atBot
    tendsto_unifZetaExp_atTop

/-- **The inverse `z(ζ)`** of 10.20.2–10.20.3. -/
noncomputable def unifZOf (ζ : ℝ) : ℝ := Real.exp (unifIso.symm (-ζ))

theorem unifZOf_pos (ζ : ℝ) : 0 < unifZOf ζ := Real.exp_pos _

theorem unifZeta_unifZOf (ζ : ℝ) : unifZeta (unifZOf ζ) = ζ := by
  have := apply_orderIsoOfTendsto_symm strictMono_unifZetaExp continuous_unifZetaExp
    tendsto_unifZetaExp_atBot tendsto_unifZetaExp_atTop (-ζ)
  simp only [unifZetaExp, neg_inj] at this
  exact this

theorem unifZOf_unifZeta {z : ℝ} (hz : 0 < z) : unifZOf (unifZeta z) = z := by
  have h : unifIso (Real.log z) = -unifZeta z := by
    show unifZetaExp (Real.log z) = _
    rw [unifZetaExp, Real.exp_log hz]
  rw [unifZOf, ← h, OrderIso.symm_apply_apply, Real.exp_log hz]

theorem unifZOf_zero : unifZOf 0 = 1 := by
  rw [← unifZeta_one, unifZOf_unifZeta one_pos]

theorem unifZOf_lt_one {ζ : ℝ} (h : 0 < ζ) : unifZOf ζ < 1 := by
  by_contra hc
  push Not at hc
  have h1 := unifZeta_unifZOf ζ
  rcases hc.lt_or_eq with hc | hc
  · have := strictAntiOn_unifZeta (show (1 : ℝ) ∈ Ioi 0 from one_pos)
      (show unifZOf ζ ∈ Ioi 0 from unifZOf_pos ζ) hc
    rw [unifZeta_one, h1] at this; linarith
  · rw [← hc, unifZeta_one] at h1; linarith

theorem one_lt_unifZOf {ζ : ℝ} (h : ζ < 0) : 1 < unifZOf ζ := by
  by_contra hc
  push Not at hc
  have h1 := unifZeta_unifZOf ζ
  rcases hc.lt_or_eq with hc | hc
  · have := strictAntiOn_unifZeta (show unifZOf ζ ∈ Ioi 0 from unifZOf_pos ζ)
      (show (1 : ℝ) ∈ Ioi 0 from one_pos) hc
    rw [unifZeta_one, h1] at this; linarith
  · rw [hc, unifZeta_one] at h1; linarith

theorem unifZOf_ne_one {ζ : ℝ} (h : ζ ≠ 0) : unifZOf ζ ≠ 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (one_lt_unifZOf h).ne'
  · exact (unifZOf_lt_one h).ne

theorem hasDerivAt_unifZeta_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt unifZeta (deriv unifZeta z) z :=
  ((contDiffOn_unifZeta (n := 1)).differentiableOn (by norm_num) z hz).differentiableAt
    (Ioi_mem_nhds hz) |>.hasDerivAt

/-- `dz/dζ = 1/ζ′(z)`. -/
theorem hasDerivAt_unifZOf' (ζ : ℝ) :
    HasDerivAt unifZOf (deriv unifZeta (unifZOf ζ))⁻¹ ζ := by
  have hz := unifZOf_pos ζ
  have hd := deriv_unifZeta_neg hz
  have hval : Real.exp (unifIso.symm (-ζ)) = unifZOf ζ := rfl
  have hf : HasDerivAt unifZetaExp (-(deriv unifZeta (unifZOf ζ) * unifZOf ζ))
      (unifIso.symm (-ζ)) := by
    have := (hasDerivAt_unifZeta_deriv hz).comp (unifIso.symm (-ζ))
      (Real.hasDerivAt_exp (unifIso.symm (-ζ)))
    rw [hval] at this
    exact this.neg
  have hg := hasDerivAt_orderIsoOfTendsto_symm strictMono_unifZetaExp continuous_unifZetaExp
    tendsto_unifZetaExp_atBot tendsto_unifZetaExp_atTop hf
    (neg_ne_zero.2 (mul_ne_zero hd.ne hz.ne'))
  have h2 := (Real.hasDerivAt_exp _).comp ζ (hg.comp ζ (hasDerivAt_neg ζ))
  refine h2.congr_deriv ?_
  change Real.exp (unifIso.symm (-ζ)) * ((-(deriv unifZeta (unifZOf ζ) * unifZOf ζ))⁻¹ * -1) = _
  rw [hval]
  field_simp

theorem contDiff_unifZOf : ContDiff ℝ ∞ unifZOf := by
  have hD : ContDiffOn ℝ ∞ (deriv unifZeta) (Ioi 0) :=
    (contDiffOn_unifZeta (n := ⊤)).deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  have key : ∀ k : ℕ, ContDiff ℝ k unifZOf := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.2 fun ζ => (hasDerivAt_unifZOf' ζ).continuousAt
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun ζ => (hasDerivAt_unifZOf' ζ).differentiableAt, by simp, ?_⟩
      have he : deriv unifZOf = fun ζ => (deriv unifZeta (unifZOf ζ))⁻¹ :=
        funext fun ζ => (hasDerivAt_unifZOf' ζ).deriv
      rw [he]
      exact ((hD.of_le (by exact_mod_cast le_top)).comp_contDiff ih unifZOf_pos).inv
        fun ζ => (deriv_unifZeta_neg (unifZOf_pos ζ)).ne
  exact contDiff_infty.2 key

/-- **`q(ζ) = −1/(z ζ′(z))`**, `= (ζ/(1 − z²))^{1/2}` off `ζ = 0`. -/
noncomputable def unifQ (ζ : ℝ) : ℝ := -(unifZOf ζ * deriv unifZeta (unifZOf ζ))⁻¹

theorem unifQ_pos (ζ : ℝ) : 0 < unifQ ζ := by
  have := mul_neg_of_pos_of_neg (unifZOf_pos ζ) (deriv_unifZeta_neg (unifZOf_pos ζ))
  rw [unifQ]; exact neg_pos.2 (inv_lt_zero.2 this)

theorem contDiff_unifQ : ContDiff ℝ ∞ unifQ := by
  have hD : ContDiffOn ℝ ∞ (deriv unifZeta) (Ioi 0) :=
    (contDiffOn_unifZeta (n := ⊤)).deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  exact (contDiff_unifZOf.mul (hD.comp_contDiff contDiff_unifZOf unifZOf_pos)).inv
    (fun ζ => mul_ne_zero (unifZOf_pos ζ).ne' (deriv_unifZeta_neg (unifZOf_pos ζ)).ne) |>.neg

/-- `dz/dζ = −zq`. -/
theorem hasDerivAt_unifZOf (ζ : ℝ) :
    HasDerivAt unifZOf (-(unifZOf ζ * unifQ ζ)) ζ := by
  refine (hasDerivAt_unifZOf' ζ).congr_deriv ?_
  have hz := (unifZOf_pos ζ).ne'
  have hd := (deriv_unifZeta_neg (unifZOf_pos ζ)).ne
  rw [unifQ]; field_simp

/-- **`q² (1 − z²) = ζ`** (10.20.1). -/
theorem unifQ_sq_mul (ζ : ℝ) : unifQ ζ ^ 2 * (1 - unifZOf ζ ^ 2) = ζ := by
  have hz := unifZOf_pos ζ
  rcases eq_or_ne ζ 0 with rfl | h0
  · rw [unifZOf_zero]; ring
  · have h := dlmf_10_20_1 hz (unifZOf_ne_one h0)
    rw [unifZeta_unifZOf] at h
    have hd := (deriv_unifZeta_neg hz).ne
    have h1 : 1 - unifZOf ζ ^ 2 ≠ 0 := by
      intro h1
      have : unifZOf ζ = 1 := by nlinarith [sq_nonneg (unifZOf ζ - 1)]
      exact unifZOf_ne_one h0 this
    rw [unifQ, neg_sq, inv_pow, mul_pow, h]
    field_simp

/-- `ζ q′ = q/2 + ζq² − q⁴`. -/
theorem unifQ_ode (ζ : ℝ) :
    ζ * deriv unifQ ζ = unifQ ζ / 2 + ζ * unifQ ζ ^ 2 - unifQ ζ ^ 4 := by
  have hq := (contDiff_unifQ.differentiable (by simp) ζ).hasDerivAt
  have hz := hasDerivAt_unifZOf ζ
  have hP : HasDerivAt (fun t => unifQ t ^ 2 * (1 - unifZOf t ^ 2))
      (2 * unifQ ζ * deriv unifQ ζ * (1 - unifZOf ζ ^ 2) +
        unifQ ζ ^ 2 * (-(2 * unifZOf ζ * -(unifZOf ζ * unifQ ζ)))) ζ := by
    have := (hq.pow 2).mul ((hz.pow 2).const_sub 1)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  have h := hP.unique ((hasDerivAt_id ζ).congr_of_eventuallyEq
    (Eventually.of_forall fun t => unifQ_sq_mul t))
  have hsq := unifQ_sq_mul ζ
  have e : 2 * unifQ ζ * deriv unifQ ζ * (1 - unifZOf ζ ^ 2) +
      2 * unifQ ζ ^ 3 * unifZOf ζ ^ 2 = 1 := by
    linear_combination h
  linear_combination (unifQ ζ / 2) * e - (deriv unifQ ζ - unifQ ζ ^ 2) * hsq

end Azurite.DLMF
