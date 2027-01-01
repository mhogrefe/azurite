/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxZeta

@[expose] public section

/-!
# Properties of `ζ(z)` on the cut plane

`ζ` vanishes only at `z = 1`; `(dζ/dz)² = (1 − z²)/(ζz²)` (10.20.1) on the whole cut plane
(from `ζ³ = (9/4)φ²`, `φ′ = −w/z`, and the identity theorem across `[1, ∞)`);
`ζ(z̄) = conj ζ(z)`.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem zκ_ne_zero : zκ ≠ 0 := fun h => by
  have := zκ_cube; rw [h] at this; simp at this

theorem zetaCut_eq_zero_iff {z : ℂ} : zetaCut z = 0 ↔ z = 1 := by
  rw [zetaCut, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h zκ_ne_zero
    · exact h.symm
    · exact absurd h (Complex.exp_ne_zero _)
  · intro h; left; right; exact h.symm

theorem cw_sq (z : ℂ) : cw z ^ 2 = 1 - z ^ 2 := by
  rw [cw, ← cpow_nat_mul]; norm_num

theorem cw_ne_zero {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) : cw z ≠ 0 := fun h => by
  have := cw_sq z; rw [h] at this; exact slitPlane_ne_zero hz (by rw [← this]; ring)

theorem hasDerivAt_cw {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) :
    HasDerivAt cw (-z / cw z) z := by
  have h1 : HasDerivAt (fun z : ℂ => 1 - z ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub 1)
  have h := h1.cpow_const (c := (1 / 2 : ℂ)) hz
  refine h.congr_deriv ?_
  have hw := cw_ne_zero hz
  have hx := slitPlane_ne_zero hz
  rw [show (1 / 2 : ℂ) - 1 = 1 / 2 - 1 by rfl, cpow_sub _ _ hx, cpow_one]
  have hs := cw_sq z
  simp only [cw] at hw hs ⊢
  field_simp
  linear_combination (-z) * hs

theorem hasDerivAt_phiC {z : ℂ} (hz : z ∈ om0) : HasDerivAt phiC (-cw z / z) z := by
  have hw := hasDerivAt_cw hz.2
  have h1 := (hw.const_add 1).clog (one_add_cw_mem hz.2)
  have h2 := (hasDerivAt_id z).clog hz.1
  refine ((h1.sub h2).sub hw).congr_deriv ?_
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1
  have hw0 := cw_ne_zero hz.2
  have h1w : 1 + cw z ≠ 0 := slitPlane_ne_zero (one_add_cw_mem hz.2)
  have hs := cw_sq z
  simp only [id]
  field_simp
  linear_combination (cw z) * hs

/-- **DLMF 10.20.1** in the cut plane: `ζ′(z)² ζ(z) z² = 1 − z²`. -/
theorem zetaCut_deriv_sq {z : ℂ} (hz : z ∈ slitPlane) :
    deriv zetaCut z ^ 2 * zetaCut z * z ^ 2 = 1 - z ^ 2 := by
  have hA : AnalyticOnNhd ℂ (fun z => deriv zetaCut z ^ 2 * zetaCut z * z ^ 2 - (1 - z ^ 2))
      slitPlane :=
    (((((differentiableOn_zetaCut.deriv isOpen_slitPlane).pow 2).mul differentiableOn_zetaCut).mul
      (differentiableOn_id.pow 2)).sub (by fun_prop)).analyticOnNhd isOpen_slitPlane
  have h0 : ∀ w ∈ om0, deriv zetaCut w ^ 2 * zetaCut w * w ^ 2 - (1 - w ^ 2) = 0 := by
    intro w hw
    have hζ := (differentiableOn_zetaCut.differentiableAt (isOpen_slitPlane.mem_nhds hw.1)).hasDerivAt
    have hev : (fun v => zetaCut v ^ 3) =ᶠ[𝓝 w] fun v => 9 / 4 * phiC v ^ 2 := by
      filter_upwards [isOpen_om0.mem_nhds hw] with v hv using zetaCut_cube hv
    have e1 := hζ.pow 3
    have e2 := ((hasDerivAt_phiC hw).pow 2).const_mul (9 / 4 : ℂ)
    have he := e1.unique (e2.congr_of_eventuallyEq hev)
    have hc := zetaCut_cube hw
    have hz0 : w ≠ 0 := slitPlane_ne_zero hw.1
    have hζ0 : zetaCut w ≠ 0 := fun h => ne_one_of_mem_om0 hw (zetaCut_eq_zero_iff.1 h)
    have hs := cw_sq w
    simp only [Nat.cast_ofNat] at he
    -- `3ζ²ζ′ = −(9/2)φw/z`; square and use `φ² = (4/9)ζ³`
    have key : (3 * zetaCut w ^ 2 * deriv zetaCut w) ^ 2 * w ^ 2 =
        (9 / 2) ^ 2 * phiC w ^ 2 * cw w ^ 2 := by
      rw [show 3 * zetaCut w ^ 2 * deriv zetaCut w = 9 / 4 * (2 * phiC w * (-cw w / w)) by
        linear_combination he]
      field_simp
      ring
    have : 9 * zetaCut w ^ 3 * (deriv zetaCut w ^ 2 * zetaCut w * w ^ 2 - (1 - w ^ 2)) = 0 := by
      rw [← hs]
      linear_combination key - 9 * cw w ^ 2 * hc
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero (by norm_num) (pow_ne_zero 3 hζ0))
    · exact h
  have hfreq : ∃ᶠ v in 𝓝[≠] ((1 / 2 : ℝ) : ℂ),
      deriv zetaCut v ^ 2 * zetaCut v * v ^ 2 - (1 - v ^ 2) = 0 := by
    have hm : ((1 / 2 : ℝ) : ℂ) ∈ om0 := half_mem_ovl.2
    refine (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (isOpen_om0.mem_nhds hm)] with v hv using h0 v hv
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isConnected_slitPlane.isPreconnected
    (slit_of_ucRhp half_mem_ucRhp) hfreq hz
  simpa [sub_eq_zero] using this

/-- Real points of `(0, 1)` accumulate at `1/2`. -/
theorem frequently_real_near_half {P : ℂ → Prop} (h : ∀ x : ℝ, 0 < x → x < 1 → P x) :
    ∃ᶠ v in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), P v := by
  have ht : Tendsto (fun n : ℕ => (((1 / 2 : ℝ) + 1 / (n + 4 : ℝ) : ℝ) : ℂ)) atTop
      (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (n + 4 : ℝ)) atTop (𝓝 (1 / 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (by
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      rw [add_zero] at this
      exact (continuous_ofReal.tendsto _).comp this
    · simp only [mem_compl_iff, mem_singleton_iff, ofReal_inj]
      have : (0 : ℝ) < 1 / (n + 4 : ℝ) := by positivity
      linarith
  refine ht.frequently (Frequently.of_forall fun n => ?_)
  have h4 : 1 / (n + 4 : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [n.cast_nonneg (α := ℝ)]
  have h5 : (0 : ℝ) < 1 / (n + 4 : ℝ) := by positivity
  exact h _ (by linarith) (by linarith)

/-- **`ζ(z̄) = conj ζ(z)`.** -/
theorem zetaCut_conj {z : ℂ} (hz : z ∈ slitPlane) : zetaCut (conj z) = conj (zetaCut z) := by
  have hcs : ∀ w ∈ slitPlane, conj w ∈ slitPlane := fun w hw => by
    rw [mem_slitPlane_iff] at hw ⊢; simpa using hw
  have hg : DifferentiableOn ℂ (conj ∘ zetaCut ∘ conj) slitPlane := fun w hw => by
    have := ((differentiableOn_zetaCut.differentiableAt (isOpen_slitPlane.mem_nhds (hcs w hw))).conj_conj)
    rw [conj_conj] at this
    exact this.differentiableWithinAt
  have hfreq : ∃ᶠ v in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), zetaCut v = (conj ∘ zetaCut ∘ conj) v :=
    frequently_real_near_half fun x hx _ => by
      simp only [Function.comp_apply, conj_ofReal, zetaCut_ofReal hx]
  have := (differentiableOn_zetaCut.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd isOpen_slitPlane) isConnected_slitPlane.isPreconnected
    (slit_of_ucRhp half_mem_ucRhp) hfreq (hcs z hz)
  simp only [Function.comp_apply, conj_conj] at this
  rw [this]

end Azurite.DLMF
