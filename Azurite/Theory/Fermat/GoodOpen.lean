/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Count

@[expose] public section

/-!
# Neighbourhoods of good parameters

`docs/schneider_beta_plan.md`, plan Y′ (Y′1).

* `tendsto_U_Lm`: the integrals of the first kind tend to `Lm g` at the lower end.
* **`Good.exists_ball`**: a good parameter `e₁` has a ball of good parameters around it, with a
  common margin: `c ≤ ‖θ(U g φ − e)‖` for `Re φ ≤ ε₀`, `Re φ ≥ π/2 − ε₀` or `|Im φ| ≥ Y₀`.
  In particular all zeros lie in the open rectangle `(ε₀, π/2 − ε₀) × (−Y₀, Y₀)`.
* `isForm_dU_smul`: the forms `φ ↦ (dU g φ)_j • v`.
* `integral_dU_smul`: `∫_0^∞ (dU g (π/2 + iy))_j • v dy = (−i·(Dv g)_j) • v`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-- The integrals of the first kind tend to `Lm g` at the lower end. -/
theorem tendsto_U_Lm (g : Grp N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) :
    Tendsto (fun y : ℝ => U g (vl t y)) atBot (𝓝 (Lm g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hN : 0 < 2 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  have h1 : Tendsto (fun y : ℝ => Kend N * Real.exp (-(2 / (N : ℝ)) * |y|)) atBot (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => |y|) atBot atTop := tendsto_abs_atBot_atTop
    have := (Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hN)).comp h2)).const_mul (Kend N)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h1
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
  exact norm_U_sub_Lm_le g ht hy

namespace FermatTheta

variable {T : FermatTheta N}

/-- **A ball of good parameters with a common margin.** -/
theorem Good.exists_ball {e₁ : Idx N → ℂ} (he : T.Good e₁) :
    ∃ ε₀ Y₀ c r : ℝ, 0 < ε₀ ∧ ε₀ < π / 4 ∧ 1 ≤ Y₀ ∧ 0 < c ∧ 0 < r ∧
      ∀ e ∈ ball e₁ r, T.Good e ∧ ∀ g : Grp N, ∀ φ ∈ cS,
        (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) → c ≤ ‖T.θ (U g φ - e)‖ := by
  have hπ := Real.pi_pos
  obtain ⟨ε₀, Y₀, c, r, hε₀, hY₀, hc, hr, hmargin⟩ := he.margin
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith⟩
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  refine ⟨min ε₀ (π / 8), Y₀, c, r, lt_min hε₀ (by positivity),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), hY₀, hc, hr, fun e hee => ?_⟩
  have hm : ∀ g : Grp N, ∀ φ ∈ cS,
      (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) → c ≤ ‖T.θ (U g φ - e)‖ :=
    hmargin e (mem_ball.mp hee)
  refine ⟨fun g => ⟨fun y h0 => ?_, fun y h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩,
    fun g φ hφ hz => hm g φ hφ ?_⟩
  · have := hm g _ (vl_mem_cS h0mem y) (Or.inl (by rw [vl_re]; exact hε₀.le))
    rw [h0, norm_zero] at this
    linarith
  · have := hm g _ (vl_mem_cS hmem y) (Or.inr (Or.inl (by rw [vl_re]; linarith)))
    rw [h0, norm_zero] at this
    linarith
  · have h1 : Tendsto (fun y : ℝ => ‖T.θ (U g (vl 0 y) - e)‖) atTop (𝓝 ‖T.θ (Lp g - e)‖) :=
      ((T.continuous.tendsto _).comp ((tendsto_U_Lp g h0mem).sub_const e)).norm
    have h2 : c ≤ ‖T.θ (Lp g - e)‖ := ge_of_tendsto h1 (Eventually.of_forall fun y =>
      hm g _ (vl_mem_cS h0mem y) (Or.inl (by rw [vl_re]; exact hε₀.le)))
    rw [h0, norm_zero] at h2
    linarith
  · have h1 : Tendsto (fun y : ℝ => ‖T.θ (U g (vl 0 y) - e)‖) atBot (𝓝 ‖T.θ (Lm g - e)‖) :=
      ((T.continuous.tendsto _).comp ((tendsto_U_Lm g h0mem).sub_const e)).norm
    have h2 : c ≤ ‖T.θ (Lm g - e)‖ := ge_of_tendsto h1 (Eventually.of_forall fun y =>
      hm g _ (vl_mem_cS h0mem y) (Or.inl (by rw [vl_re]; exact hε₀.le)))
    rw [h0, norm_zero] at h2
    linarith
  · rcases hz with h | h | h
    · exact Or.inl (h.trans (min_le_left _ _))
    · exact Or.inr (Or.inl (by linarith [min_le_left ε₀ (π / 8)]))
    · exact Or.inr (Or.inr h)

end FermatTheta

/-- **The forms `(dU)_j • v`.** -/
theorem isForm_dU_smul (j : Idx N) (v : Idx N → ℂ) :
    IsForm (N := N) (fun g φ => dU g φ j • v) (fun _ => ∅)
      (fun y => ‖v‖ * mF (κN N) (2 / N) y) (π / 8) where
  diff g := by
    have h := (isForm_dU (N := N)).diff g
    exact ((differentiableOn_pi.mp h) j).smul_const v
  cont g := by
    have h := (isForm_dU (N := N)).cont g
    exact ((continuousOn_pi.mp h) j).smul continuousOn_const
  hm := (isForm_dU (N := N)).hm.const_mul _
  hε := (isForm_dU (N := N)).hε
  bound g t ht hz y hy := by
    have h := (isForm_dU (N := N)).bound g t ht hz y hy
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans h) (norm_nonneg v)
  decay δ hδ := by
    obtain ⟨Y, hY⟩ := (isForm_dU (N := N)).decay (δ / (‖v‖ + 1)) (by positivity)
    refine ⟨Y, fun g t ht y hy => ?_⟩
    have h := hY g t ht y hy
    rw [norm_smul]
    calc ‖dU g (vl t y) j‖ * ‖v‖ ≤ δ / (‖v‖ + 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ j).trans h) (norm_nonneg v)
      _ = δ * (‖v‖ / (‖v‖ + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) hδ.le
      _ = δ := mul_one δ
  left g y hy := by
    simp only [dU_left g hy, Pi.neg_apply, neg_smul]
  right g y hy := by
    simp only [dU_right g hy, Pi.neg_apply, neg_smul]

theorem integrableOn_dU (g : Grp N) :
    IntegrableOn (fun y : ℝ => dU g (vl (π / 2) y)) (Ioi 0) := by
  have hπ := Real.pi_pos
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  have hvc : Continuous fun y : ℝ => vl (π / 2) y := by
    unfold vl
    fun_prop
  have hc : ContinuousOn (fun y : ℝ => dU g (vl (π / 2) y)) (Ioi 0) :=
    ((isForm_dU (N := N)).cont g).comp hvc.continuousOn fun y hy => by
      refine ⟨vl_mem_cS hmem y, ?_⟩
      simp only [Finset.coe_empty, union_empty, mem_insert_iff, mem_singleton_iff]
      rintro (h | h)
      · have := congrArg Complex.im h
        simp only [vl_im, Complex.zero_im] at this
        exact (ne_of_gt hy) this
      · have h' := congrArg Complex.im h
        simp only [vl_im] at h'
        have : ((π / 2 : ℂ)).im = 0 := by
          rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
        exact (ne_of_gt hy) (h'.trans this)
  refine (isForm_dU (N := N)).hm.integrableOn.mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
  exact (isForm_dU (N := N)).bound g _ hmem (Or.inr (by linarith)) y (ne_of_gt hy)

/-- The increment of the form `(dU)_j • v` along the right boundary line. -/
theorem integral_dU_smul (g : Grp N) (j : Idx N) (v : Idx N → ℂ) :
    ∫ y in Ioi (0 : ℝ), dU g (vl (π / 2) y) j • v = (-I * (PD N).Dv g j) • v := by
  have h1 : ∫ y in Ioi (0 : ℝ), dU g (vl (π / 2) y) j
      = (∫ y in Ioi (0 : ℝ), dU g (vl (π / 2) y)) j := by
    have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) j).integral_comp_comm
      (integrableOn_dU g)
    simpa using this
  rw [integral_smul_const, h1, integral_dU]
  simp

end Azurite.Fermat
