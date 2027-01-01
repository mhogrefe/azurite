/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Olver

@[expose] public section

/-!
# Variation of parameters and error bounds along a path (Olver 1997b, Ch. 11 §9)

Along a `C¹` path `γ : [0, ∞) → ℂ` (parameter `s`, the far end `s → ∞`), let `Y₁, Y₂` be solutions of
`Y″ = cY` (`′ = d/dζ`, written along the path) with constant Wronskian `W ≠ 0`, and let `e` solve
`e″ = ce + g`. If the boundary Wronskians `(eY₂′ − e′Y₂)/W` and `(e′Y₁ − eY₁′)/W` tend to `0` at the far
end, then (`path_vop`)
`e(s) = ∫_s^∞ K(s, σ)g(σ)γ′(σ) dσ`, `K(s, σ) = (Y₁(s)Y₂(σ) − Y₂(s)Y₁(σ))/W`.
With `|K(s, σ)| ≤ κP(s)Q(σ)` (`σ ≥ s`) and `|g| ≤ |ψ||e| + |F|`, the backward Gronwall inequality
gives (`path_vop_bound`)
`|e(0)| ≤ κP(0) ∫₀^∞ Q|F||γ′| · exp(κ∫₀^∞ PQ|ψ||γ′|)`.
-/

open Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

section VOP

variable {γ' e e₁ g c Y₁ Y₂ Y₁d Y₂d : ℝ → ℂ} {W : ℂ}

/-- The boundary Wronskian `A = (eY₂′ − e′Y₂)/W`. -/
noncomputable def vopA (e e₁ Y₂ Y₂d : ℝ → ℂ) (W : ℂ) (s : ℝ) : ℂ := (e s * Y₂d s - e₁ s * Y₂ s) / W

/-- The boundary Wronskian `B = (e′Y₁ − eY₁′)/W`. -/
noncomputable def vopB (e e₁ Y₁ Y₁d : ℝ → ℂ) (W : ℂ) (s : ℝ) : ℂ := (e₁ s * Y₁ s - e s * Y₁d s) / W

/-- The kernel `K(s, σ) = (Y₁(s)Y₂(σ) − Y₂(s)Y₁(σ))/W`. -/
noncomputable def vopK (Y₁ Y₂ : ℝ → ℂ) (W : ℂ) (s σ : ℝ) : ℂ := (Y₁ s * Y₂ σ - Y₂ s * Y₁ σ) / W

theorem vop_decomp (hW0 : W ≠ 0) (hW : ∀ s, Y₁ s * Y₂d s - Y₁d s * Y₂ s = W) (s : ℝ) :
    e s = vopA e e₁ Y₂ Y₂d W s * Y₁ s + vopB e e₁ Y₁ Y₁d W s * Y₂ s := by
  simp only [vopA, vopB]
  field_simp
  linear_combination (-(e s)) * hW s

theorem hasDerivAt_vopA
    (he : ∀ s, HasDerivAt e (e₁ s * γ' s) s) (he₁ : ∀ s, HasDerivAt e₁ ((c s * e s + g s) * γ' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂d s * γ' s) s) (hY₂d : ∀ s, HasDerivAt Y₂d (c s * Y₂ s * γ' s) s)
    (s : ℝ) : HasDerivAt (vopA e e₁ Y₂ Y₂d W) (-(g s * Y₂ s * γ' s) / W) s := by
  have := (((he s).mul (hY₂d s)).sub ((he₁ s).mul (hY₂ s))).div_const W
  convert this using 1
  · funext x; simp [vopA, div_eq_mul_inv]
  · ring

theorem hasDerivAt_vopB
    (he : ∀ s, HasDerivAt e (e₁ s * γ' s) s) (he₁ : ∀ s, HasDerivAt e₁ ((c s * e s + g s) * γ' s) s)
    (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁d s * γ' s) s) (hY₁d : ∀ s, HasDerivAt Y₁d (c s * Y₁ s * γ' s) s)
    (s : ℝ) : HasDerivAt (vopB e e₁ Y₁ Y₁d W) (g s * Y₁ s * γ' s / W) s := by
  have := (((he₁ s).mul (hY₁ s)).sub ((he s).mul (hY₁d s))).div_const W
  convert this using 1
  · funext x; simp [vopB, div_eq_mul_inv]
  · ring

/-- If `F′ = f` (continuous), `F → 0` at `∞` and `f` is integrable on `(s, ∞)`, then
`F(s) = −∫_s^∞ f`. -/
theorem eq_neg_integral_Ioi_of_tendsto {F f : ℝ → ℂ} (hF : ∀ s, HasDerivAt F (f s) s)
    (hf : Continuous f) (h0 : Tendsto F atTop (𝓝 0)) {s : ℝ} (hint : IntegrableOn f (Ioi s)) :
    F s = -∫ σ in Ioi s, f σ := by
  have hX : ∀ X, ∫ σ in s..X, f σ = F X - F s := fun X =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)
  have h1 := intervalIntegral_tendsto_integral_Ioi s hint tendsto_id
  have h2 : Tendsto (fun X => F X - F s) atTop (𝓝 (0 - F s)) := h0.sub_const _
  have := tendsto_nhds_unique (h1.congr hX) h2
  rw [this]; ring

/-- **Variation of parameters along a path**: `e(s) = ∫_s^∞ K(s, σ)g(σ)γ′(σ) dσ`. -/
theorem path_vop (hW0 : W ≠ 0) (hW : ∀ s, Y₁ s * Y₂d s - Y₁d s * Y₂ s = W)
    (he : ∀ s, HasDerivAt e (e₁ s * γ' s) s) (he₁ : ∀ s, HasDerivAt e₁ ((c s * e s + g s) * γ' s) s)
    (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁d s * γ' s) s) (hY₁d : ∀ s, HasDerivAt Y₁d (c s * Y₁ s * γ' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂d s * γ' s) s) (hY₂d : ∀ s, HasDerivAt Y₂d (c s * Y₂ s * γ' s) s)
    (hg : Continuous g) (hγ' : Continuous γ')
    (hA0 : Tendsto (vopA e e₁ Y₂ Y₂d W) atTop (𝓝 0)) (hB0 : Tendsto (vopB e e₁ Y₁ Y₁d W) atTop (𝓝 0))
    {s : ℝ} (hi₁ : IntegrableOn (fun σ => g σ * Y₁ σ * γ' σ) (Ioi s))
    (hi₂ : IntegrableOn (fun σ => g σ * Y₂ σ * γ' σ) (Ioi s)) :
    e s = ∫ σ in Ioi s, vopK Y₁ Y₂ W s σ * (g σ * γ' σ) := by
  have hY₁c : Continuous Y₁ := continuous_iff_continuousAt.2 fun s => (hY₁ s).continuousAt
  have hY₂c : Continuous Y₂ := continuous_iff_continuousAt.2 fun s => (hY₂ s).continuousAt
  have hA := eq_neg_integral_Ioi_of_tendsto (hasDerivAt_vopA he he₁ hY₂ hY₂d)
    (((hg.mul hY₂c).mul hγ').neg.div_const W) hA0 (s := s)
    (by simpa [neg_div] using
      (show IntegrableOn (fun σ => g σ * Y₂ σ * γ' σ / W) (Ioi s) volume from hi₂.div_const W))
  have hB := eq_neg_integral_Ioi_of_tendsto (hasDerivAt_vopB he he₁ hY₁ hY₁d)
    (((hg.mul hY₁c).mul hγ').div_const W) hB0 (s := s) (hi₁.div_const W)
  set I₁ := ∫ σ in Ioi s, g σ * Y₁ σ * γ' σ
  set I₂ := ∫ σ in Ioi s, g σ * Y₂ σ * γ' σ
  have hA' : vopA e e₁ Y₂ Y₂d W s = I₂ / W := by
    rw [hA]; simp_rw [neg_div]; rw [integral_neg, neg_neg, integral_div]
  have hB' : vopB e e₁ Y₁ Y₁d W s = -(I₁ / W) := by rw [hB, integral_div]
  have e1 : ∫ σ in Ioi s, vopK Y₁ Y₂ W s σ * (g σ * γ' σ) = Y₁ s / W * I₂ - Y₂ s / W * I₁ := by
    calc ∫ σ in Ioi s, vopK Y₁ Y₂ W s σ * (g σ * γ' σ) =
        ∫ σ in Ioi s, (Y₁ s / W * (g σ * Y₂ σ * γ' σ) - Y₂ s / W * (g σ * Y₁ σ * γ' σ)) :=
          integral_congr_ae (Eventually.of_forall fun σ => by simp only [vopK]; ring)
      _ = Y₁ s / W * I₂ - Y₂ s / W * I₁ := by
          rw [integral_sub (hi₂.const_mul _) (hi₁.const_mul _), integral_const_mul,
            integral_const_mul]
  rw [vop_decomp (e := e) (e₁ := e₁) hW0 hW s, hA', hB', e1]
  ring

/-- **Variation of parameters along a path, general boundary values**: if the boundary
Wronskians tend to `a`, `b`, then `e(s) = aY₁(s) + bY₂(s) + ∫_s^∞ K(s, σ)g(σ)γ′(σ) dσ`. -/
theorem path_vop_lim (hW0 : W ≠ 0) (hW : ∀ s, Y₁ s * Y₂d s - Y₁d s * Y₂ s = W)
    (he : ∀ s, HasDerivAt e (e₁ s * γ' s) s) (he₁ : ∀ s, HasDerivAt e₁ ((c s * e s + g s) * γ' s) s)
    (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁d s * γ' s) s) (hY₁d : ∀ s, HasDerivAt Y₁d (c s * Y₁ s * γ' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂d s * γ' s) s) (hY₂d : ∀ s, HasDerivAt Y₂d (c s * Y₂ s * γ' s) s)
    (hg : Continuous g) (hγ' : Continuous γ') {a b : ℂ}
    (hA0 : Tendsto (vopA e e₁ Y₂ Y₂d W) atTop (𝓝 a)) (hB0 : Tendsto (vopB e e₁ Y₁ Y₁d W) atTop (𝓝 b))
    {s : ℝ} (hi₁ : IntegrableOn (fun σ => g σ * Y₁ σ * γ' σ) (Ioi s))
    (hi₂ : IntegrableOn (fun σ => g σ * Y₂ σ * γ' σ) (Ioi s)) :
    e s = a * Y₁ s + b * Y₂ s + ∫ σ in Ioi s, vopK Y₁ Y₂ W s σ * (g σ * γ' σ) := by
  have hY₁c : Continuous Y₁ := continuous_iff_continuousAt.2 fun s => (hY₁ s).continuousAt
  have hY₂c : Continuous Y₂ := continuous_iff_continuousAt.2 fun s => (hY₂ s).continuousAt
  have hA := eq_neg_integral_Ioi_of_tendsto (F := fun s => vopA e e₁ Y₂ Y₂d W s - a)
    (fun s => (hasDerivAt_vopA he he₁ hY₂ hY₂d s).sub_const a)
    (((hg.mul hY₂c).mul hγ').neg.div_const W) (by simpa using hA0.sub_const a) (s := s)
    (by simpa [neg_div] using
      (show IntegrableOn (fun σ => g σ * Y₂ σ * γ' σ / W) (Ioi s) volume from hi₂.div_const W))
  have hB := eq_neg_integral_Ioi_of_tendsto (F := fun s => vopB e e₁ Y₁ Y₁d W s - b)
    (fun s => (hasDerivAt_vopB he he₁ hY₁ hY₁d s).sub_const b)
    (((hg.mul hY₁c).mul hγ').div_const W) (by simpa using hB0.sub_const b) (s := s)
    (hi₁.div_const W)
  set I₁ := ∫ σ in Ioi s, g σ * Y₁ σ * γ' σ
  set I₂ := ∫ σ in Ioi s, g σ * Y₂ σ * γ' σ
  have hA' : vopA e e₁ Y₂ Y₂d W s = a + I₂ / W := by
    have := hA
    simp_rw [neg_div] at this; rw [integral_neg, neg_neg, integral_div] at this
    linear_combination this
  have hB' : vopB e e₁ Y₁ Y₁d W s = b - I₁ / W := by
    have := hB
    rw [integral_div] at this
    linear_combination this
  have e1 : ∫ σ in Ioi s, vopK Y₁ Y₂ W s σ * (g σ * γ' σ) = Y₁ s / W * I₂ - Y₂ s / W * I₁ := by
    calc ∫ σ in Ioi s, vopK Y₁ Y₂ W s σ * (g σ * γ' σ) =
        ∫ σ in Ioi s, (Y₁ s / W * (g σ * Y₂ σ * γ' σ) - Y₂ s / W * (g σ * Y₁ σ * γ' σ)) :=
          integral_congr_ae (Eventually.of_forall fun σ => by simp only [vopK]; ring)
      _ = Y₁ s / W * I₂ - Y₂ s / W * I₁ := by
          rw [integral_sub (hi₂.const_mul _) (hi₁.const_mul _), integral_const_mul,
            integral_const_mul]
  rw [vop_decomp (e := e) (e₁ := e₁) hW0 hW s, hA', hB', e1]
  ring

end VOP

/-- **The error bound**: if `e(s) = ∫_s^∞ K(s, σ)g(σ)γ′(σ) dσ` for `s ≥ 0`, `|K(s, σ)| ≤ κP(s)Q(σ)`
(`0 ≤ s ≤ σ`), `|g| ≤ ψ|e| + F` and `|e|/P` is bounded and continuous on `[0, ∞)`, then
`|e(0)| ≤ P(0) · κ∫₀^∞ QF|γ′| · exp(κ∫₀^∞ PQψ|γ′|)`. -/
theorem path_vop_bound {e g γ' : ℝ → ℂ} {K : ℝ → ℝ → ℂ} {P Q ψ F : ℝ → ℝ} {κ B : ℝ}
    (hκ : 0 ≤ κ) (hP : ∀ s, 0 ≤ s → 0 < P s) (hQ : ∀ s, 0 ≤ s → 0 ≤ Q s)
    (hψ : ∀ s, 0 ≤ s → 0 ≤ ψ s) (hF : ∀ s, 0 ≤ s → 0 ≤ F s)
    {β : ℝ}
    (hrep : ∀ s, 0 ≤ s → ‖e s - ∫ σ in Ioi s, K s σ * (g σ * γ' σ)‖ ≤ β * P s)
    (hK : ∀ s, 0 ≤ s → ∀ σ, s ≤ σ → ‖K s σ‖ ≤ κ * P s * Q σ)
    (hg : ∀ σ, 0 ≤ σ → ‖g σ‖ ≤ ψ σ * ‖e σ‖ + F σ)
    (hmc : ContinuousOn (fun s => ‖e s‖ / P s) (Ici 0))
    (hmB : ∀ s, 0 ≤ s → ‖e s‖ / P s ≤ B)
    (hkc : ContinuousOn (fun σ => κ * (P σ * Q σ * ψ σ * ‖γ' σ‖)) (Ici 0))
    (hiF : IntegrableOn (fun σ => Q σ * F σ * ‖γ' σ‖) (Ioi 0))
    (hiψ : IntegrableOn (fun σ => P σ * Q σ * ψ σ * ‖γ' σ‖) (Ioi 0)) :
    ‖e 0‖ ≤ P 0 * (β + κ * ∫ σ in Ioi 0, Q σ * F σ * ‖γ' σ‖) *
      Real.exp (κ * ∫ σ in Ioi 0, P σ * Q σ * ψ σ * ‖γ' σ‖) := by
  set m : ℝ → ℝ := fun s => ‖e s‖ / P s
  set k : ℝ → ℝ := fun σ => κ * (P σ * Q σ * ψ σ * ‖γ' σ‖)
  set A := β + κ * ∫ σ in Ioi 0, Q σ * F σ * ‖γ' σ‖
  have hm0 : ∀ s, 0 ≤ s → 0 ≤ m s := fun s hs => div_nonneg (norm_nonneg _) (hP s hs).le
  have hk0 : ∀ s, 0 ≤ s → 0 ≤ k s := fun s hs =>
    mul_nonneg hκ (by have := hP s hs; have := hQ s hs; have := hψ s hs; positivity)
  have he : ∀ σ, 0 ≤ σ → ‖e σ‖ = P σ * m σ := fun σ hσ => by
    simp only [m]; field_simp [(hP σ hσ).ne']
  have hIoi : ∀ s : ℝ, 0 ≤ s → Ioi s ⊆ Ioi (0 : ℝ) := fun s hs σ hσ => lt_of_le_of_lt hs hσ
  -- the key inequality `m(s) ≤ A + ∫_s^∞ k m`
  have hkm : ∀ s, 0 ≤ s → IntegrableOn (fun σ => k σ * m σ) (Ioi s) := by
    intro s hs
    refine ((hiψ.mono_set (hIoi s hs)).const_mul (κ * B)).mono' ?_ ?_
    · exact ((hkc.mul hmc).mono (fun σ hσ => (mem_Ici.2 (le_of_lt (lt_of_le_of_lt hs hσ))))).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ => ?_)
      have hσ0 : 0 ≤ σ := le_of_lt (lt_of_le_of_lt hs hσ)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 σ hσ0) (hm0 σ hσ0))]
      have := mul_le_mul_of_nonneg_left (hmB σ hσ0) (hk0 σ hσ0)
      simp only [k] at this ⊢
      have : 0 ≤ P σ * Q σ * ψ σ * ‖γ' σ‖ := by
        have := hP σ hσ0; have := hQ σ hσ0; have := hψ σ hσ0; positivity
      nlinarith
  have hmain : ∀ s, 0 ≤ s → m s ≤ A + ∫ σ in Ioi s, k σ * m σ := by
    intro s hs
    have hPs := hP s hs
    have hiFs : IntegrableOn (fun σ => Q σ * F σ * ‖γ' σ‖) (Ioi s) := hiF.mono_set (hIoi s hs)
    have hbnd : ∀ σ ∈ Ioi s, ‖K s σ * (g σ * γ' σ)‖ ≤
        P s * (k σ * m σ + κ * (Q σ * F σ * ‖γ' σ‖)) := by
      intro σ hσ
      have hσ0 : 0 ≤ σ := le_of_lt (lt_of_le_of_lt hs hσ)
      rw [norm_mul, norm_mul]
      have hk := hK s hs σ (le_of_lt hσ)
      have hgσ := hg σ hσ0
      have hQσ := hQ σ hσ0
      calc ‖K s σ‖ * (‖g σ‖ * ‖γ' σ‖) ≤ (κ * P s * Q σ) * ((ψ σ * ‖e σ‖ + F σ) * ‖γ' σ‖) := by
            gcongr
      _ = P s * (k σ * m σ + κ * (Q σ * F σ * ‖γ' σ‖)) := by
            rw [he σ hσ0]; simp only [k]; ring
    have h1 : ‖e s‖ ≤ β * P s + ∫ σ in Ioi s, P s * (k σ * m σ + κ * (Q σ * F σ * ‖γ' σ‖)) := by
      refine (norm_le_norm_sub_add (e s) (∫ σ in Ioi s, K s σ * (g σ * γ' σ))).trans
        (add_le_add (hrep s hs) ?_)
      exact norm_integral_le_of_norm_le (((hkm s hs).add (hiFs.const_mul κ)).const_mul (P s))
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbnd))
    rw [integral_const_mul, integral_add (hkm s hs) (hiFs.const_mul κ), integral_const_mul] at h1
    have h3 : ∫ σ in Ioi s, Q σ * F σ * ‖γ' σ‖ ≤ ∫ σ in Ioi 0, Q σ * F σ * ‖γ' σ‖ := by
      refine setIntegral_mono_set hiF ?_ (Eventually.of_forall (hIoi s hs))
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ => ?_)
      have := hQ σ (le_of_lt hσ); have := hF σ (le_of_lt hσ); positivity
    simp only [m]
    rw [div_le_iff₀ hPs]
    have := mul_le_mul_of_nonneg_left h3 hκ
    nlinarith
  -- backward Gronwall, after clamping to `[0, ∞)`
  have hcl : ∀ s : ℝ, max s 0 ∈ Ici (0 : ℝ) := fun s => mem_Ici.2 (le_max_right s 0)
  have hgr := backward_gronwall (m := fun s => m (max s 0)) (k := fun s => k (max s 0)) (A := A)
    (hmc.comp_continuous (continuous_id.max continuous_const) hcl)
    (hkc.comp_continuous (continuous_id.max continuous_const) hcl)
    (fun s => hk0 _ (le_max_right _ _)) (fun s => hm0 _ (le_max_right _ _))
    (IntegrableOn.congr_fun (show IntegrableOn (fun σ => κ * (P σ * Q σ * ψ σ * ‖γ' σ‖)) (Ioi 0)
      volume from hiψ.const_mul κ) (fun σ (hσ : 0 < σ) => by
      simp only [k, max_eq_left hσ.le]) measurableSet_Ioi)
    (B := B) (fun s hs => by simpa [max_eq_left hs] using hmB s hs)
    (fun s hs => by
      rw [max_eq_left hs]
      refine (hmain s hs).trans_eq ?_
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : s < σ) => ?_
      simp only [max_eq_left (hs.trans hσ.le)])
  simp only [max_self] at hgr
  have hint : ∫ σ in Ioi 0, k (max σ 0) = κ * ∫ σ in Ioi 0, P σ * Q σ * ψ σ * ‖γ' σ‖ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) => ?_
    simp only [k, max_eq_left hσ.le]
  rw [hint] at hgr
  rw [he 0 le_rfl]
  have := hP 0 le_rfl
  calc P 0 * m 0 ≤ P 0 * (A * Real.exp (κ * ∫ σ in Ioi 0, P σ * Q σ * ψ σ * ‖γ' σ‖)) :=
        mul_le_mul_of_nonneg_left hgr this.le
    _ = _ := by ring

end Azurite.DLMF
