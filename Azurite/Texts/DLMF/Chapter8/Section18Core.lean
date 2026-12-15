/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18SymUnif

@[expose] public section

/-!
# DLMF 8.18.14, `b ≤ a`: the two-variable core

For `μ = b/a ∈ (0, 1]`, `σ = √(1 + μ)`, put `q = 1 − (1 + μ)x ∈ (−μ, 1)` and `w = ζ − μ > −μ`.
Equation 8.18.15 reads `Λ(q) = Υ(w)` with `Λ(q) = −ln(1 − q) − μ ln(1 + q/μ)` (`smL`),
`Υ(w) = w − μ ln(1 + w/μ)` (`smU`), and `h₀/μ = h̃ = 1/w − 1/(σq)`,
`x(1 − x) dh̃/dx = Θ = q(μ + w)/w³ − (1 − q)(μ + q)/(σ³q²)`.

**`smCore`**: `|h̃| ≤ 45` and `|Θ − μ/(12σ³)| ≤ 141163 |q|`, for all `μ ∈ (0, 1]`. The bound on
`Θ` is of second order in `μ` (in the inner variable `w/μ` it says that `h̃` varies by `O(μ)`),
which is what makes 8.18.14 hold for bounded `b`.

Near `w = 0` this is a barrier argument, with no expansion of the implicit function: for
`H(w) = h* + κ₁w + cw²` (`h* = −(σ + 2)/(3σ(σ + 1))`, `κ₁ = −1/(12σ²)`, `c = ±10`) and
`q_b = w/(σ(1 − wH))`, the explicit function `G = Λ(q_b) − Υ` (`smG`) has
`G′ = w²S/((μ + w)(1 − q_b)(μ + q_b)(1 − wH)³)`, `S = (μ + w)wH′ − Π₁(w, H)` (`hasDerivAt_smG`,
`smG_alg`), and `S = cw²(2(μ + w) + J) − B(w)` (`smS_eq`) with the explicit polynomial `B`
(`smB`, `|B| ≤ w²(μ + |w|)`) and `2(μ + w) + J ≥ μ + w` on the right, `≥ 3μ/10` on the left. So
`G` has the sign of `c`, and the monotonicity of `Λ` gives
`h* + κ₁w − 10w² ≤ h̃ ≤ h* + κ₁w + 10w²` (`smInner_right`, `smInner_left`). Away from `w = 0`,
crude bounds from `Λ(q) = Υ(w)` suffice (`smFar_right`, `smFar_left`).
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `Λ(q) = −ln(1 − q) − μ ln(1 + q/μ)`. -/
noncomputable def smL (μ q : ℝ) : ℝ := -Real.log (1 - q) - μ * Real.log (1 + q / μ)

/-- `Υ(w) = w − μ ln(1 + w/μ)`. -/
noncomputable def smU (μ w : ℝ) : ℝ := w - μ * Real.log (1 + w / μ)

theorem hasDerivAt_smL {μ q : ℝ} (hμ : 0 < μ) (h1 : q < 1) (h2 : -μ < q) :
    HasDerivAt (smL μ) (1 / (1 - q) - 1 / (1 + q / μ)) q := by
  have a1 : (1 - q) ≠ 0 := by linarith
  have a2 : (1 + q / μ) ≠ 0 := by
    have : 0 < 1 + q / μ := by
      have : -1 < q / μ := by rw [lt_div_iff₀ hμ]; linarith
      linarith
    exact this.ne'
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) q := by
    simpa using (hasDerivAt_id q).const_sub 1
  have h2 : HasDerivAt (fun y : ℝ => 1 + y / μ) (1 / μ) q := by
    simpa using ((hasDerivAt_id q).div_const μ).const_add 1
  have h := (h1.log a1).neg.sub ((h2.log a2).const_mul μ)
  have h' : HasDerivAt (smL μ) (-(-1 / (1 - q)) - μ * (1 / μ / (1 + q / μ))) q := h
  refine h'.congr_deriv ?_
  field_simp

theorem hasDerivAt_smU {μ w : ℝ} (hμ : 0 < μ) (h2 : -μ < w) :
    HasDerivAt (smU μ) (1 - 1 / (1 + w / μ)) w := by
  have a2 : (1 + w / μ) ≠ 0 := by
    have : 0 < 1 + w / μ := by
      have : -1 < w / μ := by rw [lt_div_iff₀ hμ]; linarith
      linarith
    exact this.ne'
  have h2 : HasDerivAt (fun y : ℝ => 1 + y / μ) (1 / μ) w := by
    simpa using ((hasDerivAt_id w).div_const μ).const_add 1
  have h := (hasDerivAt_id w).sub ((h2.log a2).const_mul μ)
  have h' : HasDerivAt (smU μ) (1 - μ * (1 / μ / (1 + w / μ))) w := h
  refine h'.congr_deriv ?_
  field_simp

theorem smL_zero (μ : ℝ) : smL μ 0 = 0 := by simp [smL]

theorem smU_zero (μ : ℝ) : smU μ 0 = 0 := by simp [smU]

theorem smL_deriv_eq {μ q : ℝ} (hμ : 0 < μ) (h1 : q < 1) (h2 : -μ < q) :
    1 / (1 - q) - 1 / (1 + q / μ) = (1 + μ) * q / ((1 - q) * (μ + q)) := by
  have a1 : (1 - q) ≠ 0 := by linarith
  have a2 : (μ + q) ≠ 0 := by linarith
  field_simp
  ring

theorem smL_strictMonoOn {μ : ℝ} (hμ : 0 < μ) : StrictMonoOn (smL μ) (Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (fun q hq => (hasDerivAt_smL hμ hq.2 (by linarith [hq.1])).continuousAt.continuousWithinAt)
    fun q hq => ?_
  rw [interior_Ico] at hq
  rw [(hasDerivAt_smL hμ hq.2 (by linarith [hq.1])).deriv,
    smL_deriv_eq hμ hq.2 (by linarith [hq.1])]
  exact div_pos (mul_pos (by linarith) hq.1) (mul_pos (by linarith [hq.2]) (by linarith [hq.1]))

theorem smL_strictAntiOn {μ : ℝ} (hμ : 0 < μ) : StrictAntiOn (smL μ) (Ioc (-μ) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc (-μ) 0)
    (fun q hq => (hasDerivAt_smL hμ (by linarith [hq.2]) hq.1).continuousAt.continuousWithinAt)
    fun q hq => ?_
  rw [interior_Ioc] at hq
  rw [(hasDerivAt_smL hμ (by linarith [hq.2]) hq.1).deriv,
    smL_deriv_eq hμ (by linarith [hq.2]) hq.1]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hq.2)
    (mul_pos (by linarith [hq.2]) (by linarith [hq.1]))

theorem smU_strictAntiOn {μ : ℝ} (hμ : 0 < μ) : StrictAntiOn (smU μ) (Ioc (-μ) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc (-μ) 0)
    (fun w hw => (hasDerivAt_smU hμ hw.1).continuousAt.continuousWithinAt) fun w hw => ?_
  rw [interior_Ioc] at hw
  rw [(hasDerivAt_smU hμ hw.1).deriv]
  have h0 : 0 < 1 + w / μ := by
    have : -1 < w / μ := by rw [lt_div_iff₀ hμ]; linarith [hw.1]
    linarith
  have h1 : 1 + w / μ < 1 := by
    have : w / μ < 0 := div_neg_of_neg_of_pos hw.2 hμ
    linarith
  have : 1 < 1 / (1 + w / μ) := by rw [lt_div_iff₀ h0]; linarith
  linarith

/-! ### Crude bounds -/

/-- `Υ(w) ≥ w²/(2(μ + w))` for `w ≥ 0`. -/
theorem smU_ge_of_nonneg {μ w : ℝ} (hμ : 0 < μ) (hw : 0 ≤ w) :
    w ^ 2 / (2 * (μ + w)) ≤ smU μ w := by
  have h := log_one_add_le_of_nonneg (u := w / μ) (div_nonneg hw hμ.le)
  have h' := mul_le_mul_of_nonneg_left h hμ.le
  have e : μ * (w / μ - (w / μ) ^ 2 / (2 * (1 + w / μ))) = w - w ^ 2 / (2 * (μ + w)) := by
    have : μ + w ≠ 0 := by positivity
    field_simp
  rw [e] at h'
  unfold smU; linarith

/-- `Υ(w) ≥ w²/(2μ)` for `−μ < w ≤ 0`. -/
theorem smU_ge_of_nonpos {μ w : ℝ} (hμ : 0 < μ) (hw1 : -μ < w) (hw : w ≤ 0) :
    w ^ 2 / (2 * μ) ≤ smU μ w := by
  have h := log_one_add_le_of_nonpos (u := w / μ) (by rw [lt_div_iff₀ hμ]; linarith)
    (div_nonpos_of_nonpos_of_nonneg hw hμ.le)
  have h' := mul_le_mul_of_nonneg_left h hμ.le
  have e : μ * (w / μ - (w / μ) ^ 2 / 2) = w - w ^ 2 / (2 * μ) := by field_simp
  rw [e] at h'
  unfold smU; linarith

/-- `−ln(1 − x) ≤ x + x²/(2(1 − x))` for `0 ≤ x < 1`. -/
theorem neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / (2 * (1 - x)) := by
  have h1 : 0 < 1 - x := by linarith
  have h := log_one_add_le_of_nonneg (u := x / (1 - x)) (div_nonneg hx0 h1.le)
  have e1 : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
  have e2 : x / (1 - x) - (x / (1 - x)) ^ 2 / (2 * (1 + x / (1 - x))) =
      x + x ^ 2 / (2 * (1 - x)) := by
    field_simp
    ring
  rw [e2, e1, Real.log_inv] at h
  exact h

/-- `Λ(q) ≤ q/(1 − q)` for `0 ≤ q < 1`. -/
theorem smL_le_of_nonneg {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    smL μ q ≤ q / (1 - q) := by
  have h1 : 0 < 1 - q := by linarith
  have a := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [Real.log_inv] at a
  have b : 0 ≤ μ * Real.log (1 + q / μ) :=
    mul_nonneg hμ.le (Real.log_nonneg (by linarith [div_nonneg hq0 hμ.le]))
  have e : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp; ring
  unfold smL; linarith

/-! ### The barrier functions -/

/-- `Π₁(w, h)`: the exact `h̃` satisfies `(μ + w) w h̃′ = Π₁(w, h̃)` (`μ = σ² − 1`). -/
noncomputable def smPi1 (σ w h : ℝ) : ℝ :=
  (σ ^ 2 - 1) * (-3 * h + 3 * w * h ^ 2 - w ^ 2 * h ^ 3) +
    (1 - (σ ^ 2 - 1)) * (1 - w * h) ^ 2 / σ - 1 - w * (1 - w * h) / σ ^ 2

/-- `h* = h̃(μ)`. -/
noncomputable def smHs (σ : ℝ) : ℝ := -(σ + 2) / (3 * σ * (σ + 1))

/-- `κ₁ = h̃′(μ)`. -/
noncomputable def smK1 (σ : ℝ) : ℝ := -1 / (12 * σ ^ 2)

/-- The barrier `H(w) = h* + κ₁w + cw²`. -/
noncomputable def smH (σ c w : ℝ) : ℝ := smHs σ + smK1 σ * w + c * w ^ 2

/-- `q_b = w/(σ(1 − wH))`. -/
noncomputable def smQb (σ c w : ℝ) : ℝ := w / (σ * (1 - w * smH σ c w))

/-- The defect of `h* + κ₁w`. -/
noncomputable def smB (σ w : ℝ) : ℝ :=
  (-16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8) * w ^ 2 -
    12 * σ ^ 2 * (σ - 1) * (σ + 1) ^ 3 * w ^ 3 + 12 * σ ^ 2 * (σ + 1) ^ 2 * w ^ 4 +
    (σ - 1) * (σ + 1) ^ 3 * w ^ 5) / (1728 * σ ^ 6 * (σ + 1) ^ 2)

/-- The divided difference of `−Π₁` in `h`. -/
noncomputable def smJ (σ w p0 p1 : ℝ) : ℝ :=
  (σ ^ 2 - 1) * (p1 ^ 2 + p1 * p0 + p0 ^ 2) + (1 - (σ ^ 2 - 1)) * w * (p1 + p0) / σ -
    w ^ 2 / σ ^ 2

theorem smPi1_sub (σ w h d : ℝ) (hσ : 0 < σ) :
    smPi1 σ w (h + d) - smPi1 σ w h = -d * smJ σ w (1 - w * h) (1 - w * (h + d)) := by
  unfold smPi1 smJ
  field_simp
  ring

theorem smPi1_base (σ w : ℝ) (hσ : 0 < σ) :
    smPi1 σ w (smHs σ + smK1 σ * w) - (σ ^ 2 - 1 + w) * w * smK1 σ = smB σ w := by
  have h1 : σ + 1 ≠ 0 := by positivity
  unfold smPi1 smHs smK1 smB
  field_simp
  ring

/-- `S = (μ + w) w H′ − Π₁(w, H) = cw²(2(μ + w) + J) − B`. -/
theorem smS_eq (σ c w : ℝ) (hσ : 0 < σ) :
    (σ ^ 2 - 1 + w) * w * (smK1 σ + 2 * c * w) - smPi1 σ w (smH σ c w) =
      c * w ^ 2 * (2 * (σ ^ 2 - 1 + w) +
        smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * smH σ c w)) - smB σ w := by
  have h := smPi1_sub σ w (smHs σ + smK1 σ * w) (c * w ^ 2) hσ
  have hb := smPi1_base σ w hσ
  have e : smH σ c w = smHs σ + smK1 σ * w + c * w ^ 2 := rfl
  rw [e]
  linear_combination -h - hb

theorem smPi1_mul (σ w H : ℝ) :
    w * smPi1 σ w H = (σ ^ 2 - 1) * ((1 - w * H) ^ 3 - 1) +
      (1 - (σ ^ 2 - 1)) * w * (1 - w * H) ^ 2 / σ - w - w ^ 2 * (1 - w * H) / σ ^ 2 := by
  unfold smPi1; ring

/-- The derivative of `Λ(q_b) − Υ`, algebraically. -/
theorem smG_alg {σ w H H' : ℝ} (hσ : 0 < σ) (hμ : σ ^ 2 - 1 ≠ 0) (hψ : 1 - w * H ≠ 0)
    (h1 : 1 - w / (σ * (1 - w * H)) ≠ 0) (h2 : σ ^ 2 - 1 + w / (σ * (1 - w * H)) ≠ 0)
    (hu : σ ^ 2 - 1 + w ≠ 0) :
    (1 / (1 - w / (σ * (1 - w * H))) - 1 / (1 + w / (σ * (1 - w * H)) / (σ ^ 2 - 1))) *
        ((1 + w ^ 2 * H') / (σ * (1 - w * H) ^ 2)) - (1 - 1 / (1 + w / (σ ^ 2 - 1))) =
      w ^ 2 * ((σ ^ 2 - 1 + w) * w * H' - smPi1 σ w H) /
        ((σ ^ 2 - 1 + w) * (1 - w / (σ * (1 - w * H))) *
          (σ ^ 2 - 1 + w / (σ * (1 - w * H))) * (1 - w * H) ^ 3) := by
  have hP := smPi1_mul σ w H
  have hnum : w ^ 2 * ((σ ^ 2 - 1 + w) * w * H' - smPi1 σ w H) =
      w * ((σ ^ 2 - 1 + w) * w ^ 2 * H' - w * smPi1 σ w H) := by ring
  rw [hnum, hP]
  generalize 1 - w * H = ψ at *
  have e1 : 1 - w / (σ * ψ) = (σ * ψ - w) / (σ * ψ) := by field_simp
  have e2 : σ ^ 2 - 1 + w / (σ * ψ) = ((σ ^ 2 - 1) * (σ * ψ) + w) / (σ * ψ) := by field_simp
  have n1 : σ * ψ - w ≠ 0 := by
    intro h; rw [e1, h, zero_div] at h1; exact h1 rfl
  have n2 : (σ ^ 2 - 1) * (σ * ψ) + w ≠ 0 := by
    intro h; rw [e2, h, zero_div] at h2; exact h2 rfl
  have e3 : 1 + w / (σ * ψ) / (σ ^ 2 - 1) =
      ((σ ^ 2 - 1) * (σ * ψ) + w) / (σ * ψ * (σ ^ 2 - 1)) := by
    field_simp
  have e4 : 1 - 1 / (1 + w / (σ ^ 2 - 1)) = w / (σ ^ 2 - 1 + w) := by field_simp; ring
  have key : σ ^ 2 * (σ ^ 2 - 1 + w) - ψ * (σ * ψ - w) * ((σ ^ 2 - 1) * (σ * ψ) + w) =
      -(σ ^ 2 * ((σ ^ 2 - 1) * (ψ ^ 3 - 1) + (1 - (σ ^ 2 - 1)) * w * ψ ^ 2 / σ - w -
        w ^ 2 * ψ / σ ^ 2)) := by
    field_simp
    ring
  have hdiff : (σ ^ 2 - 1) * (σ * ψ) + w - (σ ^ 2 - 1) * (σ * ψ - w) = σ ^ 2 * w := by ring
  rw [e3, e4, e1, e2, one_div_div, one_div_div]
  generalize σ * ψ - w = A at *
  generalize (σ ^ 2 - 1) * (σ * ψ) + w = Bq at *
  have s1 : σ * ψ / A - σ * ψ * (σ ^ 2 - 1) / Bq = σ * ψ * (σ ^ 2 * w) / (A * Bq) := by
    rw [div_sub_div _ _ n1 n2]
    congr 1
    linear_combination σ * ψ * hdiff
  rw [s1]
  have t1 : σ * ψ * (σ ^ 2 * w) / (A * Bq) * ((1 + w ^ 2 * H') / (σ * ψ ^ 2)) =
      σ ^ 2 * w * (1 + w ^ 2 * H') / (A * Bq * ψ) := by
    field_simp
  have hD : (σ ^ 2 - 1 + w) * (A / (σ * ψ)) * (Bq / (σ * ψ)) * ψ ^ 3 =
      A * Bq * ψ * (σ ^ 2 - 1 + w) / σ ^ 2 := by
    field_simp
  have dA : A * Bq * ψ ≠ 0 := mul_ne_zero (mul_ne_zero n1 n2) hψ
  rw [t1, hD, div_div_eq_mul_div, div_sub_div _ _ dA hu,
    div_eq_div_iff (mul_ne_zero dA hu) (mul_ne_zero dA hu)]
  linear_combination (A * Bq * ψ * (σ ^ 2 - 1 + w) * w) * key

theorem smB_bound {σ w : ℝ} (h1 : 1 ≤ σ) (h2 : σ ^ 2 ≤ 2) (hw : |w| ≤ 1) :
    |smB σ w| ≤ w ^ 2 * (σ ^ 2 - 1 + |w|) := by
  have hσ0 : 0 < σ := by linarith
  have hσ32 : σ ≤ 3 / 2 := by nlinarith
  have ha := abs_nonneg w
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = σ ^ 2 - 1 := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by rw [hμ]; nlinarith
  have hμe : (σ - 1) * (σ + 1) = μ := by rw [hμ]; ring
  have hs1 : 0 ≤ σ - 1 := by linarith
  have hsq : (σ - 1) ^ 2 ≤ μ / 4 := by rw [← hμe]; nlinarith
  have hσ2 : σ ^ 2 ≤ 9 / 4 := by nlinarith
  have hσ3 : σ ^ 3 ≤ 27 / 8 := by nlinarith
  have hP : 8 * σ ^ 2 + 17 * σ + 8 ≤ 52 := by nlinarith
  have hp1 : (σ + 1) ^ 2 ≤ 25 / 4 := by nlinarith
  have hD : 6912 ≤ 1728 * σ ^ 6 * (σ + 1) ^ 2 := by
    have a1 : 1 ≤ σ ^ 6 := one_le_pow₀ h1
    have a2 : 4 ≤ (σ + 1) ^ 2 := by nlinarith
    nlinarith
  have hD0 : 0 < 1728 * σ ^ 6 * (σ + 1) ^ 2 := by positivity
  have T1 : 16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8) ≤ 702 * μ := by
    calc 16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8)
        ≤ 16 * (27 / 8) * (μ / 4) * 52 := by gcongr
      _ = 702 * μ := by ring
  have T1n : 0 ≤ 16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8) := by positivity
  have hc : 12 * σ ^ 2 * (σ + 1) ^ 2 ≤ 169 := by
    calc 12 * σ ^ 2 * (σ + 1) ^ 2 ≤ 12 * (9 / 4) * (25 / 4) := by gcongr
      _ ≤ 169 := by norm_num
  have hc0 : 0 ≤ 12 * σ ^ 2 * (σ + 1) ^ 2 := by positivity
  have hw2a : w ^ 2 ≤ |w| := by rw [← sq_abs]; nlinarith
  have hw3 : |w| ^ 3 ≤ 1 := pow_le_one₀ ha hw
  have T2 : |12 * σ ^ 2 * (σ + 1) ^ 2 * μ * w| ≤ 169 * μ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 12 * σ ^ 2 * (σ + 1) ^ 2 * μ * |w| ≤ 169 * μ * 1 := by gcongr
      _ = 169 * μ := mul_one _
  have T3 : |12 * σ ^ 2 * (σ + 1) ^ 2 * w ^ 2| ≤ 169 * |w| := by
    rw [abs_mul, abs_of_nonneg hc0, abs_of_nonneg (sq_nonneg w)]
    exact mul_le_mul hc hw2a (sq_nonneg w) (by norm_num)
  have T4 : |(σ + 1) ^ 2 * μ * w ^ 3| ≤ 7 * μ := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    calc (σ + 1) ^ 2 * μ * |w| ^ 3 ≤ 25 / 4 * μ * 1 := by gcongr
      _ ≤ 7 * μ := by nlinarith
  have hN : |-(16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8)) -
      12 * σ ^ 2 * (σ + 1) ^ 2 * μ * w + 12 * σ ^ 2 * (σ + 1) ^ 2 * w ^ 2 +
      (σ + 1) ^ 2 * μ * w ^ 3| ≤ 6912 * (μ + |w|) := by
    have a1 : |-(16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8))| ≤ 702 * μ := by
      rw [abs_neg, abs_of_nonneg T1n]; exact T1
    refine (abs_add_le _ _).trans ?_
    have b1 := abs_add_le (-(16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8)) -
      12 * σ ^ 2 * (σ + 1) ^ 2 * μ * w) (12 * σ ^ 2 * (σ + 1) ^ 2 * w ^ 2)
    have b2 := abs_sub (-(16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8)))
      (12 * σ ^ 2 * (σ + 1) ^ 2 * μ * w)
    linarith
  have hD0' : (1728 * σ ^ 6 * (σ + 1) ^ 2) ≠ 0 := hD0.ne'
  have hrew : smB σ w = w ^ 2 * (-(16 * σ ^ 3 * (σ - 1) ^ 2 * (8 * σ ^ 2 + 17 * σ + 8)) -
      12 * σ ^ 2 * (σ + 1) ^ 2 * μ * w + 12 * σ ^ 2 * (σ + 1) ^ 2 * w ^ 2 +
      (σ + 1) ^ 2 * μ * w ^ 3) / (1728 * σ ^ 6 * (σ + 1) ^ 2) := by
    rw [smB, ← hμe]; ring
  rw [hrew, abs_div, abs_of_pos hD0, div_le_iff₀ hD0, abs_mul, abs_of_nonneg (sq_nonneg w),
    ← hμ]
  have h3 : 0 ≤ w ^ 2 * (μ + |w|) := by positivity
  have h4 := mul_le_mul_of_nonneg_left hD h3
  have h5 := mul_le_mul_of_nonneg_left hN (sq_nonneg w)
  linarith

/-! ### Sizes -/

theorem smHs_bounds {σ : ℝ} (h1 : 1 ≤ σ) : -(1 / 2) ≤ smHs σ ∧ smHs σ ≤ 0 := by
  have hσ0 : 0 < σ := by linarith
  have hd : 0 < 3 * σ * (σ + 1) := by positivity
  unfold smHs
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le

theorem smK1_bounds {σ : ℝ} (h1 : 1 ≤ σ) : -(1 / 12) ≤ smK1 σ ∧ smK1 σ ≤ 0 := by
  have hσ0 : 0 < σ := by linarith
  have hd : 0 < 12 * σ ^ 2 := by positivity
  unfold smK1
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le

theorem smH_mul_abs {σ c w r : ℝ} (h1 : 1 ≤ σ) (hc : |c| ≤ 10) (hw : |w| ≤ r) :
    |w * smH σ c w| ≤ r * (1 / 2 + r / 12 + 10 * r ^ 2) := by
  obtain ⟨a1, a2⟩ := smHs_bounds h1
  obtain ⟨b1, b2⟩ := smK1_bounds h1
  have hr : 0 ≤ r := (abs_nonneg w).trans hw
  have hH : |smH σ c w| ≤ 1 / 2 + r / 12 + 10 * r ^ 2 := by
    unfold smH
    have e1 : |smHs σ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have e2 : |smK1 σ * w| ≤ r / 12 := by
      rw [abs_mul]
      have : |smK1 σ| ≤ 1 / 12 := by rw [abs_le]; constructor <;> linarith
      calc |smK1 σ| * |w| ≤ 1 / 12 * r := mul_le_mul this hw (abs_nonneg _) (by norm_num)
        _ = r / 12 := by ring
    have e3 : |c * w ^ 2| ≤ 10 * r ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity) (by norm_num)
    calc |smHs σ + smK1 σ * w + c * w ^ 2| ≤ |smHs σ + smK1 σ * w| + |c * w ^ 2| :=
          abs_add_le _ _
      _ ≤ |smHs σ| + |smK1 σ * w| + |c * w ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  rw [abs_mul]
  exact mul_le_mul hw hH (abs_nonneg _) hr

/-- On the right, `0 ≤ w ≤ 1/4`: `ψ = 1 − wH ∈ [7/10, 13/10]`. -/
theorem smPsi_right {σ c w : ℝ} (h1 : 1 ≤ σ) (hc : |c| ≤ 10) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 4) :
    7 / 10 ≤ 1 - w * smH σ c w ∧ 1 - w * smH σ c w ≤ 13 / 10 := by
  have h := smH_mul_abs (r := 1 / 4) h1 hc (by rw [abs_of_nonneg hw0]; exact hw)
  have := abs_le.1 h
  constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]

/-- On the left, `−1/10 ≤ w ≤ 0`: `ψ = 1 − wH ∈ [93/100, 107/100]`. -/
theorem smPsi_left {σ c w : ℝ} (h1 : 1 ≤ σ) (hc : |c| ≤ 10) (hw0 : w ≤ 0)
    (hw : -(1 / 10) ≤ w) :
    93 / 100 ≤ 1 - w * smH σ c w ∧ 1 - w * smH σ c w ≤ 107 / 100 := by
  have h := smH_mul_abs (r := 1 / 10) h1 hc (by rw [abs_of_nonpos hw0]; linarith)
  have := abs_le.1 h
  constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]

/-! ### The sign of `S` -/

/-- On the right: `2(μ + w) + J ≥ μ + w`. -/
theorem smX_right {σ w p0 p1 : ℝ} (h1 : 1 ≤ σ) (h2 : σ ^ 2 ≤ 2) (hw0 : 0 ≤ w) (hw : w ≤ 1)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) :
    σ ^ 2 - 1 + w ≤ 2 * (σ ^ 2 - 1 + w) + smJ σ w p0 p1 := by
  have hσ0 : 0 < σ := by linarith
  have hμ0 : 0 ≤ σ ^ 2 - 1 := by nlinarith
  have a1 : 0 ≤ (σ ^ 2 - 1) * (p1 ^ 2 + p1 * p0 + p0 ^ 2) := by positivity
  have a2 : 0 ≤ (1 - (σ ^ 2 - 1)) * w * (p1 + p0) / σ :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hw0) (by linarith)) hσ0.le
  have a3 : w ^ 2 / σ ^ 2 ≤ w := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold smJ; linarith

/-- On the left (`w = −t`, `t ≤ μ`, `t ≤ 1/10`): `2(μ + w) + J ≥ 3μ/10`. -/
theorem smX_left {σ w p0 p1 : ℝ} (h1 : 1 ≤ σ) (h2 : σ ^ 2 ≤ 2) (hw0 : w ≤ 0)
    (hw : -(1 / 10) ≤ w) (hwμ : -(σ ^ 2 - 1) ≤ w)
    (hp0 : 93 / 100 ≤ p0) (hp0' : p0 ≤ 107 / 100) (hp1 : 93 / 100 ≤ p1)
    (hp1' : p1 ≤ 107 / 100) :
    3 / 10 * (σ ^ 2 - 1) ≤ 2 * (σ ^ 2 - 1 + w) + smJ σ w p0 p1 := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = σ ^ 2 - 1 := ⟨_, rfl⟩
  rw [← hμ] at hwμ ⊢
  have hμ0 : 0 ≤ μ := by rw [hμ]; nlinarith
  have hμ1 : μ ≤ 1 := by rw [hμ]; linarith
  have a1 : 2594 / 1000 * μ ≤ μ * (p1 ^ 2 + p1 * p0 + p0 ^ 2) := by
    have : 2594 / 1000 ≤ p1 ^ 2 + p1 * p0 + p0 ^ 2 := by nlinarith
    nlinarith
  have a2 : 214 / 100 * w ≤ (1 - μ) * w * (p1 + p0) / σ := by
    rw [le_div_iff₀ hσ0]
    have hk : (1 - μ) * (p1 + p0) ≤ 214 / 100 * σ := by
      have : (1 - μ) * (p1 + p0) ≤ 1 * (214 / 100) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      nlinarith
    have hk0 : 0 ≤ (1 - μ) * (p1 + p0) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have a3 : w ^ 2 / σ ^ 2 ≤ -(w / 10) := by
    rw [div_le_iff₀ (by positivity)]
    have : w ^ 2 ≤ -(w / 10) := by nlinarith
    have : 1 ≤ σ ^ 2 := by nlinarith
    nlinarith
  have e : smJ σ w p0 p1 = μ * (p1 ^ 2 + p1 * p0 + p0 ^ 2) + (1 - μ) * w * (p1 + p0) / σ -
      w ^ 2 / σ ^ 2 := by rw [smJ, hμ]
  rw [e]
  linarith

/-! ### `G = Λ(q_b) − Υ` -/

/-- `G(w) = Λ(q_b(w)) − Υ(w)`. -/
noncomputable def smG (σ c w : ℝ) : ℝ := smL (σ ^ 2 - 1) (smQb σ c w) - smU (σ ^ 2 - 1) w

/-- `S = (μ + w) w H′ − Π₁(w, H)`. -/
noncomputable def smS (σ c w : ℝ) : ℝ :=
  (σ ^ 2 - 1 + w) * w * (smK1 σ + 2 * c * w) - smPi1 σ w (smH σ c w)

theorem smG_zero (σ c : ℝ) : smG σ c 0 = 0 := by
  simp [smG, smQb, smL_zero, smU_zero]

theorem hasDerivAt_smH (σ c w : ℝ) : HasDerivAt (smH σ c) (smK1 σ + 2 * c * w) w := by
  have h := (((hasDerivAt_id w).const_mul (smK1 σ)).const_add (smHs σ)).add
    (((hasDerivAt_id w).pow 2).const_mul c)
  have h' : HasDerivAt (smH σ c) (smK1 σ * 1 + c * (((2 : ℕ) : ℝ) * id w ^ (2 - 1) * 1)) w := h
  refine h'.congr_deriv ?_
  simp only [id]; ring

theorem hasDerivAt_smQb {σ c w : ℝ} (hσ : 0 < σ) (hψ : 1 - w * smH σ c w ≠ 0) :
    HasDerivAt (smQb σ c)
      ((1 + w ^ 2 * (smK1 σ + 2 * c * w)) / (σ * (1 - w * smH σ c w) ^ 2)) w := by
  have hH := hasDerivAt_smH σ c w
  have hd : HasDerivAt (fun s => σ * (1 - s * smH σ c s))
      (σ * (0 - (1 * smH σ c w + w * (smK1 σ + 2 * c * w)))) w :=
    (((hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_id w).mul hH)).const_mul σ)
  have h := (hasDerivAt_id w).div hd (mul_ne_zero hσ.ne' hψ)
  have h' : HasDerivAt (smQb σ c) ((1 * (σ * (1 - w * smH σ c w)) -
      w * (σ * (0 - (1 * smH σ c w + w * (smK1 σ + 2 * c * w))))) /
      (σ * (1 - w * smH σ c w)) ^ 2) w := h
  refine h'.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_smG {σ c w : ℝ} (hσ : 1 < σ) (hu : -(σ ^ 2 - 1) < w)
    (hψ : 0 < 1 - w * smH σ c w) (hq1 : smQb σ c w < 1) (hq2 : -(σ ^ 2 - 1) < smQb σ c w) :
    HasDerivAt (smG σ c)
      (w ^ 2 * smS σ c w / ((σ ^ 2 - 1 + w) * (1 - smQb σ c w) * (σ ^ 2 - 1 + smQb σ c w) *
        (1 - w * smH σ c w) ^ 3)) w := by
  have hσ0 : 0 < σ := by linarith
  have hμ : 0 < σ ^ 2 - 1 := by nlinarith
  have hL := (hasDerivAt_smL hμ hq1 hq2).comp w (hasDerivAt_smQb hσ0 hψ.ne')
  have h := hL.sub (hasDerivAt_smU hμ hu)
  refine h.congr_deriv ?_
  have := smG_alg (σ := σ) (w := w) (H := smH σ c w) (H' := smK1 σ + 2 * c * w) hσ0 hμ.ne'
    hψ.ne' (by unfold smQb at hq1; linarith) (by unfold smQb at hq2; linarith) (by linarith)
  unfold smS smQb
  rw [← this]

theorem smG_den_pos {σ c w : ℝ} (hu : -(σ ^ 2 - 1) < w)
    (hψ : 0 < 1 - w * smH σ c w) (hq1 : smQb σ c w < 1) (hq2 : -(σ ^ 2 - 1) < smQb σ c w) :
    0 < (σ ^ 2 - 1 + w) * (1 - smQb σ c w) * (σ ^ 2 - 1 + smQb σ c w) *
      (1 - w * smH σ c w) ^ 3 :=
  mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (pow_pos hψ 3)

theorem smG_monotoneOn {σ c a0 b0 : ℝ} (hσ : 1 < σ)
    (hdom : ∀ w ∈ Icc a0 b0, -(σ ^ 2 - 1) < w ∧ 0 < 1 - w * smH σ c w ∧ smQb σ c w < 1 ∧
      -(σ ^ 2 - 1) < smQb σ c w)
    (hS : ∀ w ∈ Icc a0 b0, 0 ≤ smS σ c w) : MonotoneOn (smG σ c) (Icc a0 b0) := by
  have hd : ∀ w ∈ Icc a0 b0, HasDerivAt (smG σ c)
      (w ^ 2 * smS σ c w / ((σ ^ 2 - 1 + w) * (1 - smQb σ c w) * (σ ^ 2 - 1 + smQb σ c w) *
        (1 - w * smH σ c w) ^ 3)) w := fun w hw =>
    hasDerivAt_smG hσ (hdom w hw).1 (hdom w hw).2.1 (hdom w hw).2.2.1 (hdom w hw).2.2.2
  refine monotoneOn_of_deriv_nonneg (convex_Icc a0 b0)
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
    (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
    fun w hw => ?_
  have hw' := interior_subset hw
  rw [(hd w hw').deriv]
  exact div_nonneg (mul_nonneg (sq_nonneg w) (hS w hw'))
    (smG_den_pos (hdom w hw').1 (hdom w hw').2.1 (hdom w hw').2.2.1 (hdom w hw').2.2.2).le

theorem smG_antitoneOn {σ c a0 b0 : ℝ} (hσ : 1 < σ)
    (hdom : ∀ w ∈ Icc a0 b0, -(σ ^ 2 - 1) < w ∧ 0 < 1 - w * smH σ c w ∧ smQb σ c w < 1 ∧
      -(σ ^ 2 - 1) < smQb σ c w)
    (hS : ∀ w ∈ Icc a0 b0, smS σ c w ≤ 0) : AntitoneOn (smG σ c) (Icc a0 b0) := by
  have hd : ∀ w ∈ Icc a0 b0, HasDerivAt (smG σ c)
      (w ^ 2 * smS σ c w / ((σ ^ 2 - 1 + w) * (1 - smQb σ c w) * (σ ^ 2 - 1 + smQb σ c w) *
        (1 - w * smH σ c w) ^ 3)) w := fun w hw =>
    hasDerivAt_smG hσ (hdom w hw).1 (hdom w hw).2.1 (hdom w hw).2.2.1 (hdom w hw).2.2.2
  refine antitoneOn_of_deriv_nonpos (convex_Icc a0 b0)
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
    (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
    fun w hw => ?_
  have hw' := interior_subset hw
  rw [(hd w hw').deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) (hS w hw'))
    (smG_den_pos (hdom w hw').1 (hdom w hw').2.1 (hdom w hw').2.2.1 (hdom w hw').2.2.2).le

/-- The sign of `S` on the right. -/
theorem smS_right {σ w : ℝ} (h1 : 1 ≤ σ) (h2 : σ ^ 2 ≤ 2) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 4) :
    0 ≤ smS σ 10 w ∧ smS σ (-10) w ≤ 0 := by
  have hσ0 : 0 < σ := by linarith
  have hμ0 : 0 ≤ σ ^ 2 - 1 := by nlinarith
  have hB := smB_bound h1 h2 (by rw [abs_of_nonneg hw0]; linarith : |w| ≤ 1)
  rw [abs_of_nonneg hw0] at hB
  have hBb := abs_le.1 hB
  have p0 := smPsi_right (c := 0) h1 (by norm_num) hw0 hw
  have e0 : smH σ 0 w = smHs σ + smK1 σ * w := by simp [smH]
  rw [e0] at p0
  have hk : 0 ≤ w ^ 2 * (σ ^ 2 - 1 + w) := by positivity
  constructor
  · have p1 := smPsi_right (c := 10) h1 (by norm_num) hw0 hw
    have hX := smX_right (p0 := 1 - w * (smHs σ + smK1 σ * w)) (p1 := 1 - w * smH σ 10 w)
      h1 h2 hw0 (by linarith) (by linarith [p0.1]) (by linarith [p1.1])
    rw [smS, smS_eq σ 10 w hσ0]
    have := mul_le_mul_of_nonneg_left hX (sq_nonneg w)
    nlinarith
  · have p1 := smPsi_right (c := -10) h1 (by norm_num) hw0 hw
    have hX := smX_right (p0 := 1 - w * (smHs σ + smK1 σ * w)) (p1 := 1 - w * smH σ (-10) w)
      h1 h2 hw0 (by linarith) (by linarith [p0.1]) (by linarith [p1.1])
    rw [smS, smS_eq σ (-10) w hσ0]
    have := mul_le_mul_of_nonneg_left hX (sq_nonneg w)
    nlinarith

/-- The sign of `S` on the left. -/
theorem smS_left {σ w : ℝ} (h1 : 1 ≤ σ) (h2 : σ ^ 2 ≤ 2) (hw0 : w ≤ 0) (hw : -(1 / 10) ≤ w)
    (hwμ : -(σ ^ 2 - 1) ≤ w) : 0 ≤ smS σ 10 w ∧ smS σ (-10) w ≤ 0 := by
  have hσ0 : 0 < σ := by linarith
  have hμ0 : 0 ≤ σ ^ 2 - 1 := by nlinarith
  have hB := smB_bound h1 h2 (by rw [abs_of_nonpos hw0]; linarith : |w| ≤ 1)
  rw [abs_of_nonpos hw0] at hB
  have hBb := abs_le.1 hB
  have p0 := smPsi_left (c := 0) h1 (by norm_num) hw0 hw
  have e0 : smH σ 0 w = smHs σ + smK1 σ * w := by simp [smH]
  rw [e0] at p0
  have hB2 : w ^ 2 * (σ ^ 2 - 1 + -w) ≤ w ^ 2 * (2 * (σ ^ 2 - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w)
  constructor
  · have p1 := smPsi_left (c := 10) h1 (by norm_num) hw0 hw
    have hX := smX_left (p0 := 1 - w * (smHs σ + smK1 σ * w)) (p1 := 1 - w * smH σ 10 w)
      h1 h2 hw0 hw hwμ p0.1 p0.2 p1.1 p1.2
    rw [smS, smS_eq σ 10 w hσ0]
    have := mul_le_mul_of_nonneg_left hX (sq_nonneg w)
    nlinarith
  · have p1 := smPsi_left (c := -10) h1 (by norm_num) hw0 hw
    have hX := smX_left (p0 := 1 - w * (smHs σ + smK1 σ * w)) (p1 := 1 - w * smH σ (-10) w)
      h1 h2 hw0 hw hwμ p0.1 p0.2 p1.1 p1.2
    rw [smS, smS_eq σ (-10) w hσ0]
    have := mul_le_mul_of_nonneg_left hX (sq_nonneg w)
    nlinarith

/-! ### The inner bounds -/

theorem smH_eq_div {σ q w : ℝ} (hσ : 0 < σ) (hq : q ≠ 0) (hw : w ≠ 0) :
    1 / w - 1 / (σ * q) = (1 - w / (σ * q)) / w := by
  field_simp

/-- Near `w = 0`, on the right: `H₋(w) ≤ h̃ ≤ H₊(w)`. -/
theorem smInner_right {σ q w : ℝ} (hσ : 1 < σ) (h2 : σ ^ 2 ≤ 2) (hw0 : 0 < w) (hw : w ≤ 1 / 4)
    (hq0 : 0 < q) (hq1 : q < 1) (heq : smL (σ ^ 2 - 1) q = smU (σ ^ 2 - 1) w) :
    smH σ (-10) w ≤ 1 / w - 1 / (σ * q) ∧ 1 / w - 1 / (σ * q) ≤ smH σ 10 w := by
  have hσ0 : 0 < σ := by linarith
  have hμ : 0 < σ ^ 2 - 1 := by nlinarith
  have dom : ∀ c : ℝ, |c| ≤ 10 → ∀ s ∈ Icc 0 w, -(σ ^ 2 - 1) < s ∧ 0 < 1 - s * smH σ c s ∧
      smQb σ c s < 1 ∧ -(σ ^ 2 - 1) < smQb σ c s ∧ 0 ≤ smQb σ c s := by
    intro c hc s hs
    have hp := smPsi_right hσ.le hc hs.1 (hs.2.trans hw)
    have hψ : 0 < 1 - s * smH σ c s := by linarith [hp.1]
    have hd : 0 < σ * (1 - s * smH σ c s) := mul_pos hσ0 hψ
    have hq0' : 0 ≤ smQb σ c s := div_nonneg hs.1 hd.le
    refine ⟨by linarith [hs.1], hψ, ?_, by linarith, hq0'⟩
    rw [smQb, div_lt_one hd]
    nlinarith [hs.2]
  have hsign : ∀ s ∈ Icc 0 w, 0 ≤ smS σ 10 s ∧ smS σ (-10) s ≤ 0 := fun s hs =>
    smS_right hσ.le h2 hs.1 (hs.2.trans hw)
  have hw' : w ≠ 0 := hw0.ne'
  have hin0 : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw0.le⟩
  have hinw : w ∈ Icc 0 w := ⟨hw0.le, le_rfl⟩
  rw [smH_eq_div hσ0 hq0.ne' hw']
  constructor
  · -- lower barrier
    have hd := dom (-10) (by norm_num)
    have hanti := smG_antitoneOn hσ (fun s hs => ⟨(hd s hs).1, (hd s hs).2.1, (hd s hs).2.2.1,
      (hd s hs).2.2.2.1⟩) (fun s hs => (hsign s hs).2)
    have hG := hanti hin0 hinw hw0.le
    rw [smG_zero, smG, ← heq, sub_nonpos] at hG
    have hle := ((smL_strictMonoOn hμ).le_iff_le ⟨(hd w hinw).2.2.2.2, (hd w hinw).2.2.1⟩
      ⟨hq0.le, hq1⟩).1 hG
    have hψ := (hd w hinw).2.1
    rw [smQb, div_le_iff₀ (mul_pos hσ0 hψ)] at hle
    rw [le_div_iff₀ hw0]
    have : w / (σ * q) ≤ 1 - w * smH σ (-10) w := by
      rw [div_le_iff₀ (mul_pos hσ0 hq0)]; nlinarith
    linarith
  · have hd := dom 10 (by norm_num)
    have hmono := smG_monotoneOn hσ (fun s hs => ⟨(hd s hs).1, (hd s hs).2.1, (hd s hs).2.2.1,
      (hd s hs).2.2.2.1⟩) (fun s hs => (hsign s hs).1)
    have hG := hmono hin0 hinw hw0.le
    rw [smG_zero, smG, ← heq, sub_nonneg] at hG
    have hle := ((smL_strictMonoOn hμ).le_iff_le ⟨hq0.le, hq1⟩
      ⟨(hd w hinw).2.2.2.2, (hd w hinw).2.2.1⟩).1 hG
    have hψ := (hd w hinw).2.1
    rw [smQb, le_div_iff₀ (mul_pos hσ0 hψ)] at hle
    rw [div_le_iff₀ hw0]
    have : 1 - w * smH σ 10 w ≤ w / (σ * q) := by
      rw [le_div_iff₀ (mul_pos hσ0 hq0)]; nlinarith
    linarith

theorem smQb_mono_left {σ c s1 s2 : ℝ} (h1 : 1 ≤ σ) (hc : |c| ≤ 10) (hs1 : -(1 / 10) ≤ s1)
    (h12 : s1 ≤ s2) (hs2 : s2 ≤ 0) : smQb σ c s1 ≤ smQb σ c s2 := by
  have hσ0 : 0 < σ := by linarith
  have p1 := smPsi_left h1 hc (h12.trans hs2) hs1
  have p2 := smPsi_left h1 hc hs2 (hs1.trans h12)
  have d1 : 0 < σ * (1 - s1 * smH σ c s1) := mul_pos hσ0 (by linarith [p1.1])
  have d2 : 0 < σ * (1 - s2 * smH σ c s2) := mul_pos hσ0 (by linarith [p2.1])
  rw [smQb, smQb, div_le_div_iff₀ d1 d2]
  obtain ⟨b1, b2⟩ := smK1_bounds h1
  have hcb := abs_le.1 hc
  have hk : |smK1 σ + c * (s1 + s2)| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith
  have hss : 0 ≤ s1 * s2 := mul_nonneg_of_nonpos_of_nonpos (h12.trans hs2) hs2
  have hss' : s1 * s2 ≤ 1 / 100 := by nlinarith
  have hbr : 0 ≤ 1 + s1 * s2 * (smK1 σ + c * (s1 + s2)) := by
    have := abs_le.1 hk
    nlinarith
  have hkey : s2 * (1 - s1 * smH σ c s1) - s1 * (1 - s2 * smH σ c s2) =
      (s2 - s1) * (1 + s1 * s2 * (smK1 σ + c * (s1 + s2))) := by
    unfold smH; ring
  have hnn : 0 ≤ s2 * (1 - s1 * smH σ c s1) - s1 * (1 - s2 * smH σ c s2) := by
    rw [hkey]; exact mul_nonneg (by linarith) hbr
  nlinarith

theorem smQb_gt_left {σ s : ℝ} (hσ : 1 < σ) (h2 : σ ^ 2 ≤ 2) (hs0 : s ≤ 0)
    (hs : -(1 / 10) ≤ s) (hsμ : -(σ ^ 2 - 1) < s) : -(σ ^ 2 - 1) < smQb σ 10 s := by
  have hσ0 : 0 < σ := by linarith
  have hμ : 0 < σ ^ 2 - 1 := by nlinarith
  have hp := smPsi_left hσ.le (by norm_num : |(10 : ℝ)| ≤ 10) hs0 hs
  have hd : 0 < σ * (1 - s * smH σ 10 s) := mul_pos hσ0 (by linarith [hp.1])
  rw [smQb, lt_div_iff₀ hd]
  have hid : (σ ^ 2 - 1) * (σ * (1 - s * smH σ 10 s)) + s =
      (σ ^ 2 - 1 + s) * (1 + (σ ^ 2 - 1) * (σ + 2) / (3 * (σ + 1)) -
        (σ ^ 2 - 1) * (σ ^ 2 - 1 - s) / (12 * σ)) +
      (σ ^ 2 - 1) * (σ - 1) ^ 4 / (12 * σ) - 10 * (σ ^ 2 - 1) * σ * s ^ 3 := by
    have : σ + 1 ≠ 0 := by positivity
    unfold smH smHs smK1
    field_simp
    ring
  have hbr : 0 < 1 + (σ ^ 2 - 1) * (σ + 2) / (3 * (σ + 1)) -
      (σ ^ 2 - 1) * (σ ^ 2 - 1 - s) / (12 * σ) := by
    have a1 : 0 ≤ (σ ^ 2 - 1) * (σ + 2) / (3 * (σ + 1)) := by positivity
    have a2 : (σ ^ 2 - 1) * (σ ^ 2 - 1 - s) / (12 * σ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (σ ^ 2 - 1) * (σ ^ 2 - 1 - s) ≤ 1 * 2 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      nlinarith
    linarith
  have t1 : 0 < (σ ^ 2 - 1 + s) * (1 + (σ ^ 2 - 1) * (σ + 2) / (3 * (σ + 1)) -
      (σ ^ 2 - 1) * (σ ^ 2 - 1 - s) / (12 * σ)) := mul_pos (by linarith) hbr
  have t2 : 0 ≤ (σ ^ 2 - 1) * (σ - 1) ^ 4 / (12 * σ) := by positivity
  have t3 : 0 ≤ -(10 * (σ ^ 2 - 1) * σ * s ^ 3) := by
    have : s ^ 3 ≤ 0 := by
      have : s ^ 3 = s * s ^ 2 := by ring
      rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hs0 (sq_nonneg s)
    have hk : 0 ≤ 10 * (σ ^ 2 - 1) * σ := by positivity
    nlinarith
  linarith

/-- Near `w = 0`, on the left: `H₋(w) ≤ h̃ ≤ H₊(w)`. -/
theorem smInner_left {σ q w : ℝ} (hσ : 1 < σ) (h2 : σ ^ 2 ≤ 2) (hw0 : w < 0)
    (hw : -(1 / 10) ≤ w) (hwμ : -(σ ^ 2 - 1) < w) (hq0 : q < 0) (hqμ : -(σ ^ 2 - 1) < q)
    (heq : smL (σ ^ 2 - 1) q = smU (σ ^ 2 - 1) w) :
    smH σ (-10) w ≤ 1 / w - 1 / (σ * q) ∧ 1 / w - 1 / (σ * q) ≤ smH σ 10 w := by
  have hσ0 : 0 < σ := by linarith
  have hμ : 0 < σ ^ 2 - 1 := by nlinarith
  have domψ : ∀ c : ℝ, |c| ≤ 10 → ∀ s ∈ Icc w 0, 0 < 1 - s * smH σ c s ∧ smQb σ c s ≤ 0 := by
    intro c hc s hs
    have hp := smPsi_left hσ.le hc hs.2 (hw.trans hs.1)
    have hψ : 0 < 1 - s * smH σ c s := by linarith [hp.1]
    exact ⟨hψ, div_nonpos_of_nonpos_of_nonneg hs.2 (mul_pos hσ0 hψ).le⟩
  have hsign : ∀ s ∈ Icc w 0, 0 ≤ smS σ 10 s ∧ smS σ (-10) s ≤ 0 := fun s hs =>
    smS_left hσ.le h2 hs.2 (hw.trans hs.1) (by linarith [hs.1])
  have hw' : w ≠ 0 := hw0.ne
  have hin0 : (0 : ℝ) ∈ Icc w 0 := ⟨hw0.le, le_rfl⟩
  have hinw : w ∈ Icc w 0 := ⟨le_rfl, hw0.le⟩
  have hσq : σ * q < 0 := mul_neg_of_pos_of_neg hσ0 hq0
  rw [smH_eq_div hσ0 hq0.ne hw']
  constructor
  · -- lower barrier: `q_b ≤ q`
    have hψ := (domψ (-10) (by norm_num) w hinw).1
    have hle : smQb σ (-10) w ≤ q := by
      by_cases hcase : smQb σ (-10) w ≤ -(σ ^ 2 - 1)
      · linarith
      · push Not at hcase
        have hanti := smG_antitoneOn (c := -10) hσ (a0 := w) (b0 := 0)
          (fun s hs => ⟨by linarith [hs.1], (domψ (-10) (by norm_num) s hs).1,
            by linarith [(domψ (-10) (by norm_num) s hs).2],
            lt_of_lt_of_le hcase (smQb_mono_left hσ.le (by norm_num) hw hs.1 hs.2)⟩)
          (fun s hs => (hsign s hs).2)
        have hG := hanti hinw hin0 hw0.le
        rw [smG_zero, smG, ← heq, sub_nonneg] at hG
        exact ((smL_strictAntiOn hμ).le_iff_ge ⟨hqμ, hq0.le⟩
          ⟨hcase, (domψ (-10) (by norm_num) w hinw).2⟩).1 hG
    rw [smQb, div_le_iff₀ (mul_pos hσ0 hψ)] at hle
    rw [le_div_iff_of_neg hw0]
    have : 1 - w * smH σ (-10) w ≤ w / (σ * q) := by
      rw [le_div_iff_of_neg hσq]; nlinarith
    linarith
  · have hψ := (domψ 10 (by norm_num) w hinw).1
    have hmono := smG_monotoneOn (c := 10) hσ (a0 := w) (b0 := 0)
      (fun s hs => ⟨by linarith [hs.1], (domψ 10 (by norm_num) s hs).1,
        by linarith [(domψ 10 (by norm_num) s hs).2],
        smQb_gt_left hσ h2 hs.2 (hw.trans hs.1) (by linarith [hs.1])⟩)
      (fun s hs => (hsign s hs).1)
    have hG := hmono hinw hin0 hw0.le
    rw [smG_zero, smG, ← heq, sub_nonpos] at hG
    have hle := ((smL_strictAntiOn hμ).le_iff_ge
      ⟨smQb_gt_left hσ h2 hw0.le hw hwμ, (domψ 10 (by norm_num) w hinw).2⟩
      ⟨hqμ, hq0.le⟩).1 hG
    rw [smQb, le_div_iff₀ (mul_pos hσ0 hψ)] at hle
    rw [div_le_iff_of_neg hw0]
    have : w / (σ * q) ≤ 1 - w * smH σ 10 w := by
      rw [div_le_iff_of_neg hσq]; nlinarith
    linarith

/-! ### `Θ` near `w = 0` -/

theorem smTheta_eq_Pi1 {σ q w : ℝ} (hσ : 0 < σ) (hq : q ≠ 0) (hw : w ≠ 0) :
    q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) =
      -(q * smPi1 σ w (1 / w - 1 / (σ * q)) / w ^ 2) := by
  unfold smPi1
  field_simp
  ring

theorem smTheta_eq {σ q w : ℝ} (hσ : 0 < σ) (hq : q ≠ 0) (hw : w ≠ 0) :
    q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) -
        (σ ^ 2 - 1) / (12 * σ ^ 3) =
      q * (-smB σ w + (1 / w - 1 / (σ * q) - smHs σ - smK1 σ * w) *
          smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * (1 / w - 1 / (σ * q))) -
        w ^ 2 * smK1 σ * (1 + (σ ^ 2 - 1) * (1 / w - 1 / (σ * q)))) / w ^ 2 := by
  have h1 := smPi1_sub σ w (smHs σ + smK1 σ * w) (1 / w - 1 / (σ * q) - smHs σ - smK1 σ * w) hσ
  have h2 := smPi1_base σ w hσ
  have e : smHs σ + smK1 σ * w + (1 / w - 1 / (σ * q) - smHs σ - smK1 σ * w) =
      1 / w - 1 / (σ * q) := by ring
  rw [e] at h1
  have hPi : smPi1 σ w (1 / w - 1 / (σ * q)) = smB σ w + (σ ^ 2 - 1 + w) * w * smK1 σ -
      (1 / w - 1 / (σ * q) - smHs σ - smK1 σ * w) *
        smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * (1 / w - 1 / (σ * q))) := by
    linear_combination h1 + h2
  have hk : (σ ^ 2 - 1) / (12 * σ ^ 3) = -((σ ^ 2 - 1) * smK1 σ / σ) := by
    unfold smK1; field_simp
  rw [smTheta_eq_Pi1 hσ hq hw, hPi, hk]
  generalize smB σ w = B
  generalize smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * (1 / w - 1 / (σ * q))) = J
  generalize smK1 σ = k
  generalize smHs σ = hs
  field_simp
  ring

theorem smJ_abs {σ w p0 p1 : ℝ} (h1 : 1 ≤ σ) (h2 : σ ^ 2 ≤ 2) (hw : |w| ≤ 1 / 4)
    (hp0 : 0 ≤ p0) (hp0' : p0 ≤ 13 / 10) (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 13 / 10) :
    |smJ σ w p0 p1| ≤ 6 := by
  have hσ0 : 0 < σ := by linarith
  have hμ0 : 0 ≤ σ ^ 2 - 1 := by nlinarith
  have a1 : |(σ ^ 2 - 1) * (p1 ^ 2 + p1 * p0 + p0 ^ 2)| ≤ 507 / 100 := by
    rw [abs_of_nonneg (by positivity)]
    have : p1 ^ 2 + p1 * p0 + p0 ^ 2 ≤ 507 / 100 := by nlinarith
    calc (σ ^ 2 - 1) * (p1 ^ 2 + p1 * p0 + p0 ^ 2) ≤ 1 * (507 / 100) :=
          mul_le_mul (by linarith) this (by positivity) (by norm_num)
      _ = 507 / 100 := one_mul _
  have a2 : |(1 - (σ ^ 2 - 1)) * w * (p1 + p0) / σ| ≤ 65 / 100 := by
    rw [abs_div, abs_of_pos hσ0, div_le_iff₀ hσ0, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - (σ ^ 2 - 1)), abs_of_nonneg (by linarith :
        (0 : ℝ) ≤ p1 + p0)]
    have : (1 - (σ ^ 2 - 1)) * |w| * (p1 + p0) ≤ 1 * (1 / 4) * (26 / 10) := by
      gcongr
      · linarith
      · linarith
    nlinarith
  have a3 : |w ^ 2 / σ ^ 2| ≤ 1 / 16 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : w ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg w]
    nlinarith
  unfold smJ
  calc |(σ ^ 2 - 1) * (p1 ^ 2 + p1 * p0 + p0 ^ 2) + (1 - (σ ^ 2 - 1)) * w * (p1 + p0) / σ -
        w ^ 2 / σ ^ 2|
      ≤ |(σ ^ 2 - 1) * (p1 ^ 2 + p1 * p0 + p0 ^ 2) + (1 - (σ ^ 2 - 1)) * w * (p1 + p0) / σ| +
        |w ^ 2 / σ ^ 2| := abs_sub _ _
    _ ≤ |(σ ^ 2 - 1) * (p1 ^ 2 + p1 * p0 + p0 ^ 2)| +
        |(1 - (σ ^ 2 - 1)) * w * (p1 + p0) / σ| + |w ^ 2 / σ ^ 2| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 6 := by linarith

/-- From the barrier bounds to the bounds on `h̃` and `Θ`. -/
theorem smInner_final {σ q w : ℝ} (hσ : 1 < σ) (h2 : σ ^ 2 ≤ 2) (hw : |w| ≤ 1 / 4)
    (hw0 : w ≠ 0) (hq0 : q ≠ 0)
    (hlo : smH σ (-10) w ≤ 1 / w - 1 / (σ * q)) (hhi : 1 / w - 1 / (σ * q) ≤ smH σ 10 w)
    (hψ1 : 7 / 10 ≤ 1 - w * (1 / w - 1 / (σ * q)))
    (hψ2 : 1 - w * (1 / w - 1 / (σ * q)) ≤ 13 / 10)
    (hψ0 : 7 / 10 ≤ 1 - w * (smHs σ + smK1 σ * w))
    (hψ0' : 1 - w * (smHs σ + smK1 σ * w) ≤ 13 / 10) :
    |1 / w - 1 / (σ * q)| ≤ 2 ∧
      |q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) -
        (σ ^ 2 - 1) / (12 * σ ^ 3)| ≤ 62 * |q| := by
  have hσ0 : 0 < σ := by linarith
  have hμ0 : 0 ≤ σ ^ 2 - 1 := by nlinarith
  obtain ⟨a1, a2⟩ := smHs_bounds hσ.le
  obtain ⟨b1, b2⟩ := smK1_bounds hσ.le
  have hwb := abs_le.1 hw
  have hw2 : w ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
  have hw2pos : 0 < w ^ 2 := by positivity
  have hTh := smTheta_eq hσ0 hq0 hw0
  generalize 1 / w - 1 / (σ * q) = h at *
  unfold smH at hlo hhi
  have hh : |h| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨hh, ?_⟩
  have he : |h - smHs σ - smK1 σ * w| ≤ 10 * w ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hJ := smJ_abs (p0 := 1 - w * (smHs σ + smK1 σ * w)) (p1 := 1 - w * h) hσ.le h2 hw
    (by linarith) hψ0' (by linarith) hψ2
  have hB := smB_bound hσ.le h2 (hw.trans (by norm_num))
  have hB' : |smB σ w| ≤ w ^ 2 * (5 / 4) :=
    hB.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w))
  have hk : |w ^ 2 * smK1 σ * (1 + (σ ^ 2 - 1) * h)| ≤ w ^ 2 * (1 / 4) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
    have k1 : |smK1 σ| ≤ 1 / 12 := by rw [abs_le]; constructor <;> linarith
    have k2 : |1 + (σ ^ 2 - 1) * h| ≤ 3 := by
      have := abs_le.1 hh
      rw [abs_le]; constructor <;> nlinarith
    calc |smK1 σ| * |1 + (σ ^ 2 - 1) * h| ≤ 1 / 12 * 3 :=
          mul_le_mul k1 k2 (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  have heJ : |(h - smHs σ - smK1 σ * w) *
      smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * h)| ≤ w ^ 2 * 60 := by
    rw [abs_mul]
    calc |h - smHs σ - smK1 σ * w| * |smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * h)|
        ≤ 10 * w ^ 2 * 6 := mul_le_mul he hJ (abs_nonneg _) (by positivity)
      _ = w ^ 2 * 60 := by ring
  rw [hTh, abs_div, abs_mul, abs_of_pos hw2pos, div_le_iff₀ hw2pos]
  have hsum : |-smB σ w + (h - smHs σ - smK1 σ * w) *
      smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * h) -
      w ^ 2 * smK1 σ * (1 + (σ ^ 2 - 1) * h)| ≤ w ^ 2 * 62 := by
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (-smB σ w) ((h - smHs σ - smK1 σ * w) *
      smJ σ w (1 - w * (smHs σ + smK1 σ * w)) (1 - w * h))
    rw [abs_neg] at this
    linarith
  have := mul_le_mul_of_nonneg_left hsum (abs_nonneg q)
  linarith

/-! ### Away from `w = 0` -/

/-- On the right, `w ≥ 1/4` forces `q ≥ 1/41`. -/
theorem smFar_right_q {μ q w : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hw : 1 / 4 ≤ w) (hq0 : 0 < q)
    (hq1 : q < 1) (heq : smL μ q = smU μ w) : 1 / 41 ≤ q := by
  by_contra hc; push Not at hc
  have h1 := smU_ge_of_nonneg hμ (by linarith : (0 : ℝ) ≤ w)
  have h2 := smL_le_of_nonneg hμ hq0.le hq1
  have h3 : (1 : ℝ) / 40 ≤ w ^ 2 / (2 * (μ + w)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have h4 : q / (1 - q) < 1 / 40 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

theorem smFar_right {σ q w : ℝ} (hσ : 1 < σ) (h2 : σ ^ 2 ≤ 2) (hw : 1 / 4 ≤ w) (hq0 : 0 < q)
    (hq1 : q < 1) (heq : smL (σ ^ 2 - 1) q = smU (σ ^ 2 - 1) w) :
    |1 / w - 1 / (σ * q)| ≤ 45 ∧
      |q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) -
        (σ ^ 2 - 1) / (12 * σ ^ 3)| ≤ 141163 * |q| := by
  have hσ0 : 0 < σ := by linarith
  have hμ : 0 < σ ^ 2 - 1 := by nlinarith
  have hq := smFar_right_q hμ (by linarith) hw hq0 hq1 heq
  have hw0 : 0 < w := by linarith
  have a1 : 1 / w ≤ 4 := by rw [div_le_iff₀ hw0]; linarith
  have a2 : 1 / (σ * q) ≤ 41 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have a2' : 0 < 1 / (σ * q) := by positivity
  have a1' : 0 < 1 / w := by positivity
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
  have b1 : q * (σ ^ 2 - 1 + w) / w ^ 3 ≤ 80 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 + w ≤ 80 * w ^ 3 := by nlinarith [sq_nonneg (w - 1 / 4), mul_pos hw0 hw0]
    have h3 : q * (σ ^ 2 - 1 + w) ≤ 1 * (1 + w) :=
      mul_le_mul hq1.le (by linarith) (by linarith) (by norm_num)
    linarith
  have b1' : 0 ≤ q * (σ ^ 2 - 1 + w) / w ^ 3 := by positivity
  have b2 : (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) ≤ 3362 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (1 - q) * (σ ^ 2 - 1 + q) ≤ 1 * 2 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h4 : 1 / 1681 ≤ q ^ 2 := by nlinarith
    have h5 : 1 ≤ σ ^ 3 := one_le_pow₀ hσ.le
    have h6 : 1 / 1681 ≤ σ ^ 3 * q ^ 2 := by nlinarith [sq_nonneg q]
    linarith
  have b2' : 0 ≤ (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have b3 : (σ ^ 2 - 1) / (12 * σ ^ 3) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ σ ^ 3 := one_le_pow₀ hσ.le
    linarith
  have b3' : 0 ≤ (σ ^ 2 - 1) / (12 * σ ^ 3) := by positivity
  rw [abs_of_pos hq0]
  have : |q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) -
      (σ ^ 2 - 1) / (12 * σ ^ 3)| ≤ 3443 := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- On the left: `|w|/2 ≤ |q| ≤ |w|`. -/
theorem smLeft_q {μ q w : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hw0 : w < 0) (hwμ : -μ < w)
    (hq0 : q < 0) (hqμ : -μ < q) (heq : smL μ q = smU μ w) : w ≤ q ∧ q ≤ w / 2 := by
  constructor
  · -- `Λ(q) ≥ Υ(q)`
    have h1 : smU μ q ≤ smL μ q := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - q by linarith)
      unfold smL smU; linarith
    rw [heq] at h1
    exact ((smU_strictAntiOn hμ).le_iff_ge ⟨hqμ, hq0.le⟩ ⟨hwμ, hw0.le⟩).1 h1
  · by_contra hc; push Not at hc
    have h1 := smU_ge_of_nonpos hμ hwμ hw0.le
    -- upper bound for `Λ(q)`, `s = −q < |w|/2 < μ/2`
    have hs0 : 0 < -q := by linarith
    have hsμ : -q < μ / 2 := by linarith
    have a1 : -Real.log (1 - q) ≤ q + q ^ 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - q by linarith)
      have e : 1 - (1 - q)⁻¹ = -q / (1 - q) := by
        have : (1 - q) ≠ 0 := by linarith
        field_simp; ring
      rw [e] at this
      have h3 : -q - q ^ 2 ≤ -q / (1 - q) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
    have a2 := neg_log_one_sub_le (x := -q / μ) (div_nonneg hs0.le hμ.le)
      (by rw [div_lt_one hμ]; linarith)
    have hne : μ + q ≠ 0 := by linarith
    have e1 : 1 - -q / μ = 1 + q / μ := by ring
    rw [e1] at a2
    have e2 : μ * (-q / μ + (-q / μ) ^ 2 / (2 * (1 + q / μ))) = -q + q ^ 2 / (2 * (μ + q)) := by
      have e3 : 1 + q / μ = (μ + q) / μ := by field_simp
      rw [e3]
      field_simp
    have a2' : -(μ * Real.log (1 + q / μ)) ≤ -q + q ^ 2 / (2 * (μ + q)) := by
      have := mul_le_mul_of_nonneg_left a2 hμ.le
      rw [e2] at this
      linarith
    have hL : smL μ q ≤ q ^ 2 + q ^ 2 / (2 * (μ + q)) := by unfold smL; linarith
    have hd : q ^ 2 / (2 * (μ + q)) ≤ q ^ 2 / μ := by
      rw [div_le_div_iff₀ (by linarith) hμ]
      have : 0 ≤ q ^ 2 := sq_nonneg q
      nlinarith
    have hq2 : q ^ 2 < w ^ 2 / 4 := by nlinarith
    have h5 : q ^ 2 + q ^ 2 / μ ≤ 2 * q ^ 2 / μ := by
      rw [show 2 * q ^ 2 / μ = q ^ 2 / μ + q ^ 2 / μ by ring]
      have : q ^ 2 ≤ q ^ 2 / μ := by
        rw [le_div_iff₀ hμ]; nlinarith [sq_nonneg q]
      linarith
    have h6 : 2 * q ^ 2 / μ < w ^ 2 / (2 * μ) := by
      rw [div_lt_div_iff₀ hμ (by positivity)]; nlinarith
    linarith

theorem smFar_left {σ q w : ℝ} (hσ : 1 < σ) (h2 : σ ^ 2 ≤ 2) (hw : w ≤ -(1 / 10))
    (hwμ : -(σ ^ 2 - 1) < w) (hq0 : q < 0) (hqμ : -(σ ^ 2 - 1) < q)
    (heq : smL (σ ^ 2 - 1) q = smU (σ ^ 2 - 1) w) :
    |1 / w - 1 / (σ * q)| ≤ 30 ∧
      |q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) -
        (σ ^ 2 - 1) / (12 * σ ^ 3)| ≤ 141163 * |q| := by
  have hσ0 : 0 < σ := by linarith
  have hμ : 0 < σ ^ 2 - 1 := by nlinarith
  have hw0 : w < 0 := by linarith
  have hq2pos : 0 < q ^ 2 := by have := mul_pos_of_neg_of_neg hq0 hq0; nlinarith
  have hden : 0 < σ ^ 3 * q ^ 2 := mul_pos (pow_pos hσ0 3) hq2pos
  obtain ⟨hq1, hq2⟩ := smLeft_q hμ (by linarith) hw0 hwμ hq0 hqμ heq
  have hq20 : q ≤ -(1 / 20) := by linarith
  have a1 : -10 ≤ 1 / w := by
    rw [le_div_iff_of_neg hw0]; linarith
  have a1' : 1 / w < 0 := by rw [one_div]; exact inv_lt_zero.2 hw0
  have hσq : σ * q < 0 := mul_neg_of_pos_of_neg hσ0 hq0
  have a2 : -20 ≤ 1 / (σ * q) := by
    rw [le_div_iff_of_neg hσq]; nlinarith
  have a2' : 1 / (σ * q) < 0 := by rw [one_div]; exact inv_lt_zero.2 hσq
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
  have hw3 : w ^ 3 < 0 := by
    have : w ^ 3 = w * w ^ 2 := by ring
    rw [this]; exact mul_neg_of_neg_of_pos hw0 (by have := mul_pos_of_neg_of_neg hw0 hw0; nlinarith)
  have b1' : 0 ≤ q * (σ ^ 2 - 1 + w) / w ^ 3 :=
    div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hq0.le (by linarith)) hw3.le
  have b1 : q * (σ ^ 2 - 1 + w) / w ^ 3 ≤ 100 := by
    rw [div_le_iff_of_neg hw3]
    have h3 : w ≤ q * (σ ^ 2 - 1 + w) := by
      have : q * (σ ^ 2 - 1 + w) ≥ q * 1 :=
        mul_le_mul_of_nonpos_left (by linarith) hq0.le
      linarith
    have h4 : 100 * w ^ 3 ≤ w := by nlinarith [sq_nonneg (w + 1 / 10), mul_pos_of_neg_of_neg hw0 hw0]
    linarith
  have b2 : (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) ≤ 800 := by
    rw [div_le_iff₀ hden]
    have h3 : (1 - q) * (σ ^ 2 - 1 + q) ≤ 2 * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h4 : 1 / 400 ≤ q ^ 2 := by nlinarith
    have h5 : 1 ≤ σ ^ 3 := one_le_pow₀ hσ.le
    have h6 : 1 / 400 ≤ σ ^ 3 * q ^ 2 := by nlinarith [sq_nonneg q]
    linarith
  have b2' : 0 ≤ (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have b3 : (σ ^ 2 - 1) / (12 * σ ^ 3) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ σ ^ 3 := one_le_pow₀ hσ.le
    linarith
  have b3' : 0 ≤ (σ ^ 2 - 1) / (12 * σ ^ 3) := by positivity
  rw [abs_of_neg hq0]
  have : |q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) -
      (σ ^ 2 - 1) / (12 * σ ^ 3)| ≤ 901 := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-! ### The core estimate -/

/-- **The two-variable core**: for `σ ∈ (1, √2]`, `μ = σ² − 1`, and `(q, w)` with
`Λ(q) = Υ(w)`, `qw > 0`: `|h̃| ≤ 45` and `|Θ − μ/(12σ³)| ≤ 141163 |q|`. -/
theorem smCore {σ q w : ℝ} (hσ : 1 < σ) (h2 : σ ^ 2 ≤ 2) (hqμ : -(σ ^ 2 - 1) < q) (hq1 : q < 1)
    (hwμ : -(σ ^ 2 - 1) < w) (hqw : 0 < q * w)
    (heq : smL (σ ^ 2 - 1) q = smU (σ ^ 2 - 1) w) :
    |1 / w - 1 / (σ * q)| ≤ 45 ∧
      |q * (σ ^ 2 - 1 + w) / w ^ 3 - (1 - q) * (σ ^ 2 - 1 + q) / (σ ^ 3 * q ^ 2) -
        (σ ^ 2 - 1) / (12 * σ ^ 3)| ≤ 141163 * |q| := by
  have hσ0 : 0 < σ := by linarith
  have e0 : ∀ s : ℝ, smH σ 0 s = smHs σ + smK1 σ * s := fun s => by simp [smH]
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have hq0 : q < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hc hw.le
      linarith
    rcases le_or_gt w (-(1 / 10)) with hfar | hnear
    · obtain ⟨r1, r2⟩ := smFar_left hσ h2 hfar hwμ hq0 hqμ heq
      exact ⟨r1.trans (by norm_num), r2⟩
    · obtain ⟨hlo, hhi⟩ := smInner_left hσ h2 hw hnear.le hwμ hq0 hqμ heq
      have p1 := smPsi_left (c := 10) hσ.le (by norm_num) hw.le hnear.le
      have p2 := smPsi_left (c := -10) hσ.le (by norm_num) hw.le hnear.le
      have p0 := smPsi_left (c := 0) hσ.le (by norm_num) hw.le hnear.le
      rw [e0] at p0
      have hwa : |w| ≤ 1 / 4 := by rw [abs_of_neg hw]; linarith
      have k1 : w * smH σ 10 w ≤ w * (1 / w - 1 / (σ * q)) :=
        mul_le_mul_of_nonpos_left hhi hw.le
      have k2 : w * (1 / w - 1 / (σ * q)) ≤ w * smH σ (-10) w :=
        mul_le_mul_of_nonpos_left hlo hw.le
      obtain ⟨r1, r2⟩ := smInner_final hσ h2 hwa hw.ne hq0.ne hlo hhi (by linarith [p2.1])
        (by linarith [p1.2]) (by linarith [p0.1]) (by linarith [p0.2])
      exact ⟨r1.trans (by norm_num), r2.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (abs_nonneg q))⟩
  · rw [hw, mul_zero] at hqw; exact absurd hqw (lt_irrefl 0)
  · have hq0 : 0 < q := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc hw.le
      linarith
    rcases le_or_gt (1 / 4) w with hfar | hnear
    · exact smFar_right hσ h2 hfar hq0 hq1 heq
    · obtain ⟨hlo, hhi⟩ := smInner_right hσ h2 hw hnear.le hq0 hq1 heq
      have p1 := smPsi_right (c := 10) hσ.le (by norm_num) hw.le hnear.le
      have p2 := smPsi_right (c := -10) hσ.le (by norm_num) hw.le hnear.le
      have p0 := smPsi_right (c := 0) hσ.le (by norm_num) hw.le hnear.le
      rw [e0] at p0
      have hwa : |w| ≤ 1 / 4 := by rw [abs_of_pos hw]; linarith
      have k1 : w * (1 / w - 1 / (σ * q)) ≤ w * smH σ 10 w :=
        mul_le_mul_of_nonneg_left hhi hw.le
      have k2 : w * smH σ (-10) w ≤ w * (1 / w - 1 / (σ * q)) :=
        mul_le_mul_of_nonneg_left hlo hw.le
      obtain ⟨r1, r2⟩ := smInner_final hσ h2 hwa hw.ne' hq0.ne' hlo hhi (by linarith [p1.1])
        (by linarith [p2.2]) (by linarith [p0.1]) (by linarith [p0.2])
      exact ⟨r1.trans (by norm_num), r2.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (abs_nonneg q))⟩

end Azurite.DLMF
