/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19Coord
public import Azurite.Texts.DLMF.Chapter10.Section41U
public import Azurite.Texts.DLMF.Chapter2.Section8CaseI

@[expose] public section

/-!
# Debye's Liouville transformation (for DLMF 10.19.3–10.19.4)

If `w_ss = ν²q²w` and `q_s = (q² − 1)/q` (`q > 0`), and `S` inverts `ξ` (`S′ = 1/q(S)`), then
`W(ξ) = q(S(ξ))^{1/2} w(S(ξ))` solves `W_ξξ = (ν² + ψ)W` with
`ψ = −(q² − 1)(q² − 5)/(4q⁶)` (`debyePsi`; `= −¼p²(1 − p²)(1 − 5p²)` in DLMF's `p = 1/q`)
(`isLGSolution_debye`). The coefficients `A_k(ξ) = U_k(1/q(S(ξ)))` satisfy the recurrence 2.8.13
(`debye_recur`), by 10.41.9 and `dp/dξ = −p²(1 − p²)`.
-/

open Real Filter Topology Set

namespace Azurite.DLMF

/-- `ψ = −(q² − 1)(q² − 5)/(4q⁶)`. -/
noncomputable def debyePsi (q : ℝ) : ℝ := -((q ^ 2 - 1) * (q ^ 2 - 5)) / (4 * q ^ 6)

section liouville

variable {Q S w w₁ : ℝ → ℝ} {ν : ℝ} {I : Set ℝ}

/-- `G = W̃_s/q` for `W̃ = q^{1/2}w`, in terms of `r = q^{1/2}`. -/
noncomputable def debyeG (Q w w₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (√(Q s) ^ 4 - 1) / (2 * √(Q s) ^ 5) * w s + w₁ s / √(Q s)

theorem hasDerivAt_sqrt_debye {s : ℝ} (hQ : HasDerivAt Q ((Q s ^ 2 - 1) / Q s) s) (hq : 0 < Q s) :
    HasDerivAt (fun s => √(Q s)) ((√(Q s) ^ 4 - 1) / (2 * √(Q s) ^ 3)) s := by
  have h := hQ.sqrt hq.ne'
  have hr := sqrt_pos.2 hq
  have hsq : √(Q s) ^ 2 = Q s := sq_sqrt hq.le
  convert h using 1
  generalize √(Q s) = r at hr hsq ⊢
  rw [← hsq]
  field_simp

theorem hasDerivAt_debyeW {s : ℝ} (hQ : HasDerivAt Q ((Q s ^ 2 - 1) / Q s) s) (hq : 0 < Q s)
    (hw : HasDerivAt w (w₁ s) s) :
    HasDerivAt (fun s => √(Q s) * w s) (Q s * debyeG Q w w₁ s) s := by
  have h := (hasDerivAt_sqrt_debye hQ hq).mul hw
  have hr := sqrt_pos.2 hq
  have hsq : √(Q s) ^ 2 = Q s := sq_sqrt hq.le
  convert h using 1
  simp only [debyeG]
  generalize √(Q s) = r at hr hsq ⊢
  rw [← hsq]
  field_simp

theorem hasDerivAt_debyeG {s : ℝ} (hQ : HasDerivAt Q ((Q s ^ 2 - 1) / Q s) s) (hq : 0 < Q s)
    (hw : HasDerivAt w (w₁ s) s) (hw₁ : HasDerivAt w₁ (ν ^ 2 * Q s ^ 2 * w s) s) :
    HasDerivAt (debyeG Q w w₁)
      (Q s * ((ν ^ 2 + debyePsi (Q s)) * (√(Q s) * w s))) s := by
  have hr := sqrt_pos.2 hq
  have hR := hasDerivAt_sqrt_debye hQ hq
  have h1 := ((((hR.pow 4).sub_const 1).div ((hR.pow 5).const_mul 2)
    (mul_pos two_pos (pow_pos hr 5)).ne').mul hw).add (hw₁.div hR hr.ne')
  have hsq : √(Q s) ^ 2 = Q s := sq_sqrt hq.le
  convert h1 using 1
  · rfl
  simp only [debyePsi, Pi.pow_apply, Pi.div_apply, Pi.sub_apply]
  push_cast
  generalize √(Q s) = r at hr hsq ⊢
  rw [← hsq]
  field_simp
  ring

/-- **Debye's Liouville transformation.** -/
theorem isLGSolution_debye (hI : IsOpen I) (hS : ∀ ξ ∈ I, HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : ∀ ξ ∈ I, HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : ∀ ξ ∈ I, 0 < Q (S ξ))
    (hw : ∀ ξ ∈ I, HasDerivAt w (w₁ (S ξ)) (S ξ))
    (hw₁ : ∀ ξ ∈ I, HasDerivAt w₁ (ν ^ 2 * Q (S ξ) ^ 2 * w (S ξ)) (S ξ)) :
    IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ)))
      (fun ξ => √(Q (S ξ)) * w (S ξ)) := by
  refine IsLGSolution.of_hasDerivAt hI (w' := fun ξ => debyeG Q w w₁ (S ξ)) ?_ (fun ξ hξ => ?_)
    (fun ξ hξ => ?_)
  · intro ξ hξ
    have hc : ContinuousAt (fun ξ => Q (S ξ)) ξ :=
      (hQ ξ hξ).continuousAt.comp (hS ξ hξ).continuousAt
    have hpos := hq ξ hξ
    refine (continuousAt_const.add ?_).continuousWithinAt
    simp only [debyePsi]
    exact ((((hc.pow 2).sub continuousAt_const).mul ((hc.pow 2).sub continuousAt_const)).neg).div
      (continuousAt_const.mul (hc.pow 6)) (by positivity)
  · have h := (hasDerivAt_debyeW (hQ ξ hξ) (hq ξ hξ) (hw ξ hξ)).comp ξ (hS ξ hξ)
    convert h using 1
    · rfl
    · field_simp [(hq ξ hξ).ne']
  · have h := (hasDerivAt_debyeG (hQ ξ hξ) (hq ξ hξ) (hw ξ hξ) (hw₁ ξ hξ)).comp ξ (hS ξ hξ)
    convert h using 1
    · rfl
    · field_simp [(hq ξ hξ).ne']

end liouville

/-! ### The coefficients `A_k = U_k(p)` -/

/-- `dp/dξ = −p²(1 − p²)`. -/
noncomputable def debyeH (p : ℝ) : ℝ := -(p ^ 2 * (1 - p ^ 2))

theorem debyePsi_eq {q : ℝ} (hq : q ≠ 0) :
    debyePsi q = 1 / 4 * (1 - 5 * q⁻¹ ^ 2) * debyeH q⁻¹ := by
  simp only [debyePsi, debyeH]
  field_simp

theorem contDiff_debyeH : ContDiff ℝ ⊤ debyeH := by unfold debyeH; fun_prop

theorem differentiable_deriv_debyeU (k : ℕ) : Differentiable ℝ (deriv (debyeU k)) :=
  (contDiff_deriv_debyeU k).differentiable (by simp)

/-- `p = 1/q(S(ξ))` has derivative `−p²(1 − p²)`. -/
theorem hasDerivAt_debyeP {Q S : ℝ → ℝ} {ξ : ℝ} (hS : HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : 0 < Q (S ξ)) :
    HasDerivAt (fun ξ => (Q (S ξ))⁻¹) (debyeH (Q (S ξ))⁻¹) ξ := by
  have h := (hQ.comp ξ hS).inv hq.ne'
  convert h using 1
  · rfl
  · simp only [debyeH, Function.comp_apply]
    field_simp

section coeff

variable (Q S : ℝ → ℝ)

noncomputable def debyeA (k : ℕ) (ξ : ℝ) : ℝ := debyeU k (Q (S ξ))⁻¹

noncomputable def debyeA' (k : ℕ) (ξ : ℝ) : ℝ :=
  deriv (debyeU k) (Q (S ξ))⁻¹ * debyeH (Q (S ξ))⁻¹

noncomputable def debyeA'' (k : ℕ) (ξ : ℝ) : ℝ :=
  deriv (fun p => deriv (debyeU k) p * debyeH p) (Q (S ξ))⁻¹ * debyeH (Q (S ξ))⁻¹

variable {Q S}

theorem hasDerivAt_debyeA (k : ℕ) {ξ : ℝ} (hS : HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : 0 < Q (S ξ)) :
    HasDerivAt (debyeA Q S k) (debyeA' Q S k ξ) ξ :=
  ((differentiable_debyeU k _).hasDerivAt).comp ξ (hasDerivAt_debyeP hS hQ hq)

theorem hasDerivAt_debyeA' (k : ℕ) {ξ : ℝ} (hS : HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : 0 < Q (S ξ)) :
    HasDerivAt (debyeA' Q S k) (debyeA'' Q S k ξ) ξ := by
  have hd : Differentiable ℝ fun p => deriv (debyeU k) p * debyeH p :=
    (differentiable_deriv_debyeU k).mul (contDiff_debyeH.differentiable (by simp))
  exact ((hd _).hasDerivAt).comp ξ (hasDerivAt_debyeP hS hQ hq)

/-- **The recurrence 2.8.13** for `A_k = U_k(p)`: `2A_{k+1}′ = −A_k″ + ψA_k`. -/
theorem debye_recur (k : ℕ) (ξ : ℝ) (hq : Q (S ξ) ≠ 0) :
    2 * debyeA' Q S (k + 1) ξ = -debyeA'' Q S k ξ + debyePsi (Q (S ξ)) * debyeA Q S k ξ := by
  set p := (Q (S ξ))⁻¹
  have hf : (fun p => deriv (debyeU k) p * debyeH p) =
      fun q => -(q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q) := by
    funext q; simp only [debyeH]; ring
  simp only [debyeA', debyeA'', debyeA]
  rw [deriv_debyeU_succ, hf, show (fun q => -(q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q)) =
    -(fun q => q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q) from rfl, deriv.neg, debyePsi_eq hq]
  ring

end coeff

section caseI

variable {Q S : ℝ → ℝ} {I : Set ℝ}

theorem continuousAt_debyeP (hS : ∀ ξ ∈ I, HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : ∀ ξ ∈ I, HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : ∀ ξ ∈ I, 0 < Q (S ξ))
    {ξ : ℝ} (hξ : ξ ∈ I) : ContinuousAt (fun ξ => (Q (S ξ))⁻¹) ξ :=
  (hasDerivAt_debyeP (hS ξ hξ) (hQ ξ hξ) (hq ξ hξ)).continuousAt

/-- **The data of 2.8.11 for Debye's expansions**: `ψ`, `A_k = U_k(p)` on an interval where
`p = 1/q(S(ξ)) ∈ (0, M]` and `dp/dξ` is integrable. -/
theorem debye_caseIData (n : ℕ) (hIo : IsOpen I) (hIc : I.OrdConnected) (hIn : I.Nonempty)
    (hS : ∀ ξ ∈ I, HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : ∀ ξ ∈ I, HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : ∀ ξ ∈ I, 0 < Q (S ξ))
    (hint : MeasureTheory.IntegrableOn (fun ξ => debyeH (Q (S ξ))⁻¹) I) {M : ℝ}
    (hM : ∀ ξ ∈ I, (Q (S ξ))⁻¹ ≤ M) :
    CaseIData I (fun ξ => debyePsi (Q (S ξ))) (debyeA Q S) (debyeA' Q S) (debyeA'' Q S) n := by
  have hP := fun ξ (hξ : ξ ∈ I) => continuousAt_debyeP hS hQ hq hξ
  have hPc : ContinuousOn (fun ξ => (Q (S ξ))⁻¹) I := fun ξ hξ => (hP ξ hξ).continuousWithinAt
  have hp0 : ∀ ξ ∈ I, 0 < (Q (S ξ))⁻¹ := fun ξ hξ => inv_pos.2 (hq ξ hξ)
  have hHc : ContinuousOn (fun ξ => debyeH (Q (S ξ))⁻¹) I :=
    contDiff_debyeH.continuous.comp_continuousOn hPc
  have hψ : ∀ ξ ∈ I, debyePsi (Q (S ξ)) =
      1 / 4 * (1 - 5 * ((Q (S ξ))⁻¹) ^ 2) * debyeH (Q (S ξ))⁻¹ :=
    fun ξ hξ => debyePsi_eq (hq ξ hξ).ne'
  have hψc : ContinuousOn (fun ξ => debyePsi (Q (S ξ))) I := by
    refine ContinuousOn.congr ?_ hψ
    exact (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul (hPc.pow 2)))).mul hHc
  -- the bound on `U_n′` on `[0, M]`
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 M)
    ((contDiff_deriv_debyeU n).continuous.continuousOn)
  have hA'c : ContinuousOn (debyeA' Q S n) I :=
    ((contDiff_deriv_debyeU n).continuous.comp_continuousOn hPc).mul hHc
  refine ⟨hIo, hIc, hIn, hψc, ?_, fun _ => rfl, fun k _ ξ hξ => hasDerivAt_debyeA k (hS ξ hξ)
    (hQ ξ hξ) (hq ξ hξ), fun k _ ξ hξ => hasDerivAt_debyeA' k (hS ξ hξ) (hQ ξ hξ) (hq ξ hξ),
    fun k _ ξ hξ => debye_recur k ξ (hq ξ hξ).ne', hA'c, ?_⟩
  · refine (hint.norm.const_mul (1 / 4 * (1 + 5 * M ^ 2))).mono'
      (hψc.aestronglyMeasurable hIo.measurableSet) ?_
    refine (MeasureTheory.ae_restrict_iff' hIo.measurableSet).2
      (Eventually.of_forall fun ξ hξ => ?_)
    rw [hψ ξ hξ, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have h1 := hp0 ξ hξ
    have h2 := hM ξ hξ
    gcongr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    gcongr
    rw [abs_le]; constructor <;> nlinarith
  · refine (hint.norm.const_mul B).mono' (hA'c.aestronglyMeasurable hIo.measurableSet) ?_
    refine (MeasureTheory.ae_restrict_iff' hIo.measurableSet).2
      (Eventually.of_forall fun ξ hξ => ?_)
    simp only [debyeA', Real.norm_eq_abs, abs_mul]
    gcongr
    have := hB _ ⟨(hp0 ξ hξ).le, hM ξ hξ⟩
    rwa [Real.norm_eq_abs] at this

end caseI

end Azurite.DLMF
