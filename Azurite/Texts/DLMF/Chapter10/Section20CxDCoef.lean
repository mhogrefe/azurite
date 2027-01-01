/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDJ
public import Azurite.Texts.DLMF.Chapter10.Section20CD

@[expose] public section

/-!
# `χ`, `C_k`, `D_k` for complex `z`

`χ = Dq/(2q)` (`chiQ`) is holomorphic on the cut plane and equals `ucFun ueChi` off `z = 1`
(`Dq = 2qχ` in `ℝ[ζ, ζ⁻¹, q]`, from `ueD_P`), hence `χ = ufChiPoly(ptC)`. With it,
`C_k = DA_k + ζB_k + χA_k` (`ucCh`, 10.20.12), `D₀ = A₀`, `D_{k+1} = A_{k+1} + DB_k + χB_k`
(`ucDh`, 10.20.13), and the remainder coefficient `E_n = DA_n + χA_n` (`ucEh`) are holomorphic and
equal `ufCkPoly`, `ufDsPoly`, `ufEPoly` at `ptC`.
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real

namespace Azurite.DLMF

theorem qCut_eq_ucFun {z : ℂ} (hz1 : z ≠ 1) : qCut z = ucFun ufP z := by
  rw [ucFun_eq (zetaCut_ne_zero_of_ne_one hz1), ufP, ueEvC_mk, aeval_X]; rfl

theorem ueD_P_eq : ueD ufP = 2 * ufP * ueChi := by
  have h := ueD_P
  have h4 : (4 : UfQ) * algebraMap ℝ UfQ (1 / 4) = 1 := by
    rw [show (4 : UfQ) = algebraMap ℝ UfQ 4 from (map_ofNat _ 4).symm, ← map_mul]; norm_num
  have h2 : (2 : UfQ) * algebraMap ℝ UfQ (1 / 2) = 1 := by
    rw [show (2 : UfQ) = algebraMap ℝ UfQ 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
  simp only [ueChi]
  linear_combination algebraMap ℝ UfQ (1 / 2) * h +
    (-ueD ufP + 2 * ufP * ufY * algebraMap ℝ UfQ (1 / 4)) * h2 +
    (-(ufP * ufY * algebraMap ℝ UfQ (1 / 2))) * h4

/-- `χ = Dq/(2q)`. -/
noncomputable def chiQ (z : ℂ) : ℂ := dOp qCut z / (2 * qCut z)

theorem differentiableOn_chiQ : DifferentiableOn ℂ chiQ slitPlane := fun z hz =>
  ((differentiableOn_dOp differentiableOn_qCut z hz).div
    ((differentiableOn_qCut z hz).const_mul 2) (mul_ne_zero two_ne_zero (qCut_ne_zero hz)))

theorem chiQ_eq_ucFun {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : chiQ z = ucFun ueChi z := by
  have hζ := zetaCut_ne_zero_of_ne_one hz1
  have hq := qCut_ne_zero hz
  have hd : dOp qCut z = ucFun (ueD ufP) z :=
    dOp_ext (fun w _ hw1 => qCut_eq_ucFun hw1) hz hz1
  have hq' : ueEvC z hζ ufP = qCut z := by rw [qCut_eq_ucFun hz1, ucFun_eq hζ]
  rw [chiQ, hd, ucFun_eq hζ, ucFun_eq hζ, ueD_P_eq, map_mul, map_mul, map_ofNat, hq']
  field_simp

/-- `aeval` at `ptC` of an element coming from `ℝ[ζ, ζ⁻¹, q]`. -/
theorem ucFun_eq_aeval {F : UfQ} {f : UfPoly} (hF : ueι F = Ideal.Quotient.mk _ f) {z : ℂ}
    (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : ucFun F z = aeval (R := ℝ) (ptC z) f := by
  rw [ucFun_eq (zetaCut_ne_zero_of_ne_one hz1), ← ufEvP_ueι hz hz1, hF, ufEvP_mk]

theorem chiQ_eq_aeval {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    chiQ z = aeval (R := ℝ) (ptC z) ufChiPoly := by
  rw [chiQ_eq_ucFun hz hz1, ucFun_eq_aeval (by rw [ueι_ueChi, mk_ufChiPoly]) hz hz1]

theorem dOp_ucAh_eq_aeval (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    dOp (ucAh k) z = aeval (R := ℝ) (ptC z) (ufDpoly (ufAkPoly k)) := by
  rw [dOp_ext (fun w hw hw1 => ucAh_eq hw hw1) hz hz1,
    ucFun_eq_aeval (by rw [← ufD_ueι, ueι_ueA, ← mk_ufAkPoly, ufD_mk]) hz hz1]

theorem dOp_ucBh_eq_aeval (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    dOp (ucBh k) z = aeval (R := ℝ) (ptC z) (ufDpoly (ufBkPoly k)) := by
  rw [dOp_ext (fun w hw hw1 => ucBh_eq hw hw1) hz hz1,
    ucFun_eq_aeval (by rw [← ufD_ueι, ueι_ueB, ← mk_ufBkPoly, ufD_mk]) hz hz1]

theorem ptC0_sq {z : ℂ} (hz : z ∈ slitPlane) : ptC z 0 ^ 2 = zetaCut z := by
  simp only [ptC, Matrix.cons_val_zero]
  rw [mul_pow, cw_sq, qCut_sq hz]

/-- **`C_k`** (10.20.12): `DA_k + ζB_k + χA_k`. -/
noncomputable def ucCh (k : ℕ) (z : ℂ) : ℂ :=
  dOp (ucAh k) z + zetaCut z * ucBh k z + chiQ z * ucAh k z

/-- **`D_k`** (10.20.13): `D₀ = A₀`, `D_{k+1} = A_{k+1} + DB_k + χB_k`. -/
noncomputable def ucDh : ℕ → ℂ → ℂ
  | 0 => ucAh 0
  | k + 1 => fun z => ucAh (k + 1) z + (dOp (ucBh k) z + chiQ z * ucBh k z)

/-- `E_n = DA_n + χA_n`. -/
noncomputable def ucEh (n : ℕ) (z : ℂ) : ℂ := dOp (ucAh n) z + chiQ z * ucAh n z

theorem differentiableOn_ucCh (k : ℕ) : DifferentiableOn ℂ (ucCh k) slitPlane :=
  ((differentiableOn_dOp (differentiableOn_ucAh k)).add
    (differentiableOn_zetaCut.mul (differentiableOn_ucBh k))).add
    (differentiableOn_chiQ.mul (differentiableOn_ucAh k))

theorem differentiableOn_ucDh (k : ℕ) : DifferentiableOn ℂ (ucDh k) slitPlane := by
  cases k with
  | zero => exact differentiableOn_ucAh 0
  | succ k =>
    exact (differentiableOn_ucAh (k + 1)).add ((differentiableOn_dOp (differentiableOn_ucBh k)).add
      (differentiableOn_chiQ.mul (differentiableOn_ucBh k)))

theorem differentiableOn_ucEh (n : ℕ) : DifferentiableOn ℂ (ucEh n) slitPlane :=
  (differentiableOn_dOp (differentiableOn_ucAh n)).add
    (differentiableOn_chiQ.mul (differentiableOn_ucAh n))

theorem ucCh_eq_aeval (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    ucCh k z = aeval (R := ℝ) (ptC z) (ufCkPoly k) := by
  simp only [ucCh, ufCkPoly, map_add, map_mul, map_pow, aeval_X, ptC0_sq hz,
    dOp_ucAh_eq_aeval k hz hz1, ucBh_eq_aeval k hz hz1, chiQ_eq_aeval hz hz1,
    ucAh_eq_aeval k hz hz1]

theorem ucDh_eq_aeval (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    ucDh k z = aeval (R := ℝ) (ptC z) (ufDsPoly k) := by
  cases k with
  | zero => exact ucAh_eq_aeval 0 hz hz1
  | succ k =>
    simp only [ucDh, ufDsPoly, map_add, map_mul, ucAh_eq_aeval (k + 1) hz hz1,
      dOp_ucBh_eq_aeval k hz hz1, chiQ_eq_aeval hz hz1, ucBh_eq_aeval k hz hz1]

theorem ucEh_eq_aeval (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    ucEh n z = aeval (R := ℝ) (ptC z) (ufEPoly n) := by
  simp only [ucEh, ufEPoly, map_add, map_mul, dOp_ucAh_eq_aeval n hz hz1, chiQ_eq_aeval hz hz1,
    ucAh_eq_aeval n hz hz1]

/-- A continuous function is bounded on the compact middle of a closed sector. -/
theorem sector_middle_bound {H : ℂ → ℝ} (hH : ContinuousOn H slitPlane) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, UpPt z → arg z ≤ π - δ → Real.exp (-16) < ‖z‖ → ‖z‖ < 10000 →
      H z ≤ M := by
  set Ks := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * cexp ((p.2 : ℂ) * I)) ''
    (Icc (Real.exp (-16)) 10000 ×ˢ Icc 0 (π - δ))
  have hKc : IsCompact Ks := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKs : Ks ⊆ slitPlane := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hr.1
    rw [mem_slitPlane_iff]
    rcases hθ.1.eq_or_lt with h0 | h0
    · left; show 0 < ((r : ℂ) * cexp ((θ : ℂ) * I)).re
      have hθ0 : θ = 0 := h0.symm
      rw [hθ0]; simp [hr0]
    · right
      simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hθ.2]))).ne'
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hH.mono hKs)
  refine ⟨|M|, abs_nonneg _, fun z hz harg hnr hfr => ?_⟩
  have hzK : z ∈ Ks := by
    refine ⟨⟨‖z‖, arg z⟩, ⟨⟨hnr.le, hfr.le⟩, ⟨?_, harg⟩⟩, ?_⟩
    · rcases hz with h | ⟨h0, _, _⟩
      · exact Complex.arg_nonneg_iff.2 h.le
      · exact Complex.arg_nonneg_iff.2 h0.ge
    · exact Complex.norm_mul_exp_arg_mul_I z
  exact (le_abs_self _).trans ((hM z hzK).trans (le_abs_self M))

/-- **Weight `+1`**: `|H| ≤ K(1 + |ζ|^{1/2})` on the sector. -/
theorem sector_bound_wt1 {H : ℂ → ℂ} (hH : ContinuousOn H slitPlane) {f : UfPoly}
    (hf1 : UfWt (-3) 1 f) (hf2 : UfWt 0 1 (ufPi f))
    (hHf : ∀ z, UpPt z → H z = aeval (R := ℝ) (ptC z) f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z → arg z ≤ π - δ →
      ‖H z‖ ≤ K * (1 + Real.sqrt ‖zetaCut z‖) := by
  have g1 : UfWt (-3) (-((0 : ℕ) : ℤ)) (f * X 1) := by
    simpa using (hf1.mul (UfWt.X1 (c := -3)))
  have g2 : UfWt 0 (-((0 : ℕ) : ℤ)) (ufPi (f * X 1)) := by
    simpa [map_mul, ufPi_X1] using (hf2.mul (UfWt.X1 (c := 0)))
  obtain ⟨C, hC, hend⟩ := norm_aeval_ptC_ends (k := 0) (by norm_num) g1 g2
  obtain ⟨M, hM, hmid⟩ := sector_middle_bound hH.norm hδ
  refine ⟨C + M, by positivity, fun z hz ha => ?_⟩
  have hsq := Real.sqrt_nonneg ‖zetaCut z‖
  have hends : 10000 ≤ ‖z‖ ∨ ‖z‖ ≤ Real.exp (-16) → ‖H z‖ ≤ (C + M) * (1 + Real.sqrt ‖zetaCut z‖) := by
    intro hc
    have h := hend z hz hc
    have hζ0 : 0 < ‖zetaCut z‖ := norm_pos_iff.2 hz.zetaCut_ne_zero
    have hs0 : 0 < Real.sqrt ‖zetaCut z‖ := Real.sqrt_pos.2 hζ0
    rw [pow_zero, mul_one, map_mul, aeval_X, norm_mul, norm_ptC1 hz, ← hHf z hz] at h
    have h' : ‖H z‖ ≤ C * Real.sqrt ‖zetaCut z‖ := by
      rwa [← div_eq_mul_inv, div_le_iff₀ hs0] at h
    nlinarith
  rcases le_or_gt 10000 ‖z‖ with hfr | hfr
  · exact hends (Or.inl hfr)
  rcases le_or_gt ‖z‖ (Real.exp (-16)) with hnr | hnr
  · exact hends (Or.inr hnr)
  have := hmid z hz ha hnr hfr
  nlinarith

/-! ### Bounds on closed sectors -/

theorem chiQ_sector_bound {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖chiQ z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := sector_bound_of_wt (k := 0) differentiableOn_chiQ.continuousOn
    (by norm_num) (by simpa using UfWt.chiPoly_neg.mono (by norm_num))
    (by simpa using UfWt.chiPoly_pos.mono (by norm_num))
    (fun z hz => chiQ_eq_aeval hz.mem_slitPlane hz.ne_one) hδ
  exact ⟨K, hK, fun z hz ha => by simpa using h z hz ha⟩

theorem ucCh_sector_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖ucCh k z‖ ≤ K * (1 + Real.sqrt ‖zetaCut z‖) :=
  sector_bound_wt1 (differentiableOn_ucCh k).continuousOn (UfWt.ckPoly_neg k) (UfWt.ckPoly_pos k)
    (fun _ hz => ucCh_eq_aeval k hz.mem_slitPlane hz.ne_one) hδ

theorem ucDh_sector_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖ucDh k z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := sector_bound_of_wt (k := 0) (differentiableOn_ucDh k).continuousOn
    (by norm_num) (by simpa using UfWt.dsPoly_neg k) (by simpa using UfWt.dsPoly_pos k)
    (fun z hz => ucDh_eq_aeval k hz.mem_slitPlane hz.ne_one) hδ
  exact ⟨K, hK, fun z hz ha => by simpa using h z hz ha⟩

theorem ucEh_sector_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖ucEh n z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := sector_bound_of_wt (k := 0) (differentiableOn_ucEh n).continuousOn
    (by norm_num) (by simpa using UfWt.ePoly_neg n) (by simpa using UfWt.ePoly_pos n)
    (fun z hz => ucEh_eq_aeval n hz.mem_slitPlane hz.ne_one) hδ
  exact ⟨K, hK, fun z hz ha => by simpa using h z hz ha⟩

/-! ### Reflection -/

theorem cw_ofReal_lt_one {x : ℝ} (hx1 : x < 1) (hx : 0 < x) :
    cw (x : ℂ) = ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
  rw [cw, Real.sqrt_eq_rpow, ofReal_cpow (by nlinarith)]
  push_cast; rfl

theorem conj_aeval_ptC_real {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (f : UfPoly) :
    (starRingEnd ℂ) (aeval (R := ℝ) (ptC x) f) = aeval (R := ℝ) (ptC x) f := by
  rw [show (starRingEnd ℂ) (aeval (R := ℝ) (ptC x) f) =
    (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (aeval (R := ℝ) (ptC x) f) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun v => aeval (R := ℝ) v f) (funext fun i => ?_)
  show (starRingEnd ℂ) (ptC x i) = ptC x i
  have hq : qCut x = ((unifQ (unifZeta x) : ℝ) : ℂ) := qCut_ofReal hx
  have hc := cw_ofReal_lt_one hx1 hx
  fin_cases i <;> simp [ptC, hq, hc, ← ofReal_mul, ← ofReal_inv, Complex.conj_ofReal]

theorem real_aeval_conj_symm {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H slitPlane) {f : UfPoly}
    (hHf : ∀ z, UpPt z → H z = aeval (R := ℝ) (ptC z) f) {z : ℂ} (hz : z ∈ slitPlane) :
    H ((starRingEnd ℂ) z) = (starRingEnd ℂ) (H z) :=
  conj_symm_of_real hH (fun x hx hx1 => by
    rw [hHf x (upPt_ofReal hx hx1), conj_aeval_ptC_real hx hx1]) hz

theorem chiQ_conj {z : ℂ} (hz : z ∈ slitPlane) :
    chiQ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (chiQ z) :=
  real_aeval_conj_symm differentiableOn_chiQ (fun _ hw => chiQ_eq_aeval hw.mem_slitPlane hw.ne_one) hz

theorem ucCh_conj (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ucCh k ((starRingEnd ℂ) z) = (starRingEnd ℂ) (ucCh k z) :=
  real_aeval_conj_symm (differentiableOn_ucCh k)
    (fun _ hw => ucCh_eq_aeval k hw.mem_slitPlane hw.ne_one) hz

theorem ucDh_conj (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ucDh k ((starRingEnd ℂ) z) = (starRingEnd ℂ) (ucDh k z) :=
  real_aeval_conj_symm (differentiableOn_ucDh k)
    (fun _ hw => ucDh_eq_aeval k hw.mem_slitPlane hw.ne_one) hz

end Azurite.DLMF
