/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxLiouville
public import Azurite.Texts.DLMF.Chapter10.Section20Eval

@[expose] public section

/-!
# DLMF 10.20.10–10.20.11 for complex `z`

Elements of `ℝ[ζ, ζ⁻¹, q]` (`UfQ`, `Section20Even`) evaluate at `(ζ(z), ζ(z)⁻¹, q(z))` on the cut
plane off `z = 1` (`ueEvC`, `ucFun`); `d/dz` of the evaluation is `ζ′(z)` times the evaluation of
`ueD = d/dζ` (`hasDerivAt_ucFun`). The evaluation factors through `ι` via any square root
`w = ζ^{1/2}` (`w ↦ w`, `y ↦ w⁻¹`, `p ↦ q/w`; `ufEvC_ueι`), so the identities 2.8.17–2.8.18 of
`Section20Formal` hold for the complex `A_k = ucFun (ueA k)`, `B_k = ucFun (ueB k)` (`ucAB_rec1`,
`ucAB_rec2`).
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real

namespace Azurite.DLMF

/-- The point `(ζ, ζ⁻¹, q)`. -/
noncomputable def ucPt (z : ℂ) : Fin 3 → ℂ := ![zetaCut z, (zetaCut z)⁻¹, qCut z]

/-- Evaluation of `ℝ[ζ, ζ⁻¹, q]` at `z` (`ζ(z) ≠ 0`). -/
noncomputable def ueEvC (z : ℂ) (hζ : zetaCut z ≠ 0) : UfQ →+* ℂ :=
  Ideal.Quotient.lift _ (aeval (R := ℝ) (ucPt z)).toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [ufRel, ucPt, hζ]

theorem ueEvC_mk {z : ℂ} (hζ : zetaCut z ≠ 0) (f : UfPoly) :
    ueEvC z hζ (Ideal.Quotient.mk _ f) = aeval (R := ℝ) (ucPt z) f := rfl

/-- The complex function of an element of `ℝ[ζ, ζ⁻¹, q]` (meaningful off `z = 1`). -/
noncomputable def ucFun (F : UfQ) (z : ℂ) : ℂ :=
  aeval (R := ℝ) (ucPt z) (Ideal.Quotient.mk_surjective F).choose

theorem ucFun_eq {F : UfQ} {z : ℂ} (hζ : zetaCut z ≠ 0) : ucFun F z = ueEvC z hζ F := by
  conv_rhs => rw [← (Ideal.Quotient.mk_surjective F).choose_spec]
  rfl

theorem ucFun_mk {f : UfPoly} {z : ℂ} (hζ : zetaCut z ≠ 0) :
    ucFun (Ideal.Quotient.mk _ f) z = aeval (R := ℝ) (ucPt z) f := by
  rw [ucFun_eq hζ, ueEvC_mk]

/-- `q′ = ζ′(qζ⁻¹/2 + q² − q⁴ζ⁻¹)`. -/
theorem deriv_qCut_eq {z : ℂ} (hz : z ∈ slitPlane) (hζ : zetaCut z ≠ 0) :
    deriv qCut z = (1 / 2 * qCut z * (zetaCut z)⁻¹ + qCut z ^ 2 - qCut z ^ 4 * (zetaCut z)⁻¹) *
      deriv zetaCut z := by
  have E1 := qCut_ode hz
  have E2 := deriv_zetaCut_eq hz
  have E3 := qCut_sq hz
  have hz0 := slitPlane_ne_zero hz
  have hq0 := qCut_ne_zero hz
  have key : z * qCut z * (2 * zetaCut z * (deriv qCut z - (1 / 2 * qCut z * (zetaCut z)⁻¹ +
      qCut z ^ 2 - qCut z ^ 4 * (zetaCut z)⁻¹) * deriv zetaCut z)) = 0 := by
    field_simp
    linear_combination -2 * E1 - (qCut z + 2 * zetaCut z * qCut z ^ 2 - 2 * qCut z ^ 4) * E2 -
      2 * qCut z ^ 2 * E3
  have h2 : (2 : ℂ) * zetaCut z ≠ 0 := mul_ne_zero two_ne_zero hζ
  have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero hz0 hq0)
  have := (mul_eq_zero.1 this).resolve_left h2
  exact sub_eq_zero.1 this

theorem hasDerivAt_ucPt_X (i : Fin 3) {z : ℂ} (hz : z ∈ slitPlane) (hζ : zetaCut z ≠ 0) :
    HasDerivAt (fun v => aeval (R := ℝ) (ucPt v) (X i))
      (aeval (R := ℝ) (ucPt z) (ueDpoly (X i)) * deriv zetaCut z) z := by
  rw [ueDpoly, mkDerivation_X]
  fin_cases i
  · simpa [ucPt] using hasDerivAt_zetaCut hz
  · simp only [ucPt, aeval_X, Fin.isValue, Fin.mk_one, Matrix.cons_val_one]
    convert (hasDerivAt_zetaCut hz).inv hζ using 1
    · funext v; simp
    · simp only [Matrix.cons_val_zero, map_neg, map_pow, aeval_X, Matrix.cons_val_one]
      field_simp
  · simp only [ucPt, aeval_X, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, map_add, map_sub,
      map_mul, map_pow, aeval_C]
    refine (hasDerivAt_qCut hz).congr_deriv ?_
    rw [deriv_qCut_eq hz hζ]
    simp [Algebra.algebraMap_eq_smul_one]

theorem hasDerivAt_ucFun_poly (f : UfPoly) {z : ℂ} (hz : z ∈ slitPlane) (hζ : zetaCut z ≠ 0) :
    HasDerivAt (fun v => aeval (R := ℝ) (ucPt v) f)
      (aeval (R := ℝ) (ucPt z) (ueDpoly f) * deriv zetaCut z) z := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const z (algebraMap ℝ ℂ a)
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext t; simp
    · simp; ring
  | mul_X p i hp =>
    convert hp.mul (hasDerivAt_ucPt_X i hz hζ) using 1
    · funext t; simp
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring

theorem continuousAt_zetaCut {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt zetaCut z :=
  (hasDerivAt_zetaCut hz).continuousAt

/-- **`d/dz = ζ′ d/dζ` on evaluations** off `z = 1`. -/
theorem hasDerivAt_ucFun (F : UfQ) {z : ℂ} (hz : z ∈ slitPlane) (hζ : zetaCut z ≠ 0) :
    HasDerivAt (ucFun F) (ucFun (ueD F) z * deriv zetaCut z) z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective F
  rw [ueD_mk, ucFun_mk hζ]
  refine (hasDerivAt_ucFun_poly f hz hζ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_slitPlane.mem_nhds hz,
    (continuousAt_zetaCut hz).eventually_ne hζ] with t _ ht
  exact ucFun_mk ht

/-! ### Factoring through `ι` -/

/-- Evaluation of the `(w, y, p)` ring at `w = ζ^{1/2}`, `y = w⁻¹`, `p = q/w`. -/
noncomputable def ufEvC (z : ℂ) (hζ : zetaCut z ≠ 0) : UfQ →+* ℂ :=
  Ideal.Quotient.lift _ (aeval (R := ℝ) ![zetaCut z ^ (1 / 2 : ℂ), (zetaCut z ^ (1 / 2 : ℂ))⁻¹,
    qCut z / zetaCut z ^ (1 / 2 : ℂ)]).toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : zetaCut z ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; tauto
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ufRel, map_sub, aeval_X,
      map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_inv_cancel₀ this, sub_self, mul_zero]

theorem ufEvC_ueι {z : ℂ} (hζ : zetaCut z ≠ 0) (F : UfQ) :
    ufEvC z hζ (ueι F) = ueEvC z hζ F := by
  have hw : zetaCut z ^ (1 / 2 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  suffices (ufEvC z hζ).comp ueι = ueEvC z hζ from congrArg (· F) this
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · simp only [RingHom.comp_apply]
    rw [uf_mk_C, ueι_algebraMap, ← uf_mk_C]; simp [ufEvC, ueEvC]
  · simp only [RingHom.comp_apply]
    fin_cases i
    · show ufEvC z hζ (ueι ufW) = ueEvC z hζ ufW
      rw [ueι_W, map_pow]; simp [ufEvC, ueEvC, ufW, ucPt]
    · show ufEvC z hζ (ueι ufY) = ueEvC z hζ ufY
      rw [ueι_Y, map_pow]; simp [ufEvC, ueEvC, ufY, ucPt, inv_pow]
    · show ufEvC z hζ (ueι ufP) = ueEvC z hζ ufP
      rw [ueι_P, map_mul]; simp [ufEvC, ueEvC, ufW, ufP, ucPt]; field_simp

theorem ueEvC_eq_zero {x : UfQ} (h : ueι x = 0) {z : ℂ} (hζ : zetaCut z ≠ 0) :
    ueEvC z hζ x = 0 := by
  rw [← ufEvC_ueι hζ, h, map_zero]

/-! ### The coefficients -/

/-- `A_k` (10.20.10) for complex `z ≠ 1`. -/
noncomputable def ucA (k : ℕ) (z : ℂ) : ℂ := ucFun (ueA k) z

/-- `B_k` (10.20.11) for complex `z ≠ 1`. -/
noncomputable def ucB (k : ℕ) (z : ℂ) : ℂ := ucFun (ueB k) z

/-- `ψ` (10.20.11) for complex `z ≠ 1`. -/
noncomputable def ucPsi (z : ℂ) : ℂ := ucFun uePsi16 z / 16

theorem ueEvC_W {z : ℂ} (hζ : zetaCut z ≠ 0) : ueEvC z hζ ufW = zetaCut z := by
  simp [ueEvC, ufW, ucPt]

/-- **2.8.17**: `B_k + 2ζ dB_k/dζ = ψA_k − d²A_k/dζ²`. -/
theorem ucAB_rec1 (k : ℕ) {z : ℂ} (hζ : zetaCut z ≠ 0) :
    ucB k z + 2 * zetaCut z * ucFun (ueD (ueB k)) z =
      ucPsi z * ucA k z - ucFun (ueD (ueD (ueA k))) z := by
  set x := 16 * ueD (ueD (ueA k)) - uePsi16 * ueA k + 16 * ueB k + 32 * ufW * ueD (ueB k)
  have hx : ueι x = 0 := by
    simp only [x, map_add, map_sub, map_mul, map_ofNat, ← ufD_ueι, ueι_ueA, ueι_ueB,
      ueι_uePsi16, ueι_W]
    exact ufAk_rec1 k
  have h := ueEvC_eq_zero hx hζ
  simp only [x, map_add, map_sub, map_mul, map_ofNat, ueEvC_W] at h
  simp only [ucA, ucB, ucPsi, ucFun_eq hζ]
  linear_combination h / 16

/-- **2.8.18**: `2 dA_{k+1}/dζ = −d²B_k/dζ² + ψB_k`. -/
theorem ucAB_rec2 (k : ℕ) {z : ℂ} (hζ : zetaCut z ≠ 0) :
    2 * ucFun (ueD (ueA (k + 1))) z = -ucFun (ueD (ueD (ueB k))) z + ucPsi z * ucB k z := by
  set x := 16 * ueD (ueD (ueB k)) - uePsi16 * ueB k + 32 * ueD (ueA (k + 1))
  have hx : ueι x = 0 := by
    simp only [x, map_add, map_sub, map_mul, map_ofNat, ← ufD_ueι, ueι_ueA, ueι_ueB,
      ueι_uePsi16]
    exact ufAk_rec2 k
  have h := ueEvC_eq_zero hx hζ
  simp only [x, map_add, map_sub, map_mul, map_ofNat] at h
  simp only [ucB, ucPsi, ucFun_eq hζ]
  linear_combination h / 16

theorem deriv_zetaCut_eq' {z : ℂ} (hz : z ∈ slitPlane) : deriv zetaCut z = -(z * qCut z)⁻¹ := by
  have h0 := slitPlane_ne_zero hz
  have h1 := deriv_zetaCut_ne_zero hz
  rw [qCut]; field_simp

/-- **The Liouville `ψ` is DLMF's `ψ`** (10.20.11) off `z = 1`. -/
theorem psiC_eq_ucPsi {z : ℂ} (hz : z ∈ slitPlane) (hζ : zetaCut z ≠ 0) : psiC z = ucPsi z := by
  have hz0 := slitPlane_ne_zero hz
  have hq0 := qCut_ne_zero hz
  have hq := hasDerivAt_qCut hz
  have hZ := hasDerivAt_zetaCut hz
  have hzq : z * qCut z ≠ 0 := mul_ne_zero hz0 hq0
  -- `q′` and `ζ′` near `z`
  set g : ℂ → ℂ := fun v => (1 / 2 * qCut v * (zetaCut v)⁻¹ + qCut v ^ 2 - qCut v ^ 4 * (zetaCut v)⁻¹) *
    -(v * qCut v)⁻¹
  have hev : deriv qCut =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz, (continuousAt_zetaCut hz).eventually_ne hζ]
      with v hv hζv
    rw [deriv_qCut_eq hv hζv, deriv_zetaCut_eq' hv]
  have hg := ((((hq.const_mul (1 / 2)).mul (hZ.inv hζ)).add (hq.pow 2)).sub
    ((hq.pow 4).mul (hZ.inv hζ))).mul (((hasDerivAt_id z).mul hq).inv hzq).neg
  have hqq : deriv (deriv qCut) z = _ := hev.deriv_eq.trans hg.deriv
  have e1 := deriv_qCut_eq hz hζ
  have e2 := deriv_zetaCut_eq' hz
  have hsq := qCut_sq hz
  rw [psiC, hqq]
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
    id]
  rw [e1, e2, ucPsi, ucFun_eq hζ]
  simp only [uePsi16, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  simp only [ueEvC, ufY, ufP, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_X, ucPt, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  rw [← hsq] at hζ ⊢
  simp only [Matrix.cons_val_zero]
  have h1 : 1 - z ^ 2 ≠ 0 := right_ne_zero_of_mul hζ
  field_simp
  ring

end Azurite.DLMF
