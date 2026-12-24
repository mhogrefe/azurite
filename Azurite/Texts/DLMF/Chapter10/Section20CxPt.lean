/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxRad
public import Azurite.Texts.DLMF.Chapter10.Section20Decay

@[expose] public section

/-!
# `ψ`, `A_k`, `A_k″ − ψA_k` as values of the `(w, y, p)` polynomials

At `z` in the cut plane, `z ≠ 1`, take `p = (1 − z²)^{−1/2}` (principal), `w = q/p`, `y = w⁻¹`
(`ptC`): `w² = ζ`, `wp = q`, so evaluation at `ptC z` composed with `ι` is the evaluation of
`ℝ[ζ, ζ⁻¹, q]` at `z` (`ufEvP_ueι`). Hence `ψ = ufPsiPoly(ptC)/16` (`psiC_eq_aeval`),
`A_k = ufAkPoly k(ptC)` (`ucAh_eq_aeval`) and `ψA_k − A_k″ = ufGPoly k(ptC)` (`gC_eq_aeval`); with
this choice `p → 1` as `z → 0`.
-/

open Filter Topology Set Complex MvPolynomial

namespace Azurite.DLMF

/-- `(w, y, p) = (q(1 − z²)^{1/2}, (q(1 − z²)^{1/2})⁻¹, (1 − z²)^{−1/2})`. -/
noncomputable def ptC (z : ℂ) : Fin 3 → ℂ := ![qCut z * cw z, (qCut z * cw z)⁻¹, (cw z)⁻¹]

theorem cw_ne_zero_of_slit {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : cw z ≠ 0 := by
  intro h
  have := cw_sq z; rw [h] at this
  have h2 : (z - 1) * (z + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h | h
  · exact hz1 (sub_eq_zero.1 h)
  · have : z = -1 := eq_neg_of_add_eq_zero_left h
    rw [this] at hz; exact absurd hz (by rw [mem_slitPlane_iff]; norm_num)

/-- Evaluation of the `(w, y, p)` ring at `ptC z`. -/
noncomputable def ufEvP (z : ℂ) (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : UfQ →+* ℂ :=
  Ideal.Quotient.lift _ (aeval (R := ℝ) (ptC z)).toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : qCut z * cw z ≠ 0 := mul_ne_zero (qCut_ne_zero hz) (cw_ne_zero_of_slit hz hz1)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ufRel, map_sub, aeval_X,
      map_one, ptC, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_cancel₀ this, sub_self,
      mul_zero]

theorem ufEvP_mk {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) (f : UfPoly) :
    ufEvP z hz hz1 (Ideal.Quotient.mk _ f) = aeval (R := ℝ) (ptC z) f := rfl

theorem ufEvP_ueι {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) (F : UfQ) :
    ufEvP z hz hz1 (ueι F) = ueEvC z (zetaCut_ne_zero_of_ne_one hz1) F := by
  have hq := qCut_ne_zero hz
  have hc := cw_ne_zero_of_slit hz hz1
  have hsq := qCut_sq hz
  have hcw := cw_sq z
  suffices (ufEvP z hz hz1).comp ueι = ueEvC z (zetaCut_ne_zero_of_ne_one hz1) from
    congrArg (· F) this
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · simp only [RingHom.comp_apply]
    rw [uf_mk_C, ueι_algebraMap, ← uf_mk_C]; simp [ufEvP, ueEvC]
  · simp only [RingHom.comp_apply]
    fin_cases i
    · show ufEvP z hz hz1 (ueι ufW) = ueEvC z _ ufW
      rw [ueι_W, map_pow]
      simp only [ufEvP, ueEvC, ufW, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, ptC, ucPt, Matrix.cons_val_zero]
      rw [← hsq, ← hcw]; ring
    · show ufEvP z hz hz1 (ueι ufY) = ueEvC z _ ufY
      rw [ueι_Y, map_pow]
      simp only [ufEvP, ueEvC, ufY, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, ptC, ucPt, Matrix.cons_val_one]
      rw [← hsq, ← hcw]; simp only [Matrix.cons_val_zero]; field_simp
    · show ufEvP z hz hz1 (ueι ufP) = ueEvC z _ ufP
      rw [ueι_P, map_mul]
      simp only [ufEvP, ueEvC, ufW, ufP, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, ptC, ucPt, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp

/-- **`ψ = ufPsiPoly(ptC)/16`** off `z = 1`. -/
theorem psiC_eq_aeval {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    psiC z = aeval (R := ℝ) (ptC z) ufPsiPoly / 16 := by
  rw [psiC_eq_ucPsi hz (zetaCut_ne_zero_of_ne_one hz1), ucPsi,
    ucFun_eq (zetaCut_ne_zero_of_ne_one hz1), ← ufEvP_ueι hz hz1, ueι_uePsi16, ← mk_ufPsiPoly,
    ufEvP_mk]

/-- **`A_k = ufAkPoly k(ptC)`** off `z = 1`. -/
theorem ucAh_eq_aeval (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    ucAh k z = aeval (R := ℝ) (ptC z) (ufAkPoly k) := by
  rw [ucAh_eq hz hz1, ucA, ucFun_eq (zetaCut_ne_zero_of_ne_one hz1), ← ufEvP_ueι hz hz1,
    ueι_ueA, ← mk_ufAkPoly, ufEvP_mk]

/-- **`ψA_k − A_k″ = ufGPoly k(ptC)`** off `z = 1`. -/
theorem gC_eq_aeval (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    psiC z * ucAh k z - dOp (dOp (ucAh k)) z = aeval (R := ℝ) (ptC z) (ufGPoly k) := by
  have hζ := zetaCut_ne_zero_of_ne_one hz1
  rw [dOp_dOp_ext (fun w hw hw1 => ucAh_eq hw hw1) hz hz1, psiC_eq_ucPsi hz hζ, ucAh_eq hz hz1,
    ucPsi, ucA, ucFun_eq hζ, ucFun_eq hζ, ucFun_eq hζ]
  have : aeval (R := ℝ) (ptC z) (ufGPoly k) = ufEvP z hz hz1 (ueι
      (algebraMap ℝ UfQ (1 / 16) * uePsi16 * ueA k - ueD (ueD (ueA k)))) := by
    rw [← ufEvP_mk hz hz1]
    congr 1
    simp only [ufGPoly, map_sub, map_mul, uf_mk_C, mk_ufAkPoly, mk_ufPsiPoly, ← ufD_ufD_mk,
      ueι_algebraMap, ueι_uePsi16, ueι_ueA, ← ufD_ueι]
  have h16 : ueEvC z hζ (algebraMap ℝ UfQ (1 / 16)) = 1 / 16 := by
    rw [← uf_mk_C, ueEvC_mk, aeval_C]; push_cast; rfl
  rw [this, ufEvP_ueι, map_sub, map_mul, map_mul, h16]
  ring

end Azurite.DLMF
