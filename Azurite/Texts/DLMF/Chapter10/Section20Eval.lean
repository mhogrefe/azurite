/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Even
public import Azurite.Texts.DLMF.Chapter10.Section20Coord

@[expose] public section

/-!
# DLMF 10.20.10–10.20.11 as real functions of `ζ ≠ 0`

Elements of `ℝ[ζ, ζ⁻¹, q]` evaluate at `ζ ≠ 0` with `q = q(ζ)` (`ueEv`, `ueFun`), and `d/dζ` of
the evaluation is the evaluation of `ueD` (`hasDerivAt_ueFun`). The `(w, y, p)` ring evaluates at
`w = ζ^{1/2}`, `p = (1 − z²)^{−1/2}` for `ζ > 0` (`ufEvPos`) and, with DLMF's branch replacements,
at `w = −i(−ζ)^{1/2}`, `p = i(z² − 1)^{−1/2}` for `ζ < 0` (`ufEvNeg`); both agree with `ueEv ∘ ι`.
Hence `A_k(ζ) := ueFun (ueA k) ζ` is real-valued, equals DLMF's 10.20.10 for `0 < z < 1`
(`unifA_eq_pos`) and its branch-replaced form for `z > 1` (`unifA_eq_neg`), likewise `B_k`
(10.20.11), and the pair satisfies 2.8.17–2.8.18 for `ζ ≠ 0` (`unifAB_rec1`, `unifAB_rec2`).
-/

open MvPolynomial Complex
open scoped Real

namespace Azurite.DLMF

/-- Evaluation of `ℝ[ζ, ζ⁻¹, q]` at `ζ ≠ 0`, `q = q(ζ)`. -/
noncomputable def ueEv (ζ : ℝ) (hζ : ζ ≠ 0) : UfQ →+* ℝ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval ![ζ, ζ⁻¹, unifQ ζ]) fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [ufRel, hζ]

theorem ueEv_mk {ζ : ℝ} (hζ : ζ ≠ 0) (f : UfPoly) :
    ueEv ζ hζ (Ideal.Quotient.mk _ f) = MvPolynomial.eval ![ζ, ζ⁻¹, unifQ ζ] f := rfl

/-- The real function of an element of `ℝ[ζ, ζ⁻¹, q]` (meaningful for `ζ ≠ 0`). -/
noncomputable def ueFun (F : UfQ) (ζ : ℝ) : ℝ :=
  MvPolynomial.eval ![ζ, ζ⁻¹, unifQ ζ] (Ideal.Quotient.mk_surjective F).choose

theorem ueFun_eq {F : UfQ} {ζ : ℝ} (hζ : ζ ≠ 0) : ueFun F ζ = ueEv ζ hζ F := by
  conv_rhs => rw [← (Ideal.Quotient.mk_surjective F).choose_spec]
  rfl

theorem ueFun_mk {f : UfPoly} {ζ : ℝ} (hζ : ζ ≠ 0) :
    ueFun (Ideal.Quotient.mk _ f) ζ = MvPolynomial.eval ![ζ, ζ⁻¹, unifQ ζ] f := by
  rw [ueFun_eq hζ, ueEv_mk]

theorem hasDerivAt_unifQ (ζ : ℝ) : HasDerivAt unifQ (deriv unifQ ζ) ζ :=
  (contDiff_unifQ.differentiable (by simp) ζ).hasDerivAt

theorem hasDerivAt_eval_X (i : Fin 3) {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun t => MvPolynomial.eval ![t, t⁻¹, unifQ t] (X i))
      (MvPolynomial.eval ![ζ, ζ⁻¹, unifQ ζ] (ueDpoly (X i))) ζ := by
  rw [ueDpoly, mkDerivation_X]
  fin_cases i
  · simpa using hasDerivAt_id' ζ
  · simpa [pow_two] using hasDerivAt_inv hζ
  · simp only [eval_X, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, map_add, map_sub, map_mul,
      map_pow, eval_C]
    refine (hasDerivAt_unifQ ζ).congr_deriv ?_
    have h := unifQ_ode ζ
    field_simp
    linear_combination 2 * h

theorem hasDerivAt_eval_poly (f : UfPoly) {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun t => MvPolynomial.eval ![t, t⁻¹, unifQ t] f)
      (MvPolynomial.eval ![ζ, ζ⁻¹, unifQ ζ] (ueDpoly f)) ζ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const ζ a
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext t; simp
    · simp
  | mul_X p i hp =>
    convert hp.mul (hasDerivAt_eval_X i hζ) using 1
    · funext t; simp
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring

/-- **`d/dζ` commutes with evaluation** off `ζ = 0`. -/
theorem hasDerivAt_ueFun (F : UfQ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasDerivAt (ueFun F) (ueFun (ueD F) ζ) ζ := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective F
  rw [ueD_mk, ueFun_mk hζ]
  refine (hasDerivAt_eval_poly f hζ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hζ] with t ht
  exact ueFun_mk ht

/-! ### The two branches -/

theorem one_sub_sq_unifZOf_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < 1 - unifZOf ζ ^ 2 := by
  have h1 := unifZOf_lt_one hζ; have h0 := unifZOf_pos ζ; nlinarith

theorem sq_unifZOf_sub_one_pos {ζ : ℝ} (hζ : ζ < 0) : 0 < unifZOf ζ ^ 2 - 1 := by
  have h1 := one_lt_unifZOf hζ; nlinarith

/-- `ζ > 0`: `w = ζ^{1/2}`, `y = ζ^{−1/2}`, `p = (1 − z²)^{−1/2}`. -/
noncomputable def ufEvPos (ζ : ℝ) (hζ : 0 < ζ) : UfQ →+* ℝ :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval ![√ζ, (√ζ)⁻¹, (√(1 - unifZOf ζ ^ 2))⁻¹]) fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : √ζ ≠ 0 := (Real.sqrt_pos.2 hζ).ne'
    simp [ufRel, this]

/-- `ζ < 0` (DLMF's replacements): `w = −i(−ζ)^{1/2}`, `y = i(−ζ)^{−1/2}`, `p = i(z² − 1)^{−1/2}`. -/
noncomputable def ufEvNeg (ζ : ℝ) (hζ : ζ < 0) : UfQ →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval (R := ℝ)
    ![-I * (√(-ζ) : ℂ), I * ((√(-ζ))⁻¹ : ℝ), I * ((√(unifZOf ζ ^ 2 - 1))⁻¹ : ℝ)]).toRingHom
    fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : (√(-ζ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (neg_pos.2 hζ)).ne'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ufRel, map_sub, aeval_X,
      map_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_inv]
    field_simp
    rw [Complex.I_sq]; ring

theorem unifQ_eq_pos {ζ : ℝ} (hζ : 0 < ζ) : unifQ ζ = √ζ * (√(1 - unifZOf ζ ^ 2))⁻¹ := by
  have h := unifQ_sq_mul ζ
  have h1 := one_sub_sq_unifZOf_pos hζ
  rw [← Real.sqrt_sq (unifQ_pos ζ).le, show unifQ ζ ^ 2 = ζ / (1 - unifZOf ζ ^ 2) by
    field_simp; linarith, Real.sqrt_div' _ h1.le, div_eq_mul_inv]

theorem unifQ_eq_neg {ζ : ℝ} (hζ : ζ < 0) :
    unifQ ζ = √(-ζ) * (√(unifZOf ζ ^ 2 - 1))⁻¹ := by
  have h := unifQ_sq_mul ζ
  have h1 := sq_unifZOf_sub_one_pos hζ
  rw [← Real.sqrt_sq (unifQ_pos ζ).le, show unifQ ζ ^ 2 = -ζ / (unifZOf ζ ^ 2 - 1) by
    field_simp; linarith, Real.sqrt_div' _ h1.le, div_eq_mul_inv]

theorem ufEvPos_ueι {ζ : ℝ} (hζ : 0 < ζ) (F : UfQ) :
    ufEvPos ζ hζ (ueι F) = ueEv ζ hζ.ne' F := by
  suffices (ufEvPos ζ hζ).comp ueι = ueEv ζ hζ.ne' from congrArg (· F) this
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · simp only [RingHom.comp_apply]
    rw [uf_mk_C, ueι_algebraMap, ← uf_mk_C]; simp [ufEvPos, ueEv]
  · have hs := Real.sqrt_pos.2 hζ
    simp only [RingHom.comp_apply]
    fin_cases i
    · show ufEvPos ζ hζ (ueι ufW) = ueEv ζ hζ.ne' ufW
      rw [ueι_W, map_pow]; simp [ufEvPos, ueEv, ufW, Real.sq_sqrt hζ.le]
    · show ufEvPos ζ hζ (ueι ufY) = ueEv ζ hζ.ne' ufY
      rw [ueι_Y, map_pow]; simp [ufEvPos, ueEv, ufY, inv_pow, Real.sq_sqrt hζ.le]
    · show ufEvPos ζ hζ (ueι ufP) = ueEv ζ hζ.ne' ufP
      rw [ueι_P, map_mul]; simp [ufEvPos, ueEv, ufW, ufP, unifQ_eq_pos hζ]

theorem ufEvNeg_ueι {ζ : ℝ} (hζ : ζ < 0) (F : UfQ) :
    ufEvNeg ζ hζ (ueι F) = (ueEv ζ hζ.ne F : ℂ) := by
  suffices (ufEvNeg ζ hζ).comp ueι = (Complex.ofRealHom).comp (ueEv ζ hζ.ne) from
    congrArg (· F) this
  have ha := Real.sqrt_pos.2 (neg_pos.2 hζ)
  have hsq : ((√(-ζ) : ℝ) : ℂ) ^ 2 = -ζ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.2 hζ).le]; push_cast; ring
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · simp only [RingHom.comp_apply]
    rw [uf_mk_C, ueι_algebraMap, ← uf_mk_C]; simp [ufEvNeg, ueEv]
  · simp only [RingHom.comp_apply]
    fin_cases i
    · show ufEvNeg ζ hζ (ueι ufW) = (ueEv ζ hζ.ne ufW : ℂ)
      rw [ueι_W, map_pow]
      simp only [ufEvNeg, ueEv, ufW, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, eval_X]
      simp only [Matrix.cons_val_zero]
      rw [mul_pow, neg_sq, Complex.I_sq, hsq]; ring
    · show ufEvNeg ζ hζ (ueι ufY) = (ueEv ζ hζ.ne ufY : ℂ)
      rw [ueι_Y, map_pow]
      simp only [ufEvNeg, ueEv, ufY, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, eval_X]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_inv]
      rw [mul_pow, Complex.I_sq, inv_pow, hsq]
      have : (ζ : ℂ) ≠ 0 := by exact_mod_cast hζ.ne
      field_simp
    · show ufEvNeg ζ hζ (ueι ufP) = (ueEv ζ hζ.ne ufP : ℂ)
      rw [ueι_P, map_mul]
      simp only [ufEvNeg, ueEv, ufW, ufP, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, eval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        unifQ_eq_neg hζ]
      push_cast
      rw [show -I * (√(-ζ) : ℂ) * (I * (√(unifZOf ζ ^ 2 - 1) : ℂ)⁻¹) =
        -(I * I) * ((√(-ζ) : ℂ) * (√(unifZOf ζ ^ 2 - 1) : ℂ)⁻¹) by ring, Complex.I_mul_I]
      ring

/-- An element of `ℝ[ζ, ζ⁻¹, q]` whose image under `ι` vanishes evaluates to `0` at every `ζ ≠ 0`. -/
theorem ueEv_eq_zero {x : UfQ} (h : ueι x = 0) {ζ : ℝ} (hζ : ζ ≠ 0) : ueEv ζ hζ x = 0 := by
  rcases lt_or_gt_of_ne hζ with hn | hp
  · have := ufEvNeg_ueι hn x
    rw [h, map_zero] at this
    exact_mod_cast this.symm
  · rw [← ufEvPos_ueι hp, h, map_zero]

/-! ### DLMF's coefficients as real functions -/

/-- `A_k(ζ)` (10.20.10), for `ζ ≠ 0`. -/
noncomputable def unifA (k : ℕ) (ζ : ℝ) : ℝ := ueFun (ueA k) ζ

/-- `B_k(ζ)` (10.20.11), for `ζ ≠ 0`. -/
noncomputable def unifB (k : ℕ) (ζ : ℝ) : ℝ := ueFun (ueB k) ζ

/-- `ψ(ζ)` of the Liouville form of Bessel's equation, for `ζ ≠ 0`. -/
noncomputable def unifPsi (ζ : ℝ) : ℝ := ueFun uePsi16 ζ / 16

theorem ringHom_aeval_real (φ : UfQ →+* ℝ) (hφ : ∀ r, φ (algebraMap ℝ UfQ r) = r) (x : UfQ)
    (f : Polynomial ℝ) : φ (Polynomial.aeval x f) = f.eval (φ x) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, hφ]

theorem ringHom_aeval_complex (φ : UfQ →+* ℂ) (hφ : ∀ r, φ (algebraMap ℝ UfQ r) = r) (x : UfQ)
    (f : Polynomial ℝ) :
    φ (Polynomial.aeval x f) = (f.map (algebraMap ℝ ℂ)).eval (φ x) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, hφ]; rfl

theorem ufEvPos_algebraMap {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ufEvPos ζ hζ (algebraMap ℝ UfQ r) = r := by
  rw [← uf_mk_C]; simp [ufEvPos]

theorem ufEvNeg_algebraMap {ζ : ℝ} (hζ : ζ < 0) (r : ℝ) :
    ufEvNeg ζ hζ (algebraMap ℝ UfQ r) = r := by
  rw [← uf_mk_C]; simp [ufEvNeg]

theorem ufEvPos_Y {ζ : ℝ} (hζ : 0 < ζ) : ufEvPos ζ hζ ufY = (√ζ)⁻¹ := by simp [ufEvPos, ufY]
theorem ufEvPos_P {ζ : ℝ} (hζ : 0 < ζ) : ufEvPos ζ hζ ufP = (√(1 - unifZOf ζ ^ 2))⁻¹ := by
  simp [ufEvPos, ufP]
theorem ufEvNeg_Y {ζ : ℝ} (hζ : ζ < 0) : ufEvNeg ζ hζ ufY = I * ((√(-ζ))⁻¹ : ℝ) := by
  simp [ufEvNeg, ufY]
theorem ufEvNeg_P {ζ : ℝ} (hζ : ζ < 0) :
    ufEvNeg ζ hζ ufP = I * ((√(unifZOf ζ ^ 2 - 1))⁻¹ : ℝ) := by
  simp [ufEvNeg, ufP]

theorem unif_inv_sqrt_pow {a : ℝ} (ha : 0 < a) (n : ℕ) : ((√a)⁻¹) ^ n = a ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  congr 1; ring

theorem unif_inv_sqrt_eq {a : ℝ} (ha : 0 < a) : (√a)⁻¹ = a ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]

/-- **DLMF 10.20.10, `0 < z < 1`**: `A_k(ζ) = ∑_{j ≤ 2k} (3/2)ʲ v_j ζ^{−3j/2} U_{2k−j}((1 − z²)^{−1/2})`. -/
theorem unifA_eq_pos (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    unifA k ζ = ∑ j ∈ Finset.range (2 * k + 1), (3 / 2) ^ j * airyV j * ζ ^ (-(3 * j : ℝ) / 2) *
      debyeU (2 * k - j) ((1 - unifZOf ζ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  rw [unifA, ueFun_eq hζ.ne', ← ufEvPos_ueι hζ, ueι_ueA, ufAk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvPos_algebraMap, map_pow, ufEvPos_Y,
    ringHom_aeval_real _ (ufEvPos_algebraMap hζ), ufEvPos_P, debyeU_eq_eval,
    unif_inv_sqrt_pow hζ, unif_inv_sqrt_eq (one_sub_sq_unifZOf_pos hζ)]
  push_cast; ring_nf

/-- **DLMF 10.20.10, `z > 1`**, with DLMF's replacements `ζ^{−3j/2} → i^{3j}(−ζ)^{−3j/2}`,
`(1 − z²)^{−1/2} → i(z² − 1)^{−1/2}`; the value is real. -/
theorem unifA_eq_neg (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    (unifA k ζ : ℂ) = ∑ j ∈ Finset.range (2 * k + 1), ((3 / 2) ^ j * airyV j : ℝ) *
      (I ^ (3 * j) * ((-ζ) ^ (-(3 * j : ℝ) / 2) : ℝ)) *
      debyeUC (2 * k - j) (I * ((unifZOf ζ ^ 2 - 1) ^ (-(1 / 2 : ℝ)) : ℝ)) := by
  rw [unifA, ueFun_eq hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueA, ufAk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvNeg_algebraMap, map_pow, ufEvNeg_Y,
    ringHom_aeval_complex _ (ufEvNeg_algebraMap hζ), ufEvNeg_P, debyeUC,
    unif_inv_sqrt_eq (sq_unifZOf_sub_one_pos hζ), mul_pow, ← Complex.ofReal_pow,
    unif_inv_sqrt_pow (neg_pos.2 hζ)]
  push_cast; ring

/-- **DLMF 10.20.11, `0 < z < 1`**:
`B_k(ζ) = −ζ^{−1/2} ∑_{j ≤ 2k+1} (3/2)ʲ u_j ζ^{−3j/2} U_{2k−j+1}((1 − z²)^{−1/2})`. -/
theorem unifB_eq_pos (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    unifB k ζ = -(ζ ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.range (2 * k + 2), (3 / 2) ^ j * airyU j *
      ζ ^ (-(3 * j : ℝ) / 2) * debyeU (2 * k + 1 - j) ((1 - unifZOf ζ ^ 2) ^ (-(1 / 2 : ℝ)))) := by
  rw [unifB, ueFun_eq hζ.ne', ← ufEvPos_ueι hζ, ueι_ueB, ufBk, map_neg, map_mul, map_sum,
    ufEvPos_Y, unif_inv_sqrt_eq hζ]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvPos_algebraMap, map_pow, ufEvPos_Y,
    ringHom_aeval_real _ (ufEvPos_algebraMap hζ), ufEvPos_P, debyeU_eq_eval,
    unif_inv_sqrt_pow hζ, unif_inv_sqrt_eq (one_sub_sq_unifZOf_pos hζ)]
  push_cast; ring_nf

/-- **DLMF 10.20.11, `z > 1`** (`ζ^{−1/2} → i(−ζ)^{−1/2}`). -/
theorem unifB_eq_neg (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    (unifB k ζ : ℂ) = -((I * ((-ζ) ^ (-(1 / 2 : ℝ)) : ℝ)) *
      ∑ j ∈ Finset.range (2 * k + 2), ((3 / 2) ^ j * airyU j : ℝ) *
      (I ^ (3 * j) * ((-ζ) ^ (-(3 * j : ℝ) / 2) : ℝ)) *
      debyeUC (2 * k + 1 - j) (I * ((unifZOf ζ ^ 2 - 1) ^ (-(1 / 2 : ℝ)) : ℝ))) := by
  rw [unifB, ueFun_eq hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueB, ufBk, map_neg, map_mul, map_sum,
    ufEvNeg_Y, unif_inv_sqrt_eq (neg_pos.2 hζ)]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvNeg_algebraMap, map_pow, ufEvNeg_Y,
    ringHom_aeval_complex _ (ufEvNeg_algebraMap hζ), ufEvNeg_P, debyeUC,
    unif_inv_sqrt_eq (sq_unifZOf_sub_one_pos hζ), mul_pow, ← Complex.ofReal_pow,
    unif_inv_sqrt_pow (neg_pos.2 hζ)]
  push_cast; ring

/-! ### The recurrences 2.8.17–2.8.18 for `ζ ≠ 0` -/

theorem ueEv_W {ζ : ℝ} (hζ : ζ ≠ 0) : ueEv ζ hζ ufW = ζ := by simp [ueEv, ufW]

/-- **2.8.17**: `B_k + 2ζB_k′ = ψA_k − A_k″` (primes from `hasDerivAt_ueFun`). -/
theorem unifAB_rec1 (k : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    unifB k ζ + 2 * ζ * ueFun (ueD (ueB k)) ζ =
      unifPsi ζ * unifA k ζ - ueFun (ueD (ueD (ueA k))) ζ := by
  set x := 16 * ueD (ueD (ueA k)) - uePsi16 * ueA k + 16 * ueB k + 32 * ufW * ueD (ueB k)
  have hx : ueι x = 0 := by
    simp only [x, map_add, map_sub, map_mul, map_ofNat, ← ufD_ueι, ueι_ueA, ueι_ueB,
      ueι_uePsi16, ueι_W]
    exact ufAk_rec1 k
  have h := ueEv_eq_zero hx hζ
  simp only [x, map_add, map_sub, map_mul, map_ofNat, ueEv_W] at h
  simp only [unifA, unifB, unifPsi, ueFun_eq hζ]
  linear_combination h / 16

/-- **2.8.18**: `2A_{k+1}′ = −B_k″ + ψB_k`. -/
theorem unifAB_rec2 (k : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    2 * ueFun (ueD (ueA (k + 1))) ζ = -ueFun (ueD (ueD (ueB k))) ζ + unifPsi ζ * unifB k ζ := by
  set x := 16 * ueD (ueD (ueB k)) - uePsi16 * ueB k + 32 * ueD (ueA (k + 1))
  have hx : ueι x = 0 := by
    simp only [x, map_add, map_sub, map_mul, map_ofNat, ← ufD_ueι, ueι_ueA, ueι_ueB,
      ueι_uePsi16]
    exact ufAk_rec2 k
  have h := ueEv_eq_zero hx hζ
  simp only [x, map_add, map_sub, map_mul, map_ofNat] at h
  simp only [unifB, unifPsi, ueFun_eq hζ]
  linear_combination h / 16

end Azurite.DLMF
