/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schneider.AuxFunction
public import Azurite.Theory.Schneider.Derivation
public import Mathlib.NumberTheory.SiegelsLemma

@[expose] public section

/-!
# The data, the Gaussian integer values and the start (Siegel's lemma)

`SData`: a rectangular lattice `ℤ + itℤ` with `℘(1/2) = a²A`, `g₂ = 2a⁴B`, `2π = a·c` for a real
`a > 0` and integers `A`, `B`, `c` — the situation of a rational `AGM(1, b)`, to be refuted.

For integer coefficients `cf i j` (`i, j < q`), `polyS q cf = Σ cf i j P^i E^j` and
`gval cf s` is the Gaussian integer `(sD^s polyS)(A, 0, −1, i)`; then (`iteratedDeriv_PhiS`)

  `PhiS⁽ˢ⁾(1/2 + k) = a^s · gval cf s`  for every integer `k`

(the functions have the period `1`).  `exists_coeffs`: by Siegel's lemma there are coefficients,
not all `0`, with `gval cf s = 0` for `s < T = κ²` (`q = 2κ`) and
`|cf i j| ≤ q²·(K(2q + T))^T·M^(2q+T)`.
-/

namespace Azurite.Schneider

open MvPolynomial Azurite.Chudnovsky

theorem re_sum_gauss {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Zsqrtd.re_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

theorem im_sum_gauss {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Zsqrtd.im_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

/-- The data of a counterexample. -/
structure SData where
  t : ℝ
  ht : 0 < t
  a : ℝ
  ha : 0 < a
  A : ℤ
  B : ℤ
  c : ℤ
  hP : (rect ht).weierstrassP (1 / 2) = (a : ℂ) ^ 2 * A
  hg : (rect ht).g₂ = 2 * (a : ℂ) ^ 4 * B
  hc : 2 * (Real.pi : ℂ) = (a : ℂ) * c

/-- `Σ_{i,j<q} cf i j P^i E^j`. -/
noncomputable def polyS (q : ℕ) (cf : ℕ → ℕ → ℤ) : MvPolynomial (Fin 4) ℤ :=
  ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, cf i j • mono i j

namespace SData

variable (D : SData)

theorem ha' : (D.a : ℂ) ≠ 0 := by exact_mod_cast D.ha.ne'

/-- The Gaussian integer value of the `s`-th derivative of the monomial `P^i E^j`. -/
noncomputable def gmono (i j s : ℕ) : GaussianInt :=
  aeval (gpt D.A) ((sD D.B D.c)^[s] (mono i j))

/-- The Gaussian integer value of the `s`-th derivative of `polyS q cf`. -/
noncomputable def gval (q : ℕ) (cf : ℕ → ℕ → ℤ) (s : ℕ) : GaussianInt :=
  aeval (gpt D.A) ((sD D.B D.c)^[s] (polyS q cf))

theorem gval_eq (q : ℕ) (cf : ℕ → ℕ → ℤ) (s : ℕ) :
    D.gval q cf s = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, cf i j • D.gmono i j s := by
  have h : ∀ P, (sD D.B D.c)^[s] P
      = (((sD D.B D.c : MvPolynomial (Fin 4) ℤ →ₗ[ℤ] MvPolynomial (Fin 4) ℤ)) ^ s) P := fun P =>
    (pow_apply_eq_iterate
      (sD D.B D.c : MvPolynomial (Fin 4) ℤ →ₗ[ℤ] MvPolynomial (Fin 4) ℤ) s P).symm
  simp only [gval, gmono, h, polyS, map_sum, map_zsmul]

/-- The auxiliary function is the polynomial at the point of the functions. -/
theorem aeval_polyS (q : ℕ) (cf : ℕ → ℕ → ℤ) (u : ℂ) :
    aeval (spt (rect D.ht) D.a u) (polyS q cf)
      = PhiS (rect D.ht) D.a q (fun i j => (cf i j : ℂ)) u := by
  simp only [polyS, PhiS, map_sum, mono, map_mul, map_pow, aeval_X, zsmul_eq_mul, map_intCast]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [spt, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem int_mem_rect (k : ℤ) : (k : ℂ) ∈ (rect D.ht).lattice := by
  have := zsmul_mem (one_mem_rect D.ht) k
  simpa using this

/-- The functions at the points `1/2 + k`. -/
theorem spt_half_add (k : ℤ) :
    spt (rect D.ht) D.a (1 / 2 + k) = fun i => GaussianInt.toComplex (gpt D.A i) := by
  refine spt_eq_gpt D.ha' ?_ ?_ ?_
  · have := (rect D.ht).weierstrassP_add_coe (1 / 2) ⟨k, D.int_mem_rect k⟩
    rw [this, D.hP]
  · have := (rect D.ht).derivWeierstrassP_add_coe (1 / 2) ⟨k, D.int_mem_rect k⟩
    rw [this, deriv_half₁]
  · have e : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 + k)
        = Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) := by ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The derivatives of the auxiliary function at `1/2 + k`.** -/
theorem iteratedDeriv_PhiS (q : ℕ) (cf : ℕ → ℕ → ℤ) (s : ℕ) (k : ℤ) :
    iteratedDeriv s (PhiS (rect D.ht) D.a q (fun i j => (cf i j : ℂ))) (1 / 2 + k)
      = (D.a : ℂ) ^ s * GaussianInt.toComplex (D.gval q cf s) := by
  have hfun : PhiS (rect D.ht) D.a q (fun i j => (cf i j : ℂ))
      = fun w => aeval (spt (rect D.ht) D.a w) (polyS q cf) := by
    funext u
    exact (D.aeval_polyS q cf u).symm
  rw [hfun, iteratedDeriv_aeval_spt D.ha' D.hg D.hc _ s (half_add_int_notMem D.ht k),
    D.spt_half_add k, gval, toComplex_aeval]

/-- The bound for the entries of the linear system. -/
noncomputable def entryBound (q T : ℕ) : ℝ :=
  (sK D.B D.c * (2 * q + T : ℕ)) ^ T * (max |(D.A : ℝ)| 1) ^ (2 * q + T)

theorem one_le_entryBound (q T : ℕ) (hq : 0 < q) : 1 ≤ D.entryBound q T := by
  unfold entryBound
  have h1 : 1 ≤ sK D.B D.c * (2 * q + T : ℕ) := by
    have hK : 6 ≤ sK D.B D.c := by unfold sK; linarith [abs_nonneg (D.B : ℝ), abs_nonneg (D.c : ℝ)]
    have hq' : (1 : ℝ) ≤ (2 * q + T : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + T)
    nlinarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ (le_max_right _ _))

theorem norm_gmono_le {q T i j s : ℕ} (hi : i < q) (hj : j < q) (hs : s < T) :
    ‖GaussianInt.toComplex (D.gmono i j s)‖ ≤ D.entryBound q T := by
  refine (norm_gval_mono_le D.A D.B D.c i j s).trans ?_
  unfold entryBound
  have hK : 6 ≤ sK D.B D.c := by unfold sK; linarith [abs_nonneg (D.B : ℝ), abs_nonneg (D.c : ℝ)]
  have hle : i + j + s ≤ 2 * q + T := by omega
  have hle' : ((i + j + s : ℕ) : ℝ) ≤ (2 * q + T : ℕ) := by exact_mod_cast hle
  have hb : 1 ≤ sK D.B D.c * (2 * q + T : ℕ) := by
    have hq' : (1 : ℝ) ≤ (2 * q + T : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + T)
    nlinarith
  have h1 : (sK D.B D.c * (i + j + s : ℕ)) ^ s ≤ (sK D.B D.c * (2 * q + T : ℕ)) ^ T :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hle' (by linarith)) s).trans
      (pow_le_pow_right₀ hb hs.le)
  have h2 : (max |(D.A : ℝ)| 1) ^ (i + j + s) ≤ (max |(D.A : ℝ)| 1) ^ (2 * q + T) :=
    pow_le_pow_right₀ (le_max_right _ _) hle
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

attribute [local instance] Matrix.seminormedAddCommGroup in
/-- **The coefficients** (Siegel's lemma): integers `cf i j`, not all `0` and not too large,
such that the first `T = κ²` derivatives vanish at `1/2`. -/
theorem exists_coeffs {κ : ℕ} (hκ : 0 < κ) :
    ∃ cf : ℕ → ℕ → ℤ, (∃ i < 2 * κ, ∃ j < 2 * κ, cf i j ≠ 0) ∧
      (∀ s < κ * κ, D.gval (2 * κ) cf s = 0) ∧
      ∀ i j, |(cf i j : ℝ)| ≤ ((2 * κ) * (2 * κ) : ℕ) * D.entryBound (2 * κ) (κ * κ) := by
  classical
  set q := 2 * κ with hq
  set T := κ * κ with hT
  have hq0 : 0 < q := by omega
  have hT0 : 0 < T := Nat.mul_pos hκ hκ
  let A : Matrix (Fin T × Bool) (Fin q × Fin q) ℤ := fun x ij =>
    if x.2 then (D.gmono ij.1 ij.2 x.1).re else (D.gmono ij.1 ij.2 x.1).im
  have hcardα : Fintype.card (Fin T × Bool) = T * 2 := by simp
  have hcardβ : Fintype.card (Fin q × Fin q) = q * q := by simp
  have hqT : q * q = 4 * T := by rw [hq, hT]; ring
  have hn : Fintype.card (Fin T × Bool) < Fintype.card (Fin q × Fin q) := by
    rw [hcardα, hcardβ, hqT]
    omega
  have hm' : 0 < Fintype.card (Fin T × Bool) := by
    rw [hcardα]
    omega
  obtain ⟨c, hc0, hAc, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hn hm'
  set cf : ℕ → ℕ → ℤ := fun i j => if h : i < q ∧ j < q then c (⟨i, h.1⟩, ⟨j, h.2⟩) else 0
    with hcf
  have hcfc : ∀ ij : Fin q × Fin q, cf ij.1 ij.2 = c ij := fun ij => by
    simp only [hcf, ij.1.isLt, ij.2.isLt, and_self, ↓reduceDIte, Fin.eta]
  have hsum : ∀ G : ℕ → ℕ → ℤ, ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, cf i j * G i j
      = ∑ ij : Fin q × Fin q, c ij * G ij.1 ij.2 := by
    intro G
    rw [Fintype.sum_prod_type, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcfc (i, j)]
  refine ⟨cf, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hc0
    funext ij
    rw [← hcfc ij]
    exact hcon ij.1 ij.1.isLt ij.2 ij.2.isLt
  · intro s hs
    rw [D.gval_eq]
    have h1 := congrFun hAc (⟨s, hs⟩, true)
    have h2 := congrFun hAc (⟨s, hs⟩, false)
    simp only [Matrix.mulVec, dotProduct, A, Pi.zero_apply, ite_true, Bool.false_eq_true,
      ite_false] at h1 h2
    rw [Zsqrtd.ext_iff]
    refine ⟨?_, ?_⟩
    · rw [Zsqrtd.re_zero]
      have : (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, cf i j • D.gmono i j s).re
          = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, cf i j * (D.gmono i j s).re := by
        rw [re_sum_gauss]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [re_sum_gauss]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [zsmul_eq_mul, Zsqrtd.re_smul]
      rw [this, hsum fun i j => (D.gmono i j s).re, ← h1]
      exact Finset.sum_congr rfl fun ij _ => by ring
    · rw [Zsqrtd.im_zero]
      have : (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, cf i j • D.gmono i j s).im
          = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, cf i j * (D.gmono i j s).im := by
        rw [im_sum_gauss]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [im_sum_gauss]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [zsmul_eq_mul, Zsqrtd.im_smul]
      rw [this, hsum fun i j => (D.gmono i j s).im, ← h2]
      exact Finset.sum_congr rfl fun ij _ => by ring
  · intro i j
    set Ab : ℝ := D.entryBound q T with hAb
    have hAb1 : 1 ≤ Ab := D.one_le_entryBound q T hq0
    have hA : ‖A‖ ≤ Ab := by
      rw [Matrix.norm_le_iff (by linarith)]
      intro x ij
      rw [Int.norm_eq_abs]
      have hb := D.norm_gmono_le ij.1.isLt ij.2.isLt x.1.isLt
      show |((if x.2 then (D.gmono ij.1 ij.2 x.1).re else (D.gmono ij.1 ij.2 x.1).im : ℤ) : ℝ)|
        ≤ Ab
      split_ifs
      · rw [GaussianInt.intCast_re]
        exact (Complex.abs_re_le_norm _).trans hb
      · rw [GaussianInt.intCast_im]
        exact (Complex.abs_im_le_norm _).trans hb
    have hexp : (Fintype.card (Fin T × Bool) : ℝ)
        / ((Fintype.card (Fin q × Fin q) : ℝ) - Fintype.card (Fin T × Bool)) = 1 := by
      rw [hcardα, hcardβ, hqT]
      have hne : ((T * 2 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < T * 2 := by omega
        exact_mod_cast this.ne'
      rw [div_eq_one_iff_eq (by
        push_cast at hne ⊢
        intro h
        apply hne
        linarith)]
      push_cast
      ring
    rw [hexp, Real.rpow_one] at hnorm
    have h2 : ‖c‖ ≤ (q * q : ℕ) * Ab := by
      refine hnorm.trans ?_
      rw [hcardβ]
      exact mul_le_mul_of_nonneg_left (max_le hAb1 hA) (by positivity)
    by_cases h : i < q ∧ j < q
    · have h1 : ‖c (⟨i, h.1⟩, ⟨j, h.2⟩)‖ ≤ ‖c‖ := norm_le_pi_norm c _
      rw [Int.norm_eq_abs] at h1
      simp only [hcf, h, and_self, ↓reduceDIte]
      exact h1.trans h2
    · simp only [hcf, h, ↓reduceDIte, Int.cast_zero, abs_zero]
      positivity

end SData

end Azurite.Schneider
