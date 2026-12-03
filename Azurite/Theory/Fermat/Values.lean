/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.System
public import Azurite.Theory.SchneiderBeta.Indep
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

/-!
# Values and independence of the functions of the system

`docs/schneider_beta_plan.md`, F7.5–F7.6.

* `mem_of_mul_eq_one`: the inverse of a matrix with entries in a subfield has entries in it.
* **`LocalInv.isAlgebraic_Fv`**: at a parameter where the `sin²(Z e i)` are algebraic (and the
  `sin²φ_m` are), all the functions of the system have algebraic values.
* **`LocalInv.indep_A`**: if the matrix `1/(x_i − ξ_m)²` is invertible, the functions `A_m` are
  algebraically independent near `e` (their Jacobian is invertible).
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MvPolynomial Azurite.SchneiderBeta
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

theorem mem_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n] (𝔸 : IntermediateField ℚ ℂ)
    {A B : Matrix n n ℂ} (hAB : A * B = 1) (hA : ∀ i j, A i j ∈ 𝔸) : ∀ i j, B i j ∈ 𝔸 := by
  obtain ⟨A', hA'def⟩ : ∃ A' : Matrix n n 𝔸, A' = Matrix.of fun i j => ⟨A i j, hA i j⟩ :=
    ⟨_, rfl⟩
  have hmap : (algebraMap 𝔸 ℂ).mapMatrix A' = A := by
    ext i j
    rw [hA'def]
    rfl
  have hdet : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdet' : IsUnit A'.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hdet
    rw [← hmap, ← RingHom.map_det, h0, map_zero]
  have h1 : A * (algebraMap 𝔸 ℂ).mapMatrix A'⁻¹ = 1 := by
    rw [← hmap, ← map_mul, Matrix.mul_nonsing_inv A' hdet', map_one]
  have h2 : B = (algebraMap 𝔸 ℂ).mapMatrix A'⁻¹ := by
    have h3 := mul_eq_one_comm.mp h1
    calc B = ((algebraMap 𝔸 ℂ).mapMatrix A'⁻¹ * A) * B := by rw [h3, one_mul]
      _ = (algebraMap 𝔸 ℂ).mapMatrix A'⁻¹ := by rw [mul_assoc, hAB, mul_one]
  intro i j
  rw [h2]
  exact (A'⁻¹ i j).2

theorem psi_pow (t : ZMod N) : psi t ^ N = 1 := by
  have h : psi t ^ N = psi (N • t) := (AddChar.map_nsmul_eq_pow _ _ _).symm
  rw [h, nsmul_eq_mul, ZMod.natCast_self, zero_mul, psi_zero]

theorem isAlgebraic_chi (k : Idx N) (g : Grp N) : IsAlgebraic ℚ (chi k g) := by
  refine IsAlgebraic.of_pow (n := N) (Nat.pos_of_ne_zero (NeZero.ne N)) ?_
  rw [chi, psi_pow]
  exact isAlgebraic_one

namespace LocalInv

variable {γ : Idx N → Grp N} {κ : Idx N → ℂ} {Z : (Idx N → ℂ) → Idx N → ℂ}
  {O : Set (Idx N → ℂ)} (L : LocalInv γ κ Z O)

include L

/-- **The values of the system are algebraic.** -/
theorem isAlgebraic_Fv {φ : Idx N → ℂ} (k₀ : Idx N) {e : Idx N → ℂ} (he : e ∈ O)
    (hx : ∀ i, IsAlgebraic ℚ (Complex.sin (Z e i) ^ 2))
    (hξ : ∀ m, IsAlgebraic ℚ (Complex.sin (φ m) ^ 2)) (v : Var N) :
    IsAlgebraic ℚ (Fv γ Z φ k₀ e v e) := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hmem : ∀ {x : ℂ}, x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
  have hs : ∀ i, sg N (Z e i) ∈ algebraicClosure ℚ ℂ := fun i =>
    hmem.mpr (IsAlgebraic.of_pow hN (by rw [sg_pow]; exact hx i))
  have hc : ∀ i, cg N (Z e i) ∈ algebraicClosure ℚ ℂ := fun i =>
    hmem.mpr (IsAlgebraic.of_pow hN (by
      rw [cg_pow, Complex.cos_sq']
      exact hmem.mp (sub_mem (one_mem _) (hmem.mpr (hx i)))))
  have hchi : ∀ k i, chi k (γ i) ∈ algebraicClosure ℚ ℂ := fun k i =>
    hmem.mpr (isAlgebraic_chi k (γ i))
  have ht : ∀ i m, hP (φ m) (Z e i) ∈ algebraicClosure ℚ ℂ := fun i m =>
    inv_mem (sub_mem (hmem.mpr (hx i)) (hmem.mpr (hξ m)))
  rw [← hmem]
  cases v with
  | ninv =>
    show 1 / (N : ℂ) ∈ _
    exact div_mem (one_mem _) (natCast_mem _ N)
  | chiv k i => exact hchi k i
  | s i => exact hs i
  | c i => exact hc i
  | si i => exact inv_mem (hs i)
  | ci i => exact inv_mem (hc i)
  | Y i l =>
    have hAB : Matrix.of (fun k i' => mkv k (γ i') (Z e i'))
        * Matrix.of (fun i' l' => fderiv ℂ (xf Z i') e (Pi.single l' 1)) = 1 := by
      ext k l'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.of_apply]
      rw [L.sum_mkv_mul he (Pi.single l' 1) k, Pi.single_apply]
    exact mem_of_mul_eq_one _ hAB (fun k i' => by
      simp only [Matrix.of_apply, mkv]
      exact mul_mem (mul_mem (mul_mem (mul_mem (hchi k i') (pow_mem (hs i') _))
        (pow_mem (hc i') _)) (pow_mem (inv_mem (hs i')) _)) (pow_mem (inv_mem (hc i')) _)) i l
  | t i m => exact ht i m
  | A m => exact sum_mem fun i _ => ht i m
  | B =>
    show e k₀ - e k₀ ∈ _
    rw [sub_self]
    exact zero_mem _

theorem hasFDerivAt_A {φ : Idx N → ℂ} (hφS : ∀ m, φ m ∈ oS) (k₀ : Idx N) (eb : Idx N → ℂ)
    {e : Idx N → ℂ} (he : e ∈ O) (hφe : ∀ i m, Z e i ≠ φ m) (m : Idx N) :
    HasFDerivAt (Fv γ Z φ k₀ eb (.A m))
      (∑ i, (-(hP (φ m) (Z e i) ^ 2)) • fderiv ℂ (xf Z i) e) e := by
  show HasFDerivAt (fun e => ∑ i, hP (φ m) (Z e i)) _ e
  exact HasFDerivAt.fun_sum fun i _ => L.hasFDerivAt_comp he i (hasDerivAt_hP
    (sin_sq_sub_ne_zero (oS_subset_cS (L.mem e he i)) (hφS m) (hφe i m)))

/-- **The functions `A_m` are algebraically independent.** -/
theorem indep_A {φ : Idx N → ℂ} (hφS : ∀ m, φ m ∈ oS) (hφO : ∀ e ∈ O, ∀ i m, Z e i ≠ φ m)
    (k₀ : Idx N) (eb : Idx N → ℂ) {e : Idx N → ℂ} (he : e ∈ O)
    (hdet : (Matrix.of fun i m : Idx N => hP (φ m) (Z e i) ^ 2).det ≠ 0)
    {Q : MvPolynomial (Idx N) ℂ}
    (hQ : ∀ᶠ e' in 𝓝 e, eval (fun m => Fv γ Z φ k₀ eb (.A m) e') Q = 0) : Q = 0 := by
  classical
  obtain ⟨𝒜, h𝒜def⟩ : ∃ 𝒜 : (Idx N → ℂ) → Idx N → ℂ,
      𝒜 = fun e' m => Fv γ Z φ k₀ eb (.A m) e' := ⟨_, rfl⟩
  have han : ContDiffAt ℂ ω 𝒜 e := by
    rw [h𝒜def]
    exact contDiffAt_pi.mpr fun m => L.contDiffAt_Fv hφS hφO k₀ eb he (.A m)
  have hstrict : HasStrictFDerivAt 𝒜 (fderiv ℂ 𝒜 e) e :=
    han.hasStrictFDerivAt (han.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hcomp : ∀ v m, fderiv ℂ 𝒜 e v m
      = ∑ i, (-(hP (φ m) (Z e i) ^ 2)) * fderiv ℂ (xf Z i) e v := fun v m => by
    have h1 := (hasFDerivAt_pi'.mp hstrict.hasFDerivAt) m
    have h2 : HasFDerivAt (fun e' => 𝒜 e' m)
        (∑ i, (-(hP (φ m) (Z e i) ^ 2)) • fderiv ℂ (xf Z i) e) e := by
      rw [h𝒜def]
      exact L.hasFDerivAt_A hφS k₀ eb he (hφO e he) m
    have h3 := congrArg (fun A : (Idx N → ℂ) →L[ℂ] ℂ => A v) (h1.unique h2)
    simpa [sum_apply] using h3
  have hinj : Function.Injective (fderiv ℂ 𝒜 e) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hu : (fun i => fderiv ℂ (xf Z i) e v) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hdet ?_
      funext m
      have := congrFun hv m
      rw [hcomp] at this
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      simp only [neg_mul, Finset.sum_neg_distrib, Pi.zero_apply, neg_eq_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    funext k
    rw [← L.sum_mkv_mul he v k]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun hu i, Pi.zero_apply, mul_zero]
  obtain ⟨A, hA⟩ : ∃ A : (Idx N → ℂ) ≃L[ℂ] (Idx N → ℂ),
      (A : (Idx N → ℂ) →L[ℂ] (Idx N → ℂ)) = fderiv ℂ 𝒜 e :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℂ 𝒜 e : (Idx N → ℂ) →ₗ[ℂ] (Idx N → ℂ))
      hinj).toContinuousLinearEquiv, by ext x; rfl⟩
  rw [← hA] at hstrict
  have hmap := hstrict.map_nhds_eq_of_equiv
  refine eq_zero_of_eventually_nhds (y := 𝒜 e) ?_
  rw [← hmap, eventually_map]
  rw [h𝒜def]
  exact hQ

end LocalInv

end Azurite.Fermat
