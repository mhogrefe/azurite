/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.OneVar
public import Azurite.Theory.SchneiderBeta.LocalSystem
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# The algebraic differential system of the Fermat curve

`docs/schneider_beta_plan.md`, F7.5.  `LocalInv γ κ Z O`: on the open set `O` of parameters `e`
the points `(γ i, Z e i)` solve Jacobi's inversion problem, `Σ_i U (γ i) (Z e i) = e + κ`.
With `x_i = sin²(Z e i)` (`xf`) the functions

* `u_i = sg`, `v_i = cg`, their inverses,
* `Y_{il} = ∂x_i/∂e_l`,
* `t_{im} = 1/(x_i − ξ_m)`, `A_m = Σ_i t_{im}`, `B = e_{k₀} − const`,

and the constants `1/N`, `χ_k(γ_i)` (`Fv`) satisfy a system of partial differential equations
with polynomial right-hand sides over `ℤ` (`genv`): **`LocalInv.hode`**.

* `LocalInv.sum_mkv_mul`: the derivative of the inversion identity,
  `Σ_i mkv k (γ i) (Z e i)·dx_i(v) = v_k`.
-/

namespace Azurite.Fermat

/-- The unknowns of the differential system. -/
inductive Var (N : ℕ) : Type
  | ninv
  | chiv (k i : Idx N)
  | s (i : Idx N)
  | c (i : Idx N)
  | si (i : Idx N)
  | ci (i : Idx N)
  | Y (i l : Idx N)
  | t (i m : Idx N)
  | A (m : Idx N)
  | B
deriving DecidableEq

set_option synthInstance.maxSize 1000 in
instance instFintypeVar (N : ℕ) [NeZero N] : Fintype (Var N) := derive_fintype% (Var N)

open Complex Set Filter Metric MvPolynomial Azurite.SchneiderBeta
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-- A local solution of Jacobi's inversion problem. -/
structure LocalInv (γ : Idx N → Grp N) (κ : Idx N → ℂ) (Z : (Idx N → ℂ) → Idx N → ℂ)
    (O : Set (Idx N → ℂ)) : Prop where
  isOpen : IsOpen O
  an : ∀ e ∈ O, ContDiffAt ℂ ω Z e
  mem : ∀ e ∈ O, ∀ i, Z e i ∈ oS
  abel : ∀ e ∈ O, patMap (fun k => (γ k, 1)) (Z e) = e + κ

/-- The coordinate `x_i = sin²(Z e i)`. -/
noncomputable def xf (Z : (Idx N → ℂ) → Idx N → ℂ) (i : Idx N) (e : Idx N → ℂ) : ℂ :=
  Complex.sin (Z e i) ^ 2

namespace LocalInv

variable {γ : Idx N → Grp N} {κ : Idx N → ℂ} {Z : (Idx N → ℂ) → Idx N → ℂ}
  {O : Set (Idx N → ℂ)} (L : LocalInv γ κ Z O)

include L

theorem contDiffAt_coord {e : Idx N → ℂ} (he : e ∈ O) (i : Idx N) :
    ContDiffAt ℂ ω (fun e => Z e i) e :=
  contDiffAt_pi.mp (L.an e he) i

theorem contDiffAt_comp {e : Idx N → ℂ} (he : e ∈ O) (i : Idx N) {G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G (Z e i)) : ContDiffAt ℂ ω (fun e => G (Z e i)) e :=
  hG.contDiffAt.comp e (L.contDiffAt_coord he i)

theorem contDiffAt_xf {e : Idx N → ℂ} (he : e ∈ O) (i : Idx N) : ContDiffAt ℂ ω (xf Z i) e :=
  L.contDiffAt_comp he i (G := fun z => Complex.sin z ^ 2) (by fun_prop)

theorem hasFDerivAt_coord {e : Idx N → ℂ} (he : e ∈ O) (i : Idx N) :
    HasFDerivAt (fun e => Z e i) (fderiv ℂ (fun e => Z e i) e) e :=
  (differentiableAt_of (L.contDiffAt_coord he i)).hasFDerivAt

theorem fderiv_xf {e : Idx N → ℂ} (he : e ∈ O) (i : Idx N) :
    fderiv ℂ (xf Z i) e = dx (Z e i) • fderiv ℂ (fun e => Z e i) e := by
  have hx : HasFDerivAt ((fun z => Complex.sin z ^ 2) ∘ fun e => Z e i)
      (dx (Z e i) • fderiv ℂ (fun e => Z e i) e) e :=
    (hasDerivAt_sin_sq (Z e i)).comp_hasFDerivAt e (L.hasFDerivAt_coord he i)
  exact (show HasFDerivAt (xf Z i) _ e from hx).fderiv

/-- The chain rule in terms of `dx_i`. -/
theorem hasFDerivAt_comp {e : Idx N → ℂ} (he : e ∈ O) (i : Idx N) {G : ℂ → ℂ} {c : ℂ}
    (hG : HasDerivAt G (c * dx (Z e i)) (Z e i)) :
    HasFDerivAt (fun e => G (Z e i)) (c • fderiv ℂ (xf Z i) e) e := by
  rw [L.fderiv_xf he, smul_smul]
  exact hG.comp_hasFDerivAt e (L.hasFDerivAt_coord he i)

/-- **The derivative of the inversion identity.** -/
theorem sum_mkv_mul {e : Idx N → ℂ} (he : e ∈ O) (v : Idx N → ℂ) (k : Idx N) :
    ∑ i, mkv k (γ i) (Z e i) * fderiv ℂ (xf Z i) e v = v k := by
  have hZ : HasFDerivAt Z (fderiv ℂ Z e) e := ((L.an e he).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun e => patMap (fun k => (γ k, 1)) (Z e))
      ((patD (fun k => (γ k, 1)) (Z e)).comp (fderiv ℂ Z e)) e :=
    (hasFDerivAt_patMap _ (L.mem e he)).comp e hZ
  have h2 : HasFDerivAt (fun e : Idx N → ℂ => e + κ)
      (ContinuousLinearMap.id ℂ (Idx N → ℂ)) e := (hasFDerivAt_id e).add_const κ
  have heq : (fun e => patMap (fun k => (γ k, 1)) (Z e)) =ᶠ[𝓝 e] fun e => e + κ := by
    filter_upwards [L.isOpen.mem_nhds he] with e' he'
    exact L.abel e' he'
  have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
  have h4 : patD (fun k => (γ k, 1)) (Z e) (fderiv ℂ Z e v) k = v k := by
    have := congrArg (fun A : (Idx N → ℂ) →L[ℂ] (Idx N → ℂ) => A v k) h3
    simpa using this
  have h5 : ∀ i, fderiv ℂ Z e v i = fderiv ℂ (fun e => Z e i) e v := fun i => by
    rw [((hasFDerivAt_pi'.mp hZ) i).fderiv]
    rfl
  rw [← h4]
  simp only [patD, sum_apply, Finset.sum_apply, smul_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Nat.cast_one, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.fderiv_xf he, smul_apply, smul_eq_mul, dU_eq _ _ (L.mem e he i), h5]
  ring

end LocalInv

/-! ### The unknowns and the system -/

/-- The functions. -/
noncomputable def Fv (γ : Idx N → Grp N) (Z : (Idx N → ℂ) → Idx N → ℂ) (φ : Idx N → ℂ)
    (k₀ : Idx N) (eb : Idx N → ℂ) : Var N → (Idx N → ℂ) → ℂ
  | .ninv, _ => 1 / (N : ℂ)
  | .chiv k i, _ => chi k (γ i)
  | .s i, e => sg N (Z e i)
  | .c i, e => cg N (Z e i)
  | .si i, e => (sg N (Z e i))⁻¹
  | .ci i, e => (cg N (Z e i))⁻¹
  | .Y i l, e => fderiv ℂ (xf Z i) e (Pi.single l 1)
  | .t i m, e => hP (φ m) (Z e i)
  | .A m, e => ∑ i, hP (φ m) (Z e i)
  | .B, e => e k₀ - eb k₀

/-- The polynomial for `mkv`. -/
noncomputable def Mxp (k i : Idx N) : MvPolynomial (Var N) ℤ :=
  X (.chiv k i) * X (.s i) ^ k.1.1.val * X (.c i) ^ k.1.2.val * X (.si i) ^ N * X (.ci i) ^ N

/-- The polynomial for `qv`. -/
noncomputable def qp (k i : Idx N) : MvPolynomial (Var N) ℤ :=
  X .ninv * (MvPolynomial.C ((k.1.1.val : ℤ) - (N : ℤ)) * X (.si i) ^ N
    + MvPolynomial.C ((N : ℤ) - (k.1.2.val : ℤ)) * X (.ci i) ^ N)

/-- The right-hand sides of the system, in the direction `l`. -/
noncomputable def genv (k₀ l : Idx N) : Var N → MvPolynomial (Var N) ℤ
  | .ninv => 0
  | .chiv _ _ => 0
  | .s i => X .ninv * X (.s i) * X (.si i) ^ N * X (.Y i l)
  | .c i => -(X .ninv * X (.c i) * X (.ci i) ^ N * X (.Y i l))
  | .si i => -(X .ninv * X (.si i) ^ (N + 1) * X (.Y i l))
  | .ci i => X .ninv * X (.ci i) ^ (N + 1) * X (.Y i l)
  | .Y i m => -∑ k, ∑ i', X (.Y i k) * (Mxp k i' * qp k i' * X (.Y i' l)) * X (.Y i' m)
  | .t i m => -(X (.t i m) ^ 2 * X (.Y i l))
  | .A m => -∑ i, X (.t i m) ^ 2 * X (.Y i l)
  | .B => if l = k₀ then 1 else 0

section

variable (γ : Idx N → Grp N) (Z : (Idx N → ℂ) → Idx N → ℂ) (φ : Idx N → ℂ) (k₀ : Idx N)
  (eb e : Idx N → ℂ)

theorem eval_Mxp (k i : Idx N) :
    eval₂ (Int.castRingHom ℂ) (fun v => Fv γ Z φ k₀ eb v e) (Mxp k i) = mkv k (γ i) (Z e i) := by
  simp [Mxp, Fv, mkv]

theorem eval_qp (k i : Idx N) :
    eval₂ (Int.castRingHom ℂ) (fun v => Fv γ Z φ k₀ eb v e) (qp k i) = qv k (Z e i) := by
  simp only [qp, eval₂_mul, eval₂_add, eval₂_X, eval₂_pow, eval₂_C, Fv, qv]
  simp only [eq_intCast]
  push_cast
  ring

end

namespace LocalInv

variable {γ : Idx N → Grp N} {κ : Idx N → ℂ} {Z : (Idx N → ℂ) → Idx N → ℂ}
  {O : Set (Idx N → ℂ)} (L : LocalInv γ κ Z O)

include L

theorem contDiffAt_Fv {φ : Idx N → ℂ} (hφS : ∀ m, φ m ∈ oS)
    (hφO : ∀ e ∈ O, ∀ i m, Z e i ≠ φ m) (k₀ : Idx N) (eb : Idx N → ℂ) {e : Idx N → ℂ}
    (he : e ∈ O) (v : Var N) : ContDiffAt ℂ ω (Fv γ Z φ k₀ eb v) e := by
  have hsg : ∀ i, AnalyticAt ℂ (sg N) (Z e i) := fun i =>
    DifferentiableOn.analyticAt
      (fun z hz => (hasDerivAt_sg hz).differentiableAt.differentiableWithinAt)
      (isOpen_oS.mem_nhds (L.mem e he i))
  have hcg : ∀ i, AnalyticAt ℂ (cg N) (Z e i) := fun i =>
    DifferentiableOn.analyticAt
      (fun z hz => (hasDerivAt_cg hz).differentiableAt.differentiableWithinAt)
      (isOpen_oS.mem_nhds (L.mem e he i))
  have hhP : ∀ i m, AnalyticAt ℂ (hP (φ m)) (Z e i) := fun i m => by
    have hopen : IsOpen (oS \ {φ m}) := isOpen_oS.sdiff isClosed_singleton
    exact DifferentiableOn.analyticAt (s := oS \ {φ m})
      (fun z hz => (differentiableAt_hP (hφS m) (oS_subset_cS hz.1)
        (fun h => hz.2 (by simp [h]))).differentiableWithinAt)
      (hopen.mem_nhds ⟨L.mem e he i, fun h => hφO e he i m (by simpa using h)⟩)
  cases v with
  | ninv => exact contDiffAt_const
  | chiv k i => exact contDiffAt_const
  | s i => exact L.contDiffAt_comp he i (hsg i)
  | c i => exact L.contDiffAt_comp he i (hcg i)
  | si i => exact (L.contDiffAt_comp he i (hsg i)).inv (sg_ne_zero (L.mem e he i))
  | ci i => exact (L.contDiffAt_comp he i (hcg i)).inv (cg_ne_zero (L.mem e he i))
  | Y i l => exact contDiffAt_dd (L.contDiffAt_xf he i) _
  | t i m => exact L.contDiffAt_comp he i (hhP i m)
  | A m => exact ContDiffAt.sum fun i _ => L.contDiffAt_comp he i (hhP i m)
  | B => exact (contDiffAt_pi.mp contDiffAt_id k₀).sub contDiffAt_const

/-- **The differential system.** -/
theorem hode {φ : Idx N → ℂ} (hφS : ∀ m, φ m ∈ oS) (hφO : ∀ e ∈ O, ∀ i m, Z e i ≠ φ m)
    (k₀ : Idx N) (eb : Idx N → ℂ) {e : Idx N → ℂ} (he : e ∈ O) (l : Idx N) (v : Var N) :
    dd (Pi.single l 1) (Fv γ Z φ k₀ eb v) e
      = eval₂ (Int.castRingHom ℂ) (fun v => Fv γ Z φ k₀ eb v e) (genv k₀ l v) := by
  classical
  have hmem := L.mem e he
  have hs : ∀ i, HasFDerivAt (fun e => sg N (Z e i))
      ((sg N (Z e i) * (1 / (N : ℂ) * (sg N (Z e i))⁻¹ ^ N)) • fderiv ℂ (xf Z i) e) e :=
    fun i => L.hasFDerivAt_comp he i ((hasDerivAt_sg (hmem i)).congr_deriv (by ring))
  have hc : ∀ i, HasFDerivAt (fun e => cg N (Z e i))
      ((-(cg N (Z e i) * (1 / (N : ℂ) * (cg N (Z e i))⁻¹ ^ N))) • fderiv ℂ (xf Z i) e) e :=
    fun i => L.hasFDerivAt_comp he i ((hasDerivAt_cg (hmem i)).congr_deriv (by ring))
  have hsi : ∀ i, HasFDerivAt (fun e => (sg N (Z e i))⁻¹)
      ((-((sg N (Z e i))⁻¹ * (1 / (N : ℂ) * (sg N (Z e i))⁻¹ ^ N))) • fderiv ℂ (xf Z i) e) e :=
    fun i => L.hasFDerivAt_comp he i (G := fun y => (sg N y)⁻¹)
      ((hasDerivAt_inv_log (hasDerivAt_sg (hmem i)) (sg_ne_zero (hmem i))).congr_deriv (by ring))
  have hci : ∀ i, HasFDerivAt (fun e => (cg N (Z e i))⁻¹)
      (((cg N (Z e i))⁻¹ * (1 / (N : ℂ) * (cg N (Z e i))⁻¹ ^ N)) • fderiv ℂ (xf Z i) e) e :=
    fun i => L.hasFDerivAt_comp he i (G := fun y => (cg N y)⁻¹)
      ((hasDerivAt_inv_log (hasDerivAt_cg (hmem i)) (cg_ne_zero (hmem i))).congr_deriv (by ring))
  have ht : ∀ i m, HasFDerivAt (fun e => hP (φ m) (Z e i))
      ((-(hP (φ m) (Z e i) ^ 2)) • fderiv ℂ (xf Z i) e) e := fun i m =>
    L.hasFDerivAt_comp he i (hasDerivAt_hP
      (sin_sq_sub_ne_zero (oS_subset_cS (hmem i)) (hφS m) (hφO e he i m)))
  cases v with
  | ninv =>
    show fderiv ℂ (fun _ : Idx N → ℂ => 1 / (N : ℂ)) e (Pi.single l 1) = _
    simp [genv]
  | chiv k i =>
    show fderiv ℂ (fun _ : Idx N → ℂ => chi k (γ i)) e (Pi.single l 1) = _
    simp [genv]
  | s i =>
    show fderiv ℂ (fun e => sg N (Z e i)) e (Pi.single l 1) = _
    rw [(hs i).fderiv]
    simp only [genv, eval₂_mul, eval₂_X, eval₂_pow, Fv, smul_apply, smul_eq_mul]
    ring
  | c i =>
    show fderiv ℂ (fun e => cg N (Z e i)) e (Pi.single l 1) = _
    rw [(hc i).fderiv]
    simp only [genv, eval₂_neg, eval₂_mul, eval₂_X, eval₂_pow, Fv, smul_apply, smul_eq_mul]
    ring
  | si i =>
    show fderiv ℂ (fun e => (sg N (Z e i))⁻¹) e (Pi.single l 1) = _
    rw [(hsi i).fderiv]
    simp only [genv, eval₂_neg, eval₂_mul, eval₂_X, eval₂_pow, Fv, smul_apply, smul_eq_mul]
    ring
  | ci i =>
    show fderiv ℂ (fun e => (cg N (Z e i))⁻¹) e (Pi.single l 1) = _
    rw [(hci i).fderiv]
    simp only [genv, eval₂_mul, eval₂_X, eval₂_pow, Fv, smul_apply, smul_eq_mul]
    ring
  | Y i m =>
    obtain ⟨Mx, hMxdef⟩ : ∃ Mx : Idx N → Idx N → ℂ,
        Mx = fun k i' => mkv k (γ i') (Z e i') := ⟨_, rfl⟩
    obtain ⟨Yv, hYvdef⟩ : ∃ Yv : Idx N → Idx N → ℂ,
        Yv = fun i' l' => fderiv ℂ (xf Z i') e (Pi.single l' 1) := ⟨_, rfl⟩
    obtain ⟨dY, hdYdef⟩ : ∃ dY : Idx N → ℂ, dY = fun i' =>
        fderiv ℂ (fun e => fderiv ℂ (xf Z i') e (Pi.single m 1)) e (Pi.single l 1) := ⟨_, rfl⟩
    have hMx : ∀ k i', HasFDerivAt (fun e => mkv k (γ i') (Z e i'))
        ((mkv k (γ i') (Z e i') * qv k (Z e i')) • fderiv ℂ (xf Z i') e) e := fun k i' =>
      L.hasFDerivAt_comp he i' ((hasDerivAt_mkv k (γ i') (hmem i')).congr_deriv (by ring))
    have hYd : ∀ i', HasFDerivAt (fun e => fderiv ℂ (xf Z i') e (Pi.single m 1))
        (fderiv ℂ (fun e => fderiv ℂ (xf Z i') e (Pi.single m 1)) e) e := fun i' =>
      (differentiableAt_of (contDiffAt_dd (L.contDiffAt_xf he i') (Pi.single m 1))).hasFDerivAt
    have hE : ∀ k, ∑ i', (Mx k i' * dY i' + Yv i' m * (Mx k i' * qv k (Z e i') * Yv i' l))
        = 0 := by
      intro k
      have h1 : HasFDerivAt
          (fun e => ∑ i', mkv k (γ i') (Z e i') * fderiv ℂ (xf Z i') e (Pi.single m 1))
          (∑ i', (mkv k (γ i') (Z e i')
              • fderiv ℂ (fun e => fderiv ℂ (xf Z i') e (Pi.single m 1)) e
            + fderiv ℂ (xf Z i') e (Pi.single m 1)
              • ((mkv k (γ i') (Z e i') * qv k (Z e i')) • fderiv ℂ (xf Z i') e))) e :=
        HasFDerivAt.fun_sum fun i' _ => (hMx k i').mul (hYd i')
      have h2 : (fun e => ∑ i', mkv k (γ i') (Z e i') * fderiv ℂ (xf Z i') e (Pi.single m 1))
          =ᶠ[𝓝 e] fun _ => (Pi.single m 1 : Idx N → ℂ) k := by
        filter_upwards [L.isOpen.mem_nhds he] with e' he'
        exact L.sum_mkv_mul he' _ k
      have h3 := h1.unique ((hasFDerivAt_const _ e).congr_of_eventuallyEq h2)
      have h4 := congrArg (fun A : (Idx N → ℂ) →L[ℂ] ℂ => A (Pi.single l 1)) h3
      simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply] at h4
      rw [hMxdef, hYvdef, hdYdef]
      exact h4
    have hinv : ∀ i i', ∑ k, Yv i k * Mx k i' = if i = i' then 1 else 0 := by
      have hAB : Matrix.of Mx * Matrix.of Yv = 1 := by
        ext k l'
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [Matrix.of_apply]
        rw [hMxdef, hYvdef]
        have := L.sum_mkv_mul he (Pi.single l' 1) k
        rw [this, Pi.single_apply]
      have hBA := mul_eq_one_comm.mp hAB
      intro i i'
      have := congrFun (congrFun hBA i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    have hEk : ∀ k, ∑ i', Mx k i' * dY i'
        = -∑ i', Yv i' m * (Mx k i' * qv k (Z e i') * Yv i' l) := fun k => by
      have := hE k
      rw [Finset.sum_add_distrib] at this
      exact eq_neg_of_add_eq_zero_left this
    have hsolve : dY i
        = -∑ k, ∑ i', Yv i k * (Mx k i' * qv k (Z e i') * Yv i' l) * Yv i' m := by
      calc dY i = ∑ i', (if i = i' then 1 else 0) * dY i' := by simp
        _ = ∑ i', (∑ k, Yv i k * Mx k i') * dY i' := by simp_rw [hinv]
        _ = ∑ k, Yv i k * ∑ i', Mx k i' * dY i' := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => by ring
        _ = _ := by
            simp_rw [hEk, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => by ring
    show fderiv ℂ (fun e => fderiv ℂ (xf Z i) e (Pi.single m 1)) e (Pi.single l 1) = _
    have hd : dY i = fderiv ℂ (fun e => fderiv ℂ (xf Z i) e (Pi.single m 1)) e
        (Pi.single l 1) := by rw [hdYdef]
    rw [← hd, hsolve]
    simp only [genv, eval₂_neg, eval₂_sum, eval₂_mul, eval₂_X, eval_Mxp, eval_qp]
    rw [hMxdef, hYvdef]
    rfl
  | t i m =>
    show fderiv ℂ (fun e => hP (φ m) (Z e i)) e (Pi.single l 1) = _
    rw [(ht i m).fderiv]
    simp only [genv, eval₂_neg, eval₂_mul, eval₂_X, eval₂_pow, Fv, smul_apply, smul_eq_mul]
    ring
  | A m =>
    show fderiv ℂ (fun e => ∑ i, hP (φ m) (Z e i)) e (Pi.single l 1) = _
    have h : HasFDerivAt (fun e => ∑ i, hP (φ m) (Z e i))
        (∑ i, (-(hP (φ m) (Z e i) ^ 2)) • fderiv ℂ (xf Z i) e) e :=
      HasFDerivAt.fun_sum fun i _ => ht i m
    rw [h.fderiv]
    simp only [genv, eval₂_neg, eval₂_sum, eval₂_mul, eval₂_X, eval₂_pow, Fv, sum_apply,
      smul_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  | B =>
    show fderiv ℂ (fun e : Idx N → ℂ => e k₀ - eb k₀) e (Pi.single l 1) = _
    have h : HasFDerivAt (fun e : Idx N → ℂ => e k₀ - eb k₀)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k₀) e :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k₀).hasFDerivAt.sub_const _
    rw [h.fderiv]
    simp only [genv, ContinuousLinearMap.proj_apply]
    by_cases hl : l = k₀
    · subst hl
      simp
    · simp [hl, Ne.symm hl]

end LocalInv

end Azurite.Fermat
