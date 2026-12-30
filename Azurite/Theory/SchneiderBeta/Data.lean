/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Arithmetic
public import Azurite.Theory.SchneiderBeta.Extrapolation
public import Azurite.Theory.SchneiderBeta.LocalSystem

@[expose] public section

/-!
# The data of the transcendence core

`docs/schneider_beta_plan.md`, part T.  `SatzData K p N` packages what Schneider's Satz II needs
of the abelian functions, in the coordinates `U ∈ ℂ^p` of the integrals of the first kind:

* near `0`, functions `f_1, …, f_N` with values in the integers of the number field `K` at `0`,
  satisfying a system `∂f_i/∂U_k = gen k i (f)` with polynomials over the integers of `K`;
* `p + 1` meromorphic functions `Φ_j = Ψ_j/Θ` (`Ψ_j`, `Θ` entire of finite order, `Θ ≠ 0` at the
  grid points), equal near `0` to `f_{idx j}`, and quasi-periodic for `p` independent vectors
  `ϖ_l`: `Φ_j(z + ϖ_l) = Φ_j(z) + η_{l j}` with `η_{l j}` integers of `K`;
* no polynomial relation between the `Φ_j`.

`SatzData.contradiction` (`Core.lean`) says that no such data exist.  Here:

* `shift_grid`: `Φ_j(z + Σ g_l ϖ_l) = Φ_j(z) + β g j` near `0`;
* `PC c = Σ_ν c_ν X^ν`, `L c = PC c (Φ)`, `α c g u`: the algebraic integer that is the
  derivative of `L c` along the word `u` at the grid point `g` (**`ddw_L`**);
* `F n c = L c · Θ^((p+1)n)`, entire (`contDiffAt_F`, `F_eq`, `norm_F_le`).
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter MvPolynomial NumberField

/-- The standard basis of `ℂ^p`. -/
def stdB {p : ℕ} (k : Fin p) : Fin p → ℂ := Pi.single k 1

theorem eq_sum_stdB {p : ℕ} (v : Fin p → ℂ) : v = ∑ k, v k • stdB k := by
  funext j
  simp [stdB, Finset.sum_apply, Pi.single_apply]

/-- The embedding of the integers of `K` given by an embedding of `K`. -/
abbrev intEmb {K : Type} [Field K] [NumberField K] (τ : K →+* ℂ) : 𝓞 K →+* ℂ :=
  τ.comp (algebraMap (𝓞 K) K)

/-! ### Generalities -/

theorem sum_update_succ {p : ℕ} {M : Type*} [AddCommMonoid M] (h : Fin p → M) (g : Fin p → ℕ)
    (l : Fin p) :
    ∑ l', (Function.update g l (g l + 1)) l' • h l' = ∑ l', g l' • h l' + h l := by
  have h1 : ∑ l' ∈ Finset.univ.erase l, (Function.update g l (g l + 1)) l' • h l'
      = ∑ l' ∈ Finset.univ.erase l, g l' • h l' :=
    Finset.sum_congr rfl fun l' hl' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), h1, Function.update_self, add_smul,
    one_smul, ← Finset.add_sum_erase Finset.univ (fun l' => g l' • h l') (Finset.mem_univ l)]
  abel

theorem gridPt_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℕ}
    (per : Fin p → E) (g : Fin p → ℕ) (l : Fin p) :
    gridPt per (Function.update g l (g l + 1)) = gridPt per g + per l := by
  have h2 := gridPt_update per g l (g l)
  rw [Function.update_eq_self] at h2
  rw [gridPt_update per g l (g l + 1), h2]
  push_cast
  rw [add_smul, one_smul, add_assoc]

theorem grid_induction {p : ℕ} {P : (Fin p → ℕ) → Prop} (h0 : P 0)
    (hs : ∀ g l, P g → P (Function.update g l (g l + 1))) : ∀ g, P g := by
  have key : ∀ n : ℕ, ∀ g : Fin p → ℕ, ∑ l, g l = n → P g := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have : g = 0 := by
        funext l
        exact (Finset.sum_eq_zero_iff.mp hg) l (Finset.mem_univ l)
      rw [this]
      exact h0
    | succ n ih =>
      intro g hg
      have hex : ∃ l, g l ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [Finset.sum_eq_zero fun l _ => hcon l] at hg
        omega
      obtain ⟨l, hl⟩ := hex
      set g₀ := Function.update g l (g l - 1) with hg₀
      have hsum : ∑ l', g₀ l' = n := by
        have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ l)
        have h2 := Finset.add_sum_erase Finset.univ g₀ (Finset.mem_univ l)
        have h3 : ∑ l' ∈ Finset.univ.erase l, g₀ l' = ∑ l' ∈ Finset.univ.erase l, g l' :=
          Finset.sum_congr rfl fun l' hl' => by
            rw [hg₀, Function.update_of_ne (Finset.ne_of_mem_erase hl')]
        rw [hg₀, Function.update_self] at h2
        rw [← hg₀] at h2
        omega
      have := hs g₀ l (ih g₀ hsum)
      have hback : Function.update g₀ l (g₀ l + 1) = g := by
        rw [hg₀, Function.update_self, Function.update_idem,
          show g l - 1 + 1 = g l by omega, Function.update_eq_self]
      rwa [hback] at this
  exact fun g => key _ g rfl

theorem eval₂_aeval' {σ τ R : Type*} [CommRing R] (φ : R →+* ℂ) (x : σ → ℂ)
    (y : τ → MvPolynomial σ R) (P : MvPolynomial τ R) :
    eval₂ φ x (aeval y P) = eval₂ φ (fun j => eval₂ φ x (y j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval₂_C, eval₂_C]
  | add P Q hP hQ => rw [map_add, eval₂_add, eval₂_add, hP, hQ]
  | mul_X P j hP => rw [map_mul, aeval_X, eval₂_mul, eval₂_mul, eval₂_X, hP]

theorem eval₂_map_eval {σ R : Type*} [CommRing R] (φ : R →+* ℂ) (a : σ → R)
    (P : MvPolynomial σ R) : eval₂ φ (fun i => φ (a i)) P = φ (eval a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval₂_C, eval_C]
  | add P Q hP hQ => rw [eval₂_add, map_add, map_add, hP, hQ]
  | mul_X P j hP => rw [eval₂_mul, eval₂_X, map_mul, map_mul, eval_X, hP]

/-! ### The data -/

/-- The data of the transcendence core (see the file header). -/
structure SatzData (K : Type) [Field K] [NumberField K] (p N : ℕ) where
  /-- The embedding of `K`. -/
  φ₀ : K →+* ℂ
  /-- The differential system. -/
  gen : Fin p → Fin N → MvPolynomial (Fin N) (𝓞 K)
  /-- The local solutions. -/
  f : Fin N → (Fin p → ℂ) → ℂ
  /-- Their values at `0`. -/
  a : Fin N → 𝓞 K
  /-- The solutions that extend to the `p + 1` global functions. -/
  idx : Fin (p + 1) → Fin N
  /-- The common denominator. -/
  Θ : (Fin p → ℂ) → ℂ
  /-- The numerators. -/
  Ψ : Fin (p + 1) → (Fin p → ℂ) → ℂ
  /-- The periods. -/
  per : Fin p → Fin p → ℂ
  /-- The coordinates of the standard basis in the periods. -/
  cf : Fin p → Fin p → ℂ
  /-- The quasi-periods. -/
  η : Fin p → Fin (p + 1) → 𝓞 K
  /-- The growth constant. -/
  cg : ℕ
  /-- The growth exponent. -/
  ϱ : ℕ
  hf : ∀ i, ContDiffAt ℂ ω (f i) 0
  hode : ∀ k i, dd (stdB k) (f i) =ᶠ[𝓝 0] ev (intEmb φ₀) f (gen k i)
  ha : ∀ i, f i 0 = intEmb φ₀ (a i)
  hΘ : ∀ z, ContDiffAt ℂ ω Θ z
  hΨ : ∀ j z, ContDiffAt ℂ ω (Ψ j) z
  hΘ0 : ∀ g : Fin p → ℕ, Θ (gridPt per g) ≠ 0
  hgerm : ∀ j, (fun z => Ψ j z / Θ z) =ᶠ[𝓝 0] f (idx j)
  hper : ∀ (l : Fin p) (j : Fin (p + 1)) (g : Fin p → ℕ), ∀ᶠ z in 𝓝 (gridPt per g),
    Ψ j (z + per l) / Θ (z + per l) = Ψ j z / Θ z + intEmb φ₀ (η l j)
  hcf : ∀ k, stdB k = ∑ l, cf k l • per l
  hgrowΘ : ∀ z, ‖Θ z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ ϱ))
  hgrowΨ : ∀ j z, ‖Ψ j z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ ϱ))
  hindep : ∀ Q : MvPolynomial (Fin (p + 1)) (𝓞 K), Q ≠ 0 →
    ¬ ∀ᶠ z in 𝓝 0, eval₂ (intEmb φ₀) (fun j => Ψ j z / Θ z) Q = 0

namespace SatzData

variable {K : Type} [Field K] [NumberField K] {p N : ℕ} (D : SatzData K p N)

/-- The embedding of the integers. -/
noncomputable abbrev φ : 𝓞 K →+* ℂ := intEmb D.φ₀

/-- The global functions. -/
noncomputable def Φ (j : Fin (p + 1)) (z : Fin p → ℂ) : ℂ := D.Ψ j z / D.Θ z

/-- The shift of `Φ_j` at the grid point `g`. -/
noncomputable def β (g : Fin p → ℕ) (j : Fin (p + 1)) : 𝓞 K := ∑ l, g l • D.η l j

theorem β_succ (g : Fin p → ℕ) (l : Fin p) (j : Fin (p + 1)) :
    D.β (Function.update g l (g l + 1)) j = D.β g j + D.η l j :=
  sum_update_succ (fun l => D.η l j) g l

/-- **The quasi-periodicity at the grid points.** -/
theorem shift_grid (j : Fin (p + 1)) : ∀ g : Fin p → ℕ, ∀ᶠ z in 𝓝 (0 : Fin p → ℂ),
    D.Φ j (z + gridPt D.per g) = D.Φ j z + D.φ (D.β g j) := by
  refine grid_induction ?_ ?_
  · refine Eventually.of_forall fun z => ?_
    simp [gridPt, β]
  · intro g l ih
    have h1 := D.hper l j g
    have hc : Tendsto (fun z : Fin p → ℂ => z + gridPt D.per g) (𝓝 0)
        (𝓝 (gridPt D.per g)) := by
      have hcont : Continuous fun z : Fin p → ℂ => z + gridPt D.per g := by fun_prop
      exact hcont.tendsto' 0 _ (zero_add _)
    filter_upwards [ih, hc.eventually h1] with z hz1 hz2
    rw [gridPt_succ, D.β_succ, ← add_assoc]
    show D.Ψ j _ / D.Θ _ = _
    rw [hz2, map_add, ← add_assoc]
    congr 1

/-! ### The polynomials -/

/-- The exponent vector of a multi-index. -/
noncomputable def expo {n : ℕ} (ν : Fin (p + 1) → Fin (n + 1)) : Fin (p + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

omit [NumberField K] in
theorem expo_apply {n : ℕ} (ν : Fin (p + 1) → Fin (n + 1)) (j : Fin (p + 1)) :
    expo ν j = (ν j : ℕ) := rfl

theorem expo_injective {n : ℕ} :
    Function.Injective (expo : (Fin (p + 1) → Fin (n + 1)) → Fin (p + 1) →₀ ℕ) := by
  intro ν ν' h
  funext j
  exact Fin.ext (DFunLike.congr_fun h j)

theorem sum_expo_le {n : ℕ} (ν : Fin (p + 1) → Fin (n + 1)) :
    ∑ j, (ν j : ℕ) ≤ (p + 1) * n := by
  calc ∑ j, (ν j : ℕ) ≤ ∑ _j : Fin (p + 1), n :=
        Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (ν j).isLt
    _ = (p + 1) * n := by simp

/-- The polynomial with coefficients `c`. -/
noncomputable def PC {n : ℕ} (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) :
    MvPolynomial (Fin (p + 1)) (𝓞 K) := ∑ ν, monomial (expo ν) (c ν)

omit [NumberField K] in
theorem PC_ne_zero {n : ℕ} {c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K} (hc : c ≠ 0) :
    PC c ≠ 0 := by
  classical
  obtain ⟨ν₀, hν₀⟩ := Function.ne_iff.mp hc
  intro h
  have h1 := congrArg (fun q : MvPolynomial (Fin (p + 1)) (𝓞 K) => q.coeff (expo ν₀)) h
  simp [PC, coeff_monomial, expo_injective.eq_iff] at h1
  exact hν₀ h1

/-- The substitution `X_j ↦ X_{idx j} + β g j`. -/
noncomputable def shift (g : Fin p → ℕ) :
    MvPolynomial (Fin (p + 1)) (𝓞 K) →ₐ[𝓞 K] MvPolynomial (Fin N) (𝓞 K) :=
  aeval fun j => X (D.idx j) + C (D.β g j)

/-- The auxiliary function `PC c (Φ)`. -/
noncomputable def L {n : ℕ} (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) (z : Fin p → ℂ) : ℂ :=
  eval₂ D.φ (fun j => D.Φ j z) (PC c)

/-- The algebraic integer `∂_u L(Σ g_l ϖ_l)`. -/
noncomputable def α {n : ℕ} (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) (g : Fin p → ℕ)
    (u : List (Fin p)) : 𝓞 K :=
  eval D.a (Dw D.gen u (D.shift g (PC c)))

theorem L_eq {n : ℕ} (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) (z : Fin p → ℂ) :
    D.L c z = ∑ ν, D.φ (c ν) * ∏ j, D.Φ j z ^ (ν j : ℕ) := by
  rw [L, PC, ← coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

/-- **The derivatives of the auxiliary function at the grid points.** -/
theorem ddw_L {n : ℕ} (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) (g : Fin p → ℕ)
    (u : List (Fin p)) :
    ContDiffAt ℂ ω (D.L c) (gridPt D.per g) ∧
      ddw (u.map stdB) (D.L c) (gridPt D.per g) = D.φ (D.α c g u) := by
  set t := gridPt D.per g with ht
  have hLg : (fun z => D.L c (z + t)) =ᶠ[𝓝 0] ev D.φ D.f (D.shift g (PC c)) := by
    filter_upwards [eventually_all.mpr fun j => D.shift_grid j g,
      eventually_all.mpr fun j => D.hgerm j] with z h1 h2
    show eval₂ D.φ (fun j => D.Φ j (z + t)) (PC c)
      = eval₂ D.φ (fun i => D.f i z) (aeval (fun j => X (D.idx j) + C (D.β g j)) (PC c))
    rw [eval₂_aeval']
    congr 1
    funext j
    rw [h1 j, eval₂_add, eval₂_X, eval₂_C, ← h2 j]
    rfl
  have hA : ContDiffAt ℂ ω (fun z => D.L c (z + t)) 0 :=
    (contDiffAt_ev D.hf _).congr_of_eventuallyEq hLg
  refine ⟨?_, ?_⟩
  · have hsub : ContDiffAt ℂ ω (fun z : Fin p → ℂ => z - t) t :=
      contDiffAt_id.sub contDiffAt_const
    have h0 : ContDiffAt ℂ ω (fun z => D.L c (z + t)) (t - t) := by simpa using hA
    have := ContDiffAt.comp (g := fun z => D.L c (z + t)) (f := fun z : Fin p → ℂ => z - t)
      t h0 hsub
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
  · have h1 : ddw (u.map stdB) (D.L c) t
        = ddw (u.map stdB) (fun z => D.L c (z + t)) 0 := by
      rw [ddw_comp_add_right]
      simp only [zero_add]
    rw [h1, ddw_congr_at _ hLg, (ddw_ev D.hf D.hode u _).eq_of_nhds, α, ← eval₂_map_eval]
    unfold ev
    congr 1
    funext i
    exact D.ha i

/-! ### The entire function -/

/-- `L c · Θ^((p+1)n)`, written without denominators. -/
noncomputable def F (n : ℕ) (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) (z : Fin p → ℂ) : ℂ :=
  ∑ ν : Fin (p + 1) → Fin (n + 1), D.φ (c ν)
    * ((∏ j, D.Ψ j z ^ (ν j : ℕ)) * D.Θ z ^ ((p + 1) * n - ∑ j, (ν j : ℕ)))

theorem contDiffAt_F (n : ℕ) (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) (z : Fin p → ℂ) :
    ContDiffAt ℂ ω (D.F n c) z := by
  unfold F
  exact ContDiffAt.sum fun ν _ => contDiffAt_const.mul
    ((contDiffAt_prod fun j _ => (D.hΨ j z).pow _).mul ((D.hΘ z).pow _))

theorem F_eq (n : ℕ) (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) {z : Fin p → ℂ}
    (hz : D.Θ z ≠ 0) : D.F n c z = D.L c z * D.Θ z ^ ((p + 1) * n) := by
  rw [L_eq, F, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 : ∏ j, D.Φ j z ^ (ν j : ℕ)
      = (∏ j, D.Ψ j z ^ (ν j : ℕ)) / D.Θ z ^ ∑ j, (ν j : ℕ) := by
    simp only [Φ, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have h2 : D.Θ z ^ ((p + 1) * n)
      = D.Θ z ^ (∑ j, (ν j : ℕ)) * D.Θ z ^ ((p + 1) * n - ∑ j, (ν j : ℕ)) := by
    rw [← pow_add, Nat.add_sub_cancel' (sum_expo_le ν)]
  rw [h1, h2]
  have h3 : D.Θ z ^ ∑ j, (ν j : ℕ) ≠ 0 := pow_ne_zero _ hz
  field_simp

theorem norm_F_le (n : ℕ) (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) {H : ℝ}
    (hH : ∀ ν, ‖D.φ (c ν)‖ ≤ H) (z : Fin p → ℂ) :
    ‖D.F n c z‖ ≤ (n + 1 : ℕ) ^ (p + 1) * H
      * Real.exp (((p + 1) * n : ℕ) * (D.cg * (1 + ‖z‖ ^ D.ϱ))) := by
  set Ex := Real.exp (D.cg * (1 + ‖z‖ ^ D.ϱ)) with hEx
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH fun _ => 0)
  have hterm : ∀ ν : Fin (p + 1) → Fin (n + 1), ‖D.φ (c ν)
      * ((∏ j, D.Ψ j z ^ (ν j : ℕ)) * D.Θ z ^ ((p + 1) * n - ∑ j, (ν j : ℕ)))‖
      ≤ H * Ex ^ ((p + 1) * n) := by
    intro ν
    rw [norm_mul, norm_mul, norm_prod, norm_pow]
    have h1 : ∏ j, ‖D.Ψ j z ^ (ν j : ℕ)‖ ≤ Ex ^ ∑ j, (ν j : ℕ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (D.hgrowΨ j z) _
    have h2 : ‖D.Θ z‖ ^ ((p + 1) * n - ∑ j, (ν j : ℕ))
        ≤ Ex ^ ((p + 1) * n - ∑ j, (ν j : ℕ)) :=
      pow_le_pow_left₀ (norm_nonneg _) (D.hgrowΘ z) _
    have h3 : Ex ^ ((p + 1) * n)
        = Ex ^ (∑ j, (ν j : ℕ)) * Ex ^ ((p + 1) * n - ∑ j, (ν j : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' (sum_expo_le ν)]
    rw [h3]
    exact mul_le_mul (hH ν) (mul_le_mul h1 h2 (by positivity) (by positivity))
      (by positivity) hH0
  have hcard : (Finset.univ : Finset (Fin (p + 1) → Fin (n + 1))).card = (n + 1) ^ (p + 1) := by
    simp
  calc ‖D.F n c z‖ ≤ ∑ ν : Fin (p + 1) → Fin (n + 1), ‖D.φ (c ν)
        * ((∏ j, D.Ψ j z ^ (ν j : ℕ)) * D.Θ z ^ ((p + 1) * n - ∑ j, (ν j : ℕ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ν : Fin (p + 1) → Fin (n + 1), H * Ex ^ ((p + 1) * n) :=
        Finset.sum_le_sum fun ν _ => hterm ν
    _ = (n + 1 : ℕ) ^ (p + 1) * H * Ex ^ ((p + 1) * n) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
    _ = _ := by rw [hEx, ← Real.exp_natCast_mul]

end SatzData

end Azurite.SchneiderBeta
