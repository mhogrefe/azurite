/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.BasePoint
public import Azurite.Theory.Fermat.GoodExists
public import Azurite.Theory.Fermat.Periods
public import Azurite.Theory.Fermat.ThetaQuot
public import Azurite.Theory.SchneiderBeta.Algebraic

@[expose] public section

/-!
# Schneider's theorem for the Fermat curve: the periods of the first kind

`docs/schneider_beta_plan.md`, F7.  **`transcendental_Bc`**: the numbers `Bc k = B(r/N, s/N)`
(`r, s ≥ 1`, `r + s < N`) are transcendental.

If `Bc k₀` were algebraic, the following would be data for the transcendence core
(`SatzAlg.contradiction`), in the variable `z = e − e_b` around a base parameter `e_b`
(`Margin.exists_base`):

* `Setup T`: the local data, common to the periods of the first and of the second kind
  (`exists_setup`), with the abelian functions `A_m = ΨA m / Den` (`Setup.ΨA_germ`,
  `Setup.ΨA_shift`, `Setup.indepA`);
* the algebraic differential system of `System.lean` for the solution `Zf` of Jacobi's inversion
  problem, with algebraic values at `e_b` (`LocalInv.isAlgebraic_Fv`);
* the `p` abelian functions `A_m(e) = Σ_i 1/(x(Zf e i) − ξ_m)`, quotients of theta functions by
  the residue theorem (`Good.pole_sum_enum`, `ThetaQuot.lean`), independent by the choice of the
  poles (`exists_poles`, `LocalInv.indep_A`), and the coordinate `B = e_{k₀} − e_{b,k₀}`;
* a basis of periods (`exists_period_basis`), under which the `A_m` are invariant and `B`
  changes by `lam g k₀`, an algebraic multiple of `Bc k₀`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory MvPolynomial Azurite.SchneiderBeta Azurite.DLMF
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

namespace FermatTheta

variable {T : FermatTheta N}

/-- A sum over the zeros, for an enumeration of simple zeros. -/
theorem sum_zeros_eq {e : Idx N → ℂ} {γ : Idx N → Grp N} {z : Idx N → ℂ}
    (h1 : ∀ k, z k ∈ oS ∧ T.mθ e (γ k) (z k) = 0)
    (h2 : ∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ z k = s)
    (h3 : Function.Injective fun k => (γ k, z k))
    (h4 : ∀ k, (analyticOrderAt (T.mθ e (γ k)) (z k)).toNat = 1)
    {Z : Grp N → Finset ℂ} (hZ : ∀ g s, s ∈ Z g ↔ s ∈ oS ∧ T.mθ e g s = 0) (F : Grp N → ℂ → ℂ) :
    ∑ g, ∑ s ∈ Z g, ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * F g s
      = ∑ k, F (γ k) (z k) := by
  classical
  have hD : (Finset.univ : Finset (Grp N)).sigma Z
      = Finset.univ.image fun k : Idx N => (⟨γ k, z k⟩ : Σ _ : Grp N, ℂ) := by
    ext d
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hd
      obtain ⟨k, hk1, hk2⟩ := h2 d.1 d.2 ((hZ _ _).mp hd).1 ((hZ _ _).mp hd).2
      exact ⟨k, Sigma.ext hk1 (heq_of_eq hk2)⟩
    · rintro ⟨k, rfl⟩
      exact (hZ _ _).mpr (h1 k)
  have hinj : Function.Injective fun k : Idx N => (⟨γ k, z k⟩ : Σ _ : Grp N, ℂ) := by
    intro k k' h
    have h' := Sigma.mk.inj_iff.mp h
    exact h3 (Prod.ext h'.1 (eq_of_heq h'.2))
  rw [← Finset.sum_sigma Finset.univ Z
    (fun d => ((analyticOrderAt (T.mθ e d.1) d.2).toNat : ℂ) * F d.1 d.2), hD,
    Finset.sum_image fun a _ b _ h => hinj h]
  simp only [h4, Nat.cast_one, one_mul]

/-- **The sum of `1/(x − ξ)` over an enumeration of simple zeros.** -/
theorem Good.pole_sum_enum {e : Idx N → ℂ} (he : T.Good e) {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS)
    (hne : ∀ g, T.mθ e g φ₁ ≠ 0) {γ : Idx N → Grp N} {z : Idx N → ℂ}
    (h1 : ∀ k, z k ∈ oS ∧ T.mθ e (γ k) (z k) = 0)
    (h2 : ∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ z k = s)
    (h3 : Function.Injective fun k => (γ k, z k))
    (h4 : ∀ k, (analyticOrderAt (T.mθ e (γ k)) (z k)).toNat = 1) :
    ∑ k, hP φ₁ (z k)
      = I * ∑ g, T.ell ((PD N).cj g)
          (∫ y in Ioi (0 : ℝ), hP φ₁ (vl (π / 2) y) • dU g (vl (π / 2) y))
        - ∑ g, T.ld (U g φ₁ - e) (dU g φ₁) / dx φ₁ := by
  classical
  obtain ⟨Z, hZ⟩ : ∃ Z : Grp N → Finset ℂ, ∀ g s, s ∈ Z g ↔ s ∈ oS ∧ T.mθ e g s = 0 :=
    ⟨fun g => (he.finite_zeros g).1.toFinset, fun g s => Set.Finite.mem_toFinset _⟩
  have h := he.pole_sum hφ₁ hne Z hZ
  rw [sum_zeros_eq h1 h2 h3 h4 hZ fun _ s => hP φ₁ s] at h
  rw [← h]
  simp only [dx]
  ring

end FermatTheta

/-! ### The local data -/

/-- The local data of the construction: a base parameter `e₀` with a neighbourhood `O` on which
Jacobi's inversion problem is solved by simple zeros, and the poles `φ_m`. -/
structure Setup (T : FermatTheta N) where
  /-- The base parameter. -/
  e₀ : Idx N → ℂ
  /-- The sheets of the zeros. -/
  γ : Idx N → Grp N
  /-- The constant of Abel's theorem. -/
  κ : Idx N → ℂ
  /-- The zeros. -/
  Zf : (Idx N → ℂ) → Idx N → ℂ
  /-- The neighbourhood of the base parameter. -/
  O : Set (Idx N → ℂ)
  /-- The poles. -/
  φ : Idx N → ℂ
  he₀ : e₀ ∈ O
  L : LocalInv γ κ Zf O
  hφS : ∀ m, φ m ∈ oS
  hφO : ∀ e ∈ O, ∀ i m, Zf e i ≠ φ m
  halg : ∀ i, IsAlgebraic ℚ (Complex.sin (Zf e₀ i) ^ 2)
  hφalg : ∀ m, IsAlgebraic ℚ (Complex.sin (φ m) ^ 2)
  hdet : (Matrix.of fun i m : Idx N => hP (φ m) (Zf e₀ i) ^ 2).det ≠ 0
  good : ∀ e ∈ O, T.Good e
  zeros : ∀ e ∈ O, (∀ k, Zf e k ∈ oS ∧ T.mθ e (γ k) (Zf e k) = 0) ∧
    (∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ Zf e k = s) ∧
    Function.Injective (fun k => (γ k, Zf e k)) ∧
    ∀ k, (analyticOrderAt (T.mθ e (γ k)) (Zf e k)).toNat = 1

/-- **The local data exist.** -/
theorem exists_setup (T : FermatTheta N) : Nonempty (Setup T) := by
  classical
  obtain ⟨e₁, ε₀, Y₀, c, r, hr, M, -⟩ := T.exists_simple_good
  obtain ⟨e₀, he₀, γ, κ, Zf, r₀, hr₀, hsub, hall, halg, hinj⟩ :=
    M.exists_base isOpen_ball (convex_ball e₁ r) ⟨e₁, mem_ball_self hr⟩
  have hall₀ := hall e₀ (mem_ball_self hr₀)
  obtain ⟨φ, hφS, hφalg, hφw, hdet⟩ := exists_poles (fun i => (hall₀.2.1 i).1) hinj
  obtain ⟨O, hOdef⟩ : ∃ O : Set (Idx N → ℂ),
      O = {e | e ∈ ball e₀ r₀ ∧ ∀ i m, Zf e i ≠ φ m} := ⟨_, rfl⟩
  have he₀O : e₀ ∈ O := by
    rw [hOdef]
    exact ⟨mem_ball_self hr₀, fun i m h => hφw m i h.symm⟩
  have hOball : O ⊆ ball e₀ r₀ := by
    rw [hOdef]
    exact fun e he => he.1
  have hφO : ∀ e ∈ O, ∀ i m, Zf e i ≠ φ m := by
    rw [hOdef]
    exact fun e he => he.2
  have hOopen : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro e he
    have hc : ∀ i, ContinuousAt (fun e => Zf e i) e := fun i =>
      continuousAt_pi.mp (hall e (hOball he)).1.continuousAt i
    have h1 : ∀ᶠ e' in 𝓝 e, ∀ i m, Zf e' i ≠ φ m :=
      eventually_all.mpr fun i => eventually_all.mpr fun m =>
        (hc i).eventually_ne (hφO e he i m)
    filter_upwards [isOpen_ball.mem_nhds (hOball he), h1] with e' h2 h3
    rw [hOdef]
    exact ⟨h2, h3⟩
  exact ⟨{
    e₀ := e₀, γ := γ, κ := κ, Zf := Zf, O := O, φ := φ, he₀ := he₀O
    L := ⟨hOopen, fun e he => (hall e (hOball he)).1,
      fun e he i => ((hall e (hOball he)).2.1 i).1, fun e he => (hall e (hOball he)).2.2.2.2.2⟩
    hφS := hφS, hφO := hφO, halg := halg, hφalg := hφalg, hdet := hdet
    good := fun e he => M.good e (hsub (hOball he))
    zeros := fun e he => ⟨(hall e (hOball he)).2.1, (hall e (hOball he)).2.2.1,
      (hall e (hOball he)).2.2.2.1, (hall e (hOball he)).2.2.2.2.1⟩ }⟩

namespace Setup

variable {T : FermatTheta N} (S : Setup T)

/-- The points of the theta quotients. -/
noncomputable def a : Idx N × Grp N → Idx N → ℂ := fun j => U j.2 (S.φ j.1) - S.e₀

theorem a_sub (m : Idx N) (g' : Grp N) (z : Idx N → ℂ) :
    S.a (m, g') - z = U g' (S.φ m) - (S.e₀ + z) := sub_sub _ _ _

theorem Den_zero_ne : T.Den S.a 0 ≠ 0 := by
  rw [T.Den_ne_zero_iff]
  rintro ⟨m, g'⟩ h0
  rw [S.a_sub, add_zero] at h0
  obtain ⟨k, -, hk2⟩ := (S.zeros S.e₀ S.he₀).2.1 g' (S.φ m) (S.hφS m) h0
  exact S.hφO S.e₀ S.he₀ k m hk2

theorem mθ_ne_zero {z : Idx N → ℂ} (hD : T.Den S.a z ≠ 0) (m : Idx N) (g' : Grp N) :
    T.mθ (S.e₀ + z) g' (S.φ m) ≠ 0 := by
  have := T.Den_ne_zero_iff.mp hD (m, g')
  rwa [S.a_sub] at this

theorem eventually_mem : ∀ᶠ z in 𝓝 (0 : Idx N → ℂ), S.e₀ + z ∈ S.O := by
  have htend : Tendsto (fun z : Idx N → ℂ => S.e₀ + z) (𝓝 0) (𝓝 S.e₀) :=
    (continuous_const.add continuous_id).tendsto' 0 S.e₀ (add_zero S.e₀)
  exact htend.eventually (S.L.isOpen.mem_nhds S.he₀)

theorem eventually_Den : ∀ᶠ z in 𝓝 (0 : Idx N → ℂ), T.Den S.a z ≠ 0 :=
  (T.contDiffAt_Den S.a 0).continuousAt.eventually_ne S.Den_zero_ne

theorem Den_grid_ne (g : Idx N → Grp N) (gg : Idx N → ℕ) :
    T.Den S.a (∑ l, (gg l : ℂ) • (PD N).lam (g l)) ≠ 0 := by
  have hmem : (∑ l, (gg l : ℂ) • (PD N).lam (g l)) ∈ (PD N).Λ := sum_mem fun l _ => by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem ((PD N).lam_mem (g l)) _
  have := T.Den_add_ne_zero hmem S.Den_zero_ne
  rwa [zero_add] at this

/-! ### The abelian functions -/

/-- The vectors of the numerator of `A_m`. -/
noncomputable def vv (m : Idx N) : Idx N × Grp N → Idx N → ℂ := by
  classical
  exact fun j => if j.1 = m then (dx (S.φ m))⁻¹ • dU j.2 (S.φ m) else 0

/-- The constant of the numerator of `A_m`. -/
noncomputable def cc (m : Idx N) : ℂ := I * ∑ g' : Grp N,
  T.ell ((PD N).cj g')
    (∫ y in Ioi (0 : ℝ), hP (S.φ m) (vl (π / 2) y) • dU g' (vl (π / 2) y))

/-- The numerator of `A_m`. -/
noncomputable def ΨA (m : Idx N) : (Idx N → ℂ) → ℂ := by
  classical
  exact T.Num S.a (S.vv m) (S.cc m)

theorem vv_apply (m m' : Idx N) (g' : Grp N) : S.vv m (m', g')
    = if m' = m then (dx (S.φ m))⁻¹ • dU g' (S.φ m) else 0 := by
  classical
  simp only [vv]

theorem sum_vv (m : Idx N) : ∑ j, S.vv m j = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [S.vv_apply]
  have h1 : ∀ m' : Idx N, (∑ g' : Grp N,
      if m' = m then (dx (S.φ m))⁻¹ • dU g' (S.φ m) else (0 : Idx N → ℂ)) = 0 := fun m' => by
    split_ifs
    · rw [← Finset.smul_sum, sum_dU, smul_zero]
    · simp
  exact Finset.sum_eq_zero fun m' _ => h1 m'

theorem contDiffAt_ΨA (m : Idx N) (z : Idx N → ℂ) : ContDiffAt ℂ ω (S.ΨA m) z := by
  classical
  exact T.contDiffAt_Num S.a (S.vv m) (S.cc m) z

theorem ΨA_div (m : Idx N) {z : Idx N → ℂ} (hz : T.Den S.a z ≠ 0) :
    S.ΨA m z / T.Den S.a z = S.cc m
      - ∑ g' : Grp N, T.ld (U g' (S.φ m) - (S.e₀ + z)) (dU g' (S.φ m)) / dx (S.φ m) := by
  classical
  rw [ΨA, T.Num_div_Den S.a (S.vv m) (S.cc m) hz, Fintype.sum_prod_type]
  congr 1
  have h1 : ∀ m' : Idx N, (∑ g' : Grp N, T.ld (S.a (m', g') - z) (S.vv m (m', g')))
      = if m' = m then
          ∑ g' : Grp N, T.ld (U g' (S.φ m) - (S.e₀ + z)) (dU g' (S.φ m)) / dx (S.φ m)
        else 0 := fun m' => by
    simp_rw [S.vv_apply]
    split_ifs with h
    · subst h
      refine Finset.sum_congr rfl fun g' _ => ?_
      rw [S.a_sub, map_smul, smul_eq_mul, inv_mul_eq_div]
    · simp
  simp_rw [h1]
  rw [Finset.sum_ite_eq' Finset.univ m]
  simp

/-- **The numerators give the functions `A_m` near the base point.** -/
theorem ΨA_germ (m : Idx N) {z : Idx N → ℂ} (hzO : S.e₀ + z ∈ S.O) (hD : T.Den S.a z ≠ 0) :
    S.ΨA m z / T.Den S.a z = ∑ i, hP (S.φ m) (S.Zf (S.e₀ + z) i) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.zeros _ hzO
  rw [S.ΨA_div m hD, (S.good _ hzO).pole_sum_enum (S.hφS m) (fun g' => S.mθ_ne_zero hD m g')
    h1 h2 h3 h4, cc]

theorem ΨA_shift (m : Idx N) {x : Idx N → ℂ} (hx : x ∈ (PD N).Λ) {z : Idx N → ℂ}
    (hz : T.Den S.a z ≠ 0) :
    S.ΨA m (z + x) / T.Den S.a (z + x) = S.ΨA m z / T.Den S.a z := by
  classical
  rw [ΨA, T.quot_add S.a (S.vv m) (S.cc m) hx hz, S.sum_vv, map_zero, mul_zero, add_zero]

theorem exists_growthA : ∃ cg : ℕ, ∀ z, ‖T.Den S.a z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ 2)) ∧
    ∀ m, ‖S.ΨA m z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ 2)) := by
  classical
  have hgr := fun m => T.exists_growth S.a (S.vv m) (S.cc m)
  choose cgf hcgf using hgr
  refine ⟨∑ m, cgf m, fun z => ?_⟩
  have hmono : ∀ m, Real.exp (cgf m * (1 + ‖z‖ ^ 2))
      ≤ Real.exp (((∑ m, cgf m : ℕ) : ℝ) * (1 + ‖z‖ ^ 2)) := fun m => by
    have h1 : cgf m ≤ ∑ m, cgf m :=
      Finset.single_le_sum (f := cgf) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    have h2 : (cgf m : ℝ) ≤ ((∑ m, cgf m : ℕ) : ℝ) := by exact_mod_cast h1
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 (by positivity))
  constructor
  · rcases isEmpty_or_nonempty (Idx N) with hE | ⟨⟨m⟩⟩
    · have h1 : T.Den S.a z = 1 := by
        unfold FermatTheta.Den
        exact Finset.prod_eq_one fun j _ => (hE.false j.1).elim
      rw [h1, norm_one]
      exact Real.one_le_exp (by positivity)
    · exact ((hcgf m z).1).trans (hmono m)
  · exact fun m => ((hcgf m z).2).trans (hmono m)

/-- **The functions `A_m` are algebraically independent.** -/
theorem indepA (k₀ : Idx N) (Q : MvPolynomial (Idx N) ℂ) (hQ : Q ≠ 0) :
    ¬ ∀ᶠ z in 𝓝 0, eval (fun i => S.ΨA i z / T.Den S.a z) Q = 0 := by
  intro hev
  apply hQ
  refine S.L.indep_A S.hφS S.hφO k₀ S.e₀ S.he₀ S.hdet ?_
  have h1 : ∀ᶠ z in 𝓝 (0 : Idx N → ℂ),
      eval (fun m => Fv S.γ S.Zf S.φ k₀ S.e₀ (.A m) (S.e₀ + z)) Q = 0 := by
    filter_upwards [hev, S.eventually_mem, S.eventually_Den] with z hz1 hz2 hz3
    have h2 : (fun m => Fv S.γ S.Zf S.φ k₀ S.e₀ (.A m) (S.e₀ + z))
        = fun i => S.ΨA i z / T.Den S.a z := funext fun m => (S.ΨA_germ m hz2 hz3).symm
    rw [h2]
    exact hz1
  have ht : Tendsto (fun e' : Idx N → ℂ => e' - S.e₀) (𝓝 S.e₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' S.e₀ 0 (sub_self S.e₀)
  filter_upwards [ht.eventually h1] with e' he'
  rwa [add_sub_cancel] at he'

end Setup

namespace FermatTheta

/-- **The periods of the first kind of the Fermat curve are transcendental.** -/
theorem false_of_isAlgebraic (T : FermatTheta N) {k₀ : Idx N}
    (hk : IsAlgebraic ℚ ((Bc k₀ : ℝ) : ℂ)) : False := by
  classical
  obtain ⟨S⟩ := exists_setup T
  obtain ⟨g, cf, hcf⟩ := exists_period_basis (N := N)
  obtain ⟨cgA, hcgA⟩ := S.exists_growthA
  have hmono : ∀ z : Idx N → ℂ, Real.exp (cgA * (1 + ‖z‖ ^ 2))
      ≤ Real.exp (((cgA + 1 : ℕ) : ℝ) * (1 + ‖z‖ ^ 2)) := fun z =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
  -- the functions
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Option (Idx N) → (Idx N → ℂ) → ℂ, Ψ = fun j =>
      j.elim (fun z => z k₀ * T.Den S.a z) fun m => S.ΨA m := ⟨_, rfl⟩
  have hΨs : ∀ m, Ψ (some m) = S.ΨA m := fun m => by rw [hΨdef]; rfl
  have hΨn : Ψ none = fun z => z k₀ * T.Den S.a z := by rw [hΨdef]; rfl
  have hΘan : ∀ z, ContDiffAt ℂ ω (T.Den S.a) z := T.contDiffAt_Den S.a
  have hΨan : ∀ j z, ContDiffAt ℂ ω (Ψ j) z := by
    rintro (_ | m) z
    · rw [hΨn]
      exact (contDiffAt_pi.mp contDiffAt_id k₀).mul (hΘan z)
    · rw [hΨs]
      exact S.contDiffAt_ΨA m z
  have hgerm : ∀ j : Option (Idx N), (fun z => Ψ j z / T.Den S.a z)
      =ᶠ[𝓝 0] fun z => Fv S.γ S.Zf S.φ k₀ S.e₀ (j.elim .B .A) (S.e₀ + z) := by
    rintro (_ | m)
    · filter_upwards [S.eventually_Den] with z hz
      rw [hΨn]
      show z k₀ * T.Den S.a z / T.Den S.a z = (S.e₀ + z) k₀ - S.e₀ k₀
      rw [mul_div_assoc, div_self hz, mul_one, Pi.add_apply, add_sub_cancel_left]
    · filter_upwards [S.eventually_Den, S.eventually_mem] with z hz hzO
      rw [hΨs]
      exact S.ΨA_germ m hzO hz
  have hperΛ : ∀ l, (PD N).lam (g l) ∈ (PD N).Λ := fun l => (PD N).lam_mem (g l)
  have hshiftD : ∀ l z, T.Den S.a z ≠ 0 → T.Den S.a (z + (PD N).lam (g l)) ≠ 0 := fun l z hz =>
    T.Den_add_ne_zero (hperΛ l) hz
  have hshift : ∀ (l : Idx N) (j : Option (Idx N)) (z : Idx N → ℂ), T.Den S.a z ≠ 0 →
      Ψ j (z + (PD N).lam (g l)) / T.Den S.a (z + (PD N).lam (g l))
        = Ψ j z / T.Den S.a z + j.elim ((PD N).lam (g l) k₀) fun _ => 0 := by
    rintro l (_ | m) z hz
    · rw [hΨn]
      show (z + (PD N).lam (g l)) k₀ * T.Den S.a (z + (PD N).lam (g l))
        / T.Den S.a (z + (PD N).lam (g l)) = z k₀ * T.Den S.a z / T.Den S.a z + (PD N).lam (g l) k₀
      rw [mul_div_assoc, div_self (hshiftD l z hz), mul_one, mul_div_assoc, div_self hz, mul_one,
        Pi.add_apply]
    · rw [hΨs]
      show _ = _ + (0 : ℂ)
      rw [S.ΨA_shift m (hperΛ l) hz, add_zero]
  let A : SatzAlg (Idx N) (Var N) :=
    { gen := fun l v => genv k₀ l v
      f := fun v z => Fv S.γ S.Zf S.φ k₀ S.e₀ v (S.e₀ + z)
      idx := fun j => j.elim .B .A
      Θ := T.Den S.a
      Ψ := Ψ
      per := fun l => (PD N).lam (g l)
      cf := cf
      η := fun l j => j.elim ((PD N).lam (g l) k₀) fun _ => 0
      cg := cgA + 1
      ϱ := 2
      hf := fun v => by
        have h : ContDiffAt ℂ ω (Fv S.γ S.Zf S.φ k₀ S.e₀ v) (S.e₀ + 0) := by
          rw [add_zero]
          exact S.L.contDiffAt_Fv S.hφS S.hφO k₀ S.e₀ S.he₀ v
        exact h.comp 0 (contDiffAt_const.add contDiffAt_id)
      hode := fun l v => by
        filter_upwards [S.eventually_mem] with z hz
        have h1 : dd (Pi.single l 1) (fun z => Fv S.γ S.Zf S.φ k₀ S.e₀ v (S.e₀ + z)) z
            = dd (Pi.single l 1) (Fv S.γ S.Zf S.φ k₀ S.e₀ v) (S.e₀ + z) := by
          simp only [dd]
          rw [fderiv_comp_add_left]
        rw [h1, S.L.hode S.hφS S.hφO k₀ S.e₀ hz l v]
        rfl
      ha := fun v => by
        show IsAlgebraic ℚ (Fv S.γ S.Zf S.φ k₀ S.e₀ v (S.e₀ + 0))
        rw [add_zero]
        exact S.L.isAlgebraic_Fv k₀ S.he₀ S.halg S.hφalg v
      hη := by
        rintro l (_ | m)
        · exact isAlgebraic_lam hk (g l)
        · exact isAlgebraic_zero
      hΘ := hΘan
      hΨ := hΨan
      hΘ0 := S.Den_grid_ne g
      hgerm := hgerm
      hper := fun l j gg => by
        filter_upwards [(hΘan _).continuousAt.eventually_ne (S.Den_grid_ne g gg)] with z hz
        exact hshift l j z hz
      hcf := hcf
      hgrowΘ := fun z => by
        refine ((hcgA z).1.trans (hmono z)).trans ?_
        norm_num
      hgrowΨ := by
        rintro (_ | m) z
        · rw [hΨn]
          show ‖z k₀ * T.Den S.a z‖ ≤ _
          have h1 : ‖z k₀‖ ≤ Real.exp (1 + ‖z‖ ^ 2) := by
            have h2 := norm_le_pi_norm z k₀
            have h3 := Real.add_one_le_exp (1 + ‖z‖ ^ 2)
            nlinarith [sq_nonneg (‖z‖ - 1)]
          have h4 : Real.exp (1 + ‖z‖ ^ 2) * Real.exp (cgA * (1 + ‖z‖ ^ 2))
              = Real.exp (((cgA + 1 : ℕ) : ℝ) * (1 + ‖z‖ ^ 2)) := by
            rw [← Real.exp_add]
            push_cast
            ring_nf
          rw [norm_mul]
          refine (mul_le_mul h1 (hcgA z).1 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
          rw [h4]
        · rw [hΨs]
          refine (((hcgA z).2 m).trans (hmono z)).trans ?_
          norm_num
      hindep := indep_of_shift hΘan hΨan S.Den_zero_ne ((PD N).lam (g k₀))
        (lam_apply_ne_zero (g k₀) k₀) (hshiftD k₀)
        (fun z hz i => by
          have := hshift k₀ (some i) z hz
          simpa using this)
        (fun z hz => hshift k₀ none z hz)
        (fun Q hQ => by
          simp_rw [hΨs]
          exact S.indepA k₀ Q hQ) }
  have : Nonempty (Idx N) := ⟨k₀⟩
  exact A.contradiction

end FermatTheta

/-- **Schneider's theorem for the periods of the first kind of the Fermat curve.** -/
theorem transcendental_Bc (k : Idx N) : Transcendental ℚ ((Bc k : ℝ) : ℂ) := fun h =>
  (exists_fermatTheta (N := N)).some.false_of_isAlgebraic h

end Azurite.Fermat
