/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Core
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-!
# The transcendence core for systems with algebraic values

`docs/schneider_beta_plan.md`, F7.6.  `SatzAlg ι σ` is the form of the data of `Data.lean` that a
geometric construction produces: arbitrary finite index types, a differential system with
*rational integer* coefficients (algebraic constants are constant unknowns), values at `0` and
quasi-periods that are merely algebraic numbers, and algebraic independence over `ℂ`.

**`SatzAlg.contradiction`**: such data do not exist.  The proof adjoins the values to `ℚ`,
clears the denominators with an integer `D` (`exists_common_multiple`) and rescales the functions
by `D` and the variable by a power of `D` (`exists_homog`).
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter MvPolynomial NumberField

/-- Homogenization: `D^n·P(x)` is a polynomial with integer coefficients in `D·x`. -/
theorem exists_homog {σ : Type*} (D : ℤ) (P : MvPolynomial σ ℤ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ Q : MvPolynomial σ ℤ, ∀ x : σ → ℂ,
      eval₂ (Int.castRingHom ℂ) (fun i => (D : ℂ) * x i) Q
        = (D : ℂ) ^ n * eval₂ (Int.castRingHom ℂ) x P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun n _ => ⟨C ((D ^ n * a : ℤ)), fun x => ?_⟩⟩
    rw [eval₂_C, eval₂_C]
    simp
  | add P Q hP hQ =>
    obtain ⟨n₁, h₁⟩ := hP
    obtain ⟨n₂, h₂⟩ := hQ
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    obtain ⟨Q₁, hQ₁⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨Q₂, hQ₂⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    exact ⟨Q₁ + Q₂, fun x => by rw [eval₂_add, eval₂_add, hQ₁, hQ₂, mul_add]⟩
  | mul_X P i hP =>
    obtain ⟨n₁, h₁⟩ := hP
    refine ⟨n₁ + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Q₁, hQ₁⟩ := h₁ m (by omega)
    refine ⟨Q₁ * X i, fun x => ?_⟩
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, hQ₁]
    ring

/-- A common integer multiplier making finitely many elements of a number field integral. -/
theorem exists_common_multiple {K : Type*} [Field K] [NumberField K] {α : Type*} [Fintype α]
    (v : α → K) : ∃ D : ℤ, D ≠ 0 ∧ ∀ a, IsIntegral ℤ ((D : K) * v a) := by
  classical
  have h : ∀ a, ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ (y • v a) := fun a =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (v a))).exists_integral_multiple
  choose y hy0 hy using h
  refine ⟨∏ a, y a, Finset.prod_ne_zero_iff.mpr fun a _ => hy0 a, fun a => ?_⟩
  have h1 : ((∏ b, y b : ℤ) : K) * v a
      = ((∏ b ∈ Finset.univ.erase a, y b : ℤ) : K) * (y a • v a) := by
    rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ a), zsmul_eq_mul]
    push_cast
    ring
  rw [h1]
  have h2 : IsIntegral ℤ ((∏ b ∈ Finset.univ.erase a, y b : ℤ) : K) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := ∏ b ∈ Finset.univ.erase a, y b)
  exact h2.mul (hy a)

theorem dd_comp_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (L : E →L[ℂ] E') {F : E' → ℂ} {z : E}
    (hF : DifferentiableAt ℂ F (L z)) (c : ℂ) (v : E) :
    dd v (fun z => c * F (L z)) z = c * dd (L v) F (L z) := by
  have h : HasFDerivAt (fun z => c * F (L z)) (c • (fderiv ℂ F (L z)).comp L) z :=
    (hF.hasFDerivAt.comp z L.hasFDerivAt).const_mul c
  simp only [dd]
  rw [h.fderiv]
  rfl

/-- The data of the transcendence core, with algebraic values (see the file header). -/
structure SatzAlg (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] where
  /-- The differential system. -/
  gen : ι → σ → MvPolynomial σ ℤ
  /-- The local solutions. -/
  f : σ → (ι → ℂ) → ℂ
  /-- The solutions that extend to global functions. -/
  idx : Option ι → σ
  /-- The common denominator. -/
  Θ : (ι → ℂ) → ℂ
  /-- The numerators. -/
  Ψ : Option ι → (ι → ℂ) → ℂ
  /-- The periods. -/
  per : ι → ι → ℂ
  /-- The coordinates of the standard basis in the periods. -/
  cf : ι → ι → ℂ
  /-- The quasi-periods. -/
  η : ι → Option ι → ℂ
  /-- The growth constant. -/
  cg : ℕ
  /-- The growth exponent. -/
  ϱ : ℕ
  hf : ∀ i, ContDiffAt ℂ ω (f i) 0
  hode : ∀ k i, dd (Pi.single k 1) (f i) =ᶠ[𝓝 0] ev (Int.castRingHom ℂ) f (gen k i)
  ha : ∀ i, IsAlgebraic ℚ (f i 0)
  hη : ∀ l j, IsAlgebraic ℚ (η l j)
  hΘ : ∀ z, ContDiffAt ℂ ω Θ z
  hΨ : ∀ j z, ContDiffAt ℂ ω (Ψ j) z
  hΘ0 : ∀ g : ι → ℕ, Θ (∑ l, (g l : ℂ) • per l) ≠ 0
  hgerm : ∀ j, (fun z => Ψ j z / Θ z) =ᶠ[𝓝 0] f (idx j)
  hper : ∀ (l : ι) (j : Option ι) (g : ι → ℕ), ∀ᶠ z in 𝓝 (∑ l, (g l : ℂ) • per l),
    Ψ j (z + per l) / Θ (z + per l) = Ψ j z / Θ z + η l j
  hcf : ∀ k, (Pi.single k 1 : ι → ℂ) = ∑ l, cf k l • per l
  hgrowΘ : ∀ z, ‖Θ z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ ϱ))
  hgrowΨ : ∀ j z, ‖Ψ j z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ ϱ))
  hindep : ∀ Q : MvPolynomial (Option ι) ℂ, Q ≠ 0 →
    ¬ ∀ᶠ z in 𝓝 0, eval (fun j => Ψ j z / Θ z) Q = 0

namespace SatzAlg

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The contradiction, given a number field containing the values. -/
theorem contradiction_of_field [Nonempty ι] (A : SatzAlg ι σ) {K : Type} [Field K]
    [NumberField K] (φ₀ : K →+* ℂ) (va : σ → K) (hva : ∀ i, φ₀ (va i) = A.f i 0)
    (vη : ι → Option ι → K) (hvη : ∀ l j, φ₀ (vη l j) = A.η l j) : False := by
  classical
  obtain ⟨D, hD0, hDint⟩ := exists_common_multiple
    (Sum.elim va fun lj : ι × Option ι => vη lj.1 lj.2)
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0
  -- the homogenized system
  have hhom := fun k i => exists_homog D (A.gen k i)
  choose n₀ hn₀ using hhom
  obtain ⟨n, hn⟩ : ∃ n, ∀ k i, n₀ k i ≤ n :=
    ⟨∑ k, ∑ i, n₀ k i, fun k i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun k => ∑ i, n₀ k i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k))⟩
  have hQ' := fun k i => hn₀ k i (n + 1) ((hn k i).trans (Nat.le_succ n))
  choose Q hQ using hQ'
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℂ, τ = (D : ℂ) ^ n := ⟨_, rfl⟩
  have hτ : τ ≠ 0 := by
    rw [hτdef]
    exact pow_ne_zero n hDc
  -- the index types
  obtain ⟨p, hp⟩ : ∃ p, p = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨Nn, hNn⟩ : ∃ Nn, Nn = Fintype.card σ := ⟨_, rfl⟩
  have : NeZero p := ⟨by rw [hp]; exact Fintype.card_ne_zero⟩
  let eι : Fin p ≃ ι := (Fintype.equivFinOfCardEq hp.symm).symm
  let eσ : Fin Nn ≃ σ := (Fintype.equivFinOfCardEq hNn.symm).symm
  let eo : Fin (p + 1) ≃ Option ι :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, hp])).symm
  -- the change of variables
  let Lc : (Fin p → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i => τ • ContinuousLinearMap.proj (eι.symm i)
  have hLc : ∀ z i, Lc z i = τ * z (eι.symm i) := fun z i => rfl
  let Linv : (ι → ℂ) → (Fin p → ℂ) := fun z k => z (eι k) / τ
  have hLinv : ∀ z, Lc (Linv z) = z := fun z => by
    funext i
    rw [hLc]
    simp only [Linv, Equiv.apply_symm_apply]
    field_simp
  have hLinv0 : Linv 0 = 0 := by
    funext k
    simp [Linv]
  have hLinvc : Continuous Linv :=
    continuous_pi fun k => by
      show Continuous fun z : ι → ℂ => z (eι k) / τ
      exact (continuous_apply (eι k) : Continuous fun z : ι → ℂ => z (eι k)).div_const τ
  have hLstd : ∀ k, Lc (stdB k) = τ • Pi.single (eι k) 1 := fun k => by
    funext i
    rw [hLc]
    simp only [stdB, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : i = eι k
    · subst h
      simp
    · have : eι.symm i ≠ k := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
      simp [h, this]
  have hgrid : ∀ g : Fin p → ℕ, Lc (gridPt (fun l => Linv (A.per (eι l))) g)
      = ∑ l, ((g (eι.symm l) : ℕ) : ℂ) • A.per l := fun g => by
    rw [gridPt, map_sum, ← Equiv.sum_comp eι]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, hLinv, Equiv.symm_apply_apply]
  have hnormL : ∀ z, ‖Lc z‖ ≤ ‖τ‖ * ‖z‖ := fun z => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [hLc, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) (norm_nonneg τ)
  -- the integers
  let ai : σ → 𝓞 K := fun i => ⟨(D : K) * va i, hDint (Sum.inl i)⟩
  let ηi : ι → Option ι → 𝓞 K := fun l j => ⟨(D : K) * vη l j, hDint (Sum.inr (l, j))⟩
  have hai : ∀ i, intEmb φ₀ (ai i) = D * A.f i 0 := fun i => by
    show φ₀ ((D : K) * va i) = _
    rw [map_mul, hva, map_intCast]
  have hηi : ∀ l j, intEmb φ₀ (ηi l j) = D * A.η l j := fun l j => by
    show φ₀ ((D : K) * vη l j) = _
    rw [map_mul, hvη, map_intCast]
  have hemb : (intEmb φ₀).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hinj : Function.Injective (intEmb φ₀) :=
    φ₀.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  -- growth
  obtain ⟨Tn, hTn1, hTn⟩ : ∃ Tn : ℕ, 1 ≤ Tn ∧ ‖τ‖ ≤ Tn :=
    ⟨⌈‖τ‖⌉₊ + 1, Nat.le_add_left _ _, by
      push_cast
      linarith [Nat.le_ceil ‖τ‖]⟩
  have hkey : ∀ z, 1 + ‖Lc z‖ ^ A.ϱ ≤ (Tn : ℝ) ^ A.ϱ * (1 + ‖z‖ ^ A.ϱ) := fun z => by
    have h1 : ‖Lc z‖ ^ A.ϱ ≤ ((Tn : ℝ) * ‖z‖) ^ A.ϱ :=
      pow_le_pow_left₀ (norm_nonneg _) ((hnormL z).trans
        (mul_le_mul_of_nonneg_right hTn (norm_nonneg z))) _
    have h2 : (1 : ℝ) ≤ (Tn : ℝ) ^ A.ϱ := one_le_pow₀ (by exact_mod_cast hTn1)
    rw [mul_pow] at h1
    nlinarith [pow_nonneg (norm_nonneg z) A.ϱ]
  have hDn : ‖(D : ℂ)‖ ≤ Real.exp (D.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith [Real.add_one_le_exp (D.natAbs : ℝ)]
  have hgrow : ∀ (c : ℂ) (F : (ι → ℂ) → ℂ), ‖c‖ ≤ Real.exp (D.natAbs : ℝ) →
      (∀ z, ‖F z‖ ≤ Real.exp (A.cg * (1 + ‖z‖ ^ A.ϱ))) → ∀ z : Fin p → ℂ,
      ‖c * F (Lc z)‖ ≤ Real.exp (((A.cg + D.natAbs) * Tn ^ A.ϱ : ℕ) * (1 + ‖z‖ ^ A.ϱ)) := by
    intro c F hc hF z
    have h1 : (1 : ℝ) ≤ 1 + ‖Lc z‖ ^ A.ϱ := by
      linarith [pow_nonneg (norm_nonneg (Lc z)) A.ϱ]
    rw [norm_mul]
    calc ‖c‖ * ‖F (Lc z)‖
        ≤ Real.exp (D.natAbs : ℝ) * Real.exp (A.cg * (1 + ‖Lc z‖ ^ A.ϱ)) :=
          mul_le_mul hc (hF _) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((D.natAbs : ℝ) + A.cg * (1 + ‖Lc z‖ ^ A.ϱ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (((A.cg + D.natAbs) * Tn ^ A.ϱ : ℕ) * (1 + ‖z‖ ^ A.ϱ)) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          have h2 := hkey z
          have h3 : (0 : ℝ) ≤ (A.cg : ℝ) + D.natAbs := by positivity
          have h4 : (D.natAbs : ℝ) ≤ D.natAbs * (1 + ‖Lc z‖ ^ A.ϱ) :=
            le_mul_of_one_le_right (by positivity) h1
          calc (D.natAbs : ℝ) + A.cg * (1 + ‖Lc z‖ ^ A.ϱ)
              ≤ ((A.cg : ℝ) + D.natAbs) * (1 + ‖Lc z‖ ^ A.ϱ) := by linarith
            _ ≤ ((A.cg : ℝ) + D.natAbs) * ((Tn : ℝ) ^ A.ϱ * (1 + ‖z‖ ^ A.ϱ)) :=
                mul_le_mul_of_nonneg_left h2 h3
            _ = _ := by ring
  have h1exp : ‖(1 : ℂ)‖ ≤ Real.exp (D.natAbs : ℝ) := by
    rw [norm_one]
    exact Real.one_le_exp (by positivity)
  have hcontL : ∀ z, ContDiffAt ℂ ω (Lc : (Fin p → ℂ) → ι → ℂ) z := fun z =>
    Lc.contDiff.contDiffAt
  have hL0 : Lc 0 = 0 := map_zero Lc
  have htend0 : Tendsto (Lc : (Fin p → ℂ) → ι → ℂ) (𝓝 0) (𝓝 0) :=
    Lc.continuous.tendsto' 0 0 hL0
  -- the data
  let Dt : SatzData K p Nn :=
    { φ₀ := φ₀
      gen := fun k i => map (Int.castRingHom (𝓞 K)) (rename eσ.symm (Q (eι k) (eσ i)))
      f := fun i z => D * A.f (eσ i) (Lc z)
      a := fun i => ai (eσ i)
      idx := fun j => eσ.symm (A.idx (eo j))
      Θ := fun z => 1 * A.Θ (Lc z)
      Ψ := fun j z => D * A.Ψ (eo j) (Lc z)
      per := fun l => Linv (A.per (eι l))
      cf := fun k l => τ * A.cf (eι k) (eι l)
      η := fun l j => ηi (eι l) (eo j)
      cg := (A.cg + D.natAbs) * Tn ^ A.ϱ
      ϱ := A.ϱ
      hf := fun i => by
        have h : ContDiffAt ℂ ω (A.f (eσ i)) (Lc 0) := by
          rw [hL0]
          exact A.hf _
        exact contDiffAt_const.mul (h.comp 0 (hcontL 0))
      hode := fun k i => by
        have h1 := htend0.eventually (A.hode (eι k) (eσ i))
        have h2 := htend0.eventually (eventually_contDiffAt (A.hf (eσ i)))
        filter_upwards [h1, h2] with z hz1 hz2
        rw [dd_comp_clm Lc (differentiableAt_of hz2), hLstd]
        have h3 : dd (τ • Pi.single (eι k) 1) (A.f (eσ i)) (Lc z)
            = τ * dd (Pi.single (eι k) 1) (A.f (eσ i)) (Lc z) := by
          simp only [dd, map_smul, smul_eq_mul]
        rw [h3, hz1]
        simp only [ev]
        rw [eval₂_map, hemb, eval₂_rename]
        have h4 : ((fun m => (D : ℂ) * A.f (eσ m) (Lc z)) ∘ eσ.symm)
            = fun i => (D : ℂ) * A.f i (Lc z) := by
          funext i
          simp
        rw [h4, hQ, hτdef]
        ring
      ha := fun i => by
        rw [hai, hL0]
      hΘ := fun z => contDiffAt_const.mul ((A.hΘ (Lc z)).comp z (hcontL z))
      hΨ := fun j z => contDiffAt_const.mul ((A.hΨ (eo j) (Lc z)).comp z (hcontL z))
      hΘ0 := fun g => by
        rw [one_mul, hgrid]
        exact A.hΘ0 _
      hgerm := fun j => by
        filter_upwards [htend0.eventually (A.hgerm (eo j))] with z hz
        simp only [Equiv.apply_symm_apply, one_mul]
        rw [← hz]
        ring
      hper := fun l j g => by
        have ht : Tendsto (Lc : (Fin p → ℂ) → ι → ℂ)
            (𝓝 (gridPt (fun l => Linv (A.per (eι l))) g))
            (𝓝 (∑ l, ((g (eι.symm l) : ℕ) : ℂ) • A.per l)) :=
          Lc.continuous.tendsto' _ _ (hgrid g)
        filter_upwards [ht.eventually (A.hper (eι l) (eo j) fun l => g (eι.symm l))] with z hz
        simp only [one_mul]
        rw [map_add, hLinv, mul_div_assoc, hz, hηi, mul_div_assoc]
        ring
      hcf := fun k => by
        funext k'
        have h := congrFun (A.hcf (eι k)) (eι k')
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          eι.injective.eq_iff] at h
        simp only [stdB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [h, ← Equiv.sum_comp eι]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Linv]
        field_simp
      hgrowΘ := fun z => hgrow 1 A.Θ h1exp A.hgrowΘ z
      hgrowΨ := fun j z => hgrow D (A.Ψ (eo j)) hDn (A.hgrowΨ (eo j)) z
      hindep := fun P hP hev => by
        obtain ⟨P', hP'def⟩ : ∃ P' : MvPolynomial (Option ι) ℂ,
            P' = eval₂ (C.comp (intEmb φ₀)) (fun j => C (D : ℂ) * X (eo j)) P := ⟨_, rfl⟩
        have heval : ∀ y : Option ι → ℂ,
            eval y P' = eval₂ (intEmb φ₀) (fun j => (D : ℂ) * y (eo j)) P := fun y => by
          rw [hP'def, eval₂_comp_left (eval y)]
          congr 1
          · ext x
            simp
          · funext j
            simp
        have hP'0 : P' ≠ 0 := by
          intro h0
          apply hP
          apply map_injective (intEmb φ₀) hinj
          rw [map_zero]
          refine MvPolynomial.funext fun w => ?_
          rw [eval_map, map_zero]
          have := heval fun o => w (eo.symm o) / D
          rw [h0, map_zero] at this
          rw [this]
          congr 1
          funext j
          rw [Equiv.symm_apply_apply]
          field_simp
        refine A.hindep P' hP'0 ?_
        have ht : Tendsto Linv (𝓝 0) (𝓝 0) := hLinvc.tendsto' 0 0 hLinv0
        filter_upwards [ht.eventually hev] with z hz
        rw [heval, ← hz]
        congr 1
        funext j
        simp only [one_mul, hLinv]
        ring }
  exact Dt.contradiction

/-- **The transcendence core for systems with algebraic values**: the data do not exist. -/
theorem contradiction [Nonempty ι] (A : SatzAlg ι σ) : False := by
  classical
  obtain ⟨vals, hvalsdef⟩ : ∃ vals : σ ⊕ (ι × Option ι) → ℂ,
      vals = Sum.elim (fun i => A.f i 0) fun lj => A.η lj.1 lj.2 := ⟨_, rfl⟩
  have h1 : ∀ i, vals (Sum.inl i) = A.f i 0 := fun i => by rw [hvalsdef]; rfl
  have h2 : ∀ l j, vals (Sum.inr (l, j)) = A.η l j := fun l j => by rw [hvalsdef]; rfl
  have hvals : ∀ x ∈ Set.range vals, IsIntegral ℚ x := by
    rintro _ ⟨a, rfl⟩
    rw [hvalsdef]
    rcases a with i | ⟨l, j⟩
    · exact (A.ha i).isIntegral
    · exact (A.hη l j).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range vals)) :=
    IntermediateField.finiteDimensional_adjoin hvals
  have : NumberField (IntermediateField.adjoin ℚ (Set.range vals)) :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hmem : ∀ a, vals a ∈ IntermediateField.adjoin ℚ (Set.range vals) := fun a =>
    IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩
  refine A.contradiction_of_field
    (algebraMap (IntermediateField.adjoin ℚ (Set.range vals)) ℂ)
    (fun i => ⟨vals (Sum.inl i), hmem _⟩) (fun i => ?_)
    (fun l j => ⟨vals (Sum.inr (l, j)), hmem _⟩) (fun l j => ?_)
  · exact h1 i
  · exact h2 l j

end SatzAlg

end Azurite.SchneiderBeta
