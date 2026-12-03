/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Chudnovsky.Derivation

@[expose] public section

/-!
# Sizes of polynomials under several derivations

`docs/schneider_beta_plan.md`, part T.  For a commutative ring `R` with a homomorphism
`φ : R → ℂ` (an embedding of the ring of integers of a number field):

* `pl1 φ P`: the sum of the `‖φ c‖` over the coefficients `c` of `P`; subadditive and
  submultiplicative.
* `Dw gen u`: the composition, along the word `u`, of the derivations of `R[X_i]` with
  `X_i ↦ gen k i` (head first), as a linear map.
* `totalDegree_Dw_le`, **`pl1_Dw_le`**: degree and size after a word of derivations.
* `norm_eval_le`: the size of a value.
-/

namespace Azurite.SchneiderBeta

open MvPolynomial Azurite.Chudnovsky

variable {σ : Type*} {R : Type*} [CommRing R] (φ : R →+* ℂ)

/-- The sum of the absolute values of the images of the coefficients. -/
noncomputable def pl1 (p : MvPolynomial σ R) : ℝ := ∑ s ∈ p.support, ‖φ (p.coeff s)‖

theorem pl1_nonneg (p : MvPolynomial σ R) : 0 ≤ pl1 φ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem pl1_eq_sum_of_subset {p : MvPolynomial σ R} {S : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ S) : pl1 φ p = ∑ s ∈ S, ‖φ (p.coeff s)‖ := by
  refine Finset.sum_subset h fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs]
  simp

theorem pl1_add_le (p q : MvPolynomial σ R) : pl1 φ (p + q) ≤ pl1 φ p + pl1 φ q := by
  classical
  rw [pl1_eq_sum_of_subset φ (MvPolynomial.support_add (p := p) (q := q)),
    pl1_eq_sum_of_subset φ (Finset.subset_union_left (s₂ := q.support)),
    pl1_eq_sum_of_subset φ (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  exact norm_add_le _ _

theorem pl1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    pl1 φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pl1 φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pl1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pl1_add_le φ _ _).trans (add_le_add le_rfl ih)

theorem pl1_monomial_le (s : σ →₀ ℕ) (a : R) : pl1 φ (monomial s a) ≤ ‖φ a‖ := by
  classical
  by_cases ha : a = 0
  · simp [ha, pl1]
  · simp [pl1, support_monomial, ha]

theorem pl1_mul_le (p q : MvPolynomial σ R) : pl1 φ (p * q) ≤ pl1 φ p * pl1 φ q := by
  classical
  calc pl1 φ (p * q)
      = pl1 φ (∑ s ∈ p.support, ∑ t ∈ q.support,
          monomial (s + t) (p.coeff s * q.coeff t)) := by
        conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
        simp only [monomial_mul_monomial]
    _ ≤ ∑ s ∈ p.support, ∑ t ∈ q.support, ‖φ (p.coeff s)‖ * ‖φ (q.coeff t)‖ := by
        refine (pl1_sum_le φ _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (pl1_sum_le φ _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (pl1_monomial_le φ _ _).trans (le_of_eq ?_)
        rw [map_mul, norm_mul]
    _ = pl1 φ p * pl1 φ q := by rw [pl1, pl1, Finset.sum_mul_sum]

theorem pl1_C_le (a : R) : pl1 φ (C a : MvPolynomial σ R) ≤ ‖φ a‖ := pl1_monomial_le φ 0 a

theorem pl1_one_le : pl1 φ (1 : MvPolynomial σ R) ≤ 1 := by
  have := pl1_C_le (σ := σ) φ 1
  simpa using this

theorem pl1_X_le (i : σ) : pl1 φ (X i : MvPolynomial σ R) ≤ 1 := by
  have := pl1_monomial_le φ (Finsupp.single i 1) (1 : R)
  simpa [X] using this

theorem pl1_smul_le (a : R) (p : MvPolynomial σ R) : pl1 φ (a • p) ≤ ‖φ a‖ * pl1 φ p := by
  rw [← C_mul']
  exact (pl1_mul_le φ _ _).trans (mul_le_mul_of_nonneg_right (pl1_C_le φ a) (pl1_nonneg φ p))

theorem pl1_pow_le (p : MvPolynomial σ R) {B : ℝ} (hB : pl1 φ p ≤ B) (n : ℕ) :
    pl1 φ (p ^ n) ≤ B ^ n := by
  have hB0 : 0 ≤ B := (pl1_nonneg φ p).trans hB
  induction n with
  | zero => simpa using pl1_one_le φ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (pl1_mul_le φ _ _).trans (mul_le_mul ih hB (pl1_nonneg φ p) (pow_nonneg hB0 n))

theorem pl1_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    pl1 φ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, pl1 φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pl1_one_le φ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (pl1_mul_le φ _ _).trans (mul_le_mul_of_nonneg_left ih (pl1_nonneg φ _))

/-! ### One derivation -/

section Derivation

variable (f : σ → MvPolynomial σ R)

theorem totalDegree_mkDerivation_le' {e : ℕ} (hf : ∀ i, (f i).totalDegree ≤ e + 1)
    (p : MvPolynomial σ R) : (mkDerivation R f p).totalDegree ≤ p.totalDegree + e := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [mkDerivation_monomial]
  refine (totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (monomial (s - Finsupp.single i 1) ((s i : ℕ) : R)).totalDegree
      ≤ mdeg (s - Finsupp.single i 1) := totalDegree_monomial_le _ _
  have h2 := mdeg_sub_single hi
  have h3 : mdeg s ≤ p.totalDegree := le_totalDegree hs
  have h4 := hf i
  omega

theorem pl1_mkDerivation_le {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, pl1 φ (f i) ≤ K)
    (p : MvPolynomial σ R) : pl1 φ (mkDerivation R f p) ≤ K * p.totalDegree * pl1 φ p := by
  classical
  have hmono : ∀ s ∈ p.support, pl1 φ (mkDerivation R f (monomial s (p.coeff s)))
      ≤ K * p.totalDegree * ‖φ (p.coeff s)‖ := by
    intro s hs
    rw [mkDerivation_monomial]
    refine (pl1_smul_le φ _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Finsupp.sum]
    refine (pl1_sum_le φ _ _).trans ?_
    have hterm : ∀ i ∈ s.support,
        pl1 φ (monomial (s - Finsupp.single i 1) ((s i : ℕ) : R) • f i) ≤ K * (s i : ℕ) := by
      intro i _
      rw [smul_eq_mul, mul_comm K]
      refine (pl1_mul_le φ _ _).trans (mul_le_mul ?_ (hf i) (pl1_nonneg φ _) (by positivity))
      refine (pl1_monomial_le φ _ _).trans (le_of_eq ?_)
      rw [map_natCast, Complex.norm_natCast]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have h3 : mdeg s ≤ p.totalDegree := le_totalDegree hs
    unfold mdeg at h3
    rw [Finsupp.sum] at h3
    exact_mod_cast h3
  conv_lhs => rw [p.as_sum, map_sum]
  refine (pl1_sum_le φ _ _).trans ((Finset.sum_le_sum hmono).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, pl1]

end Derivation

/-! ### Words of derivations -/

variable {κ : Type*} (gen : κ → σ → MvPolynomial σ R)

/-- The composition of the derivations `X_i ↦ gen k i` along a word, head first. -/
noncomputable def Dw : List κ → (MvPolynomial σ R →ₗ[R] MvPolynomial σ R)
  | [] => LinearMap.id
  | k :: u => (Dw u).comp (mkDerivation R (gen k) : Derivation R _ _).toLinearMap

@[simp] theorem Dw_nil (P : MvPolynomial σ R) : Dw gen [] P = P := rfl

@[simp] theorem Dw_cons (k : κ) (u : List κ) (P : MvPolynomial σ R) :
    Dw gen (k :: u) P = Dw gen u (mkDerivation R (gen k) P) := rfl

theorem totalDegree_Dw_le {e : ℕ} (he : ∀ k i, (gen k i).totalDegree ≤ e + 1) (u : List κ) :
    ∀ P : MvPolynomial σ R, (Dw gen u P).totalDegree ≤ P.totalDegree + e * u.length := by
  induction u with
  | nil => intro P; simp
  | cons k u ih =>
    intro P
    rw [Dw_cons, List.length_cons]
    have h1 := ih (mkDerivation R (gen k) P)
    have h2 := totalDegree_mkDerivation_le' (gen k) (he k) P
    have : e * (u.length + 1) = e * u.length + e := by ring
    omega

/-- **The size after a word of derivations.** -/
theorem pl1_Dw_le {K : ℝ} (hK : 0 ≤ K) (hf : ∀ k i, pl1 φ (gen k i) ≤ K) {e : ℕ}
    (he : ∀ k i, (gen k i).totalDegree ≤ e + 1) (u : List κ) :
    ∀ (P : MvPolynomial σ R) {d : ℕ}, P.totalDegree ≤ d →
      pl1 φ (Dw gen u P) ≤ (K * (d + e * u.length : ℕ)) ^ u.length * pl1 φ P := by
  induction u with
  | nil => intro P d _; simp
  | cons k u ih =>
    intro P d hd
    rw [Dw_cons, List.length_cons]
    have hd' : (mkDerivation R (gen k) P).totalDegree ≤ d + e :=
      (totalDegree_mkDerivation_le' (gen k) (he k) P).trans (by omega)
    have h1 := ih (mkDerivation R (gen k) P) hd'
    have h2 := pl1_mkDerivation_le φ (gen k) hK (hf k) P
    have heq : d + e + e * u.length = d + e * (u.length + 1) := by ring
    rw [heq] at h1
    have h3 : K * (P.totalDegree : ℝ) ≤ K * (d + e * (u.length + 1) : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hd.trans (Nat.le_add_right _ _)) hK
    calc pl1 φ (Dw gen u (mkDerivation R (gen k) P))
        ≤ (K * (d + e * (u.length + 1) : ℕ)) ^ u.length * pl1 φ (mkDerivation R (gen k) P) := h1
      _ ≤ (K * (d + e * (u.length + 1) : ℕ)) ^ u.length
          * (K * (d + e * (u.length + 1) : ℕ) * pl1 φ P) :=
        mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_right h3 (pl1_nonneg φ P))) (by positivity)
      _ = (K * (d + e * (u.length + 1) : ℕ)) ^ (u.length + 1) * pl1 φ P := by ring

/-! ### Values -/

theorem norm_eval_le [Fintype σ] {a : σ → R} {Xb : ℝ} (hX1 : 1 ≤ Xb)
    (ha : ∀ i, ‖φ (a i)‖ ≤ Xb) (P : MvPolynomial σ R) {d : ℕ} (hd : P.totalDegree ≤ d) :
    ‖φ (eval a P)‖ ≤ pl1 φ P * Xb ^ d := by
  rw [eval_eq', map_sum, pl1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  have hdeg : ∑ i, s i ≤ d := by
    have h3 : mdeg s ≤ P.totalDegree := le_totalDegree hs
    have := h3.trans hd
    unfold mdeg at this
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have h2 : ∏ i, ‖φ (a i ^ s i)‖ ≤ Xb ^ d := by
    calc ∏ i, ‖φ (a i ^ s i)‖ ≤ ∏ i, Xb ^ s i :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
            rw [map_pow, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _
      _ = Xb ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ Xb ^ d := pow_le_pow_right₀ hX1 hdeg
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

end Azurite.SchneiderBeta
