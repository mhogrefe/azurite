/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/PolyAction/Basic.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Shared.PolyAction.Coords
public import Azurite.Theory.Schanuel.Drive.AGL
public import Azurite.Theory.Schanuel.Shared.MvPolynomial.Support

set_option linter.all false -- as in the upstream build

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

/-- Value of a monomial. -/
def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)

lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl

lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)

@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]

lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]

lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]

lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    aeval f (monomial m c) = C c * monoEval m f :=
  aeval_monomial f m c

lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    aeval (R := R) f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]

lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_monomial, fun i => (hne i).symm, hz]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl

lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]

lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply, eq_comm]

/-- Closure condition: the new monomials are supported on the given list of old ones.
For injective indexing, this is enough for the substitution matrix to compose
and act on evaluation vectors. -/
def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp

variable {out inp f}

lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (aeval f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => aeval g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm

lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => aeval g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j

lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl

lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl

lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    aeval g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i

lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    aeval (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]

@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]

lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]

lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]

@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, coeff]

@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, coeff, coeff_X, coeff_C, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]

lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : m = 0
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp [affine, coeff, coeff_X, coeff_C, hz, fun j => (hs j).symm] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]

lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp

end affine

lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))

lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m

lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)

lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl

@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]

lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]

lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]

lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]

lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp

lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff, eq_comm]

lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h

end affMat

section Weight

lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h

variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)

lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h

lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)

variable [Preorder W] [IsOrderedAddMonoid W]

lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h

lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)

lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h

lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h

end Weight

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/

namespace OAI.NumberTheory.Transcendence.AGL

open Matrix PolyAction

variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)

/-- Representation on monomials of degree ≤ d (evaluation-column convention). -/
def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }

lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl

open MvPolynomial (aeval X)

end OAI.NumberTheory.Transcendence.AGL
