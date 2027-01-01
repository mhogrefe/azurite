/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Places/TensorPowers.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.OrbitHull
import Azurite.Theory.Schanuel.Groups.Affine.Locus
import Azurite.Theory.Schanuel.Exponential.CM.Basis
import Azurite.Theory.Schanuel.Arith.Place.Budget
public import Azurite.Theory.Schanuel.Schanuel.Places.OrbitSpan
import Azurite.Theory.Schanuel.Tensor.Dual.Symmetric

set_option linter.all false -- as in the upstream build

section

/-!
# Separating embeddings

Pairing an integral basis with its scaled trace-dual basis detects when two embeddings agree on
a finite extension of ℚ. For a finite tuple of complex numbers we use a field of definition of
its algebraic locus.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

open Groups Module

@[expose] public section

structure Tags where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  emit : J → ℂ
  read : J → ℂ
  emit_int : ∀ j, IsIntegral ℤ (emit j)
  read_int : ∀ j, IsIntegral ℤ (read j)
  bounded : ∃ C : ℝ, ∀ (σ : Arch) (j : J), ‖σ (emit j)‖ ≤ C
  d : ℕ
  dpos : 0 < d
  diagonal : read ⬝ᵥ emit = d
  choices : ∀ σ τ : Arch, (σ ∘ read) ⬝ᵥ (τ ∘ emit) ≠ 0 →
    (σ ∘ read) ⬝ᵥ (τ ∘ emit) = d

attribute [instance] Tags.fin Tags.ne

def Tags.Pair (t : Tags) (σ τ : Arch) : Prop :=
  (σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit) ≠ 0

end

open NumberField

lemma of_field (E : Type) [Field E] [NumberField E] (i : E →+* ℂ) :
    ∃ t : Tags, ∀ σ τ : Arch, t.Pair σ τ → ∀ x, σ (i x) = τ (i x) := by
  classical
  let J := Free.ChooseBasisIndex ℤ (RingOfIntegers E)
  let b : Basis J ℚ E := integralBasis E
  obtain ⟨d,dp,-,bd⟩ := Arith.Place.exists_denominator b.traceDual (Set.finite_range _)
  let read j := i (d * b.traceDual j)
  let emit := i ∘ b
  let ext (σ : Arch) := σ.toRingEquiv.toRingHom.comp i
  have e (σ τ : Arch) : (σ ∘ read) ⬝ᵥ (τ ∘ emit) =
      if ext τ = ext σ then (d:ℂ) else 0 := by
    have h : σ ∘ read = (d:ℂ) • (ext σ ∘ b.traceDual) := by
      funext j; simp [read, ext]
    rw [h, show τ ∘ emit = ext τ ∘ b from rfl, smul_dotProduct,
      Exponential.dotProduct_embeddings_traceDual]
    split <;> simp
  have glue (σ τ : Arch) (h : (σ ∘ read) ⬝ᵥ (τ ∘ emit) ≠ 0) :
      ext τ = ext σ :=
    by_contradiction fun ne => h ((e σ τ).trans (ite_eq_right ne))
  refine ⟨{
    J := J
    emit := emit
    read := read
    emit_int := ?_
    read_int := fun j => (bd j).map i.toIntAlgHom
    bounded := ?_
    d := d
    dpos := dp
    diagonal := (e 1 1).trans (ite_eq_left rfl)
    choices := fun σ τ h => (e σ τ).trans (ite_eq_left (glue σ τ h)) },
    fun σ τ h x => DFunLike.congr_fun (glue σ τ h).symm x⟩
  · intro j
    have int : IsIntegral ℤ (b j) := by
      rw [show b j = _ from integralBasis_apply E j]
      exact ((RingOfIntegers.basis E) j).property
    exact int.map i.toIntAlgHom
  · obtain ⟨C,h⟩ := (Set.finite_range
      (fun p : (E →+* ℂ) × J => ‖p.1 (b p.2)‖)).bddAbove
    exact ⟨C, fun σ j => h ⟨(ext σ,j),rfl⟩⟩

open MvPolynomial in
/-- Twisting coefficients by `k` intertwines evaluation at `x` and at `k ∘ x`. -/
private lemma aeval_map_restrict (k : Arch) (x : X → ℂ) (P : MvPolynomial X qbar) :
    aeval (k ∘ x) (map ((k.restrictNormal qbar : qbar ≃ₐ[ℚ] qbar) : qbar →+* qbar) P) =
      k (aeval x P) := by
  change _ = (k : ℂ →+* ℂ) _
  rw [aeval_def, eval₂_map, aeval_def, eval₂_comp_left]
  congr 1
  ext c
  exact AlgEquiv.restrictNormal_commutes k qbar c

open MvPolynomial in
/-- An ideal spanned by polynomials whose coefficients are fixed by `f` is stable under `f`. -/
private lemma map_mem_span {S : Finset (MvPolynomial X qbar)} (f : qbar ≃ₐ[ℚ] qbar)
    (hf : ∀ Q ∈ S, ∀ m ∈ Q.support, f (Q.coeff m) = Q.coeff m) {P : MvPolynomial X qbar}
    (hP : P ∈ Ideal.span (S : Set (MvPolynomial X qbar))) :
    MvPolynomial.map (f : qbar →+* qbar) P ∈ Ideal.span (S : Set (MvPolynomial X qbar)) := by
  have fixed (Q) (hQ : Q ∈ S) : MvPolynomial.map (f : qbar →+* qbar) Q = Q := by
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [coeff_map]
    by_cases hm : m ∈ Q.support
    · exact hf Q hQ m hm
    · rw [notMem_support_iff.mp hm, map_zero]
  have e : Ideal.map (MvPolynomial.map (f : qbar →+* qbar))
      (Ideal.span (S : Set (MvPolynomial X qbar))) = Ideal.span (S : Set (MvPolynomial X qbar)) := by
    rw [Ideal.map_span]
    congr 1
    ext Q
    exact ⟨by rintro ⟨Q, hQ, rfl⟩; rwa [fixed Q hQ], fun hQ => ⟨Q, hQ, fixed Q hQ⟩⟩
  rw [← e]
  exact Ideal.mem_map_of_mem _ hP

open MvPolynomial in
/-- If the coefficients of generators of the ideal of `x` over Qbar are fixed by `k`,
then `x` and `k ∘ x` have the same ideal. -/
private lemma ker_eq (x : X → ℂ) (k : Arch) {S : Finset (MvPolynomial X qbar)}
    (hS : Ideal.span (S : Set (MvPolynomial X qbar)) = RingHom.ker (aeval (R := qbar) x).toRingHom)
    (hk : ∀ Q ∈ S, ∀ m ∈ Q.support, k (Q.coeff m) = Q.coeff m) :
    RingHom.ker (aeval (R := qbar) x).toRingHom = RingHom.ker (aeval (R := qbar) (k ∘ x)).toRingHom := by
  let κ := k.restrictNormal qbar
  have fixκ (Q) (hQ : Q ∈ S) (m) (hm : m ∈ Q.support) : κ (Q.coeff m) = Q.coeff m :=
    Subtype.ext ((AlgEquiv.restrictNormal_commutes k qbar _).trans (hk Q hQ m hm))
  have inv (P : MvPolynomial X qbar) : MvPolynomial.map (κ : qbar →+* qbar)
      (MvPolynomial.map (κ.symm : qbar →+* qbar) P) = P := by
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [coeff_map, coeff_map]
    exact κ.apply_symm_apply _
  ext P
  change _ ↔ aeval (k ∘ x) P = 0
  conv_rhs => rw [← inv P, aeval_map_restrict, map_eq_zero_iff _ k.injective]
  change _ ↔ MvPolynomial.map (κ.symm : qbar →+* qbar) P ∈ RingHom.ker (aeval (R := qbar) x).toRingHom
  rw [← hS]
  refine ⟨map_mem_span κ.symm fun Q hQ m hm => κ.symm_apply_eq.mpr (fixκ Q hQ m hm).symm,
    fun hP => ?_⟩
  rw [← inv P]
  exact map_mem_span κ fixκ hP

open MvPolynomial in
/-- Two finite tuples with the same ideal over K are conjugate over K. -/
private lemma exists_algEquiv_of_ker {K : Type} [Field K] [Algebra K ℂ] [Finite X]
    (x y : X → ℂ) (ker : RingHom.ker (aeval (R := K) x).toRingHom = RingHom.ker (aeval (R := K) y).toRingHom) :
    ∃ g : ℂ ≃ₐ[K] ℂ, ∀ i, g (x i) = y i := by
  let A := MvPolynomial X K ⧸ RingHom.ker (aeval (R := K) x).toRingHom
  have : Algebra.FiniteType K A := .of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
  let f₂ : A →ₐ[K] ℂ := (Ideal.kerLiftAlg (aeval (R := K) y)).comp
    (Ideal.quotientEquivAlgOfEq K ker).toAlgHom
  have i₂ : Function.Injective f₂ := (Ideal.kerLiftAlg_injective (aeval (R := K) y)).comp
    (Ideal.quotientEquivAlgOfEq K ker).injective
  obtain ⟨g, hg⟩ := conjugate_embeddings (Ideal.kerLiftAlg_injective (aeval (R := K) x)) i₂
  refine ⟨g, fun i => ?_⟩
  have h := hg (Ideal.Quotient.mk _ (MvPolynomial.X i))
  rw [Ideal.kerLiftAlg_mk, aeval_X] at h
  change g (x i) = Ideal.kerLiftAlg (aeval (R := K) y)
    (Ideal.quotientEquivAlgOfEq K ker (Ideal.Quotient.mk _ (MvPolynomial.X i))) at h
  exact h.trans (aeval_X y i)

/-- On the given tuple, τ can be replaced by σ after an element of
Aut(ℂ/Qbar), as long as tags at σ and τ pair nontrivially. -/
public theorem tagged [Finite X] (x : X → ℂ) :
    ∃ t : Tags, ∀ σ τ : Arch, t.Pair σ τ →
      ∃ g : Arch, Fix g ∧ ∀ i, σ (g (x i)) = τ (x i) := by
  classical
  obtain ⟨S, hS⟩ : (RingHom.ker (MvPolynomial.aeval (R := qbar) x).toRingHom).FG :=
    IsNoetherian.noetherian _
  let C : Set ℂ := ⋃ P ∈ S, (fun m => (P.coeff m : ℂ)) '' P.support
  have : Finite C := (S.finite_toSet.biUnion fun P _ => P.support.finite_toSet.image _).to_subtype
  let E := IntermediateField.adjoin ℚ C
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun z hz => by
    obtain ⟨P, -, m, -, rfl⟩ := Set.mem_iUnion₂.mp hz
    exact (mem_algebraicClosure_iff.mp (P.coeff m).2).isIntegral
  let := NumberField.of_module_finite ℚ E
  obtain ⟨t,tag⟩ := of_field E (algebraMap E ℂ)
  refine ⟨t, fun σ τ h => ?_⟩
  obtain ⟨g, gx⟩ := exists_algEquiv_of_ker x _ <| ker_eq x (τ.trans σ.symm) hS fun Q hQ m hm =>
    (σ.symm_apply_eq).mpr (tag σ τ h ⟨_, IntermediateField.subset_adjoin _ _
      (Set.mem_iUnion₂.mpr ⟨Q, hQ, m, hm, rfl⟩)⟩).symm
  exact ⟨g.restrictScalars ℚ, fun z hz => g.commutes ⟨z, hz⟩,
    fun i => σ.eq_symm_apply.mp (gx i)⟩

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
end

end

/-!
# Integral spanning families for tensor powers

When the budget exceeds the mean cost, sufficiently high powers lie in the span of integral
tensors with short representations at every conjugate. These representations respect the pairing
of embeddings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
open Arith Bornology

public structure Packed (t : Tags) (x : X → ℂ) (f : Arch → ℝ)
    (n : ℕ) (b ε : ℝ) (y : (Fin n → X) → ℂ) : Prop where
  integral : ∀ w, IsIntegral ℤ (y w)
  rep (σ : Arch) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K), Fintype.card K ≤ Real.exp (n * ε) ∧
      ∃ (τ : K → Arch) (c : K → ℂ),
        (∀ k, c k ≠ 0 → t.Pair σ (τ k) ∧ ‖c k‖ ≤ Real.exp (n * (b - f (τ k)))) ∧
        σ ∘ y = ∑ k, c k • tpow (τ k ∘ x) n

variable (t : Tags) (n : ℕ) (x : X → ℂ)
variable [Nonempty X]

abbrev Shelf (t : Tags) (X : Type) (n : ℕ) := t.J × (X → Fin (n+1))

def batch (t : Tags) (x : X → ℂ) (n : ℕ) (i : Shelf t X n) :=
  t.emit i.1 * tpow x n (Function.invFun wordType i.2)

lemma batch_word (j : t.J) (w : Fin n → X) :
    batch t x n (j, wordType w) = t.emit j * tpow x n w := by
  obtain ⟨_,eq⟩ := (isSymmetric_tpow x n).factor
  simp only [batch,eq, Function.comp_apply, Function.apply_invFun_apply]

def unpack (t : Tags) (σ : Arch) : (Shelf t X n → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun g w := ∑ j, σ (t.read j) * g (j, wordType w)
  map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm]

lemma unpack_batch (σ τ : Arch) :
    unpack n t σ (τ ∘ batch t x n) =
      ((σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit)) • tpow (τ ∘ x) n := by
  ext
  simp [unpack,batch_word,dotProduct,Finset.sum_mul,mul_assoc]

variable [Fintype X] {f : Arch → ℝ} {a b ε : ℝ}
open scoped Classical

lemma of_short {g : Shelf t X n → ℂ} (hg : ∀ i, IsIntegral ℤ (g i))
    (hs : ∀ σ : Arch, Short (Set.range (atom (batch t x n)
      (fun τ => n * (f τ - a)))) (σ ∘ g))
    (card : (Fintype.card (Shelf t X n) : ℝ) + 1 ≤ Real.exp (n * ε))
    (slack : 2 * (t.d:ℝ) ≤ Real.exp (n * (b-a))) :
    Packed t x f n b ε (unpack n t 1 g) := by
  refine ⟨fun w => IsIntegral.sum _ (fun j _ => (t.read_int j).mul (hg (j,wordType w))), ?_⟩
  intro σ
  obtain ⟨K,_,_,hk,v,c,hv,hc,r⟩ := hs σ
  choose τ hτ using hv
  let mult k := (σ ∘ t.read) ⬝ᵥ (τ k ∘ t.emit)
  refine ⟨K, inferInstance, inferInstance, (le_trans (by exact_mod_cast hk) card),
    τ, fun k => c k * mult k * Real.exp (-(n * (f (τ k) - a))), ?_, ?_⟩
  · intro k h
    have p := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    refine ⟨p, ?_⟩
    dsimp only
    rw [show mult k = _ from t.choices _ _ p, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [show (n:ℝ) * (b - f (τ k)) = n * (b-a) + -(n * (f (τ k)-a)) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hc k) (Nat.cast_nonneg _)).trans slack) (Real.exp_pos _).le
  · rw [show σ ∘ unpack n t 1 g = unpack n t σ (σ ∘ g) by ext; simp [unpack],
      ← r, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hτ k, atom, map_smul, map_smul, unpack_batch, smul_smul,
      smul_smul, mul_right_comm (c k)]

lemma batch_size (w : Place) (i : Shelf t X n) :
    w.abv (batch t x n i) ≤ w.abv (t.emit i.1) * Real.exp (n * w.lmax x) := by
  rw [batch, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ (w.abv.nonneg _)
  rw [tpow_apply, map_prod]
  simpa [Real.exp_natCast_mul] using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun k _ => w.abv.nonneg (x (Function.invFun wordType i.2 k)))
    (fun _ _ => w.le_exp_lmax ..)

lemma batch_bounded (a : ℝ) (h : ∀ σ, (Place.arch σ).lmax x ≤ f σ) :
    IsBounded (Set.range (atom (batch t x n) (fun σ => n * (f σ - a)))) := by
  obtain ⟨C,hC⟩ := t.bounded
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Classical.arbitrary _))
  refine isBounded_iff_forall_norm_le.mpr ⟨C * Real.exp (n * a), ?_⟩
  rintro _ ⟨σ,rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  rw [atom, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (batch_size t n x (Place.arch σ) i)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul (hC ..) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hc
  linarith only [mul_le_mul_of_nonneg_left (h σ) (Nat.cast_nonneg (α := ℝ) n)]

omit [Nonempty X] in
lemma small_shelf (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      200 * ((Fintype.card (Shelf t X n) : ℝ)+1)^4 ≤ Real.exp (n*ε) := by
  have pos : 0 < ε / Real.log 2 := by positivity
  filter_upwards [eventually_poly_le (1 + (1 + Fintype.card X)*4) pos,
    eventually_ge_atTop 200, eventually_ge_atTop (Fintype.card t.J)] with n hn h1 h2
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← mul_assoc,
    mul_div_cancel₀ _ (by positivity : Real.log 2 ≠ 0), mul_comm ε] at hn
  simp only [Shelf, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  refine le_trans ?_ hn
  norm_cast
  rw [pow_add, pow_one, pow_mul, pow_add, pow_one]
  refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ?_ _)
  rw [add_mul, one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h2) (Nat.one_le_pow _ _ (by omega))

public theorem packed_span [TransferLaws] (μ : Law)
    (sym : ∀ σ, f (mirror σ) = f σ) (hf : ArchLogBounded f)
    (lower : ∀ σ, (Place.arch σ).lmax x ≤ f σ) (he : 0 < ε)
    (budget : μ.arch f + μ.fin (fun w => (Place.fin w).lmax x) < b) :
    ∀ᶠ n : ℕ in atTop,
      tpow x n ∈ Submodule.span ℂ {y | Packed t x f n b ε y} := by
  obtain ⟨a,ha,ab⟩ := exists_between budget
  obtain ⟨η,hη,hηa⟩ := exists_between (sub_pos.mpr ha)
  have tend : Tendsto (fun n : ℕ => Real.exp (n * (b-a))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr ab))
  filter_upwards [eventually_gt_atTop 0, tend.eventually (eventually_ge_atTop (2 * (t.d:ℝ))),
    small_shelf (X := X) t he, small_shelf (X := X) t hη]
    with n hp slack small room
  have raw := orbit_span μ (batch t x n)
    (F := fun σ => n * (f σ - a))
    (G := fun w => n * (Place.fin w).lmax x)
    (fun σ => by rw [sym])
    (batch_bounded t n x a lower)
    (fun w i => (batch_size t n x (Place.fin w) i).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le
        (abv_le_one_of_isIntegral w.nonarch (t.emit_int _))))
    ((hf.sub (ArchLogBounded.const a)).const_mul _) ((LogBoundedOn.lmax x).const_mul _) room
    (by
      rw [mean_const_mul, mean_const_mul, mean_sub, μ.arch_const, ← mul_add, ← mul_add]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith only [hηa]))
  have e : unpack n t 1 (batch t x n) = (t.d:ℂ) • tpow x n := by
    simpa [Function.comp_def, t.diagonal] using unpack_batch t n x 1 1
  apply (Submodule.smul_mem_iff _ (s := (t.d:ℂ)) (by exact_mod_cast t.dpos.ne')).mp
  rw [← e]
  refine (Submodule.span_le (p := Submodule.comap (unpack n t 1)
    (Submodule.span ℂ {y | Packed t x f n b ε y}))).mpr ?_ raw
  rintro g ⟨hg,hs⟩
  refine Submodule.subset_span (of_short t n x hg hs ?_ slack)
  exact (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide : 4 ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 200)).trans small)

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
