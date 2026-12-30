/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Places/OrbitHull.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.AlgebraicClosure
import Azurite.Theory.Schanuel.Shared.DenseNF
import Azurite.Theory.Schanuel.Fields.Automorphism
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.all false -- as in the upstream build

/-!
# Span of the Galois orbit

There is an ultrafilter on automorphisms fixing the algebraic numbers such that the images of
each finite tuple on any member set span its orbit. Algebraic tuples generate this span.

Both facts come from Artin's lemma: conjugates of `ℚ̄`-linearly independent numbers satisfy
no nontrivial complex linear relation. For the ultrafilter, functions `g ↦ ∑ aᵢ g(βᵢ)` on
automorphisms have no zero divisors, by evaluating at a `ℚ̄`-point given by the
Nullstellensatz.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology MvPolynomial Module

variable {X Y : Type}

@[expose] public section

def Fix (g : Arch) : Prop := ∀ z ∈ alpha, g z = z

abbrev Auto := {g : Arch // Fix g}

def orbit (x : X → ℂ) : Set (X → ℂ) :=
  Set.range (fun g : Auto => g.val ∘ x)

def hull (x : X → ℂ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (orbit x)

end

variable {ι : Type}

def one : Auto := ⟨1, fun _ _ => rfl⟩

lemma mem_qbar {z : ℂ} (h : ∀ g : Auto, g.val z = z) : z ∈ qbar :=
  (Fields.fixed_iff_mem qbar z).mp fun σ =>
    h ⟨σ.restrictScalars ℚ, fun w hw => σ.commutes ⟨w, hw⟩⟩

lemma indep {b : ι → ℂ} (hb : LinearIndependent qbar b) (s : Finset ι) (q : ι → qbar)
    (h : ∑ i ∈ s, (q i : ℂ) * b i = 0) : ∀ i ∈ s, q i = 0 :=
  linearIndependent_iff'.mp hb s q h

/-- Artin's lemma: conjugates of `ℚ̄`-linearly independent numbers satisfy no nontrivial
complex linear relation. -/
lemma artin {b : ι → ℂ} (hb : LinearIndependent qbar b) (s : Finset ι) :
    ∀ c : ι → ℂ, (∀ g : Auto, ∑ i ∈ s, c i * g.val (b i) = 0) → ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c h i₀ hi₀
  by_contra ne
  let d : ι → ℂ := fun i => c i / c i₀
  have d₀ : d i₀ = 1 := div_self ne
  have rel : ∀ g : Auto, ∑ i ∈ s, d i * g.val (b i) = 0 := fun g => by
    simp only [d, div_mul_eq_mul_div, ← Finset.sum_div, h g, zero_div]
  have fix : ∀ i ∈ s, ∀ k : Auto, k.val (d i) = d i := by
    intro i hi k
    have rk : ∀ g : Auto, ∑ j ∈ s, k.val (d j) * g.val (b j) = 0 := fun g => by
      have e := congrArg k.val (rel ⟨g.val.trans k.val.symm, fun z hz => by
        rw [AlgEquiv.trans_apply, g.2 z hz, AlgEquiv.symm_apply_eq, k.2 z hz]⟩)
      simpa only [map_sum, map_mul, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
        map_zero] using e
    by_cases hi' : i = i₀
    · rw [hi', d₀, map_one]
    have := ih _ (Finset.erase_ssubset hi₀) (fun j => d j - k.val (d j)) (fun g => by
      rw [Finset.sum_erase _ (by rw [d₀, map_one, sub_self, zero_mul])]
      simp only [sub_mul, Finset.sum_sub_distrib, rel g, rk g, sub_zero]) i
      (Finset.mem_erase.mpr ⟨hi', hi⟩)
    exact (sub_eq_zero.mp this).symm
  let q : ι → qbar := fun i => if hi : i ∈ s then ⟨d i, mem_qbar (fix i hi)⟩ else 0
  have := indep hb s q (by
    rw [← rel one]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [q, hi, one]) i₀ hi₀
  have e := congrArg Subtype.val this
  simp only [q, hi₀, dite_true, d₀] at e
  exact one_ne_zero e

variable (β : Basis ι qbar ℂ)

lemma expand (g : Auto) (a : ℂ) {S : Finset ι} (hS : (β.repr a).support ⊆ S) :
    g.val a = ∑ k ∈ S, (β.repr a k : ℂ) * g.val (β k) := by
  conv_lhs => rw [← β.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum]
  refine (Finset.sum_subset hS fun k _ hk => ?_).trans (Finset.sum_congr rfl fun k _ => ?_)
  · rw [Finsupp.notMem_support_iff.mp hk]
    simp
  · rw [Algebra.smul_def, map_mul]
    exact congrArg (· * _) (g.2 _ (β.repr a k).2)

variable [DecidableEq ι]

/-- The support of all products of pairs of basis vectors from `s` and `t`. -/
def prodSupp (s t : Finset ι) : Finset ι :=
  (s ×ˢ t).biUnion fun p => (β.repr (β p.1 * β p.2)).support

lemma expand_mul (g : Auto) (s t : Finset ι) (a b : ι → ℂ) :
    (∑ i ∈ s, a i * g.val (β i)) * (∑ j ∈ t, b j * g.val (β j)) =
      ∑ k ∈ prodSupp β s t, (∑ i ∈ s, ∑ j ∈ t,
        (β.repr (β i * β j) k : ℂ) * a i * b j) * g.val (β k) := by
  have key (i) (hi : i ∈ s) (j) (hj : j ∈ t) : (a i * g.val (β i)) * (b j * g.val (β j)) =
      ∑ k ∈ prodSupp β s t, (β.repr (β i * β j) k : ℂ) * a i * b j * g.val (β k) := by
    have hS : (β.repr (β i * β j)).support ⊆ prodSupp β s t := fun k hk =>
      Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, hk⟩
    have h := expand β g (β i * β j) hS
    rw [map_mul] at h
    rw [mul_mul_mul_comm, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_mul_sum, Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => key i hi j hj]
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma point {σ : Type} [Finite σ] (z : σ → ℂ) {P : MvPolynomial σ qbar} (hP : aeval z P ≠ 0) :
    ∃ ψ : σ → qbar, (∀ Q : MvPolynomial σ qbar, aeval z Q = 0 → aeval ψ Q = 0) ∧
      aeval ψ P ≠ 0 := by
  by_contra! H
  apply hP
  have := RingHom.ker_isPrime (aeval (R := qbar) z).toRingHom
  have : P ∈ vanishingIdeal qbar (zeroLocus qbar (RingHom.ker (aeval (R := qbar) z).toRingHom)) :=
    fun ψ hψ => H ψ fun Q hQ => hψ Q (RingHom.mem_ker.mpr hQ)
  rwa [IsPrime.vanishingIdeal_zeroLocus, RingHom.mem_ker] at this

/-- Functions `g ↦ ∑ aᵢ g(βᵢ)` on automorphisms have no zero divisors. -/
lemma domain {s t : Finset ι} {a b : ι → ℂ}
    (h : ∀ g : Auto, (∑ i ∈ s, a i * g.val (β i)) * (∑ j ∈ t, b j * g.val (β j)) = 0) :
    (∀ i ∈ s, a i = 0) ∨ ∀ j ∈ t, b j = 0 := by
  classical
  by_contra! hne
  obtain ⟨⟨i₀, hi₀, ha⟩, ⟨j₀, hj₀, hb⟩⟩ := hne
  have e := artin β.linearIndependent _ _ fun g => (expand_mul β g s t a b).symm.trans (h g)
  let z : ↥s ⊕ ↥t → ℂ := Sum.elim (fun i => a i) (fun j => b j)
  let Q (k : ι) : MvPolynomial (↥s ⊕ ↥t) qbar :=
    ∑ i : s, ∑ j : t, C (β.repr (β i * β j) k) * X (Sum.inl i) * X (Sum.inr j)
  obtain ⟨ψ, hψ, hP⟩ := point z (P := X (σ := ↥s ⊕ ↥t) (Sum.inl ⟨i₀, hi₀⟩) *
    X (σ := ↥s ⊕ ↥t) (Sum.inr ⟨j₀, hj₀⟩)) (by simp [z, ha, hb])
  let a' : ι → qbar := fun i => if hi : i ∈ s then ψ (Sum.inl ⟨i, hi⟩) else 0
  let b' : ι → qbar := fun j => if hj : j ∈ t then ψ (Sum.inr ⟨j, hj⟩) else 0
  have zero : (∑ i ∈ s, (a' i : ℂ) * β i) * (∑ j ∈ t, (b' j : ℂ) * β j) = 0 := by
    have := expand_mul β one s t (fun i => a' i) (fun j => b' j)
    simp only [one, AlgEquiv.one_apply] at this
    rw [this]
    refine Finset.sum_eq_zero fun k hk => mul_eq_zero_of_left ?_ _
    have h1 : aeval z (Q k) = 0 := by
      rw [← e k hk]
      simp [Q, z, ← Finset.sum_coe_sort s, ← Finset.sum_coe_sort t]
    have h2 := congrArg (algebraMap qbar ℂ) (hψ (Q k) h1)
    rw [map_zero] at h2
    rw [← h2, ← Finset.sum_coe_sort s]
    simp [Q, a', b', ← Finset.sum_coe_sort t]
  have ha' : a' i₀ ≠ 0 := by simpa [a', hi₀] using left_ne_zero_of_mul (by simpa using hP)
  have hb' : b' j₀ ≠ 0 := by simpa [b', hj₀] using right_ne_zero_of_mul (by simpa using hP)
  rcases mul_eq_zero.mp zero with z | z
  · exact ha' (indep β.linearIndependent s a' z i₀ hi₀)
  · exact hb' (indep β.linearIndependent t b' z j₀ hj₀)

/-- Functions on automorphisms of the form `g ↦ ∑ aᵢ g(βᵢ)`. -/
def Poly (F : Auto → ℂ) : Prop :=
  ∃ (s : Finset ι) (a : ι → ℂ), ∀ g, F g = ∑ i ∈ s, a i * g.val (β i)

lemma poly_linear [Fintype X] (x : X → ℂ) (ℓ : Module.Dual ℂ (X → ℂ)) :
    Poly β fun g => ℓ (g.val ∘ x) := by
  classical
  let S := Finset.univ.biUnion fun j => (β.repr (x j)).support
  refine ⟨S, fun k => ∑ j, ℓ (fun i => if j = i then 1 else 0) * (β.repr (x j) k : ℂ),
    fun g => ?_⟩
  dsimp only
  rw [LinearMap.pi_apply_eq_sum_univ ℓ]
  simp only [Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, expand β g (x j) (Finset.subset_biUnion_of_mem
    (fun j => (β.repr (x j)).support) (Finset.mem_univ j)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma poly_mul {F G : Auto → ℂ} (hF : Poly β F) (hG : Poly β G) : Poly β (F * G) := by
  obtain ⟨s, a, hF⟩ := hF
  obtain ⟨t, b, hG⟩ := hG
  exact ⟨_, _, fun g => by rw [Pi.mul_apply, hF, hG, expand_mul]⟩

lemma poly_ne {F G : Auto → ℂ} (hF : Poly β F) (hG : Poly β G) (f : ∃ g, F g ≠ 0)
    (g : ∃ g, G g ≠ 0) : ∃ g, F g * G g ≠ 0 := by
  obtain ⟨s, a, hF⟩ := hF
  obtain ⟨t, b, hG⟩ := hG
  by_contra! h
  rcases domain β fun g => (hF g ▸ hG g ▸ h g) with z | z
  · obtain ⟨g, hg⟩ := f
    exact hg ((hF g).trans (Finset.sum_eq_zero fun i hi => by rw [z i hi, zero_mul]))
  · obtain ⟨g, hg⟩ := g
    exact hg ((hG g).trans (Finset.sum_eq_zero fun i hi => by rw [z i hi, zero_mul]))

def gen : Filter Auto where
  sets := {u | ∃ F, Poly β F ∧ (∃ g, F g ≠ 0) ∧ ∀ g, F g ≠ 0 → g ∈ u}
  univ_sets := ⟨fun g => ((LinearMap.proj ()) : Module.Dual ℂ (Unit → ℂ)) (g.val ∘ fun _ => 1),
    poly_linear β _ _, ⟨one, by simp⟩, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨F, p, n, h⟩ sub
    exact ⟨F, p, n, fun g hg => sub (h g hg)⟩
  inter_sets := by
    rintro _ _ ⟨F, p, n, h⟩ ⟨G, q, m, k⟩
    exact ⟨F * G, poly_mul β p q, poly_ne β p q n m,
      fun g hg => ⟨h g (left_ne_zero_of_mul hg), k g (right_ne_zero_of_mul hg)⟩⟩

lemma vanish {M : Submodule ℂ (X → ℂ)} {y : X → ℂ} (hy : y ∉ M) :
    ∃ ℓ : Module.Dual ℂ (X → ℂ), ℓ y ≠ 0 ∧ ∀ m ∈ M, ℓ m = 0 := by
  obtain ⟨ℓ, h, e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  exact ⟨ℓ, h, fun m hm => LinearMap.le_ker_iff_map.mpr e hm⟩

variable [Finite X]

public theorem rich :
    ∃ u : Ultrafilter Auto, ∀ {X : Type} [Finite X] (x : X → ℂ) (A : Set (X → ℂ)),
      (∀ᶠ g : Auto in u, g.val ∘ x ∈ A) → hull x ≤ Submodule.span ℂ A := by
  classical
  let β := Basis.ofVectorSpace qbar ℂ
  have : (gen β).NeBot := by
    constructor
    rw [Ne, ← empty_mem_iff_bot]
    rintro ⟨_, _, ⟨g, hg⟩, h⟩
    exact h g hg
  refine ⟨Ultrafilter.of (gen β), fun {X} _ x A h => Submodule.span_le.mpr ?_⟩
  have := Fintype.ofFinite X
  rintro _ ⟨g₀, rfl⟩
  by_contra ne
  obtain ⟨ℓ, hℓ, z⟩ := vanish ne
  have hh : ∀ᶠ g in gen β, ℓ (g.val ∘ x) ≠ 0 :=
    ⟨_, poly_linear β x ℓ, ⟨g₀, hℓ⟩, fun _ e => e⟩
  obtain ⟨g, hg, c⟩ := (h.and (hh.filter_mono (Ultrafilter.of_le _))).exists
  exact c (z _ (Submodule.subset_span hg))

lemma algebraic_span (x : X → ℂ) :
    x ∈ Submodule.span ℂ {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha} := by
  classical
  have := Fintype.ofFinite X
  let β := Basis.ofVectorSpace qbar ℂ
  let S := Finset.univ.biUnion fun j => (β.repr (x j)).support
  let y (k) : X → ℂ := fun j => (β.repr (x j) k : ℂ)
  have hS (j) : (β.repr (x j)).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun j => (β.repr (x j)).support) (Finset.mem_univ j)
  have orb (g : Auto) : g.val ∘ x = ∑ k ∈ S, g.val (β k) • y k := by
    ext j
    rw [Function.comp_apply, expand β g _ (hS j), Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [y, mul_comm]
  have hx : x = ∑ k ∈ S, β k • y k := by
    have h := orb one
    simp only [one, Function.comp_def, AlgEquiv.one_apply] at h
    exact h
  suffices ∑ k ∈ S, β k • y k ∈ Submodule.span ℂ {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha} by
    rwa [← hx] at this
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨?_, fun j => (β.repr (x j) k).2⟩)
  by_contra ne
  obtain ⟨ℓ, hℓ, z⟩ := vanish ne
  refine hℓ (artin β.linearIndependent S (fun k => ℓ (y k)) (fun g => ?_) k hk)
  have := z _ (Submodule.subset_span ⟨g, rfl⟩)
  dsimp only at this
  rw [orb, map_sum] at this
  simpa [mul_comm] using this

public lemma map_alpha (σ : Arch) {z : ℂ} (h : z ∈ alpha) : σ z ∈ alpha :=
  mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp h).algHom σ.toAlgHom)

public theorem dense_hull (σ : Arch) (x : X → ℂ) :
    σ ∘ x ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) := by
  suffices ∀ y ∈ Submodule.span ℂ {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha},
      σ ∘ y ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) from
    this x (algebraic_span x)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z h => exact subset_closure ⟨z,h,rfl⟩
  | zero => exact subset_closure ⟨0,⟨(hull x).zero_mem,fun _ => alpha.zero_mem⟩,rfl⟩
  | add y z _ _ ih jh =>
      rw [show σ ∘ (y + z) = σ ∘ y + σ ∘ z from funext fun _ => map_add σ _ _]
      refine map_mem_closure₂ continuous_add ih jh ?_
      rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩ _ ⟨w,⟨hw,hw'⟩,rfl⟩
      exact ⟨v+w,⟨(hull x).add_mem hv hw,fun i => alpha.add_mem (hv' i) (hw' i)⟩,
        funext fun _ => map_add σ _ _⟩
  | smul a y _ ih =>
      rw [show σ ∘ (a • y) = σ a • (σ ∘ y) from funext fun _ => map_mul σ _ _]
      have hd : Dense (qbar : Set ℂ) := dense_of_I_mem I_mem
      refine map_mem_closure₂ continuous_smul (hd _) ih ?_
      rintro b hb _ ⟨v,⟨hv,hv'⟩,rfl⟩
      refine ⟨σ.symm b • v, ⟨(hull x).smul_mem _ hv,
        fun i => alpha.mul_mem (map_alpha _ hb) (hv' i)⟩, ?_⟩
      ext i
      simp

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
