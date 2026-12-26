/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Interpolation/Law.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Analysis.Complex.Basic

set_option linter.all false -- as in the upstream build

/-!
# Finite laws

We use finite probability calculations (including choosing auxiliary random
configurations), for instance taking laws of products of independent elements
of a number ring and studying expectations against characters.

This module sets up convenient API for such calculations using
`Convexity.StdSimplex`. We make a type synonym for our namespace / dot notation.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset Convexity

/-- A finitely supported probability law. -/
def Law (A : Type*) := StdSimplex ℝ A

namespace Law

variable {A B C M N ι : Type*}

section Basic

def toSimplex (μ : Law A) : StdSimplex ℝ A := μ
def weight (μ : Law A) : A →₀ ℝ := μ.toSimplex.weights
def supp (μ : Law A) : Finset A := μ.weight.support

@[ext] theorem ext {μ ν : Law A} (h : ∀ a, μ.weight a = ν.weight a) :
    μ = ν :=
  StdSimplex.ext (Finsupp.ext h)

theorem nonneg (μ : Law A) (a : A) : 0 ≤ μ.weight a := μ.toSimplex.nonneg a

theorem total (μ : Law A) : ∑ a ∈ μ.supp, μ.weight a = 1 := μ.toSimplex.total

theorem mem_supp {μ : Law A} {a : A} : a ∈ μ.supp ↔ μ.weight a ≠ 0 :=
  Finsupp.mem_support_iff

theorem mem_supp_pos {μ : Law A} {a : A} : a ∈ μ.supp ↔ 0 < μ.weight a :=
  mem_supp.trans (μ.nonneg a).lt_iff_ne'.symm

theorem nonempty (μ : Law A) : μ.supp.Nonempty := μ.toSimplex.support_weights_nonempty

/-! ### Expectation -/

variable [AddCommMonoid M] [Module ℝ M]

def avg (μ : Law A) (f : A → M) : M :=
  ∑ a ∈ μ.supp, μ.weight a • f a

attribute [local instance] ConvexSpace.ofModule IsModuleConvexSpace.of_module in
theorem avg_eq (μ : Law A) (f : A → M) :
    μ.avg f = μ.toSimplex.iConvexComb f :=
  (iConvexComb_eq_sum ..).symm

theorem avg_congr {μ : Law A} {f g : A → M}
    (h : ∀ a ∈ μ.supp, f a = g a) : μ.avg f = μ.avg g :=
  sum_congr rfl fun a ha => by rw [h a ha]

@[simp] theorem avg_const (μ : Law A) (x : M) :
    μ.avg (fun _ => x) = x := by
  rw [avg, ← sum_smul, total, one_smul]

theorem avg_add (μ : Law A) (f g : A → M) :
    μ.avg (fun a => f a + g a) = μ.avg f + μ.avg g := by
  simp only [avg, smul_add, sum_add_distrib]

theorem avg_sub {P : Type*} [AddCommGroup P] [Module ℝ P] (μ : Law A) (f g : A → P) :
    μ.avg (fun a => f a - g a) = μ.avg f - μ.avg g := by
  simp only [avg, smul_sub, sum_sub_distrib]

theorem avg_sum (μ : Law A) (s : Finset ι) (f : A → ι → M) :
    μ.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, μ.avg (fun a => f a i) := by
  simp only [avg, smul_sum]
  rw [sum_comm]

theorem avg_smul {R : Type*} [DistribSMul R M] [SMulCommClass ℝ R M]
    (μ : Law A) (r : R) (f : A → M) :
    μ.avg (fun a => r • f a) = r • μ.avg f := by
  simp only [avg, smul_sum, smul_comm _ r]

section
variable {R : Type*} [CommSemiring R] [Module ℝ R] [SMulCommClass ℝ R R]
theorem avg_const_mul (μ : Law A) (r : R) (f : A → R) :
    μ.avg (fun a => r * f a) = r * μ.avg f :=
  μ.avg_smul r f
theorem avg_mul_const (μ : Law A) (f : A → R) (r : R) :
    μ.avg (fun a => f a * r) = μ.avg f * r := by
  simp only [mul_comm _ r, avg_const_mul]
end

theorem avg_eq_sum (μ : Law A) (f : A → M) {s : Finset A} (h : μ.supp ⊆ s) :
    μ.avg f = ∑ a ∈ s, μ.weight a • f a :=
  sum_subset h fun a _ ha => by rw [not_not.mp (mt mem_supp.mpr ha), zero_smul]

theorem avg_ite_eq [DecidableEq A] (μ : Law A) (x : A) (f : A → M) :
    μ.avg (fun a => if a = x then f a else 0) = μ.weight x • f x := by
  simp only [avg, smul_ite, smul_zero, sum_ite_eq', mem_supp]
  split
  · rfl
  · rename_i h; rw [not_not.mp h, zero_smul]

theorem weight_eq [DecidableEq A] (μ : Law A) (x : A) :
    μ.weight x = μ.avg (fun a => if a = x then (1 : ℝ) else 0) := by
  rw [avg_ite_eq, smul_eq_mul, mul_one]

theorem ext_avg {μ ν : Law A}
    (h : ∀ f : A → ℝ, μ.avg f = ν.avg f) : μ = ν := by
  classical
  ext x
  rw [weight_eq μ, weight_eq ν, h]

end Basic

/-! ### Bounds -/

theorem avg_mono (μ : Law A) {f g : A → ℝ}
    (h : ∀ a ∈ μ.supp, f a ≤ g a) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun _ ha => mul_le_mul_of_nonneg_left (h _ ha) (μ.nonneg _)

theorem avg_nonneg (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) : 0 ≤ μ.avg f :=
  (μ.avg_const 0).symm.trans_le (μ.avg_mono h)

theorem avg_le (μ : Law A) {f : A → ℝ} {r : ℝ}
    (h : ∀ a ∈ μ.supp, f a ≤ r) : μ.avg f ≤ r :=
  (μ.avg_mono h).trans_eq (μ.avg_const r)

theorem avg_pos_iff (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) :
    0 < μ.avg f ↔ ∃ a ∈ μ.supp, 0 < f a := by
  refine ⟨fun h' => ?_, ?_⟩
  · by_contra! hn
    exact h'.not_ge (μ.avg_le hn)
  · rintro ⟨a,ha,hfa⟩
    exact sum_pos' (fun _ hx => mul_nonneg (μ.nonneg _) (h _ hx))
      ⟨a,ha,mul_pos (mem_supp_pos.mp ha) hfa⟩

theorem sq_avg_le (μ : Law A) (f : A → ℝ) :
    μ.avg f ^ 2 ≤ μ.avg (fun a => f a ^ 2) := by
  have h : 0 ≤ μ.avg (fun a => (f a - μ.avg f)^2) :=
    μ.avg_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, avg_add, avg_sub, avg_mul_const, avg_const_mul, avg_const] at h
  linarith

variable [AddCommMonoid M] [Module ℝ M]

/-! ### Basic constructions -/

def single (a : A) : Law A := StdSimplex.single a

def map (μ : Law A) (f : A → B) : Law B := μ.toSimplex.map f

def bind (μ : Law A) (ν : A → Law B) : Law B :=
  (μ.toSimplex.iConvexComb (fun a => (ν a).toSimplex) : StdSimplex ℝ B)

section
attribute [local instance] ConvexSpace.ofModule

@[simp] theorem avg_single (a : A) (f : A → M) :
    (single a).avg f = f a := by
  rw [avg_eq]
  exact iConvexComb_single _ _

@[simp] theorem avg_map (μ : Law A) (f : A → B) (g : B → M) :
    (μ.map f).avg g = μ.avg (fun a => g (f a)) := by
  simp only [avg_eq]
  exact iConvexComb_map _ _ _

@[simp] theorem avg_bind (μ : Law A) (ν : A → Law B) (g : B → M) :
    (μ.bind ν).avg g = μ.avg (fun a => (ν a).avg g) := by
  simp only [avg_eq]
  exact (iConvexComb_assoc _ _ _).symm
end

@[simp] theorem weight_bind (μ : Law A) (ν : A → Law B) (b : B) :
    (μ.bind ν).weight b = μ.avg (fun a => (ν a).weight b) := by
  classical
  simp only [weight_eq, avg_bind]

@[simp] theorem supp_single (a : A) : (single a).supp = {a} := by
  classical
  ext x
  simp [mem_supp, weight_eq, eq_comm]

@[simp] theorem mem_supp_bind {μ : Law A} {ν : A → Law B} {b : B} :
    b ∈ (μ.bind ν).supp ↔ ∃ a ∈ μ.supp, b ∈ (ν a).supp := by
  simp only [mem_supp_pos, weight_bind]
  rw [avg_pos_iff _ (fun _ _ => nonneg ..)]
  simp only [mem_supp_pos]

@[simp] theorem mem_supp_map {μ : Law A} {f : A → B} {b : B} :
    b ∈ (μ.map f).supp ↔ ∃ a ∈ μ.supp, f a = b := by
  have e : μ.map f = μ.bind (fun a => single (f a)) := ext_avg fun _ => by simp
  simp [e, eq_comm]

theorem weight_map_of_injective (μ : Law A) {f : A → B}
    (h : Function.Injective f) (a : A) :
    (μ.map f).weight (f a) = μ.weight a := by
  classical
  simp only [weight_eq, avg_map, h.eq_iff]

@[simp] theorem map_map (μ : Law A) (f : A → B) (g : B → C) :
    (μ.map f).map g = μ.map (fun a => g (f a)) :=
  μ.toSimplex.map_map ..

theorem map_congr {μ : Law A} {f g : A → B}
    (h : ∀ a ∈ μ.supp, f a = g a) : μ.map f = μ.map g :=
  ext_avg fun _ => by
    rw [avg_map, avg_map]
    exact avg_congr fun a ha => by rw [h a ha]

@[simp] theorem map_id (μ : Law A) : μ.map (fun a => a) = μ :=
  μ.toSimplex.map_id

/-! ### Explicit weights -/

def ofWeights (s : Finset A) (w : A → ℝ) (hs : ∀ a, w a ≠ 0 → a ∈ s)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a ∈ s, w a = 1) : Law A :=
  StdSimplex.mk (Finsupp.onFinset s w hs) hw (by
    exact (Finsupp.sum_onFinset _ _ _ (fun _ r => r) (fun _ _ => rfl)).trans ht)

@[simp] theorem weight_ofWeights (s : Finset A) (w : A → ℝ) (hs hw ht) (a : A) :
    (ofWeights s w hs hw ht).weight a = w a := rfl

section Tilt
variable (μ : Law A) (w : A → ℝ) (hw : ∀ a ∈ μ.supp, 0 ≤ w a) (h : 0 < μ.avg w)

include hw h

/-- Reweight and normalize. -/
def tilt : Law A :=
  ofWeights μ.supp (fun a => μ.weight a * w a / μ.avg w)
    (fun _ ha => mem_supp.mpr fun e => ha (by rw [e, zero_mul, zero_div]))
    (fun a => by
      rcases eq_or_ne (μ.weight a) 0 with e|e
      · rw [e, zero_mul, zero_div]
      · exact div_nonneg (mul_nonneg (μ.nonneg _) (hw a (mem_supp.mpr e))) h.le)
    (by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ h.ne')

@[simp] theorem weight_tilt (a : A) :
    (μ.tilt w hw h).weight a = μ.weight a * w a / μ.avg w := rfl

@[simp] theorem mem_supp_tilt {a : A} :
    a ∈ (μ.tilt w hw h).supp ↔ a ∈ μ.supp ∧ w a ≠ 0 := by
  simp [mem_supp, h.ne']

end Tilt

open Classical in
def uniformOn (s : Finset A) (hs : s.Nonempty) : Law A :=
  ofWeights s (fun a => if a ∈ s then (#s : ℝ)⁻¹ else 0)
    (fun _ h => by_contra fun hn => h (ite_eq_right hn))
    (fun _ => by split <;> positivity)
    (by
      rw [sum_congr rfl (g := fun _ => (#s : ℝ)⁻¹) (fun _ ha => ite_eq_left ha),
        sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast (card_pos.mpr hs).ne')

theorem weight_uniformOn (s : Finset A) (hs : s.Nonempty) (a : A) [Decidable (a ∈ s)] :
    (uniformOn s hs).weight a = if a ∈ s then (#s : ℝ)⁻¹ else 0 := by
  simp only [uniformOn, weight_ofWeights]
  congr

@[simp] theorem supp_uniformOn (s : Finset A) (hs : s.Nonempty) :
    (uniformOn s hs).supp = s := by
  classical
  ext
  simp [mem_supp, weight_uniformOn, (card_pos.mpr hs).ne']

theorem avg_uniformOn (s : Finset A) (hs : s.Nonempty) (f : A → M) :
    (uniformOn s hs).avg f = (#s : ℝ)⁻¹ • ∑ a ∈ s, f a := by
  classical
  rw [avg, supp_uniformOn, smul_sum]
  exact sum_congr rfl (fun _ ha => by rw [weight_uniformOn, ite_eq_left ha])

section
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

variable (A) in
def uniform : Law A := uniformOn univ univ_nonempty

@[simp] theorem weight_uniform (a : A) :
    (uniform A).weight a = (Fintype.card A : ℝ)⁻¹ := by
  classical
  simp [uniform, weight_uniformOn]

@[simp] theorem supp_uniform : (uniform A).supp = univ := supp_uniformOn ..

theorem avg_uniform (f : A → M) :
    (uniform A).avg f = (Fintype.card A : ℝ)⁻¹ • ∑ a, f a := by
  simp [uniform, avg_uniformOn]

theorem uniform_map (e : A ≃ B) : (uniform A).map e = uniform B := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [weight_map_of_injective _ e.injective, weight_uniform, weight_uniform, Fintype.card_congr e]

end

/-! ### Independent laws -/

def prod (μ : Law A) (ν : Law B) : Law (A × B) :=
  μ.bind fun a => ν.map (Prod.mk a)

theorem avg_prod (μ : Law A) (ν : Law B) (f : A × B → M) :
    (μ.prod ν).avg f = μ.avg fun a => ν.avg fun b => f (a,b) := by
  simp only [prod, avg_bind, avg_map]

@[simp] theorem weight_prod (μ : Law A) (ν : Law B) (x : A × B) :
    (μ.prod ν).weight x = μ.weight x.1 * ν.weight x.2 := by
  classical
  obtain ⟨a,b⟩ := x
  have h (i : A) (j : B) : (if (i,j) = (a,b) then (1:ℝ) else 0) =
      (if i = a then 1 else 0) * (if j = b then 1 else 0) := by
    by_cases i = a <;> simp [*]
  simp only [weight_eq, avg_prod, h]
  rw [← avg_mul_const]
  refine avg_congr fun _ _ => ?_
  rw [← avg_const_mul]

theorem map_equiv_eq (μ : Law A) (ν : Law B) (e : A ≃ B)
    (h : ∀ a, μ.weight a = ν.weight (e a)) :
    μ.map e = ν := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [weight_map_of_injective _ e.injective, h]

section Independent
variable [Fintype ι]

section Pi
variable {X Y : ι → Type*}

open Classical in
def pi (μ : ∀ i, Law (X i)) : Law (∀ i, X i) :=
  ofWeights (Fintype.piFinset (fun i => (μ i).supp)) (fun x => ∏ i, (μ i).weight (x i))
    (fun _ h => Fintype.mem_piFinset.mpr fun i =>
      mem_supp.mpr (prod_ne_zero_iff.mp h i (mem_univ _)))
    (fun _ => prod_nonneg (fun _ _ => nonneg ..))
    (by rw [← prod_univ_sum]; simp [total])

@[simp] theorem weight_pi (μ : ∀ i, Law (X i)) (x : ∀ i, X i) :
    (pi μ).weight x = ∏ i, (μ i).weight (x i) := rfl

@[simp] theorem mem_supp_pi {μ : ∀ i, Law (X i)} {x : ∀ i, X i} :
    x ∈ (pi μ).supp ↔ ∀ i, x i ∈ (μ i).supp := by
  simp only [mem_supp, weight_pi, prod_ne_zero_iff, mem_univ, forall_true_left]

theorem supp_pi [DecidableEq ι] (μ : ∀ i, Law (X i)) :
    (pi μ).supp = Fintype.piFinset (fun i => (μ i).supp) := by
  ext
  simp

theorem pi_avg_prod {R : Type*} [CommSemiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (μ : ∀ i, Law (X i)) (f : ∀ i, X i → R) :
    (pi μ).avg (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).avg (f i) := by
  classical
  simp only [avg, supp_pi, weight_pi, prod_univ_sum, prod_smul]

theorem eq_pi (ν : Law (∀ i, X i)) (μ : ∀ i, Law (X i))
    (h : ∀ f : ∀ i, X i → ℝ, ν.avg (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).avg (f i)) :
    ν = pi μ := by
  classical
  ext x
  rw [weight_pi, weight_eq ν]
  simp_rw [weight_eq (μ _), ← h]
  exact avg_congr fun _ _ => by simp [prod_boole, funext_iff]

theorem pi_map (μ : ∀ i, Law (X i)) (f : ∀ i, X i → Y i) :
    (pi μ).map (fun x i => f i (x i)) = pi (fun i => (μ i).map (f i)) := by
  refine eq_pi _ _ fun g => ?_
  simp only [avg_map]
  exact pi_avg_prod μ (fun i x => g i (f i x))

end Pi

variable {κ : Type*} [Fintype κ]

theorem pi_proj {X : ι → Type*} (μ : ∀ i, Law (X i)) (i : ι) :
    (pi μ).map (fun x => x i) = μ i := by
  classical
  refine ext_avg fun f => ?_
  let g : ∀ j, X j → ℝ := Pi.mulSingle i f
  have gi : g i = f := by simp [g]
  have gj j (h : j ≠ i) : g j = fun _ => 1 := Pi.mulSingle_eq_of_ne h _
  rw [avg_map, show (fun x : ∀ j, X j => f (x i)) = (fun x => ∏ j, g j (x j)) from ?_,
    pi_avg_prod, prod_eq_single_of_mem i (mem_univ _)
      (fun j _ hj => by rw [gj j hj, avg_const]), gi]
  funext x
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [gj j hj]), gi]

/-- Law of `n` iid samples. -/
def iid (μ : Law A) (n : ℕ) : Law (Fin n → A) := pi (fun _ => μ)

@[simp] theorem weight_iid (μ : Law A) {n : ℕ} (x : Fin n → A) :
    (μ.iid n).weight x = ∏ i, μ.weight (x i) := rfl

theorem avg_iid_succ (μ : Law A) {n : ℕ} (f : (Fin (n+1) → A) → M) :
    (μ.iid (n+1)).avg f = μ.avg fun a => (μ.iid n).avg fun x => f (Fin.cons a x) := by
  have e : (μ.prod (μ.iid n)).map (fun x => Fin.cons x.1 x.2) = μ.iid (n+1) := by
    refine map_equiv_eq _ _ (Fin.consEquiv (fun _ => A)) fun x => ?_
    simp [Fin.prod_univ_succ]
  rw [← e, avg_map, avg_prod]

theorem iid_map (μ : Law A) (n : ℕ) (f : A → B) :
    (μ.map f).iid n = (μ.iid n).map (fun x i => f (x i)) :=
  (pi_map _ _).symm

end Independent

/-! ### Event probabilities -/

open Classical in
def prob (μ : Law A) (p : A → Prop) : ℝ :=
  μ.avg (fun a => if p a then 1 else 0)

theorem prob_eq (μ : Law A) (p : A → Prop) [DecidablePred p] :
    μ.prob p = μ.avg (fun a => if p a then 1 else 0) := by
  unfold prob
  exact avg_congr fun _ _ => by split <;> simp [*]

theorem prob_nonneg (μ : Law A) (p : A → Prop) : 0 ≤ μ.prob p := by
  classical
  rw [prob_eq]
  exact μ.avg_nonneg (fun _ _ => by split <;> norm_num)

theorem prob_le_one (μ : Law A) (p : A → Prop) : μ.prob p ≤ 1 := by
  classical
  rw [prob_eq]
  exact μ.avg_le (fun _ _ => by split <;> norm_num)

theorem prob_mono (μ : Law A) {p q : A → Prop}
    (h : ∀ a ∈ μ.supp, p a → q a) : μ.prob p ≤ μ.prob q := by
  classical
  rw [prob_eq, prob_eq]
  refine μ.avg_mono fun a ha => ?_
  by_cases hp : p a
  · simp [hp, h a ha hp]
  · rw [ite_eq_right hp]
    split <;> norm_num

@[simp] theorem prob_eq_weight (μ : Law A) (a : A) :
    μ.prob (· = a) = μ.weight a := by
  classical
  rw [prob_eq, weight_eq]

@[simp] theorem prob_map (μ : Law A) (f : A → B) (p : B → Prop) :
    (μ.map f).prob p = μ.prob (fun a => p (f a)) := by
  simp [prob]

@[simp] theorem prob_bind (μ : Law A) (ν : A → Law B) (p : B → Prop) :
    (μ.bind ν).prob p = μ.avg (fun a => (ν a).prob p) := by
  simp [prob]

theorem weight_map (μ : Law A) (f : A → B) (b : B) :
    (μ.map f).weight b = μ.prob (fun a => f a = b) := by
  rw [← prob_eq_weight, prob_map]

theorem union_bound (μ : Law A) {p : A → Prop} (s : Finset ι) (q : ι → A → Prop)
    (h : ∀ a ∈ μ.supp, p a → ∃ i ∈ s, q i a) :
    μ.prob p ≤ ∑ i ∈ s, μ.prob (q i) := by
  classical
  let f a i : ℝ := if q i a then 1 else 0
  have nonneg a i : 0 ≤ f a i := by unfold f; split <;> norm_num
  simp only [prob_eq]
  rw [← avg_sum μ s f]
  refine μ.avg_mono fun a ha => ?_
  split
  · rename_i hp
    obtain ⟨i,hi,hq⟩ := h a ha hp
    simpa [f,hq] using single_le_sum (fun j _ => nonneg a j) hi
  · exact sum_nonneg fun _ _ => nonneg _ _

theorem prob_uniformOn (s : Finset A) (hs : s.Nonempty) (p : A → Prop) [DecidablePred p] :
    (uniformOn s hs).prob p = (#(s.filter p) : ℝ) / #s := by
  rw [prob_eq, avg_uniformOn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-! ### Conditioning -/

open Classical in
def given (μ : Law A) (p : A → Prop) (hp : 0 < μ.prob p) : Law A :=
  μ.tilt (fun a => if p a then 1 else 0) (fun _ _ => by split <;> norm_num) hp

variable (μ : Law A) (p : A → Prop) (hp : 0 < μ.prob p)

theorem weight_given (a : A) [Decidable (p a)] :
    (μ.given p hp).weight a = (if p a then μ.weight a else 0) / μ.prob p := by
  erw [given, weight_tilt]
  change _ / μ.prob p = _
  by_cases p a <;> simp [*]

@[simp] theorem mem_supp_given {a : A} :
    a ∈ (μ.given p hp).supp ↔ a ∈ μ.supp ∧ p a := by
  classical
  exact (mem_supp_tilt μ (fun x => if p x then 1 else 0) _
    (show 0 < μ.avg (fun x => if p x then 1 else 0) from hp)).trans
    (by by_cases h : p a <;> simp [h])

end Law
end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
