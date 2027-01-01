/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Microstates/Grading.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Mathlib.Topology.Algebra.Ring.Real
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Bundle
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Metric
public import Mathlib.GroupTheory.Congruence.Basic
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Laws
public import Azurite.Theory.Schanuel.Schanuel.Microstates.Tightness
public import Azurite.Theory.Schanuel.Schanuel.Register.Coordinates
import Azurite.Theory.Schanuel.Schanuel.LengthTransfer.Tangent
import Azurite.Theory.Schanuel.Schanuel.StateSpace.FiniteProduct
public import Azurite.Theory.Schanuel.Schanuel.Circuit.LabelLimit
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.ShearSplit

set_option linter.all false -- as in the upstream build

section

/-!
# Reindexing and tensor products of tight states
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

namespace StateSpace
variable {A : StateSpace}

def busReindex (e : ι ≃ κ) (x : A (ComplexDigits n ι)) : A (ComplexDigits n κ) :=
  run (ComplexDigits.reindex n e).toEquiv x

def busTensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) : A (ComplexDigits n (ι ⊕ κ)) :=
  run (ComplexDigits.binary n ι κ).toEquiv.symm (x ⊠ y)

@[simp] lemma label_busReindex {Ω : Type} (f : Ω → ComplexDigits n κ) (e : ι ≃ κ)
    (x : A (ComplexDigits n ι)) :
    label f (busReindex e x) = label (fun a i => f a (e i)) x :=
  label_run ..

@[simp] lemma label_busTensor {Ω : Type} (f : Ω → ComplexDigits n (ι ⊕ κ))
    (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    label f (busTensor x y) = label (fun a i => f a (.inl i)) x *
      label (fun a j => f a (.inr j)) y := by
  rw [busTensor, label_run, label_pack]
  rfl

@[simp] lemma dist_busReindex (e : ι ≃ κ) (x y : A (ComplexDigits n ι)) :
    dist (busReindex e x) (busReindex e y) = dist x y :=
  dist_run ..

lemma sq_busTensor (x y : A (ComplexDigits n ι)) (a b : A (ComplexDigits n κ)) :
    dist (busTensor x a) (busTensor y b) ^ 2 = dist x y ^ 2 + dist a b ^ 2 := by
  rw [busTensor, busTensor, dist_run, sq_pack]

lemma dist_busTensor_le (x y : A (ComplexDigits n ι)) (a b : A (ComplexDigits n κ)) :
    dist (busTensor x a) (busTensor y b) ≤ dist x y + dist a b := by
  rw [busTensor, busTensor, dist_run]
  exact dist_pack_le ..

lemma busReindex_anchor [Finite ι] [Finite κ] (e : ι ≃ κ) (t : ℝ) :
    busReindex e (A.anchor (ComplexDigits n ι) t) = A.anchor _ t :=
  A.run_anchor ..

lemma busTensor_anchor [Finite ι] [Finite κ] (t : ℝ) :
    busTensor (A.anchor (ComplexDigits n ι) t) (A.anchor (ComplexDigits n κ) t) = A.anchor _ t := by
  rw [busTensor, ← anchor_prod, run_anchor]

end StateSpace

namespace Microstates

variable (d : Microstates)

lemma busReindex_splice (e : ι ≃ κ) (h : n = p + q)
    (x : d.A (ComplexDigits p ι)) (y : d.A (ComplexDigits q ι)) :
    busReindex e (d.splice h x y) = d.splice h (busReindex e x) (busReindex e y) := by
  apply label_injective
  simp [splice]
  rfl

lemma busTensor_splice (h : n = p + q)
    (x : d.A (ComplexDigits p ι)) (y : d.A (ComplexDigits q ι))
    (a : d.A (ComplexDigits p κ)) (b : d.A (ComplexDigits q κ)) :
    busTensor (d.splice h x y) (d.splice h a b) =
    d.splice h (busTensor x a) (busTensor y b) := by
  apply label_injective
  simp [splice]
  exact mul_mul_mul_comm ..

variable [Finite ι] [Finite κ]

lemma busReindex_step (e : ι ≃ κ) :
    busReindex e (d.step ι n) = d.step κ n := by
  rw [step, step, busReindex_splice, busReindex_anchor, busReindex_anchor]

lemma busTensor_step :
    busTensor (d.step ι n) (d.step κ n) = d.step (ι ⊕ κ) n := by
  rw [step, step, step, busTensor_splice, busTensor_anchor, busTensor_anchor]

lemma grow_reindex (e : ι ≃ κ) (x : d.A (Board r ι)) (n : ℕ) :
    d.grow (busReindex e x) n = busReindex e (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busReindex_splice, busReindex_splice, busReindex_anchor, busReindex_anchor]
  · rw [busReindex_step]

lemma grow_tensor (x : d.A (Board r ι)) (y : d.A (Board r κ)) (n : ℕ) :
    d.grow (busTensor x y) n = busTensor (d.grow x n) (d.grow y n) := by
  unfold grow extendDigits
  split
  · rw [busTensor_splice, busTensor_splice, busTensor_anchor, busTensor_anchor]
  · rw [busTensor_step]

@[simp] lemma lowTest_busReindex (e : ι ≃ κ) (t) (x : d.A (Board n ι)) :
    d.lowTest t (busReindex e x) = d.lowTest t x := by
  rw [lowTest, cold, ← busReindex_anchor e]
  refine displacement_run _ _ _ (ComplexDigits.reindex _ e) ?_ _ _
  intro; rfl

@[simp] lemma highTest_busReindex (e : ι ≃ κ) (t) (x : d.A (Board n ι)) :
    d.highTest t (busReindex e x) = d.highTest t x := by
  rw [highTest, hot, ← busReindex_anchor e]
  refine displacement_run _ _ _ (ComplexDigits.reindex _ e) ?_ _ _
  intro; rfl

lemma lowTest_busTensor (t) (x : d.A (Board n ι)) (y : d.A (Board n κ)) :
    d.lowTest t (busTensor x y) ^ 2 = d.lowTest t x ^ 2 + d.lowTest t y ^ 2 := by
  rw [lowTest, cold, ← busTensor_anchor]
  exact displacement_pair _ (ComplexDigits.binary ..) _ _ _ (fun _ => rfl) _ _ _ _

lemma highTest_busTensor (t) (x : d.A (Board n ι)) (y : d.A (Board n κ)) :
    d.highTest t (busTensor x y) ^ 2 = d.highTest t x ^ 2 + d.highTest t y ^ 2 := by
  rw [highTest, hot, ← busTensor_anchor]
  exact displacement_pair _ (ComplexDigits.binary ..) _ _ _ (fun _ => rfl) _ _ _ _

private lemma smallHyp {a b c : ℕ → ℝ} (ha : Tendsto a filt (𝓝 0))
    (hb : Tendsto b filt (𝓝 0)) (hc : ∀ i, c i ^ 2 = a i ^ 2 + b i ^ 2) :
    Tendsto c filt (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [← hc, Real.sqrt_sq_eq_abs] using ((ha.pow 2).add (hb.pow 2)).sqrt

variable {d} {f : d.Series ι} {g : d.Series κ}

lemma Tight.reindex (hf : d.Tight f) (e : ι ≃ κ) :
    d.Tight (fun n => busReindex e (f n)) where
  low h := by simpa using hf.low h
  high h := by simpa using hf.high h

lemma Tight.tensor (hf : d.Tight f) (hg : d.Tight g) :
    d.Tight (fun n => busTensor (f n) (g n)) where
  low h := smallHyp (hf.low h) (hg.low h) (fun _ => lowTest_busTensor ..)
  high h := smallHyp (hf.high h) (hg.high h) (fun _ => highTest_busTensor ..)

variable [Facts]

lemma Fine.reindex (hf : d.Fine f) (e : ι ≃ κ) :
    d.Fine (fun n => busReindex e (f n)) where
  tight := hf.tight.reindex e
  caps := hf.caps.mono (fun _ h => h.run (ComplexDigits.reindex _ e))
  near := by
    obtain ⟨r,h⟩ := hf.near
    exact ⟨r,h.mono (fun n hn => by rwa [← d.busReindex_step e, dist_busReindex])⟩

lemma Fine.tensor (hf : d.Fine f) (hg : d.Fine g) :
    d.Fine (fun n => busTensor (f n) (g n)) where
  tight := hf.tight.tensor hg.tight
  caps := (hf.caps.and hg.caps).mono (fun _ h => (h.1.pack h.2).run (ComplexDigits.binary ..).symm)
  near := by
    obtain ⟨r,h⟩ := hf.near
    obtain ⟨s,k⟩ := hg.near
    refine ⟨r+s,(h.and k).mono fun _ l => ?_⟩
    rw [← busTensor_step]
    exact (dist_busTensor_le ..).trans (add_le_add l.1 l.2)

variable (d)

/-- Transport a pad state by reindexing the wires. -/
def reindex (e : ι ≃ κ) (x : d.Pad ι) : d.Pad κ :=
  (x.fine.reindex e).pad

/-- Tensor two pad states, on a sum of wires. -/
def tensor (x : d.Pad ι) (y : d.Pad κ) : d.Pad (ι ⊕ κ) :=
  (x.fine.tensor y.fine).pad

variable {d} {x : d.Pad ι} {y : d.Pad κ}

lemma Realizes.reindex (hx : Realizes f x) (e : ι ≃ κ) :
    Realizes (fun n => busReindex e (f n)) (d.reindex e x) :=
  (x.fine.reindex e).realizes.congr_dist (by
    simpa using (x.realizes.eq_iff hx).mp rfl)

lemma Realizes.tensor (hx : Realizes f x) (hy : Realizes g y) :
    Realizes (fun n => busTensor (f n) (g n)) (d.tensor x y) :=
  (x.fine.tensor y.fine).realizes.congr_dist
    (smallHyp ((x.realizes.eq_iff hx).mp rfl) ((y.realizes.eq_iff hy).mp rfl)
      (fun _ => sq_busTensor ..))

variable (d)

@[simp] lemma dist_reindex (e : ι ≃ κ) (x y : d.Pad ι) :
    dist (d.reindex e x) (d.reindex e y) = dist x y :=
  tendsto_nhds_unique ((x.realizes.reindex e).dist (y.realizes.reindex e))
    (by simpa using x.realizes.dist y.realizes)

lemma isometry_reindex (e : ι ≃ κ) : Isometry (d.reindex e) :=
  Isometry.of_dist_eq (d.dist_reindex e)

lemma sq_tensor (x y : d.Pad ι) (a b : d.Pad κ) :
    dist (d.tensor x a) (d.tensor y b) ^ 2 = dist x y ^ 2 + dist a b ^ 2 :=
  tendsto_nhds_unique
    (((x.realizes.tensor a.realizes).dist (y.realizes.tensor b.realizes)).pow 2)
    ((((x.realizes.dist y.realizes).pow 2).add ((a.realizes.dist b.realizes).pow 2)).congr
      (fun _ => (sq_busTensor ..).symm))

lemma dist_embed_reindex (e : ι ≃ κ) (x : d.A (Board n ι)) (y : d.Pad ι) :
    dist (d.embed (busReindex e x)) (d.reindex e y).val = dist (d.embed x) y.val :=
  tendsto_nhds_unique ((d.lim_embed _).dist (y.realizes.reindex e))
    (((d.lim_embed x).dist y.realizes).congr (fun _ => by rw [grow_reindex, dist_busReindex]))

lemma sq_embed_tensor (x : d.A (Board n ι)) (y : d.A (Board n κ))
    (a : d.Pad ι) (b : d.Pad κ) :
    dist (d.embed (busTensor x y)) (d.tensor a b).val ^ 2 =
      dist (d.embed x) a.val ^ 2 + dist (d.embed y) b.val ^ 2 :=
  tendsto_nhds_unique (((d.lim_embed _).dist (a.realizes.tensor b.realizes)).pow 2)
    ((((d.lim_embed x).dist a.realizes).pow 2 |>.add
      (((d.lim_embed y).dist b.realizes).pow 2)).congr
      (fun _ => by rw [grow_tensor, sq_busTensor]))

/-! ## Tensor coherence

For coherence proofs, `apply d.address_injective` then simplify `address` of each expression,
giving an equality to prove in a commutative monoid.
-/

variable {Ω : Type}

abbrev Station (Ω : Type) :=
  LimitLabel filt (fun _ => d.A.S) (fun n => Board n Ω)

/-- Address a pad state with wire names from `Ω`. -/
def address (s : ι → Ω) (x : d.Pad ι) : d.Station Ω :=
  limitLabel _ _ (fun _ w i => w (s i)) x.rep

omit [Facts] in
lemma address_injective : Function.Injective (d.address (id : ι → ι)) :=
  fun x y h => (x.realizes.eq_iff y.realizes).mpr (limitLabel_inj h)

variable {d} in
omit [Facts] in
lemma Realizes.address (hx : Realizes f x) (s : ι → Ω) :
    d.address s x = limitLabel _ _ (fun _ w i => w (s i)) f :=
  limitLabel_congr _ ((x.realizes.eq_iff hx).mp rfl)

@[simp] lemma address_reindex (s : κ → Ω) (e : ι ≃ κ) (x : d.Pad ι) :
    d.address s (d.reindex e x) = d.address (fun i => s (e i)) x := by
  rw [(x.realizes.reindex e).address, address]
  simp [limitLabel]

@[simp] lemma address_tensor (s : ι ⊕ κ → Ω) (x : d.Pad ι) (y : d.Pad κ) :
    d.address s (d.tensor x y) =
      d.address (fun i => s (.inl i)) x * d.address (fun j => s (.inr j)) y := by
  rw [(x.realizes.tensor y.realizes).address, address, address]
  simp only [limitLabel, label_busTensor, ← map_mul]
  rfl

variable [Finite α] [Finite β]

@[simp] lemma reindex_refl (x : d.Pad ι) : d.reindex (.refl _) x = x := by
  apply d.address_injective
  rw [address_reindex]; rfl

lemma reindex_trans (e : ι ≃ κ) (g : κ ≃ α) (x : d.Pad ι) :
    d.reindex (e.trans g) x = d.reindex g (d.reindex e x) := by
  apply d.address_injective
  simp

@[simp] lemma reindex_symm (e : ι ≃ κ) (x : d.Pad ι) :
    d.reindex e.symm (d.reindex e x) = x := by
  simp [← reindex_trans]

lemma reindex_tensor (e : ι ≃ α) (g : κ ≃ β) (x : d.Pad ι) (y : d.Pad κ) :
    d.reindex (e.sumCongr g) (d.tensor x y) = d.tensor (d.reindex e x) (d.reindex g y) := by
  apply d.address_injective
  simp

lemma tensor_comm (x : d.Pad ι) (y : d.Pad κ) :
    d.reindex (Equiv.sumComm ..) (d.tensor x y) = d.tensor y x := by
  apply d.address_injective
  simp [mul_comm]

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
end

end

section

/-!
# Finite tensor products of tight states
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

variable {S : α → Type} {Ω : Type}

namespace Microstates

def unpeel (i : α) (S : α → Type) :
    S i ⊕ (Σ j : {j // j ≠ i}, S j) ≃ Sigma S :=
  Equiv.ofBijective (Sum.elim (Sigma.mk i) fun j => ⟨j.1.1, j.2⟩) (by
    constructor
    · rintro (x|⟨⟨j,hj⟩,x⟩) (y|⟨⟨k,hk⟩,y⟩) h
      · cases h; rfl
      · exact (hk (congrArg Sigma.fst h).symm).elim
      · exact (hj (congrArg Sigma.fst h)).elim
      · cases h; rfl
    · rintro ⟨j,x⟩
      by_cases h : j = i
      · subst j; exact ⟨.inl x,rfl⟩
      · exact ⟨.inr ⟨⟨j,h⟩,x⟩,rfl⟩)

end Microstates

namespace StateSpace
variable {A : StateSpace}

def digitTensorFamily [Finite α] (x : ∀ i, A (ComplexDigits n (S i))) : A (ComplexDigits n (Sigma S)) :=
  run (ComplexDigits.sigma n S).toEquiv.symm (packPi x)

lemma label_digitTensorFamily [Fintype α] (s : Ω → ComplexDigits n (Sigma S)) (x : ∀ i, A (ComplexDigits n (S i))) :
    label s (digitTensorFamily x) = ∏ i, label (fun a j => s a ⟨i,j⟩) (x i) := by
  rw [digitTensorFamily, label_run, label_packPi]
  rfl

lemma digitTensorFamily_splitAt [Finite α] (x : ∀ i, A (ComplexDigits n (S i))) (i : α) :
    digitTensorFamily x = busReindex (Microstates.unpeel i S) (busTensor (x i)
      (digitTensorFamily (fun j : {j // j ≠ i} => x j))) := by
  classical
  let := Fintype.ofFinite α
  apply label_injective
  rw [label_digitTensorFamily, label_busReindex, label_busTensor, label_digitTensorFamily,
    Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rfl

lemma sq_digitTensorFamily [Fintype α] (x y : ∀ i, A (ComplexDigits n (S i))) :
    dist (digitTensorFamily x) (digitTensorFamily y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [digitTensorFamily, digitTensorFamily, dist_run, sq_packPi]

end StateSpace

namespace Microstates

variable (d : Microstates)

section Empty
variable [Finite ι] [IsEmpty ι]

instance : Subsingleton (d.Pad ι) where
  allEq x y := x.realizes.unique (Subsingleton.elim y.rep x.rep ▸ y.realizes)

lemma fine_empty [Facts] (f : d.Series ι) : d.Fine f where
  near := Subsingleton.elim f (d.step ι) ▸ UL.Near.refl _
  caps := .of_forall (fun n => by
    rw [Subsingleton.elim (f n) (d.cold _)]
    exact caps_anchor _ le_rfl d.ok)
  tight := {
    low := fun _ => tendsto_const_nhds.congr (fun _ => (dist_eq_zero.mpr (Subsingleton.elim ..)).symm)
    high := fun _ => tendsto_const_nhds.congr (fun _ => (dist_eq_zero.mpr (Subsingleton.elim ..)).symm)
  }

end Empty

variable [∀ i, Finite (S i)]

lemma grow_tensorFamily [fi : Finite α] (x : ∀ i, d.A (Board r (S i))) (n : ℕ) :
    d.grow (digitTensorFamily x) n = digitTensorFamily (fun i => d.grow (x i) n) := by
  induction α, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel α i ih =>
    conv_rhs => rw [digitTensorFamily_splitAt _ i]
    rw [digitTensorFamily_splitAt x i, grow_reindex, grow_tensor, ih]

variable {d} [Facts]

lemma Fine.tensorFamily [fi : Finite α] {f : ∀ i, d.Series (S i)} (h : ∀ i, d.Fine (f i)) :
    d.Fine (fun n => digitTensorFamily (fun i => f i n)) := by
  induction α, fi using nary_induction_fin with
  | empty => exact d.fine_empty _
  | peel α i ih =>
    conv => enter [2, n]; rw [digitTensorFamily_splitAt _ i]
    exact ((h i).tensor (ih (fun j => h j))).reindex _

variable (d)

/-- Finite tensor of pad states. -/
def tensorFamily [Finite α] (x : ∀ i, d.Pad (S i)) : d.Pad (Sigma S) :=
  (Fine.tensorFamily (fun i => (x i).fine)).pad

variable {d} in
lemma Realizes.tensorFamily [Finite α] {f : ∀ i, d.Series (S i)} {x : ∀ i, d.Pad (S i)}
    (h : ∀ i, Realizes (f i) (x i)) :
    Realizes (fun n => digitTensorFamily (fun i => f i n)) (d.tensorFamily x) := by
  apply (Fine.tensorFamily (fun i => (x i).fine)).realizes.congr_dist
  let := Fintype.ofFinite α
  simpa [← sq_digitTensorFamily, Real.sqrt_sq dist_nonneg] using
    (tendsto_finsetSum Finset.univ (fun i _ => (((x i).realizes.eq_iff (h i)).mp rfl).pow 2)).sqrt

lemma sq_tensorFamily [Fintype α] (x y : ∀ i, d.Pad (S i)) :
    dist (d.tensorFamily x) (d.tensorFamily y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 :=
  tendsto_nhds_unique
    (((Realizes.tensorFamily (fun i => (x i).realizes)).dist
      (Realizes.tensorFamily (fun i => (y i).realizes))).pow 2)
    ((tendsto_finsetSum _ (fun i _ => ((x i).realizes.dist (y i).realizes).pow 2)).congr
      (fun _ => (sq_digitTensorFamily ..).symm))

lemma sq_embed_tensorFamily [Fintype α] (x : ∀ i, d.A (Board r (S i))) (y : ∀ i, d.Pad (S i)) :
    dist (d.embed (digitTensorFamily x)) (d.tensorFamily y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 :=
  tendsto_nhds_unique
    (((d.lim_embed _).dist (Realizes.tensorFamily (fun i => (y i).realizes))).pow 2)
    ((tendsto_finsetSum _ (fun i _ => ((d.lim_embed (x i)).dist (y i).realizes).pow 2)).congr
      (fun _ => by rw [grow_tensorFamily, sq_digitTensorFamily]))

@[simp] lemma address_tensorFamily [Fintype α] (s : Sigma S → Ω) (x : ∀ i, d.Pad (S i)) :
    d.address s (d.tensorFamily x) = ∏ i, d.address (fun j => s ⟨i,j⟩) (x i) := by
  rw [(Realizes.tensorFamily (fun i => (x i).realizes)).address]
  simp only [limitLabel, address, label_digitTensorFamily, ← map_prod]
  congr 1
  funext n
  rw [Finset.prod_apply]

lemma tensorFamily_splitAt [Finite α] (x : ∀ i, d.Pad (S i)) (i : α) :
    d.tensorFamily x = d.reindex (unpeel i S)
      (d.tensor (x i) (d.tensorFamily (fun j : {j // j ≠ i} => x j))) := by
  classical
  let := Fintype.ofFinite α
  apply d.address_injective
  simp
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

end Microstates

namespace Microstates

variable (d : Microstates) [Finite ι]

variable [Facts]

/-- Assemble pad states on a product. -/
def tensorRows [Finite α] (x : α → d.Pad ι) : d.Pad (α × ι) :=
  d.reindex (Equiv.sigmaEquivProd α ι) (d.tensorFamily x)

variable {d}

variable (d) [Fintype α]

lemma sq_tensorRows (x y : α → d.Pad ι) :
    dist (d.tensorRows x) (d.tensorRows y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [tensorRows, tensorRows, dist_reindex, sq_tensorFamily]

@[simp] lemma address_tensorRows (s : α × ι → Ω) (x : α → d.Pad ι) :
    d.address s (d.tensorRows x) = ∏ i, d.address (fun j => s (i,j)) (x i) := by
  rw [tensorRows, address_reindex, address_tensorFamily]
  rfl

end Microstates

namespace StateSpace

variable {A : StateSpace}

/-- Assemble finite single-wire states. -/
def digitTensorScalars [Finite α] (x : α → A (ComplexDigits n Unit)) : A (ComplexDigits n α) :=
  run (ComplexDigits.singles n α).toEquiv.symm (packPi x)

lemma digitTensorScalars_eq [Finite α] (x : α → A (ComplexDigits n Unit)) :
    digitTensorScalars x = busReindex ((Equiv.sigmaEquivProd α Unit).trans (Equiv.prodPUnit α))
      (digitTensorFamily x) := by
  apply label_injective
  rw [digitTensorScalars, label_busReindex, digitTensorFamily, label_run, label_run]
  rfl

end StateSpace

namespace Microstates

variable (d : Microstates)

variable [Facts]

/-- Assemble pad single-wire states. -/
def tensorScalars [Finite α] (x : α → d.Pad Unit) : d.Pad α :=
  d.reindex ((Equiv.sigmaEquivProd α Unit).trans (Equiv.prodPUnit α)) (d.tensorFamily x)

variable {d}

variable (d) [Fintype α]

lemma sq_tensorScalars (x y : α → d.Pad Unit) :
    dist (d.tensorScalars x) (d.tensorScalars y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [tensorScalars, tensorScalars, dist_reindex, sq_tensorFamily]

lemma sq_embed_tensorScalars (x : α → d.A (Board r Unit)) (y : α → d.Pad Unit) :
    dist (d.embed (digitTensorScalars x)) (d.tensorScalars y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 := by
  rw [digitTensorScalars_eq, tensorScalars, dist_embed_reindex, sq_embed_tensorFamily]

@[simp] lemma address_tensorScalars (s : α → Ω) (x : α → d.Pad Unit) :
    d.address s (d.tensorScalars x) = ∏ i, d.address (fun _ => s i) (x i) := by
  rw [tensorScalars, address_reindex, address_tensorFamily]
  rfl

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
end

end

/-!
# Splitting by grading

This asymmetric construction is an ℓ² contraction retracting the tensor map.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

variable [Facts]

namespace StateSpace
variable {A : StateSpace}

def busQ (x : A (ComplexDigits n (ι ⊕ κ))) : A (ComplexDigits n ι) :=
  gradeQuotient (ComplexDigits.binary ..).toEquiv x

def busK (x : A (ComplexDigits n (ι ⊕ κ))) : A (ComplexDigits n κ) :=
  gradeKernel (ComplexDigits.binary ..).toEquiv x

@[simp] lemma busQ_tensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    busQ (busTensor x y) = x := gradeQuotient_pack ..

@[simp] lemma busK_tensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    busK (busTensor x y) = y := gradeKernel_pack ..

lemma dist_busQ (x y : A (ComplexDigits n (ι ⊕ κ))) :
    dist (busQ x) (busQ y) ≤ dist x y := dist_gradeQuotient ..

lemma dist_busK (x y : A (ComplexDigits n (ι ⊕ κ))) :
    dist (busK x) (busK y) ≤ dist x y := dist_gradeKernel ..

end StateSpace

namespace Microstates
variable (d : Microstates)

lemma busQ_splice (h : n = p + q)
    (x : d.A (ComplexDigits p (ι ⊕ κ))) (y : d.A (ComplexDigits q (ι ⊕ κ))) :
    busQ (d.splice h x y) = d.splice h (busQ x) (busQ y) := by
  rw [busQ, splice,
    gradeQuotient_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
      _ _ (ComplexDigits.chart p q h ι).symm (ComplexDigits.chart p q h κ).symm (fun _ _ => rfl),
    gradeQuotient_zip]
  rfl

lemma busK_splice (h : n = p + q)
    (x : d.A (ComplexDigits p (ι ⊕ κ))) (y : d.A (ComplexDigits q (ι ⊕ κ))) :
    busK (d.splice h x y) = d.splice h (busK x) (busK y) := by
  rw [busK, splice,
    gradeKernel_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
      _ _ (ComplexDigits.chart p q h ι).symm (ComplexDigits.chart p q h κ).symm (fun _ _ => rfl),
    gradeKernel_zip]
  rfl

variable [Finite ι] [Finite κ]

lemma busQ_step : busQ (d.step (ι ⊕ κ) n) = d.step ι n := by
  rw [← busTensor_step, busQ_tensor]

lemma busK_step : busK (d.step (ι ⊕ κ) n) = d.step κ n := by
  rw [← busTensor_step, busK_tensor]

lemma grow_busQ (x : d.A (Board r (ι ⊕ κ))) (n) :
    d.grow (busQ x) n = busQ (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busQ_splice, busQ_splice]
    simp [busQ, cold, hot, gradeQuotient_anchor]
  · rw [busQ_step]

lemma grow_busK (x : d.A (Board r (ι ⊕ κ))) (n) :
    d.grow (busK x) n = busK (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busK_splice, busK_splice]
    simp [busK, cold, hot, gradeKernel_anchor]
  · rw [busK_step]

omit [Facts] in
private lemma compPair {a b c : ℝ} (hc : 0 ≤ c) (h : a^2 + b^2 ≤ c^2) :
    a ≤ c ∧ b ≤ c :=
  ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg b)).trans h) hc,
   le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg a)).trans h) hc⟩

lemma lowTest_splitGrade (x : d.A (Board n (ι ⊕ κ))) (t) :
    d.lowTest t (busQ x) ≤ d.lowTest t x ∧ d.lowTest t (busK x) ≤ d.lowTest t x := by
  apply compPair (lowTest_nonneg ..)
  have l := displacement_unzip (ComplexDigits.binary _ ι κ).toEquiv (ComplexDigits.binary _ ι κ)
    (tiny n t _) (tiny n t _) (tiny n t _) (fun _ => rfl) (d.cold _) x
  rw [cold, gradeQuotient_anchor, gradeKernel_anchor] at l
  exact l

lemma highTest_splitGrade (x : d.A (Board n (ι ⊕ κ))) (t) :
    d.highTest t (busQ x) ≤ d.highTest t x ∧ d.highTest t (busK x) ≤ d.highTest t x := by
  apply compPair (highTest_nonneg ..)
  have l := displacement_unzip (ComplexDigits.binary _ ι κ).toEquiv (ComplexDigits.binary _ ι κ)
    (coarse n t _) (coarse n t _) (coarse n t _) (fun _ => rfl) x (d.hot _)
  rw [hot, gradeQuotient_anchor, gradeKernel_anchor] at l
  exact l

variable {d} {f : d.Series (ι ⊕ κ)}

lemma Tight.leftGrade (hf : d.Tight f) : d.Tight (fun n => busQ (f n)) where
  low h := squeeze_zero (fun _ => lowTest_nonneg ..) (fun _ => (lowTest_splitGrade ..).1) (hf.low h)
  high h := squeeze_zero (fun _ => highTest_nonneg ..) (fun _ => (highTest_splitGrade ..).1) (hf.high h)

lemma Fine.leftGrade (hf : d.Fine f) : d.Fine (fun n => busQ (f n)) where
  tight := hf.tight.leftGrade
  caps := hf.caps.mono (fun _ h => h.gradeQuotient (.of_addEquiv (ComplexDigits.binary ..)))
  near := by
    obtain ⟨a,h⟩ := hf.near
    refine ⟨a,h.mono (fun n l => ?_)⟩
    exact (congrArg (dist (busQ (f n))) (d.busQ_step (ι:=ι) (κ:=κ)).symm).trans_le
      ((dist_busQ ..).trans l)

lemma Tight.rightGrade (hf : d.Tight f) : d.Tight (fun n => busK (f n)) where
  low h := squeeze_zero (fun _ => lowTest_nonneg ..) (fun _ => (lowTest_splitGrade ..).2) (hf.low h)
  high h := squeeze_zero (fun _ => highTest_nonneg ..) (fun _ => (highTest_splitGrade ..).2) (hf.high h)

lemma Fine.rightGrade (hf : d.Fine f) : d.Fine (fun n => busK (f n)) where
  tight := hf.tight.rightGrade
  caps := hf.caps.mono (fun _ h => h.gradeKernel (.of_addEquiv (ComplexDigits.binary ..)))
  near := by
    obtain ⟨a,h⟩ := hf.near
    refine ⟨a,h.mono (fun n l => ?_)⟩
    exact (congrArg (dist (busK (f n))) (d.busK_step (ι:=ι) (κ:=κ)).symm).trans_le
      ((dist_busK ..).trans l)

variable (d) in
/-- Split by grading. -/
def splitGrade (x : d.Pad (ι ⊕ κ)) : d.Pad ι × d.Pad κ :=
  (x.fine.leftGrade.pad, x.fine.rightGrade.pad)

variable {x : d.Pad (ι ⊕ κ)}

lemma Realizes.leftGrade (hx : Realizes f x) :
    Realizes (fun n => busQ (f n)) (d.splitGrade x).1 :=
  x.fine.leftGrade.realizes.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_busQ ..) ((x.realizes.eq_iff hx).mp rfl))

lemma Realizes.rightGrade (hx : Realizes f x) :
    Realizes (fun n => busK (f n)) (d.splitGrade x).2 :=
  x.fine.rightGrade.realizes.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_busK ..) ((x.realizes.eq_iff hx).mp rfl))

lemma Realizes.splitGrade_eq {y : d.Pad ι} {z : d.Pad κ} {g : d.Series ι} {h : d.Series κ}
    (hx : Realizes f x) (hy : Realizes g y) (hz : Realizes h z)
    (hq : ∀ n, busQ (f n) = g n) (hk : ∀ n, busK (f n) = h n) :
    d.splitGrade x = (y,z) :=
  Prod.ext
    (hx.leftGrade.unique (hy.congr (.of_forall (fun n => (hq n).symm))))
    (hx.rightGrade.unique (hz.congr (.of_forall (fun n => (hk n).symm))))

variable (d)

@[simp] lemma splitGrade_tensor (x : d.Pad ι) (y : d.Pad κ) :
    d.splitGrade (d.tensor x y) = (x,y) :=
  (x.realizes.tensor y.realizes).splitGrade_eq x.realizes y.realizes
    (fun _ => busQ_tensor ..) (fun _ => busK_tensor ..)

lemma sq_splitGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).1 (d.splitGrade y).1 ^ 2 + dist (d.splitGrade x).2 (d.splitGrade y).2 ^ 2 ≤ dist x y ^ 2 :=
  le_of_tendsto_of_tendsto'
    (((x.realizes.leftGrade.dist y.realizes.leftGrade).pow 2).add
      ((x.realizes.rightGrade.dist y.realizes.rightGrade).pow 2))
    ((x.realizes.dist y.realizes).pow 2)
    (fun _ => dist_grade ..)

lemma dist_leftGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).1 (d.splitGrade y).1 ≤ dist x y :=
  (compPair dist_nonneg (d.sq_splitGrade x y)).1

lemma dist_rightGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).2 (d.splitGrade y).2 ≤ dist x y :=
  (compPair dist_nonneg (d.sq_splitGrade x y)).2

lemma sq_embed_splitGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busQ x)) (d.splitGrade y).1.val ^ 2 +
    dist (d.embed (busK x)) (d.splitGrade y).2.val ^ 2 ≤
    dist (d.embed x) y.val ^ 2 :=
  le_of_tendsto_of_tendsto'
    ((((d.lim_embed _).dist y.realizes.leftGrade).pow 2).add
      (((d.lim_embed _).dist y.realizes.rightGrade).pow 2))
    (((d.lim_embed x).dist y.realizes).pow 2)
    (fun _ => by rw [grow_busQ, grow_busK]; exact dist_grade ..)

lemma dist_embed_leftGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busQ x)) (d.splitGrade y).1.val ≤ dist (d.embed x) y.val :=
  (compPair dist_nonneg (d.sq_embed_splitGrade x y)).1

lemma dist_embed_rightGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busK x)) (d.splitGrade y).2.val ≤ dist (d.embed x) y.val :=
  (compPair dist_nonneg (d.sq_embed_splitGrade x y)).2

variable [Finite α] [Finite β]

lemma splitGrade_reindex (e : ι ≃ α) (h : κ ≃ β) (x : d.Pad (ι ⊕ κ)) :
    d.splitGrade (d.reindex (e.sumCongr h) x) =
      (d.reindex e (d.splitGrade x).1, d.reindex h (d.splitGrade x).2) :=
  (x.realizes.reindex _).splitGrade_eq (x.realizes.leftGrade.reindex _) (x.realizes.rightGrade.reindex _)
    (fun _ => gradeQuotient_run _ _ _ _ (ComplexDigits.reindex _ h).toEquiv (by intros; rfl) _)
    (fun _ => gradeKernel_run _ _ _ (ComplexDigits.reindex _ e).toEquiv _ (by intros; rfl) _)

lemma splitGrade_zip (x : d.Pad (ι ⊕ κ)) (y : d.Pad (α ⊕ β)) :
    d.splitGrade (d.reindex (Equiv.sumSumSumComm ..) (d.tensor x y)) =
      (d.tensor (d.splitGrade x).1 (d.splitGrade y).1, d.tensor (d.splitGrade x).2 (d.splitGrade y).2) := by
  refine ((x.realizes.tensor y.realizes).reindex _).splitGrade_eq
    (x.realizes.leftGrade.tensor y.realizes.leftGrade)
    (x.realizes.rightGrade.tensor y.realizes.rightGrade) ?_ ?_
  · intro n
    rw [busQ, busReindex, busTensor, ← run_seq,
      gradeQuotient_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
        _ _ (ComplexDigits.binary _ ι α).toEquiv.symm (ComplexDigits.binary _ κ β).toEquiv.symm,
      gradeQuotient_zip]
    · rfl
    · intro q k; exact Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
        (funext fun | .inl _ => rfl | .inr _ => rfl)
  · intro n
    rw [busK, busReindex, busTensor, ← run_seq,
      gradeKernel_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
        _ _ (ComplexDigits.binary _ ι α).toEquiv.symm (ComplexDigits.binary _ κ β).toEquiv.symm,
      gradeKernel_zip]
    · rfl
    · intro q k; exact Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
        (funext fun | .inl _ => rfl | .inr _ => rfl)

/-- Swap just the left summands between two copies. -/
def swapLeft (ι κ : Type) : Equiv.Perm ((ι ⊕ κ) ⊕ (ι ⊕ κ)) :=
  ((Equiv.sumComm ι κ).sumCongr (.refl _)).trans <|
  (Equiv.sumSumSumComm ..).trans <|
  ((Equiv.sumComm κ ι).sumCongr (.refl _))

lemma split_of_swapLeft (x : d.Pad (ι ⊕ κ))
    (h : d.reindex (swapLeft ι κ) (d.tensor x x) = d.tensor x x) :
    x = d.tensor (d.splitGrade x).1 (d.splitGrade x).2 := by
  let y := d.reindex (Equiv.sumComm ..) x
  have hy : d.reindex (Equiv.sumSumSumComm ..) (d.tensor y x) = d.tensor y x := by
    rw [swapLeft, reindex_trans, reindex_trans, reindex_tensor, reindex_refl] at h
    apply (d.isometry_reindex ((Equiv.sumComm κ ι).sumCongr (.refl _))).injective
    rw [h, reindex_tensor, reindex_refl]
    exact congrArg (fun z => d.tensor z x) (d.reindex_symm (Equiv.sumComm ..) x).symm
  have hz := d.splitGrade_zip y x
  rw [hy, splitGrade_tensor] at hz
  obtain ⟨a,b,hx⟩ : ∃ a b, x = d.tensor a b := ⟨_,_,congrArg Prod.snd hz⟩
  rw [hx, splitGrade_tensor]

lemma splitGrade_tensorFamily {J : Type} [fi : Finite J]
    {S T : J → Type} [∀ j, Finite (S j)] [∀ j, Finite (T j)]
    (x : ∀ j, d.Pad (S j ⊕ T j)) :
    d.splitGrade (d.reindex (Equiv.sigmaSumDistrib S T) (d.tensorFamily x)) =
      (d.tensorFamily (fun j => (d.splitGrade (x j)).1), d.tensorFamily (fun j => (d.splitGrade (x j)).2)) := by
  induction J, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel J j ih =>
    let y := d.reindex (Equiv.sigmaSumDistrib ..)
      (d.tensorFamily (fun k : {k // k ≠ j} => x k))
    have h : d.reindex (Equiv.sigmaSumDistrib S T) (d.tensorFamily x) =
        d.reindex ((unpeel j S).sumCongr (unpeel j T))
          (d.reindex (Equiv.sumSumSumComm ..) (d.tensor (x j) y)) := by
      let := Fintype.ofFinite J
      rw [tensorFamily_splitAt _ x j]
      apply d.address_injective
      simp only [y, address_reindex, address_tensor, address_tensorFamily]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine congrArg (fun s => d.address s _) ?_
        funext a; cases a <;> rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        refine congrArg (fun s => d.address s _) ?_
        funext a; cases a <;> rfl
    rw [h, splitGrade_reindex, splitGrade_zip, ih]
    exact congrArg₂ Prod.mk
      (d.tensorFamily_splitAt (fun j => (d.splitGrade (x j)).1) j).symm
      (d.tensorFamily_splitAt (fun j => (d.splitGrade (x j)).2) j).symm

lemma splitGrade_tensorRows (x : α → d.Pad (ι ⊕ κ)) :
    d.splitGrade (d.reindex (Equiv.prodSumDistrib ..) (d.tensorRows x)) =
      (d.tensorRows (fun i => (d.splitGrade (x i)).1), d.tensorRows (fun i => (d.splitGrade (x i)).2)) := by
  have e : (Equiv.sigmaEquivProd α (ι ⊕ κ)).trans (Equiv.prodSumDistrib ..) =
      (Equiv.sigmaSumDistrib ..).trans
        ((Equiv.sigmaEquivProd α ι).sumCongr (Equiv.sigmaEquivProd α κ)) :=
    Equiv.ext fun | ⟨_,.inl _⟩ => rfl | ⟨_,.inr _⟩ => rfl
  rw [tensorRows, ← reindex_trans, e, reindex_trans, splitGrade_reindex, splitGrade_tensorFamily]
  rfl

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
