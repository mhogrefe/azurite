/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/LogPrice.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Words
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Eigenvector
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
public import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade
public import Mathlib.Algebra.Order.BigOperators.Expect

set_option linter.all false -- as in the upstream build

section

/-!
## The cone for multiplicative extraction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

/-- Cone of prices in 1/w units. -/
@[mk_iff]
structure Admits (v : Profile) (c : LocalIndex K) (t w : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  nn (s) : 0 ≤ p s
  zero : p 0 = 0
  plus {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x y : X → K) :
    p (planeTensor L (x + y)) ≤ p (planeTensor L x) + p (planeTensor L y)
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : Transform v c t L x N y d) :
    p (planeTensor N y) ≤ d ^ w⁻¹ * p (planeTensor L x)

namespace Admits
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {p q : PlaneTensor K → ℝ}

lemma add (hp : Admits v c t w p) (hq : Admits v c t w q) : Admits v c t w (p + q) where
  nn _ := add_nonneg (hp.nn _) (hq.nn _)
  zero := by simp [hp.zero, hq.zero]
  plus L x y := by
    simp only [Pi.add_apply]
    exact (add_le_add (hp.plus ..) (hq.plus ..)).trans (add_add_add_comm ..).le
  pay h := by
    simp only [Pi.add_apply, mul_add]
    exact add_le_add (hp.pay h) (hq.pay h)

lemma smul (hp : Admits v c t w p) (a : ℝ) (ha : 0 ≤ a) :
    Admits v c t w (a • p) where
  nn _ := mul_nonneg ha (hp.nn _)
  zero := by simp [hp.zero]
  plus L x y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp.plus ..) ha
  pay h := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hp.pay h) ha).trans (mul_left_comm ..).le

lemma shift (hp : Admits v c t w p) (s : PlaneTensor K) :
    Admits v c t w (p ∘ (· * s)) := by
  induction s using planeTensor_ind with
  | mk L z =>
    refine ⟨fun _ => hp.nn _, by simp [hp.zero], ?_, ?_⟩
    · intro X _ _ N x y
      simp only [Function.comp_apply, ← planeTensor_tmul,
        show tmul (x+y) z = tmul x z + tmul y z from funext fun _ => add_mul ..]
      exact hp.plus ..
    · intro X Y _ _ _ _ _ _ _ _ _ h
      exact hp.pay (h.right L z)

lemma closed (v : Profile) (c : LocalIndex K) (t w : ℝ) : IsClosed {p | Admits v c t w p} := by
  simp only [admits_iff, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_eq (continuous_apply _) continuous_const
  all_goals
    repeat' refine isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop

def cone (v : Profile) (c : LocalIndex K) (t w : ℝ) : Extract (PlaneTensor K) where
  ok := Admits v c t w
  e := 1
  act x y := y * x
  nonneg hp := hp.nn
  smul hp := hp.smul
  add hp hq := hp.add hq
  shift hp := hp.shift
  unit _ _ := congrArg _ (one_mul _)
  commute _ _ _ _ := congrArg _ (mul_right_comm ..)
  bound s := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => hp.pay (.upper _ _ _ _ _)⟩
  closed := closed ..

lemma find (hp : Admits v c t w p) (he : p 1 = 1) (s : PlaneTensor K) :
    ∃ q, Admits v c t w q ∧ q 1 = 1 ∧ (∀ x y, q (x*y) = q x * q y) ∧
      ∀ b, q s < b → ∀ᶠ n : ℕ in atTop, p (s ^ n) < b ^ n := by
  let E := cone v c t w
  obtain ⟨q,⟨hq,hu⟩,hm,h⟩ := E.find (p := p) ⟨hp,he⟩ s
  refine ⟨q,hq,hu, fun x y => (hm y x).trans (mul_comm ..), ?_⟩
  have iter (n) : (E.act s)^[n] E.e = s ^ n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; rfl
  simpa only [iter] using h

end Admits
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Cost envelope as a starting point for extraction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace Envelope

section

variable (v : Profile) (c : LocalIndex K) (t w : ℝ)
variable [Fintype X] [Nonempty X] (L : Layout Plane X)

def offers (x : X → K) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → X → K), ∑ i, y i = x ∧
    r = ∑ i, cost v c t L (y i) ^ w⁻¹}

def val (x : X → K) := sInf (offers v c t w L x)

lemma single (x : X → K) : cost v c t L x ^ w⁻¹ ∈ offers v c t w L x :=
  ⟨Unit, inferInstance, fun _ => x, by simp, by simp⟩

lemma nonempty (x : X → K) : (offers v c t w L x).Nonempty := ⟨_, single ..⟩

lemma lower (x : X → K) : 0 ∈ lowerBounds (offers v c t w L x) := by
  rintro _ ⟨I,_,y,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (cost_nn ..) _

lemma glb (x : X → K) : IsGLB (offers v c t w L x) (val v c t w L x) :=
  isGLB_csInf (nonempty ..) ⟨_, lower ..⟩

lemma nn (x : X → K) : 0 ≤ val v c t w L x := (glb ..).2 (lower ..)

@[simp] lemma zero : val v c t w L 0 = 0 := by
  refine le_antisymm ((glb ..).1 ?_) (nn ..)
  exact ⟨Empty,inferInstance,0,by simp,by simp⟩

lemma plus (x y : X → K) :
    val v c t w L (x+y) ≤ val v c t w L x + val v c t w L y := by
  apply ((glb ..).add (glb ..)).2
  rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
  exact (glb ..).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩

end

lemma sub_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (s : Finset I) : (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (ha i)
      (Finset.sum_nonneg fun _ _ => ha _) hq.le hq1).trans (add_le_add le_rfl ih)

lemma rms [Fintype I] [Nonempty I] {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ i, a i ^ 2 ≤ Fintype.card I * b ^ 2) :
    ∑ i, a i ^ q ≤ Fintype.card I * b ^ q := by
  have e (x : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ (q/2) = x ^ q := by
    rw [← Real.rpow_natCast_mul hx]; congr 1; push_cast; ring
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have j := (Real.concaveOn_rpow (p := q/2) (by positivity) (by linarith)).le_map_sum
    (t := Finset.univ) (p := fun i => a i ^ 2) (w := fun _ => (Fintype.card I : ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun _ _ => Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum, fun i => e _ (ha i)] at j
  rw [← e b hb, ← inv_mul_le_iff₀ hn]
  exact j.trans (Real.rpow_le_rpow (by positivity) ((inv_mul_le_iff₀ hn).mpr h)
    (by positivity))

variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma fee (v : Profile) (c : LocalIndex K) (t w : ℝ) (L : Layout Plane X) (x : X → K) :
    cost v c t L x ^ w⁻¹ = cold v L x ^ w⁻¹ * obs c x ^ (t/w) := by
  rw [cost, Real.mul_rpow (cold_nn ..) (Real.rpow_nonneg (obs_nn ..) _),
    ← Real.rpow_mul (obs_nn ..), div_eq_mul_inv]

variable [NumberField K]

lemma low (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w)
    (L : Layout Plane X) (x : X → K) :
    obs c x ^ (t/w) ≤ val v c t w L x := by
  have wp := ht.trans_le hw
  apply (glb ..).2
  rintro _ ⟨I,_,y,rfl,rfl⟩
  refine (Real.rpow_le_rpow (obs_nn ..) (obs_sum c y) (by positivity)).trans ?_
  refine (sub_sum (by positivity) ((div_le_one wp).mpr hw) (fun _ => obs_nn ..) _).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [fee]
  by_cases hy : y i = 0
  · simp [hy,Real.zero_rpow (show t/w ≠ 0 by positivity)]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (obs_nn ..) _)
    (Real.one_le_rpow (cold_one_le _ _ hy) (by positivity))

lemma cool_sum (ht : 0 < t) (hw : t ≤ w) [Fintype I] [Nonempty I]
    {M : I → Matrix X Y K} {a b : ℝ}
    (ha : ∀ i, cold v (LX.prod LY) (vec (M i)) ≤ a) (hb : MeanBound c M b) (y) :
    ∑ i, cost v c t LX (M i *ᵥ y) ^ w⁻¹ ≤
    Fintype.card I * ((a * b ^ t) ^ w⁻¹ * cost v c t LY y ^ w⁻¹) := by
  have wp := ht.trans_le hw
  have ap := (cold_nn ..).trans (ha (Classical.arbitrary _))
  simp only [fee]
  calc
    _ ≤ (a * cold v LY y) ^ w⁻¹ * ∑ i, obs c (M i *ᵥ y) ^ (t/w) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (cold_nn ..) ((cold_contract ..).trans
            (mul_le_mul_of_nonneg_right (ha i) (cold_nn ..))) (by positivity))
          (Real.rpow_nonneg (obs_nn ..) _)
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left
          (rms (by positivity) ((div_le_one wp).mpr hw) (fun _ => obs_nn ..)
            (mul_nonneg hb.1 (obs_nn ..)) (hb.sq y))
          (Real.rpow_nonneg (mul_nonneg ap (cold_nn ..)) _)).trans (le_of_eq ?_)
        rw [Real.mul_rpow ap (cold_nn ..), Real.mul_rpow hb.1 (obs_nn ..),
          Real.mul_rpow ap (Real.rpow_nonneg hb.1 _), ← Real.rpow_mul hb.1, div_eq_mul_inv]
        ring

lemma pay (ht : 0 < t) (hw : t ≤ w) {x y d}
    (D : Transform v c t LY y LX x d) :
    val v c t w LX x ≤ d ^ w⁻¹ * val v c t w LY y := by
  apply ((glb ..).mul_left (Real.rpow_nonneg D.nn _)).2
  rintro _ ⟨_,⟨J,_,z,rfl,rfl⟩,rfl⟩
  obtain @⟨I,_,_,M,a,b,ha,hb,e⟩ := D
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I : ℝ) by positivity)
  calc
    _ ≤ ∑ i, ∑ j, cost v c t LX (M i *ᵥ z j) ^ w⁻¹ := by
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i _ => (glb ..).1
          ⟨J,inferInstance, fun j => M i *ᵥ z j, ?_,rfl⟩
        rw [← Matrix.mulVec_sum, e]
    _ ≤ _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => cool_sum ht hw ha hb (z j)

lemma mono (ht : 0 < t) (hw : t ≤ w) {x : X → K} {y : Y → K} (v : Profile) (c : LocalIndex K)
    (e : planeTensor LX x = planeTensor LY y) :
    val v c t w LX x ≤ val v c t w LY y := by
  rcases Raw.obj_eq.mp e with ⟨f,h,h'⟩ | ⟨hx,hy⟩
  · simpa using pay ht hw (v := v) (c := c) (x := x) (y := y) (LX := LX) (LY := LY)
      (.pull h f.injective h')
  · simp [show x = 0 from hx, show y = 0 from hy]

theorem start (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w) :
    ∃ p, Admits v c t w p ∧ p 1 = 1 ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        p (planeTensor L x) = val v c t w L x := by
  have h (s : PlaneTensor K) : ∃ r, ∀ {A : Type} [Fintype A] [Nonempty A]
      (L : Layout Plane A) (x : A → K), s = planeTensor L x → r = val v c t w L x := by
    induction s using planeTensor_ind with
    | mk L y =>
      exact ⟨_, fun _ _ e => le_antisymm (mono ht hw v c e) (mono ht hw v c e.symm)⟩
  choose p hp using h
  have e {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K) :=
    hp _ L x rfl
  refine ⟨p, ⟨?_,?_,?_,?_⟩, ?_, @e⟩
  · intro s
    induction s using planeTensor_ind
    rw [e]; exact nn ..
  · rw [← (planeTensor_zero (LX := ground)).mpr rfl, e, zero]
  · intros; simp only [e]; exact plus ..
  · intros; simp only [e]; exact pay ht hw ‹_›
  · rw [← planeTensor_ground, e]
    apply le_antisymm
    · simpa [cost_ground] using (glb ..).1 (single v c t w ground 1)
    · simpa [obs_unit] using low v c ht hw ground 1

end Envelope
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
# Local prices from the growth of tensor powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

lemma Admits.mint {q} (hq : Admits v c t w q) (he : q 1 = 1)
    (hm : ∀ s r, q (s*r) = q s * q r) (ht : 0 < t) (hw : 0 < w) :
    ∃ P : LocalPrice v c t, P.Weak w ∧ ∀ s, P.val s ^ w⁻¹ = q s := by
  let p (s) := q s ^ w
  have eq (s) : p s ^ w⁻¹ = q s := Real.rpow_rpow_inv (hq.nn s) hw.ne'
  refine ⟨⟨p,{
    tpos := ht
    nn := fun _ => Real.rpow_nonneg (hq.nn _) _
    zero := by simp [p,hq.zero,Real.zero_rpow hw.ne']
    one := by simp [p,he]
    mul := by intro s r; simp [p,hm,Real.mul_rpow (hq.nn s) (hq.nn r)]
    pay := by
      intro X Y _ _ _ _ L N x y d D
      refine (Real.rpow_le_rpow (hq.nn _) (hq.pay D) hw.le).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg D.nn _) (hq.nn _),
        Real.rpow_inv_rpow D.nn hw.ne']
  }⟩, ?_, eq⟩
  intro X _ _ L x y
  let := Fintype.ofFinite X
  change p _ ^ _ ≤ p _ ^ _ + p _ ^ _
  simpa only [eq] using hq.plus L x y

variable [Fintype X] [Nonempty X]

/-- Harvested through powers -/
def PowerGrowth (P : LocalPrice v c t) (w : ℝ) (L : Layout Plane X) (x : X → K) : Prop :=
  ∀ a, P.log L x < a → ∀ᶠ n : ℕ in atTop,
    Envelope.val v c t w (L.pow n) (tpow x n) < Real.exp (n * a) ^ w⁻¹

lemma exists_price [NumberField K] (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w)
    (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) :
    ∃ P : LocalPrice v c t, P.Weak w ∧ PowerGrowth P w L x := by
  have wp := ht.trans_le hw
  obtain ⟨p,hp,he,pe⟩ := Envelope.start v c ht hw
  obtain ⟨q,hq,hqe,hqm,high⟩ := hp.find he (planeTensor L x)
  obtain ⟨P,hP,qP⟩ := hq.mint hqe hqm ht wp
  refine ⟨P,hP, fun a ha => ?_⟩
  have h : q (planeTensor L x) < Real.exp a ^ w⁻¹ := by
    rw [← qP]
    exact Real.rpow_lt_rpow (P.nn _ _) ((P.exp_log L hx).symm.trans_lt (Real.exp_lt_exp.mpr ha))
      (inv_pos.mpr wp)
  filter_upwards [high _ h] with n hn
  rw [← pe, planeTensor_pow, Real.exp_natCast_mul, ← Profile.pow_rpow_comm (Real.exp_pos _).le]
  exact hn

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Cheap splitting at the geometric mean
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma ratio_geom (hu : 0 < u) (ht : 0 < t) {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) (hB : 0 < B) :
    min (a ^ u⁻¹ / A ^ u⁻¹) (b / B) ≤
      (a * b ^ t) ^ (u+t)⁻¹ / (A * B ^ t) ^ (u+t)⁻¹ := by
  rw [← Real.div_rpow ha hA.le, ← Real.div_rpow (by positivity) (by positivity),
    mul_div_mul_comm, ← Real.div_rpow hb hB.le]
  let m := min ((a/A) ^ u⁻¹) (b/B)
  have hm : 0 ≤ m := by unfold m; positivity
  calc
    _ = (m ^ (u+t)) ^ (u+t)⁻¹ :=
        (Real.rpow_rpow_inv hm (by positivity)).symm
    _ ≤ _ := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [Real.rpow_add_of_nonneg hm hu.le ht.le]
        refine mul_le_mul ?_ (Real.rpow_le_rpow hm (min_le_right ..) ht.le)
          (by positivity) (by positivity)
        exact (Real.rpow_le_rpow hm (min_le_left ..) hu.le).trans
          (Real.rpow_inv_rpow (by positivity) hu.ne').le

variable [Fintype X] [Nonempty X]

lemma cold_sum (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s) [Fintype I] (x : I → X → K) :
    cold v LX (∑ i, x i) ^ (v.overhead s)⁻¹ ≤ ∑ i, cold v LX (x i) ^ (v.overhead s)⁻¹ := by
  unfold cold
  rw [show K.subtype ∘ ∑ i, x i = ∑ i, K.subtype ∘ x i from by ext; simp]
  exact v.sum_le hL _ hu

lemma split_some (v : Profile) (c : LocalIndex K) (L : Layout Plane X) (hu : 0 < u) (ht : 0 < t)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x : X → K) :
    let r := cost v c t L x ^ (u+t)⁻¹ / (A * B ^ t) ^ (u+t)⁻¹
    ∃ y, cold v L (x-y) ^ u⁻¹ / A ^ u⁻¹ ≤ r ∧ obs c y / B ≤ r := by
  intro r
  have hr : 0 ≤ r := div_nonneg (Real.rpow_nonneg (cost_nn ..) _) (by positivity)
  rcases min_le_iff.mp (ratio_geom hu ht (cold_nn v L x) (obs_nn c x) hA hB) with hl | hh
  · refine ⟨0, ?_, ?_⟩
    · rw [sub_zero]; exact hl
    · simpa using hr
  · exact ⟨x, by simpa [Real.zero_rpow (inv_pos.mpr hu).ne'] using hr, hh⟩

lemma split_env [NumberField K] (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s) (ht : 0 < t)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {x : X → K}
    (h : Envelope.val v c t (v.overhead s + t) LX x < (A * B ^ t) ^ (v.overhead s + t)⁻¹) :
    ∃ y, cold v LX (x-y) ≤ A ∧ obs c y ≤ B := by
  obtain ⟨_,⟨J,_,z,rfl,rfl⟩,_,hz⟩ := (Envelope.glb ..).exists_between h
  choose y hc ho using fun j => split_some v c LX hu ht hA hB (z j)
  refine ⟨∑ j, y j, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    apply (Real.rpow_le_rpow_iff (cold_nn ..) hA.le (inv_pos.mpr hu)).mp
    refine (cold_sum hL hu _).trans ?_
    rw [← div_le_one (by positivity), Finset.sum_div]
    refine (Finset.sum_le_sum fun j _ => hc j).trans ?_
    rw [← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hz.le
  · refine (obs_sum c y).trans ?_
    rw [← div_le_one hB, Finset.sum_div]
    refine (Finset.sum_le_sum fun j _ => ho j).trans ?_
    rw [← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hz.le

lemma PowerGrowth.split [NumberField K] {P : LocalPrice v c t} {x : X → K}
    (h : PowerGrowth P (v.overhead s + t) LX x) (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s)
    {a b : ℝ} (hab : P.log LX x < a + b*t) :
    ∀ᶠ n : ℕ in atTop, ∃ y,
      cold v (LX.pow n) (tpow x n - y) ≤ Real.exp (n*a) ∧ obs c y ≤ Real.exp (n*b) := by
  filter_upwards [h _ hab] with n hn
  refine split_env ((LX.supp_pow _).trans hL) hu P.tpos (Real.exp_pos _) (Real.exp_pos _) ?_
  rwa [← Real.exp_mul, ← Real.exp_add, mul_assoc, ← mul_add]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Sharpening ordinary sums, including the heat-free dyadic rule
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable [Fintype I] [Nonempty I] [Fintype X] [Fintype Y]

lemma cold_blend [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (x : I → X → K)
    (h : ∀ i, cold v LX (x i) ≤ 1) :
    cold v LX (∑ i, x i) ≤ (Fintype.card I : ℝ) ^ width s := by
  obtain ⟨i,hi⟩ := v.sum hL (fun j => K.subtype ∘ x j)
  unfold cold
  rw [show K.subtype ∘ ∑ i, x i = ∑ i, K.subtype ∘ x i by ext; simp]
  refine hi.trans ?_
  rw [hv.overhead,mul_comm (width s),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_bits]
  exact mul_le_of_le_one_left (by positivity) (h i)

variable [NumberField K]

omit [Nonempty I] in
lemma safe_blend (M : I → Matrix X Y K) (h : ∀ i, Safe c (M i) 1) (t : ℝ) :
    ∃ b, Safe c (∑ i, M i) b ∧ b ^ t = (Fintype.card I : ℝ) ^ heat c t := by
  cases c with
  | none =>
    refine ⟨1, ⟨zero_le_one, fun j k => ?_⟩, by simp [heat]⟩
    rw [Matrix.sum_apply]
    exact dy_sum zero_le_one (fun i => (h i).2 j k)
  | some σ =>
    refine ⟨_, ?_, rfl⟩
    rw [Safe, show (∑ i, M i).map σ = ∑ i, (M i).map σ by ext; simp [Matrix.sum_apply]]
    convert Op.sum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
      show Op _ _ from h i) using 1
    simp

namespace LocalPrice

variable (P : LocalPrice v c t)

lemma shuffle [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (hu : width s + heat c t ≤ u)
    (x : X → K) (y : I → X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, y i j = x (e j)) :
    P.ρ LX (∑ i, y i) ≤ P.ρ LX x * (Fintype.card I : ℝ) ^ u := by
  choose e hl he using h
  let M (i) := policy K (e i)
  obtain ⟨b,hb,eb⟩ := safe_blend M (fun i => .policy c (e i).injective) t
  have hc : cold v (LX.prod LX) (vec (∑ i, M i)) ≤ (Fintype.card I : ℝ) ^ width s := by
    rw [show vec (∑ i, M i) = ∑ i, vec (M i) by ext; simp [vec, Matrix.sum_apply]]
    exact cold_blend hv ((LX.supp_prod _).trans (Set.union_subset hL hL)) _
      (fun i => cold_pure v (policy_pure (hl i)))
  have ok : (∑ i, M i) *ᵥ x = ∑ i, y i := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun i _ =>
      (policy_apply _ _).trans (funext (he i)).symm
  refine (P.pay (.sure _ hc hb ok)).trans ?_
  rw [eb, ← Real.rpow_add (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos) hu)
    (P.nn ..)

lemma sharpen (hv : v.Tight) (hw : 0 < w) (h : P.Weak w) : P.TriangleBound := by
  intro A _ _ L s u hu hu' hL x y
  let := Fintype.ofFinite A
  have high := P.high L ![x,y] hu hw (fun n => h (L.pow n))
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at high
  refine high fun n f => ?_
  let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
  exact P.shuffle hv ((L.supp_pow _).trans hL) hu' (word ![x,y] f)
    (fun g : Profile.fiber f => word ![x,y] g.val)
    (fun g => word_equiv _ _ g.property.symm)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Surplus and its nonnegativity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

def frost (v : Profile) (L : Layout Plane X) (x : X → K) := Real.log (cold v L x)

structure NonzeroIntegral (x : X → K) : Prop where
  ne : x ≠ 0
  int (i) : IsIntegral ℤ (x i)

def priceAt (p : LocalFamily K v t) (c : LocalIndex K) : LocalPrice v c t := (p c).val

lemma priceAt_triangle (p : LocalFamily K v t) (c : LocalIndex K) : (priceAt p c).TriangleBound := (p c).property

variable [NumberField K]

/-- Average arch log price -/
def arch [Finite X] (p : LocalFamily K v t) (L : Layout Plane X) (x : X → K) :=
  𝔼 σ, (priceAt p (some σ)).log L x

def surplus [Finite X] (L : Layout Plane X) (x : X → K) (p : LocalFamily K v t) :=
  arch p L x + (priceAt p none).log L x - 2 * frost v L x

lemma nonneg_of_grown [Fintype X] [Nonempty X] (hb : Height K v)
    (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x)
    (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s)
    (hg : ∀ c, PowerGrowth (priceAt p c) (v.overhead s + t) LX x) :
    0 ≤ surplus LX x p := by
  by_contra! hn
  obtain ⟨δ,hd,d⟩ := exists_between (show 0 < -surplus LX x p / 4 by
    exact div_pos (neg_pos.mpr hn) (by norm_num))
  let a := frost v LX x - δ
  let err (c : LocalIndex K) := ((priceAt p c).log LX x + δ - a) / t
  have ht := (priceAt p none).tpos
  have he : (𝔼 σ, (err (some σ) + err none)) < 0 := by
    rw [Finset.expect_add_distrib,Fintype.expect_const]
    unfold err
    rw [← Finset.expect_div,Finset.expect_sub_distrib,Finset.expect_add_distrib,
      Fintype.expect_const,Fintype.expect_const,← add_div,div_lt_iff₀ ht,zero_mul]
    unfold a
    unfold surplus arch at d
    linarith only [d]
  rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (by positivity), zero_mul] at he
  have ec (c : LocalIndex K) : (priceAt p c).log LX x < a + err c * t := by
    unfold err
    rw [div_mul_cancel₀ _ ht.ne', add_sub_cancel]
    exact lt_add_of_pos_right _ hd
  refine hb LX x hx.ne hx.int (fun σ => err (some σ)) _ δ hd he ?_
  filter_upwards [eventually_all.mpr fun c => (hg c).split hL hu (ec c)] with n h
  obtain ⟨y,hy,hy'⟩ := h none
  exact ⟨fun σ => h (some σ),y,hy,dy_bound (Real.exp_pos _) (obs_none_le.mp hy')⟩

/-- Fundamental product inequality for some LocalFamily (depending on the test x). -/
theorem surplus_survives (hb : Height K v) (hv : v.Tight) (ht : 0 < t)
    [Finite X] (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    ∃ p : LocalFamily K v t, 0 ≤ surplus L x p := by
  let := Fintype.ofFinite X
  let : Nonempty X := (Function.ne_iff.mp hx.ne).nonempty
  obtain ⟨a,b,hab⟩ := exists_pair_ne Plane
  let S := insert a (insert b L.finite_supp.toFinset)
  have hs : 1 < S.card := Finset.one_lt_card.mpr ⟨a,by simp [S],b,by simp [S],hab⟩
  have hL : L.supp ⊆ S := fun i hi => by simp [S,hi]
  have hu := hv.pos hs
  choose P hP hg using fun c => exists_price v c ht (le_add_of_nonneg_left hu.le) L hx.ne
  exact ⟨fun c => ⟨P c, (P c).sharpen hv (add_pos hu ht) (hP c)⟩,
    nonneg_of_grown hb _ hx hL hu hg⟩

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

/-!
## Log price bookkeeping
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma LocalPrice.log_le {P : LocalPrice v c t} [Finite X] {x : X → K}
    (hx : x ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ Real.exp a) : P.log LX x ≤ a := by
  rwa [← Real.exp_le_exp, P.exp_log _ hx]

lemma LocalPrice.log_add_le {P : LocalPrice v c t} [Finite X] [Finite Y] {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ Real.exp a * P.ρ LY y) :
    P.log LX x ≤ a + P.log LY y := by
  apply LocalPrice.log_le hx
  rwa [Real.exp_add, P.exp_log _ hy]

lemma two_exp (a : ℝ) : Real.exp (a * Real.log 2) = 2 ^ a := by
  rw [mul_comm,Real.exp_mul,Real.exp_log (by norm_num)]

lemma LocalPrice.log_charge {P : LocalPrice v c t} [Finite X] [Finite Y] {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ 2 ^ a * P.ρ LY y) :
    P.log LX x ≤ a * Real.log 2 + P.log LY y :=
  LocalPrice.log_add_le hx hy (by rwa [two_exp])

lemma sturdy_ground : NonzeroIntegral (1 : Unit → K) := ⟨one_ne_zero, fun _ => isIntegral_one⟩

lemma sturdy_mul {x : X → K} {y : Y → K} (hx : NonzeroIntegral x) (hy : NonzeroIntegral y) :
    NonzeroIntegral (tmul x y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy.ne
  exact ⟨fun h => mul_ne_zero hi hj (congrFun h (i,j)), fun p => (hx.int _).mul (hy.int _)⟩

section
variable [Fintype I] {A : I → Type}

lemma tpi_nz {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) : tpi x ≠ 0 := by
  choose f h using fun i => Function.ne_iff.mp (hx i)
  exact fun h' => Finset.prod_ne_zero_iff.mpr (fun i _ => h i) (congrFun h' f)

lemma sturdy_prod {x : ∀ i, A i → K} (hx : ∀ i, NonzeroIntegral (x i)) : NonzeroIntegral (tpi x) :=
  ⟨tpi_nz fun i => (hx i).ne, fun j =>
    (integralClosure ℤ K).prod_mem fun i _ => (hx i).int (j i)⟩

variable [∀ i, Finite (A i)] (v : Profile) (L : ∀ i, Layout Plane (A i))

lemma cold_prod [∀ i, Nonempty (A i)] (x : ∀ i, A i → K) :
    cold v (Layout.pi L) (tpi x) = ∏ i, cold v (L i) (x i) := by
  unfold cold
  rw [show K.subtype ∘ tpi x = tpi (fun i => K.subtype ∘ x i) by ext; simp, v.prod]

lemma frost_prod [∀ i, Nonempty (A i)] {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    frost v (Layout.pi L) (tpi x) = ∑ i, frost v (L i) (x i) := by
  unfold frost
  rw [cold_prod, Real.log_prod (fun i _ => (cold_pos _ _ (hx i)).ne')]

lemma arch_prod [NumberField K] {v : Profile} (p : LocalFamily K v t) {x : ∀ i, A i → K}
    (hx : ∀ i, x i ≠ 0) :
    arch p (Layout.pi L) (tpi x) = ∑ i, arch p (L i) (x i) := by
  unfold arch
  simp only [LocalPrice.log_prod _ _ hx]
  rw [Finset.expect_sum_comm]

end

lemma exp_frost [Finite X] [Nonempty X] (v : Profile) (L : Layout Plane X)
    {x : X → K} (hx : x ≠ 0) :
    Real.exp (frost v L x) = cold v L x := Real.exp_log (cold_pos v L hx)

lemma frost_shift [Finite X] [Nonempty X] (hv : Stable v) (z : Plane)
    (L : Layout Plane X) (x : X → K) :
    frost v (L.map (z + ·)) x = frost v L x := by unfold frost cold; rw [hv]

lemma dy_sturdy [Finite X] [Nonempty X] [NumberField K] (P : LocalPrice v none t)
    (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    P.log L x ≤ frost v L x := by
  let := Fintype.ofFinite X
  apply LocalPrice.log_le hx.ne
  rw [exp_frost _ _ hx.ne]
  exact (P.upper L x).trans (mul_le_of_le_one_right (cold_nn ..)
    (Real.rpow_le_one (obs_nn ..) (obs_none_le.mpr fun i => dy_integral (hx.int _)) P.tpos.le))

def LocalFamily.shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) : LocalFamily K v t :=
  fun c => ⟨(priceAt p c).shift hv z, LocalPrice.TriangleBound.shift (priceAt_triangle p c) hv z⟩

variable [NumberField K] [Finite X] [Finite Y]

lemma continuous_arch (L : Layout Plane X) (x : X → K) :
    Continuous (fun p : LocalFamily K v t => arch p L x) := by
  simp only [arch,Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun σ _ =>
    (LocalPrice.continuous_log L x).comp (continuous_subtype_val.comp (continuous_apply (some σ))))
    |>.div_const _

lemma continuous_surplus (L : Layout Plane X) (x : X → K) :
    Continuous (surplus L x : LocalFamily K v t → ℝ) :=
  ((continuous_arch L x).add
    ((LocalPrice.continuous_log L x).comp (continuous_subtype_val.comp
      (continuous_apply none)))).sub continuous_const

lemma surplus_ground (p : LocalFamily K v t) : surplus ground 1 p = 0 := by
  simp [surplus,arch,frost,LocalPrice.log]

variable [Nonempty X] [Nonempty Y]

lemma surplus_mul (L : Layout Plane X) (N : Layout Plane Y) {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) (p : LocalFamily K v t) :
    surplus (L.prod N) (tmul x y) p = surplus L x p + surplus N y p := by
  simp only [surplus,arch,frost,cold_tmul,LocalPrice.log_mul _ _ _ hx hy,Finset.expect_add_distrib]
  rw [Real.log_mul (cold_pos _ _ hx).ne' (cold_pos _ _ hy).ne']
  ring

lemma surplus_shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) (L : Layout Plane X) (x) :
    surplus L x (LocalFamily.shift hv z p) = surplus (L.map (z + ·)) x p := by
  unfold surplus
  rw [frost_shift hv]; rfl

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
