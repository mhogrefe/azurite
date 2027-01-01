/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Crossings.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Words
public import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.LogPrice

set_option linter.all false -- as in the upstream build

section

/-!
## Primitives for one bit crossing
A certain ±1/0 gadget and reverse direction in asymmetric
roles: cold upper both ways, cheap dyadic forward.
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

namespace Crossing

abbrev Ends := Bool × Bool
abbrev Frame := Ends × Bool

def ends (p q : Plane) : Layout Plane Ends := Layout.wire p q Bool
abbrev center (p q : Plane) := Layout.atom (midpoint ℝ p q) Bool
abbrev stage (p q : Plane) := (ends p q).prod (center p q)

variable (K)

/-- Sign -/
def bell (u : Ends) : K := if u.1 && u.2 then -1 else 1

def strike (u : Frame) : K := bell K (u.1.1, u.2) * bell K (u.1.2, u.2)

def bend (u : Frame) : K :=
  if u.1.1 = u.1.2 then bell K (u.1.1, u.2) / 2 else 0

def hint (u : Ends) : Ends := (u.1 ^^ u.2, u.1 ^^ u.2)

lemma reverse (u e : Ends) :
    ∑ c, strike K (u,c) * bend K (e,c) = if e = hint u then 1 else 0 := by
  rcases u with ⟨_|_,_|_⟩ <;> rcases e with ⟨_|_,_|_⟩ <;>
    norm_num [strike,bend,bell,hint]

lemma strike_sign (u : Frame) : strike K u = 1 ∨ strike K u = -1 := by
  unfold strike bell; split_ifs <;> simp

variable (p q : Plane)

lemma ends_supp : (ends p q).supp ⊆ (↑({p,q} : Finset Plane) : Set Plane) := by
  push_cast
  exact (Layout.supp_prod ..).trans
    ((Set.union_subset_union (Layout.supp_atom p Bool) (Layout.supp_atom q Bool)).trans
      (by simp [Set.subset_def]))

lemma left : dist p (midpoint ℝ p q) = dist p q / 2 := by
  rw [dist_comm,dist_midpoint_left]
  norm_num
  ring

lemma right : dist q (midpoint ℝ p q) = dist p q / 2 := by
  rw [midpoint_comm,left,dist_comm]

lemma two (hv : v.Tight)
    (A B C : Bool → Bool → K) {x : Frame → K}
    (h : ∀ u, x u = ∑ i, A i u.1.1 * B i u.1.2 * C i u.2) :
    cold v (stage p q) x ≤ 2 ^ dist p q := by
  let s := ({p,q,midpoint ℝ p q} : Finset Plane)
  have ws : width s = dist p q := by
    rw [Cap.width_triangle,perim3]
    rw [right,dist_comm _ p,left]
    ring
  have supp : (stage p q).supp ⊆ (s : Set Plane) := by
    refine (Layout.supp_prod ..).trans
      ((Set.union_subset_union (ends_supp p q) (Layout.supp_atom ..)).trans ?_)
    unfold s; push_cast; simp [Set.subset_def]
  let term i (u : Frame) := A i u.1.1 * B i u.1.2 * C i u.2
  have pur (i) : (stage p q).Pure (term i) :=
    (((show (stage p q).At p (fun u => A i u.1.1)
          from fun _ _ h => congrArg _ (h.1.1 rfl)).pure).mul
      ((show (stage p q).At q (fun u => B i u.1.2)
          from fun _ _ h => congrArg _ (h.1.2 rfl)).pure)).mul
      ((show (stage p q).At (midpoint ℝ p q) (fun u => C i u.2)
          from fun _ _ h => congrArg _ (h.2 rfl)).pure)
  have e : K.subtype ∘ x = ∑ i, K.subtype ∘ term i := by
    ext; simp [h,term]
  rw [cold, e]
  refine (v.bound_sum supp (p := 0) (fun i => ?_)).trans ?_
  · rw [Real.rpow_zero]
    exact cold_pure v (pur i)
  simp [hv.overhead,ws]

lemma cold_strike (hv : v.Tight) :
    cold v (stage p q) (strike K) ≤ 2 ^ dist p q := by
  refine two K p q hv (fun i a => bell K (a,i)) (fun i b => bell K (b,i))
    (fun i c => if i = c then 1 else 0) ?_
  intro u
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl

lemma cold_bend (hv : v.Tight) :
    cold v (stage p q) (bend K) ≤ 2 ^ dist p q := by
  refine two K p q hv (fun i a => if i = a then 1 else 0)
    (fun i b => if i = b then 1 else 0) (fun i c => bell K (i,c)/2) ?_
  intro u
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl

/-- Nat log dyadic charge for one strike of length g. -/
def zinc (t g : ℝ) := (g-t)*Real.log 2 + t^2*Real.log 2^2/(2*g)

variable {K}

/-- Soft sum of 0 and −t log 2 at temperature d. -/
lemma zinc_soft {d : ℝ} (hd : 0 < d) (t : ℝ) :
    1 + (((2:ℝ)⁻¹)^t)^d⁻¹ ≤ Real.exp (zinc t (2*d) / 2)^d⁻¹ := by
  let a := t * Real.log 2 / (2*d)
  have e : (2:ℝ)⁻¹ = Real.exp (-Real.log 2) := by rw [Real.exp_neg,Real.exp_log (by norm_num)]
  rw [e, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul,
    show -Real.log 2 * t * d⁻¹ = -a + -a by unfold a; ring,
    show zinc t (2*d) / 2 * d⁻¹ = Real.log 2 + (-a + a^2/2) by
      unfold zinc a; field_simp; ring]
  rw [Real.exp_add (Real.log 2),Real.exp_add (-a) (a^2/2),Real.exp_log (by norm_num)]
  calc
    _ = Real.exp (-a) * (Real.exp a + Real.exp (-a)) := by
      rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.exp_add]
    _ = 2 * (Real.exp (-a) * Real.cosh a) := by rw [Real.cosh_eq]; ring
    _ ≤ _ := by gcongr; exact Real.cosh_le_exp_half_sq _

lemma dy_pure [Fintype X] [Nonempty X] (P : LocalPrice v none t)
    {x : X → K} {a : ℝ} (h : LX.Pure x) (ha : ∀ i, dy (x i) ≤ a) :
    P.ρ LX x ≤ a ^ t := by
  refine (P.upper ..).trans ?_
  simpa only [one_mul,cost] using mul_le_mul (cold_pure v h) (Real.rpow_le_rpow
    (obs_nn ..) (obs_none_le.mpr ha) P.tpos.le)
    (Real.rpow_nonneg (obs_nn ..) _) zero_le_one

variable [NumberField K]

lemma dy_bell {d : ℝ} (hd : 0 < d) (e : dist p q = d)
    (P : LocalPrice v none t) (hr : P.TriangleBound) :
    P.ρ (ends p q) (bell K) ≤ Real.exp (zinc t (2*d) / 2) := by
  let L := ends p q
  let r (u : Ends) : K := (-2) * if u = (true,true) then 1 else 0
  have pure : L.Pure r := (L.pure_const (-2)).mul
    (Layout.pure_eq L.local_id (L.local_const L (true,true)))
  have small (u) : dy (r u) ≤ (2:ℝ)⁻¹ := by
    unfold r
    split
    · rw [mul_one, ← neg_one_mul (2:K)]
      exact (dy_mul ..).trans (by
        simpa only [one_mul] using mul_le_mul
          (dy_integral (x := (-1:K)) isIntegral_one.neg) (dy_cost (K := K)) (dy_nn _) zero_le_one)
    · simp
  have one : P.ρ L 1 ≤ 1 := by
    simpa using (dy_pure P (x := 1) (a := 1) (L.pure_const 1) (by simp))
  have eqn : bell K = 1 + r := by ext ⟨_|_,_|_⟩ <;> norm_num [bell,r]
  rw [eqn]
  apply (Real.rpow_le_rpow_iff (P.nn ..) (by positivity) (inv_pos.mpr hd)).mp
  refine (hr hd ?_ (ends_supp p q) 1 r).trans (le_trans ?_ (zinc_soft hd t))
  · simp [Cap.width_pair,e,heat]
  · exact add_le_add (Real.rpow_le_one (P.nn ..) one (by positivity))
      (Real.rpow_le_rpow (P.nn ..) (dy_pure P pure small) (by positivity))

lemma dy_strike (h : p ≠ q) (P : LocalPrice v none t) (hr : P.TriangleBound) :
    P.ρ (stage p q) (strike K) ≤ Real.exp (zinc t (dist p q)) := by
  let m := midpoint ℝ p q
  have loc : (stage p q).Local ((ends p m).prod (ends q m))
      (fun u => ((u.1.1,u.2), (u.1.2,u.2))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.1.2,e.2⟩⟩
  have hp := half_pos (dist_pos.mpr h)
  refine (P.pay (Transform.pull (y := tmul (bell K) (bell K)) loc ?_ (fun _ => rfl))).trans ?_
  · rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
    simp +contextual
  · rw [one_mul,P.mul]
    refine (mul_le_mul (dy_bell p m hp (left ..) P hr) (dy_bell q m hp (right ..) P hr)
      (P.nn ..) (by positivity)).trans ?_
    rw [← Real.exp_add,add_halves,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Crossing
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

/-!
## A braid of paired readings; crossing tensor and its thermal quotes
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

open Crossing

variable {L L' : Layout Plane X}

/-- Paired move: the two opposite transmissions have matching endpoints. -/
structure Braid (L L' : Layout Plane X) (I : Type) where
  p : I → Plane
  q : I → Plane
  read : I → X → Ends
  pos i : p i ≠ q i
  loc i : L.Local (ends (p i) (q i)) (read i)
  exit s x y : L.rel s x y →
    (∀ i, q i = s → (read i x).1 = (read i y).1) →
    (∀ i, p i = s → (read i x).2 = (read i y).2) → L'.rel s x y

namespace Braid
variable (b : Braid L L' I)

def gap (i) := dist (b.p i) (b.q i)
abbrev boards := Layout.pi fun i => stage (b.p i) (b.q i)
abbrev slots := Layout.pi fun i => ends (b.p i) (b.q i)
abbrev spine := Layout.pi fun i => center (b.p i) (b.q i)
abbrev deck := L.prod b.spine

def key (z : X × (I → Bool)) (i : I) : Frame := (b.read i z.1,z.2 i)

lemma here : b.deck.Local b.boards b.key :=
  fun _ _ _ e i => ⟨b.loc i _ e.1,e.2 i⟩

variable [Fintype I]

def turn (x : X → K) (z) := x z.1 * tpi (fun _ => strike K) (b.key z)

lemma sturdy {x : X → K} (hx : NonzeroIntegral x) : NonzeroIntegral (b.turn x) := by
  constructor
  · intro h
    refine hx.ne (funext fun j => ?_)
    simpa [turn,key,tpi,strike,bell] using congrFun h (j,fun _ => false)
  · intro z
    refine (hx.int _).mul (IsIntegral.prod _ fun i _ => ?_)
    change IsIntegral ℤ (strike K (b.key z i))
    rcases strike_sign K (b.key z i) with h|h
    · rw [h]; exact isIntegral_one
    · rw [h]; exact isIntegral_one.neg

lemma cold_boards (v : Profile) {f : Frame → K}
    (hf : ∀ i, cold v (stage (b.p i) (b.q i)) f ≤ 2^b.gap i) :
    cold v b.boards (tpi (fun _ => f)) ≤ 2^(∑ i, b.gap i) := by
  rw [cold_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact Finset.prod_le_prod₀ (fun _ _ => cold_nn ..) (fun _ _ => hf _)

variable [Fintype X] [Nonempty X]

lemma arch_deal (hv : v.Tight) (σ : K →+* ℂ) (x : X → K) :
    Transform v (some σ) t L x b.deck (b.turn x)
      (2^(∑ i, b.gap i) * ((2:ℝ)^((Fintype.card I:ℝ)/2))^t) := by
  let f := tpi (fun _ : I => strike K)
  let M := Matrix.of fun z j => f (b.key z) * if z.1 = j then 1 else 0
  refine .sure M ?_ ?_ ?_
  · refine (cold_mono v ?_).trans (b.cold_boards v (fun _ => cold_strike K _ _ hv))
    have here' := b.deck.local_fst L
    exact Layout.res_pull_mul f (b.here.comp here')
      (Layout.pure_eq ((L.local_fst b.spine).comp here') (b.deck.local_snd L))
  · refine Op.of_sq (by positivity) (fun u => ?_)
    have mag r : ‖σ (f r)‖ = 1 := by
      unfold f tpi
      rw [map_prod,norm_prod]
      exact Finset.prod_eq_one fun i _ => by
        rcases strike_sign K (r i) with h|h <;> simp [h]
    have out z : ‖((M.map σ) *ᵥ u) z‖ = ‖u z.1‖ := by
      simp [Matrix.mulVec,dotProduct,M,apply_ite σ,mag]
    simp_rw [eu_sq,out]
    rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2),add_halves,Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · ext z; simp [Matrix.mulVec,dotProduct,M,turn,f,mul_comm]

variable [NumberField K]

lemma arch_turn (hv : v.Tight) (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x) :
    arch p b.deck (b.turn x) ≤ (∑ i, (b.gap i + t/2)) * Real.log 2 + arch p L x := by
  let n := ∑ i, (b.gap i + t/2)
  have linear (σ) :
      (priceAt p (some σ)).log b.deck (b.turn x) ≤
        n * Real.log 2 + (priceAt p (some σ)).log L x := by
    refine LocalPrice.log_charge (b.sturdy hx).ne hx.ne ?_
    have e : n = (∑ i, b.gap i) + (Fintype.card I : ℝ) / 2 * t := by
      simp [n,Finset.sum_add_distrib]; ring
    rw [e, Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    exact (priceAt p (some σ)).pay (b.arch_deal hv σ x)
  simpa [arch,n,Finset.expect_add_distrib] using Finset.expect_le_expect
    (fun σ (_ : σ ∈ Finset.univ) => linear σ)

lemma dy_turn (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x) :
    (priceAt p none).log b.deck (b.turn x) ≤
      ∑ i, zinc t (b.gap i) + frost v L x := by
  refine le_trans ?_ (add_le_add le_rfl (dy_sturdy (priceAt p none) L hx))
  let P := priceAt p none
  refine LocalPrice.log_add_le (b.sturdy hx).ne hx.ne ?_
  have loc : b.deck.Local (L.prod b.boards) (fun z => (z.1,b.key z)) :=
    (L.local_fst _).prod b.here
  have hin : Function.Injective (fun z => (z.1,b.key z)) := by
    intro u z h
    exact Prod.ext (Prod.mk.inj h).1
      (funext fun i => congrArg (fun p => (p.2 i).2) h)
  refine (P.pay (Transform.pull (y := tmul x (tpi (fun _ => strike K))) loc hin
    (fun _ => rfl))).trans ?_
  rw [one_mul,P.mul,P.prod,mul_comm,Real.exp_sum]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => P.nn ..) (fun i _ =>
      dy_strike _ _ (b.pos i) P (priceAt_triangle p none))) (P.nn ..)

end Braid
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
