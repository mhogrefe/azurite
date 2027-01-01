/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Bridge.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.Price
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic.DeriveFintype
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade
public import Azurite.Theory.Schanuel.MixedTate.Obstruction.RelaySpec
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Azurite.Theory.Schanuel.Tensor.Robust.AmplifierSpec
public import Azurite.Theory.Schanuel.Schanuel.TensorPrice.Tensor
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Height
public import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Local
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Basic
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Scale
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Eigenvector
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Pi
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.CompactSelection
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Compact
public import Azurite.Theory.Schanuel.PeriodRelations.ModularFlow.Bases
public import Azurite.Theory.Schanuel.PeriodRelations.ModularFlow.Inequality
public import Azurite.Theory.Schanuel.PeriodRelations.ModularFlow.Kernel
public import Azurite.Theory.Schanuel.PeriodRelations.TensorCost.Profiles
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Crossings
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Kernel
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.LogPrice
public import Azurite.Theory.Schanuel.Tensor.Robust.Twirl

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
# Lower bounds on price gains from random matrix estimates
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

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

variable [Fintype X] [Nonempty X]

def PriceGain (v : Profile) (t : ℝ) (L : Layout Plane X) (x : X → K) (gain : ℝ) : Prop :=
  ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (N : Layout Plane A) (y : A → K),
    NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t), P.log N y - frost v N y ≤
      P.log L x - gain * Real.log 2

lemma rate {A : Reso} {val r : ℝ} (hv : v.Tight) (h : A.Ready val r) :
    (2:ℝ)^val ≤ A.price v := by
  have hp : 0 < A.price v := by
    apply lt_of_le_of_ne (v.nonneg _ _)
    intro h0
    change 0 = A.price v at h0
    obtain ⟨B,q,hB,hg⟩ := h 1 zero_lt_one
    obtain ⟨n, hn, g⟩ := ((eventually_gt_atTop 0).and hg).exists
    have hh := g.price_le hv.good
    rw [Reso.price_pow, hB.2 v hv, Reso.price_pow, ← h0, zero_pow hn.ne', zero_mul] at hh
    exact not_lt_of_ge hh (by positivity)
  have e : (2:ℝ) ^ Real.logb 2 (A.price v) = A.price v :=
    Real.rpow_logb (by norm_num) (by norm_num) hp
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (h.lower hv e.symm)).trans e.le

lemma stamp [Fintype I] [Nonempty I] (hv : v.Tight)
    {x : X → K} (hx : NonzeroIntegral x) {A : Reso} {val gain r b : ℝ}
    (ready : A.Ready val r) (k : I → Matrix A.X X ℂ)
    (ki : ∀ i a j, k i a j ∈ Reso.ints)
    (send : ∀ i, k i *ᵥ (K.subtype ∘ x) = A.T)
    (paid : ∀ i, Cost v (A.L.prod LX) (vec (k i)) (val - gain))
    (rms : ∀ z, 𝔼 i, eu (k i *ᵥ z) ^ 2 ≤ ((2:ℝ)^b)^2 * eu z ^ 2) :
    PriceGain v t LX x (gain - b*t) := by
  change ∀ i a j, ∃ n : ℤ, Int.cast n = k i a j at ki
  choose m hm using ki
  let M i : Matrix A.X X K := Matrix.of fun a j => m i a j
  have lift (σ : K →+* ℂ) i : (M i).map σ = k i := by ext; simp [M,hm]
  have sent i : K.subtype ∘ (M i *ᵥ x) = A.T := by rw [toss, lift, send]
  let i₀ : I := Classical.arbitrary _
  let y := M i₀ *ᵥ x
  have out : (2:ℝ)^val ≤ cold v A.L y := by
    rw [cold,sent]
    exact rate hv ready
  have hy : y ≠ 0 := by
    intro e
    rw [e,cold_zero] at out
    exact not_lt_of_ge out (by positivity)
  refine ⟨_,inferInstance,inferInstance,A.L,y,⟨hy,fun a => ?_⟩, fun σ P => ?_⟩
  · exact IsIntegral.sum _ (fun j _ => (isIntegral_intCast _).mul (hx.int j))
  · have trade : Transform v (some σ) t LX x A.L y (2^(val-gain) * ((2:ℝ)^b)^t) := by
      refine .random M (fun i => ?_) ⟨by positivity, fun z => ?_⟩ (fun i => ?_)
      · have h := paid i; rw [← lift K.subtype] at h; exact h
      · simp_rw [lift]
        rw [mul_assoc, ← Fintype.card_mul_expect]
        exact mul_le_mul_of_nonneg_left (rms z) (by positivity)
      · exact funext fun j => K.subtype.injective
          (congrFun ((sent i).trans (sent i₀).symm) j)
    have p : P.log A.L y ≤
        Real.log 2 * (val - gain) + Real.log 2 * b * t + P.log LX x := by
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add,
        ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        mul_assoc _ b t, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        Real.rpow_mul (by norm_num : (0:ℝ)≤2), P.exp_log _ hy, P.exp_log _ hx.ne]
      exact P.pay trade
    have d := Real.log_le_log (by positivity) out
    rw [Real.log_rpow (by norm_num)] at d
    unfold frost
    linarith only [d,p]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Price gains from averaging a separated kernel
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

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

open Robust Robust.Twirl

lemma expect_post {Y B : Type} [Fintype Y] [Fintype B] [Fintype I]
    (m : B × Y → ℂ) {r s : ℝ} (hm : ∑ y, ∑ b, ‖m (b,y)‖ ≤ r)
    (w : I → B → ℂ) (hs : 0 ≤ s) (h : ∀ b, 𝔼 i, ‖w i b‖^2 ≤ s) :
    𝔼 i, eu (fun y => ∑ b, m (b,y) * w i b)^2 ≤ r^2 * s := by
  have hr : 0 ≤ r := (by positivity : (0:ℝ) ≤ ∑ y, ∑ b, ‖m (b,y)‖).trans hm
  simp_rw [eu_sq]
  rw [Finset.expect_sum_comm, sq, mul_assoc]
  refine le_trans (b := ∑ y, r * ∑ b, ‖m (b,y)‖ * s) (Finset.sum_le_sum fun y _ => ?_) ?_
  · have hy : ∑ b, ‖m (b,y)‖ ≤ r := le_trans
      (Finset.single_le_sum (f := fun y => ∑ b, ‖m (b,y)‖) (by intros; positivity)
        (Finset.mem_univ y)) hm
    refine le_trans (b := 𝔼 i, r * ∑ b, ‖m (b,y)‖ * ‖w i b‖^2)
      (Finset.expect_le_expect fun i _ => ?_) ?_
    · refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _)
        (le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity)))
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (by intros; positivity) (by intros; positivity)
        (by intros; rw [norm_mul]; exact le_of_eq (by ring))
    · rw [← Finset.mul_expect, Finset.expect_sum_comm]
      gcongr with b
      rw [← Finset.mul_expect]
      gcongr
      exact h b
  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    gcongr

variable [AddCommGroup X] [Fintype X]
variable {B : Type} [Fintype B] [Nonempty B] {LB : Layout Plane B}

lemma payout (hv : v.Tight)
    {x : X → K} (hx : NonzeroIntegral x)
    (H : AddSubgroup X) {n : ℝ} (hn : (Fintype.card H : ℝ) = 2^n)
    (bit : Binary LX) (indicate : K.subtype ∘ x = fun i => ind (i ∈ H))
    (j : X × B → ℂ)
    (free : (LX.prod LB).Pure j)
    (bin : ∀ p, j p = 0 ∨ j p = 1)
    (sep : ∀ i i' b, j (i,b) ≠ 0 → j (i',b) ≠ 0 → i - i' ∈ H → i = i')
    {P : B → ℂ} (send : ∀ b, ∑ i, (K.subtype ∘ x) i * j (i,b) = P b)
    {g r d : ℝ} (cash : Cash LB P g r d) :
    PriceGain v t LX x (g - (d - n/2)*t) := by
  obtain ⟨A,val,m,ready,mi,paid,deliver,mass⟩ := cash
  -- shifted query
  let js (s : Seed H) i b := phase H s (i + -s.1.val) * j (i + -s.1.val,b)
  let k s : Matrix A.X X ℂ := Matrix.of fun a i => ∑ b, m (b,a) * js s i b
  have act s z : k s *ᵥ z = fun a => ∑ b, m (b,a) * (∑ i, run H s z i * j (i,b)) := by
    ext a
    simp only [Matrix.mulVec,dotProduct,k,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => (Fintype.sum_equiv
      (Equiv.addRight s.1.val) _ _ fun i => by simp [js, run, mul_comm, mul_left_comm]).symm)
  refine stamp hv hx ready k (fun s a i => ?_) (fun s => ?_) (fun s => ?_) (fun z => ?_)
  · refine Subring.sum_mem _ fun b _ => mul_mem (mi _) (mul_mem ?_ ?_)
    · rcases bit.sign (phase H s) (i + -s.1.val) with e|e <;> simp [e]
    · rcases bin (i + -s.1.val,b) with e|e <;> simp [e]
  · rw [act,indicate,run_ind,← indicate]
    simp_rw [send,mul_comm _ (P _),deliver]
  · let R := (A.L.prod LX).prod LB
    have loc : R.Local LX (fun z => z.1.2 + -s.1.val) := fun _ _ _ h => bit.translate _ _ h.1.2
    have j' : R.Pure (fun z => js s z.1.2 z.2) := ((bit.pure (phase H s)).pull loc).mul
      (free.pull (fun _ _ _ h => ⟨loc _ h,h.2⟩))
    exact ((((flatTest_iff.mp paid v hv).pull (fun _ _ _ h => ⟨h.2,h.1.1⟩) : Cost v R
      (fun z => m (z.2,z.1.1)) (val-g)).mul (Cost.pure j')).contract).mono (add_zero _).le
  · simp_rw [act]
    refine le_trans (expect_post m mass _ (s := energy z / Fintype.card H)
      (div_nonneg (energy_nonneg _) (by positivity)) (fun b => ?_)) ?_
    · let S := Finset.univ.filter (fun i => j (i,b) ≠ 0)
      have e s : ∑ i, run H s z i * j (i,b) = ∑ i ∈ S, run H s z i := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by rcases bin (i,b) with h|h <;> simp [h]
      simpa only [e] using expect_sq_sum_le H z S (fun i hi i' hi' =>
        sep i i' b (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2)
    · have q : ((2:ℝ)^(n/2))^2 = (2:ℝ)^n := by rw [sq, ← Real.rpow_add two_pos, add_halves]
      rw [Real.rpow_sub two_pos, div_pow, q, hn, eu_sq, energy, div_mul_comm, mul_comm]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
# Selection of a family of prices with sharp label bounds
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

abbrev die (s : Finset Plane) := OAI.NumberTheory.Transcendence.Tensor.broadcast s (ZMod 2)

abbrev face (K : Subfield ℂ) (s : Finset Plane) := shared s (ZMod 2) K

def par (t : ℝ) (s : Finset Plane) := (width s + t/2) * Real.log 2

/-- label redemption goal -/
def LabelApprox (K : Subfield ℂ) (v : Profile) (t : ℝ) : Prop :=
  ∀ s : Finset Plane, s.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Plane),
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (L : Layout Plane A) (y : A → K),
      NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t),
        P.log L y - frost v L y ≤
        ∑ i, (P.log ((die s).map (z i + ·)) (face K s) - par t s + ε)

variable [NumberField K]

def scores (K : Subfield ℂ) [NumberField K] (v : Profile) (t : ℝ) :
    AddSubmonoid (LocalFamily K v t → ℝ) where
  carrier := {f | ∃ (A : Type) (_ : Finite A) (_ : Nonempty A)
    (L : Layout Plane A) (x : A → K), NonzeroIntegral x ∧ f = surplus L x}
  zero_mem' := ⟨Unit, inferInstance, inferInstance, ground,1,sturdy_ground,
    funext fun p => (surplus_ground p).symm⟩
  add_mem' := by
    rintro _ _ ⟨A,_,_,L,x,hx,rfl⟩ ⟨B,_,_,N,y,hy,rfl⟩
    exact ⟨A × B,inferInstance,inferInstance,L.prod N,_,sturdy_mul hx hy,
      funext fun p => (surplus_mul L N hx.ne hy.ne p).symm⟩

def scoreSystem (hb : Height K v) (hv : v.Tight) (hk : Stable v) (ht : 0 < t) :
    ScoreSystem Plane (LocalFamily K v t) where
  shift := LocalFamily.shift hk
  base p := funext fun c => Subtype.ext ((priceAt p c).shift_zero hk)
  compose z y p := funext fun c => Subtype.ext ((priceAt p c).shift_add hk z y)
  score := scores K v t
  stable := by
    rintro _ ⟨A,_,_,L,x,hx,rfl⟩ z
    exact ⟨A,inferInstance,inferInstance,L.map (z + ·),x,hx,
      funext fun p => surplus_shift hk z p L x⟩
  win := by
    rintro _ ⟨A,_,_,L,x,hx,rfl⟩
    exact surplus_survives hb hv ht L hx

/-- Shortfall with sign (nonpositive) -/
def dent (s : Finset Plane) (p : LocalFamily K v t) := arch p (die s) (face K s) - par t s

variable (hb : Height K v) (hv : v.Tight) (hk : Stable v) (ht : 0 < t)

omit [NumberField K] in
lemma die_le (hv : v.Tight) (hs : s.Nonempty) {σ : K →+* ℂ} (P : LocalPrice v (some σ) t) :
    P.log (die s) (face K s) ≤ par t s := by
  apply LocalPrice.log_le (label_ne _ _)
  rw [par,two_exp]
  simpa [LocalPrice.label,ZMod.card] using P.label_le hv hs (ZMod 2)

lemma dent_penalty (h : LabelApprox K v t) (hs : s.Nonempty) :
    dent s ∈ (scoreSystem hb hv hk ht).penalties := by
  refine ⟨?_, (continuous_arch ..).sub continuous_const, ?_⟩
  · intro ε he
    obtain ⟨I,_,_,z,A,_,_,L,y,hy,w⟩ := h s hs ε he
    refine ⟨I,inferInstance,inferInstance,z,surplus L y,
      ⟨A,inferInstance,inferInstance,L,y,hy,rfl⟩, fun p => ?_⟩
    have gain := Finset.expect_le_expect (s := Finset.univ)
      (fun σ _ => w σ (priceAt p (some σ)))
    rw [Finset.expect_sum_comm] at gain
    simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const] at gain
    refine le_trans ?_ gain
    unfold surplus arch
    linarith only [dy_sturdy (priceAt p none) L hy]
  · intro p
    refine sub_nonpos.mpr ?_
    unfold arch
    rw [← Fintype.expect_const (ι := K →+* ℂ) (par t s)]
    exact Finset.expect_le_expect fun _ _ => die_le hv hs _

def SharpSelection (K : Subfield ℂ) [NumberField K] (v : Profile) (t : ℝ) : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A] (L : Layout Plane A) (x : A → K), NonzeroIntegral x →
    ∃ p : LocalFamily K v t, 0 ≤ surplus L x p ∧ ∀ σ, (priceAt p (some σ)).Sharp

include hb hv hk ht in
theorem balance (h : LabelApprox K v t) : SharpSelection K v t := by
  let E := scoreSystem hb hv hk ht
  intro A _ _ L x hx
  obtain ⟨p,hp,sat⟩ := E.saturate (continuous_surplus L x)
    (E.score_approx ⟨A,inferInstance,inferInstance,L,x,hx,rfl⟩)
  refine ⟨p,hp, fun σ s hs => ?_⟩
  have hz : (𝔼 i, ((priceAt p (some i)).log (die s) (face K s) - par t s)) = 0 := by
    rw [Finset.expect_sub_distrib,Fintype.expect_const]
    exact sat _ (dent_penalty hb hv hk ht h hs)
  have eq := sub_eq_zero.mp ((Finset.expect_eq_zero_iff_of_nonpos
    (fun i _ => sub_nonpos.mpr (die_le hv hs (priceAt p (some i))))).mp hz σ (Finset.mem_univ _))
  change (priceAt p (some σ)).ρ (die s) (face K s) = _
  rw [← LocalPrice.exp_log _ _ (label_ne _ _),eq,par,two_exp]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
# Label approximation from the modular flow inequality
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

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

namespace Agreement
open Tile Robust

variable (K)

def ink (T : Tile) (x : T.X) : K := if T.word x then 1 else 0

lemma ink_sturdy (T : Tile) : NonzeroIntegral (ink K T) := by
  refine ⟨fun h => ?_,fun _ => ?_⟩
  · simpa [ink,T.word_iff] using congrFun h 0
  · unfold ink; split
    · exact isIntegral_one
    · exact isIntegral_zero

lemma offer (relay : MixedTate.Obstruction.Relay.Principle) (hv : v.Tight) (ht : 0 < t)
    (T : Tile) (bit : Binary T.layout) (one : Fintype.card T.Params = 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Plane),
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (L : Layout Plane A) (y : A → K),
      NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t),
        P.log L y - frost v L y ≤
        ∑ i, (P.log (T.layout.map (z i + ·)) (ink K T) - (T.w + t/2)*Real.log 2 + ε) := by
  let δ := ε / ((1+t) * Real.log 2)
  have hd : 0 < δ := by unfold δ; positivity
  have de : ε = δ * ((1+t) * Real.log 2) := (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨r,m,hr,hm,cash⟩ := T.cash relay hd
  rw [← T.size] at cash
  let : NeZero r := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  let I := T.Slots r m
  let z : I → Plane := fun i => loc T.site i.2
  let H := many T.encode.range I
  let N i := T.layout.map (z i + ·)
  let n : ℝ := Fintype.card I
  let x := tpi (fun _ : I => ink K T)
  have cx : K.subtype ∘ x = tpi (fun _ => T.Y) := by ext; simp [x,tpi,ink,Y,apply_ite]
  have receipt : PriceGain v t (Layout.pi N) x (n*(T.w-δ) - (δ*n - n/2)*t) := by
    refine payout hv (sturdy_prod (fun _ => ink_sturdy K T)) H ?_
      (Binary.array (fun _ => bit.map _)) ?_ (T.box r m) (T.free r m)
      ?_ ?_ ?_ cash
    · have h : Fintype.card T.encode.range = Fintype.card T.Params :=
        Fintype.card_congr (Equiv.ofInjective _ T.encode_inj).symm
      rw [many_card]
      convert! (congrArg (fun a : ℕ => ((a ^ Fintype.card I : ℕ) : ℝ)) (h.trans one)) using 1
      · congr!
      simp [n]
    · rw [cx]
      ext a
      simp [Y,tpi,word_iff,Finset.prod_boole,ind,H,many]
    · intro; unfold box Tensor.Robust.ind; split <;> simp
    · intro a a' b ha ha' d
      exact T.test_sep r m ((T.box_nonzero r m (a,b)).mp ha)
        ((T.box_nonzero r m (a',b)).mp ha') (fun i => (T.word_iff _).mpr (d i))
    · rw [cx]
      exact T.box_send r m
  obtain ⟨A,fa,na,L,y,hy,h⟩ := receipt
  refine ⟨I,inferInstance,inferInstance,z,A,fa,na,L,y,hy,fun σ P =>
    (h σ P).trans (le_of_eq ?_)⟩
  rw [P.log_prod N (fun _ => (ink_sturdy K T).ne),
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,N]
  rw [de]
  ring

open scoped RealInnerProductSpace
variable (hs : s.Nonempty)

abbrev enum (s : Finset Plane) := (Fintype.equivFin s).symm

def stripe (hs : s.Nonempty) : Block where
  k := 1
  m := Fintype.card s
  M := Matrix.of fun _ _ => 1
  rank := by
    obtain ⟨a,ha⟩ := hs
    exact linearIndependent_unique_iff.mpr (fun h => by
      simpa using congrFun h ((enum s).symm ⟨a,ha⟩))
  minors _ _ := Or.inl (by rw [Matrix.det_fin_one]; rfl)
  site i := enum s i
  tie := Equiv.refl _
  D := ZMod 2

def slip (hs : s.Nonempty) : Tile where
  n := 1
  block _ := stripe hs

lemma bit : Binary (slip hs).layout where
  translate := (slip hs).shift.translate
  double x := funext fun i =>
    (show ∀ a : ZMod 2, a+a = 0 by decide) (x i)

lemma one : Fintype.card (slip hs).Params = 2 := by
  unfold Params
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fun]
  change ∏ _ : Fin 1, Fintype.card (ZMod 2) ^ Fintype.card (Fin 1) = 2
  simp [ZMod.card]

lemma wins {g : Plane} (i) (hi : (slip hs).pivot g i) :
    ⟪(slip hs).site i,g⟫ = Cap.support s g := by
  refine le_antisymm (Cap.le_support (enum s i.2).property _) ?_
  rw [Cap.support,dite_eq_left hs]
  refine Finset.sup'_le _ _ fun x hx => ?_
  obtain ⟨j,e⟩ := (enum s).surjective ⟨x,hx⟩
  rw [← show (enum s j).val = x from congrArg Subtype.val e]
  by_contra! lt
  exact hi (Submodule.subset_span ⟨j,Or.inl lt,rfl⟩)

lemma value : (slip hs).w = width s := by
  have size : bits (slip hs).Params = 1 := by rw [bits, Nat.card_eq_fintype_card, one]; norm_num
  have calcW g : (slip hs).weight g = Cap.support s g := by
    rw [← one_mul (Cap.support s g), ← size, ← (slip hs).pivot_bits g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [wins hs i ‹_›]
    · simp
  simp_rw [Tile.w, calcW, width_integral]

def pack : (s → ZMod 2) ≃ (slip hs).X where
  toFun f i := f (enum s i.2)
  invFun g p := g ⟨(0:Fin 1), (enum s).symm p⟩
  left_inv f := by simp
  right_inv g := by
    funext ⟨b,i⟩
    have e : b = (0:Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    subst b
    exact congrArg (fun j => g ⟨(0:Fin 1),j⟩) ((enum s).symm_apply_apply i)

lemma valid (f : s → ZMod 2) :
    (slip hs).word (pack hs f) ↔ ∀ a b, f a = f b := by
  change (∀ _ : Fin 1, ∃ p : Fin 1 → ZMod 2, ∀ i,
    f (enum s i) = ∑ r, (1:ℤ) • p r) ↔ _
  simp only [one_smul,Fin.sum_univ_one]
  constructor
  · intro h a b
    obtain ⟨p,hp⟩ := h 0
    obtain ⟨i,rfl⟩ := (enum s).surjective a
    obtain ⟨j,rfl⟩ := (enum s).surjective b
    exact (hp i).trans (hp j).symm
  · intro h _
    obtain ⟨a,ha⟩ := hs
    exact ⟨fun _ => f ⟨a,ha⟩, fun _ => h _ _⟩

lemma planeTensor_agree :
    planeTensor (die s) (face K s) = planeTensor (slip hs).layout (ink K (slip hs)) := by
  refine planeTensor_equiv (pack hs) (fun _ _ _ h i => h (enum s i.2)) ?_
  intro f
  simp only [face,shared,ink,valid]
  split_ifs <;> rfl

lemma read_agree (P : LocalPrice v c t) z :
    P.log ((die s).map (z + ·)) (face K s) =
      P.log ((slip hs).layout.map (z + ·)) (ink K (slip hs)) := by
  rw [LocalPrice.log,LocalPrice.log,LocalPrice.ρ,LocalPrice.ρ,planeTensor_map,planeTensor_map,planeTensor_agree K hs]

theorem exists_labels (relay : MixedTate.Obstruction.Relay.Principle) (hv : v.Tight) (ht : 0 < t) :
    LabelApprox K v t := by
  intro s hs ε he
  obtain ⟨I,fi,ni,z,A,fa,na,L,y,hy,h⟩ :=
    offer K relay hv ht (slip hs) (bit hs) (one hs) he
  refine ⟨I,fi,ni,z,A,fa,na,L,y,hy,fun σ P => ?_⟩
  simp_rw [read_agree K hs P,par, ← value hs]
  exact h σ P

end Agreement
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Weaving moves on a cube
Grid trick as in PeriodRelations.ModularFlow Tile.step. A separate axis per reading,
two axes per pair; edges indexed by the enlarged cube. Dummy
partners at boundary.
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

namespace GridMoves
variable {n : ℕ}

/-- Parallel array with translations. -/
abbrev spread (z : Y → Plane) (L : Layout Plane X) :=
  Layout.pi (fun y => L.map (z y + ·))

def step (i : I) (y : I → Fin n) (j : I) :=
  if j = i then (y j).succ else (y j).castSucc

lemma step_inj (i : I) : Function.Injective (step (n := n) i) := by
  intro x y e
  funext j
  have h := congrFun e j
  by_cases hj : j = i <;> simpa [step,hj] using h

def loc [Fintype I] (a : I → Plane) (y : I → Fin n) := ∑ i, (y i).val • a i

lemma slide [Fintype I] (a : I → Plane) (y : I → Fin n) (i) :
    loc a (step i y) = loc a y + a i := by
  unfold loc
  calc
    _ = ∑ j, ((y j).val • a j + if j = i then a i else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i <;> simp [step,h,add_smul]
    _ = _ := by simp [Finset.sum_add_distrib]

def post (i : I) (f : X → Bool) : (I → Fin (n+1)) → ((I → Fin n) → X) → Bool :=
  Function.extend (step i) (fun y x => f (x y)) (fun _ _ => false)

lemma post_step (i : I) (f : X → Bool) (y : I → Fin n) x :
    post i f (step i y) x = f (x y) := by
  rw [post,(step_inj i).extend_apply]

lemma posted [Fintype I] {f : X → Bool} {p}
    (h : L.At p f) {a : I → Plane} {i : I} {r : (I → Fin (n+1)) → Plane}
    (site : ∀ y, r (step i y) = loc a y + p) y :
    (spread (loc a) L).At (r y) (post i f y) := by
  by_cases hy : y ∈ Set.range (step i)
  · obtain ⟨z,rfl⟩ := hy
    intro x x' e
    rw [post_step,post_step]
    exact h _ _ (e z p (site z).symm)
  · rw [post,Function.extend_apply' _ _ y hy]
    exact fun _ _ _ => rfl

lemma size (I : Type) [Fintype I] {a b : ℝ} (h : a < b) :
    ∃ n : ℕ, 0 < n ∧ (Fintype.card (I → Fin n) : ℝ)*a ≤
      Fintype.card (I → Fin (n+1))*b := by
  have t := ((tendsto_natCast_div_add_atTop (1:ℝ)).pow (Fintype.card I)).mul_const a
  rw [one_pow,one_mul] at t
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds h))).exists
  simp only [div_pow,div_mul_eq_mul_div] at he
  exact ⟨n,hn,by simpa using ((div_lt_iff₀' (by positivity)).mp he).le⟩

lemma weave {r δ : ℝ} (h : Move t L L' r) (hd : δ < r) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (z : Y → Plane),
    ∃ (I : Type) (_ : Fintype I) (D : Braid (spread z L) (spread z L') I),
      Fintype.card Y * δ ≤ ∑ i, reward t (D.gap i) := by
  obtain ⟨J,fj,d,a,b,A,B,at_ab,exit_hr,rwrd⟩ := h
  let dir := Sum.elim a (fun j => b j - d j)
  obtain ⟨n,hn,weight⟩ := size (J ⊕ J) (hd.trans_le rwrd)
  let : NeZero n := ⟨hn.ne'⟩
  let z : (J ⊕ J → Fin n) → Plane := loc dir
  let p : (J ⊕ J → Fin (n + 1)) → Plane := loc dir
  let q i w := p w + d i
  have ps i y : p (step (.inl i) y) = z y + a i := slide dir y _
  have qs i y : q i (step (.inr i) y) = z y + b i := by simp [q, p, z, dir, slide, add_assoc]
  refine ⟨_, inferInstance, inferInstance, z, (J ⊕ J → Fin (n + 1)) × J, inferInstance, {
    p := fun e => p e.1
    q := fun e => q e.2 e.1
    pos := fun e => by simpa [q] using (at_ab e.2).1
    read := fun e x => (post (Sum.inl e.2) (A e.2) e.1 x, post (Sum.inr e.2) (B e.2) e.1 x)
    loc := fun e =>
      (posted (at_ab e.2).2.1 (ps e.2) e.1).local_atom.prod
        (posted (at_ab e.2).2.2 (qs e.2) e.1).local_atom
    exit := by
      rintro s x x' hr ha hb y s' rfl
      refine exit_hr s' _ _ (hr y s' rfl) ?_ ?_
      · rintro i rfl
        simpa only [post_step] using ha (step (.inl i) y, i) (by simp [q, ps, add_assoc])
      · rintro i rfl
        simpa only [post_step] using hb (step (.inr i) y, i) (slide dir y _) }, ?_⟩
  simpa [Fintype.sum_prod_type, Braid.gap, q, ← Finset.mul_sum] using weight

end GridMoves
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Hint-assisted recovery from a crossing
Decoder via epsilon/glue as in PeriodRelations.ModularFlow (weighted/comparison
variants there).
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

namespace Braid
variable (b : Braid L L' I)

lemma decoder [Nonempty X] (f : X → Y)
    (hf : ∀ s x x', LY.rel s (f x) (f x') → LX.rel s x x') :
    ∃ d, LY.Local LX d ∧ ∀ x, d (f x) = x := by
  let z y s := Classical.epsilon fun x => LY.rel s (f x) y
  choose d hd using fun y => LX.glue Classical.ofNonempty (z y)
  refine ⟨d, ?_, fun x => LX.separate (fun s =>
    LX.trans (hd _ _) (hf s _ _ (Classical.epsilon_spec
      (p := fun x' => LY.rel s (f x') (f x)) ⟨x,LY.refl ..⟩)))⟩
  intro s y y' e
  have ez : z y s = z y' s :=
    congrArg Classical.epsilon (funext fun x => propext
      ⟨fun h => LY.trans h e, fun h => LY.trans h (LY.symm e)⟩)
  refine LX.trans (hd y s) ?_
  rw [ez]
  exact LX.symm (hd y' s)

variable [Fintype X] [Nonempty X] [Fintype I]

lemma unturn (x : X → K) :
    (b.deck.prod b.boards).Res
      (tmul (b.turn x) (tpi (fun _ => bend K))) L' x := by
  let R := L.prod b.slots
  have loc : (R.prod b.spine).Local (b.deck.prod b.boards)
      (fun z => ((z.1.1,z.2), fun i => (z.1.2 i,z.2 i))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,fun i => ⟨e.1.2 i,e.2 i⟩⟩
  let f x i := hint (b.read i x)
  have learn s y z (e : R.rel s (y,f y) (z,f z)) : L'.rel s y z := by
    refine b.exit s y z e.1 ?_ ?_
    · intro i hi
      subst s
      have same := (b.loc i _ e.1).2 rfl
      simpa only [f,hint,same,Bool.xor_left_inj] using (e.2 i).2 rfl
    · intro i hi
      subst s
      have same := (b.loc i _ e.1).1 rfl
      simpa only [f,hint,same,Bool.xor_right_inj] using (e.2 i).1 rfl
  obtain ⟨d,hd,ok⟩ := decoder (fun y => (y,f y)) learn
  refine (Layout.res_pull_contract _ loc ((R.prod b.spine).pure_const (1:K))).trans
    (Push.res ⟨d,hd, fun g => ?_⟩)
  rw [Fintype.sum_prod_type]
  simp only [tmul_apply,mul_one,turn,tpi,key,mul_assoc (x _),
    ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  have rev y (e : I → Ends) :
      ∑ c : I → Bool, ∏ i, strike K (b.read i y,c i) * bend K (e i,c i) =
        if e = f y then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i c => strike K (b.read i y,c) * bend K (e i,c))]
    simp_rw [reverse]
    simp [Fintype.prod_ite_zero,f,funext_iff]
  simp [rev,ok]

lemma frost_turn (hv : v.Tight) {x : X → K} (hx : NonzeroIntegral x) :
    frost v L' x ≤ frost v b.deck (b.turn x) + (∑ i, b.gap i) * Real.log 2 := by
  rw [← Real.exp_le_exp,Real.exp_add,exp_frost v _ hx.ne,
    exp_frost v _ (b.sturdy hx).ne,two_exp]
  refine (cold_mono v (b.unturn x)).trans ?_
  rw [cold_tmul]
  exact mul_le_mul_of_nonneg_left (b.cold_boards v (fun _ => cold_bend _ _ _ hv)) (cold_nn ..)

lemma clear [NumberField K] (hv : v.Tight) (hs : SharpSelection K v t) {x : X → K}
    (hx : NonzeroIntegral x) :
    ∃ p : LocalFamily K v t,
      2 * frost v L' x - frost v L x + ∑ i, reward t (b.gap i) ≤ arch p L x ∧
      ∀ σ, (priceAt p (some σ)).Sharp := by
  obtain ⟨p,h,hp⟩ := hs b.deck (b.turn x) (b.sturdy hx)
  refine ⟨p,?_,hp⟩
  have eqn : 2*((∑ i, b.gap i)*Real.log 2) + (∑ i, (b.gap i + t/2))*Real.log 2 +
      ∑ i, zinc t (b.gap i) + ∑ i, reward t (b.gap i) = 0 := by
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    unfold zinc reward
    ring
  unfold surplus at h
  linarith only [eqn,h,b.frost_turn hv hx,b.arch_turn hv p hx,b.dy_turn p hx]

end Braid
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

/-!
# The archimedean bridge inequality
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

open GridMoves
variable [NumberField K] [Fintype X] [Nonempty X]

lemma boost (hv : v.Tight) (hk : Stable v) (hs : SharpSelection K v t)
    (hI : Complex.I ∈ K)
    {r : ℝ} (hm : Move t L L' r) {x : X → K} (hx : NonzeroIntegral x) :
    ∃ P : (K →+* ℂ) → Thermal t,
      (∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K) ∧
      2 * frost v L' x - frost v L x + r ≤ 𝔼 σ, (P σ).log L (σ ∘ x) := by
  let S : Set ((K →+* ℂ) → Thermal t) :=
    {P | ∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K}
  let score (P : (K →+* ℂ) → Thermal t) := 𝔼 σ, (P σ).log L (σ ∘ x)
  have ev (σ) : Continuous (fun P : (K →+* ℂ) → Thermal t => P σ) := continuous_apply _
  have comp : IsCompact S := by
    apply IsClosed.isCompact
    simp only [S,Set.ofPred_forall]
    exact isClosed_iInter (fun σ => isClosed_iInter fun f => isClosed_iInter fun _ =>
      (isClosed_profileBound t v f K).preimage (ev σ))
  have cont : Continuous score := by
    simp only [score,Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ fun σ _ =>
      (Thermal.continuous_log ..).comp (ev σ)).div_const _
  have make (p : LocalFamily K v t) (h : ∀ σ, (priceAt p (some σ)).Sharp) (z : Plane) :
      ∃ P ∈ S, score P = arch p (L.map (z + ·)) x := by
    choose Q hQ agree using fun σ => materialize (h σ) (priceAt_triangle p _) hv hI
    refine ⟨fun σ => (Q σ).translate z, fun σ f h => (hQ σ f h).translate hk z, ?_⟩
    simp only [score,arch,Thermal.translate_log,agree]
  have ne : S.Nonempty := by
    obtain ⟨p,-,h⟩ := hs L x hx
    obtain ⟨P,hP,-⟩ := make p h 0
    exact ⟨P,hP⟩
  obtain ⟨P,hP,max⟩ := comp.exists_isMaxOn ne cont.continuousOn
  refine ⟨P,hP,?_⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  change _ ≤ score P + ε
  obtain ⟨Y,fy,ny,z,I,fi,b,B⟩ := weave hm (sub_lt_self r he)
  obtain ⟨p,clear,h⟩ := b.clear hv hs (sturdy_prod (fun _ : Y => hx))
  rw [frost_prod v _ (fun _ => hx.ne), frost_prod v _ (fun _ => hx.ne),
    arch_prod _ p (fun _ => hx.ne)] at clear
  have upper : ∑ y, arch p (L.map (z y + ·)) x ≤ ∑ _ : Y, score P := by
    refine Finset.sum_le_sum fun y _ => ?_
    obtain ⟨Q,hQ,e⟩ := make p h (z y)
    exact e ▸ max hQ
  simp only [frost_shift hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at clear upper
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Y)
  linarith only [clear,upper,B]

theorem BridgeBound.of_estimates (relay : MixedTate.Obstruction.Relay.Principle) : BridgeBound := by
  intro K _ hI v hv hk hb X _ _ L L' t r ht hm x hn hi
  let := Fintype.ofFinite X
  have hs : SharpSelection K v t := balance hb hv hk ht (Agreement.exists_labels K relay hv ht)
  obtain ⟨P,hP,h⟩ := boost hv hk hs hI hm ⟨hn,hi⟩
  rw [Fintype.expect_eq_sum_div_card] at h
  exact ⟨P,hP,h⟩

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
