/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Words.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Height
public import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Local
public import Azurite.Theory.Schanuel.Schanuel.TensorPrice.Tensor
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Basic
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Scale

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
## Coarse dyadic norm in exp units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight

variable {K : Type} [Field K]

def level (x : K) : ℤ := sInf {k : ℤ | DyadicBound k x}
def dy (x : K) : ℝ := if x = 0 then 0 else 2 ^ level x

@[simp] lemma dy_zero : dy (0 : K) = 0 := ite_eq_left rfl
lemma dy_nn (x : K) : 0 ≤ dy x := by unfold dy; split <;> positivity

variable [NumberField K]

lemma dy_potential (x : K) : ∃ k : ℤ, DyadicBound k x := by
  obtain ⟨m, s, hm, hx⟩ := IsAlgebraic.exists_nsmul_eq (NumberField.RingOfIntegers K)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x))
  obtain ⟨k,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  refine ⟨k,k,le_rfl,d,hd,?_⟩
  rw [zpow_natCast, mul_assoc, mul_comm x, ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul,
    ← nsmul_eq_mul, hx]
  exact s.prop

lemma dy_no {a : ℝ} (h : DyadicBound a (1 : K)) : 0 ≤ a := by
  by_contra! hn
  let u : LocalIndex K → ℝ | none => a | some _ => 0
  refine one_ne_zero (exit_zero u 1 isIntegral_one ((tax_neg_iff _).2 ?_) ?_ h)
  · simp [u, hn, Fintype.card_pos, mul_neg_of_pos_of_neg]
  · simp [u]

private lemma dy_bdd {x : K} (hx : x ≠ 0) : BddBelow {k : ℤ | DyadicBound k x} := by
  obtain ⟨l,hl⟩ := dy_potential x⁻¹
  refine ⟨-l, fun k hk => ?_⟩
  have h := hl.mul (show DyadicBound k x from hk)
  rw [inv_mul_cancel₀ hx] at h
  exact_mod_cast neg_le_iff_add_nonneg'.2 (dy_no h)

lemma level_small (x : K) : DyadicBound (level x) x := by
  by_cases hx : x = 0
  · rw [hx]; exact DyadicBound.zero
  · exact Int.csInf_mem (s := {k : ℤ | DyadicBound k x}) (dy_potential x) (dy_bdd hx)

lemma dy_le {x : K} {a : ℝ} : dy x ≤ 2 ^ a ↔ DyadicBound a x := by
  by_cases hx : x = 0
  · rw [hx,dy_zero]; exact iff_of_true (by positivity) DyadicBound.zero
  rw [dy, ite_eq_right hx, ← Real.rpow_intCast, Real.rpow_le_rpow_left_iff (by norm_num)]
  refine ⟨fun h => (level_small _).mono h, ?_⟩
  rintro ⟨k,hk,d⟩
  refine le_trans ?_ hk
  exact_mod_cast csInf_le (dy_bdd hx) (show DyadicBound k x from ⟨k,le_rfl,d⟩)

lemma dy_integral {x : K} (hx : IsIntegral ℤ x) : dy x ≤ 1 := by
  simpa using dy_le.mpr (DyadicBound.of_int hx)

@[simp] lemma dy_one : dy (1 : K) = 1 := by
  apply le_antisymm (dy_integral isIntegral_one)
  rw [dy, ite_eq_right one_ne_zero, ← Real.rpow_intCast]
  exact Real.one_le_rpow (by norm_num) (dy_no (level_small _))

lemma dy_cost : dy (2 : K) ≤ (2:ℝ)⁻¹ := by
  simpa only [Real.rpow_neg_one] using dy_le.mpr (show DyadicBound (-1) (2 : K) from
    ⟨-1,by simp,1,odd_one,by norm_num; exact isIntegral_one⟩)

lemma dy_mul (x y : K) : dy (x*y) ≤ dy x * dy y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  simpa only [dy, ite_eq_right hx, ite_eq_right hy, TensorHeight.two_add, Real.rpow_intCast]
    using dy_le.mpr ((level_small x).mul (level_small y))

private lemma dy_on {x : K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a : ℝ, b ≤ 2 ^ a → DyadicBound a x) : dy x ≤ b := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (hb.trans_lt hc)]
  exact dy_le.mpr (h _ (by rw [Real.rpow_logb (by norm_num) (by norm_num) (hb.trans_lt hc)]
                           exact hc.le))

variable {X : Type}

lemma dy_sum [Fintype X] {x : X → K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, dy (x i) ≤ b) : dy (∑ i, x i) ≤ b :=
  dy_on hb fun _ ha => DyadicBound.sum _ _ fun i _ => dy_le.mp ((h i).trans ha)

lemma dy_bound [Finite X] {x : X → K} {b : ℝ} (hb : 0 < b)
    (h : ∀ i, dy (x i) ≤ b) : DyadicNormBound x b := by
  let := Fintype.ofFinite X
  let a := Real.logb 2 b
  have ha : (2:ℝ) ^ a = b := Real.rpow_logb (by norm_num) (by norm_num) hb
  choose d hd hInt using fun i => (dy_le.mp ((h i).trans ha.ge)).at_floor
  refine ⟨-⌊a⌋, ∏ i, d i, Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => hd i), ?_, fun i => ?_⟩
  · rw [neg_neg, ← Real.rpow_intCast]
    exact (two_mono (Int.floor_le _)).trans ha.le
  · rw [neg_neg, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Nat.cast_mul, ← mul_assoc]
    exact (hInt i).mul (isIntegral_natCast _)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
# Profiles restricted to tensors over a subfield of ℂ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

abbrev PlaneTensor (K : Subfield ℂ) := Obj K Plane

def planeTensor [Finite X] (L : Layout Plane X) (x : X → K) : PlaneTensor K := (Raw.of L x).obj

abbrev ground := Layout.subsingle Plane Unit

lemma planeTensor_ground : planeTensor ground (1 : Unit → K) = 1 := rfl

lemma planeTensor_zero [Finite X] {x : X → K} : planeTensor LX x = 0 ↔ x = 0 := Raw.obj_zero

lemma planeTensor_tmul [Finite X] [Finite Y] (x : X → K) (y : Y → K) :
    planeTensor (LX.prod LY) (tmul x y) = planeTensor LX x * planeTensor LY y := rfl

lemma planeTensor_pow [Finite X] (x : X → K) (n : ℕ) :
    planeTensor (LX.pow n) (tpow x n) = planeTensor LX x ^ n :=
  (Raw.of LX x).power_obj n

lemma planeTensor_prod [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout Plane (A i)) (x : ∀ i, A i → K) :
    planeTensor (Layout.pi L) (tpi x) = ∏ i, planeTensor (L i) (x i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (x i))

@[elab_as_elim] lemma planeTensor_ind {motive : PlaneTensor K → Prop} (c : PlaneTensor K)
    (mk : ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → K),
      motive (planeTensor L x)) : motive c := by
  obtain ⟨r,rfl⟩ := Obj.exists_rep c
  by_cases z : r.obj = 0
  · rw [z, ← (@planeTensor_zero K Unit ground _ 0).mpr rfl]; apply mk
  obtain ⟨i,_⟩ := r.exists_ne z
  let : Nonempty r.X := ⟨i⟩
  let := Fintype.ofFinite r.X
  exact mk r.lay r.val

lemma planeTensor_equiv [Finite X] [Finite Y] {x : X → K} {y : Y → K} (e : X ≃ Y)
    (he : LX.Local LY e) (h : ∀ i, x i = y (e i)) :
    planeTensor LX x = planeTensor LY y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma planeTensor_map [Finite X] (x : X → K) (f : Plane → Plane) :
    planeTensor (LX.map f) x = Obj.map f (planeTensor LX x) := rfl

def cold (v : Profile) (L : Layout Plane X) (x : X → K) : ℝ := v.ρ L (K.subtype ∘ x)

lemma inj_ne {x : X → K} (hx : x ≠ 0) : K.subtype ∘ x ≠ 0 :=
  fun h => hx (funext fun i => Subtype.ext (congrFun h i))

variable (v : Profile)

section

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma cold_nn (L : Layout Plane X) (x : X → K) : 0 ≤ cold v L x := v.nonneg ..

@[simp] lemma cold_zero (L : Layout Plane X) : cold v L (0 : X → K) = 0 := v.zero _

lemma cold_one_le (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) : 1 ≤ cold v L x :=
  v.one_le _ (inj_ne hx)

lemma cold_pos (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) : 0 < cold v L x :=
  zero_lt_one.trans_le (cold_one_le v L hx)

lemma cold_pure {x : X → K} (h : LX.Pure x) : cold v LX x ≤ 1 :=
  v.le_one (h.hom _)

@[simp] lemma cold_ground : cold v ground (1 : Unit → K) = 1 :=
  le_antisymm (cold_pure v (Layout.pure_const ..)) (cold_one_le v _ one_ne_zero)

lemma cold_mono {x : X → K} {y : Y → K} (h : LY.Res y LX x) : cold v LX x ≤ cold v LY y :=
  v.mono (h.hom _)

lemma cold_pull {x : X → K} {y : Y → K} {f : X → Y}
    (hf : LX.Local LY f) (h : ∀ i, x i = y (f i)) : cold v LX x ≤ cold v LY y :=
  v.pull hf (fun i => congrArg K.subtype (h i))

lemma cold_tmul (L : Layout Plane X) (M : Layout Plane Y) (x : X → K) (y : Y → K) :
    cold v (L.prod M) (tmul x y) = cold v L x * cold v M y :=
  v.mul _ _ (K.subtype ∘ x) (K.subtype ∘ y)

lemma cold_right [Finite Z] [Nonempty Z] [DecidableEq Z]
    (L : Layout Plane X) (M : Layout Plane Y) (N : Layout Plane Z) (A : Matrix X Y K) :
    cold v ((L.prod N).prod (M.prod N)) (vec (A ⊗ₖ (1 : Matrix Z Z K)))
      ≤ cold v (L.prod M) (vec A) := by
  let out := (L.prod N).prod (M.prod N)
  have l : out.Local N (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have r : out.Local N (fun p => p.2.2) := fun _ _ _ h => h.2.2
  have e : out.Local (L.prod M) (fun p => (p.1.1, p.2.1)) := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  apply cold_mono
  unfold vec
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  exact Layout.res_pull_mul (vec A) e (Layout.pure_eq l r)

end

lemma cold_contract [Finite X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (L : Layout Plane X) (M : Layout Plane Y) (A : Matrix X Y K) (y) :
    cold v L (A *ᵥ y) ≤ cold v (L.prod M) (vec A) * cold v M y := by
  rw [← cold_tmul]
  let t : X × Y → K := fun p => A p.1 p.2 * y p.2
  exact (cold_mono v (Layout.res_contract L M t)).trans
    (cold_pull v (f := fun p => (p,p.2)) (fun _ _ _ h => ⟨h,h.2⟩) (fun _ => rfl))

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Observations and complete operator bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight
open scoped Kronecker BigOperators

variable {K : Type} [Field K]
variable {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y]

section
variable [Nonempty X]

/-- Observed size -/
def obs (c : LocalIndex K) (x : X → K) : ℝ :=
  match c with
  | none => Finset.univ.sup' Finset.univ_nonempty (fun i => dy (x i))
  | some σ => eu (σ ∘ x)

lemma obs_none_le {x : X → K} {a : ℝ} : obs none x ≤ a ↔ ∀ i, dy (x i) ≤ a := by
  simp [obs]

lemma dy_le_obs (x : X → K) (i) : dy (x i) ≤ obs none x := obs_none_le.mp le_rfl i

lemma obs_nn (c : LocalIndex K) (x : X → K) : 0 ≤ obs c x := by
  cases c with
  | none => exact (dy_nn _).trans (dy_le_obs x (Classical.arbitrary _))
  | some _ => exact eu_nonneg _

@[simp] lemma obs_zero (c : LocalIndex K) : obs c (0 : X → K) = 0 := by
  cases c with
  | none => exact le_antisymm (obs_none_le.mpr (by simp)) (obs_nn ..)
  | some σ => rw [obs, show σ ∘ (0 : X → K) = (0 : X → ℂ) by ext; simp, eu_zero]

variable [NumberField K]

lemma obs_unit (c : LocalIndex K) : obs c (1 : Unit → K) = 1 := by
  cases c with
  | none => simp [obs]
  | some σ =>
    rw [obs]
    apply (sq_eq_sq₀ (eu_nonneg _) zero_le_one).mp
    rw [eu_sq]
    simp

lemma obs_sum (c : LocalIndex K) (x : I → X → K) :
    obs c (∑ i, x i) ≤ ∑ i, obs c (x i) := by
  cases c with
  | none =>
    rw [obs_none_le]
    intro j
    rw [Finset.sum_apply]
    refine dy_sum (Finset.sum_nonneg fun i _ => obs_nn ..) fun i =>
      (dy_le_obs (x i) j).trans (Finset.single_le_sum (fun i _ => obs_nn ..) (Finset.mem_univ i))
  | some σ =>
    rw [obs, show σ ∘ ∑ i, x i = ∑ i, σ ∘ x i by ext; simp]
    exact eu_sum ..

end

/-- Bounds for deterministic operators -/
def Safe (c : LocalIndex K) (M : Matrix X Y K) (b : ℝ) : Prop :=
  match c with
  | none => 0 ≤ b ∧ ∀ i j, dy (M i j) ≤ b
  | some σ => Op (M.map σ) b

lemma Safe.nn {c : LocalIndex K} {M : Matrix X Y K} {b : ℝ} (h : Safe c M b) : 0 ≤ b := by
  cases c <;> exact h.1

lemma Safe.col (c : LocalIndex K) [Nonempty X] (x : X → K) :
    Safe c (Matrix.of fun i (_ : Unit) => x i) (obs c x) := by
  cases c with
  | none => exact ⟨obs_nn .., fun i _ => dy_le_obs x i⟩
  | some σ => exact Op.col (σ ∘ x)

omit [Fintype X] [Fintype Y] in
lemma policy_map [DecidableEq Y] (f : X → Y) (σ : K →+* ℂ) :
    (policy K f).map σ = policy ℂ f := by
  ext
  simp [policy, apply_ite σ]

lemma Safe.policy [DecidableEq Y] [NumberField K] (c : LocalIndex K)
    {f : X → Y} (hf : Function.Injective f) : Safe c (policy K f) 1 := by
  cases c with
  | none =>
    refine ⟨zero_le_one, fun i j => ?_⟩
    simp only [ThermalPrice.policy, Matrix.of_apply]
    split <;> simp
  | some σ => rw [Safe, policy_map]; exact Op.policy hf

/-- Bounds for randomized operators -/
def MeanBound (c : LocalIndex K) (M : I → Matrix X Y K) (b : ℝ) : Prop :=
  0 ≤ b ∧
  match c with
  | none => ∀ r i j, dy (M r i j) ≤ b
  | some σ => ∀ u, (∑ r, eu ((M r).map σ *ᵥ u) ^ 2) ≤ (Fintype.card I * b ^ 2) * eu u ^ 2

lemma Safe.cool {c : LocalIndex K} {M : Matrix X Y K} {b : ℝ} (h : Safe c M b) :
    MeanBound c (fun _ : Unit => M) b := by
  refine ⟨h.nn, ?_⟩
  cases c with
  | none => exact fun _ => h.2
  | some σ => intro u; simpa using (show Op _ _ from h).sq u

variable {c : LocalIndex K} {M : I → Matrix X Y K} {b : ℝ}

omit [Fintype X] in
lemma toss (σ : K →+* ℂ) (N : Matrix X Y K) (y) :
    σ ∘ (N *ᵥ y) = N.map σ *ᵥ (σ ∘ y) := by
  ext
  simp [Matrix.mulVec, dotProduct]

lemma MeanBound.sq [NumberField K] [Nonempty X] [Nonempty Y]
    (h : MeanBound c M b) (y) :
    ∑ r, obs c (M r *ᵥ y) ^ 2 ≤ Fintype.card I * (b * obs c y) ^ 2 := by
  cases c with
  | none =>
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (obs_nn ..) (obs_none_le.mpr fun i =>
      dy_sum (mul_nonneg h.1 (obs_nn ..)) fun j =>
        (dy_mul ..).trans (mul_le_mul (h.2 r i j) (dy_le_obs ..) (dy_nn _) h.1)) _
  | some σ =>
    simp only [obs, toss, mul_pow, ← mul_assoc]
    exact h.2 _

variable [Fintype Z]

lemma eu_sq_slices (u : X × Z → ℂ) :
    eu u ^ 2 = ∑ z, eu (fun i => u (i,z)) ^ 2 := by
  simp only [eu_sq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma MeanBound.right [DecidableEq Z] (h : MeanBound c M b) :
    MeanBound c (fun r => M r ⊗ₖ (1 : Matrix Z Z K)) b := by
  refine ⟨h.1, ?_⟩
  cases c with
  | none =>
    rintro r ⟨i,z⟩ ⟨j,z'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split
    · simpa using h.2 r i j
    · simpa using h.1
  | some σ =>
    have eq (r) : (M r ⊗ₖ (1 : Matrix Z Z K)).map σ =
        (M r).map σ ⊗ₖ (1 : Matrix Z Z ℂ) := by
      ext
      simp [Matrix.one_apply, apply_ite σ]
    intro u
    simp only [eq, eu_sq_slices, kronecker_one_mulVec]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => h.2 _

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Transforming tensors for a fee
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

def cost (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : ℝ :=
  cold v L x * obs c x ^ t

lemma cost_nn (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : 0 ≤ cost v c t L x :=
  mul_nonneg (cold_nn ..) (Real.rpow_nonneg (obs_nn ..) _)

lemma cost_ground [NumberField K] (v : Profile) (c : LocalIndex K) (t : ℝ) :
    cost v c t ground 1 = 1 := by simp [cost, obs_unit]

/-- One randomized transformation, exact on the specified input -/
inductive Transform (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype Y] [Fintype X]
    (L : Layout Plane Y) (y : Y → K) (N : Layout Plane X) (x : X → K) : ℝ → Prop
  | random {I : Type} [Fintype I] [Nonempty I] (M : I → Matrix X Y K) {a b : ℝ}
      (cold : ∀ i, cold v (N.prod L) (vec (M i)) ≤ a) (cool : MeanBound c M b)
      (exact : ∀ i, M i *ᵥ y = x) : Transform v c t L y N x (a * b ^ t)

namespace Transform

variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable [Fintype Y] [Fintype X] {y : Y → K} {x : X → K} {d : ℝ}

lemma sure (M : Matrix X Y K) {a b : ℝ} (h : cold v (LX.prod LY) (vec M) ≤ a)
    (hb : Safe c M b) (he : M *ᵥ y = x) :
    Transform v c t LY y LX x (a * b ^ t) := .random _ (fun _ => h) hb.cool (fun _ => he)

variable [Nonempty Y] [Nonempty X]

lemma free (M : Matrix X Y K) {b : ℝ} (h : (LX.prod LY).Pure (vec M))
    (hb : Safe c M b) (he : M *ᵥ y = x) :
    Transform v c t LY y LX x (b ^ t) := by
  rw [← one_mul (b ^ t)]
  exact .sure M (cold_pure v h) hb he

lemma upper (v : Profile) (c : LocalIndex K) (t : ℝ) (L : Layout Plane X) (x : X → K) :
    Transform v c t ground 1 L x (cost v c t L x) := by
  refine .sure _ (cold_pull v (Layout.local_fst _ _) (fun _ => rfl)) (.col c x) ?_
  ext
  simp [Matrix.mulVec, dotProduct]

lemma nn (D : Transform v c t LY y LX x d) : 0 ≤ d := by
  obtain ⟨M,h,hb,_⟩ := D
  exact mul_nonneg ((cold_nn ..).trans (h (Classical.arbitrary _)))
    (Real.rpow_nonneg hb.1 _)

lemma pull [NumberField K] {f : X → Y} (h : LX.Local LY f)
    (hf : Function.Injective f) (he : ∀ i, x i = y (f i)) :
    Transform v c t LY y LX x 1 := by
  suffices Transform v c t LY y LX x (1 ^ t) by simpa
  refine .free _ (policy_pure h) (.policy c hf) ?_
  rw [policy_apply]
  exact (funext he).symm

open scoped Matrix.Norms.L2Operator in
lemma all (hy : y ≠ 0) : ∃ d, Transform v c t LY y LX x d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  let M := Matrix.of fun j k => if k = i then x j / y i else 0
  have : ∃ b, Safe c M b := by
    cases c with
    | some σ => exact ⟨_, Op.norm (M.map σ)⟩
    | none =>
      exact ⟨_, obs_nn none (vec M), fun j k => dy_le_obs (vec M) (j,k)⟩
  obtain ⟨b,hb⟩ := this
  refine ⟨_, .sure M le_rfl hb ?_⟩
  ext
  simp [Matrix.mulVec, dotProduct, M, div_mul_cancel₀ _ hi]

lemma right [Fintype Z] [Nonempty Z] (D : Transform v c t LY y LX x d)
    (L : Layout Plane Z) (z : Z → K) :
    Transform v c t (LY.prod L) (tmul y z) (LX.prod L) (tmul x z) d := by
  obtain ⟨M,h,hb,e⟩ := D
  refine .random _ (fun i => (cold_right v LX LY L _).trans (h i)) hb.right fun i => ?_
  rw [← e i]
  funext ⟨j,k⟩
  simp [Matrix.mulVec, dotProduct, tmul, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul, mul_assoc]

lemma translate (D : Transform v c t LY y LX x d) (h : Stable v) (z : Plane) :
    Transform v c t (LY.map (z + ·)) y (LX.map (z + ·)) x d := by
  obtain ⟨M,hM,hb,e⟩ := D
  refine .random _ (fun i => ?_) hb e
  rw [← Layout.map_prod, cold, h]
  exact hM i

end Transform
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Admissible prices, without sum condition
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

@[mk_iff]
structure Admissible (v : Profile) (c : LocalIndex K) (t : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  tpos : 0 < t
  nn (s) : 0 ≤ p s
  zero : p 0 = 0
  one : p 1 = 1
  mul (s r) : p (s*r) = p s * p r
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : Transform v c t L x N y d) :
    p (planeTensor N y) ≤ d * p (planeTensor L x)

abbrev LocalPrice (v : Profile) (c : LocalIndex K) (t : ℝ) := {p // Admissible v c t p}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable (P : LocalPrice v c t)

def hom : PlaneTensor K →*₀ ℝ where
  toFun := P.val
  map_one' := P.property.one
  map_mul' := P.property.mul
  map_zero' := P.property.zero

def ρ [Finite X] (L : Layout Plane X) (x : X → K) := P.hom (planeTensor L x)
def log [Finite X] (L : Layout Plane X) (x : X → K) := Real.log (P.ρ L x)

include P in
lemma tpos : 0 < t := P.property.tpos

lemma pay [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x y d} (h : Transform v c t LX x LY y d) :
    P.ρ LY y ≤ d * P.ρ LX x := P.property.pay h

@[simp] lemma unit : P.ρ ground 1 = 1 := P.property.one

lemma upper [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    P.ρ L x ≤ cost v c t L x := by simpa using P.pay (.upper v c t L x)

section

variable [Finite X] [Finite Y] (L : Layout Plane X)

lemma nn (x) : 0 ≤ P.ρ L x := P.property.nn _

@[simp] lemma zero : P.ρ L 0 = 0 := by rw [ρ, planeTensor_zero.mpr rfl, map_zero]

lemma pos {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  let : Nonempty X := (Function.ne_iff.mp hx).nonempty
  let := Fintype.ofFinite X
  obtain ⟨d,h⟩ : ∃ d, Transform v c t L x ground 1 d := Transform.all hx
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by simp) (P.pay h)) h.nn

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma mul (N : Layout Plane Y) (x y) :
    P.ρ (L.prod N) (tmul x y) = P.ρ L x * P.ρ N y :=
  P.property.mul (planeTensor L x) (planeTensor N y)

lemma log_mul (N : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod N) (tmul x y) = P.log L x + P.log N y := by
  unfold log
  rw [mul, Real.log_mul (P.pos _ hx).ne' (P.pos _ hy).ne']

lemma pow (x) (n : ℕ) : P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  rw [ρ, planeTensor_pow, map_pow]
  rfl

end

section

variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (L : ∀ i, Layout Plane (A i))

lemma prod (x) : P.ρ (Layout.pi L) (tpi x) = ∏ i, P.ρ (L i) (x i) := by
  rw [ρ, planeTensor_prod, map_prod]
  rfl

lemma log_prod {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [prod, Real.log_prod (fun i _ => (P.pos _ (hx i)).ne')]

end

lemma continuous_ρ [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : LocalPrice v c t => P.ρ L x) :=
  (continuous_apply _).comp continuous_subtype_val

lemma continuous_log [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : LocalPrice v c t => P.log L x) := by
  by_cases hx : x = 0
  · simp [hx,log,continuous_const]
  · exact (continuous_ρ ..).log fun P => (P.pos L hx).ne'

instance : CompactSpace (LocalPrice v c t) := by
  have hc : IsClosed {p | Admissible v c t p} := by
    simp only [admissible_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter isClosed_const (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
    all_goals
      repeat' refine isClosed_iInter fun _ => ?_
      first | apply isClosed_eq | apply isClosed_le
      all_goals fun_prop
  have h (s : PlaneTensor K) : ∃ C, ∀ p, Admissible v c t p → p s ≤ C := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => (show LocalPrice v c t from ⟨p,hp⟩).upper L x⟩
  choose C hC using h
  exact isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hc
    (show _ ⊆ Set.Icc 0 C from fun p hp => ⟨hp.nn, fun s => hC s p hp⟩))

def shift (h : Stable v) (z : Plane) : LocalPrice v c t :=
  let f := Obj.map (K := K) (z + ·)
  ⟨P.val ∘ f, {
    tpos := P.tpos
    nn := fun _ => P.property.nn _
    zero := by rw [Function.comp_apply, map_zero, P.property.zero]
    one := by rw [Function.comp_apply, map_one, P.property.one]
    mul := by intro s r; simp only [Function.comp_apply,map_mul,P.property.mul]
    pay := fun D => P.pay (D.translate h z)
  }⟩

lemma shift_ρ [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).ρ L x = P.ρ (L.map (z + ·)) x := rfl

lemma shift_zero (h : Stable v) : P.shift h 0 = P := by
  apply Subtype.ext
  funext s
  exact congrArg P.val (show Obj.map (0 + ·) s = s by simp only [zero_add]; exact Obj.map_id s)

lemma shift_add (h : Stable v) (z y : Plane) :
    P.shift h (z + y) = (P.shift h y).shift h z := by
  apply Subtype.ext
  funext s
  refine congrArg P.val (show Obj.map (z + y + ·) s = Obj.map (y + ·) (Obj.map (z + ·) s)
    from ?_)
  rw [Obj.map_map, add_comm z y]
  simp [add_assoc,Function.comp_def]

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Sum conditions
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

def heat (c : LocalIndex K) (t : ℝ) : ℝ :=
  match c with
  | none => 0
  | some _ => t

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

def Plus (P : LocalPrice v c t) (w : ℝ) [Finite X] (L : Layout Plane X) : Prop :=
  ∀ x y, P.ρ L (x+y) ^ w⁻¹ ≤ P.ρ L x ^ w⁻¹ + P.ρ L y ^ w⁻¹

lemma Plus.sum {P : LocalPrice v c t} [Finite X] (hw : 0 < w)
    (h : P.Plus w LX) [Fintype I] (x : I → X → K) :
    P.ρ LX (∑ i, x i) ^ w⁻¹ ≤ ∑ i, P.ρ LX (x i) ^ w⁻¹ := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simp [Real.zero_rpow (inv_pos.mpr hw).ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ _).trans (add_le_add le_rfl ih)

def Weak (P : LocalPrice v c t) (w : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X), P.Plus w L

def TriangleBound (P : LocalPrice v c t) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {s : Finset Plane}
    {u : ℝ}, 0 < u → width s + heat c t ≤ u → L.supp ⊆ s → P.Plus u L

lemma isClosed_triangleBound (v : Profile) (c : LocalIndex K) (t : ℝ) :
    IsClosed {P : LocalPrice v c t | P.TriangleBound} := by
  simp only [TriangleBound,Plus,Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  rename_i X _ _ L s u hu _ _ x y
  have con (z) := (continuous_ρ (v := v) (c := c) (t := t) L z).rpow_const
    (fun _ => Or.inr (inv_pos.mpr hu).le)
  exact isClosed_le (con _) ((con _).add (con _))

instance : CompactSpace {P : LocalPrice v c t // P.TriangleBound} :=
  isCompact_iff_compactSpace.mp (isClosed_triangleBound ..).isCompact

lemma TriangleBound.shift {P : LocalPrice v c t} (h : P.TriangleBound) (hv : Stable v) (z : Plane) :
    (P.shift hv z).TriangleBound := by
  intro X _ _ L s u hu hu' hL x y
  simp only [shift_ρ]
  refine h hu (s := s.image (z + ·)) (by rwa [width_shift]) ?_ _ _
  rw [Layout.supp_map,Finset.coe_image]
  exact Set.image_mono hL

end LocalPrice

abbrev LocalFamily (K : Subfield ℂ) (v : Profile) (t : ℝ) :=
  (c : LocalIndex K) → {P : LocalPrice v c t // P.TriangleBound}

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

/-!
## Powering and words (as for profiles; cf. `Tensor.Flat.Profile`)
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

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable (P : LocalPrice v c t)

variable {n : ℕ}

abbrev word (x : I → X → K) (f : Fin n → I) := tpi (fun j => x (f j))

variable [Fintype I] (L : Layout Plane X)

omit [Fintype I] in
lemma word_equiv (x : I → X → K) {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n → X), (L.pow n).Local (L.pow n) e ∧
      ∀ i, word x g i = word x f (e i) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl _), (fun _ _ _ h j => h _), fun i => ?_⟩
  symm
  change (∏ j, x (f j) (i (e j))) = ∏ j, x (g j) (i j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

abbrev row (x : I → X → K) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, word x g.val

lemma expansion (x : I → X → K) (n : ℕ) :
    tpow (∑ i, x i) n = ∑ a, row x a := by
  unfold row
  rw [Fintype.sum_fiberwise wordType (word x)]
  ext
  simp [word, Fintype.prod_sum]

variable [Finite X]

def pot (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, P.ρ (L.pow n) (word x g.val) ^ u⁻¹

def charge (x : I → X → K) (u : ℝ) (f : Fin n → I) :=
  P.ρ (L.pow n) (word x f) * (Fintype.card (Profile.fiber f) : ℝ) ^ u

lemma pot_nn (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) : 0 ≤ P.pot L x u a :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _

lemma charge_nn (x : I → X → K) (u : ℝ) (f : Fin n → I) : 0 ≤ P.charge L x u f :=
  mul_nonneg (P.nn ..) (by positivity)

lemma pot_charge (x : I → X → K) (hu : 0 < u) (f : Fin n → I) :
    P.pot L x u (wordType f) = P.charge L x u f ^ u⁻¹ := by
  rw [charge, Real.mul_rpow (P.nn ..) (by positivity),
    Real.rpow_rpow_inv (by positivity) hu.ne', mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  unfold pot
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨e,hl,h⟩ := word_equiv L x g.property.symm
  unfold ρ
  rw [planeTensor_equiv e hl h]

lemma pool (x : I → X → K) (u : ℝ) (n : ℕ) :
    (∑ i, P.ρ L (x i) ^ u⁻¹) ^ n = ∑ a : I → Fin (n+1), P.pot L x u a := by
  unfold pot
  rw [Fintype.sum_fiberwise wordType (fun f => P.ρ (L.pow n) (word x f) ^ u⁻¹)]
  have h (f : Fin n → I) :
      ∏ j, P.ρ L (x (f j)) ^ u⁻¹ = P.ρ (L.pow n) (word x f) ^ u⁻¹ := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => P.nn ..)]
    exact congrArg (· ^ u⁻¹) (P.prod _ _).symm
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm),
    ← Fintype.prod_sum (fun (_ : Fin n) i => P.ρ L (x i) ^ u⁻¹)]
  simp

lemma low (x : I → X → K) (hu : 0 < u)
    (h : ∀ n (f : Fin n → I), P.charge L x u f ≤ P.ρ L (∑ i, x i) ^ n) :
    ∑ i, P.ρ L (x i) ^ u⁻¹ ≤ P.ρ L (∑ i, x i) ^ u⁻¹ := by
  have hn := Real.rpow_nonneg (P.nn L (∑ i, x i)) u⁻¹
  refine Profile.le_of_slow I hn zero_le_one fun n => ?_
  rw [pool, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [pot,Fintype.sum_empty]
    exact pow_nonneg hn _
  · rw [pot_charge _ _ _ hu,Profile.pow_rpow_comm (P.nn ..)]
    exact Real.rpow_le_rpow (P.charge_nn ..) (h n f) (by positivity)

lemma high (x : I → X → K) (hu : 0 < u) (hw : 0 < w)
    (hp : ∀ n, P.Plus w (L.pow n))
    (h : ∀ n (f : Fin n → I),
      P.ρ (L.pow n) (row x (wordType f)) ≤ P.charge L x u f) :
    P.ρ L (∑ i, x i) ^ u⁻¹ ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ := by
  have exp : u⁻¹ * (u/w) = w⁻¹ := by field_simp
  have hn : 0 ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (P.nn ..) _) hn (div_pos hu hw),
    ← Real.rpow_mul (P.nn ..), exp]
  refine Profile.le_of_slow I (Real.rpow_nonneg hn _) zero_le_one fun n => ?_
  rw [Profile.pow_rpow_comm (P.nn ..), ← pow, expansion,
    one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (Plus.sum hw (hp n) _).trans (Finset.sum_le_sum fun a _ => ?_)
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [row,Fintype.sum_empty,P.zero,Real.zero_rpow (inv_pos.mpr hw).ne']
    positivity
  · rw [Profile.pow_rpow_comm hn, pool]
    refine (Real.rpow_le_rpow (P.nn ..) (h n f) (by positivity)).trans ?_
    rw [← exp,Real.rpow_mul (P.charge_nn ..), ← pot_charge _ _ _ hu]
    exact Real.rpow_le_rpow (P.pot_nn ..) (Finset.single_le_sum
      (fun a _ => P.pot_nn L x u a) (Finset.mem_univ (wordType f))) (by positivity)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
