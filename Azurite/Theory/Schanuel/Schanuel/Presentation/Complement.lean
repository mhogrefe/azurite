/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Complement.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Tight
import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Disk
import Azurite.Theory.Schanuel.PeriodRelations.TensorCost.GaussianWidth
public import Azurite.Theory.Schanuel.Schanuel.Presentation.VolumeLimit
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Vec

set_option linter.all false -- as in the upstream build

section

/-!
# The complementary teleportation operation
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross
variable {X A : Type}

/-- Selector and presentation, to receive the teleportation operation. -/
abbrev control (m : PortLayout) : Layout Plane (Bool × m.port) := m.scene (wall 0) Bool

lemma control_supp (m : PortLayout) : (control m).supp ⊆ m.sites.image wall := by
  refine (m.scene_supp ..).trans ?_
  rw [Finset.insert_eq_of_mem (Finset.mem_image_of_mem wall m.zero_mem_sites)]

variable [Fintype X]

def atten (X : Type) [Fintype X] : ℝ := (Real.sqrt (Fintype.card X))⁻¹

lemma atten_pos (X : Type) [Fintype X] [Nonempty X] : 0 < atten X := by unfold atten; positivity

/-- Two modes: transmit to the hub or prepare a normalized tensor. -/
def shuttle (M : Matrix X A ℂ) (v : A) : Matrix (X × A) (Bool × A) ℂ :=
  Matrix.of fun x b =>
    if b.1 then (if b.2 = v then atten X * M x.1 x.2 else 0)
    else if x.2 = v then M x.1 b.2 else 0

lemma shuttle_tp (m : PortLayout) (p : Plane) {M : Matrix X m.port ℂ} {a : ℝ}
    (h : TP (m.scene p X) (vec M) a) (v : m.port) :
    TP ((m.scene p X).prod (control m)) (vec (shuttle M v)) (a + 2 * m.rad) := by
  let K := m.bank.prod (m.bank.prod (control m))
  let f (i : m.port) := (v,false,i)
  let g (i : m.port) := (i,true,v)
  let R := policy ℂ f + (atten X : ℂ) • policy ℂ g
  have hR : TP K (vec R) (2 * m.rad) := by
    have u : TP K (vec (policy ℂ f)) 0 :=

      by apply Layout.Pure.tp; exact policy_pure (fun _ _ _ r => ⟨m.bank.refl _ v,fun _ => rfl,r⟩)
    have w : TP K (vec (policy ℂ g)) 0 :=
      by apply Layout.Pure.tp; exact policy_pure (fun _ _ _ r => ⟨r,fun _ => rfl,m.bank.refl _ v⟩)
    refine (u.add (w.smul (atten X : ℂ)) (w := 2 * m.rad) ?_).mono (by simp)
    apply (wallWidth m.sites m.sites_nonempty (fun _ => m.le_rad)).subset
    rw [← Finset.coe_image]
    exact (Layout.supp_prod ..).trans (Set.union_subset m.bank_supp
      ((Layout.supp_prod ..).trans (Set.union_subset m.bank_supp (control_supp m))))
  refine ((tp_mul h hR).pull (M := (m.scene p X).prod (control m))
    (f := fun x => (x.1.1,x.1.2,x.2))
    (fun _ _ _ r => ⟨r.1.1,r.1.2,r.2⟩)).congr ?_
  rintro ⟨⟨x,i⟩,b,j⟩
  cases b
  · by_cases k : i = v <;> simp [R, policy, f,g, vec, Matrix.mul_apply, shuttle,k,@eq_comm _ v]
  · by_cases k : j = v <;>
      simp [R, policy, f,g, vec, Matrix.mul_apply, shuttle,k,@eq_comm _ v,mul_comm]

variable [Fintype A] {M : Matrix X A ℂ}

lemma shuttle_through (v : A) (w : Bool × A → ℂ) (x : X × A) :
    (shuttle M v *ᵥ w) x =
      (if x.2 = v then (M *ᵥ (fun i => w (false,i))) x.1 else 0) +
      (w (true,v) • (atten X : ℂ) • vec M) x := by
  by_cases h : x.2 = v <;>
    simp [mulVec,dotProduct,Fintype.sum_prod_type,shuttle,h,vec,mul_comm,add_comm]

lemma fresh_eu (h : OrthonormalRows M) : eu (vec M) = Real.sqrt (Fintype.card X) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (eu_nonneg _), ← sq, eu_sq,
    Fintype.sum_prod_type]
  have q x : ∑ i, ‖M x i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [Matrix.mul_apply,Complex.mul_conj'] using congr_fun (congr_fun h.eq x) x
  simp [vec,q]

lemma shuttle_op [Nonempty X] (h : OrthonormalRows M) (v : A) : Op (shuttle M v) 2 := by
  refine ⟨by norm_num, fun w => ?_⟩
  let y := M *ᵥ (fun i => w (false,i))
  have hy : eu y ≤ eu w := by
    have o : Op M 1 := (op_iff ..).mpr (Spectrum.norm_le_one h.eq)
    refine (o.2 _).trans ?_
    rw [one_mul]
    exact eu_comp_le w (f := Prod.mk false) (by simp [Injective])
  let z (x : X × A) := if x.2 = v then y x.1 else 0

  have hz : eu z ≤ eu w := by
    apply le_trans _ hy
    apply le_of_sq_le_sq _ (eu_nonneg _)
    simp [eu_sq,Fintype.sum_prod_type,z,apply_ite (‖·‖),ite_pow]
  rw [show shuttle M v *ᵥ w = z + _ from funext (shuttle_through v w), two_mul]
  apply (eu_add ..).trans
  rw [eu_smul,eu_smul,fresh_eu h,Complex.norm_real,Real.norm_of_nonneg (atten_pos X).le,
    atten,inv_mul_cancel₀ (by positivity),mul_one]
  exact add_le_add hz (norm_le_eu ..)
end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-!
# Pinching at the shuttle output
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

abbrev Tag (m : PortLayout) := m.sites → Bool
abbrev Seat (m : PortLayout) (X : Type) := Option X × Tag m

abbrev tagL (m : PortLayout) : Layout Plane (Tag m) :=
  Layout.pi (fun i => Layout.atom (wall i) Bool)
abbrev seatL (m : PortLayout) (X : Type) (p : Plane) : Layout Plane (Seat m X) :=
  (Layout.atom p (Option X)).prod (tagL m)

abbrev lobby (m : PortLayout) (p : Plane) := insert p (m.sites.image wall)
abbrev hall (m : PortLayout) (p q : Plane) := insert q (lobby m p)

variable (g : Gen (X ⊕ Y))

abbrev input (p : Plane) := (seatL g.portLayout X p).prod (control g.portLayout)
abbrev output (p q : Plane) := (seatL g.portLayout X p).prod (g.portLayout.scene q (X ⊕ Y))

lemma seatL_supp (m : PortLayout) (X : Type) (p : Plane) : (seatL m X p).supp ⊆ lobby m p := by
  apply (Layout.supp_prod ..).trans
  refine Set.union_subset ((Layout.supp_atom ..).trans (by simp [lobby])) ?_
  apply (Layout.supp_pi ..).trans
  refine Set.iUnion_subset (fun i => (Layout.supp_atom ..).trans ?_)
  simp [lobby]
  exact Or.inr ⟨_,i.property,rfl⟩

lemma input_supp (p : Plane) : (input g p).supp ⊆ lobby g.portLayout p :=
  (Layout.supp_prod ..).trans (Set.union_subset (seatL_supp ..)
    ((control_supp ..).trans (by simp [lobby])))

lemma output_supp (p q : Plane) : (output g p q).supp ⊆ hall g.portLayout p q :=
  (Layout.supp_prod ..).trans (Set.union_subset ((seatL_supp ..).trans (by simp [hall]))
    ((PortLayout.scene_supp ..).trans (by simp [hall,lobby]; exact Set.insert_subset_insert (Set.subset_insert ..))))

abbrev Src := Matrix (Seat g.portLayout X) (Bool × g.portLayout.port) ℂ
abbrev Dst := Matrix (Seat g.portLayout X) ((X ⊕ Y) × g.portLayout.port) ℂ

variable (v : g.portLayout.port)

/-- Input raw resource sector. -/
def raw : Src g :=
  Matrix.of fun u w => u.1.elim 0 (fun x =>
    if u.2 = (fun _ => false) ∧ w.1 = false then g.mat (.inl x) w.2 else 0)

/-- Input vacuum sector. -/
def vac : Src g :=
  Matrix.of fun u w => if u = (none,fun _ => true) ∧ w = (true,v) then 1 else 0

/-- Transmitted wire. -/
def signal : Dst g :=
  Matrix.of fun u w => u.1.elim 0 (fun x =>
    if u.2 = (fun _ => false) ∧ w.1 = .inl x ∧ w.2 = v then 1 else 0)

def phase (z : ℂ) (i : X ⊕ Y) := Sum.elim (fun _ => z) (fun _ => 1) i

def bar (z : ℂ) : Matrix (X ⊕ Y) g.portLayout.port ℂ :=
  Matrix.of fun i j => phase z i * conj (g.mat i j)

/-- Remote resource (before normalization), with selected rows attenuated by z. -/
def remote (z : ℂ) : Dst g :=
  Matrix.of fun u w => if u = (none, fun _ => true) then bar g z w.1 w.2 else 0

variable [Fintype X] [Fintype Y]

lemma route_raw (h : OrthonormalRows g.mat) (z : ℂ) :
    raw g * (shuttle (bar g z) v)ᵀ = z • signal g v := by
  have h' (i j) : ∑ k, g.mat i k * conj (g.mat j k) = if j = i then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply,@eq_comm _ i] using
      congr_fun (congr_fun h.eq i) j
  ext ⟨x,t⟩ ⟨j,w⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  cases x with
  | none => simp [raw,signal]
  | some x =>
    by_cases ht : t = fun _ => false
    swap
    · simp [raw,signal,ht]
    by_cases hw : w = v
    swap
    · simp [raw,shuttle,signal,ht,hw]
    simp [raw,shuttle,signal,ht,hw,bar]
    simp_rw [mul_left_comm _ (phase _ _), ← Finset.mul_sum, h']
    split
    · subst j; simp [phase]
    · simp

lemma route_vac (z : ℂ) :
    vac g v * (shuttle (bar g z) v)ᵀ = (atten (X ⊕ Y) : ℂ) • remote g z := by
  ext u w
  by_cases hu : u = (none, fun _ => true) <;>
    simp [vac,hu,Matrix.mul_apply,remote]
  simp [shuttle]

variable [Nonempty (X ⊕ Y)]

def price (a : ℝ) (k : ℝ) :=
  far g.portLayout k * bits (X ⊕ Y) + a / Real.log 2 + 2 * g.portLayout.rad

lemma bar_ok {a k : ℝ} (tg : g.Thread a) {z : ℂ} (hz : ‖z‖ = 1)
    (s : Side) (hk : 0 < k) :
    TP ((g.portLayout.scene (s.hub k) (X ⊕ Y)).prod (control g.portLayout))
      (vec (shuttle (bar g z) v)) (price g a k) ∧ Op (shuttle (bar g z) v) 2 := by
  let D : Matrix (X ⊕ Y) (X ⊕ Y) ℂ := diagonal (phase z)
  have d : OrthonormalRows D := by
    rw [fresh_iff]
    ext i j
    by_cases e : j = i
    · subst j
      cases i <;> simp [D,phase,Complex.mul_conj',hz]
    · simp [D,Ne.symm e]
  have eq : bar g z = D * g.shadow.mat := by
    ext; simp [D,bar,Gen.shadow]
  rw [eq]
  exact ⟨shuttle_tp _ _ ((tp_mul (tp_site _ _) (tg.shadow.tp s hk)).mono (zero_add _).le) v,
    shuttle_op (d.mul tg.shadow.fresh) v⟩

variable (b : VolumeData)

/-- Choose amplitudes so the input price ≤ 1 uniformly under relative phase.
Then after transmission and deletion of the overlapping sector,
the output costs only the kernel price plus a cheap operator norm. -/
lemma exchange {a k : ℝ} (tg : g.Thread a) (p : Plane) (hk : 0 < k) (c d : ℂ)

    (low : ∀ u : ℂ, ‖u‖ = ‖c‖ →
      b.price.ρ (input g p) (u • vec (raw g) + d • vec (vac g v)) ≤ 1) :
    b.price.ρ (output g p (b.flip.hub k))
      (c • vec (signal g v) + (d * atten (X ⊕ Y)) • vec (remote g 0)) ≤
      2 ^ price g a k * 2 ^ b.t := by
  let f z := c • vec (signal g v) + (d * atten (X ⊕ Y)) • vec (remote g z)
  refine b.price.disk _ (c := 0) (r := 1) zero_lt_one (f := f)
    (Differentiable.diffContOnCl ?_) ?_ (by simp)
  · refine (differentiable_const _).add ?_
    apply differentiable_pi.mpr
    rintro ⟨u,i,w⟩
    by_cases h : u = (none, fun _ => true) <;>
      cases i <;> simp [vec,remote,h,bar,phase]
  · intro z hz
    simp at hz
    let M := (c/z) • raw g + d • vac g v
    have eq : f z = vec (M * (shuttle (bar g z) v)ᵀ) := by
      unfold M
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, route_raw _ _ tg.fresh,
        route_vac, smul_smul, div_mul_cancel₀ _ (by intro h; simp [h] at hz), smul_smul]
      rfl
    obtain ⟨tp,op⟩ := bar_ok g v tg hz b.side.flip hk
    rw [eq]
    exact (b.price.kernel_right (tp_transpose tp) op.transpose _ M).trans
      (mul_le_of_le_one_right (by positivity) (low (c/z) (by simp [hz])))
end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-!
# The thermal prices of the sectors
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

abbrev led (g : Gen (X ⊕ Y)) := g.rows Sum.inl Sum.inl_injective
abbrev trail (g : Gen (X ⊕ Y)) := g.rows Sum.inr Sum.inr_injective

variable (g : Gen (X ⊕ Y)) (v : g.portLayout.port) (b : VolumeData)

lemma raw_price [Fintype X] [Nonempty X] (h : ℝ) :
    b.price.ρ (input g (b.hub h)) (vec (raw g)) = (led g).face b h := by
  let f (x : X × g.portLayout.port) : Seat g.portLayout X × Bool × g.portLayout.port :=
    ((some x.1,fun _ => false), false, x.2)
  rw [Gen.face_eq]
  have e : vec (led g).mat = vec (raw g) ∘ f := by
    ext; simp [vec,raw,f]; rfl
  rw [e]
  symm
  apply b.price.pull_eq
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h),fun _ _ => rfl⟩,fun _ => rfl,r.2⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp [f]
  · rintro ⟨⟨x,t⟩,c,i⟩ h
    cases x with
    | none => rfl
    | some x =>
      apply ite_eq_right
      rintro ⟨rfl,rfl⟩
      exact h ⟨(x,i),rfl⟩

variable [Fintype X]

lemma vac_price (p : Plane) : b.price.ρ (input g p) (vec (vac g v)) = 1 := by
  rw [show vec (vac g v) = Pi.single ((none,fun _ => true),true,v) 1 by
    ext ⟨u,w⟩; simp [vec,vac,Pi.single_apply]]
  simp [Thermal.single]

variable [Fintype Y] [Nonempty (X ⊕ Y)]

lemma remote_price [Nonempty Y] (p : Plane) (k : ℝ) :
    (trail g.shadow).face b k ≤ b.price.ρ (output g p (b.hub k)) (vec (remote g 0)) := by
  let f (y : Y × g.portLayout.port) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((none,fun _ => true), .inr y.1,y.2)
  have e : vec (trail g.shadow).mat = vec (remote g 0) ∘ f := by
    ext; simp [vec,remote,f,bar,phase]; rfl
  rw [Gen.face_eq,e]
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨(seatL ..).refl s _,fun h => congrArg Sum.inr (r.1 h), r.2⟩
  · rintro ⟨y,i⟩ ⟨z,j⟩
    simp [f]

lemma signal_price [Nonempty X] (p q : Plane) :
    (Fintype.card X : ℝ) ^ (dist p q + b.t/2) ≤
    b.price.ρ (output g p q) (vec (signal g v)) := by
  let f (x : X × X) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((some x.1,fun _ => false), .inl x.2,v)

  have w := b.price.diag_pair p q (fun _ : X => 1)
  have e : vec (diagonal (fun _ : X => (1 : ℂ))) = vec (signal g v) ∘ f := by
    ext; simp [vec,f,diagonal_apply,signal,eq_comm]
  rw [e] at w
  simp at w
  have := b.tpos
  rw [← w, Real.rpow_inv_rpow (b.price.nonneg ..) (by positivity)]
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h), fun _ _ => rfl⟩,
      fun h => congrArg Sum.inl (r.2 h),g.portLayout.bank.refl s _⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp [f]

open Tensor.Flat

lemma direct2 {t : ℝ} (P : Thermal t) {Z : Type} [Finite Z] [Nonempty Z]
    (L : Layout Plane Z) {s : Finset Plane} (hs : s.Nonempty) (hl : L.supp ⊆ s)
    (x y : Z → ℂ)
    (h : ∀ p ∈ s, ∀ i j, x i ≠ 0 → y j ≠ 0 → ¬ L.rel p i j) :
    P.ρ L (x+y) ^ (width s + t/2)⁻¹ =
      P.ρ L x ^ (width s + t/2)⁻¹ + P.ρ L y ^ (width s + t/2)⁻¹ := by
  have k : Profile.Block s L (fun b => bif b then x else y) := by
    intro p hp a b i j r hi hj
    cases a <;> cases b
    · rfl
    · exact (h p hp j i hj hi (L.symm r)).elim
    · exact (h p hp i j hi hj r).elim
    · rfl
  simpa using P.direct k hs hl

lemma split_price (p q : Plane) (c d : ℂ) :
    let w := (width (hall g.portLayout p q) + b.t/2)⁻¹
    let pay := b.price.ρ (output g p q)
    pay (c • vec (signal g v) + d • vec (remote g 0)) ^ w =
      pay (c • vec (signal g v)) ^ w + pay (d • vec (remote g 0)) ^ w := by
  apply direct2 _ _ (Finset.insert_nonempty ..) (output_supp ..)
  rintro s hs ⟨⟨x,t⟩,i,w⟩ ⟨u,j,v'⟩ hx hy r

  cases x <;> simp [vec,signal] at hx
  obtain ⟨rfl,rfl,rfl,_⟩ := hx
  cases j <;> simp [vec,remote,bar,phase] at hy
  obtain ⟨rfl,_⟩ := hy
  simp [lobby] at hs
  rcases hs with rfl|rfl|⟨y,hy,rfl⟩
  · cases r.2.1 rfl
  · cases r.1.1 rfl
  · cases r.1.2 ⟨y,hy⟩ rfl
end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-!
# Extracting entropy along the exchange
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

/-- Input-to-output log price gain, after accounting for change of entropy
coefficient. -/
def Reward (w v p x y d : ℝ) : Prop :=
  0 < p → 0 < x ∧ 0 < y ∧ d ≤ Real.log y - Real.log x + (w-v) * Real.log p

lemma Reward.amplitude {w v p x y d t : ℝ} (h : Reward w v p x y d)
    (hw : 0 < w) (hv : 0 < v) (hp : 0 ≤ p) (ht : 0 < t) (M : ℝ) :
    ∃ c : ℂ, (‖c‖ ^ t * x) ^ w⁻¹ = p ∧
      p * (v + d - M) ≤
        (‖c‖ ^ t * y) ^ v⁻¹ * (v / Real.exp (M/v)) := by
  rcases hp.eq_or_lt with rfl|hp
  · exact ⟨0,by simp [Real.zero_rpow,hw.ne',hv.ne',ht.ne']⟩
  obtain ⟨hx,hy,hd⟩ := h hp
  let a := w * Real.log p - Real.log x
  refine ⟨Real.exp (a/t),?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul, div_mul_cancel₀ _ ht.ne']
  constructor
  · rw [← Real.exp_log hx]
    dsimp [a]
    rw [← Real.exp_add,sub_add_cancel,←Real.exp_mul,mul_comm w,mul_inv_cancel_right₀ hw.ne',
      Real.exp_log hp]

  · calc
      _ = p * ((d-M)/v + 1) * v := by field_simp; ring
      _ ≤ p * Real.exp ((d-M)/v) * v := by gcongr; exact Real.add_one_le_exp _
      _ = Real.exp (Real.log p + (d-M)/v + M/v) * (v / Real.exp (M/v)) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log hp]
        field_simp
      _ ≤ _ := by
        rw [← Real.exp_log hy, ← Real.exp_add, ← Real.exp_mul]
        gcongr
        field_simp
        unfold a
        linarith

variable [Fintype X] [Fintype Y] [Nonempty (X ⊕ Y)]
variable (g : Gen (X ⊕ Y)) (v : g.portLayout.port) (b : VolumeData)

open Tensor.Flat

lemma rewards {a : ℝ} (tg : g.Thread a) (r : Plane) {k p q : ℝ} (hk : 0 < k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p+q = 1) {d e : ℝ} :
    let s := b.flip.hub k
    let w := width (lobby g.portLayout r) + b.t
    let u := width (hall g.portLayout r s) + b.t/2
    let pay := b.price.ρ (input g r)
    let get := b.price.ρ (output g r s)
    0 < w → 0 < u →
    Reward w u p (pay (vec (raw g))) (get (vec (signal g v))) d →
    Reward w u q (pay (vec (vac g v)))
      (get ((atten (X ⊕ Y) : ℂ) • vec (remote g 0))) e →
    p * d + q * e ≤ (price g a k + b.t) * Real.log 2 := by
  intro s w u pay get hw hu hx hy
  let M := (price g a k + b.t) * Real.log 2
  obtain ⟨α,hα,oα⟩ := hx.amplitude hw hu hp b.tpos M
  obtain ⟨β,hβ,oβ⟩ := hy.amplitude hw hu hq b.tpos M
  have low (z : ℂ) (hz : ‖z‖ = ‖α‖) :
      pay (z • vec (raw g) + β • vec (vac g v)) ≤ 1 := by

    apply (Real.rpow_le_rpow_iff (b.price.nonneg ..) zero_le_one (inv_pos.mpr hw)).mp
    refine (b.price.add _ (Finset.insert_nonempty ..) (input_supp ..) _ _).trans ?_
    rw [Thermal.smul,Thermal.smul,hz,hα,hβ,hone,Real.one_rpow]
  have out := Real.rpow_le_rpow (b.price.nonneg ..)
    (exchange g v b tg r hk α β low) (inv_nonneg.mpr hu.le)
  have E : 2 ^ price g a k * 2 ^ b.t = Real.exp M := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm]
  rw [split_price, ← smul_smul, Thermal.smul, Thermal.smul,
    E, ← Real.exp_mul, ← div_eq_mul_inv] at out
  have H := add_le_add oα oβ
  rw [← add_mul] at H
  have J := H.trans (mul_le_mul_of_nonneg_right out (by positivity))
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at J
  change _ ≤ M
  linarith only [J, show (p+q)*(u-M) = u-M by rw [hone,one_mul]]
end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-!
# Complementary bank inequality
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

open Tensor.Flat

lemma dist_opposite (b : VolumeData) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    dist (b.hub h) (b.flip.hub k) = h+k := by
  unfold VolumeData.hub
  rw [VolumeData.flip_side, Side.flip_hub, Side.dist_hub, sub_neg_eq_add, abs_of_pos (by positivity)]

variable [Fintype X] [Fintype Y] (g : Gen (X ⊕ Y)) (b : VolumeData)

section

variable [Nonempty (X ⊕ Y)]

lemma raw_reward (v : g.portLayout.port) {h k L p w u E : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hp : p ≤ 1) (hx : (Fintype.card X : ℝ) = p * L)
    (hw : w-u+k ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (raw g)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k)) (vec (signal g v)))
      (k * Real.log L - (led g).fee b h + E * Real.log p) := by
  intro pos
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card X by rw [hx]; positivity))

  rw [raw_price]
  have d := signal_price g v b (b.hub h) (b.flip.hub k)
  refine ⟨Gen.face_pos ..,lt_of_lt_of_le (by positivity) d,?_⟩
  have l := Real.log_le_log (by positivity) d
  rw [dist_opposite _ hh hk,Real.log_rpow (by positivity),
    hx,Real.log_mul pos.ne' hL.ne'] at l
  rw [Gen.fee,hx,Real.log_mul pos.ne' hL.ne']
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma vac_reward (v : g.portLayout.port) (h : ℝ) {k L p w u E : ℝ}
    (hL : 0 < L) (hd : (Fintype.card (X ⊕ Y) : ℝ) = L)
    (hp : p ≤ 1) (hy : (Fintype.card Y : ℝ) = p * L)
    (hw : w-u+k+b.t/2 ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (vac g v)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k))
        ((atten (X ⊕ Y) : ℂ) • vec (remote g 0)))
      (k * Real.log L + (trail g.shadow).fee b.flip k + E * Real.log p) := by
  intro pos
  have : Nonempty Y := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card Y by rw [hy]; positivity))
  have d := remote_price g b.flip (b.hub h) k
  rw [VolumeData.flip_price] at d
  have l := Real.log_le_log (Gen.face_pos ..) d

  have dpos := lt_of_lt_of_le (Gen.face_pos ..) d
  rw [vac_price,Thermal.smul,Complex.norm_real,Real.norm_of_nonneg (atten_pos _).le,
    atten,hd]
  refine ⟨zero_lt_one, mul_pos (by positivity) dpos, ?_⟩
  rw [Gen.fee,VolumeData.flip_t,Real.log_mul (by positivity) dpos.ne',Real.log_rpow (by positivity),
    Real.log_inv,Real.log_sqrt hL.le,hy,Real.log_mul pos.ne' hL.ne',Real.log_one]
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma split_le {a h k L p q : ℝ} (tg : g.Thread a) (hh : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hd : (Fintype.card (X ⊕ Y) : ℝ) = L)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p + q = 1)
    (hx : (Fintype.card X : ℝ) = p * L) (hy : (Fintype.card Y : ℝ) = q * L) :
    let E := 2 * g.portLayout.rad + b.t
    p * (k * Real.log L - (led g).fee b h + E * Real.log p) +
      q * (k * Real.log L + (trail g.shadow).fee b.flip k + E * Real.log q) ≤
      (price g a k + b.t) * Real.log 2 := by
  intro E
  let r := b.hub h
  let s := b.flip.hub k
  have inw : width (lobby g.portLayout r) ≤ h + 2 * g.portLayout.rad := by
    simpa [abs_of_pos hh,lobby,r,VolumeData.hub] using b.side.width_hub_le h g.portLayout.sites_nonempty
      (fun _ => g.portLayout.le_rad)

  have outw : h+k ≤ width (hall g.portLayout r s) := by
    rw [← dist_opposite b hh hk, ← Cap.width_pair]
    apply PeriodRelations.TensorCost.width_mono (Finset.insert_nonempty ..)
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> simp [hall,lobby,r,s]
  have := b.tpos
  refine rewards g (Classical.arbitrary _) b tg r hk hp hq hone
    (add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) this)
    (add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) (by positivity)) ?_ ?_
  · apply raw_reward g b _ hh hk hL (by linarith) hx
    unfold E
    linarith
  · apply vac_reward g b _ _ hL hd (by linarith) hy
    unfold E
    linarith

end

/-- Inequality of complementary sectors. The hubs are opposite, at
independently chosen distances. -/
theorem complementary {a h k : ℝ} (tg : g.Thread a) (hh : 0 < h) (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail g.shadow).fee b.flip k ≤
      Fintype.card X * (led g).fee b h +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with e|_
  · have : IsEmpty X := ⟨fun x => e.false (.inl x)⟩
    have : IsEmpty Y := ⟨fun y => e.false (.inr y)⟩
    simp
  let L : ℝ := Fintype.card (X ⊕ Y)
  have hL : 0 < L := by unfold L; positivity
  let p := Fintype.card X / L
  let q := Fintype.card Y / L
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hone : p + q = 1 := by
    rw [← add_div,div_eq_one_iff_eq hL.ne']
    simp [L]
  have hx : (Fintype.card X : ℝ) = p*L := (div_mul_cancel₀ _ hL.ne').symm

  have hy : (Fintype.card Y : ℝ) = q*L := (div_mul_cancel₀ _ hL.ne').symm
  rw [hx,hy,mul_comm p,mul_comm q,mul_assoc,mul_assoc,← mul_add]
  have t := split_le g b tg hh hk hL rfl hp hq hone hx hy
  let E := 2 * g.portLayout.rad + b.t
  have ep : (price g a k + b.t) * Real.log 2 = far g.portLayout k * Real.log L + a + E * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [price,bits_eq,Real.logb]
    unfold L E
    field_simp
    ring
  have he : 0 ≤ E := add_nonneg (mul_nonneg (by norm_num) g.portLayout.rad_nonneg) b.tpos.le
  have pen : -E ≤ E * (p * Real.log p + q * Real.log q) := by
    rw [← mul_neg_one]
    apply mul_le_mul_of_nonneg_left _ he
    linarith [Real.self_sub_one_le_mul_log hp, Real.self_sub_one_le_mul_log hq]
  rw [ep] at t
  apply mul_le_mul_of_nonneg_left _ hL.le
  linarith only [t,pen, show E * Real.log 2 ≤ E by
      exact mul_le_of_le_one_right he (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]),
    show (p+q)*(k * Real.log L) = k * Real.log L by rw [hone,one_mul],
    tg.nonneg,b.tpos]
end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

/-!
# Complementarity at infinity
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open TensorBound
open TensorBound.Cross (led trail)
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {a : ℝ}

namespace Gen.Thread
variable {g : Gen (X ⊕ Y)}

lemma row_equiv {f : Gen X} (t : f.Thread a) (e : Y ≃ X) :
    (f.rows _ e.injective).Thread a :=
  t.rows _ _ (Fintype.card_congr e)

lemma trail_fee_le (t : g.Thread a) (b : VolumeData) {k : ℝ} (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail g.shadow).fee b.flip k ≤
      (led g).total b +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) :=
  ge_of_tendsto ((Gen.tends_total ..).add_const _)
    ((eventually_gt_atTop 0).mono (fun _ hh => Cross.complementary g b t hh hk))

lemma led_fee_le (t : g.Thread a) (b : VolumeData) {k : ℝ} (hk : 0 < k) :
    (Fintype.card X : ℝ) * (led g).fee b k ≤
      (trail g.shadow).total b.flip +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
  have h := (t.shadow.row_equiv (Equiv.sumComm Y X)).trail_fee_le b.flip hk

  change _ * (led g.shadow.shadow).fee _ _ ≤ _ at h
  rw [shadow_shadow,VolumeData.flip_flip,Fintype.card_congr (Equiv.sumComm Y X)] at h
  exact h

/-- Opposite, conjugate, complementary total volumes agree
up to an extensive error on integral resources. -/
theorem complements (t : g.Thread a) (b : VolumeData) :
    |(led g).total b - (trail g.shadow).total b.flip| ≤
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t)) := by
  have l := (((tends_far g.portLayout).mul_const (Real.log (Fintype.card (X ⊕ Y)))).const_add
    (4 * (a + g.portLayout.rad + b.t))).const_mul (Fintype.card (X ⊕ Y) : ℝ)
  rw [zero_mul,add_zero] at l
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact le_of_tendsto_of_tendsto (Gen.tends_total ..) (l.const_add _)
      ((eventually_gt_atTop 0).mono (fun _ hk => t.led_fee_le b hk))
  · rw [sub_le_iff_le_add']
    exact le_of_tendsto_of_tendsto (Gen.tends_total ..) (l.const_add _)
      ((eventually_gt_atTop 0).mono (fun _ hk => t.trail_fee_le b hk))

theorem total_near {f : Gen X} (t : f.Thread a) (b : VolumeData) :
    |f.total b| ≤ Fintype.card X * (4 * (a + f.portLayout.rad + b.t)) := by
  have h := (t.row_equiv (Equiv.sumEmpty X Empty)).complements b
  rw [Gen.total_empty (X := Empty),sub_zero,Fintype.card_congr (Equiv.sumEmpty X Empty)] at h
  exact h
