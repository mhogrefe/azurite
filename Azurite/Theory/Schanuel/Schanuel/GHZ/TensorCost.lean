/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/TensorCost.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GHZ.FiniteStates
public import Azurite.Theory.Schanuel.PeriodRelations.Score.Volume
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Move

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
# Local drawings

Lightweight notation/proofs for specifying tensors and local
restriction kernels via updates of (unnormalized!) expectations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

/-- Read the tensor as a weight against a test function. -/
def read [Fintype X] (t f : X → ℂ) : ℂ := ∑ x, t x * f x

lemma read_at [Fintype X] (t : X → ℂ) (a : X) [DecidableEq X] :
    read t (fun x => if x = a then 1 else 0) = t a := by
  simp [read]

lemma read_ext [Fintype X] {t u : X → ℂ} (h : ∀ f, read t f = read u f) : t = u :=
  funext fun a => by rw [← read_at t a, ← read_at u a, h]

lemma read_mul [Fintype X] (t : X → ℂ) (c : ℂ) (f : X → ℂ) :
    read t (fun x => c * f x) = c * read t f := by
  simp_rw [read, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma read_pair [Fintype X] [Fintype Y] (t : X → ℂ) (u : Y → ℂ) (f : X × Y → ℂ) :
    read (tmul t u) f = read t (fun x => read u (fun y => f (x, y))) := by
  simp [read, Fintype.sum_prod_type, tmul, Finset.mul_sum, mul_assoc]

/-- Emit one tensor-coordinate per hidden label. -/
def draw [Fintype X] (p : X → Y) (w : X → ℂ) (y : Y) : ℂ :=
  ∑ x, if p x = y then w x else 0

lemma read_draw [Fintype X] [Fintype Y] (p : X → Y) (w : X → ℂ) (f : Y → ℂ) :
    read (draw p w) f = ∑ x, w x * f (p x) := by
  simp_rw [read, draw, Finset.sum_mul]
  rw [Finset.sum_comm]; simp

lemma read_emit [Fintype X] [Fintype Y] (p : X → Y) (f : Y → ℂ) :
    read (draw p 1) f = ∑ x, f (p x) := by simp [read_draw]

lemma draw_at [Fintype X] {p : X → Y} (h : Function.Injective p) (w : X → ℂ) (x : X) :
    draw p w (p x) = w x := by simp [draw, h.eq_iff]

lemma draw_one_ne [Fintype X] [Nonempty X] [Fintype Y] (p : X → Y) : draw p 1 ≠ 0 := by
  intro h
  have e := read_emit p 1
  rw [h] at e
  simpa [read] using e.symm

lemma draw_alg [Fintype X] (p : X → Y) {w : X → ℂ} (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hw : ∀ x, σ (w x) = w x) (y) :
    σ (draw p w y) = draw p w y := by
  simp [draw, apply_ite σ, hw]

section
variable {S : Type} {L : Layout S X} {M : Layout S Y}
variable [Fintype X] [Fintype Y]

lemma route_kernel {p : X → Y} {a : X → ℂ} (hp : L.Local M p)
    (ha : L.Pure a) :
    ∃ k : X × Y → ℂ, (L.prod M).Pure k ∧
      ∀ (t : X → ℂ) (u : Y → ℂ),
        (∀ f, read t (fun x => a x * f (p x)) = read u f) →
        ∀ y, ∑ x, t x * k (x,y) = u y := by
  refine ⟨_, (ha.pull (L.local_fst M)).mul <|
    Layout.pure_eq (hp.comp (L.local_fst M)) (L.local_snd M), ?_⟩
  intro t u h y
  exact (h _).trans (read_at u y)

lemma route (t : X → ℂ) (u : Y → ℂ) (p : X → Y) (a : X → ℂ)
    (hp : L.Local M p) (ha : L.Pure a)
    (h : ∀ f, read t (fun x => a x * f (p x)) = read u f) :
    L.Res t M u := by
  obtain ⟨k, hk, hk'⟩ := route_kernel hp ha
  exact (funext (hk' _ _ h)) ▸ Layout.res_kernel t hk

lemma send (p : X → Y) {t : X → ℂ} {u : Y → ℂ}
    (hp : L.Local M p)
    (h : ∀ f, read t (fun x => f (p x)) = read u f) :
    L.Res t M u :=
  route t u p _ hp (L.pure_const 1) fun f => by simpa using h f

end

lemma read_prod (t : Tile X) (u : Tile Y) (xy : X × Y) (f) :
    read ((t.prod u).gen.mat xy) f =
      read (t.gen.mat xy.1) (fun i => read (u.gen.mat xy.2) (fun j => f (i,j))) :=
  read_pair ..

lemma read_rows (t : Tile X) (e : Y ≃ X) (y : Y) (f) :
    read ((t.rows e).gen.mat y) f = read (t.gen.mat (e y)) f := rfl

lemma read_beside (t : Tile X) (u : Tile Unit) (x : X) (f) :
    read ((t.beside u).gen.mat x) f =
      read (t.gen.mat x) (fun i => read (u.gen.mat ()) (fun j => f (i,j))) :=
  read_pair ..

lemma read_vec [Fintype X] [Fintype Y] (A : Matrix X Y ℂ) (f) :
    read (ThermalPrice.vec A) f = ∑ x, read (A x) (fun y => f (x,y)) := by
  simp [read, ThermalPrice.vec, Fintype.sum_prod_type]

/-- Pairing produce the second tile by local processing of the first. -/
def Prints (t u : Tile X) : Prop :=
  t.pay = u.pay ∧
  ∃ (p : t.gen.portLayout.port → u.gen.portLayout.port) (a : t.gen.portLayout.port → ℂ),
    t.gen.portLayout.net.Local u.gen.portLayout.net p ∧
    t.gen.portLayout.net.Pure a ∧
    ∀ x f, read (t.gen.mat x) (fun i => a i * f (p i)) = read (u.gen.mat x) f

variable {t u v : Tile X}

lemma Prints.of (p : t.gen.portLayout.port → u.gen.portLayout.port)
    (pay : t.pay = u.pay) (hp : t.gen.portLayout.net.Local u.gen.portLayout.net p)
    (h : ∀ x f, read (t.gen.mat x) (fun i => f (p i)) = read (u.gen.mat x) f) :
    Prints t u :=
  ⟨pay, p, (fun _ => 1), hp, Layout.pure_const .., fun x f => by simpa using h x f⟩

lemma Prints.trans (h : Prints t u) (k : Prints u v) : Prints t v := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨e',q,b,hq,hb,J⟩ := k
  refine ⟨e.trans e', _, _, hq.comp hp, ha.mul (hb.pull hp), fun x f => ?_⟩
  rw [← J, ← H]
  simp [mul_assoc]

lemma Prints.rows (h : Prints t u) (e : Y ≃ X) : Prints (t.rows e) (u.rows e) := by
  obtain ⟨h,p,a,hp,ha,H⟩ := h
  exact ⟨h,p,a,hp,ha,fun y => H _⟩

lemma Prints.prod (h : Prints t u) {t' u' : Tile Y} (k : Prints t' u') :
    Prints (t.prod t') (u.prod u') := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨e',q,b,hq,hb,J⟩ := k
  refine ⟨congrArg₂ _ e e', _, _,
    (hp.comp (Layout.local_fst _ _)).prod (hq.comp (Layout.local_snd _ _)), ha.tmul hb,
    fun x f => ?_⟩
  rw [read_prod, read_prod, ← H]
  simp_rw [← J]
  simp [tmul, mul_assoc, read_mul]

lemma Prints.zip (t : Tile X) (t' : Tile Y) (w w' : Tile Unit) :
    Prints ((t.prod t').beside (w.beside w')) ((t.beside w).prod (t'.beside w')) := by
  let e := Equiv.prodProdProdComm t.gen.portLayout.port t'.gen.portLayout.port
    w.gen.portLayout.port w'.gen.portLayout.port
  apply Prints.of e (add_add_add_comm ..)
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
  · intro x f
    unfold read
    refine Fintype.sum_equiv e _ _ fun z => congrArg₂ _ (mul_mul_mul_comm ..) rfl

lemma Prints.made (h : Prints t u) : u.Made t := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨k,hk,E⟩ := route_kernel (hp.map wall) (ha.map wall)
  exact ⟨e.symm, Matrix.of fun i j => k (i,j), hk.tp, by
    ext x y; exact E _ _ (H x) y⟩

lemma Prints.res (h : Prints t u) (z : Plane) [Fintype X] :
    (t.gen.portLayout.scene z X).Res (ThermalPrice.vec t.gen.mat)
      (u.gen.portLayout.scene z X) (ThermalPrice.vec u.gen.mat) := by
  obtain ⟨_,p,a,hp,ha,H⟩ := h
  refine route _ _ _ _ ((Layout.local_fst _ _).prod ((hp.map wall).comp
    (Layout.local_snd _ _))) ((ha.map wall).pull (Layout.local_snd _ _)) ?_
  intro f
  rw [read_vec, read_vec]
  exact Finset.sum_congr rfl fun x _ => H x (fun y => f (x,y))

section
variable (c : Config X)

def dark : X := c.encode.symm (fun _ => false)

@[simp]
lemma phase_dark (x : X) : c.phase x (dark c) = 1 := by
  simp [Config.phase, dark]

lemma phase_alg (x y : X) (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (c.phase x y) = c.phase x y := by
  rcases c.phase_sign x y with h | h <;> simp [h]

@[simp] lemma xor_xor' (x y : X) : c.xor (c.xor x y) y = x := by
  rw [c.xor_comm, c.xor_comm x, c.xor_xor]

variable [Fintype X] [Nonempty X]

def phaseMat : Matrix X X ℂ := Matrix.of c.phase

lemma phase_surj : Surj (phaseMat c) := by
  let B : Matrix X X ℂ := Matrix.of fun x y => c.phase y x / Fintype.card X
  have e : phaseMat c * B = 1 := by
    ext x y
    simp only [phaseMat, B, Matrix.mul_apply, Matrix.of_apply, ← mul_div_assoc,
      ← Finset.sum_div, c.autocorrelation, Matrix.one_apply]
    split <;> simp
  intro v
  exact ⟨_, (Matrix.mulVec_mulVec v (phaseMat c) B).trans (by simp [e])⟩

lemma phase_sub_surj [Fintype Y] {A : Matrix X Y ℂ}
    (p : X → Y) (h : ∀ x i, A x (p i) = c.phase x i) :
    Surj A := by
  intro v
  obtain ⟨w, rfl⟩ := phase_surj c v
  refine ⟨draw p w, funext fun x => ?_⟩
  calc
    _ = read (draw p w) (A x) := Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = _ := by
      simp_rw [read_draw, h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end

lemma surj_unit [Fintype X] {v : X → ℂ} (h : v ≠ 0) :
    Surj (Matrix.of (fun _ : Unit => v)) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  change v x ≠ 0 at hx
  intro g
  exact ⟨fun y => if y = x then g () / v x else 0, funext fun ⟨⟩ => by
    simp [Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hx]⟩

lemma fixed_uniform {t : Tile X}
    (h : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) x i, σ (t.gen.mat x i) = t.gen.mat x i) : t.Uniform :=
  fun σ => ⟨1, norm_one, by simp [h]⟩

lemma beside_uniform {t : Tile X} (h : t.Uniform) {w : Tile Unit}
    (k : w.Uniform) : (t.beside w).Uniform := by
  intro σ
  obtain ⟨a,ha,e⟩ := h σ
  obtain ⟨b,hb,e'⟩ := k σ
  refine ⟨a*b, by simp [ha,hb], fun x p => ?_⟩
  change σ (_ * _) = _
  rw [map_mul, e, e']
  exact mul_mul_mul_comm ..

variable [Fintype X] [Nonempty X]

lemma read_curtain (a b : ℝ) (x : X) (f) :
    read ((Tile.curtain X a b).gen.mat x) f = f (x,x) := by
  unfold read
  simp [Tile.curtain_mat]
  exact Fintype.sum_ite_eq' (x,x) f

lemma read_curtain_wing (a b : ℝ) (c : Config X) (x : X) (f) :
    read (((Tile.curtain X a b).wing c).gen.mat x) f =
      ∑ z, (c.phase x z / Real.sqrt (Fintype.card X)) * f (z,z) := by
  unfold read
  change ∑ i, (c.walsh * (Tile.curtain X a b).gen.mat) x i * f i = _
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Tile.curtain_mat, c.walsh_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact Fintype.sum_ite_eq' (z,z) _

lemma small_atom {r R : ℝ} (h : |r| ≤ R) : (PortLayout.atom r X).rad ≤ R :=
  (PortLayout.rad_atom_le ..).trans h

lemma small_prod {R : ℝ} {m n : PortLayout} (h : m.rad ≤ R) (k : n.rad ≤ R) :
    (m.prod n).rad ≤ R :=
  (PortLayout.rad_prod_le ..).trans (max_le h k)
end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost
end
end

end

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

def size (X : Type) [Fintype X] : ℝ := Real.log (Fintype.card X)

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
variable {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma size_prod : size (X × Y) = size X + size Y := by
  unfold size
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

@[simp] lemma size_unit : size Unit = 0 := by simp [size]

lemma charge_le (v : Profile) (h : L.Res T M U) (hne : U ≠ 0) :
    ThermalPrice.ice v M U ≤ ThermalPrice.ice v L T :=
  Real.log_le_log (zero_lt_one.trans_le (v.one_le _ hne)) (v.mono h)

lemma charge_mul (v : Profile) (L : Layout Plane X) (M : Layout Plane Y)
    (hT : T ≠ 0) (hU : U ≠ 0) :
    ThermalPrice.ice v (L.prod M) (tmul T U) = ThermalPrice.ice v L T + ThermalPrice.ice v M U := by
  unfold ThermalPrice.ice
  rw [v.mul, Real.log_mul
    (zero_lt_one.trans_le (v.one_le _ hT)).ne' (zero_lt_one.trans_le (v.one_le _ hU)).ne']

variable {v : Profile}

lemma charge_mix {S : Type} (hc : Score.Conic v) (N : Layout S X) (T : X → ℂ)
    (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ThermalPrice.ice v (N.map (fun i => a • p i + b • q i)) T ≤
      a * ThermalPrice.ice v (N.map p) T + b * ThermalPrice.ice v (N.map q) T := by
  simp_rw [ThermalPrice.ice, Score.logρ_eq, ← mul_assoc]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hc _ _ _ _ ha hb) (Real.log_pos (by norm_num)).le

open Filter Topology

def net (v : Profile) (s : Side) (t : Tile X) (h : ℝ) :=
  ThermalPrice.ice v (t.gen.portLayout.scene (s.hub h) X) (ThermalPrice.vec t.gen.mat) - h * size X + t.pay

def income (v : Profile) (s : Side) (t : Tile X) := t.gen.coldVolume v s 0 + t.pay

lemma tendsto_net (hv : v.Tight) (s : Side) (t : Tile X) :
    Tendsto (net v s t) atTop (𝓝 (income v s t)) := by
  apply Tendsto.add_const
  refine (t.gen.tendsto_coldVolume hv (.zero _) s).congr (fun h => ?_)
  exact congrArg (· - h * size X) (Score.fee_plain ..)

lemma balanced_iff (hv : v.Tight) (t : Tile X) :
    t.Balanced v ↔ ∀ s, income v s t = 0 :=
  ⟨fun h s => tendsto_nhds_unique (tendsto_net hv s t) (h s),
   fun h s => (h s) ▸ tendsto_net hv s t⟩

lemma Prints.income_le (hv : v.Tight) (s : Side) {t u : Tile X} (h : Prints t u) :
    income v s u ≤ income v s t := by
  refine le_of_tendsto_of_tendsto' (tendsto_net hv s u) (tendsto_net hv s t)
    fun z => add_le_add (sub_le_sub ?_ le_rfl) h.1.symm.le
  exact charge_le v (h.res _) u.gen.vec_ne

lemma income_prod (hv : v.Tight) (s : Side) (t : Tile X) (u : Tile Y) :
    income v s (t.prod u) = income v s t + income v s u := by
  refine tendsto_nhds_unique (tendsto_net hv s _)
    (((tendsto_net hv s t).add (tendsto_net hv s u)).congr
      (fun h => ?_))
  let z := s.hub h
  have e : ThermalPrice.ice v ((t.prod u).gen.portLayout.scene z (X × Y)) (ThermalPrice.vec (t.prod u).gen.mat) =
      ThermalPrice.ice v (t.gen.portLayout.scene z X) (ThermalPrice.vec t.gen.mat) +
      ThermalPrice.ice v (u.gen.portLayout.scene z Y) (ThermalPrice.vec u.gen.mat) := by
    rw [← charge_mul _ _ _ t.gen.vec_ne u.gen.vec_ne]
    change ThermalPrice.ice v (((t.gen.portLayout.prod u.gen.portLayout)).scene _ _) _ = _
    rw [PortLayout.scene, PortLayout.prod_bank]
    refine congrArg Real.log (v.equiv (Equiv.prodProdProdComm ..) ?_ (fun _ => rfl))
    exact fun _ _ _ p =>
      ⟨⟨fun h => (congrArg (@Prod.fst X Y) (p.1 h)), p.2.1⟩,
       ⟨fun h => (congrArg (@Prod.snd X Y) (p.1 h)), p.2.2⟩⟩
  unfold z at e
  unfold net
  rw [e, size_prod, show (t.prod u).pay = t.pay + u.pay from rfl]
  ring

lemma income_rows (hv : v.Tight) (s : Side) (t : Tile X) (e : Y ≃ X) :
    income v s (t.rows e) = income v s t := by
  refine tendsto_nhds_unique (tendsto_net hv s _)
    ((tendsto_net hv s t).congr fun h => ?_)
  unfold net size
  rw [Fintype.card_congr e]
  symm
  refine congrArg (fun r => Real.log r - h * size X + t.pay)
    (v.equiv (e.prodCongr (.refl _)) ?_ fun _ => rfl)
  exact fun _ _ _ p => ⟨fun h => congrArg e (p.1 h), p.2⟩

lemma income_beside (hv : v.Tight) (s : Side) (t : Tile X) (u : Tile Unit) :
    income v s (t.beside u) = income v s t + income v s u := by
  rw [Tile.beside, income_rows hv, income_prod hv]

omit [Nonempty X] in
lemma income_wing (s : Side) (t : Tile X) (c : Config X) :
    income v s (t.wing c) = income v s t :=
  by simp [income, Tile.wing, Tile.push, Gen.coldVolume_push _ _ (.zero _)]

structure Coupon (v : Profile) (R : ℝ) (t : Tile Unit) : Prop where
  zero : ∀ s, income v s t = 0
  uniform : t.Uniform
  small : t.rad ≤ R

variable {R : ℝ}

lemma Coupon.beside (hv : v.Tight) {t u : Tile Unit}
    (h : Coupon v R t) (k : Coupon v R u) : Coupon v R (t.beside u) :=
  ⟨fun s => by rw [income_beside hv, h.zero, k.zero, add_zero],
    beside_uniform h.uniform k.uniform, small_prod h.small k.small⟩

/-- Certification of generation with zero-income auxiliary resources. -/
def Supply (v : Profile) (R : ℝ) (t p : Tile X) :=
  ∃ w, Coupon v R w ∧ Prints (t.beside w) p

variable {t p : Tile X}

omit [Fintype X] [Nonempty X] in
lemma Supply.more (h : Supply v R t p) {q : Tile X} (k : Prints p q) :
    Supply v R t q := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,a,b.trans k⟩

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma Supply.prod (hv : v.Tight) (h : Supply v R t p) {u q : Tile Y} (k : Supply v R u q) :
    Supply v R (t.prod u) (p.prod q) := by
  obtain ⟨w,a,b⟩ := h
  obtain ⟨w',a',b'⟩ := k
  exact ⟨_, a.beside hv a', (Prints.zip ..).trans (b.prod b')⟩

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma Supply.rows (h : Supply v R t p) (e : Y ≃ X) :
    Supply v R (t.rows e) (p.rows e) := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,a,b.rows e⟩

lemma Supply.income_le (hv : v.Tight) (s : Side) (h : Supply v R t p) :
    income v s p ≤ income v s t := by
  obtain ⟨w,a,b⟩ := h
  simpa [income_beside hv, a.zero] using b.income_le hv s

lemma Supply.covers (hv : v.Tight) (h : Supply v R t p)
    (tight : ∀ s, income v s p = 0) (uniform : p.Uniform) (small : p.rad ≤ R) :
    Tile.Covers v R p t := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨(balanced_iff hv p).mpr tight, uniform, small, w, (balanced_iff hv w).mpr a.zero,
    a.uniform, a.small, b.made⟩

/-! MidpointBound convexity of income for any patch. -/

lemma mix_fst (x : Legs) : mix 0 x = x.1 := by simp [mix]

lemma mix_snd (x : Legs) : mix 1 x = x.2 := by simp [mix]

lemma mix_mid (x : Legs) : mix (1/2) x = (x.1+x.2)/2 := by unfold mix; ring

lemma mix_diag (t x : ℝ) : mix t (x,x) = x := by simp only [mix]; ring

lemma mix_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : Legs} (h : a ≤ b) :
    mix t a ≤ mix t b :=
  add_le_add (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h.2 ht.1)

lemma mix_bound {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a : Legs} (h : BoundedLegs R a) :
    |mix t a| ≤ R :=
  abs_le.mpr ⟨(mix_diag t (-R)).symm.trans_le
    (mix_le ht ⟨(abs_le.mp h.1).1, (abs_le.mp h.2).1⟩),
    (mix_diag t R).le.trans' (mix_le ht ⟨(abs_le.mp h.1).2, (abs_le.mp h.2).2⟩)⟩

lemma income_mid (hv : v.Tight) (hc : Score.Conic v) (s : Side) (q : Patch X) :
    income v s (q.tile (1/2)) ≤ (income v s (q.tile 0) + income v s (q.tile 1)) / 2 := by
  refine le_of_tendsto_of_tendsto' (tendsto_net hv s _)
    (((tendsto_net hv s _).add (tendsto_net hv s _)).div_const 2) fun h => ?_
  let F (r : ℝ) (i : Option Legs) := i.elim (s.hub h) (wall ∘ mix r)
  let B := (Layout.atom (none : Option Legs) X).prod (q.net.map some)
  have e (r : ℝ) :
      net v s (q.tile r) h =
        ThermalPrice.ice v (B.map (F r)) (ThermalPrice.vec q.mat) - h * size X + mix r q.pay := by
    unfold B
    rw [Layout.map_prod, Layout.map_atom, ← Layout.map_comp,
      show F r ∘ some = wall ∘ mix r from rfl, Layout.map_comp]
    rfl
  have j : (fun i => (1/2 : ℝ) • F 0 i + (1/2 : ℝ) • F 1 i) = F (1/2) := by
    funext i
    cases i with
    | none => simp [F, ← add_smul]; norm_num
    | some i =>
      ext k
      fin_cases k <;> simp [F, mix]
      norm_num
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  have g := charge_mix hc B (ThermalPrice.vec q.mat) (F 0) (F 1) hh hh
  rw [j] at g
  rw [e, e, e, mix_fst, mix_snd, mix_mid]
  linarith only [g]

/-! ## Exact price for arbitrary presentations of copy tensors -/

variable {I : Type} [Fintype I] [Nonempty I]

lemma relabel_draw (v : Profile) (f : I → X) (g : I → Y)
    (h : ∀ a i j, L.rel a (f i) (f j) → M.rel a (g i) (g j)) :
    ThermalPrice.ice v M (draw g 1) ≤ ThermalPrice.ice v L (draw f 1) := by
  have factors (a : Plane) : Function.FactorsThrough (M.coord a ∘ g) (L.coord a ∘ f) := by
    intro i j
    simpa using h a i j
  let e (a : Plane) := Function.extend (L.coord a ∘ f) (M.coord a ∘ g) (Classical.arbitrary _)
  let p x := M.legEquiv.symm fun a => e a (L.coord a x)
  have coord a x : M.coord a (p x) = e a (L.coord a x) := congrFun (M.legEquiv.apply_symm_apply _) a
  refine charge_le v (send p ?_ ?_) (draw_one_ne _)
  · intro a x y hxy
    rw [← Layout.coord_eq_iff] at hxy ⊢
    rw [coord, coord, hxy]
  · have get i : p (f i) = g i := by
      apply M.separate
      intro a
      rw [← Layout.coord_eq_iff, coord]
      exact (factors a).extend_apply _ i
    intro k
    rw [read_emit, read_emit]
    simp [get]

lemma charge_copy' (v : Profile) (s : Finset Plane) (hs : s.Nonempty) (f : I → X)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    ThermalPrice.ice v L (draw f 1) = v.overhead s * size I := by
  have := hs.to_subtype
  let g (i : I) (_ : s) := i
  have rel (a : Plane) (i j : I) :
      L.rel a (f i) (f j) ↔ (OAI.NumberTheory.Transcendence.Tensor.broadcast s I).rel a (g i) (g j) := by
    rw [h]
    constructor
    · exact fun h b hb => h (hb.symm ▸ b.property)
    · exact fun h ha => h ⟨a,ha⟩ rfl
  have emit : draw g 1 = shared s I ℂ := by
    apply read_ext
    intro k
    rw [read_emit]
    exact (Layout.sum_shared_mul k).symm
  calc
    _ = ThermalPrice.ice v (OAI.NumberTheory.Transcendence.Tensor.broadcast s I) (draw g 1) := le_antisymm
          (relabel_draw v g f (fun _ _ _ => (rel ..).mpr))
          (relabel_draw v f g (fun _ _ _ => (rel ..).mp))
    _ = _ := by
      rw [ThermalPrice.ice, emit, v.sh_eq_exp, Real.log_rpow (by norm_num), mul_assoc]
      congr 1
      simp [bits, size]
      exact div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'
