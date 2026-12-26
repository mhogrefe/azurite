/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/Frequency.lean`),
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
public import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade
import Azurite.Theory.Schanuel.PeriodRelations.TensorCost.GaussianWidth
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Move
public import Azurite.Theory.Schanuel.Schanuel.GHZ.TensorCost

set_option linter.all false -- as in the upstream build

section

/-!
# Supplying a single mask

Includes the copy tensors
for curtain and coupons.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

variable {v : Profile} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma charge_copy (hv : v.Tight) {L : Layout Plane Y} (s : Finset Plane) (hs : s.Nonempty)
    (f : X → Y) (h : ∀ p i j, L.rel p (f i) (f j) ↔ (p ∈ s → i = j)) :
    ThermalPrice.ice v L (draw f 1) = width s * size X := by
  rw [charge_copy' _ _ hs f h, hv.overhead]

variable {a b e f R : ℝ}

lemma span (s : Finset ℝ) (ha : a ∈ s) (hb : b ∈ s)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ b) : width (s.image wall) = b - a := by
  have hs : s.Nonempty := ⟨_,ha⟩
  rw [width_wall hs]
  congr 1
  · exact le_antisymm (h _ (s.max'_mem hs)).2 (s.le_max' _ hb)
  · exact le_antisymm (s.min'_le _ ha) (h _ (s.min'_mem hs)).1

variable (X)
open Filter Topology

lemma curtain_income (hv : v.Tight) (side : Side) (hab : a ≤ b) :
    income v side (Tile.curtain X a b) = 0 := by
  let s : Finset ℝ := {a,b}
  have hs : s.Nonempty := by simp [s]
  have W := span (a := a) (b := b) s (by simp [s]) (by simp [s]) (by simp [s,hab])
  let t := Tile.curtain X a b
  have pay : width (s.image wall) / 2 * size X + t.pay = 0 := by rw [W]; exact add_neg_cancel _
  refine tendsto_nhds_unique (tendsto_net hv _ _) ?_
  rw [← pay]
  refine (((side.tends_hub_width hs).mul_const _).add_const _).congr fun h => ?_
  let pick (x : X) := (x,x,x)
  have vec : ThermalPrice.vec t.gen.mat = draw pick 1 := by
    apply read_ext
    intro g
    unfold t
    simp_rw [read_vec, read_curtain, read_emit]
    rfl
  change _ = net v side t _
  rw [net, vec, sub_mul,
    charge_copy hv (insert (side.hub h) (s.image wall)) (by simp) pick]
  intro p i j
  change ((Layout.atom _ _).prod (((PortLayout.atom a X).prod (PortLayout.atom b X)).bank)).rel _ _ _ ↔ _
  rw [PortLayout.prod_bank, PortLayout.atom_bank, PortLayout.atom_bank]
  simp [pick, s, or_imp]

variable {X} (c : Config X)

lemma signed_income (hv : v.Tight) (side : Side) (a b : ℝ) :
    income v side (Tile.signed c a b) = 0 := by
  rw [Tile.signed]
  split
  · exact curtain_income X hv side (by assumption)
  · rename_i h
    rw [income_wing, curtain_income X hv side (le_of_not_ge h)]

/-! **Tapped coupon**: shared four times on [a,b]. -/
variable (X)

@[implicit_reducible] def digitPhase (a b e f : ℝ) : Tile Unit where
  gen :=
    { portLayout := (PortLayout.atom a X).prod ((PortLayout.atom b X).prod
        ((PortLayout.atom e X).prod (PortLayout.atom f X)))
      mat := Matrix.of fun _ => draw (fun x => (x,x,x,x)) 1
      surj := surj_unit (draw_one_ne _) }
  pay := -((b-a) * size X)

lemma read_spool (a b e f : ℝ) (g) :
    read ((digitPhase X a b e f).gen.mat ()) g = ∑ x, g (x,x,x,x) :=
  read_emit _ _

lemma coupon_spool (hv : v.Tight)
    (ha : -R ≤ a) (hb : b ≤ R) (he : a ≤ e ∧ e ≤ b) (hf : a ≤ f ∧ f ≤ b) :
    Coupon v R (digitPhase X a b e f) := by
  have hab := he.1.trans he.2
  constructor
  · let s : Finset ℝ := {a,b,e,f}
    have hs : s.Nonempty := by simp [s]
    have W := span (a := a) (b := b) s (by simp [s]) (by simp [s]) (by simp [s,hab,he,hf])
    let pick (x : X) := ((),x,x,x,x)
    have vec : ThermalPrice.vec (digitPhase X a b e f).gen.mat = draw pick 1 := by
      apply read_ext
      intro g
      rw [read_vec, Fintype.sum_unique]
      exact (read_spool ..).trans (read_emit ..).symm
    intro side
    refine tendsto_nhds_unique (tendsto_net hv _ _) (tendsto_const_nhds.congr fun h => ?_)
    rw [net, vec, charge_copy hv _ (hs.image wall) pick, W, size_unit, mul_zero, sub_zero]
    · exact (add_neg_cancel _).symm
    · intro p i j
      simp [PortLayout.scene, digitPhase, PortLayout.prod_bank, PortLayout.atom_bank, pick, s, or_imp]
  · refine fixed_uniform (fun σ x i => draw_alg _ σ ?_ _)
    simp
  · exact small_prod (small_atom (abs_le.mpr ⟨ha,hab.trans hb⟩)) (small_prod
      (small_atom (abs_le.mpr ⟨ha.trans hab,hb⟩)) (small_prod
      (small_atom (abs_le.mpr ⟨ha.trans he.1,he.2.trans hb⟩))
      (small_atom (abs_le.mpr ⟨ha.trans hf.1,hf.2.trans hb⟩))))

/-! ## Single mask with a spare tap per frequency -/

abbrev Tap (X : Type) := X × X × X
abbrev Port (X : Type) := Tap X × Tap X

def tri {S : Type} (a b e : S) : Layout S (Tap X) :=
  (Layout.atom a X).prod ((Layout.atom b X).prod (Layout.atom e X))

def web {S : Type} (lo hi a b e f : S) : Layout S (Port X) :=
  (tri X lo a e).prod (tri X b hi f)

@[implicit_reducible] def wiring (R a b e f : ℝ) : PortLayout :=
  ((PortLayout.atom (-R) X).prod ((PortLayout.atom a X).prod (PortLayout.atom e X))).prod
    ((PortLayout.atom b X).prod ((PortLayout.atom R X).prod (PortLayout.atom f X)))

def pay (R a b : ℝ) := -((2*R + (a-b)/2) * size X)

variable {X}

def post (i j : X) : Port X := ((i,i,i),(j,j,j))

def face : Matrix X (Port X) ℂ :=
  Matrix.of fun x => draw (Function.uncurry post) (fun p => c.phase x (c.xor p.1 p.2))

lemma face_surj : Surj (face c) := by
  refine phase_sub_surj c (fun i => Function.uncurry post (i,dark c)) ?_
  intro x i
  rw [face, Matrix.of_apply, draw_at]
  · simp
  · rintro ⟨_,_⟩ ⟨_,_⟩
    simp [post]

@[implicit_reducible] def spare (R a b e f : ℝ) : Tile X :=
  ⟨⟨wiring X R a b e f, face c, face_surj c⟩, pay X R a b⟩

omit [Nonempty X] in
lemma read_face (x : X) (g) :
    read (face c x) g = ∑ i, ∑ j, c.phase x (c.xor i j) * g (post i j) := by
  change read (draw _ _) _ = _
  rw [read_draw, Fintype.sum_prod_type]
  rfl

lemma read_spare (R a b e f : ℝ) (x : X) (g) :
    read ((spare c R a b e f).gen.mat x) g =
      ∑ i, ∑ j, c.phase x (c.xor i j) * g (post i j) :=
  read_face ..

/-! ## Printing -/

def snip (z : X × X × X × X) : Tap X := (z.1, z.2.1, z.2.2.1)

lemma spare_pos (hv : v.Tight)
    (hab : a ≤ b) (he : -R ≤ e ∧ e ≤ a) (hf : b ≤ f ∧ f ≤ R) :
    Supply v R (Tile.signed c a b) (spare c R a b e f) := by
  rw [Tile.signed, ite_eq_left hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl (hab.trans (hf.1.trans hf.2)) he he)
    (coupon_spool X hv (he.1.trans (he.2.trans hab)) le_rfl hf hf), ?_⟩
  refine ⟨?_, (fun z => (snip z.2.1, snip z.2.2)), (fun z =>
    c.phase z.1.1 z.2.1.2.1 * c.phase z.1.2 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.curtain, digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨_, ⟨i,j,k,_⟩, l,m,n,_⟩
    exact ⟨⟨i,j,k⟩, l,m,n⟩
  · refine Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := b) ?_)
    · exact fun _ _ h => congrArg₂ c.phase (h.1.1 rfl) (h.2.1.2.1 rfl)
    · exact fun _ _ h => congrArg₂ c.phase (h.1.2 rfl) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain, read_beside, read_spool, read_spare]
    simp_rw [read_spool, Config.phase_xor']
    rfl

def stitch (z i j : X) : ℂ :=
  if z = c.xor i j then Real.sqrt (Fintype.card X) else (0 : ℂ)

lemma sum_stitch (x : X) (g : X → X → X → ℂ) :
    (∑ z, (c.phase x z / Real.sqrt (Fintype.card X)) *
      ∑ i, ∑ j, stitch c z i j * g z i j) =
      ∑ i, ∑ j, c.phase x (c.xor i j) * g (c.xor i j) i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h : (Real.sqrt (Fintype.card X) : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (Fintype.card X) ≠ 0 by positivity)
  simp [stitch, ← mul_assoc, div_mul_cancel₀ _ h]

/-- With extra top tap. -/
lemma spare_top (hv : v.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hf : b ≤ f ∧ f ≤ R) :
    Supply v R (Tile.signed c a b) (spare c R a b a f) := by
  rw [abs_le] at ha hb
  by_cases hab : a ≤ b
  · exact spare_pos c hv hab ⟨ha.1,le_rfl⟩ hf
  rw [Tile.signed, ite_eq_right hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl hb.2 ⟨hb.1,le_rfl⟩ ⟨hb.1,le_rfl⟩)
    (coupon_spool X hv hb.1 le_rfl hf ⟨le_of_not_ge hab,ha.2⟩), ?_⟩
  refine ⟨?_, (fun z =>
    let i := c.xor z.1.2 z.2.2.2.2.2
    ((z.2.1.1,i,i),snip z.2.2)),
    (fun z => stitch c z.1.1 z.2.1.2.1 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.wing, Tile.push, Tile.curtain,
      digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨⟨_,z⟩, ⟨i,_⟩, j,k,l,m⟩
    exact ⟨⟨i, (fun h => congrArg₂ c.xor (z h) (m h)), (fun h => congrArg₂ c.xor (z h) (m h))⟩,
      j,k,l⟩
  · refine Layout.At.pure (s := b) ?_
    intro _ _ h
    exact congr (congrArg₂ (stitch c) (h.1.1 rfl) (h.2.1.2.1 rfl)) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain_wing, read_spare]
    simp_rw [read_beside, read_spool]
    refine (sum_stitch c x (fun z i j =>
      g ((i, c.xor z j, c.xor z j),(j,j,j)))).trans ?_
    simp only [xor_xor', post]

/-- With extra bottom tap. -/
lemma spare_bot (hv : v.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (he : -R ≤ e ∧ e ≤ a) :
    Supply v R (Tile.signed c a b) (spare c R a b e b) := by
  rw [abs_le] at ha hb
  by_cases hab : a ≤ b
  · exact spare_pos c hv hab he ⟨le_rfl,hb.2⟩
  rw [Tile.signed, ite_eq_right hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl ha.2 he ⟨hb.1,le_of_not_ge hab⟩)
    (coupon_spool X hv ha.1 le_rfl ⟨le_rfl,ha.2⟩ ⟨le_rfl,ha.2⟩), ?_⟩
  refine ⟨?_, (fun z =>
    let j := c.xor z.2.1.2.2.2 z.1.1
    (snip z.2.1,(j,z.2.2.2.1,j))),
    (fun z => stitch c z.1.2 z.2.1.2.1 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.wing, Tile.push, Tile.curtain,
      digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨⟨z,_⟩, ⟨i,k,l,m⟩, _,j,_⟩
    exact ⟨⟨i,k,l⟩, (fun h => congrArg₂ c.xor (m h) (z h)), j,
      (fun h => congrArg₂ c.xor (m h) (z h))⟩
  · refine Layout.At.pure (s := a) ?_
    intro _ _ h
    exact congr (congrArg₂ (stitch c) (h.1.2 rfl) (h.2.1.2.1 rfl)) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain_wing, read_spare]
    simp_rw [read_beside, read_spool]
    refine (sum_stitch c x (fun z i j =>
      g ((i,i,i),(c.xor i z, j, c.xor i z)))).trans ?_
    simp only [Config.xor_xor, post]

/-! ## The single patch -/

abbrev solo (R a b : ℝ) : Tile X := spare c R a b a b

lemma solo_supply (hv : v.Tight) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Supply v R (Tile.signed c a b) (solo c R a b) :=
  spare_top c hv ha hb ⟨le_rfl,(abs_le.mp hb).2⟩

lemma solo_uniform (R a b : ℝ) : (solo c R a b).Uniform := by
  refine fixed_uniform (fun σ x i => draw_alg _ σ (fun _ => phase_alg c ..) _)

/-- PortLayout of solo patch, reusable in crossing. -/
@[implicit_reducible] def ground (X : Type) [Fintype X] [Nonempty X] (R a b : ℝ) : PortLayout :=
  wiring X R a b a b

lemma small_ground (ha : |a| ≤ R) (hb : |b| ≤ R) : (ground X R a b).rad ≤ R := by
  have h : |R| ≤ R := (abs_of_nonneg ((abs_nonneg _).trans ha)).le
  have h' : |-R| ≤ R := (abs_neg _).trans_le h
  exact small_prod
    (small_prod (small_atom h') (small_prod (small_atom ha) (small_atom ha)))
    (small_prod (small_atom hb) (small_prod (small_atom h) (small_atom hb)))

/-- Affine layout. -/
def groundLeg (X : Type) (R : ℝ) (a b : Legs) : Layout Legs (Port X) :=
  web X (-R,-R) (R,R) a b a b

lemma ground_map (R : ℝ) (a b : Legs) (t : ℝ) :
    (groundLeg X R a b).map (mix t) = (ground X R (mix t a) (mix t b)).net := by
  simp only [groundLeg, web, tri, Layout.map_prod, Layout.map_atom, mix_diag]
  rfl

def single (R : ℝ) (a b : Legs) : Patch X where
  port := Port X
  net := groundLeg X R a b
  mat := face c
  surj := face_surj c
  pay := (pay X R a.1 b.1, pay X R a.2 b.2)

lemma single_tile (R : ℝ) (a b : Legs) (t : ℝ) :
    (single c R a b).tile t = solo c R (mix t a) (mix t b) := by
  simp only [single, Patch.tile]
  rw [ground_map,
    show mix t (pay X R a.1 b.1, pay X R a.2 b.2) =
      pay X R (mix t a) (mix t b) from by simp only [mix, pay]; ring]
  rfl

lemma solo_small (ha : |a| ≤ R) (hb : |b| ≤ R) : (solo c R a b).rad ≤ R := by
  have eq : (solo c R a b).gen.portLayout = ground X R a b := rfl
  rw [Tile.rad, eq]
  exact small_ground ha hb

lemma solo_income_le (hv : v.Tight) (side : Side) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) ≤ 0 :=
  ((solo_supply c hv ha hb).income_le hv side).trans_eq (signed_income c hv side a b)

lemma solo_income_of_center (hv : v.Tight) (hc : Score.Conic v) (side : Side)
    (center : 0 ≤ income v side (solo c R 0 0)) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) = 0 := by
  have mid := income_mid hv hc side (single c R (a,-a) (b,-b))
  rw [single_tile, single_tile, single_tile, mix_fst, mix_fst, mix_snd, mix_snd,
    mix_mid, mix_mid] at mid
  simp only [add_neg_cancel, zero_div] at mid
  have mirror := solo_income_le c hv side ((abs_neg a).trans_le ha) ((abs_neg b).trans_le hb)
  refine le_antisymm (solo_income_le c hv side ha hb) ?_
  linarith only [mid, mirror, center]
end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost
end
end

end

section

/-!
# Four poles price a mask

This provides the lower bound
in single-mask pricing.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

namespace Pole

abbrev Pair (X : Type) := X × X
abbrev Row (X : Type) := Pair X × Pair X
abbrev Table (X : Type) := Row X × Row X

variable (c : Config X)

/-- At each corner one frequency plus the common additive checksum. -/
def sendTo (p : X × X) : Table X :=
  let k := c.xor p.1 p.2
  (((p.1,k),(p.1,k)), ((p.2,k),(p.2,k)))

def table [Fintype X] : Table X → ℂ := draw (sendTo c) 1

variable (X) {S : Type}

def corner (a b : S) : Layout S (Pair X) :=
  (Layout.atom a X).prod (Layout.atom b X)

def line (a b m n : S) : Layout S (Row X) :=
  (corner X a b).prod (corner X m n)

def ends (p : Plane) (r : ℝ) : Layout Plane (Row X) :=
  line X (wall r) (wall r) (p + wall r) (p + wall r)

def target (p : Plane) (r : ℝ) : Layout Plane (Table X) :=
  (ends X p (-r)).prod (ends X p r)

def input (p : Plane) (R : ℝ) : Layout Plane (Table X) :=
  (line X (wall (-R)) (wall 0) (wall (-R)) p).prod
    (line X (wall R) (wall 0) (wall R) p)

def step (p : Plane) (d r : ℝ) : Layout Plane (Row X) :=
  line X (wall d) (wall r) (p + wall d) (wall r)

def base (p : Plane) (d r : ℝ) : Layout Plane (Table X) :=
  (step X p (-d) (-r)).prod (step X p d r)

def both (p : Plane) (R d r : ℝ) : Layout (Plane × Plane) (Row X) :=
  line X (wall R, wall d) (wall 0, wall r) (wall R, p + wall d) (p, wall r)

lemma add_wall (a b : ℝ) : wall a + wall b = wall (a+b) := by
  ext i
  fin_cases i <;> simp

lemma both_sum (p : Plane) (R d r : ℝ) (h : R+d=r) :
    (both X p R d r).map (fun z => z.1 + z.2) = ends X p r := by
  simp [both, line, corner, ends, add_left_comm (wall R) p, add_wall, h]

variable {X} [Fintype X] [Nonempty X] {v : Profile}

lemma price_mix (hc : Score.Conic v) (p : Plane) (R d : ℝ) :
    ThermalPrice.ice v (target X p (R+d)) (table c) ≤
      ThermalPrice.ice v (input X p R) (table c) + ThermalPrice.ice v (base X p d (R+d)) (table c) := by
  have h := charge_mix hc
    ((both X p (-R) (-d) (-(R+d))).prod (both X p R d (R+d)))
    (table c) Prod.fst Prod.snd zero_le_one zero_le_one
  simp only [one_smul, one_mul, Layout.map_prod] at h
  rw [both_sum _ _ _ _ _ (by ring), both_sum _ _ _ _ _ rfl] at h
  simp only [both, line, corner, Layout.map_prod, Layout.map_atom] at h
  exact h

lemma table_ne : table c ≠ 0 := draw_one_ne _

/-! ## Target corners -/

omit [Fintype X] [Nonempty X] in
lemma decode₁ (q q' : X × X) :
    (q.1 = q'.1 ∧ c.xor q.1 q.2 = c.xor q'.1 q'.2) ↔ q = q' := by
  refine ⟨fun z => Prod.ext z.1 ?_, by rintro rfl; exact ⟨rfl,rfl⟩⟩
  rw [← c.xor_xor q.1 q.2, z.2, z.1, c.xor_xor]

omit [Fintype X] [Nonempty X] in
lemma decode₂ (q q' : X × X) :
    (q.2 = q'.2 ∧ c.xor q.1 q.2 = c.xor q'.1 q'.2) ↔ q = q' := by
  rw [c.xor_comm, c.xor_comm q'.1]
  simpa using decode₁ c q.swap q'.swap

open scoped Pointwise in
lemma target_charge (hv : v.Tight) (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ThermalPrice.ice v (target X p r) (table c) = (dist (0 : Plane) p + 2*r) * (2 * size X) := by
  let x : Finset Plane := {0,p}
  let y : Finset Plane := {wall (-r),wall r}
  have hx : x.Nonempty := by simp [x]
  have hy : y.Nonempty := by simp [y]
  rw [table, charge_copy hv _ (hx.add hy) (sendTo c), TensorCost.width_add hx hy]
  · unfold x y
    rw [Cap.width_pair, Cap.width_pair, dist_wall, abs_of_nonpos (by linarith),
      size_prod]
    ring
  · intro z q q'
    simp only [target, ends, line, corner, Layout.rel_prod, Layout.rel_atom, sendTo,
      ← imp_and, decode₁, decode₂]
    simp [Finset.mem_add, x, y]
    simp only [or_imp, eq_comm (b := z)]
    exact and_and_and_comm

/-! ## Input (from the center tile) -/

/-- Center mask in checksum basis, as a matrix. -/
def basis : Matrix X (Port X) ℂ :=
  Matrix.of fun x => draw (Function.uncurry post)
    (fun q => if x = c.xor q.1 q.2 then 1 else 0)

omit [Nonempty X] in
lemma read_basis (x : X) (g) :
    read (basis c x) g =
      ∑ i, ∑ j, if x = c.xor i j then g (post i j) else 0 := by
  change read (draw _ _) _ = _
  rw [read_draw]
  simp [Fintype.sum_prod_type]

omit [Nonempty X] in
lemma face_eq : face c = phaseMat c * basis c := by
  ext x p
  simp only [face, Matrix.mul_apply, phaseMat, basis, Matrix.of_apply, draw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases e : Function.uncurry post q = p <;> simp [e]

def dispatch (q : X × Port X) : Table X :=
  let i := q.2.1
  let j := q.2.2
  let k := c.xor i.2.1 j.1
  (((i.1,k),(i.1,q.1)), ((j.2.1,k),(j.2.1,q.1)))

lemma input_charge (v : Profile) (p : Plane) (R : ℝ) :
    ThermalPrice.ice v (input X p R) (table c) ≤
      ThermalPrice.ice v ((ground X R 0 0).scene p X) (ThermalPrice.vec (face c)) := by
  have e : ThermalPrice.ice v ((ground X R 0 0).scene p X) (ThermalPrice.vec (face c)) =
      ThermalPrice.ice v ((ground X R 0 0).scene p X) (ThermalPrice.vec (basis c)) := by
    rw [face_eq, ThermalPrice.ice, ThermalPrice.ice, ← Score.rate_plain, ← Score.rate_plain]
    exact congrArg Real.log (Score.rate_rows_unit v p (.zero _)
      (Matrix.mulVec_surjective_iff_isUnit.mp (phase_surj c)) (basis c))
  rw [e]
  refine charge_le v (send (dispatch c) ?_ ?_) (table_ne c)
  · simp only [PortLayout.scene, ground, wiring, PortLayout.prod_bank, PortLayout.atom_bank]
    rintro _ _ _ ⟨k,⟨i,i',_⟩,j',j,_⟩
    exact ⟨⟨⟨i,fun h => congrArg₂ c.xor (i' h) (j' h)⟩,i,k⟩,
      ⟨j,fun h => congrArg₂ c.xor (i' h) (j' h)⟩,j,k⟩
  · intro g
    change read (ThermalPrice.vec (basis c)) (fun q => g (dispatch c q)) = _
    simp only [read_vec, read_basis, table, read_emit, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp
    rfl

/-! ## Base: triangles and wires -/

variable (X)

def trio : Tap X → ℂ := draw (fun x => (x,x,x)) 1

def duo : Pair X → ℂ := draw (fun x => (x,x)) 1

lemma trio_charge (hv : v.Tight) (a b e : Plane) :
    ThermalPrice.ice v (tri X a b e) (trio X) = perim3 a b e * size X := by
  rw [trio, ← Cap.width_triangle]
  refine charge_copy hv _ (by simp) _ ?_
  simp [tri, or_imp]

lemma duo_charge (hv : v.Tight) (a b : Plane) :
    ThermalPrice.ice v (corner X a b) (duo X) = dist a b * size X := by
  rw [duo, ← Cap.width_pair]
  refine charge_copy hv _ (by simp) _ ?_
  simp [corner, or_imp]

abbrev Loom (X : Type) := (Tap X × Tap X) × (Pair X × Pair X)

def fabric : Loom X → ℂ :=
  tmul (tmul (trio X) (trio X)) (tmul (duo X) (duo X))

def loom (p : Plane) (d r : ℝ) : Layout Plane (Loom X) :=
  ((tri X (wall (-d)) (p + wall (-d)) (wall d)).prod
    (tri X (wall d) (p + wall d) (wall (-d)))).prod
    ((corner X (wall (-d)) (wall (-r))).prod (corner X (wall d) (wall r)))

variable {X}

def spoolRow (i : Tap X) (k : Pair X) : Row X := ((i.1,k.2),(i.2.1,k.2))

def tie (i j k : X) : ℂ := if k = c.xor i j then 1 else 0

omit [Fintype X] [Nonempty X] in
lemma tie_congr {i j k i' j' k' : X} (hi : i = i') (hj : j = j') (hk : k = k') :
    tie c i j k = tie c i' j' k' := by rw [hi,hj,hk]

omit [Nonempty X] in
lemma base_supply (p : Plane) (d r : ℝ) :
    (loom X p d r).Res (fabric X) (base X p d r) (table c) := by
  refine route _ _
    (fun z => (spoolRow z.1.1 z.2.1, spoolRow z.1.2 z.2.2))
    (fun z => tie c z.1.1.1 z.1.2.2.2 z.2.1.1 * tie c z.1.1.2.2 z.1.2.1 z.2.2.1)
    ?_ ?_ ?_
  · rintro _ _ _ ⟨⟨⟨i,i',_⟩,j,j',_⟩,⟨_,k⟩,_,l⟩
    exact ⟨⟨⟨i,k⟩,i',k⟩, ⟨j,l⟩,j',l⟩
  · refine Layout.Pure.mul (Layout.At.pure (s := wall (-d)) ?_)
      (Layout.At.pure (s := wall d) ?_)
    · exact fun _ _ h => tie_congr c (h.1.1.1 rfl) (h.1.2.2.2 rfl) (h.2.1.1 rfl)
    · exact fun _ _ h => tie_congr c (h.1.1.2.2 rfl) (h.1.2.1 rfl) (h.2.2.1 rfl)
  · intro g
    simp [fabric, read_pair, table, trio, duo, read_emit, tie, Fintype.sum_prod_type]
    rfl

private lemma self_ne {Z : Type} {t : Z → ℂ} (h : t ≠ 0) : tmul t t ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨(z,z), mul_ne_zero hz hz⟩

private lemma far (p : Plane) (d e : ℝ) :
    dist (p + wall d) (wall e) = dist p (wall (e-d)) := by
  rw [← dist_add_right p (wall (e-d)) (wall d), add_wall, sub_add_cancel]

variable {R d h : ℝ}

lemma base_charge (hv : v.Tight) (side : Side) (hh : 0 ≤ h) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    ThermalPrice.ice v (base X (side.hub h) d (R+d)) (table c) ≤
      (h + 2*d + Real.sqrt ((2*d)^2 + h^2) + 2*R) * size X := by
  have h₁ : trio X ≠ 0 := draw_one_ne _
  have h₂ : duo X ≠ 0 := draw_one_ne _
  refine (charge_le v (base_supply c _ _ _) (table_ne c)).trans_eq ?_
  rw [loom, fabric, charge_mul _ _ _ (self_ne h₁) (self_ne h₂),
    charge_mul _ _ _ h₁ h₁, charge_mul _ _ _ h₂ h₂]
  have edge (y : ℝ) : dist (wall y) (side.hub h + wall y) = h := by
    rw [dist_comm, far, side.dist_hub_wall, sub_self]
    simp [Real.sqrt_sq hh]
  simp only [trio_charge X hv, duo_charge X hv, perim3, edge]
  simp only [far, side.dist_hub_wall, dist_wall]
  rw [show d - -d = 2*d by ring, show -d - d = -(2*d) by ring,
    show -d - -(R+d) = R by ring, show d - (R+d) = -R by ring,
    abs_neg, abs_neg, abs_of_nonneg hR, abs_of_nonneg (by positivity), neg_sq, add_comm (h^2)]
  ring

lemma center_net_approx (hv : v.Tight) (hc : Score.Conic v)
    (side : Side) (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : 0 ≤ d) :
    -(Real.sqrt ((2*d)^2 + h^2) - 2*d) * size X ≤ net v side (solo c R 0 0) h := by
  have m := (price_mix c hc (side.hub h) R d).trans
    (add_le_add (input_charge c v _ _) (base_charge c hv side hh hd hR))
  rw [target_charge c hv _ (by positivity), ← side.hub_zero,
    side.dist_hub, zero_sub, abs_neg, abs_of_nonneg hh] at m
  change _ ≤ ThermalPrice.ice v ((ground X R 0 0).scene (side.hub h) X) (ThermalPrice.vec (face c)) -
      h * size X + pay X R 0 0
  unfold pay
  linear_combination m

open Filter

lemma center_net (hv : v.Tight) (hc : Score.Conic v)
    (side : Side) (hh : 0 ≤ h) (hR : 0 ≤ R) : 0 ≤ net v side (solo c R 0 0) h := by
  have e : Tendsto (fun d : ℝ => 2*d) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have m := ((Side.tends_sq h).comp e).neg.mul_const (size X)
  simpa using le_of_tendsto m
    ((eventually_ge_atTop _).mono (fun _ hd => center_net_approx c hv hc side hh hR hd))

lemma center (hv : v.Tight) (hc : Score.Conic v) (side : Side) (hR : 0 ≤ R) :
    0 ≤ income v side (solo c R 0 0) :=
  ge_of_tendsto (tendsto_net hv _ _)
    ((eventually_ge_atTop _).mono (fun _ hh => center_net c hv hc side hh hR))

end Pole

variable [Fintype X] [Nonempty X] {v : Profile} {R a b : ℝ}

lemma solo_income (c : Config X) (hv : v.Tight) (hc : Score.Conic v) (side : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) = 0 :=
  solo_income_of_center c hv hc side (Pole.center c hv hc side ((abs_nonneg _).trans ha)) ha hb

lemma solo_covers (c : Config X) (hv : v.Tight) (hc : Score.Conic v)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Tile.Covers v R (solo c R a b) (Tile.signed c a b) :=
  (solo_supply c hv ha hb).covers hv (fun side => solo_income c hv hc side ha hb)
    (solo_uniform c R a b) (solo_small c ha hb)
end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost
end
end

end

/-!
# GHZ painting

Conclusion `GHZ.paint` providing the single and crossing patches at
exact cost for cold template geometry.

Here we assemble the crossing patch by triangular changes of frequency
on the two sides, using spare taps in the mask supplies. Writes of the
same patch from both sides are local; at the interface we recover a
pair of ordinary masks, giving exact price; then interpolate.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

variable (c : Config X)

/-- Ordered as $(i,k,j,l)$ in the west input chart. -/
abbrev Freq (X : Type) := X × X × X × X

def stamp (z : Freq X) : Port X × Port X :=
  (post z.1 z.2.1, post z.2.2.1 (c.xor z.2.1 z.2.2.2))

def wave (p : X × X) (z : Freq X) :=
  c.phase p.1 (c.xor z.1 z.2.1) * c.phase p.2 (c.xor z.2.2.1 z.2.2.2)

lemma stamp_injective : Function.Injective (stamp c) := by
  let undo (t : Port X × Port X) :=
    (t.1.1.1, t.1.2.1, t.2.1.1, c.xor t.1.2.1 t.2.2.1)
  have h : Function.LeftInverse undo (stamp c) :=
    fun z => by simp [stamp, post, undo]
  exact h.injective

variable [Fintype X] [Nonempty X]

def image : Matrix (X × X) (Port X × Port X) ℂ :=
  Matrix.of fun p => draw (stamp c) (wave c p)

lemma image_surj : Surj (image c) := by
  refine phase_sub_surj (c.prod c) (fun p => stamp c (p.1,dark c,p.2,dark c)) ?_
  intro x p
  rw [image, Matrix.of_apply, draw_at (stamp_injective c)]
  simp [wave]

@[implicit_reducible] def cross (R a b u v : ℝ) : Tile (X × X) :=
  ⟨⟨(ground X R a u).prod (ground X R b v), image c, image_surj c⟩,
    pay X R a u + pay X R b v⟩

lemma read_cross (R a b u v : ℝ) (p : X × X) (g) :
    read ((cross c R a b u v).gen.mat p) g = ∑ z, wave c p z * g (stamp c z) :=
  read_draw ..

lemma cross_uniform (R a b u v : ℝ) : (cross c R a b u v).Uniform := by
  refine fixed_uniform (fun σ x i => draw_alg _ σ ?_ _)
  intro z
  rw [wave, map_mul, phase_alg, phase_alg]

variable {R a b u v : ℝ}

lemma cross_small (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    (cross c R a b u v).rad ≤ R :=
  small_prod (small_ground ha hu) (small_ground hb hv)

def plainPair (z : Freq X) := (post z.1 z.2.1, post z.2.2.1 z.2.2.2)

lemma read_pair_spare (R a b u v e f e' f' : ℝ) (p : X × X) (g) :
    read (((spare c R a u e f).prod (spare c R b v e' f')).gen.mat p) g =
      ∑ z, wave c p z * g (plainPair z) := by
  simp only [read_prod, read_spare, Finset.mul_sum, ← mul_assoc,
    Fintype.sum_prod_type, wave, plainPair]

/-- Spare tap in first top row reaches second top endpoint. -/
def westMap (z : Port X × Port X) : Port X × Port X :=
  let k := z.1.2
  let l := z.2.2
  let t := c.xor k.2.2 l.1
  ((z.1.1,k.1,k.2.1,k.1), z.2.1,t,c.xor k.2.1 l.2.1,t)

lemma west_local (R a b u v : ℝ) :
    ((wiring X R a u a v).prod (ground X R b v)).net.Local
      ((ground X R a u).prod (ground X R b v)).net (westMap c) := by
  rintro _ _ _ ⟨⟨i,k,k',k''⟩,j,l,l',_⟩
  exact ⟨⟨i,k,k',k⟩,j, (fun h => congrArg₂ c.xor (k'' h) (l h)),
    (fun h => congrArg₂ c.xor (k' h) (l' h)),
    (fun h => congrArg₂ c.xor (k'' h) (l h))⟩

lemma print_west (R a b u v : ℝ) :
    Prints ((spare c R a u a v).prod (solo c R b v)) (cross c R a b u v) := by
  refine Prints.of _ rfl (west_local c R a b u v) ?_
  intro p g
  rw [read_cross, read_pair_spare]
  rfl

lemma print_tie (R a b u : ℝ) :
    Prints (cross c R a b u u) ((solo c R a u).prod (solo c R b u)) := by
  refine Prints.of _ rfl (west_local c R a b u u) ?_
  intro p g
  rw [read_cross, read_pair_spare]
  have e (z : Freq X) : westMap c (stamp c z) = plainPair z := by
    simp [stamp, plainPair, post, westMap]
  simp only [e]

/-! **The other direction.** Input frequencies $(i,l,j,k)$ with
respect to hubs $(x,x+y)$ and top temperatures $(v,u)$.
Output at bottom $(i+j,j)$, at top $(k+l,l)$. -/

def eastMap (z : Port X × Port X) : Port X × Port X :=
  let i := z.1.1
  let l := z.1.2
  let j := z.2.1
  let k := z.2.2
  let a := c.xor i.2.1 j.2.2
  let u := c.xor k.1 l.2.2
  (((c.xor i.1 j.1,a,a), (u,c.xor k.2.1 l.2.1,u)),
   ((j.1,j.2.1,j.2.1),(l.1,l.2.1,l.1)))

def turn (z : Freq X) : Freq X :=
  (c.xor z.1 z.2.2.1, c.xor z.2.2.2 z.2.1, z.2.2)

omit [Fintype X] [Nonempty X] in
lemma turn_involutive : Function.Involutive (turn c) :=
  fun z => by simp [turn]

omit [Fintype X] [Nonempty X] in
lemma east_stamp (z : Freq X) : eastMap c (plainPair z) = stamp c (turn c z) := by
  have cancel (k l : X) : c.xor (c.xor k l) k = l := by rw [c.xor_comm, c.xor_xor]
  simp [stamp, turn, eastMap, plainPair, post, cancel]

omit [Fintype X] [Nonempty X] in
lemma turn_wave (z : Freq X) (p : X × X) : wave c (c.shear p) z = wave c p (turn c z) := by
  obtain ⟨_,_⟩ := p
  simp [wave, turn]
  ring

lemma print_east (R a b u v : ℝ) :
    Prints (((spare c R a v a u).prod (spare c R b u a u)).rows c.shear)
      (cross c R a b u v) := by
  refine Prints.of (eastMap c) ?_ ?_ ?_
  · change pay X R a v + pay X R b u = pay X R a u + pay X R b v
    unfold pay; ring
  · rintro _ _ _ ⟨⟨⟨i,i',_⟩,l,l',l''⟩,⟨j,j',j''⟩,k,k',_⟩
    have a := fun h => congrArg₂ c.xor (i' h) (j'' h)
    have u := fun h => congrArg₂ c.xor (k h) (l'' h)
    exact ⟨⟨⟨(fun h => congrArg₂ c.xor (i h) (j h)),a,a⟩,
      u,(fun h => congrArg₂ c.xor (k' h) (l' h)),u⟩,⟨j,j',j'⟩,l,l',l⟩
  · intro p g
    rw [read_rows, read_pair_spare, read_cross]
    refine Fintype.sum_equiv (turn_involutive c).toPerm _ _ fun z => ?_
    exact congrArg₂ _ (turn_wave c z p) (congrArg g (east_stamp c z))

variable {w : Profile}

lemma cross_west (hw : w.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (huv : u ≤ v) :
    Supply w R (Tile.west c a b u v) (cross c R a b u v) :=
  (Supply.prod hw (spare_top c hw ha hu ⟨huv,(abs_le.mp hv).2⟩) (solo_supply c hw hb hv)).more
    (print_west ..)

lemma cross_east (hw : w.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (hab : a ≤ b) (huv : v ≤ u) :
    Supply w R (Tile.east c a b u v) (cross c R a b u v) :=
  ((Supply.prod hw (spare_top c hw ha hv ⟨huv,(abs_le.mp hu).2⟩)
    (spare_bot c hw hb hu ⟨(abs_le.mp ha).1,hab⟩)).rows c.shear).more (print_east ..)

lemma cross_income_le (hw : w.Tight) (s : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    income w s (cross c R a b u v) ≤ 0 := by
  rcases le_total u v with h|h
  · simpa [Tile.west, income_prod hw, signed_income c hw] using
      (cross_west c hw ha hb hu hv h).income_le hw s
  · simpa [Tile.east, income_rows hw, income_prod hw, signed_income c hw] using
      (cross_east c hw ha hb hu hv hab h).income_le hw s

def crossing (R : ℝ) (a b u v : Legs) : Patch (X × X) where
  port := Port X × Port X
  net := (groundLeg X R a u).prod (groundLeg X R b v)
  mat := image c
  surj := image_surj c
  pay := (pay X R a.1 u.1 + pay X R b.1 v.1, pay X R a.2 u.2 + pay X R b.2 v.2)

lemma crossing_tile (R : ℝ) (a b u v : Legs) (t : ℝ) :
    (crossing c R a b u v).tile t =
      cross c R (mix t a) (mix t b) (mix t u) (mix t v) := by
  simp only [Patch.tile, crossing]
  rw [Layout.map_prod, ground_map, ground_map,
    show mix t (pay X R a.1 u.1 + pay X R b.1 v.1, pay X R a.2 u.2 + pay X R b.2 v.2) =
      pay X R (mix t a) (mix t u) + pay X R (mix t b) (mix t v)
      from by simp only [pay, mix]; ring]
  rfl

lemma cross_income (hw : w.Tight) (hc : Score.Conic w) (s : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    income w s (cross c R a b u v) = 0 := by
  refine le_antisymm (cross_income_le c hw s ha hb hu hv hab) ?_
  have mirror := cross_income_le c hw s ha hb hv hu hab
  have mid := income_mid hw hc s (crossing c R (a,a) (b,b) (u,v) (v,u))
  have eq : mix (1/2) (v,u) = mix (1/2) (u,v) := by rw [mix_mid, mix_mid]; simp [add_comm]
  simp only [crossing_tile, mix_fst, mix_snd, mix_diag, eq] at mid
  have bound : |mix (1/2) (u,v)| ≤ R := mix_bound ⟨by norm_num, by norm_num⟩ ⟨hu,hv⟩
  have tie := (print_tie c R a b (mix (1/2) (u,v))).income_le hw s
  rw [income_prod hw, solo_income c hw hc s ha bound, solo_income c hw hc s hb bound,
    add_zero] at tie
  linarith only [mirror,mid,tie]

lemma cross_covers (hw : w.Tight) (hc : Score.Conic w)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    (u ≤ v → Tile.Covers w R (cross c R a b u v) (Tile.west c a b u v)) ∧
      (v ≤ u → Tile.Covers w R (cross c R a b u v) (Tile.east c a b u v)) := by
  have cover {t} (h : Supply w R t (cross c R a b u v)) :=
    h.covers hw (fun s => cross_income c hw hc s ha hb hu hv hab)
      (cross_uniform c R a b u v) (cross_small c ha hb hu hv)
  exact ⟨fun h => cover (cross_west c hw ha hb hu hv h),
    fun h => cover (cross_east c hw ha hb hu hv hab h)⟩

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ
open Tensor.Flat PhaseCost

/-- Affine patch interface, including the two-chart crossing. -/
theorem paint {v : Profile} (hv : v.Tight) (hc : Score.Conic v) : RotationTree v := by
  constructor
  · intro X _ _ c R a b ha hb
    refine ⟨single c R a b, fun s hs => ?_⟩
    rw [single_tile]
    exact solo_covers c hv hc (mix_bound hs ha) (mix_bound hs hb)
  · intro X _ _ c R a b x y ha hb hx hy hab
    refine ⟨crossing c R a b x y, fun s hs => ?_⟩
    rw [crossing_tile]
    exact cross_covers c hv hc (mix_bound hs ha) (mix_bound hs hb)
      (mix_bound hs hx) (mix_bound hs hy) (mix_le hs hab)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
