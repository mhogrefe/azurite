/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/Selection.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GHZ.Models
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellAction
import Azurite.Theory.Schanuel.Schanuel.Presentation.LiteralProduct
import Azurite.Theory.Schanuel.Schanuel.Presentation.LatticeMaps
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Metric
public import Azurite.Theory.Schanuel.Schanuel.GHZ.System
public import Azurite.Theory.Schanuel.Schanuel.GHZ.GaugeExistence
import Azurite.Theory.Schanuel.Schanuel.GHZ.Series

set_option linter.all false -- as in the upstream build

section

/-!
# Unitary control at GHZ endpoints

On the product of
* a positively oriented GHZ (label X),
* a wire at **either** endpoint of its temperature interval (label Y),

we can run, preserving the value in the lattice, any unitary on X,Y
controlled by X. Run the matrix locally at the corresponding port.
The other port's X label is consistent by the control condition.

This module also records unitary invariance at any wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Matrix Circuit
open scoped Kronecker Matrix.Norms.L2Operator

/-- Run visibly on a row probe. Group all the data slots into a
working port equal to the row plus some redundant data; matrix only
mixes rows with the same redundancy. -/
private lemma control_matrix {A B P : Type} [Fintype A] [Fintype P] [DecidableEq B]
    (f : A → P) (tag : A → B) (slots : P → A × B)
    (inj : Function.Injective slots) (ok : ∀ i, slots (f i) = (i, tag i))
    (G : Matrix A A ℂ) (hz : ∀ i j, tag i ≠ tag j → G i j = 0) :
    probe f * (G ⊗ₖ (1 : Matrix B B ℂ)).submatrix slots slots = G * probe f := by
  classical
  rw [probe_mul]
  ext i p
  rw [submatrix_apply, submatrix_apply, id_eq, ok]
  obtain ⟨j, t, e⟩ : ∃ j t, slots p = (j, t) := ⟨_, _, rfl⟩
  rw [e, kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [probe_apply, ← inj.eq_iff, ok, e]
    by_cases h : tag i = tag j
    · simp [h]
    · simp [hz i j h]
  · intro k _ hk
    rw [probe_apply, ← inj.eq_iff, ok, e]
    simp [hk]
  · simp

private lemma cost_submatrix (t : ℝ) {m n : PortLayout} (slots : m.port → n.port)
    (inj : Function.Injective slots) (hl : m.net.Local n.net slots)
    {K : Matrix n.port n.port ℂ} (h : Cost t n n K 0) :
    Cost t m m (K.submatrix slots slots) 0 := by
  have hp := Cost.probe t inj hl
  simpa only [mul_probe, probe_mul, submatrix_submatrix, Function.id_comp, Function.comp_id,
    add_zero] using (hp.mul h).mul hp.transpose

private def Free {A : Type} [Fintype A] (t : ℝ) (g : Gen A) (G : Matrix A A ℂ) :=
  ∃ K, Cost t g.portLayout g.portLayout K 0 ∧ g.pp.Action g.pp G K

private lemma control_free {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (t : ℝ) (g : Gen A) (c : ℂ)
    (f : A → g.portLayout.port) (hg : g.mat = c • probe f)
    (b : ℝ) (n : PortLayout) (tag : A → n.port) (slots : g.portLayout.port → A × n.port)
    (inj : Function.Injective slots) (ok : ∀ i, slots (f i) = (i, tag i))
    (hl : g.portLayout.net.Local ((PortLayout.atom b A).prod n).net slots)
    (G : Matrix A A ℂ) (hz : ∀ i j, tag i ≠ tag j → G i j = 0)
    (hu : ‖G‖ ≤ 1) : Free t g G := by
  classical
  have h := (Cost.atom t b hu).kron (Cost.one t n)
  rw [add_zero] at h
  refine ⟨_, cost_submatrix t _ inj hl h, ?_⟩
  intro v x hx
  rw [PP.sol_pp] at hx ⊢
  rw [← hx, mulVec_mulVec, mulVec_mulVec, hg, smul_mul, Matrix.mul_smul,
    control_matrix f tag slots inj ok G hz]

private lemma unitary_bound {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    {G : Matrix A A ℂ} (h : Gᴴ * G = 1) : ‖G‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary (U := G) ⟨h, mul_eq_one_comm.mp h⟩).le

section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

private lemma curtain_probe (a b d t : ℝ) :
    let p := (Tile.curtain X a d).prod (Tile.wire Y b)
    (p.player t).mat =
      p.factor t • probe (fun (x, y) => ((x,x),y)) := by
  classical
  intro p
  suffices p.gen.mat = probe (fun (x, y) => ((x,x),y)) from congrArg (p.factor t • ·) this
  ext ⟨x, y⟩ ⟨z, v⟩
  change (Tile.curtain X a d).gen.mat x z * (Gen.wire b Y).mat y v = _
  rw [Tile.curtain_mat, Gen.wire_mat, Matrix.one_apply, probe_apply]
  rw [Prod.mk.injEq]
  by_cases hx : z = (x,x)
  · rw [ite_eq_left hx, and_iff_right hx.symm, one_mul]
  · rw [ite_eq_right hx, zero_mul, ite_eq_right (fun h => hx h.1.symm)]

private lemma endpoint_free [DecidableEq (X × Y)] (t : ℝ) (c : Config X)
    {a b d : ℝ} (had : a ≤ d) (h : b = a ∨ b = d)
    {G : Matrix (X × Y) (X × Y) ℂ} (hu : Gᴴ * G = 1)
    (hz : ∀ i j : X × Y, i.1 ≠ j.1 → G i j = 0) :
    Free t (((Tile.signed c a d).prod (Tile.wire Y b)).player t) G := by
  rw [Tile.signed, ite_eq_left had]
  rcases h with rfl | rfl
  · refine control_free t _ _ _ (curtain_probe ..) b (.atom d X) Prod.fst
      (fun ((x,z),y) => ((x,y),z)) ?_ (fun _ => rfl) ?_ G hz (unitary_bound hu)
    · exact Function.LeftInverse.injective (g := fun ((x,y),z) => ((x,z),y)) fun _ => rfl
    · exact fun _ _ _ h => ⟨fun e => Prod.ext (h.1.1 e) (h.2 e), h.1.2⟩
  · refine control_free t _ _ _ (curtain_probe ..) b (.atom a X) Prod.fst
      (fun ((x,z),y) => ((z,y),x)) ?_ (fun _ => rfl) ?_ G hz (unitary_bound hu)
    · exact Function.LeftInverse.injective (g := fun ((z,y),x) => ((x,z),y)) fun _ => rfl
    · exact fun _ _ _ h => ⟨fun e => Prod.ext (h.1.2 e) (h.2 e), h.1.1⟩

end

variable [Sound] {ι : Type}

private lemma fixed {W : Env ι} {X : ThermalReg W.thermalScale}
    {p : Rep W X.bulk X.toFrame} {g : X ⇝ X}
    (hu : ∀ i, (g.mat i)ᴴ * g.mat i = 1) (h : p.Lit p g.mat) :
    g.act (W := W) p.lat = p.lat := by
  rw [MatrixIso.act, Lat.rescale_self]
  refine ShiftedLattice.eq_of_le_of_vol (Lat.push_le.mpr h.lat_arrow) ?_
  exact (Lat.vol_push_unitary _ _ _ _ (fun i => mul_eq_one_comm.mp (hu i)) hu).ge

theorem fixed_wire {W : Env ι} {X : ThermalReg W.thermalScale} {g : X ⇝ X}
    (hu : ∀ i, (g.mat i)ᴴ * g.mat i = 1)
    {z : ι → ℝ} (hz : W.Mild (fun i => |z i| / W.eps i)) :
    g.act (Rep.wire W X z hz).lat = (Rep.wire W X z hz).lat := by
  apply fixed hu
  exact Rep.wire_contraction X X (M := g.mat) hz (by exact Pace.fits_of_eq rfl)
    (.of_forall fun i => unitary_bound (A := X i) (G := g.mat i) (hu i))

theorem fixed_endpoint {s : Season ι} {m : Model s} {X Y : ThermalReg s.thermalScale}
    {g : m.post (X ◇ Y) ⇝ m.post (X ◇ Y)}
    (hu : ∀ j, (g.mat j)ᴴ * g.mat j = 1)
    (hz : ∀ j (p q : X (m.ix j) × Y (m.ix j)), p.1 ≠ q.1 → g.mat j p q = 0)
    (c : ∀ i, Config (X i)) {a b d : ℝ} (had : a ≤ d) (h : b = a ∨ b = d) :
    let x := ((Series.signed c a d).prod (Series.wire Y b)).lat m
    g.act x = x := by
  apply fixed hu
  apply Rep.lit_of_cost_zero
  intro j
  exact endpoint_free (m.W.t j) (c (m.ix j))
    (mul_le_mul_of_nonneg_right had (s.eps_pos (m.ix j)).le)
    (h.imp (congrArg (· * s.eps (m.ix j))) (congrArg (· * s.eps (m.ix j))))
    (hu j) (hz j)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
end
end

end

section

/-!
# Reading the GHZ system off a ridge

In a model over any season, the GHZ points of a ridge as balanced cells.
Triangle interpolation-upgrade of endpoint controls; crossing formula;
translation-invariant call estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Circuit ShiftedLattice Figure
open scoped unitInterval Matrix

variable [Sound] [Frames] [HasCellAction] {ι : Type} {s : Season ι}
variable {m : Model s} (r : Ridge m) {X Y : ThermalReg s.thermalScale}

def xyz (hX : X.Warm) (i : ι) : Config (X i) :=
  (hX.dyadic.nonempty_config i).some

open Classical in
/-- GHZ cells with an arbitrary choice of bit coordinates; default
at non-warm registers. -/
def shape (r : Ridge m) (X : ThermalReg s.thermalScale) (a b : ℝ) : Cell m.W (m.post X) :=
  if hX : X.Warm then (r.signed_core hX (xyz hX) a b).choose else cellO _ _

lemma balanced (X : ThermalReg s.thermalScale) (a b : ℝ) : Balanced (cellO _ _) (shape r X a b) := by
  unfold shape
  split
  · rename_i hX
    exact (r.signed_core hX (xyz hX) a b).choose_spec.2
  · exact .refl _

lemma pt_shape (hX : X.Warm) (a b : ℝ) :
    (signed hX (xyz hX) a b).pt m = (shape r X a b).point := by
  rw [shape, dite_eq_left hX]
  exact (r.signed_core hX (xyz hX) a b).choose_spec.1

lemma dist_shape_sq (hX : X.Warm) (a b a' b' : ℝ) :
    dist (shape r X a b) (shape r X a' b') ^ 2 =
      X.rate / 2 * ((a - a') ^ 2 + (b - b') ^ 2) := by
  rw [← Cell.dist_point, ← pt_shape r hX, ← pt_shape r hX, r.dist_signed_sq]

lemma chord_shape (hX : X.Warm) (a b a' b' : ℝ) (p : I) :
    CAT.chord (shape r X a b) (shape r X a' b') p =
      shape r X (ray a a' p) (ray b b' p) := by
  apply Cell.point_injective
  simp only [Cell.point_chord, ← pt_shape r hX, r.chord_signed]

variable [Basic m]

lemma pt_shape_le (hX : X.Warm) (c : ∀ i, Config (X i)) {a b : ℝ} (h : a ≤ b) :
    (signed hX c a b).pt m = (shape r X a b).point :=
  (Basic.pt_signed_le hX _ _ h).trans (pt_shape ..)

lemma pt_shape_wire (hX : X.Warm) (a : ℝ) :
    (Figure.wire hX a).pt m = (shape r X a a).point :=
  (Basic.pt_signed_diag hX _ _).symm.trans (pt_shape ..)

lemma shape_zero (X : ThermalReg s.thermalScale) : shape r X 0 0 = cellO _ _ := by
  by_cases hX : X.Warm
  · exact Cell.point_injective ((pt_shape_wire r hX _).symm.trans (Basic.pt_wire_zero hX))
  · rw [shape, dite_eq_right hX]

lemma pack_shape (hX : X.Warm) (hY : Y.Warm) {a b : ℝ} (h : a ≤ b) :
    shape r X a b ⊠ shape r Y a b = shape r (X ◇ Y) a b := by
  apply Cell.point_injective
  rw [← Basic.pt_cell_prod (pt_shape r hX a b) (pt_shape r hY a b),
    Basic.pt_prod_signed]
  exact pt_shape_le r (hX.pair hY) _ h

abbrev perm (m : Model s) (e : ∀ i, X i ≃ Y i) : m.post X ⇝ m.post Y :=
  MatrixIso.perm (fun j => e (m.ix j))

lemma run_shape (e : ∀ i, X i ≃ Y i) (hX : X.Warm) {a b : ℝ} (h : a ≤ b) :
    run (perm m e) (shape r X a b) = shape r Y a b := by
  apply Cell.point_injective
  exact (Basic.pt_cell_relabel (pt_shape r hX a b) e).symm.trans
    ((Basic.pt_relabel_signed hX (hX.equiv e) _ _ e h).trans (pt_shape ..))

omit [Basic m] in
private lemma call_base (hX : X.Warm) (a b u v z : ℝ) :
    call (shape r X a b) (shape r X u v) z ≤
      call (shape r X 0 0) (shape r X (u-a) (v-b)) z := by
  let p : I := ⟨1/2, by constructor <;> norm_num⟩
  have h := call_chord_le (shape r X (2*a) (2*b)) (shape r X 0 0)
    (shape r X (2*a) (2*b)) (shape r X (2*(u-a)) (2*(v-b))) 0 (2*z) p
  rw [← call_to_chord] at h
  simp only [chord_shape r hX, ray, p, mul_zero, call_zero, gap_self, zero_add] at h
  ring_nf at h ⊢
  exact h

lemma shape_decay (hX : X.Warm) (a b u v : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    call (shape r X a b) (shape r X u v) z ≤
      let d := dist (shape r X a b) (shape r X u v)
      2 * d * Real.exp (-z / d) := by
  apply (call_base r hX ..).trans
  rw [← Cell.call_point, shape_zero, point_cellO, ← pt_shape r hX, dist_comm,
    ← Real.sqrt_sq dist_nonneg, dist_shape_sq r hX]
  exact Basic.call_signed_decay hX _ _ _ hz

omit [Sound] [Frames] [HasCellAction] in
private lemma ray_self (x : ℝ) (p : I) : ray x x p = x := by unfold ray; ring

lemma shear_chord (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) (p : I) (hp : (p:ℝ) ≤ 1/2) :
    CAT.chord (shape r X a a ⊠ shape r X b b)
      (run (shear (m.post X) (fun j => c (m.ix j))) (shape r X a a ⊠ shape r X b b)) p =
    shape r X a (a + p * (b-a)) ⊠
      run (GHZ.wing (m.post X) (fun j => c (m.ix j))) (shape r X (b - p * (b-a)) b) := by
  have w : (west hX c a b a b).pt m = (shape r X a a ⊠ shape r X b b).point :=
    Basic.pt_cell_prod (pt_shape_le _ _ _ le_rfl) (pt_shape_le _ _ _ le_rfl)
  have start : (chart hX c a b a b).pt m = (shape r X a a ⊠ shape r X b b).point := by
    rw [chart, ite_eq_left h]
    exact w
  have finish : (chart hX c a b b a).pt m = (east hX c a b b a).pt m := by
    unfold chart
    split
    · rename_i h'
      obtain rfl := h.antisymm h'
      exact r.tie _ _ h _
    · rfl
  have rel := Basic.pt_cell_relabel (Y := X ◇ X) w (fun i => (c i).shear)
  have finish' : (chart hX c a b b a).pt m =
      (run (shear (m.post X) (fun j => c (m.ix j))) (shape r X a a ⊠ shape r X b b)).point :=
    finish.trans rel
  apply Cell.point_injective
  rw [Cell.point_chord, ← start, ← finish', r.chord_chart _ _ h h]
  have hu : 0 ≤ p * (b-a) := mul_nonneg p.prop.1 (sub_nonneg.mpr h)
  have hv : a + p * (b-a) ≤ b - p * (b-a) := by
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]
  rw [ray_self, ray_self,
    show ray a b p = a + p * (b-a) by unfold ray; ring,
    show ray b a p = b - p * (b-a) by unfold ray; ring,
    chart, ite_eq_left hv]
  apply Basic.pt_cell_prod (pt_shape_le _ _ _ (le_add_of_nonneg_right hu))
  rw [← Basic.pt_wing_signed]
  exact Basic.pt_cell_wing (pt_shape_le _ _ _ (sub_le_self _ hu)) _

omit [Sound] [Frames] [HasCellAction] in
private lemma exists_ray {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    ∃ p, ray a c p = b := by
  have : b ∈ Set.Icc a c := ⟨h, k⟩
  rw [← segment_eq_Icc (h.trans k), segment_eq_image] at this
  obtain ⟨p, hp, e⟩ := this
  exact ⟨⟨p, hp⟩, e⟩

variable {g : (m.post X ◇ m.post Y) ⇝ (m.post X ◇ m.post Y)}

omit [Basic m] in
private lemma interpolate (x : Cell m.W (m.post X)) (hY : Y.Warm)
    {a b a' b' : ℝ} (p : I)
    (h : run g (x ⊠ shape r Y a b) = x ⊠ shape r Y a b)
    (h' : run g (x ⊠ shape r Y a' b') = x ⊠ shape r Y a' b') :
    run g (x ⊠ shape r Y (ray a a' p) (ray b b' p)) =
      x ⊠ shape r Y (ray a a' p) (ray b b' p) := by
  rw [← chord_shape r hY, pack_chord_left, (isometry_run g).map_chord, h, h']

lemma unit_ctrl (ok : m.OK) (hX : X.Warm) (hY : Y.Warm)
    {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (hu : ∀ j, (g.mat j)ᴴ * g.mat j = 1)
    (hz : ∀ j (p q : X (m.ix j) × Y (m.ix j)), p.1 ≠ q.1 → g.mat j p q = 0) :
    run g (shape r X a c ⊠ shape r Y b b) = shape r X a c ⊠ shape r Y b b := by
  have edge {u} (h : u = a ∨ u = c) :
      run g (shape r X a c ⊠ shape r Y u u) = shape r X a c ⊠ shape r Y u u := by
    apply Cell.ext
    rw [Cell.run_val, Cell.val, ← Basic.pt_cell_prod (pt_shape r hX a c) (pt_shape_wire r hY u),
      Figure.val_pt _ _ ok]
    exact fixed_endpoint (Y := Y) (m := m) (g := g) hu hz (xyz hX) (ha.trans hb) h
  obtain ⟨p, rfl⟩ := exists_ray ha hb
  exact interpolate r _ hY p (edge (.inl rfl)) (edge (.inr rfl))

omit [Sound] [Frames] [HasCellAction] [Basic m] in
lemma perm_unitary (m : Model s) (e : ∀ i, X i ≃ X i) (j) :
    ((perm m e).mat j)ᴴ * (perm m e).mat j = 1 := by
  simp

omit [Sound] [Frames] [HasCellAction] [Basic m] in
lemma perm_control (m : Model s) (e : ∀ i, X i × Y i ≃ X i × Y i)
    (he : ∀ i p, (e i p).1 = p.1) (j) (p q : X (m.ix j) × Y (m.ix j)) (ne : p.1 ≠ q.1) :
    (perm m (X := X ◇ Y) (Y := X ◇ Y) e).mat j p q = 0 := by
  rw [perm, MatrixIso.mat_perm, Equiv.pmat_apply', ite_eq_right]
  rintro rfl
  exact ne (he _ _)

lemma ghz_ctrl (ok : m.OK)
    (e : ∀ i, X i × Y i ≃ X i × Y i)
    (he : ∀ i p, (e i p).1 = p.1) (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (perm m (X := X ◇ Y) (Y := X ◇ Y) e) (shape r X a d ⊠ shape r Y b c) =
      shape r X a d ⊠ shape r Y b c := by
  let g : (m.post X ◇ m.post Y) ⇝ (m.post X ◇ m.post Y) := perm m (X := X ◇ Y) (Y := X ◇ Y) e
  let P x y := run g (shape r X a d ⊠ shape r Y x y) = shape r X a d ⊠ shape r Y x y
  have ac := ha.trans hb
  have ad := ac.trans hc
  have diag {x} (hx : a ≤ x) (hd : x ≤ d) : P x x :=
    unit_ctrl r ok hX hY hx hd (perm_unitary m (X := X ◇ Y) e) (perm_control m e he)
  have corner : P a d := by
    unfold P
    rw [pack_shape r hX hY ad]
    exact (run_shape (Y := X ◇ Y) r e (hX.pair hY) ad :)
  have edge : P a c := by
    obtain ⟨p, rfl⟩ := exists_ray ac hc
    simpa only [ray_self] using interpolate r _ hY p (diag le_rfl ad) corner
  obtain ⟨p, rfl⟩ := exists_ray ha hb
  simpa only [ray_self] using interpolate r _ hY p edge (diag ac hc)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
end
end

end

/-!
# High probability template selection

Combine axial tests, an endpoint control, preservation of ridge
geometry and the templates in cells, for high-mass tests on samples.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

namespace Width

open Presentation Places Tensor Tensor.Flat Circuit Filter Figure

variable [Sound] [Frames] [HasCellAction]
variable {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale}

section
variable {m : Model s}

omit [HasCellAction] in
private lemma endpoint_perm (ok : m.OK)
    (hX : X.Warm) (hY : Y.Warm) (c : ∀ i, Config (X i))
    (e : ∀ i, X i × Y i ≃ X i × Y i) (he : ∀ i p, (e i p).1 = p.1) :
    let p := (signed hX c 0 1).prod (Figure.wire hY 0)
    (p.relabel e).pt m = p.pt m := by
  intro p
  apply ShiftedLattice.Component.val_injective
  rw [Figure.val_pt _ _ ok, Figure.val_pt _ _ ok]
  refine (Series.lat_relabel (Y := X ◇ Y) m p.toSeries e).trans ?_
  exact fixed_endpoint (m := m) (X := X) (Y := Y)
    (perm_unitary m (X := X ◇ Y) e) (perm_control m e he) c zero_le_one (.inl rfl)

variable [Basic m]

lemma control (ok : m.OK) : Control m := by
  intro X hX c e he
  let p := (signed hX c 0 1).prod (Figure.wire hX 0)
  let w (i) : X i × X i ≃ X i × X i := .prodComm ..
  have west' : (west hX c 0 0 0 1).pt m = (p.relabel (Y := X ◇ X) w).pt m :=
    (Basic.prod_congr (Basic.pt_signed_diag hX _ _) rfl).trans (Basic.pt_swap ..).symm
  let f i := ((w i).trans (e i)).trans (w i)
  have fixed : (p.relabel f).pt m = p.pt m :=
    endpoint_perm ok hX hX c f (fun i p => he i p.swap)
  rw [Basic.relabel_congr west', west']
  refine Eq.trans ?_ (Basic.relabel_congr (Y := X ◇ X) fixed w)
  rw [Basic.pt_relabel_trans, Basic.pt_relabel_trans]
  rfl

lemma val_wire (r : Ridge m) (ok : m.OK) (hX : X.Warm) (a : ℝ) :
    (shape r X a a).val = (Rep.wire m.W (m.post X) _ (mildPos m.W a)).lat := by
  rw [Cell.val, ← pt_shape_wire r hX, Figure.val_pt _ _ ok]
  exact Series.lat_wire m (X := X) a

lemma unitary (r : Ridge m) (ok : m.OK) (hX : X.Warm) (a : ℝ)
    (g : m.post X ⇝ m.post X)
    (he : ∀ j, (g.mat j).conjTranspose * g.mat j = 1) :
    run g (shape r X a a) = shape r X a a := by
  apply Cell.ext
  rw [Cell.run_val, val_wire r ok hX]
  exact fixed_wire he _

end

variable {v : Profile}

def ghzSystem (ht : v.Tight) (hc : PeriodRelations.Score.Conic v) (a : Batch s v)
    [Basic (s.warm a)] (ok : (s.warm a).OK) (r : Ridge (s.warm a)) :
    System (s.warm a).W where
  ghz := shape r
  ghz_zero := shape_zero r
  val_wire := val_wire r ok
  balanced_ghz := balanced r
  pack_ghz := pack_shape r
  dist_ghz_sq hX b t b' t' _ _ := dist_shape_sq r hX b t b' t'
  run_ghz := run_shape r
  ghz_ctrl := ghz_ctrl r ok
  ghz_unitary g he hX b := unitary r ok hX b g he
  unit_ctrl hX hY _ _ _ ha hb g := unit_ctrl r ok hX hY ha hb (g := g)
  call_decay hX b t b' t' _ _ := shape_decay r hX b t b' t'
  shear_chord := shear_chord r
  sampled := ⟨v, ht, hc, fun i => ⟨a i, rfl⟩⟩

end Width

open Width Presentation Places

theorem Select.of_estimates [Sound] [Frames] [HasCellAction] [MetricLaw]
    (test : TestWidths) (inst : GaugeExistence) : Select := by
  intro v ht hc
  by_cases h : ∃ μ, Source v μ
  · obtain ⟨⟨g⟩, ok⟩ := inst ht hc h
    obtain ⟨p⟩ := test g
    refine ⟨⟨p.good, fun _ => p.mass, ?_⟩⟩
    rintro ι ⟨pace, t, price, side, le⟩ he
    change t = pace.eps at he
    subst t
    dsimp only
    intro a he
    have hp : price = fun i => (a i).P := funext he
    subst price
    let s : Season ι := ⟨pace, side⟩
    intro hg
    have := g.basic_cold s
    have := g.basic_warm s a
    have r := MetricLaw.warm (g.ridge s) (g.contracts s a) (p.axial s a hg) (control (ok s a))
    exact fun _ _ => ⟨ghzSystem (s := s) ht hc a (ok s a) r⟩
  · refine ⟨⟨fun _ => ∅, fun hμ => (h ⟨_, hμ⟩).elim, fun _ _ _ _ hg => ?_⟩⟩
    obtain ⟨i, hi⟩ := hg.exists
    exact hi.elim

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
