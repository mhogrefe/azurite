/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/SwitchBound.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GHZ.Series
public import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Isometry
public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorProduct
public import Azurite.Theory.Schanuel.Schanuel.GHZ.MeanAgreement
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellGenerator
public import Azurite.Theory.Schanuel.Schanuel.Presentation.VolumeLimit

set_option linter.all false -- as in the upstream build

section

/-!
# Series pair arithmetic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ShiftedLattice

variable {ι : Type} {s : Season ι} (m : Model s)

namespace Series
variable {X Y Z : ThermalReg s.thermalScale} (p p' : Series s X) (q q' : Series s Y)
  (r : Series s Z)

variable [Sound]

lemma lat_prod :
    (p.prod q).lat m = ((p.rep m).prodR (q.rep m)).lat := by
  symm
  refine Rep.eq_track (fun j => ?_)
  change ((p.broadcast m j).pp.prod (q.broadcast m j).pp).Track
    ((p.prod q).broadcast m j).pp _
  rw [broadcast_prod]
  exact PP.track_gens ..

lemma lat_swap :
    ((p.prod q).relabel (fun _ => .prodComm ..)).lat m = (q.prod p).lat m := by
  rw [lat_relabel, lat_prod, lat_prod, MatrixIso.act, ← Rep.rescale_lat]
  exact Rep.push_track (fun _ => PP.track_swap ..) _

lemma lat_unit_right (a : ℝ) :
    ((p.prod (wire unitR a)).relabel (fun _ => .prodPUnit ..)).lat m = p.lat m := by
  rw [lat_relabel, lat_prod, MatrixIso.act, ← Rep.rescale_lat, rep_wire, lat]
  exact Rep.push_track (fun _ => PP.track_unit_right ..) _

variable [HasInterchange]

lemma lat_assoc :
    (((p.prod q).prod r).relabel (fun _ => .prodAssoc ..)).lat m =
    (p.prod (q.prod r)).lat m := by
  have l : ((p.prod q).prod r).lat m =
      (((p.rep m).prodR (q.rep m)).prodR (r.rep m)).lat := by
    rw [lat_prod]
    exact Rep.prodR_congr (Rep.accurate_gen_right ..) (Rep.accurate_gen_right ..)
      (lat_prod m p q) rfl
  have k : (p.prod (q.prod r)).lat m =
      ((p.rep m).prodR ((q.rep m).prodR (r.rep m))).lat := by
    rw [lat_prod]
    exact Rep.prodR_congr (Rep.accurate_gen_left ..) (Rep.accurate_gen_left ..)
      rfl (lat_prod m q r)
  rw [lat_relabel, l, k, MatrixIso.act, ← Rep.rescale_lat]
  exact Rep.push_track (fun _ => PP.track_assoc ..) _

lemma call_prod_left :
    call ((p.prod q).lat m) ((p.prod q').lat m) = call (q.lat m) (q'.lat m) := by
  rw [lat_prod, lat_prod]
  exact Rep.call_prodR_gen_left ..

lemma call_prod_right :
    call ((p.prod q).lat m) ((p'.prod q).lat m) = call (p.lat m) (p'.lat m) := by
  rw [lat_prod, lat_prod]
  exact Rep.call_prodR_gen_right ..

lemma same_prod_right :
    Same ((p.prod q).lat m) ((p'.prod q).lat m) ↔ Same (p.lat m) (p'.lat m) := by
  unfold Same Thin
  rw [call_prod_right, call_prod_right]

variable {m p p' q q'}

lemma prod_lat_congr (h : p.lat m = p'.lat m) (k : q.lat m = q'.lat m) :
    (p.prod q).lat m = (p'.prod q').lat m := by
  rw [lat_prod, lat_prod]
  exact Rep.prodR_congr (Rep.accurate_gen_left ..) (Rep.accurate_gen_left ..) h k

lemma same_prod (h : Same (origin m.W (m.post X)) (p.lat m))
    (k : Same (origin m.W (m.post Y)) (q.lat m)) :
    Same (origin m.W (m.post (X ◇ Y))) ((p.prod q).lat m) := by
  rw [lat_prod]
  change Same (origin _ ((m.post X).toReg.prod (m.post Y).toReg)) _
  rw [← Rep.prodR_origin]
  exact Rep.same_prodR ((Rep.small_origin ..).accurate (Rep.small_origin ..)) (Rep.accurate_gen_left ..) h k

lemma lat_cell_prod [HasCellAction] {x : Cell m.W (m.post X)} {y : Cell m.W (m.post Y)}
    (hx : p.lat m = x.val) (hy : q.lat m = y.val) :
    (p.prod q).lat m = (x ⊠ y).val := by
  obtain ⟨p', hp, ex⟩ := x.small
  obtain ⟨q', hq, ey⟩ := y.small
  rw [lat_prod, Cell.pack_val _ _ hp hq ex.symm ey.symm, ← Rep.rescale_lat]
  exact Rep.prodR_congr (Rep.accurate_gen_left ..) (hp.accurate hq)
    (hx.trans ex.symm) (hy.trans ey.symm)

end Series

/-! ## Changing taps at finite level -/

open Matrix

/-- Send a generator to the network for a second, implementing
the first as right-multiple of the second. -/
def Routes {X : Type} (t c : ℝ) (g h : Gen X) : Prop :=
  ∃ E : Matrix h.portLayout.port g.portLayout.port ℂ,
    Cost t g.portLayout h.portLayout E c ∧ h.mat * E = g.mat

namespace Tile
variable {X Y : Type}

/-- Two-way zero-cost conversion. -/
def Echo (p q : Tile X) : Prop :=
  p.pay = q.pay ∧ ∀ t, Routes t 0 p.gen q.gen ∧ Routes t 0 q.gen p.gen

lemma play_routes {p q : Tile X} {t c : ℝ} (hp : p.pay = q.pay)
    (h : Routes t c p.gen q.gen) : Routes t c (p.player t) (q.player t) := by
  obtain ⟨e, he, hx⟩ := h
  refine ⟨e, he, ?_⟩
  change (q.factor t • q.gen.mat) * e = p.factor t • p.gen.mat
  rw [Matrix.smul_mul, hx, factor, factor, hp]

lemma Echo.symm {p q : Tile X} (h : p.Echo q) : q.Echo p :=
  ⟨h.1.symm, fun t => (h.2 t).symm⟩

lemma echo_iso (p q : Tile X)
    (e : p.gen.portLayout.port ≃ q.gen.portLayout.port)
    (hl : p.gen.portLayout.net.Local q.gen.portLayout.net e)
    (hp : p.pay = q.pay)
    (hm : ∀ x i, q.gen.mat x (e i) = p.gen.mat x i) :
    p.Echo q := by
  classical
  refine ⟨hp, fun t => ?_⟩
  have hc := Cost.probe t e.injective hl
  constructor
  · exact ⟨_, hc.transpose, (mul_probe ..).trans (Matrix.ext hm)⟩
  · refine ⟨_, hc, ?_⟩
    apply Matrix.ext
    intro x j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [Matrix.mul_apply, probe_apply, hm]

lemma Echo.wing [Fintype X] {p q : Tile X} (h : p.Echo q) (c : Config X) :
    (p.wing c).Echo (q.wing c) := by
  have step {p q : Tile X} {t : ℝ} (hr : Routes t 0 p.gen q.gen) :
      Routes t 0 (p.wing c).gen (q.wing c).gen := by
    obtain ⟨e, he, hx⟩ := hr
    refine ⟨e, he, ?_⟩
    change (c.walsh * q.gen.mat) * e = c.walsh * p.gen.mat
    rw [Matrix.mul_assoc, hx]
  exact ⟨h.1, fun t => (h.2 t).imp step step⟩

variable [Fintype X] [Nonempty X]

lemma echo_diag (c : Config X) (a : ℝ) : (signed c a a).Echo (wire X a) := by
  rw [signed, ite_eq_left le_rfl]
  classical
  refine ⟨by simp [curtain, wire], fun t => ?_⟩
  have hc := Cost.probe t (m := (wire X a).gen.portLayout) (n := (curtain X a a).gen.portLayout)
    (f := fun x => (x,x)) (fun _ _ h => congrArg Prod.fst h) (fun _ _ _ h => ⟨h,h⟩)
  change Routes t 0 _ (Gen.wire a X) ∧ Routes t 0 (Gen.wire a X) _
  constructor
  · refine ⟨_, hc, ?_⟩
    rw [Gen.wire_mat, Matrix.one_mul]
    exact Matrix.ext fun x p => by
      rw [probe_apply, curtain_mat]; split_ifs with h k k
      · rfl
      · exact (k h.symm).elim
      · exact (h k.symm).elim
      · rfl
  · refine ⟨_, hc.transpose, ?_⟩
    rw [mul_probe, Gen.wire_mat]
    apply Matrix.ext
    intro x y
    simp [curtain_mat, Matrix.one_apply, eq_comm]

lemma echo_wing_wire (c : Config X) (a : ℝ) : ((wire X a).wing c).Echo (wire X a) := by
  classical
  refine ⟨rfl, fun t => ?_⟩
  have hc := Cost.atom t a (c.walsh_norm_le)
  constructor
  · refine ⟨_, hc, ?_⟩
    exact (Matrix.one_mul c.walsh).trans (Matrix.mul_one c.walsh).symm
  · refine ⟨_, hc, ?_⟩
    exact (congrArg (· * c.walsh) (Matrix.mul_one c.walsh)).trans c.walsh_mul

variable [Fintype Y] [Nonempty Y]

lemma echo_curtain_rows (e : X ≃ Y) (a b : ℝ) :
    ((curtain X a b).rows e.symm).Echo (curtain Y a b) := by
  classical
  refine echo_iso _ _ (e.prodCongr e)
    (fun _ _ _ h => ⟨fun k => congrArg e (h.1 k), fun k => congrArg e (h.2 k)⟩) ?_ ?_
  · simp only [rows, curtain, Fintype.card_congr e]
  · intro y p
    obtain ⟨x, rfl⟩ := e.surjective y
    change _ = (curtain X a b).gen.mat (e.symm (e x)) p
    rw [e.symm_apply_apply, curtain_mat, curtain_mat]
    change (if (e.prodCongr e) p = (e.prodCongr e) (x,x) then _ else _) = _
    simp only [EmbeddingLike.apply_eq_iff_eq]

omit [Nonempty X] [Nonempty Y] in
lemma rows_wing (p : Tile X) (c : Config X) (d : Config Y) (e : X ≃ Y)
    (he : ∀ x y, d.walsh (e x) (e y) = c.walsh x y) :
    (p.wing c).rows e.symm = (p.rows e.symm).wing d := by
  unfold wing rows push
  congr 1
  refine gen_ext rfl ?_
  apply heq_of_eq
  apply Matrix.ext
  intro y i
  change (c.walsh * p.gen.mat) (e.symm y) i =
    (d.walsh * p.gen.mat.submatrix e.symm id) y i
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp e (fun z : Y => d.walsh y z * _)]
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [he]

lemma echo_signed_rows (c : Config X) (d : Config Y) (e : X ≃ Y)
    (a b : ℝ) (he : b < a → ∀ x y, d.walsh (e x) (e y) = c.walsh x y) :
    ((signed c a b).rows e.symm).Echo (signed d a b) := by
  unfold signed
  split
  · exact echo_curtain_rows ..
  · next h =>
      rw [rows_wing _ c d e (he (not_le.mp h))]
      exact (echo_curtain_rows ..).wing _

lemma echo_prod_curtain (a b : ℝ) :
    ((curtain X a b).prod (curtain Y a b)).Echo (curtain (X × Y) a b) := by
  classical
  refine echo_iso _ _ (.prodProdProdComm X X Y Y)
    (fun _ _ _ h => ⟨fun k => Prod.ext (h.1.1 k) (h.2.1 k),
      fun k => Prod.ext (h.1.2 k) (h.2.2 k)⟩) ?_ ?_
  · simp only [prod, curtain, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity : (Fintype.card X : ℝ) ≠ 0)
        (by positivity : (Fintype.card Y : ℝ) ≠ 0)]
    ring
  · rintro ⟨x,y⟩ ⟨⟨u,w⟩,v,z⟩
    change X at u w; change Y at v z
    change (curtain (X × Y) a b).gen.mat _ ((u,v),(w,z)) =
      (curtain X a b).gen.mat x _ * (curtain Y a b).gen.mat y _
    simp [curtain_mat]
    split_ifs <;> grind

omit [Nonempty X] [Nonempty Y] in
lemma wing_prod (p : Tile X) (q : Tile Y) (c : Config X) (d : Config Y) :
    (p.prod q).wing (c.prod d) = (p.wing c).prod (q.wing d) := by
  unfold wing
  generalize_proofs h
  revert h
  rw [Config.walsh_prod]
  intro h
  exact (prod_push ..).symm

lemma echo_prod_signed (c : Config X) (d : Config Y) (a b : ℝ) :
    ((signed c a b).prod (signed d a b)).Echo (signed (c.prod d) a b) := by
  unfold signed
  split
  · exact echo_prod_curtain ..
  · rw [← wing_prod]
    exact (echo_prod_curtain ..).wing _

end Tile

lemma routes_lit {W : Env ι} {X : Reg ι} {g h : ∀ i, Gen (X i)}
    {dg rg dh rh} {c : ι → ℝ} (hc : W.Mild (fun i => c i / W.eps i))
    (hr : ∀ᶠ i in W.U, Routes (W.t i) (c i) (g i) (h i)) :
    (Rep.ofGen (d := X.bulk) (W := W) X g dg rg).Lit (Rep.ofGen X h dh rh) 1 := by
  refine ⟨c, hc, hr.mono fun i hi => ?_⟩
  obtain ⟨e, he, hx⟩ := hi
  refine ⟨e, he, ?_⟩
  change (g i).pp.Action (h i).pp 1 e
  intro v x hv
  rw [PP.sol_pp, Matrix.one_mulVec, Matrix.mulVec_mulVec, hx]
  exact (PP.sol_pp ..).mp hv

namespace Series
variable [Sound] {X Y : ThermalReg s.thermalScale}

lemma lat_le_of_routes {p q : Series s X}
    {c : m.κ → ℝ} (hc : m.W.Mild (fun j => c j / m.W.eps j))
    (h : ∀ᶠ j in m.W.U, Routes (m.W.t j) (c j) (p.broadcast m j) (q.broadcast m j)) :
    p.lat m ≤ q.lat m :=
  (routes_lit hc h).lat_le

lemma lat_echo {p q : Series s X}
    (h : ∀ i, (p.tile i).Echo (q.tile i)) : p.lat m = q.lat m := by
  have step {p q : Series s X} (h : ∀ i, (p.tile i).Echo (q.tile i)) :
      p.lat m ≤ q.lat m := by
    refine lat_le_of_routes m (c := fun _ => 0) ?_ (.of_forall fun j => ?_)
    · simpa using m.W.mild_const 0
    exact Tile.play_routes (h _).1 ((h _).2 _).1
  exact le_antisymm (step h) (step fun i => (h i).symm)

variable (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))

lemma lat_diag (a : ℝ) : (signed c a a).lat m = (wire X a).lat m :=
  lat_echo m fun _ => Tile.echo_diag ..

lemma lat_prod_signed (a b : ℝ) :
    ((signed c a b).prod (signed d a b)).lat m =
    (signed (fun i => (c i).prod (d i)) a b).lat m :=
  lat_echo m fun _ => Tile.echo_prod_signed ..

lemma lat_wing_wire (a : ℝ) : ((wire X a).wing c).lat m = (wire X a).lat m :=
  lat_echo m fun _ => Tile.echo_wing_wire ..

omit [Sound] in
lemma signed_tile_le {a b : ℝ} (h : a ≤ b) (i) :
    (signed c a b).tile i = Tile.curtain (X i) (a * s.eps i) (b * s.eps i) :=
  ite_eq_left (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)

omit [Sound] in
lemma signed_le (c' : ∀ i, Config (X i)) {a b : ℝ} (h : a ≤ b) :
    signed c a b = signed c' a b :=
  ext' fun i => (signed_tile_le c h i).trans (signed_tile_le c' h i).symm

omit [Sound] in
lemma wing_signed {a b : ℝ} (h : a < b) : (signed c a b).wing c = signed c b a := by
  refine ext' fun i => ?_
  change ((signed c a b).tile i).wing _ = _
  rw [signed_tile_le c h.le]
  symm
  exact ite_eq_right (mul_lt_mul_of_pos_right h (s.eps_pos i)).not_ge

lemma lat_wing_signed (a b : ℝ) :
    ((signed c a b).wing c).lat m = (signed c b a).lat m := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [wing_signed c h]
  · rw [wing_lat_congr m (lat_diag m c _) c, lat_diag, lat_wing_wire]
  · rw [← wing_signed c h, lat_wing_wing]

lemma lat_relabel_signed (e : ∀ i, X i ≃ Y i) {a b : ℝ}
    (he : b < a → ∀ i x y, (d i).walsh (e i x) (e i y) = (c i).walsh x y) :
    ((signed c a b).relabel e).lat m = (signed d a b).lat m :=
  lat_echo m fun i => Tile.echo_signed_rows _ _ _ _ _ fun h =>
    he ((mul_lt_mul_iff_left₀ (s.eps_pos i)).mp h) i

end Series

lemma walsh_reindex {X Y : Type} [Fintype X] [Fintype Y]
    (c : Config X) (d : Config Y) (h : c.n = d.n) :
    ∃ e : X ≃ Y, ∀ x y, d.walsh (e x) (e y) = c.walsh x y := by
  obtain ⟨n,f⟩ := c; obtain ⟨n',g⟩ := d
  change n = n' at h; subst n'
  refine ⟨f.trans g.symm, fun x y => ?_⟩
  rw [← (Config.mk n g).walsh_bits, ← (Config.mk n f).walsh_bits]
  simp
end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# ShiftedLattice prices via switches

We realize a join of two generator representatives by any controlled-cost
assembly of that switch. This applies to the scored bins in every model,
identifying the call price with the limiting heat price.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Matrix ShiftedLattice

structure Console {X : Type} (t : ℝ) (g p q : Gen X) : Prop where
  inL : Routes t 0 p g
  inR : Routes t 0 q g
  out : ∃ A B, Cost t g.portLayout p.portLayout A 0 ∧ Cost t g.portLayout q.portLayout B 0 ∧
    g.mat = p.mat * A + q.mat * B

lemma console_action {X : Type} [Fintype X] [DecidableEq X]
    (g p q : Gen X) (r : PP X) {A B}
    {F : Matrix r.portLayout.port p.portLayout.port ℂ}
    {G : Matrix r.portLayout.port q.portLayout.port ℂ}
    (h : g.mat = p.mat * A + q.mat * B)
    (hp : p.pp.Action r 1 F) (hq : q.pp.Action r 1 G) :
    g.pp.Action r 1 (F * A + G * B) := by
  intro v x hx
  rw [PP.sol_pp] at hx
  subst x
  rw [h, add_mulVec, add_mulVec, mulVec_add,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (hp ((PP.sol_pp ..).mpr rfl)).add (hq ((PP.sol_pp ..).mpr rfl))

variable {ι : Type}
section
variable {W : Env ι} {R : Reg ι}
  (g p q : ∀ i, Gen (R i)) {hg hp hq}
  (h : ∀ i, Console (W.t i) (g i) (p i) (q i))

include h in
lemma console_lit {r : Rep W R.bulk R}
    (hl : (Rep.song W R p hp).Lit r 1)
    (hr : (Rep.song W R q hq).Lit r 1) :
    (Rep.song W R g hg).Lit r 1 := by
  -- Same mild cost bound as addition in Presentation.Cost
  obtain ⟨a, ha, ha'⟩ := hl
  obtain ⟨b, hb, hb'⟩ := hr
  refine ⟨fun i => max (a i) (b i) +
    (2 * max (g i).portLayout.rad (r.pp i).portLayout.rad + W.t i), ?_, ?_⟩
  · simp only [add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact (ha.max hb).add (((hg.max r.rad).const_mul (by norm_num)).add W.mild_t)
  · filter_upwards [ha', hb']
    rintro i ⟨F, u, hu⟩ ⟨G, v, hv⟩
    obtain ⟨A, B, hA, hB, hmat⟩ := (h i).out
    have u' := u.mul hA
    rw [add_zero] at u'
    have v' := v.mul hB
    rw [add_zero] at v'
    exact ⟨_, u'.add v' (W.t_pos i), console_action _ _ _ _ hmat hu hv⟩

include h in
lemma console_sup [Sound] :
    (Rep.song W R g hg).lat =
      (Rep.song W R p hp).lat ⊔ (Rep.song W R q hq).lat := by
  have hz : W.Mild (fun i => (0:ℝ) / W.eps i) := by simpa using W.mild_const 0
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [← Lat.merge_one, ← Rep.merge_lat]
    exact (console_lit g p q h (Rep.lit_merge_left ..) (Rep.lit_merge_right ..)).lat_le
  · apply Rep.Lit.lat_le
    exact routes_lit (c := fun _ => 0) hz (.of_forall fun i => (h i).inL)
  · apply Rep.Lit.lat_le
    exact routes_lit (c := fun _ => 0) hz (.of_forall fun i => (h i).inR)

end

section
variable {X : Type} [Fintype X]

lemma Tile.pp_player [DecidableEq X] (p : Tile X) (t : ℝ) :
    (p.player t).pp = p.gen.pp.shift t p.pay := by
  rw [PP.shift, ← pp_push]
  exact congrArg Gen.pp (gen_ext rfl <| heq_of_eq (by
    change p.factor t • p.gen.mat = dilation t p.pay X * p.gen.mat
    rw [dilation, Matrix.smul_mul, Matrix.one_mul, Tile.factor]))

lemma Tile.pp_shift [DecidableEq X] (p : Tile X) (r t : ℝ) :
    ((p.shift r).player t).pp = (p.player t).pp.shift t r := by
  rw [PP.shift, ← pp_push]
  exact congrArg Gen.pp (gen_ext rfl <| heq_of_eq (by
    change (p.shift r).factor t • p.gen.mat =
      dilation t r X * (p.factor t • p.gen.mat)
    rw [dilation, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
    simp only [Tile.factor, Tile.shift, add_div, Real.exp_add, Complex.ofReal_mul]))

variable [Totals] [Nonempty X]

lemma vol_pp (g : Gen X) (b : VolumeData) : g.pp.vol b = g.vol b := by
  rw [PP.vol, Totals.pp, Gen.total, mul_div_cancel_left₀ _ (by positivity)]

lemma Tile.vol_player (p : Tile X) (b : VolumeData) :
    (p.player b.t).vol b = p.gen.vol b + p.pay := by
  classical
  rw [← vol_pp, p.pp_player, PP.vol, Totals.shift, Totals.pp, Gen.total,
    add_div, mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)]

end

lemma vol_song [Sound] {W : Env ι} {R : Reg ι} (g : ∀ i, Gen (R i)) {hg} :
    vol (Rep.song W R g hg).lat = trim W.U (fun i => (g i).vol (W.bell i)) := by
  simp [vol_floor_lat, Rep.song, vol_pp]

variable {s : Season ι} {X : ThermalReg s.thermalScale}
variable [Sound] (m : Model s)

namespace Series
variable (p : Series s X)

@[implicit_reducible] def addPay (r : ℝ) : Series s X :=
  ⟨fun i => (p.tile i).shift r, p.rad⟩

omit [Sound] in
lemma mild_broadcast : m.W.Mild (fun j => (p.broadcast m j).portLayout.rad / m.W.eps j) :=
  m.mild_div p.rad

omit [Sound] in
lemma song : p.rep m =
    Rep.song m.W (m.post X) (p.broadcast m) (mild_broadcast m p) := rfl

lemma lat_addPay (r : ℝ) :
    (p.addPay r).lat m = shift (p.lat m) r := by
  rw [lat, lat, ← Rep.shift_lat]
  congr 1
  apply Rep.ext; intro j
  exact Tile.pp_shift ..

lemma vol_lat :
    vol (p.lat m) = trim m.W.U (fun j =>
      (p.tile (m.ix j)).gen.vol (m.W.bell j) + (p.tile (m.ix j)).pay) := by
  rw [lat, song, vol_song]
  congr 1
  exact funext fun _ => Tile.vol_player ..

lemma vol_zero (h : ∀ i, (p.tile i).Gem) : vol (p.lat m) = 0 := by
  rw [vol_lat]
  simp [(h _).vol]

end Series

namespace Board
variable {p q : Series s X} (b : Board p q) (r : ℝ)

def fee (j : m.κ) : ℝ :=
  (b.bin (m.ix j)).heat (p.tile (m.ix j)) (q.tile (m.ix j)) r (m.W.bell j)

lemma call_fee (hp : vol (p.lat m) = 0) :
    call (p.lat m) (q.lat m) r = trim m.W.U (b.fee m r) := by
  rw [call, ← gap_shift _ _ (-r), shift_shift, add_neg_cancel, shift_zero,
    gap, hp, sub_zero, sup_comm, ← q.lat_addPay]
  let g : ∀ j, Gen ((m.post X) j) := fun j =>
    (b.bin (m.ix j)).thaw (p.tile _) (q.tile _) r (m.W.t j)
  have hg : m.W.Mild (fun j => (g j).portLayout.rad / m.W.eps j) := m.mild_div b.rad
  have h : ∀ j, Console (m.W.t j) (g j)
      (p.broadcast m j) ((q.addPay (-r)).broadcast m j) := fun j =>
    let t := b.bin (m.ix j)
    { inL := ⟨_, (t.cost_inL _).transpose, Bin.thaw_mul_inL ..⟩
      inR := ⟨_, (t.cost_inR _).transpose, Bin.thaw_mul_inR ..⟩
      out := ⟨_, _, t.cost_inL _, t.cost_inR _, Bin.thaw_mat ..⟩ }
  rw [Series.lat, Series.lat, Series.song, Series.song, ← console_sup (hg := hg) g _ _ h]
  exact vol_song _

end Board

namespace Figure

lemma vol_lat (p : Figure s X) : vol (p.lat m) = 0 := p.vol_zero m p.gem

lemma lift_call (h : m.OK) (p q : Figure s X) (r : ℝ) :
    liftH (call (p.pt m) (q.pt m) r) = call (p.lat m) (q.lat m) r := by
  rw [Component.liftH_call, val_pt _ _ h, val_pt _ _ h]

lemma tends_fee (h : m.OK) (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Tendsto (b.fee m r) m.W.U (𝓝 (call (p.pt m) (q.pt m) r)) := by
  apply trim_tendsto_iff.mp
  rw [← b.call_fee m r (p.vol_lat m), ← lift_call m h]
  rfl

end Figure

/-! ### Closure -/

omit [Sound] in
lemma Series.gem_wire (a : ℝ) (i) : ((wire X a).tile i).Gem := Tile.gem_wire _

omit [Sound] in
lemma Series.gem_signed (c : ∀ i, Config (X i)) (a b : ℝ) (i) :
    ((signed c a b).tile i).Gem := Tile.gem_signed ..

lemma Model.OK.wire (hm : m.OK) (hX : X.Warm) (a : ℝ) :
    Same (origin m.W (m.post X)) ((Series.wire X a).lat m) := by
  let c : ∀ i, Config (X i) := fun i => (Config.nonempty (hX.dyadic i)).some
  rw [← Series.lat_diag m c a]
  exact hm.signed hX c a a

omit [Sound] in
theorem Frames.of_estimates [HasInterchange] [HasCellAction] : Frames where
  holds _ := {
    relabel p e := ⟨fun i => (p.gem i).rows _, fun m h => by
      rw [Series.lat_relabel]
      exact same_gate (p.safe.same m h) _⟩
    prod p q := ⟨fun i => (p.gem i).prod (q.gem i), fun m h =>
      Series.same_prod (p.safe.same m h) (q.safe.same m h)⟩
    wing p c := ⟨fun i => (p.gem i).wing _, fun m h => by
      rw [Series.lat_wing]
      exact same_gate (p.safe.same m h) _⟩
    wire hX a := ⟨Series.gem_wire _, fun m h => h.wire m hX a⟩
    signed hX c a b := ⟨Series.gem_signed c a b, fun _ h => h.signed hX c a b⟩ }
end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# Finite thermal estimate for a switch

At finite hub use thermal addition. For signed tiles,
the hub excess fee above normalized volume is bounded explicitly.
Passing to limits gives a sharp enough exponential tail.
We also treat scalar tiles.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat ThermalPrice Matrix

section
open Classical

def softness (b : VolumeData) (d : PortLayout) (h : ℝ) :=
  width (insert (b.hub h) (d.sites.image wall)) + b.t

lemma softness_pos (b : VolumeData) (d : PortLayout) (h : ℝ) : 0 < softness b d h :=
  add_pos_of_nonneg_of_pos (width_insert_wall_nonneg d.sites_nonempty _) b.tpos

lemma softness_le (b : VolumeData) (d : PortLayout) (h : ℝ) :
    softness b d h ≤ |h| + 2 * d.rad + b.t :=
  add_le_add_left (b.side.width_hub_le h d.sites_nonempty (fun _ => d.le_rad)) _

lemma le_softness (b : VolumeData) (d : PortLayout) (h : ℝ) : h ≤ softness b d h := by
  rw [softness, width_insert_wall d.sites_nonempty]
  have he (a : ℝ) : h ≤ dist (b.hub h) (wall a) := by
    rw [VolumeData.hub, Side.dist_hub_wall]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  linarith [he (d.sites.min' d.sites_nonempty), he (d.sites.max' d.sites_nonempty),
    width_wall_nonneg (s := d.sites), b.tpos]

variable {X : Type} [Fintype X] [Nonempty X] (b : VolumeData) (h : ℝ)

lemma fee_player (p : Tile X) : (p.player b.t).fee b h = p.gen.fee b h + p.pay := by
  rw [Gen.fee_eq, Gen.fee_eq]
  have he : ThermalPrice.vec (p.player b.t).mat = p.factor b.t • ThermalPrice.vec p.gen.mat := rfl
  rw [he, Thermal.log_smul _ _ (p.factor_ne _) p.gen.vec_ne, Tile.factor,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_exp, mul_div_cancel₀ _ b.tpos.ne']
  rw [add_comm p.pay, add_sub_right_comm]; rfl

lemma kernel_face {p : Gen X} {d : PortLayout} {A} (hc : Cost b.t d p.portLayout A 0) :
    b.price.ρ (d.scene (b.hub h) X) (ThermalPrice.vec (p.mat * A)) ≤ p.face b h := by
  rw [Gen.face_eq]
  simpa using! b.price.kernel_right hc.tp hc.op (Layout.atom (b.hub h) X) p.mat

lemma fee_add (g p q : Gen X) {A B}
    (ha : Cost b.t g.portLayout p.portLayout A 0)
    (hb : Cost b.t g.portLayout q.portLayout B 0)
    (e : g.mat = p.mat * A + q.mat * B) :
    let w := softness b g.portLayout h
    Real.exp (g.fee b h / w) ≤ Real.exp (p.fee b h / w) + Real.exp (q.fee b h / w) := by
  intro w
  have hw : 0 < w := softness_pos ..
  have eq (g : Gen X) : Real.exp (g.fee b h / w) *
      Real.exp ((h + b.t / 2) * Real.log (Fintype.card X) / w) =
      g.face b h ^ w⁻¹ := by
    rw [← Real.exp_add, ← add_div, ← Gen.fee_mass _ _ _ hw,
      SumAsymptotics.mass_eq (by positivity) hw]
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos ((h + b.t / 2) * Real.log (Fintype.card X) / w))
  rw [eq, add_mul (Real.exp _), eq, eq, Gen.face_eq, e]
  refine (b.price.add _ (Finset.insert_nonempty ..) (g.portLayout.scene_supp _ _)
    (ThermalPrice.vec (p.mat * A)) (ThermalPrice.vec (q.mat * B))).trans ?_
  exact add_le_add
    (Real.rpow_le_rpow (b.price.nonneg ..) (kernel_face b h ha) (inv_nonneg.mpr hw.le))
    (Real.rpow_le_rpow (b.price.nonneg ..) (kernel_face b h hb) (inv_nonneg.mpr hw.le))

lemma heat_exp (p q : Tile X) (d : Bin p.gen.portLayout q.gen.portLayout) (r : ℝ) :
    let w := softness b d.dst h
    Real.exp (d.heat p q r b / w) ≤
      Real.exp ((p.gen.fee b h + p.pay) / w) +
      Real.exp ((q.gen.fee b h + q.pay - r) / w) := by
  intro w
  rw [Bin.heat]
  refine le_trans ((Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
    (Gen.vol_le _ b h) (softness_pos ..).le).trans
    (fee_add b h _ (p.player b.t) ((q.shift (-r)).player b.t)
       (d.cost_inL b.t) (d.cost_inR b.t) (d.thaw_mat p q r b.t))) ?_
  rw [fee_player, fee_player, sub_eq_add_neg, add_assoc _ q.pay]
  exact le_rfl

end

lemma soft_le {x y w : ℝ} (hw : 0 < w)
    (h : Real.exp (x / w) ≤ 1 + Real.exp (y / w)) :
    x ≤ w * Real.exp (y / w) :=
  (div_le_iff₀' hw).mp (by linarith [Real.add_one_le_exp (x / w)])

lemma soft_max {x y w : ℝ} (hw : 0 < w)
    (h : Real.exp (x / w) ≤ 1 + Real.exp (y / w)) :
    x ≤ max 0 y + w := by
  rw [← div_le_div_iff_of_pos_right hw, ← Real.exp_le_exp, add_div, div_self hw.ne',
    Real.exp_add]
  have hy := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right (0:ℝ) y) hw.le)
  have hu : 1 ≤ Real.exp (max 0 y / w) := Real.one_le_exp_iff.mpr (by positivity)
  nlinarith [Real.add_one_le_exp 1]

lemma fee_scalar (g : Gen Unit) (b : VolumeData) (h : ℝ) : g.fee b h = g.vol b := by
  apply le_antisymm _ (Gen.vol_le ..)
  apply le_ciInf
  intro k
  have l := (abs_le.mp (b.price.log_hub (b.hub h) (b.hub k) g.portLayout.bank g.vec_ne)).2
  rw [Gen.fee_eq, Gen.fee_eq]
  simp only [Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero, sub_zero] at *
  exact sub_nonpos.mp l

lemma sqrt_sub_le {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Real.sqrt (h^2 + a^2) - h ≤ a^2 / (2*h) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (Real.sqrt (h^2 + a^2) - h),
    Real.sq_sqrt (by positivity : 0 ≤ h^2 + a^2)]

lemma signed_tail {X : Type} [Fintype X] [Nonempty X] (c : Config X)
    (a b e : ℝ) (k : VolumeData) (r : ℝ) {h : ℝ} (hh : 0 < h) :
    let p := Tile.signed c (0*e) (0*e)
    let q := Tile.signed c (a*e) (b*e)
    ∀ d : Bin p.gen.portLayout q.gen.portLayout,
    let w := softness k d.dst h
    d.heat p q r k ≤ w * Real.exp ((e^2 * Real.log (Fintype.card X) / 2 *
      (a^2 + b^2) / (2*h) - r) / w) := by
  intro p q d w
  have hw : 0 < w := softness_pos ..
  apply soft_le hw
  refine (heat_exp k h p q d r).trans (add_le_add ?_ ?_)
  · have l := Tile.fee_signed c (0*e) (0*e) k h
    rw [l]
    rw [VolumeData.hub, Side.dist_hub_wall]
    simp [Real.sqrt_sq hh.le]
  · apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hw.le
    apply sub_le_sub_right
    rw [Tile.fee_signed, VolumeData.hub, Side.dist_hub_wall, Side.dist_hub_wall]
    have he : (Real.sqrt (h^2 + (a*e)^2) + Real.sqrt (h^2 + (b*e)^2)) / 2 - h ≤
        ((a*e)^2/(2*h) + (b*e)^2/(2*h))/2 := by
      linarith [sqrt_sub_le hh (a*e), sqrt_sub_le hh (b*e)]
    apply (mul_le_mul_of_nonneg_right he (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))).trans
    exact le_of_eq (by ring)

open ShiftedLattice

variable {ι : Type} {s : Season ι} {X : ThermalReg s.thermalScale}

lemma Board.tends_softness {p q : Series s X} (d : Board p q) (m : Model s)
    {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun j => softness (m.W.bell j) (d.bin (m.ix j)).dst h) m.W.U (𝓝 h) := by
  have hr := (m.mild_div d.rad).tendsto (fun j =>
    div_nonneg (PortLayout.rad_nonneg _) (m.W.eps_pos j).le)
  simp only [mul_div_cancel₀ _ (m.W.eps_pos _).ne'] at hr
  have hu := ((hr.const_mul 2).const_add |h|).add m.W.t_zero
  rw [mul_zero, add_zero, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ (𝓝 h) by simpa only [abs_of_nonneg hh] using hu)
    (fun _ => le_softness ..) (fun j => by
      simpa only [abs_of_nonneg hh] using! softness_le (m.W.bell j) (d.bin _).dst h)

lemma eq_of_call_zero {A : Type*} {H : Type*} [Lattice A] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger A H] {x y : A} (hv : vol x = vol y) (h : call x y 0 ≤ 0) :
    y = x := by
  rw [call, shift_zero] at h
  exact eq_of_le_of_vol (gap_eq_zero.mp (h.antisymm (gap_nonneg ..))) hv.le

variable [Sound] (m : Model s)

lemma Series.lat_scalar (q : Series s unitR) (h : vol (q.lat m) = 0) :
    q.lat m = origin m.W (m.post unitR) := by
  let p : Series s unitR := Series.wire unitR 0
  let d := Board.box p q
  have hp : vol (p.lat m) = 0 := p.vol_zero m (Series.gem_wire _)
  rw [← Series.lat_wire_zero]
  apply eq_of_call_zero (hp.trans h.symm)
  rw [d.call_fee m _ hp]
  rw [Series.vol_lat, ← map_zero (algebraMap ℝ (RealGerm m.W.U)), trim_tendsto_iff] at h
  have he := ((tendsto_const_nhds (x := (0:ℝ))).max h).add (d.tends_softness m (h := 0) le_rfl)
  rw [max_self, add_zero] at he
  apply (trim_mono _).trans ((trim_tendsto_iff.mpr he).le.trans (map_zero _).le)
  refine .of_forall fun j => soft_max (softness_pos ..) ?_
  have hp' := (Series.gem_wire (s := s) (X := unitR) 0 (m.ix j)).vol (m.W.bell j)
  have hh := heat_exp (m.W.bell j) 0 (p.tile (m.ix j)) (q.tile (m.ix j)) (d.bin _) 0
  dsimp only at hh
  rw [fee_scalar, fee_scalar, hp', zero_div, Real.exp_zero, sub_zero] at hh
  exact hh

omit [Sound] in
lemma exp_tail {C z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : ∀ d : ℝ, 0 < d → C ≤ d * Real.exp ((z / (2*d) - t) / d)) :
    C ≤
      let d := Real.sqrt z
      2 * d * Real.exp (-t / d) := by
  rcases eq_or_lt_of_le hz with rfl|hz
  · simp only [Real.sqrt_zero, mul_zero, zero_mul]
    refine le_of_forall_pos_le_add (fun d hd => ?_)
    rw [zero_add]
    apply (h d hd).trans
    rw [zero_div, zero_sub]
    exact mul_le_of_le_one_right hd.le <|
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hd.le)
  · let d := Real.sqrt z
    change C ≤ 2 * d * Real.exp (-t / d)
    have hd : 0 < d := Real.sqrt_pos.mpr hz
    have hd2 : d^2 = z := Real.sq_sqrt hz.le
    apply (h d hd).trans
    rw [show (z / (2*d) - t) / d = 1/2 + -t / d by rw [← hd2]; field_simp; ring,
      Real.exp_add, mul_comm 2 d, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith [Real.add_one_le_exp (-(1/2)),
      Real.exp_add (1/2) (-(1/2)), Real.exp_pos (1/2),
      show Real.exp (1/2 + -(1/2)) = 1 by simp]

namespace Figure
variable (hm : m.OK)
include hm

lemma pt_eq {p q : Figure s X} (h : p.lat m = q.lat m) :
    p.pt m = q.pt m := by
  apply Component.ext
  rw [val_pt p m hm, val_pt q m hm, h]

lemma pt_vol (p : Figure s X) : vol (p.pt m) = 0 := by
  apply (HeightGroup.strictMono_liftH (H := RealGerm m.W.U)).injective
  rw [Component.liftH_vol, map_zero, val_pt p m hm, p.vol_lat m]

variable [Frames]

lemma pt_wire_zero (hX : X.Warm) :
    (wire hX 0).pt m = spaceO _ _ := by
  apply Component.ext
  rw [val_pt _ _ hm]
  exact Series.lat_wire_zero m

lemma call_decay (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    call (spaceO _ _) ((signed hX c a b).pt m) t ≤
      let d := Real.sqrt (X.rate / 2 * (a^2 + b^2))
      2 * d * Real.exp (-t / d) := by
  let p := signed hX c 0 0
  let q := signed hX c a b
  have hp : p.pt m = spaceO _ _ := by
    rw [← pt_wire_zero m hm hX]
    exact pt_eq m hm (Series.lat_diag m c 0)
  rw [← hp]
  have := hX.hasRate.nonneg
  apply exp_tail (by positivity) ht
  intro h hh
  let d : Panel p q := .box _ _

  have hw := d.tends_softness m hh.le
  have hu : Tendsto (fun j =>
      s.eps (m.ix j) ^ 2 * Real.log (Fintype.card (X (m.ix j)))) m.W.U (𝓝 X.rate) :=
    Tendsto.comp hX.hasRate m.follows
  refine le_of_tendsto_of_tendsto' (tends_fee m hm p q d t)
    (hw.mul ((((((hu.div_const 2).mul_const (a^2+b^2)).div_const (2*h)).sub_const t).div hw
      hh.ne').rexp)) ?_
  intro j
  exact signed_tail (c _) a b _ _ t hh (d.bin _)

end Figure

/-! ## Basic laws -/

open Figure
variable {Y : ThermalReg s.thermalScale}

lemma pt_call_eq (hm : m.OK) {p p' : Figure s X} {q q' : Figure s Y}
    (h : call (p.lat m) (p'.lat m) = call (q.lat m) (q'.lat m)) :
    call (p.pt m) (p'.pt m) = call (q.pt m) (q'.pt m) := by
  funext r
  apply (HeightGroup.strictMono_liftH (H := RealGerm m.W.U)).injective
  rw [lift_call m hm, lift_call m hm, h]

lemma pt_cell (hm : m.OK) {p : Figure s X} {x : Cell m.W (m.post X)} :
    p.pt m = x.point ↔ p.lat m = x.val := by
  rw [← p.val_pt m hm]
  exact ⟨fun e => by rw [e], Component.ext⟩

lemma pt_cell_run [HasCellAction] (hm : m.OK) {p : Figure s X} {q : Figure s Y}
    {x : Cell m.W (m.post X)} {e : m.post X ⇝ m.post Y}
    (h : p.pt m = x.point) (k : q.lat m = e.act (p.lat m)) :
    q.pt m = (run e x).point := by
  rw [pt_cell m hm, k, Cell.run_val, (pt_cell m hm).mp h]

theorem Model.OK.basic [Frames] [HasInterchange] [HasCellAction] (hm : m.OK) : Basic m where
  vol_pt := pt_vol m hm
  call_prod_right _ _ _ := pt_call_eq m hm (Series.call_prod_right ..)
  call_prod_left _ _ _ := pt_call_eq m hm (Series.call_prod_left ..)
  call_relabel _ _ _ := pt_call_eq m hm (Series.call_relabel ..)
  call_wing _ _ _ := pt_call_eq m hm (Series.call_wing ..)
  pt_relabel_refl _ := rfl
  pt_relabel_trans _ _ _ := rfl
  pt_relabel_prod _ _ _ _ := rfl
  pt_swap _ _ := pt_eq m hm (Series.lat_swap ..)
  pt_assoc _ _ _ := pt_eq m hm (Series.lat_assoc ..)
  pt_signed_le _ c d _ _ h :=
    pt_eq m hm (congrArg (·.lat m) (Series.signed_le c d h))
  pt_wing_signed _ _ _ _ := pt_eq m hm (Series.lat_wing_signed ..)
  pt_relabel_signed _ _ c d e _ _ h :=
    pt_eq m hm (Series.lat_relabel_signed m c d e (fun k => (h.not_gt k).elim))
  exists_signed_relabel _ _ c d h := by
    choose e he using fun i => walsh_reindex (c i) (d i) (h i)
    exact ⟨e, fun _ _ => pt_eq m hm (Series.lat_relabel_signed m c d e (fun _ => he))⟩
  pt_prod_signed _ _ _ _ _ _ := pt_eq m hm (Series.lat_prod_signed ..)
  pt_signed_diag _ _ _ := pt_eq m hm (Series.lat_diag ..)
  pt_signed_zero hX h c a b := by
    apply eq_of_call_zero
    · rw [pt_vol m hm, vol_spaceO]
    simpa [h] using call_decay m hm hX c a b (t := 0) le_rfl
  call_signed_decay := call_decay m hm
  pt_wire_zero := pt_wire_zero m hm
  small_wire _ _ := by
    rw [val_pt _ _ hm]
    exact Series.small_wire ..
  pt_cell_prod hx hy := (pt_cell m hm).mpr
    (Series.lat_cell_prod ((pt_cell m hm).mp hx) ((pt_cell m hm).mp hy))
  pt_cell_relabel hx _ := pt_cell_run m hm hx (Series.lat_relabel ..)
  pt_cell_wing hx _ := pt_cell_run m hm hx (Series.lat_wing ..)
  pt_cell_prod_wing hx _ := pt_cell_run m hm hx (Series.lat_prod_wing ..)
