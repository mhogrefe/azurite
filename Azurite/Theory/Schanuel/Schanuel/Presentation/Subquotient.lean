/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Subquotient.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.LiteralProduct
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Radius
public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorBound
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Lattice

set_option linter.all false -- as in the upstream build

section

/-!
# Presentation equivalence by layout and output permutations
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PP

variable {A B C : Type}

/-- Equivalence of solution spaces by permuting ports and outputs. -/
def Track (p : PP A) (q : PP B) (e : A ≃ B) : Prop :=
  ∃ σ : p.portLayout.port ≃ q.portLayout.port,
    p.portLayout.net.Local q.portLayout.net σ ∧
    ∀ v x, p.Sol v x ↔ q.Sol (v ∘ σ.symm) (x ∘ e.symm)

lemma Track.trans {p : PP A} {q : PP B} {r : PP C} {e : A ≃ B} {f : B ≃ C}
    (h : Track p q e) (k : Track q r f) : Track p r (e.trans f) := by
  obtain ⟨σ,hσ,hs⟩ := h
  obtain ⟨τ,hτ,ks⟩ := k
  exact ⟨σ.trans τ, hτ.comp hσ, fun v x => (hs v x).trans (ks _ _)⟩

lemma Track.symm {p : PP A} {q : PP B} {e : A ≃ B}
    (h : Track p q e) : Track q p e.symm := by
  obtain ⟨σ,hσ,hs⟩ := h
  exact ⟨σ.symm, hσ.symm, fun v x => by rw [hs]; simp [Function.comp_def]⟩

variable [Fintype A] [Fintype B] [Fintype C]

lemma track_swap (p : PP A) (q : PP B) : Track (p.prod q) (q.prod p) (.prodComm A B) :=
  ⟨.prodComm .., fun _ _ _ h => ⟨h.2,h.1⟩, sol_prod_swap p q⟩

lemma track_assoc (p : PP A) (q : PP B) (r : PP C) :
    Track ((p.prod q).prod r) (p.prod (q.prod r)) (.prodAssoc A B C) :=
  ⟨.prodAssoc .., fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩, sol_prod_assoc p q r⟩

lemma track_gens (g : Gen A) (k : Gen B) :
    Track (g.pp.prod k.pp) (g.prod k).pp (.refl _) :=
  ⟨.refl _, fun _ _ _ => id,
    fun v x => (sol_prod_gens g k v x).trans (sol_pp ..).symm⟩

lemma track_unit_right (p : PP A) (y : ℝ) :
    Track (p.prod (wire y Unit)) p (.prodPUnit A) := by
  refine ⟨.prodPUnit _, fun _ _ _ h => h.1, fun v x => ?_⟩
  rw [sol_prod_wire_right]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma track_unit_left (p : PP A) (y : ℝ) :
    Track ((wire y Unit).prod p) p (.punitProd A) :=
  (track_swap _ _).trans (track_unit_right p y)

lemma track_pulse [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {L : Layout ℝ A} {K : Layout ℝ B}
    (e : A ≃ B) (h : L.Local K e) :
    Track (Gen.pulse L).pp (Gen.pulse K).pp e := by
  refine ⟨e,h,fun v x => ?_⟩
  rw [sol_pp, sol_pp]
  change (1 : Matrix A A ℂ) *ᵥ v = x ↔
    (1 : Matrix B B ℂ) *ᵥ (v ∘ e.symm) = x ∘ e.symm
  rw [one_mulVec, one_mulVec]
  exact (e.symm.surjective.injective_comp_right).eq_iff.symm

lemma track_wires [Nonempty A] [Nonempty B] (y : ℝ) :
    Track ((wire y A).prod (wire y B)) (wire y (A × B)) (.refl _) := by
  unfold wire
  rw [Gen.wire_pulse, Gen.wire_pulse, Gen.wire_pulse]
  suffices Track ((Gen.pulse (.atom y A)).prod (Gen.pulse (.atom y B))).pp
      (Gen.pulse (.atom y (A × B))).pp (.refl _) from (track_gens ..).trans this
  rw [Gen.pulse_prod]
  exact track_pulse _ (fun _ _ _ h hy => Prod.ext (h.1 hy) (h.2 hy))

end PP

namespace Rep

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y : Frame ι}

lemma lit_track {p : Rep W d X} {q : Rep W d Y} {e : ∀ i, X i ≃ Y i}
    (h : ∀ i, (p.pp i).Track (q.pp i) (e i)) :
    p.Lit q (fun i => (e i).pmat ℂ) := by
  choose σ hl ht using h
  refine lit_of_solution σ hl ?_
  intro i v x hx
  rw [Equiv.pmat_mulVec]
  exact (ht i v x).mp hx
end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-!
# Volume-accurate pairs

The tensor-product volume Law; and its application to arrows.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation


/-- A frame has bounded dimension at the scale. -/
def DimFits {ι : Type} (W : Env ι) (d : Bulk ι) (X : Frame ι) : Prop :=
  ∃ x, Tendsto (fun i => X.dim i / d i) W.U (𝓝 x)

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

lemma DimFits.reg (W : Env ι) (R : Reg ι) : DimFits W R.bulk R :=
  W.fits_refl R.bulk

namespace Rep

def density (p : Rep W d X) (i : ι) : ℝ :=
  (p.pp i).total (W.bell i) / d i

/-- The intensive volume with an extra factor: relative dimension
of a different frame at its scale. -/
def cross (p : Rep W d X) (e : Bulk ι) (Y : Frame ι) : RealGerm W.U :=
  trim W.U (fun i => (Y.dim i / e i) * p.density i)

lemma cross_reg (p : Rep W d X) (R : Reg ι) : p.cross R.bulk R = p.vol := by
  simp [cross, div_self (R.dim_pos _).ne']
  rfl

/-- A pair whose tensor-product volume equals the expected one. -/
def Accurate (p : Rep W d X) (q : Rep W e Y) : Prop :=
  (p.prod q).vol = p.cross e Y + q.cross d X

lemma cross_congr {p p' : Rep W d X} (hy : DimFits W e Y) (h : p.vol = p'.vol) :
    p.cross e Y = p'.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U p.density = trim W.U p'.density := h
  rw [trim_eq_iff] at h
  rw [cross, cross, trim_eq_iff]
  simpa only [mul_sub, mul_zero] using ha.mul h

lemma cross_defect [Sound] (p : Rep W d X) (r : Rep W d Z)
    (hy : DimFits W e Y) (M : Mats Z X) :
    (p.merge r M).cross e Y + (p.guardAlong r M).cross e Y =
      p.cross e Y + r.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U (p.merge r M).density + trim W.U (p.guardAlong r M).density =
      trim W.U p.density + trim W.U r.density :=
    Sound.valid.defect ..
  rw [← trim_add, ← trim_add, trim_eq_iff] at h
  unfold cross
  rw [← trim_add, ← trim_add, trim_eq_iff]
  simpa only [mul_sub, mul_add, mul_zero] using ha.mul h

lemma defect_vol (p : Rep W d X) (q : Rep W e Y) :
    trim W.U (fun i => TensorBound.defect (W.bell i) (p.pp i) (q.pp i) / (d i * e i)) =
    (p.prod q).vol - (p.cross e Y + q.cross d X) := by
  rw [vol, cross, cross, ← trim_add, ← trim_sub]
  apply congrArg (trim _)
  ext i
  simp only [prod_pp, Bulk.mul_apply, density, TensorBound.defect]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (e i), sub_div, sub_div,
    sub_add_eq_sub_sub]
  rfl

private lemma trim_nonpos_aux {p d' e' k : ι → ℝ} {C : ℝ}
    (hd : W.Mild (fun i => d' i / d i))
    (he : W.Mild (fun i => e' i / e i))
    (hk : W.Mild (fun i => k i / W.eps i)) (hc : 0 ≤ C)
    (h : ∀ᶠ i in W.U, 0 ≤ d' i ∧ 0 ≤ e' i ∧
      p i ≤ C * k i * d' i * e' i / (d i * e i)) :
    trim W.U p ≤ 0 := by
  have hd₁ := hd.max (W.mild_const 0)
  have he₁ := he.max (W.mild_const 0)
  have hk₁ := hk.const_mul hc
  have t := (((hk₁.mul hd₁ (fun _ => le_max_right ..)).mul he₁
    (fun _ => le_max_right ..)).max (W.mild_const 0)).tendsto (fun _ => le_max_right ..)
  rw [← trim_zero t]
  apply trim_mono
  filter_upwards [h] with i hi
  rw [max_eq_left (div_nonneg hi.1 (d.pos i).le), max_eq_left (div_nonneg hi.2.1 (e.pos i).le)]
  refine hi.2.2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) (W.eps_pos i).le)
  apply le_of_eq
  rw [← mul_assoc, ← mul_assoc, mul_left_comm (W.eps i) C,
    mul_div_cancel₀ _ (W.eps_pos i).ne']
  ring

private lemma pair_mild (p : Rep W d X) (q : Rep W e Y) :
    W.Mild (fun i => ((W.bell i).t + (p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simp only [add_div]
  exact Pace.Mild.add (Pace.Mild.add ((W.mild_const 1).of_le
    (fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i))) p.rad) q.rad

variable [HasInterchange]

lemma le_vol_prod (p : Rep W d X) (q : Rep W e Y) :
    p.cross e Y + q.cross d X ≤ (p.prod q).vol := by
  rw [← sub_nonneg, ← defect_vol, ← neg_nonpos, ← trim_neg]
  obtain ⟨C,h⟩ := HasInterchange.bounds
  refine trim_nonpos_aux p.size q.size (pair_mild p q) h.nonneg (.of_forall fun i =>
    ⟨(p.pp i).size_nonneg, (q.pp i).size_nonneg, ?_⟩)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (h.lower ..) (mul_pos (d.pos i) (e.pos i)).le

lemma accurate_small (p : Rep W d X) (q : Rep W e Y)
    {a b m n : ι → ℝ}
    (ha : W.Mild (fun i => a i / W.eps i)) (hm : W.Mild (fun i => m i / d i))
    (hp : ∀ᶠ i in W.U, (p.pp i).gen.Small (a i) (m i))
    (hb : W.Mild (fun i => b i / W.eps i)) (hn : W.Mild (fun i => n i / e i))
    (hq : ∀ᶠ i in W.U, (q.pp i).gen.Small (b i) (n i)) : p.Accurate q := by

  refine le_antisymm ?_ (le_vol_prod p q)
  rw [← sub_nonpos, ← defect_vol]
  obtain ⟨C,h⟩ := HasInterchange.bounds
  have hk := ((pair_mild p q).add ha).add hb
  simp only [← add_div] at hk
  refine trim_nonpos_aux hm hn hk h.nonneg ?_
  filter_upwards [hp,hq] with i s t
  exact ⟨s.size_nonneg,t.size_nonneg,div_le_div_of_nonneg_right
    (h.upper _ _ _ s t) (mul_pos (d.pos i) (e.pos i)).le⟩

lemma accurate_gen_left (g : ∀ i, Gen (X i)) {hs hr} (q : Rep W e Y) :
    (ofGen (d := d) X g hs hr).Accurate q := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [HasInterchange.exact_left]

lemma accurate_gen_right (p : Rep W d X) (g : ∀ i, Gen (Y i)) {hs hr} :
    p.Accurate (ofGen (d := e) Y g hs hr) := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [HasInterchange.exact_right]

variable [Sound]

/-- Arrows out of a pair with expected volume tensor to arrows. -/
lemma prod_lat_arrow {p : Rep W d X} {q : Rep W e Y} {r : Rep W d Z} {s : Rep W e T}
    {M : Mats Z X} {N : Mats T Y} (ha : p.Accurate q)
    (hx : DimFits W d X) (hy : DimFits W e Y)
    (h : p.lat.Arrow r.lat M) (k : q.lat.Arrow s.lat N) :
    (p.prod q).lat.Arrow (r.prod s).lat (fun i => M i ⊗ₖ N i) := by
  obtain ⟨t,h₁,h₂,hv⟩ := (lat_arrow.mp h).shrink
  obtain ⟨u,k₁,k₂,kv⟩ := (lat_arrow.mp k).shrink
  refine lat_arrow.mpr (Arrow.of_shrink ?_ (h₂.prod k₂) ?_)
  · simpa using! h₁.prod k₁
  · rw [ha, ← cross_congr hy hv, ← cross_congr hx kv]
    exact le_vol_prod ..

lemma prod_lat_congr {p r : Rep W d X} {q s : Rep W e Y}
    (a : p.Accurate q) (b : r.Accurate s) (hx : DimFits W d X) (hy : DimFits W e Y)
    (h : p.lat = r.lat) (k : q.lat = s.lat) :
    (p.prod q).lat = (r.prod s).lat := by
  apply le_antisymm
  · have h₁ : p.lat.Arrow r.lat 1 := h.le
    have k₁ : q.lat.Arrow s.lat 1 := k.le
    simpa using! prod_lat_arrow a hx hy h₁ k₁
  · have h₁ : r.lat.Arrow p.lat 1 := h.ge
    have k₁ : s.lat.Arrow q.lat 1 := k.ge
    simpa using! prod_lat_arrow b hx hy h₁ k₁
end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

/-!
# Tensoring preserves subquotients

On volume-accurate pairs, tensoring preserves pulls and pushes (hence
merging too). More precisely, see hypotheses below. We work in the
left slot; symmetry follows from `lit_swap`.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [Sound]

namespace Rep

lemma prod_pull (p : Rep W d Z) (q : Rep W e Y)
    (X : Frame ι) (M : Mats Z X) (h : ∀ i, Inj (M i))
    (k : ∀ i, Inj (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ))) :
    ((p.pull X M h).prod q).lat =
    (p.prod q).lat.pull (X.prod Y) _ k := by
  apply eq_of_forall_le_iff
  intro x
  obtain ⟨r,rfl⟩ := x.exists_rep
  constructor
  · intro h
    rw [Lat.le_pull]
    exact (((p.pull_lit ..).prod_left q).lat_arrow).pre h
  · rw [Lat.le_pull, lat_arrow]
    intro h
    obtain ⟨s,sr,h,v⟩ := h.shrink
    refine lat_le.mpr (Arrow.of_shrink sr ?_ v.ge)
    rw [lit_pull_prod]
    simpa

lemma prod_guard (p : Rep W d X) (s : Rep W d Z) (q : Rep W e Y)
    (M : Mats Z X) :
    ((p.guardAlong s M).prod q).lat =
    (p.prod q).lat.guardAlong (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  rw [← guardAlong_lat]
  have e (u : Rep W (d*e) (X.prod Y)) :
      u.Lit ((p.guardAlong s M).prod q) 1 ↔
      u.Lit ((p.prod q).guardAlong (s.prod q) (fun i => M i ⊗ₖ 1)) 1 := by
    rw [lit_guard_prod, lit_guardAlong]
  exact le_antisymm ((e _).mp (lit_one _)).lat_le ((e _).mpr (lit_one _)).lat_le

lemma prod_merge (p : Rep W d X) (s : Rep W d Z) (q : Rep W e Y)
    (hy : DimFits W e Y) (M : Mats Z X)
    (a : p.Accurate q) (b : s.Accurate q)
    (g : (p.guardAlong s M).Accurate q) (m : (p.merge s M).Accurate q) :
    ((p.merge s M).prod q).lat =
    (p.prod q).lat.merge (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  symm
  apply ShiftedLattice.eq_of_le_of_vol
  · rw [Lat.merge_le]
    refine ⟨((lit_merge_left ..).prod_left q).lat_arrow, ?_⟩
    simpa using! ((lit_merge_right p s M).prod_left q).lat_arrow

  · rw [eq_sub_of_add_eq (Lat.defect ..), ← prod_guard]
    rw [le_sub_iff_add_le, vol_lat, vol_lat, vol_lat, vol_lat,
      m, g, a, b, add_add_add_comm, cross_defect p s hy,
      add_comm (q.cross d Z), add_add_add_comm]

end Rep

lemma Lat.push_via_merge (x : Lat W d X) (Z : Frame ι)
    (M : Mats Z X) (hm : ∀ i, Surj (M i))
    (N : Mats X Z) (hn : ∀ i, Inj (N i))
    (h : ∀ i, M i * N i = 1) :
    x.push Z M hm = x.merge (x.pull Z N hn) M := by
  apply eq_of_forall_ge_iff
  intro y
  rw [push_le, merge_le, iff_self_and]
  intro a
  simpa only [h] using! a.comp (x.pull_arrow Z N hn)

omit [Sound] in
lemma split_surj (M : Mats Z X) (h : ∀ i, Surj (M i)) :
    ∃ N : Mats X Z, (∀ i, Inj (N i)) ∧ ∀ i, M i * N i = 1 := by
  choose v hv using fun i j => h i (Pi.single j 1)
  let N : Mats X Z := fun i => .of (fun x z => v i z x)
  have e i : M i * N i = 1 := by
    ext z j
    refine (congrFun (hv i j) z).trans ?_
    simp [Matrix.one_apply, Pi.single_apply]
  refine ⟨N, ?_,e⟩
  intro i a b hab
  replace hab := congrArg (M i *ᵥ ·) hab
  simpa [mulVec_mulVec,e] using hab

namespace Rep

lemma prod_push_aux (p : Rep W d X) (q : Rep W e Y) (hy : DimFits W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i))
    (N : Mats X Z) (hn : ∀ i, Inj (N i)) (h : ∀ i, M i * N i = 1)
    (a : p.Accurate q)
    (b : (p.pull Z N hn).Accurate q)
    (g : (p.guardAlong (p.pull Z N hn) M).Accurate q)
    (m : (p.merge (p.pull Z N hn) M).Accurate q) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  have hi i : Inj (N i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) :=
    (hn i).kron (fun _ _ => by rw [one_mulVec, one_mulVec]; exact id)
  rw [Lat.push_via_merge _ _ _ _ _ hi (by intro i; simp [← mul_kronecker_mul, h]),
    ← prod_pull (h := hn), ← prod_merge _ _ _ hy _ a b g m]
  have l₁ : (p.push Z M hm).Lit (p.merge (p.pull Z N hn) M) 1 := by
    rw [push_lit]
    simpa using lit_merge_left p (p.pull Z N hn) M
  have l₂ : (p.merge (p.pull Z N hn) M).Lit (p.push Z M hm) 1 := by
    rw [merge_lit]
    exact ⟨by simpa using lit_push p Z M hm,
      by simpa [h] using! (lit_push p Z M hm).comp (pull_lit p Z N hn)⟩

  apply le_antisymm
  · simpa using! (l₁.prod_left q).lat_arrow
  · simpa using! (l₂.prod_left q).lat_arrow

lemma prod_shift (p : Rep W d X) (q : Rep W e Y) (c : ℝ) :
    ((p.shift c).prod q).lat = ShiftedLattice.shift (p.prod q).lat c := by
  rw [Lat.shift_eq]
  let I : Mats (X.prod Y) (X.prod Y) := fun i => dilation (W.t i) (-c) _
  have fwd : p.Lit (p.shift c) (fun i => dilation (W.t i) c _) := p.lit_push ..
  have bwd : (p.shift c).Lit p (fun i => dilation (W.t i) (-c) _) := by
    rw [shift, push_lit]
    simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p
  have e a i :
      dilation (W.t i) a (X i) ⊗ₖ (1 : Matrix (Y i) _ ℂ) =
      dilation (W.t i) a ((X.prod Y) i) := by
    simp [dilation, smul_kronecker]
  refine le_antisymm ?_ (Lat.push_le.mpr ?_)
  · have b : ((p.shift c).prod q).lat.Arrow (p.prod q).lat I := by
      simpa only [e] using (bwd.prod_left q).lat_arrow
    simpa only [I, dilation_comp, neg_add_cancel, dilation_zero] using!
      ((p.prod q).lat.arrow_push _ _ (fun i => Surj.dilation (W.t i) c _)).comp b
  · simpa only [e] using (fwd.prod_left q).lat_arrow

lemma push_track {p : Rep W d X} {q : Rep W d Y} {e : ∀ i, X i ≃ Y i}
    (h : ∀ i, (p.pp i).Track (q.pp i) (e i))
    (s : ∀ i, Surj ((e i).pmat ℂ)) :
    p.lat.push Y _ s = q.lat := by
  refine le_antisymm (Lat.push_le.mpr (lit_track h).lat_arrow) ?_
  simpa using! (p.lat.arrow_push Y _ s).comp (lit_track (fun i => (h i).symm)).lat_arrow

lemma eq_track {p q : Rep W d X}
    (h : ∀ i, (p.pp i).Track (q.pp i) (.refl _)) : p.lat = q.lat := by
  apply le_antisymm
  · simpa using! (lit_track h).lat_arrow
  · simpa using! (lit_track (fun i => (h i).symm)).lat_arrow

/-- At register scales, convenience spelling `prodR` (with
`(R.prod S).bulk` instead of `R.bulk * S.bulk`). -/
@[implicit_reducible]
def prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) :
    Rep W (R.prod S).bulk (R.prod S) :=
  (p.prod q).rescale (Pace.fits_of_eq (R.bulk_prod S).symm)

lemma prodR_congr [HasInterchange]
    {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}
    (a : p.Accurate q) (b : p'.Accurate q')
    (h : p.lat = p'.lat) (k : q.lat = q'.lat) :
    (p.prodR q).lat = (p'.prodR q').lat := by
  simp only [prodR, rescale_lat]
  rw [prod_lat_congr a b (.reg ..) (.reg ..) h k]

lemma Accurate.vol_prodR {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (a : p.Accurate q) :
    ShiftedLattice.vol (p.prodR q).lat = ShiftedLattice.vol p.lat + ShiftedLattice.vol q.lat := by
  rw [vol_lat, vol_lat, vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      ((p.prod q).rescale (Pace.fits_of_eq h)).vol = p.vol + q.vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  exact a.trans (by rw [cross_reg, cross_reg])

lemma prodR_inf (p p' : Rep W R.bulk R) (q : Rep W S.bulk S) :
    ((p.guardAlong p' 1).prodR q).lat = (p.prodR q).lat ⊓ (p'.prodR q).lat := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.guardAlong p' 1).prod q).rescale r).lat =
        ((p.prod q).rescale r).lat ⊓ ((p'.prod q).rescale r).lat from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa using! prod_guard p p' q 1

lemma prodR_shift (p : Rep W R.bulk R) (q : Rep W S.bulk S) (c : ℝ) :
    ((p.shift c).prodR q).lat = ShiftedLattice.shift (p.prodR q).lat c := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.shift c).prod q).rescale r).lat = ShiftedLattice.shift ((p.prod q).rescale r).lat c from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  exact prod_shift p q c

lemma prodR_sup (p p' : Rep W R.bulk R) (q : Rep W S.bulk S)
    (a : p.Accurate q) (b : p'.Accurate q)
    (g : (p.guardAlong p' 1).Accurate q) (m : (p.merge p' 1).Accurate q) :
    ((p.merge p' 1).prodR q).lat = (p.prodR q).lat ⊔ (p'.prodR q).lat := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.merge p' 1).prod q).rescale r).lat =
        ((p.prod q).rescale r).lat ⊔ ((p'.prod q).rescale r).lat from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa using! prod_merge p p' q (.reg ..) 1 a b g m
