/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/TensorProduct.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Subquotient
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Cell

set_option linter.all false -- as in the upstream build

section

/-!
# Shifted lattice bound for tensors

A common sub-presentation, so even a **one-sided** volume
bound on the product suffices to control gaps. Calls between tensors
are bounded by the sum of calls. These bounds are enough for metric
component membership, before knowing isometry with one input fixed.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [Sound]

namespace Rep

lemma lit_prodR {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}
    (h : p.Lit p' 1) (k : q.Lit q' 1) :
    (p.prodR q).Lit (p'.prodR q') 1 := by
  change (p.prod q).Lit (p'.prod q') 1
  simpa using! h.prod k

omit [Sound] in
private lemma dial (a b t : ℝ) (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    dilation t a X ⊗ₖ dilation t b Y = dilation t (a+b) (X × Y) := by
  simp only [dilation, smul_kronecker, kronecker_smul, smul_smul,
    one_kronecker_one, add_div, Real.exp_add, Complex.ofReal_mul]
  rw [mul_comm]

private lemma lit_reverse (p : Rep W d X) (a : ℝ) :
    (p.shift a).Lit p (fun i => dilation (W.t i) (-a) _) := by
  rw [shift, push_lit]
  simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p

lemma lit_shift_prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) (a b : ℝ) :
    ((p.shift a).prodR (q.shift b)).Lit ((p.prodR q).shift (a+b)) 1 := by
  have h : ((p.shift a).prodR (q.shift b)).Lit (p.prodR q)
      (fun i => dilation (W.t i) (-a + -b) _) := by
    simpa only [dial] using! (lit_reverse p a).prod (lit_reverse q b)
  have k := (lit_push (p.prodR q) _ _
    (fun i => Surj.dilation (W.t i) (a+b) _)).comp h
  simpa only [dilation_comp, ← neg_add, neg_add_cancel, dilation_zero] using! k

variable [HasInterchange]

lemma le_vol_prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) :
    ShiftedLattice.vol p.lat + ShiftedLattice.vol q.lat ≤ ShiftedLattice.vol (p.prodR q).lat := by
  rw [vol_lat,vol_lat,vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      p.vol + q.vol ≤ ((p.prod q).rescale (Pace.fits_of_eq h)).vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa only [cross_reg] using! le_vol_prod p q

lemma call_prodR_le (p : Rep W R.bulk R) (q : Rep W S.bulk S)
    {p' : Rep W R.bulk R} {q' : Rep W S.bulk S}
    (h : p'.Accurate q') (a b : ℝ) :
    ShiftedLattice.call (p.prodR q).lat (p'.prodR q').lat (a+b) ≤
      ShiftedLattice.call p.lat p'.lat a + ShiftedLattice.call q.lat q'.lat b := by
  simp only [ShiftedLattice.call, ShiftedLattice.gap_eq_inf]
  rw [h.vol_prodR, sub_add_sub_comm]
  apply sub_le_sub_left
  rw [← shift_lat, ← shift_lat, ← shift_lat,
    ← Lat.guardAlong_one p'.lat, ← Lat.guardAlong_one q'.lat,
    ← guardAlong_lat, ← guardAlong_lat]
  apply le_trans (le_vol_prodR ..)
  refine ShiftedLattice.vol_mono (le_inf ?_ ?_)
  · exact (lit_prodR (guardAlong_lit_left ..) (guardAlong_lit_left ..)).lat_le
  · exact ((lit_prodR (guardAlong_lit_right ..) (guardAlong_lit_right ..)).post
      (lit_shift_prodR ..)).lat_le
end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

/-!
# Cell tensoring
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

namespace Rep

variable {R S : Reg ι}

lemma Small.prodR {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (h : p.Small) (k : q.Small) : (p.prodR q).Small :=
  (h.prod k).rescale _

lemma Small.accurate [HasInterchange] {p : Rep W d X} {q : Rep W e Y}
    (h : p.Small) (k : q.Small) : p.Accurate q := by
  obtain ⟨_,_,ha,hm,h⟩ := h
  obtain ⟨_,_,hb,hn,k⟩ := k
  exact accurate_small p q ha hm h hb hn k

variable [Sound] [HasInterchange]

lemma Small.prod_push {p : Rep W d X} {q : Rep W e Y}
    (h : p.Small) (k : q.Small) (hy : DimFits W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i)) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  obtain ⟨N,hn,r⟩ := split_surj M hm
  have s := h.pull Z N hn
  exact prod_push_aux p q hy Z M hm N hn r (h.accurate k) (s.accurate k)
    ((h.guardAlong s M).accurate k) ((h.merge s M).accurate k)

variable {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}

omit [HasInterchange] in
lemma prodR_origin (W : Env ι) (R S : Reg ι) :
    ((origin W R).prodR (origin W S)).lat = Presentation.origin W (R.prod S) :=
  eq_track (fun _ => PP.track_wires 0)

open Set MeasureTheory in
lemma thin_prodR (a : p'.Accurate q') (h : Thin p.lat p'.lat) (k : Thin q.lat q'.lat) :
    Thin (p.prodR q).lat (p'.prodR q').lat := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := k
  refine ⟨fun s => f (1/2*s) + g (1/2*s), ?_, ?_⟩
  · have sc (f : ℝ → ℝ) (h : IntegrableOn f (Ioi 0)) :
        IntegrableOn (fun s => f (1/2*s)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num)).mpr (by rwa [mul_zero])
    exact (sc f hf).add (sc g hg)
  · intro s hs
    have h := call_prodR_le p q a (1/2*s) (1/2*s)
    rw [show 1/2*s + 1/2*s = s by ring] at h
    rw [map_add]
    exact h.trans (add_le_add (bf _ (by positivity)) (bg _ (by positivity)))

lemma same_prodR (a : p.Accurate q) (b : p'.Accurate q')
    (h : Same p.lat p'.lat) (k : Same q.lat q'.lat) :
    Same (p.prodR q).lat (p'.prodR q').lat :=
  ⟨thin_prodR b h.1 k.1,thin_prodR a h.2 k.2⟩

end Rep

variable [Sound] [HasInterchange] {R S T : ThermalReg W.thermalScale}

namespace Cell

variable {x x' : Cell W R} {y : Cell W S}

lemma tensor_exists (x : Cell W R) (y : Cell W S) :
    ∃ z : Cell W (R.prod S), ∀ {p : Rep W R.bulk R} {q : Rep W S.bulk S},
      p.Accurate q → p.lat = x.val → q.lat = y.val → z.val = (p.prodR q).lat := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  have a := hp.accurate hq
  refine ⟨⟨⟨(p.prodR q).lat,?_⟩, (hp.prodR hq).lat⟩,
    fun {_ _} b h k => Rep.prodR_congr a b (ex.trans h.symm) (ey.trans k.symm)⟩
  rw [← Rep.prodR_origin]
  apply Rep.same_prodR ((Rep.small_origin ..).accurate (Rep.small_origin ..)) a
  · rw [ex]; exact x.same
  · rw [ey]; exact y.same

/-- Tensor cells. -/
def tensor (x : Cell W R) (y : Cell W S) : Cell W (R.prod S) :=
  (tensor_exists x y).choose

lemma tensor_val_accurate {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (a : p.Accurate q) (ex : p.lat = x.val) (ey : q.lat = y.val) :
    (x.tensor y).val = (p.prodR q).lat :=
  (tensor_exists x y).choose_spec a ex ey

lemma tensor_val {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (hp : p.Small) (hq : q.Small) (ex : p.lat = x.val) (ey : q.lat = y.val) :
    (x.tensor y).val = (p.prodR q).lat :=
  tensor_val_accurate (hp.accurate hq) ex ey

lemma cellO_tensor_cellO (W : Env ι) (R S : ThermalReg W.thermalScale) :
    (cellO W R).tensor (cellO W S) = cellO W (R.prod S) := by
  apply ext
  rw [tensor_val (Rep.small_origin ..) (Rep.small_origin ..) rfl rfl]
  exact Rep.prodR_origin ..

variable (x x' y)

lemma vol_tensor : vol (x.tensor y) = vol x + vol y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  rw [← liftH_inj (H := RealGerm W.U), map_add, liftH_vol, liftH_vol, liftH_vol,
    tensor_val hp hq ex ey, (hp.accurate hq).vol_prodR, ex, ey]

lemma shift_tensor (s : ℝ) :
    (shift x s).tensor y = shift (x.tensor y) s := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_shift, tensor_val hp hq ex ey, tensor_val (hp.shift s) hq _ ey]
  · exact Rep.prodR_shift ..
  · rw [Rep.shift_lat, ex, val_shift]

lemma inf_tensor :
    (x ⊓ x').tensor y = x.tensor y ⊓ x'.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨p',hp',ex'⟩ := x'.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_inf, tensor_val hp hq ex ey, tensor_val hp' hq ex' ey,
    tensor_val (hp.guardAlong hp' 1) hq _ ey]
  · exact Rep.prodR_inf ..
  · rw [Rep.guardAlong_lat, ex, ex', Lat.guardAlong_one, val_inf]

lemma sup_tensor :
    (x ⊔ x').tensor y = x.tensor y ⊔ x'.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨p',hp',ex'⟩ := x'.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_sup, tensor_val hp hq ex ey, tensor_val hp' hq ex' ey,
    tensor_val (hp.merge hp' 1) hq _ ey]
  · exact Rep.prodR_sup p p' q (hp.accurate hq) (hp'.accurate hq)
      ((hp.guardAlong hp' 1).accurate hq) ((hp.merge hp' 1).accurate hq)
  · rw [Rep.merge_lat, ex, ex', Lat.merge_one, val_sup]
