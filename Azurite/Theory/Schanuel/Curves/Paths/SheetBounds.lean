/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Paths/SheetBounds.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Deep.Lisse.EtGalois
public import Azurite.Theory.Schanuel.Curves.Paths.Sheets
import Azurite.Theory.Schanuel.Curves.RCost.SplitDiagonal
import Azurite.Theory.Schanuel.Curves.RCost.Split
import Azurite.Theory.Schanuel.Curves.Cover.BaseChange
public import Azurite.Theory.Schanuel.Curves.Paths.ArithmeticBridge

set_option linter.all false -- as in the upstream build

section

/-!
# Arithmetic covers attached to finite path labels

Realize two fiber systems via arithmetic monodromy, extending labels
to all points and embeddings. This part does not require degree estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open Set Function Topology Matrix
open ArithmeticBridge Series

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'' : k →+* ℂ}

structure Arrow (x : Sol ι A) (y : Sol ι' A) where
  σ : Gal(ℂ/ℚ)
  mid : Sol ι' A
  conj : Sol.Conj σ x mid
  p : ProPath mid y

variable {x : Sol ι A} {y : Sol ι' A} {z : Sol ι'' A}

def Arrow.act (f : Arrow x y) (B : FinEt k A) : B.Fiber x ≃ B.Fiber y :=
  (Sol.conj f.σ f.conj).trans (B.tr f.p)

variable {α : Type} [Finite α] [DecidableEq α]

abbrev GroupMat (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) :=
  GL (Word α n) (ZMod m)

variable (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    (b'' : PathBasis (Sol ι'' A) α)

def mat (f : Arrow x y) : GroupMat α n m :=
  labelGL (b'.proLabel (ZMod m) n f.p) *
    GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) x (a.extend ι') f.mid f.σ)

variable [SmoothCurve k A] [ProGalois]

def thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) : Arrow x z :=
  ⟨_, w, f.conj.trans hw, (ProPath.gal g.σ hw g.conj f.p).trans g.p⟩

lemma act_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) (B) (u : B.Fiber x) :
    (thenArrow f g w hw).act B u = g.act B (f.act B u) := by
  change B.tr ((ProPath.gal g.σ hw g.conj f.p).trans g.p)
      (Sol.conj g.σ hw (Sol.conj f.σ f.conj u)) = _
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
  rfl

lemma mat_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) :
    mat a n m b b'' (thenArrow f g w hw) = mat a n m b' b'' g * mat a n m b b' f := by
  have e := a.conj_extend g.conj.base
  have tr := b'.mod_galMatrix_transport n b'' m e (ProPath.galRel g.σ hw g.conj f.p)
  simp only [mat, thenArrow, PathBasis.proLabel_trans]
  rw [b.galMatrix_mul n b' b'' (a.conj_extend f.conj.base) f.conj e hw,
    map_mul, map_mul, mul_assoc, ← mul_assoc _ _ (GeneralLinearGroup.map _ (b.galMatrix ..)), ← tr]
  simp only [mul_assoc]

variable [NumberField k]

omit [ProGalois] in
lemma conjugate (ι ι' : k →+* ℂ) : ∃ σ : Gal(ℂ/ℚ), ∀ t, σ (ι t) = ι' t := by
  let i : k →ₐ[ℚ] ℂ := { toRingHom := ι, commutes' := by simp }
  let j : k →ₐ[ℚ] ℂ := { toRingHom := ι', commutes' := by simp }
  let e : k ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  obtain ⟨σ, h⟩ := Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (by erw [← e.trdeg_eq, trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ, fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply _))⟩

omit [ProGalois] [Finite α] [DecidableEq α] [SmoothCurve k A] in
include b' in
lemma arrow_nonempty : Nonempty (Arrow x y) := by
  obtain ⟨σ, h⟩ := conjugate ι ι'
  exact ⟨σ, Sol.conj σ h x, Sol.Conj.conj σ h x, .of (b'.refPath _ _)⟩

def loop (g : Pair x) : Arrow x x := ⟨g.σ, x, g.fix, g.p⟩

variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

lemma etRep :
    ∃ r : Γ (a.extend ι) →* GroupMat α n m, IsLocallyConstant r ∧
      ∀ g γ, Match g γ → mat a n m b b (loop g) = r γ := by
  apply descend_pair
  · unfold mat loop
    have hx := a.algebraic_extend ι
    have gp := b.continuous_galMatrix n b hx hx (fun g => g.fix) (fun g => g.fix) Pair.continuous_σ
    intro s
    apply IsOpen.preimage _ (isOpen_discrete s)
    apply Continuous.mul
    · exact continuous_of_discreteTopology.comp (b.continuous_proLabel.comp Pair.continuous_p)
    · apply PathBasis.embedding_units.continuous_iff.mpr
      exact (Units.continuous_val.comp gp).matrix_map (ZHat.continuous_mod m)
  · intro g h
    exact mat_thenArrow a n m b b b (loop h) (loop g) _ g.fix
  · intro g h e hp
    have hx := a.algebraic_extend ι
    simp only [mat, loop, b.galMatrix_ext n b hx hx g.fix g.fix e, hp]

variable {X J : Type}

omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois]
  [ConnectedSpace (PrimeSpectrum A)] in
lemma restrict_perm [Finite J] (i : J ↪ X) (p : Equiv.Perm X)
    (h : ∀ j, p (i j) ∈ range i) :
    ∃ e : Equiv.Perm J, ∀ j, i (e j) = p (i j) := by
  choose f hf using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b he; apply i.injective; apply p.injective; rw [← hf, ← hf, he])), hf⟩

omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois] in
lemma realize_sub [Finite J] (i : J ↪ X) (r : Γ x →* Equiv.Perm X)
    (hc : IsLocallyConstant r) (h : ∀ γ j, r γ (i j) ∈ range i) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ J),
      ∀ γ u, i (e (perm x B γ u)) = r γ (i (e u)) := by
  choose p hp using fun γ => restrict_perm i (r γ) (h γ)
  let d : Γ x →* Equiv.Perm J := MonoidHom.mk' p (by
    intro γ δ
    exact Equiv.ext fun j => i.injective (by rw [hp, Equiv.Perm.mul_apply, hp, hp, map_mul]; rfl))
  have lc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro γ
    filter_upwards [hc γ] with δ h
    exact Equiv.ext fun j => i.injective (by rw [hp, hp, h])
  obtain ⟨B, e, m⟩ := realize x d lc
  exact ⟨B, e, fun γ u => by rw [m]; exact hp γ _⟩

def Stable (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X) : Prop :=
  ∀ {ι ι'} (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    {x : Sol ι A} {y : Sol ι' A} (f : Arrow x y) (j : J),
    r (mat a n m b b' f) (i j) ∈ range i

lemma label_base [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r) :
    ∃ (B : FinEt k A) (e : B.Fiber (a.extend ι) ≃ J),
      ∀ f : Arrow (a.extend ι) (a.extend ι), ∀ u,
        i (e (f.act B u)) = r (mat a n m b b f) (i (e u)) := by
  obtain ⟨d, lc, hd⟩ := etRep a n m b
  obtain ⟨B, e, g⟩ := realize_sub i (r.comp d) (lc.comp r) (by
    intro γ j
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [MonoidHom.comp_apply, ← hd p γ hp]
    exact h b b _ j)
  refine ⟨B, e, ?_⟩
  rintro ⟨σ, w, t, p⟩ u
  have e' : w = a.extend ι := Sol.ext (fun z => (t z).symm.trans (a.conj_extend t.base z))
  subst w
  let q : Pair (a.extend ι) := ⟨σ, t, p⟩
  obtain ⟨γ, hm⟩ := Pair.exists_match (a.algebraic_extend ι) q
  change i (e (q.move B u)) = r (mat a n m b b (loop q)) _
  rw [hd q γ hm, hm B]
  exact g _ _

lemma labels [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r)
    (b₀ : PathBasis (Sol ι A) α) :
    ∃ (B : FinEt k A) (e : ∀ {s} (_ : PathBasis (Sol s A) α) (x : Sol s A), B.Fiber x ≃ J),
      ∀ {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
        {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u),
        i (e b' y (f.act B u)) = r (mat a n m b b' f) (i (e b x u)) := by
  obtain ⟨B, d, hd⟩ := label_base a n m b₀ i r h
  have step {s} (b : PathBasis (Sol s A) α) (x : Sol s A) :
      ∃ e : B.Fiber x ≃ J, ∀ f : Arrow (a.extend ι) x, ∀ u,
        i (e (f.act B u)) = r (mat a n m b₀ b f) (i (d u)) := by
    obtain ⟨g⟩ : Nonempty (Arrow x (a.extend ι)) := arrow_nonempty b₀
    obtain ⟨p, hp⟩ := restrict_perm i _ (h b b₀ g)
    refine ⟨(g.act B).trans (d.trans p.symm), fun f u => ?_⟩
    apply (r (mat a n m b b₀ g)).injective
    have k := hd (thenArrow f g _ (Sol.Conj.conj _ g.conj.base _)) u
    rw [mat_thenArrow a n m b₀ b b₀, act_thenArrow, map_mul] at k
    rwa [← hp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose e he using fun {s} => @step s
  refine ⟨B, e, ?_⟩
  intro s t b b' x y f u
  obtain ⟨g⟩ : Nonempty (Arrow (a.extend ι) x) := arrow_nonempty b
  obtain ⟨u, rfl⟩ := (g.act B).surjective u
  have k := he b' y (thenArrow g f _ (Sol.Conj.conj _ f.conj.base _)) u
  rw [act_thenArrow, mat_thenArrow a n m b₀ b b', map_mul] at k
  rw [he b x]
  exact k

structure PathTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ magnusImage (ZMod m) α n
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    (label b' y (f.act B u)).val.coeff = (mat a n m b b' f).val *ᵥ (label b x u).val.coeff

include b in
lemma exists_pathTag : ∃ B, Nonempty (PathTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (Word α n → ZMod m)
  let i : magnusImage (ZMod m) α n ↪ (Word α n → ZMod m) :=
    ⟨fun j => j.val.coeff, fun _ _ h => Subtype.ext (coeff_injective h)⟩
  have st : Stable a n m i r := by
    intro s t d d' x y f j
    obtain ⟨p, rfl⟩ := d.proLabel_surjective (x:=a.extend s) (y:=x) j
    have c := a.conj_extend f.conj.base
    refine ⟨d'.proLabel _ _ ((ProPath.gal _ c f.conj p).trans f.p), ?_⟩
    change (d'.proBetti (ZMod m) n _).coeff = (mat a n m d d' f).val *ᵥ (d.proBetti _ _ p).coeff
    rw [d'.proBetti_trans, mat, Units.val_mul, ← mulVec_mulVec,
      d.mod_galMatrix_proBetti n d' m (ProPath.galRel _ c f.conj p), labelGL_val, leftMatrix_mulVec]
    rfl
  obtain ⟨B, e, h⟩ := labels a n m i r st b
  exact ⟨B, ⟨e, @h⟩⟩

omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

-- In particular recover both requested transport rules separately.

namespace PathTag

variable {a n m} {B : FinEt k A}
    (T : PathTag a α n m B)

lemma tr {z : Sol ι A} (p : ProPath x z) (u) :
    T.label b z (B.tr p u) = b.proLabel (ZMod m) n p * T.label b x u := by
  have h := T.rule b b ⟨1, x, .one _, p⟩ u
  simp only [mat, PathBasis.galMatrix_one, map_one, mul_one, labelGL_val, leftMatrix_mulVec] at h
  exact Subtype.ext (coeff_injective h)

omit [SmoothCurve k A] [ProGalois] in
lemma conj {σ : Gal(ℂ/ℚ)} {u : B.Fiber x} {v : B.Fiber y} (c : Sol.Conj σ u v) :
    (T.label b' y v).val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') y σ)).val *ᵥ
          (T.label b x u).val.coeff := by
  have h := T.rule b b' ⟨σ, y, c.base, .refl y⟩ u
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rwa [c.conj_eq] at h

end PathTag

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
end
end

end

/-!
# Arithmetic splitting bounds for finite sheets

The arithmetic action on one fiber suffices to produce a splitting cover.
For frames its order is bounded by a wreath product; for path vectors by
the order of a general linear group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open ArithmeticBridge Function Series

variable {k : Type} [Field k] {ι : k →+* ℂ} {L : Line k}

def coverOf (B : FinEt k L.R) : Cover L := by
  letI := Algebra.compHom B (algebraMap (Polynomial k) L.R)
  exact { carrier := B, towerPoly := .of_algebraMap_eq fun _ => rfl }

section Split

variable (x : Sol ι L.R)

abbrev F (E : Cover L) := E.asFinEt.Fiber x

local instance finiteF (E : Cover L) : Finite (F x E) :=
  Finite.of_equiv _ (E.fiberOfSol x).symm

abbrev action (E : Cover L) : Γ x →* Equiv.Perm (F x E) :=
  perm x E.asFinEt

lemma splits (E T : Cover L) (f : F x T → Equiv.Perm (F x E))
    (h : ∀ γ u i, action x E γ (f u i) = f (action x T γ u) i) :
    E.SplitBy T := by
  let := Fintype.ofFinite (F x E)
  choose g hg using fun i =>
    full x T.asFinEt E.asFinEt (fun u => f u i) (fun γ u => h γ u i)
  apply Cover.SplitBy.of_fiber g _ (L.eval_isUnit x).ne_zero
  · intro t
    obtain ⟨u, rfl⟩ := (T.fiberOfSol x).surjective t
    intro i j e
    have : u.comp (g i) = u.comp (g j) := (E.fiberOfSol x).injective e
    rw [hg, hg] at this
    exact (f u).injective this
  · rw [← Nat.card_eq_fintype_card]
    exact E.card_asFinEt_fiber x

lemma regular {G : Type} [Group G] (T : Cover L) (e : F x T ≃ G)
    (h : ∀ γ, ∃ g : G, ∀ u, e (action x T γ u) = g * e u) :
    T.Regular := by
  constructor
  · refine splits x T T (fun u => e.trans ((Equiv.mulLeft (e u)).trans e.symm)) ?_
    intro γ u i
    obtain ⟨g, hg⟩ := h γ
    apply e.injective
    simp [hg]
  · have : Nonempty (F x T) := ⟨e.symm 1⟩
    exact (T.card_asFinEt_fiber x).symm.trans_ne (Nat.card_pos (α:=F x T)).ne'

lemma closure_exists (E : Cover L) :
    ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧ T.deg = Nat.card (action x E).range := by
  let G := (action x E).range
  let π := (action x E).rangeRestrict
  have lc : IsLocallyConstant π := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_perm x E.asFinEt) γ] with δ h
    exact Subtype.ext h
  let r := MulAction.toPermHom G G
  obtain ⟨B, e, h⟩ := realize x (r.comp π) (lc.comp r)
  let T := coverOf B
  change F x T ≃ G at e
  change ∀ γ u, e (action x T γ u) = π γ * e u at h
  refine ⟨T, regular x T e (fun γ => ⟨_, h γ⟩), splits x E T (fun u => (e u).val) ?_,
    (T.card_asFinEt_fiber x).symm.trans (Nat.card_congr e)⟩
  intro γ u i
  rw [h]
  rfl

end Split

attribute [local instance] finiteF

variable {α : Type} [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

lemma card_mat : Nat.card (GroupMat α n m) ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  have h := Nat.card_le_card_of_injective (Units.val : GroupMat α n m → _)
    (fun _ _ => Units.ext)
  change _ ≤ Nat.card (Word α n → Word α n → ZMod m) at h
  simpa [Nat.card_fun, ← pow_mul, pow_two] using h

variable [NumberField k] [CurveComponents]

lemma PathTag.split {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B) (b : PathBasis (Sol ι L.R) α) :
    ∃ T : Cover L, T.Regular ∧ (coverOf B).SplitBy T ∧
      T.deg ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  let x := a.extend ι
  obtain ⟨T, h, r, d⟩ := closure_exists x (coverOf B)
  refine ⟨T, h, r, d.trans_le (le_trans ?_ card_mat)⟩
  change Nat.card (perm x B).range ≤ _
  choose γ hy using fun g : (perm x B).range => g.property
  choose p hp using fun g => exists_match a (γ g)
  refine Nat.card_le_card_of_injective (fun g => mat a n m b b (loop (p g))) ?_
  intro g h e
  refine Subtype.ext (Equiv.ext fun u => (s.label b x).injective
    (Subtype.ext (coeff_injective ?_)))
  rw [← hy, ← hy, ← hp g B, ← hp h B]
  beta_reduce at e
  exact (s.rule b b (loop (p g)) u).trans (by rw [e]; exact (s.rule b b (loop (p h)) u).symm)

variable [ProGalois]

lemma pathSheet (b : PathBasis (Sol ι L.R) α) (a : Sol (RingHom.id k) L.R) :
    Nonempty (L.PathSheet a α n m) := by
  obtain ⟨B, ⟨s⟩⟩ := exists_pathTag a n m b
  exact ⟨{
    E := coverOf B
    label c := s.label c
    label_tr c := fun p u => s.tr c p u
    label_conj c d := fun h => s.conj c d h
    split := s.split b
  }⟩

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels

namespace OAI.NumberTheory.Transcendence.Curves

theorem Line.PathSheets.assemblyStep [CurveComponents] [ProGalois] :
    Line.PathSheets where
  nonempty b a _ _ := FiniteLabels.pathSheet b a

end OAI.NumberTheory.Transcendence.Curves
