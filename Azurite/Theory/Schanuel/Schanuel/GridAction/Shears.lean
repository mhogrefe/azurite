/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GridAction/Shears.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GridAction.Displacements
public import Azurite.Theory.Schanuel.Schanuel.Microstates.Interpolation
public import Azurite.Theory.Schanuel.Schanuel.Microstates.LinearAction
public import Azurite.Theory.Schanuel.Schanuel.GridAction.Auxiliary

set_option linter.all false -- as in the upstream build

section

/-!
# Vanishing cost for identity differentials

Permutations with identity differential have vanishing cost. Auxiliary
labels may vary if the permutation and its inverse preserve displacements
and agreement of the observed coordinates germwise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Circuit Microstates StateSpace Filter
open scoped Topology

variable {ι : Type}

/-- Extend gate with a permutation of new labels controlled by old input. -/
def tailGate {X Y Z : Type} (p : Equiv.Perm (X × Y))
    (q : X × Y → Equiv.Perm Z) : Equiv.Perm (X × Y × Z) :=
  (Equiv.prodAssoc ..).symm.trans ((p.prodShear q).trans (Equiv.prodAssoc ..))

def jump {n : ℕ} {Y : Type} (p : Equiv.Perm (Deck ι n × Y))
    (a : Deck ι n × Y) : GridPoint ι :=
  raw (p a).1 - raw a.1

lemma post_jump {n : ℕ} {Y : Type} (p : Equiv.Perm (Deck ι n × Y))
    (a : Deck ι n × Y) :
    post (n+n) (jump p a) = (p a).1 - a.1 := by
  rw [jump, map_sub, post_raw, post_raw]

/-- Mask label: a cold small block and a hot full deck. -/
abbrev Masks (ι : Type) (t : ℕ → ℕ) (n : ℕ) :=
  ComplexDigits (n-t n) ι × Deck ι n

/-- Combined offset. -/
def offset {t : ℕ → ℕ} {n} (a : Masks ι t n) : Deck ι n :=
  tiny n (t n) ι a.1 + a.2

section

variable {t : ℕ → ℕ} {n : ℕ}

/-- Permute masks to absorb a jump `g`, given a hint `k` to its value. -/
def maskPerm (g k : GridPoint ι) : Equiv.Perm (Masks ι t n) :=
  let e := Equiv.addRight (post (n-t n) (g - k))
  e.prodShear fun b =>
    Equiv.addRight (post (n+n) (g + raw b - raw (e b)))

lemma maskPerm_fst (g k : GridPoint ι) (m : Masks ι t n) :
    (maskPerm g k m).1 = m.1 + post (n-t n) (g - k) := rfl

lemma maskPerm_snd (g k : GridPoint ι) (m : Masks ι t n) :
    (maskPerm g k m).2 = m.2 + post (n+n) (g + raw m.1 - raw (maskPerm g k m).1) := rfl

lemma offset_maskPerm (g k : GridPoint ι) (m : Masks ι t n) :
    offset (maskPerm g k m) = offset m + post (n+n) g := by
  rw [offset, maskPerm_snd, map_sub, map_add, tiny_post, tiny_post, offset]
  abel

end

variable [Finite ι]

lemma maskPerm_germ {X : ℕ → Type} [∀ n, Alphabet (X n)]
    {t r : ℕ → ℕ} (hr : SmallBoundary (fun n => n-t n) r)
    (g k : ∀ n, X n → GridPoint ι)
    (fits : ∀ᶠ n in gridFilter, ∀ a, Fits (r n) (g n a - k n a))
    (m m' : ∀ n, X n → Masks ι t n) (hm : ∀ n, Fair (m n)) (hm' : ∀ n, Fair (m' n))
    (eqn : ∀ n a, m' n a = maskPerm (g n a) (k n a) (m n a)) :
    ∀ᶠ v in germ X, Same (both k v) → Same (both (fun n a => (m n a).2) v) →
      Same (both (fun n a => (m' n a).2) v) := by
  filter_upwards [zone_wrap hr (f := fun n a => (m' n a).1) (g := fun n a => (m n a).1)
    (.of_forall fun _ => Fair.fst.comp (hm' _))
    (.of_forall fun _ => Fair.fst.comp (hm _))]
    with v w h k2
  unfold Same
  filter_upwards [w, fits, h, k2] with n wn fn hn kn
  simp only [both] at hn kn ⊢
  have i a : post (n-t n) (g n a - k n a) = (m' n a).1 - (m n a).1 := by
    rw [eqn, maskPerm_fst, add_sub_cancel_left]
  specialize wn _ _ (fn _) (fn _) (i _) (i _)
  have s a : (m' n a).2 = (m n a).2 + post (n+n)
      (k n a - (raw (m' n a).1 - raw (m n a).1 - (g n a - k n a))) := by
    rw [eqn, maskPerm_snd]
    exact congrArg (fun z => (m n a).2 + post (n+n) z) (by abel)
  rw [s, s (v.2 n), wn, hn, kn]

variable {d : Microstates} {x : d.Series ι}

lemma vanishingCost_mask {t} (ht : Probe t) (hx : d.Fine x) :
    VanishingCost (fun n => x n ⊠ fresh d (Prod.snd : Masks ι t n → _))
      (fun _ => subtract offset) := by
  have c (n) : fresh d (Prod.snd : Masks ι t n → _) =
      d.cold _ ⊠ d.hot _ :=
    (fresh_right d id).trans (congrArg _ (fresh_id d))
  simp only [c]
  have b := (vanishingCost_onXY x _ (fun n => d.hot (Deck ι n)) _).mpr (vanishingCost_tiny hx ht)
  have y := (vanishingCost_onXZ x (fun n => d.cold (ComplexDigits (n-t n) ι)) _ _).mpr
    (vanishingCost_hot hx (fun _ => id))
  refine (b.trans y).of_eq ?_
  intro n a
  refine Prod.ext ?_ rfl
  exact sub_sub _ _ _

namespace HasAuxDifferential

variable {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]
    {u : ∀ n, Y n → U n}
    {p : ∀ n, Equiv.Perm (AuxGrid ι Y n)}

lemma jump_hint (h : HasAuxDifferential u p id) :
    ∃ t r, ∃ k : ∀ n, AuxGrid ι Y n → GridPoint ι,
      Probe t ∧ SmallBoundary (fun n => n-t n) r ∧
      (∀ᶠ n in gridFilter, ∀ a, Fits (r n) (jump (p n) a - k n a)) ∧
      ∀ᶠ v in germ (AuxGrid ι Y), ∀ w, AuxDelta u v w → Same (both k v) := by
  have step : ∀ᶠ v in germ (AuxGrid ι Y), Same (both (fun n a => u n a.2) v) →
      ∀ w, Delta (both (fun _ => Prod.fst) v) w →
        Tendsto (fun n => phys n (jump (p n) (v.1 n) - jump (p n) (v.2 n))) gridFilter (𝓝 0) := by
    filter_upwards [h] with v hv i w dv
    have dw := (hv w ⟨i,dv⟩).deck
    convert Tendsto.sub dw dv using 2
    · rw [← map_sub]
      apply congrArg (phys _)
      simp only [jump, gap, both]
      abel
    · simp
  obtain ⟨t,r,k,ht,hr,fits,m⟩ := hint (fun _ => Prod.fst) (fun _ => .fst) _ _ step
  exact ⟨t,r,k,ht,hr,fits,m.mono fun _ i w dw => i dw.hot w dw.deck⟩

/-- Main masking lemma. -/
lemma cheap [Reading] (hx : d.Fine x)
    (h : HasAuxDifferential u p id) (hi : HasAuxDifferential u (fun n => (p n).symm) id) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  obtain ⟨t,r,k,ht,hr,fits,agree⟩ := h.jump_hint
  -- Append masks
  let z n := (Prod.snd : Masks ι t n → Deck ι n)
  let Y' n := Y n × Masks ι t n
  let u' n := Prod.map (u n) (z n)
  let q (n) : Equiv.Perm (AuxGrid ι Y' n) :=
    tailGate (p n) (fun a => maskPerm (jump (p n) a) (k n a))
  let π (n) (a : AuxGrid ι Y' n) := (a.1,a.2.1)
  let m (n) (a : AuxGrid ι Y' n) := a.2.2
  -- The proxy gate changes masks in addition to p
  have hq : HasAuxDifferential u' q id := by
    have fairπ n : Fair (π n) := by
      change Fair (fun a => ((Equiv.prodAssoc ..).symm a).1)
      exact Fair.fst.comp (.equivalence _)
    have fairM n : Fair (m n) := by
      change Fair (fun a => ((Equiv.prodAssoc ..).symm a).2)
      exact Fair.snd.comp (.equivalence _)
    have maskPerm_safe := maskPerm_germ hr (fun n a => jump (p n) (π n a))
      (fun n a => k n (π n a)) (fits.mono fun _ e a => e _)
      m (fun n a => m n (q n a)) fairM (fun n => (fairM n).comp (.equivalence _))
      (fun _ _ => rfl)
    unfold HasAuxDifferential
    filter_upwards [germ_pull π fairπ h, germ_pull π fairπ agree, maskPerm_safe]
      with v hv av sv w dw
    have dwπ : AuxDelta u (both π v) w :=
      ⟨dw.hot.both (fun _ => Prod.fst), dw.deck⟩
    specialize hv w dwπ
    specialize sv (av w dwπ) (dw.hot.both (fun _ => Prod.snd))
    exact ⟨(hv.hot.and sv).mono (fun _ e => Prod.ext e.1 e.2), hv.deck⟩
  -- Hide with a cheap gate subtracting the offset
  let a (n) (y : Y' n) := offset y.2
  have da (v : Pairs Y') (iv : Same (both u' v)) : HasLift (both a v) 0 := by
    have low := lift_tiny (ι := ι) ht (both (fun _ y => y.2.1) v)
    have high := (iv.both (fun _ => Prod.snd)).drifts
    have c := low.add high
    rw [zero_add] at c
    exact c
  obtain ⟨s,si⟩ := drift_translate a da
  have fresh_eq n : fresh d (u n) ⊠ fresh d (z n) = fresh d (u' n) :=
    (fresh_pack ..).symm
  have c : VanishingCost (fun n => x n ⊠ fresh d (u' n)) (fun n => subtract (a n)) := by
    simp only [← fresh_eq]
    -- onXZ: same gate
    exact ((vanishingCost_onXZ _ _ _ _).mpr (vanishingCost_mask ht hx)).of_eq (fun _ _ => rfl)
  apply (vanishingCost_onXY x _ (fun n => fresh d (z n)) p).mp
  simp only [fresh_eq]
  refine mask hx (hi.extra z) hq (fun _ _ => rfl) s si c ?_
  intro n v
  change (p n (π n v)).1 -
      offset (maskPerm (jump (p n) (π n v)) (k n (π n v)) (m n v)) =
    (π n v).1 - offset (m n v)
  rw [offset_maskPerm, post_jump]
  abel

end HasAuxDifferential

/-! ## Without auxiliaries -/

/-- Differential of a sequence of gates on decks without auxiliaries. -/
def HasDifferential {κ : Type} (p : ∀ n, Deck ι n ≃ Deck κ n)
    (F : (ι → ℂ) → κ → ℂ) : Prop :=
  ∀ᶠ v in germ (Deck ι), ∀ w, Delta v w →
    Delta (both (fun n => p n) v) (F w)

namespace HasDifferential

variable {κ μ : Type}

lemma trans [Finite κ] {p : ∀ n, Deck ι n ≃ Deck κ n} {q : ∀ n, Deck κ n ≃ Deck μ n}
    {F G} (hp : HasDifferential p F) (hq : HasDifferential q G) :
    HasDifferential (fun n => (p n).trans (q n)) (G ∘ F) := by
  unfold HasDifferential
  filter_upwards [hp, germ_pull (fun n => p n) (fun _ => .equivalence _) hq] with v h g w d
  exact g _ (h w d)

variable {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]

lemma thread {p : ∀ n, Deck ι n ≃ Deck κ n} {F} (hp : HasDifferential p F)
    (u : ∀ n, Y n → U n) :
    HasAuxDifferential u (fun n => (p n).prodCongr (.refl _)) F := by
  unfold HasAuxDifferential
  filter_upwards [germ_pull (fun n (a : AuxGrid ι Y n) => a.1) (fun _ => .fst) hp]
    with v h w d
  exact ⟨d.hot, h w d.deck⟩

variable [Reading]

lemma cheap {p : ∀ n, Equiv.Perm (Deck ι n)}
    (h : HasDifferential p id) (hi : HasDifferential (fun n => (p n).symm) id) (hx : d.Fine x) :
    VanishingCost x p :=
  (vanishingCost_pack_iff x (fun _ => fresh d (id : Unit → Unit)) p).mp
    (HasAuxDifferential.cheap hx (h.thread _) (hi.thread _))

variable [Finite κ] {p : ∀ n, Deck ι n ≃ Deck κ n}
    {F : (ι → ℂ) → κ → ℂ} {G : (κ → ℂ) → ι → ℂ}

/-- Test on the output of a gate with invertible differential:
shear controlled by auxiliaries. First pull back through the gate;
this is a differential-identity situation. -/
lemma vanishingCost_test
    (h : HasDifferential p F) (hi : HasDifferential (fun n => (p n).symm) G) (e : Function.LeftInverse G F)
    (hx : d.Fine x)
    (u : ∀ n, Y n → U n) (g : ∀ n, Y n → Deck κ n)
    (dg : ∀ v : Pairs Y, Same (both u v) → HasLift (both g v) 0) :
    VanishingCost (fun n => fresh d (u n) ⊠ run (p n) (x n)) (fun n => shear (g n)) := by
  let P n := (p n).prodCongr (.refl (Y n))
  obtain ⟨t,ti⟩ := HasAuxDifferential.drift_translate g dg
  have f := (h.thread u).trans (t.trans (hi.thread u))
  have b := ((h.thread u).trans ti).trans (hi.thread u)
  rw [Function.comp_id, e.id] at f
  rw [Function.id_comp, e.id] at b
  have c := HasAuxDifferential.cheap hx f b
  refine (vanishingCost_subtract _ _ g).mp ?_
  refine (vanishingCost_iff (fun n => p n ⨷ idG) ?_ ?_).mp c
  · intro n
    rw [run_par, run_id]
  · intro n a
    exact (P n).apply_symm_apply _

lemma tight
    (h : HasDifferential p F) (hi : HasDifferential (fun n => (p n).symm) G) (e : Function.LeftInverse G F)
    (hx : d.Fine x) :
    d.Tight (fun n => run (p n) (x n)) where
  high := high_run hx p (h.mono fun _ k w d => ⟨_, k w d⟩)
  low {t} ht := by
    have c := h.vanishingCost_test hi e hx (fun _ _ => ())
      (fun n => tiny n (t n) κ) (fun v _ => lift_tiny ht v)
    simp only [fresh_const] at c
    exact c

lemma upper_test
    (h : HasDifferential p F) (hi : HasDifferential (fun n => (p n).symm) G) (e : Function.LeftInverse G F)
    (hx : d.Fine x) :
    Tendsto (fun n => displacement id (d.hot _) (run (p n) (x n))) gridFilter (𝓝 0) := by
  have c := h.vanishingCost_test hi e hx (fun _ => id) (fun _ => id) (fun _ i => i.drifts)
  simp only [fresh_id] at c
  exact c

end HasDifferential

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
end

end

section

/-!
# Realization of a differential

A family of permutations realizes a differential when it and its inverse
have the prescribed actions on limiting displacements. The induced action
on microstates is independent of the realizing family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Circuit Microstates StateSpace CAT Filter
open scoped Topology

/-- A differential to implement. -/
abbrev Chart (ι κ : Type) := (ι → ℂ) ≃ (κ → ℂ)

variable {ι κ μ ν : Type}

def side (e : Chart ι κ) (f : Chart μ ν) : Chart (ι ⊕ μ) (κ ⊕ ν) :=
  (Equiv.sumArrowEquivProdArrow ..).trans <|
    (e.prodCongr f).trans (Equiv.sumArrowEquivProdArrow ..).symm

lemma side_apply (e : Chart ι κ) (f : Chart μ ν) (v) :
    side e f v = Sum.elim (e (v ∘ Sum.inl)) (f (v ∘ Sum.inr)) := rfl

def reindexChart (p : ι ≃ κ) : Chart ι κ :=
  p.arrowCongr (.refl _)

abbrev dyad (ι μ : Type) (n) : Deck (ι ⊕ μ) n ≃ Deck ι n × Deck μ n :=
  (ComplexDigits.binary _ _ _).toEquiv

abbrev GridEquiv (ι κ : Type) := ∀ n, Deck ι n ≃ Deck κ n

def beside (p : GridEquiv ι κ) (q : GridEquiv μ ν) : GridEquiv (ι ⊕ μ) (κ ⊕ ν) :=
  fun n => (dyad ι μ n).trans (((p n).prodCongr (q n)).trans (dyad κ ν n).symm)

def margin (p : ι ≃ κ) : GridEquiv ι κ :=
  fun _ => (ComplexDigits.reindex _ p).toEquiv

variable [Finite ι] [Finite κ]

omit [Finite κ] in
lemma differential_margin (p : ι ≃ κ) : HasDifferential (margin p) (reindexChart p) :=
  Eventually.of_forall fun _ _ h => h.precomp p.symm

variable [Finite μ] [Finite ν] {e : Chart ι κ}

omit [Finite κ] [Finite ν] in
lemma differential_beside {f : Chart μ ν} {p q} (hp : HasDifferential p e) (hq : HasDifferential q f) :
    HasDifferential (beside p q) (side e f) := by
  filter_upwards [
    germ_pull (fun n a => (dyad ι μ n a).1)
      (fun n => .comp .fst (.equivalence _)) hp,
    germ_pull (fun n a => (dyad ι μ n a).2)
      (fun n => .comp .snd (.equivalence _)) hq] with _ h₁ h₂ v hv
  obtain ⟨hv, hw⟩ := delta_sum_iff.mp hv
  exact delta_sum_iff.mpr ⟨h₁ _ hv, h₂ _ hw⟩

/-- Implements a differential and its inverse. -/
structure GridRealization (e : Chart ι κ) (p : GridEquiv ι κ) : Prop where
  warp : HasDifferential p e
  back : HasDifferential (fun n => (p n).symm) e.symm

def Realizable (e : Chart ι κ) : Prop := ∃ p, GridRealization e p

lemma GridRealization.cut {p} (h : GridRealization e p) : Realizable e := ⟨_, h⟩

lemma realizes_margin (p : ι ≃ κ) : GridRealization (reindexChart p) (margin p) :=
  ⟨differential_margin p, differential_margin p.symm⟩

lemma cut_reindexChart (p : ι ≃ κ) : Realizable (reindexChart p) := (realizes_margin p).cut

lemma cut_refl (ι : Type) [Finite ι] : Realizable (Equiv.refl (ι → ℂ)) := cut_reindexChart (.refl ι)

lemma GridRealization.symm {p} (hp : GridRealization e p) : GridRealization e.symm (fun n => (p n).symm) :=
  ⟨hp.back, hp.warp⟩

lemma Realizable.symm (h : Realizable e) : Realizable e.symm := by
  obtain ⟨_, hp⟩ := h
  exact hp.symm.cut

lemma GridRealization.trans {f : Chart κ μ} {p q} (hp : GridRealization e p) (hq : GridRealization f q) :
    GridRealization (e.trans f) (fun n => (p n).trans (q n)) := by
  have h1 := hp.warp.trans hq.warp
  have h2 := hq.back.trans hp.back
  constructor
  · exact h1
  · have e1 : ⇑(e.trans f).symm = ⇑e.symm ∘ ⇑f.symm := rfl
    have e2 : (fun n => ((p n).trans (q n)).symm) = fun n => (q n).symm.trans (p n).symm := rfl
    rw [e1, e2]
    exact h2

lemma Realizable.trans {f : Chart κ μ} (h : Realizable e) (g : Realizable f) : Realizable (e.trans f) := by
  obtain ⟨_, hp⟩ := h
  obtain ⟨_, hq⟩ := g
  exact (hp.trans hq).cut

lemma GridRealization.side {f : Chart μ ν} {p q} (hp : GridRealization e p) (hq : GridRealization f q) :
    GridRealization (side e f) (beside p q) :=
  ⟨differential_beside hp.warp hq.warp, differential_beside hp.back hq.back⟩

lemma Realizable.side {f : Chart μ ν} (h : Realizable e) (g : Realizable f) : Realizable (side e f) := by
  obtain ⟨_, hp⟩ := h
  obtain ⟨_, hq⟩ := g
  exact (hp.side hq).cut

/-! ## Action by a cut differential -/

variable [Facts] {d : Microstates}

lemma GridRealization.arrives {p} (h : GridRealization e p) {x : d.Series ι} (hx : d.Fine x) :
    ∃ y : d.Pad κ, Realizes (fun n => run (p n) (x n)) y := by
  let y n := run (p n) (x n)
  let z n := gradeQuotient (mixQuot (p n)) (x n ⊠ d.hot _)
  have small : Tendsto (fun n => dist (z n) (y n)) filt (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (h.warp.upper_test h.back e.left_inv hx)
    exact hx.caps.mono fun n hn => dist_capUpper (p n) hn.lower _
  have near : UL.Near u y (d.step κ) := by
    refine .trans ?_ (step_near d p (h.warp.mono fun _ hv w hw => ⟨_, hv w hw⟩))
    simpa only [UL.Near, y, dist_run] using hx.near
  have fine : d.Fine z := by
    refine ⟨(UL.Near.of_tendsto small).trans near, ?_,
      (h.warp.tight h.back e.left_inv hx).congr_dist small⟩
    filter_upwards [hx.caps] with n hn
    have ht : d.Capped (d.hot (Deck κ n)) := caps_anchor _ d.ok le_rfl
    exact ⟨d.ok, Lower.gradeQuotient (Lower.pack hn.lower ht.lower) _, upper_gradeQuotient_mix _ _ ht.upper⟩
  exact ⟨_, fine.realizes.congr_dist small⟩

lemma GridRealization.agree {p q} (hp : GridRealization e p) (hq : GridRealization e q)
    {x : d.Series ι} (hx : d.Fine x) :
    Tendsto (fun n => dist (run (p n) (x n)) (run (q n) (x n))) filt (𝓝 0) := by
  have h := hp.trans hq.symm
  rw [Equiv.self_trans_symm] at h
  refine (h.warp.cheap h.back hx).congr' ?_
  refine Eventually.of_forall fun n => ?_
  change dist (run (p n ⨟ invG (q n)) (x n)) _ = _
  rw [run_seq, ← dist_run (q n), run_inv']

variable [Ready]

lemma act_exists (e : Chart ι κ) (x : d.Pad ι) :
    ∃ y : d.Pad κ, ∀ p, GridRealization e p → Realizes (fun n => run (p n) (x.rep n)) y := by
  by_cases h : Realizable e
  · obtain ⟨_, hp⟩ := h
    obtain ⟨y, hy⟩ := hp.arrives x.fine
    exact ⟨y, fun _ hq => hy.congr_dist (hp.agree hq x.fine)⟩
  · exact ⟨Classical.ofNonempty, fun _ hq => (h hq.cut).elim⟩

/-- Action by a cut differential (junk if not cut). -/
def act (e : Chart ι κ) (x : d.Pad ι) : d.Pad κ :=
  (act_exists e x).choose

lemma GridRealization.realizes {p} (hp : GridRealization e p) {a : d.Series ι} {x : d.Pad ι}
    (hx : Realizes a x) :
    Realizes (fun n => run (p n) (a n)) (act e x) := by
  apply ((act_exists e x).choose_spec p hp).congr_dist
  simpa only [dist_run] using (x.realizes.eq_iff hx).mp rfl

lemma act_reindexChart (p : ι ≃ κ) (x : d.Pad ι) :
    act (reindexChart p) x = d.reindex p x :=
  ((realizes_margin p).realizes x.realizes).unique (x.realizes.reindex _)

lemma act_trans {f : Chart κ μ} (h : Realizable e) (g : Realizable f) (x : d.Pad ι) :
    act (e.trans f) x = act f (act e x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  refine ((hp.trans hq).realizes x.realizes).unique ?_
  apply (hq.realizes (hp.realizes x.realizes)).congr
  exact .of_forall fun n => (run_seq (p n) (q n) (x.rep n)).symm

lemma isometry_act (h : Realizable e) : Isometry (act (d := d) e) := by
  obtain ⟨_, hp⟩ := h
  refine Isometry.of_dist_eq fun x y => ?_
  apply tendsto_nhds_unique
    ((hp.realizes x.realizes).dist (hp.realizes y.realizes))
  simpa only [dist_run] using x.realizes.dist y.realizes

lemma wMap_act (h : Realizable e) : WMap (act (d := d) e) := by
  obtain ⟨p, hp⟩ := h
  exact d.wMap_of_realizes (fun n => run (p n))
    (isometry_act hp.cut).continuous (fun _ => PreservesInterpolation.wMap_run _) (fun _ _ => hp.realizes)

variable {f : Chart μ ν}

lemma act_side (h : Realizable e) (g : Realizable f) (x : d.Pad ι) (y : d.Pad μ) :
    act (side e f) (d.tensor x y) = d.tensor (act e x) (act f y) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  refine ((hp.side hq).realizes (x.realizes.tensor y.realizes)).unique ?_
  refine ((hp.realizes x.realizes).tensor (hq.realizes y.realizes)).congr ?_
  refine .of_forall fun n => ?_
  change run (invG (dyad κ ν n)) (run (p n) (x.rep n) ⊠ run (q n) (y.rep n)) =
    run (dyad ι μ n ⨟ ((p n ⨷ q n) ⨟ invG (dyad κ ν n)))
      (run (invG (dyad ι μ n)) (x.rep n ⊠ y.rep n))
  rw [run_seq, run_seq, run_inv', run_par]

lemma splitGrade_act (h : Realizable e) (g : Realizable f) (x : d.Pad (ι ⊕ μ)) :
    d.splitGrade (act (side e f) x) = (act e (d.splitGrade x).1, act f (d.splitGrade x).2) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ((hp.side hq).realizes x.realizes).splitGrade_eq
    (hp.realizes x.realizes.leftGrade) (hq.realizes x.realizes.rightGrade)
    (fun n => gradeQuotient_run _ _ _ (p n) (q n) (fun _ _ => rfl) _)
    (fun n => gradeKernel_run _ _ _ (p n) (q n) (fun _ _ => rfl) _)

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
end

end

section

/-!
# Stable differential action

A differential acts when its direct sum with another differential is realizable.
A partial swap extracts the action on one tensor factor.
-/

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Microstates StateSpace CAT Equiv

variable {ι κ μ ν α β σ τ : Type}

/-- Swap just left blocks (cf. `Microstates.swapLeft`). -/
def partialSwap (ι μ α : Type) : Perm ((ι ⊕ μ) ⊕ (ι ⊕ α)) :=
  ((sumComm ι μ).sumCongr (.refl _)).trans <|
  (sumSumSumComm ..).trans <|
  ((sumComm μ ι).sumCongr (.refl _))

/-- Square of differentials with vertical reindexing. -/
def Match (p : ι ≃ μ) (q : κ ≃ ν) (e : Chart ι κ) (f : Chart μ ν) : Prop :=
  e.trans (reindexChart q) = (reindexChart p).trans f

lemma partialSwap_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) :
    Match (partialSwap ..) (partialSwap ..)
      (side (side e f) (side e g)) (side (side e f) (side e g)) := by
  refine Equiv.ext fun v => funext ?_
  rintro ((_ | _) | (_ | _)) <;> rfl

lemma swap_match (e : Chart ι κ) (f : Chart μ ν) :
    Match (sumComm ..) (sumComm ..) (side e f) (side f e) := by
  refine Equiv.ext fun v => funext ?_
  rintro (_ | _) <;> rfl

lemma zip_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) (h : Chart σ τ) :
    Match (sumSumSumComm ..) (sumSumSumComm ..)
      (side (side e f) (side g h)) (side (side e g) (side f h)) := by
  refine Equiv.ext fun v => funext ?_
  rintro ((_ | _) | (_ | _)) <;> rfl

lemma assoc_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) :
    Match (sumAssoc ..) (sumAssoc ..)
      (side (side e f) g) (side e (side f g)) := by
  refine Equiv.ext fun v => funext ?_
  rintro (_ | (_ | _)) <;> rfl

lemma flip_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) :
    Match (sumCongr (.refl _) (sumComm ..)) (sumCongr (.refl _) (sumComm ..))
      (side e (side f g)) (side e (side g f)) := by
  refine Equiv.ext fun v => funext ?_
  rintro (_ | (_ | _)) <;> rfl

lemma side_trans (e : Chart ι κ) (f : Chart μ ν) (e' : Chart κ α) (f' : Chart ν β) :
    side (e.trans e') (f.trans f') = (side e f).trans (side e' f') := rfl

variable [Finite ι] [Finite κ] [Finite μ] [Finite ν]
  [Finite α] [Finite β] [Finite σ] [Finite τ]
  {e : Chart ι κ} {f : Chart μ ν} {g : Chart α β} {d : Microstates}

lemma Match.cut {p q} (hm : Match p q e f) (he : Realizable e) : Realizable f := by
  have h := (cut_reindexChart p).symm.trans (he.trans (cut_reindexChart q))
  rwa [hm, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans] at h

lemma cut_swap (h : Realizable (side e f)) : Realizable (side f e) := (swap_match ..).cut h

lemma cut_zip {h : Chart σ τ} (he : Realizable (side e f)) (hg : Realizable (side g h)) :
    Realizable (side (side e g) (side f h)) :=
  (zip_match ..).cut (he.side hg)

lemma cut_trans {e' : Chart κ α} {f' : Chart ν β}
    (h : Realizable (side e f)) (h' : Realizable (side e' f')) :
    Realizable (side (e.trans e') (f.trans f')) := by
  rw [side_trans]
  exact h.trans h'

/-- Admits implementation after balancing. -/
def StablyRealizable (e : Chart ι κ) : Prop :=
  ∃ (μ ν : Type) (_ : Finite μ) (_ : Finite ν) (f : Chart μ ν), Realizable (side e f)

lemma stable_of (h : Realizable (side e f)) : StablyRealizable e :=
  ⟨_, _, inferInstance, inferInstance, _, h⟩

lemma align {e' : Chart κ α} (he : StablyRealizable e) (he' : StablyRealizable e') :
    ∃ (μ ν β : Type) (_ : Finite μ) (_ : Finite ν) (_ : Finite β)
      (f : Chart μ ν) (f' : Chart ν β), Realizable (side e f) ∧ Realizable (side e' f') := by
  obtain ⟨_, U, _, _, _, he⟩ := he
  obtain ⟨V, _, _, _, _, he'⟩ := he'
  have h := (assoc_match ..).cut (he.side (cut_refl V))
  have h' := (assoc_match ..).cut (he'.side (cut_refl U))
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance,
    _, _, h, (flip_match ..).cut h'⟩

/-! ## Partial swap -/

variable [Facts] [Ready]

lemma Match.move {p q} (hm : Match p q e f) (he : Realizable e) (x : d.Pad ι) :
    d.reindex q (act e x) = act f (d.reindex p x) := by
  rw [← act_reindexChart, ← act_trans he (cut_reindexChart _), hm,
    act_trans (cut_reindexChart _) (hm.cut he), act_reindexChart]

omit [Ready] in
lemma partialSwap_tensor (x x' : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) :
    d.reindex (partialSwap ..) (d.tensor (d.tensor x y) (d.tensor x' z)) =
      d.tensor (d.tensor x' y) (d.tensor x z) := by
  apply d.address_injective
  simp only [address_reindex, address_tensor, id_eq]
  have rotate {M : Type 1} [CommSemigroup M] (a b c d : M) :
      a*b*(c*d) = c*b*(a*d) := by ac_rfl
  exact rotate _ _ _ _

omit [Ready] in
lemma tensor_inj {x x' : d.Pad ι} {y y' : d.Pad κ}
    (h : d.tensor x y = d.tensor x' y') : x = x' ∧ y = y' := by
  simpa using congrArg d.splitGrade h

lemma partialSwap_act (h : Realizable (side e f)) (h' : Realizable (side e g))
    (x : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) :
    let w := act (side e f) (d.tensor x y)
    let v := act (side e g) (d.tensor x z)
    d.reindex (partialSwap ..) (d.tensor w v) = d.tensor w v := by
  dsimp only
  rw [← act_side h h', (partialSwap_match ..).move (h.side h'), partialSwap_tensor]

lemma split_act (h : Realizable (side e f)) (x : d.Pad ι) (y : d.Pad μ) :
    let w := act (side e f) (d.tensor x y)
    w = d.tensor (d.splitGrade w).1 (d.splitGrade w).2 :=
  d.split_of_swapLeft _ (partialSwap_act h h x y y)

lemma same_first (h : Realizable (side e f)) (h' : Realizable (side e g))
    (x : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) :
    (d.splitGrade (act (side e f) (d.tensor x y))).1 =
      (d.splitGrade (act (side e g) (d.tensor x z))).1 := by
  have jigged := partialSwap_act h h' x y z
  dsimp only at jigged
  rw [split_act h x y, split_act h' x z, partialSwap_tensor] at jigged
  exact (tensor_inj (tensor_inj jigged).2).1

lemma first_exists (e : Chart ι κ) (x : d.Pad ι) :
    ∃ r, ∀ {μ ν : Type} [Finite μ] [Finite ν] {f : Chart μ ν},
      Realizable (side e f) → ∀ y, (d.splitGrade (act (side e f) (d.tensor x y))).1 = r := by
  by_cases h : StablyRealizable e
  · obtain ⟨μ, _, _, _, _, h⟩ := h
    let z : d.Pad μ := Classical.ofNonempty
    exact ⟨_, fun h' y => same_first h' h x y z⟩
  · exact ⟨Classical.ofNonempty, fun h' => (h (stable_of h')).elim⟩

/-- Stable action (junk unless `StablyRealizable`). -/
def stableAct (e : Chart ι κ) (x : d.Pad ι) : d.Pad κ :=
  (first_exists e x).choose

lemma stableAct_first (h : Realizable (side e f)) (x : d.Pad ι) (y : d.Pad μ) :
    (d.splitGrade (act (side e f) (d.tensor x y))).1 = stableAct e x :=
  (first_exists e x).choose_spec h y

lemma stableAct_act (h : Realizable (side e f)) (x : d.Pad ι) (y : d.Pad μ) :
    act (side e f) (d.tensor x y) = d.tensor (stableAct e x) (stableAct f y) := by
  rw [split_act h x y, stableAct_first h, ← stableAct_first (cut_swap h) y x,
    ← d.tensor_comm x y, ← (swap_match ..).move h]
  congr 1
  rw [split_act h x y, d.tensor_comm, splitGrade_tensor, splitGrade_tensor]

lemma stableAct_cut (he : Realizable e) (x : d.Pad ι) : stableAct e x = act e x := by
  rw [← stableAct_first (he.side he) x x, act_side he he, splitGrade_tensor]

lemma stableAct_reindexChart (p : ι ≃ κ) (x : d.Pad ι) :
    stableAct (reindexChart p) x = d.reindex p x := by rw [stableAct_cut (cut_reindexChart _), act_reindexChart]

lemma stableAct_trans {e' : Chart κ α} (he : StablyRealizable e) (he' : StablyRealizable e') (x : d.Pad ι) :
    stableAct (e.trans e') x = stableAct e' (stableAct e x) := by
  obtain ⟨μ, _, _, _, _, _, _, _, h, h'⟩ := align he he'
  let y : d.Pad μ := Classical.ofNonempty
  rw [← stableAct_first (cut_trans h h') x y, side_trans, act_trans h h', stableAct_act h, stableAct_first h']

lemma isometry_stableAct (he : StablyRealizable e) : Isometry (stableAct (d := d) e) := by
  obtain ⟨μ, _, _, _, _, h⟩ := he
  let y : d.Pad μ := Classical.ofNonempty
  refine Isometry.of_dist_eq fun x x' => ?_
  have hsq := congrArg (· ^ 2) ((isometry_act h).dist_eq (d.tensor x y) (d.tensor x' y))
  rw [stableAct_act h, stableAct_act h, sq_tensor, sq_tensor, dist_self, dist_self] at hsq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (add_right_cancel hsq)

lemma wMap_stableAct (he : StablyRealizable e) : WMap (stableAct (d := d) e) where
  continuous := (isometry_stableAct he).continuous
  map u v hu := by
    obtain ⟨μ, _, _, _, f, h⟩ := he
    let y : d.Pad μ := Classical.ofNonempty
    let u' : C(Circle, _) := ⟨fun t => d.tensor (u t) y, by fun_prop⟩
    let v' : C(Circle, _) := ⟨fun t => d.tensor (v t) (stableAct f y), by fun_prop⟩
    have heq := (wMap_act h).map u' v' fun t => by
      change act _ (d.tensor (u t) y) = d.tensor _ _
      rw [stableAct_act h, hu]
    rw [← d.wMap_tensor.map u (.const _ y) u' (fun _ => rfl),
      ← d.wMap_tensor.map v (.const _ (stableAct f y)) v' (fun _ => rfl), stableAct_act h] at heq
    exact (tensor_inj heq).1

/-! ## Tensor product and grading -/

omit [Ready] in
lemma zip_tensor (x : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) (w : d.Pad σ) :
    d.reindex (sumSumSumComm ..) (d.tensor (d.tensor x y) (d.tensor z w)) =
      d.tensor (d.tensor x z) (d.tensor y w) := by
  apply d.address_injective
  simp only [address_reindex, address_tensor, id_eq]
  exact mul_mul_mul_comm _ _ _ _

lemma zip_stableAct {h : Chart σ τ} (he : Realizable (side e f)) (hg : Realizable (side g h))
    (z : d.Pad (ι ⊕ α)) (w : d.Pad (μ ⊕ σ)) :
    d.reindex (sumSumSumComm ..) (d.tensor (stableAct (side e g) z) (stableAct (side f h) w)) =
      act (side (side e f) (side g h))
        (d.reindex (sumSumSumComm ..) (d.tensor z w)) := by
  rw [← stableAct_act (cut_zip he hg)]
  exact (zip_match ..).move (cut_zip he hg) _

lemma stableAct_side (he : StablyRealizable e) (hg : StablyRealizable g)
    (x : d.Pad ι) (z : d.Pad α) :
    stableAct (side e g) (d.tensor x z) = d.tensor (stableAct e x) (stableAct g z) := by
  obtain ⟨μ, _, _, _, _, he⟩ := he
  obtain ⟨σ, _, _, _, _, hg⟩ := hg
  let y : d.Pad μ := Classical.ofNonempty
  let w : d.Pad σ := Classical.ofNonempty
  have h := zip_stableAct he hg (d.tensor x z) (d.tensor y w)
  rw [zip_tensor, act_side he hg, stableAct_act he, stableAct_act hg, ← zip_tensor] at h
  exact (tensor_inj ((d.isometry_reindex _).injective h)).1

lemma splitGrade_stableAct (he : StablyRealizable e) (hg : StablyRealizable g) (z : d.Pad (ι ⊕ α)) :
    d.splitGrade (stableAct (side e g) z) = (stableAct e (d.splitGrade z).1, stableAct g (d.splitGrade z).2) := by
  obtain ⟨μ, _, _, _, _, he⟩ := he
  obtain ⟨σ, _, _, _, _, hg⟩ := hg
  let w : d.Pad (μ ⊕ σ) := Classical.ofNonempty
  have hp := congrArg d.splitGrade (zip_stableAct he hg z w)
  rw [splitGrade_zip, splitGrade_act he hg, splitGrade_zip, stableAct_act he, stableAct_act hg] at hp
  exact Prod.ext (tensor_inj (congrArg Prod.fst hp)).1 (tensor_inj (congrArg Prod.snd hp)).1

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
end

end

/-!
# Elementary shears

Finite permutations realize the differential of a shear, including for a
sequence of parameters converging to the prescribed matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open OAI.Analysis.MatrixNorm

open Matrix Microstates Filter StateSpace Circuit
open scoped Topology

variable {ι κ : Type}

section Slant

variable [Fintype ι]

/-- Subtract matrix multiple of left block from right block. -/
def slant (M : Matrix κ ι ℂ) : Chart (ι ⊕ κ) (ι ⊕ κ) :=
  let e := Equiv.sumArrowEquivProdArrow _ _ _
  e.trans ((shear (fun v => M *ᵥ v)).trans e.symm)

lemma drift_round {m : ℕ → Matrix κ ι ℂ} {M}
    (hm : Tendsto m gridFilter (𝓝 M))
    {x : Pairs (Deck ι)} {v} (hx : Delta x v) :
    HasLift (both (fun n => ComplexDigits.round (m n)) x) (M *ᵥ v) := by
  let r (z : ∀ n, Deck ι n) n := chop (m n *ᵥ ComplexDigits.value (z n))
  refine ⟨fun n => r x.1 n - r x.2 n, ?_, .of_forall fun n => ?_⟩
  · have err (z : ∀ n, Deck ι n) :
        Tendsto (fun n => m n *ᵥ loc n (z n) - phys n (r z n)) gridFilter (𝓝 0) := by
      simp only [loc_value, mulVec_smul]
      exact chop_limit _
    have h₀ : Tendsto (fun n => m n *ᵥ (loc n (x.1 n) - loc n (x.2 n))) gridFilter (𝓝 (M *ᵥ v)) :=
      (((continuous_fst.matrix_mulVec continuous_snd).tendsto (M,v)).comp
        (hm.prodMk_nhds (delta_iff.mp hx)) :)
    have h := h₀.sub ((err x.1).sub (err x.2))
    simp only [sub_self, sub_zero, mulVec_sub] at h
    refine h.congr (fun n => ?_)
    rw [map_sub]
    rw [sub_sub_sub_comm (m n *ᵥ loc n (x.1 n)) (m n *ᵥ loc n (x.2 n)),
      sub_sub_cancel, sub_sub_cancel]
  · rw [map_sub]
    dsimp only [r]
    rw [post_chop, post_chop]
    rfl

variable [Finite κ]

private lemma aft (p : GridEquiv (ι ⊕ κ) (ι ⊕ κ)) :
    ∀ᶠ x in germ (Deck (ι ⊕ κ)),
      let z := both (fun n a => (dyad ι κ n (p n a)).2) x
      ∀ w, HasLift z w → Delta z w :=
  germ_pull _ (fun _ =>
    .comp .snd (.comp (.equivalence _) (.equivalence _))) delta_lift

lemma realizes_slant {m : ℕ → Matrix κ ι ℂ} {M}
    (hm : Tendsto m gridFilter (𝓝 M)) :
    GridRealization (slant M) (fun n => upGate n (m n)ᵀ) where
  warp := by
    filter_upwards [aft (fun n => upGate n (m n)ᵀ)] with x h v hx
    obtain ⟨hl, hr⟩ := delta_sum_iff.mp hx
    exact delta_sum_iff.mpr ⟨hl, h _ (hr.drifts.sub (drift_round hm hl) :)⟩
  back := by
    filter_upwards [aft (fun n => (upGate n (m n)ᵀ).symm)] with x h v hx
    obtain ⟨hl, hr⟩ := delta_sum_iff.mp hx
    exact delta_sum_iff.mpr ⟨hl, h _ (hr.drifts.add (drift_round hm hl) :)⟩

lemma cut_slant (M : Matrix κ ι ℂ) : Realizable (slant M) :=
  (realizes_slant tendsto_const_nhds).cut

variable [Facts] [Ready] {d : Microstates}

lemma continuous_act_slant_fixed (x : d.Pad (ι ⊕ κ)) :
    Continuous (fun M => act (slant M) x) := by
  have : SequentialSpace (Matrix κ ι ℂ) := inferInstanceAs (SequentialSpace (κ → ι → ℂ))
  rw [continuous_iff_seqContinuous]
  intro m M hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra h
  obtain ⟨k, hk, far⟩ := subseq_forall_of_frequently
    (p := fun L => ¬ dist (act (slant L) x) (act (slant M) x) < ε) hm (not_eventually.mp h)
  let r (L : Matrix κ ι ℂ) n := run (upGate n Lᵀ) (x.rep n)
  have hr L : Realizes (r L) (act (slant L) x) :=
    (realizes_slant tendsto_const_nhds).realizes x.realizes
  obtain ⟨t, ht, _, ht'⟩ := slow (fun n i => ε / 2 < dist (r (m (k i)) n) (r M n)) fun i =>
    ((hr _).dist (hr _)).eventually
      (lt_mem_nhds ((half_lt_self hε).trans_le (not_lt.mp (far i))))
  have small := (realizes_slant (hk.comp ht)).agree (realizes_slant tendsto_const_nhds) x.fine
  obtain ⟨_, h₁, h₂⟩ := (ht'.and (small.eventually (gt_mem_nhds (half_pos hε)))).exists
  exact (lt_asymm h₁ h₂)

variable {T : Type*} {l : Filter T}

lemma tendsto_act_slant {m : T → Matrix κ ι ℂ} {M}
    {x : T → d.Pad (ι ⊕ κ)} {z} (hm : Tendsto m l (𝓝 M)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun t => act (slant (m t)) (x t)) l (𝓝 (act (slant M) z)) := by
  have h : Tendsto (fun t => act (slant (m t)) z) l (𝓝 (act (slant M) z)) :=
    ((continuous_act_slant_fixed z).tendsto M).comp hm
  refine h.congr_dist ?_
  simp only [(isometry_act (cut_slant _)).dist_eq]
  simpa using (tendsto_const_nhds (x := z)).dist hx

end Slant

/-! ## Balancing -/

variable [Fintype ι] [Fintype κ]

def tilt (M : Matrix κ ι ℂ) : Chart (ι ⊕ κ) (κ ⊕ ι) :=
  (slant M).trans (reindexChart (Equiv.sumComm ..))

omit [Fintype κ] in
lemma tilt_apply (M : Matrix κ ι ℂ) (v) :
    tilt M v = Sum.elim (v ∘ Sum.inr - M *ᵥ (v ∘ Sum.inl)) (v ∘ Sum.inl) := by
  funext i
  cases i <;> rfl

lemma cut_tilt (M : Matrix κ ι ℂ) : Realizable (tilt M) :=
  (cut_slant _).trans (cut_reindexChart _)

def balance (M : Matrix κ ι ℂ) (N : Matrix ι κ ℂ) : Chart (ι ⊕ κ) (κ ⊕ ι) :=
  ((tilt (-M)).trans (tilt N)).trans (tilt (-M))

lemma cut_balance (M : Matrix κ ι ℂ) (N : Matrix ι κ ℂ) : Realizable (balance M N) :=
  ((cut_tilt _).trans (cut_tilt _)).trans (cut_tilt _)

section
variable [Facts] [Ready] {d : Microstates} {T : Type*} {l : Filter T}
  {m : T → Matrix κ ι ℂ} {M : Matrix κ ι ℂ}
  {x : T → d.Pad (ι ⊕ κ)} {z : d.Pad (ι ⊕ κ)}

lemma tendsto_act_tilt (hm : Tendsto m l (𝓝 M)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun t => act (tilt (m t)) (x t)) l (𝓝 (act (tilt M) z)) := by
  simp only [tilt, act_trans (cut_slant _) (cut_reindexChart _), act_reindexChart]
  exact ((d.continuous_reindex _).tendsto _).comp (tendsto_act_slant hm hx)

lemma tendsto_act_balance {n : T → Matrix ι κ ℂ} {N}
    (hm : Tendsto m l (𝓝 M)) (hn : Tendsto n l (𝓝 N)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun t => act (balance (m t) (n t)) (x t)) l (𝓝 (act (balance M N) z)) := by
  simp only [balance, act_trans ((cut_tilt _).trans (cut_tilt _)) (cut_tilt _),
    act_trans (cut_tilt _) (cut_tilt _)]
  exact tendsto_act_tilt hm.neg (tendsto_act_tilt hn (tendsto_act_tilt hm.neg hx))

end

variable [DecidableEq ι] [DecidableEq κ]
  {M : Matrix κ ι ℂ} {N : Matrix ι κ ℂ}

/-- Coordinate chart from a label matrix. -/
def label (h : InversePair M N) : Chart ι κ :=
  h.linearEquiv.toEquiv

lemma label_apply (h : InversePair M N) (v) : label h v = M *ᵥ v := rfl

lemma balance_eq (h : InversePair M N) :
    balance M N = side (label h) (label h.symm.neg) := by
  refine Equiv.ext fun v => ?_
  simp only [balance, Equiv.trans_apply, tilt_apply, Sum.elim_comp_inl,
    Sum.elim_comp_inr, side_apply, label_apply, neg_mulVec, sub_neg_eq_add]
  rw [mulVec_add, mulVec_mulVec, h.left, one_mulVec, sub_add_cancel_right,
    mulVec_neg, mulVec_mulVec, h.right, one_mulVec, ← sub_eq_add_neg, add_sub_cancel_left]

lemma stable_label (h : InversePair M N) : StablyRealizable (label h) := by
  have c := cut_balance M N
  rw [balance_eq h] at c
  exact stable_of c

variable [Facts] [Ready] {d : Microstates}

lemma balance_label (h : InversePair M N) (x : d.Pad ι) (y : d.Pad κ) :
    (d.splitGrade (act (balance M N) (d.tensor x y))).1 = stableAct (label h) x := by
  have c := cut_balance M N
  rw [balance_eq h] at c ⊢
  exact stableAct_first c x y

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
