/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/PushPull.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.ChangeOfLabels

set_option linter.all false -- as in the upstream build

section

/-!
# Grading along a graph

The quotient is the largest weakening of the target admitting a map from
the source. Dually, the kernel is the smallest strengthening of the source.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

namespace LimitState

/-- Lower (quotient) output of graph comparator. -/
def graphQuotient (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) : LimitState B Y :=
  gradeQuotient (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b))

/-- Upper (kernel) output of graph comparator. -/
def graphKernel (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) : LimitState B X :=
  gradeKernel (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b))

variable {f : ∀ i, X i → Y i}

theorem graphQuotient_def (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    graphQuotient f a b =
      gradeQuotient (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b)) := by
  rfl

theorem graphKernel_def (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    graphKernel f a b =
      gradeKernel (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b)) := by
  rfl

variable {a a' : LimitState B X} {b b' : LimitState B Y} {c : LimitState B Z}

theorem le_graphQuotient (hf : B.QuasiAdditive f) :
    b' ≤ graphQuotient f a b ↔ Map f a b' ∧ b' ≤ b := by
  rw [graphQuotient, le_gradeQuotient Tile.refl, map_from_relabel hf.mix, ← map_id_iff]
  exact map_row_iff (f := f) (g := fun _ => id)

theorem graphKernel_le (hf : B.QuasiAdditive f) :
    graphKernel f a b ≤ a' ↔ a ≤ a' ∧ Map f a' b := by
  rw [graphKernel, gradeKernel_le Tile.refl, map_to_relabel hf.mix]
  simp only [Equiv.refl_symm, Equiv.refl_apply, mixQuot_symm_apply, add_zero,
    map_to_pack, map_neg_iff, map_id_iff']

theorem graphQuotient_le (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) : graphQuotient f a b ≤ b :=
  ((le_graphQuotient hf).mp le_rfl).2

theorem le_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) : a ≤ graphKernel f a b :=
  ((graphKernel_le hf).mp le_rfl).1

theorem map_graphQuotient (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    Map f a (graphQuotient f a b) :=
  ((le_graphQuotient hf).mp le_rfl).1

theorem map_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    Map f (graphKernel f a b) b :=
  ((graphKernel_le hf).mp le_rfl).2

theorem map_from_graphQuotient (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} :
    Map g (graphQuotient f a b) c ↔ Map (fun i p => g i (f i p)) a c ∧ Map g b c := by
  refine ⟨fun h => ⟨h.comp (map_graphQuotient hf ..), h.mono_left (graphQuotient_le hf ..)⟩, ?_⟩
  rintro ⟨h, k⟩
  rw [graphQuotient, map_gradeQuotient Tile.refl, map_from_relabel hf.mix]
  exact (h.row k).of_near
    ((k.quasi.map_add (fun i (p : X i × Y i) => f i p.1) (fun _ p => p.2)).symm)

theorem map_to_graphKernel (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} :
    Map g c (graphKernel f a b) ↔ Map g c a ∧ Map (fun i p => f i (g i p)) c b := by
  rw [graphKernel, map_gradeKernel Tile.refl, map_to_relabel hf.mix]
  simp only [Equiv.refl_symm, Equiv.refl_apply, mixQuot_symm_apply, add_zero,
    map_to_pack, map_neg_iff]

theorem defect_from_graphQuotient (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g (graphQuotient f a b) c = defect (fun i p => g i (f i p.1) + g i p.2) (pack a b) c := by
  rw [graphQuotient, defect_gradeQuotient Tile.refl hg]
  simp only [Equiv.refl_apply]
  rw [defect_from_relabel hf.mix (hg.comp .fst)]
  simp only [mixQuot_apply]
  exact defect_near (hg.map_add _ _) _ _

theorem graphKernel_neg (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    graphKernel (fun i p => -f i p) a b = graphKernel f a b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [graphKernel_le hf.neg, graphKernel_le hf, map_neg_iff]

theorem defect_to_graphKernel (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g c (graphKernel f a b) = defect (fun i p => (g i p, f i (g i p))) c (pack a b) := by
  rw [← graphKernel_neg hf, graphKernel, defect_gradeKernel Tile.refl hg, defect_to_relabel hf.neg.mix]
  simp

theorem defect_from_graphQuotient_le (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g (graphQuotient f a b) c ≤ defect (fun i p => g i (f i p)) a c + defect g b c := by
  rw [defect_from_graphQuotient hf hg]
  exact defect_row (hg.comp hf) hg ..

theorem defect_to_graphKernel_le (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g c (graphKernel f a b) ≤ defect g c a + defect (fun i p => f i (g i p)) c b := by
  rw [defect_to_graphKernel hf hg]
  exact defect_col hg (hf.comp hg) ..

theorem defect_via_graphQuotient (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f a b = D b (graphQuotient f a b) := by
  apply le_antisymm ((map_graphQuotient hf a b).defect_comp_le .id b)
  simpa only [(map_id_iff'.mpr (le_refl b)).vanishes, add_zero]
    using defect_from_graphQuotient_le hf Scale.QuasiAdditive.id a b b

theorem defect_via_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f a b = D (graphKernel f a b) a := by
  apply le_antisymm ((map_graphKernel hf a b).defect_precomp_le (fun _ p => p) a)
  simpa only [(map_id_iff'.mpr (le_refl a)).vanishes, zero_add]
    using defect_to_graphKernel_le hf Scale.QuasiAdditive.id a b a

theorem length_graphQuotient (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    length (graphQuotient f a b) = length b - defect f a b := by
  rw [defect_via_graphQuotient hf, D_of_le (graphQuotient_le hf a b), sub_sub_cancel]

theorem length_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    length (graphKernel f a b) = length a + defect f a b := by
  rw [defect_via_graphKernel hf, D_of_le (le_graphKernel hf a b), add_sub_cancel]

theorem D_box (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (graphQuotient f a b) (graphQuotient f a' b') + D (graphKernel f a b) (graphKernel f a' b') ≤
      D a a' + D b b' :=
  (D_grade Tile.refl _ _).trans_eq ((D_relabel hf.mix ..).trans (D_pack ..))

theorem D_graphQuotient (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (graphQuotient f a b) (graphQuotient f a' b') ≤ D a a' + D b b' :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_box hf ..)

theorem graphQuotient_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (hb : b ≤ b') :
    graphQuotient f a b ≤ graphQuotient f a' b' :=
  gradeQuotient_mono Tile.refl (relabel_mono hf.mix (pack_mono ha hb))

theorem Band.graphQuotient {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (graphQuotient f a b) :=
  ((ha.pack hb).relabel hf.mix).gradeQuotient Tile.refl

theorem D_graphKernel (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (graphKernel f a b) (graphKernel f a' b') ≤ D a a' + D b b' :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_box hf ..)

theorem graphKernel_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (hb : b ≤ b') :
    graphKernel f a b ≤ graphKernel f a' b' :=
  gradeKernel_mono Tile.refl (relabel_mono hf.mix (pack_mono ha hb))

theorem Band.graphKernel {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (graphKernel f a b) :=
  ((ha.pack hb).relabel hf.mix).gradeKernel Tile.refl

theorem graphQuotient_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (a : LimitState B X) (b : LimitState B Y) :
    graphQuotient f a b = graphQuotient g a b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_graphQuotient hf, le_graphQuotient (h.quasi hf), map_near h]

theorem graphQuotient_inf (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    graphQuotient f (a ⊓ a') (b ⊓ b') = graphQuotient f a b ⊓ graphQuotient f a' b' := by
  rw [graphQuotient, pack_inf, relabel_inf hf.mix, gradeQuotient_inf Tile.refl]; rfl

@[simp] theorem graphQuotient_id (a b : LimitState B X) :
    graphQuotient (fun _ => id) a b = a ⊓ b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_graphQuotient (f := fun _ => id) .id, map_id_iff, le_inf_iff]

theorem graphKernel_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (a : LimitState B X) (b : LimitState B Y) :
    graphKernel f a b = graphKernel g a b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [graphKernel_le hf, graphKernel_le (h.quasi hf), map_near h]

theorem graphKernel_sup (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    graphKernel f (a ⊔ a') (b ⊔ b') = graphKernel f a b ⊔ graphKernel f a' b' := by
  rw [graphKernel, pack_sup, relabel_sup hf.mix, gradeKernel_sup Tile.refl]; rfl

@[simp] theorem graphKernel_id (a b : LimitState B X) :
    graphKernel (fun _ => id) a b = a ⊔ b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [graphKernel_le (f := fun _ => id) .id, map_id_iff, sup_le_iff]

theorem graphQuotient_restrict (hf : B.QuasiAdditive f) (a : LimitState B X) (b b' : LimitState B Y) :
    graphQuotient f a (b ⊓ b') = graphQuotient f a b ⊓ b' := by
  apply eq_of_forall_le_iff
  intro z
  simp only [le_graphQuotient hf, le_inf_iff, and_assoc]

theorem graphKernel_restrict (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b : LimitState B Y) :
    graphKernel f (a ⊔ a') b = graphKernel f a b ⊔ a' := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [graphKernel_le hf, sup_le_iff]
  tauto

variable {g : ∀ i, Z i → W i} {d : LimitState B W}
variable {p : ∀ i, X i → Z i} {q : ∀ i, Y i → W i}

theorem map_graphQuotient_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : Map q b d) :
    Map q (graphQuotient f a b) (graphQuotient g c d) :=
  (map_from_graphQuotient hf).mpr
    ⟨((map_graphQuotient hg c d).comp hp).of_near square.symm, hq.anti_right (graphQuotient_le hg ..)⟩

theorem map_graphKernel_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : Map q b d) :
    Map p (graphKernel f a b) (graphKernel g c d) :=
  (map_to_graphKernel hg).mpr
    ⟨hp.mono_left (le_graphKernel hf ..), (hq.comp (map_graphKernel hf a b)).of_near square⟩

theorem graphQuotient_pack (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) (d : LimitState B W) :
    graphQuotient (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) =
      pack (graphQuotient f a b) (graphQuotient g c d) := by
  symm
  apply eq_of_length_le
  · exact (le_graphQuotient (hf.prod hg)).mpr
      ⟨(map_graphQuotient hf a b).prod (map_graphQuotient hg c d),
        pack_mono (graphQuotient_le hf ..) (graphQuotient_le hg ..)⟩
  · rw [length_graphQuotient (hf.prod hg), length_pack, defect_pack hf hg,
      length_pack, length_graphQuotient hf, length_graphQuotient hg]
    exact le_of_eq (by abel)

theorem graphKernel_pack (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) (d : LimitState B W) :
    graphKernel (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) =
      pack (graphKernel f a b) (graphKernel g c d) := by
  apply eq_of_length_le
  · exact (graphKernel_le (hf.prod hg)).mpr
      ⟨pack_mono (le_graphKernel hf ..) (le_graphKernel hg ..),
        (map_graphKernel hf a b).prod (map_graphKernel hg c d)⟩
  · rw [length_graphKernel (hf.prod hg), length_pack, length_pack, defect_pack hf hg,
      length_graphKernel hf, length_graphKernel hg]
    exact le_of_eq (by abel)

end LimitState

/-! In the additive case both outputs directly grade in the mixed chart. -/

variable {f : ∀ i, X i → Y i}

namespace StateFamily

omit [∀ i, Alphabet (X i)] in
theorem Equivalent.of_length {x y : StateFamily B X} (h : D x y = 0) (hle : length y ≤ length x) :
    x.Equivalent y :=
  ⟨h, by linarith [D_sub x y, D_nonneg y x]⟩

variable {x : StateFamily B X} {y : StateFamily B Y} {a : LimitState B X} {b : LimitState B Y}

/-- For Q output don't need actual additivity or an extra spectator: can
just grade. -/
theorem Represents.graphQuotient (hx : x.Represents a) (hy : y.Represents b) (hf : B.QuasiAdditive f) :
    (graphQuotient f x y).Represents (LimitState.graphQuotient f a b) := by
  let c := LimitState.graphQuotient f a b
  refine c.represents.of_equivalent (hx.live.bounded.graphQuotient hy.live.bounded f) (Equivalent.symm ?_)
  apply Equivalent.of_length
  · apply le_antisymm _ (D_nonneg ..)
    refine (defect_graphQuotient_out f (fun _ p => p) x y c.rep).trans ?_
    rw [(hx.pack hy).defect_eq c.represents (hf.row .id)]
    exact ((LimitState.map_graphQuotient hf a b).row
      (LimitState.map_of_le (LimitState.graphQuotient_le hf a b))).vanishes.le
  · rw [length_graphQuotient, hy.length_eq, hx.defect_eq hy hf.neg, LimitState.defect_neg,
      ← LimitState.length_graphQuotient hf]
    rfl

end StateFamily
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end

end

/-!
# Pushforward and pullback of limit states
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]

namespace LimitState

/-- Greatest target at most anchor u. -/
def forward (f : ∀ i, X i → Y i) (u : ℝ) (a : LimitState B X) : LimitState B Y :=
  graphQuotient f a (anchor B Y u)

/-- Least source at least anchor l. -/
def back (f : ∀ i, X i → Y i) (l : ℝ) (b : LimitState B Y) : LimitState B X :=
  graphKernel f (anchor B X l) b

theorem forward_def (f : ∀ i, X i → Y i) (u : ℝ) (a : LimitState B X) :
    forward f u a = graphQuotient f a (anchor B Y u) := by rfl

theorem back_def (f : ∀ i, X i → Y i) (l : ℝ) (b : LimitState B Y) :
    back f l b = graphKernel f (anchor B X l) b := by rfl

variable {a a' : LimitState B X} {b b' : LimitState B Y} {c : LimitState B Z}
variable {l u : ℝ} {f : ∀ i, X i → Y i}

theorem le_forward (hf : B.QuasiAdditive f) :
    b ≤ forward f u a ↔ Map f a b ∧ b ≤ anchor B Y u :=
  le_graphQuotient hf

theorem back_le (hf : B.QuasiAdditive f) :
    back f l b ≤ a ↔ anchor B X l ≤ a ∧ Map f a b :=
  graphKernel_le hf

theorem map_forward (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    Map f a (forward f u a) :=
  map_graphQuotient hf ..

theorem map_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    Map f (back f l b) b :=
  map_graphKernel hf ..

theorem forward_le (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    forward f u a ≤ anchor B Y u :=
  graphQuotient_le hf ..

theorem le_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    anchor B X l ≤ back f l b :=
  le_graphKernel hf ..

theorem Map.le_forward (h : Map f a b) (hb : b ≤ anchor B Y u) :
    b ≤ forward f u a :=
  (LimitState.le_forward h.quasi).mpr ⟨h, hb⟩

theorem Map.back_le (h : Map f a b) (ha : anchor B X l ≤ a) :
    back f l b ≤ a :=
  (LimitState.back_le h.quasi).mpr ⟨ha, h⟩

theorem map_from_forward (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} :
    Map g (forward f u a) c ↔
      Map (fun i p => g i (f i p)) a c ∧ Map g (anchor B Y u) c :=
  map_from_graphQuotient hf

theorem map_to_back (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} :
    Map g c (back f l b) ↔
      Map g c (anchor B X l) ∧ Map (fun i p => f i (g i p)) c b :=
  map_to_graphKernel hf

theorem Band.forward (ha : Band l u a) (hf : B.QuasiAdditive f) :
    Band l u (forward f u a) :=
  ha.graphQuotient (band_anchor B Y ha.ordered le_rfl) hf

theorem Band.back (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (back f l b) :=
  (band_anchor B X le_rfl hb.ordered).graphKernel hb hf

theorem forward_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (u : ℝ) :
    forward f u a ≤ forward f u a' :=
  graphQuotient_mono hf ha le_rfl

theorem back_mono (hf : B.QuasiAdditive f) (hb : b ≤ b') (l : ℝ) :
    back f l b ≤ back f l b' :=
  graphKernel_mono hf le_rfl hb

theorem D_forward (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    D (forward f u a) (forward f u a') ≤ D a a' :=
  (D_graphQuotient hf ..).trans_eq (by rw [D_self, add_zero])

theorem D_back (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    D (back f l b) (back f l b') ≤ D b b' :=
  (D_graphKernel hf ..).trans_eq (by rw [D_self, zero_add])

end LimitState

theorem StateFamily.Represents.forward {x : StateFamily B X} {a : LimitState B X} {f : ∀ i, X i → Y i}
    (hx : x.Represents a) (hf : B.QuasiAdditive f) (u : ℝ) :
    (forward f u x).Represents (LimitState.forward f u a) :=
  hx.graphQuotient (represents_anchor B Y u) hf
