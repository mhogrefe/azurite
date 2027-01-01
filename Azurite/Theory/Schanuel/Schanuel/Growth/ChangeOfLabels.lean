/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/ChangeOfLabels.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.Lattice

set_option linter.all false -- as in the upstream build

section

/-!
# Entropy and transport under a quasi-additive relabelling

A quotient construction supplies a bounded representative. The difference
between the directed defects is controlled by the lengths.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z : ι → Type}
variable [StateSpace.Facts]

@[expose] def run (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) : StateFamily B Y :=
  fun i => Circuit.run (e i) (x i)

/-- Scaled entropy. For StateFamily, not claiming descent to objects. -/
@[expose] def entropy (x : StateFamily B X) (f : ∀ i, X i → Y i) : RealGerm B.U :=
  B.eval fun i => StateSpace.entropy (x i) (f i)

omit [StateSpace.Facts] in
theorem length_run (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) :
    length (run e x) = length x := by
  simp [run, length]

omit [StateSpace.Facts] in
theorem run_swap (x : StateFamily B X) (y : StateFamily B Y) :
    run (fun _ => Equiv.prodComm ..) (pack x y) = pack y x :=
  funext fun i => Circuit.run_swap (x i) (y i)

theorem entropy_id (x : StateFamily B X) :
    entropy x (fun _ => id) = - length x := by
  simp only [entropy, StateSpace.entropy_id, length, Scale.eval_neg]

theorem entropy_snd (x : StateFamily B X) (y : StateFamily B Y) :
    entropy (pack x y) (fun _ => Prod.snd) = - length y := by
  rw [← entropy_id]
  exact B.eval_congr (Eventually.of_forall fun i => StateSpace.entropy_pack_right (x i) (y i) id)

theorem entropy_run (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) (f : ∀ i, Y i → Z i) :
    entropy (run e x) f = entropy x (fun i p => f i (e i p)) := by
  simp only [entropy, run, StateSpace.entropy_run]

theorem entropy_axes (x : StateFamily B X) (e : ∀ i, X i ≃ Y i × Z i) :
    - length x ≤ entropy x (fun i p => (e i p).1) +
      entropy x (fun i p => (e i p).2) := by
  simp only [entropy, length, ← Scale.eval_neg, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.entropy_axes ..)

theorem gradeQuotient_length (x : StateFamily B X) (e : ∀ i, X i ≃ Y i × Z i) :
    length (gradeQuotient e x) = - entropy x (fun i p => (e i p).1) := by
  simp only [entropy, length, gradeQuotient, StateSpace.gradeQuotient_length, Scale.eval_neg]

variable [∀ i, AddCommGroup (Y i)]

omit [StateSpace.Facts] in
theorem defect_entropy (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    defect f x y = entropy (pack x y) (fun i p => p.2 - f i p.1) + length y := by
  simp only [defect, StateSpace.defect, entropy, length, pack, Scale.eval_add]

theorem defect_run (e : ∀ i, X i ≃ Z i) (f : ∀ i, Z i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    defect f (run e x) y = defect (fun i p => f i (e i p)) x y := by
  simp only [defect, run, StateSpace.defect_run]

/-- Quotient (lower output) of the graph comparator. -/
@[expose] def graphQuotient (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :=
  gradeQuotient (fun i => mixQuot (f i)) (pack x y)

theorem length_graphQuotient (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    length (graphQuotient f x y) = length y - defect (fun i p => -f i p) x y := by
  rw [graphQuotient, gradeQuotient_length, defect_entropy, ← sub_sub, sub_right_comm, sub_self, zero_sub]
  simp [add_comm]

private def plusGate {X Y : Type} [AddCommGroup Y] (e : X ≃ Y) :
    X × Y ≃ Y × Y where
  toFun p := (e p.1 + p.2, p.2)
  invFun p := (e.symm (p.1 - p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem length_graphQuotient_of_equiv (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    length (graphQuotient (fun i p => e i p) x y) ≤ length x := by
  rw [graphQuotient, gradeQuotient_length]
  have h : - length (pack x y) ≤
      entropy (pack x y) (fun i p => (mixQuot (e i) p).1) +
      entropy (pack x y) (fun _ => Prod.snd) :=
    entropy_axes (pack x y) (fun i => plusGate (e i))
  rw [entropy_snd, length_pack, neg_add] at h
  exact neg_le.mp ((add_le_add_iff_right _).mp h)

variable {x : StateFamily B X} {y : StateFamily B Y} {l u : ℝ}

theorem caps_graphQuotient (f : ∀ i, X i → Y i) (hx : ∀ᶠ i in B.U, StateSpace.Lower l (x i))
    (hy : Caps l u y) :
    Caps l u (graphQuotient f x y) :=
  (hx.and hy).mono fun _ h =>
    ⟨h.2.ordered, StateSpace.Lower.gradeQuotient (StateSpace.Lower.pack h.1 h.2.lower) _,
      StateSpace.upper_gradeQuotient_mix _ _ h.2.upper⟩

theorem defect_graphQuotient_out [∀ i, AddCommGroup (Z i)]
    (f : ∀ i, X i → Y i) (g : ∀ i, Y i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect g (graphQuotient f x y) z ≤ defect (fun i p => g i (f i p.1 + p.2)) (pack x y) z :=
  defect_gradeQuotient_out (fun i => mixQuot (f i)) g _ _

variable [∀ i, AddCommGroup (X i)]

theorem Bounded.graphQuotient (hx : x.Bounded) (hy : y.Bounded) (f : ∀ i, X i → Y i) :
    (graphQuotient f x y).Bounded := by
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  exact ⟨_, _, caps_graphQuotient f hx.lower hy⟩

theorem entropy_le_perturb (d : ∀ i, X i × Y i ≃ Y i × Z i)
    (f : ∀ i, X i → Y i) (hx : x.Bounded) (hy : y.Bounded)
    (h : B.Near (fun i p => (d i p).1) (fun i p => p.2 - f i p.1)) :
    entropy (pack x y) (fun i p => (d i p).1) ≤
      entropy (pack x y) (fun i p => p.2 - f i p.1) := by
  let := x.alphabet
  let := y.alphabet
  obtain ⟨l, u, hx, hy⟩ := hx.pair hy
  rw [← add_zero (entropy (pack x y) (fun i p => p.2 - f i p.1)),
    ← mul_zero (algebraMap ℝ (RealGerm B.U) (8 * (u-l))), ← h.thin_sub.eval_shannon]
  simp only [entropy, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hx.and hy).mono fun i hc =>
    StateSpace.entropy_le_perturb (d i) (f i) hc.1.lower hc.2)

private def mirrorGate {X Y : Type} [AddCommGroup X] (e : X ≃ Y) :
    X × Y ≃ Y × Y where
  toFun p := (e (-(p.1 - e.symm p.2)), p.2)
  invFun p := (-(e.symm p.1) + e.symm p.2, p.2)
  left_inv p := by simp only [Equiv.symm_apply_apply, neg_neg, sub_add_cancel, Prod.mk.eta]
  right_inv p := by simp only [add_sub_cancel_right, neg_neg, Equiv.apply_symm_apply, Prod.mk.eta]

variable {e : ∀ i, X i ≃ Y i}

private theorem reciprocity_le (he : B.QuasiAdditive (fun i p => e i p))
    (hx : x.Bounded) (hy : y.Bounded) :
    defect (fun i p => (e i).symm p) y x - length x ≤
      defect (fun i p => e i p) x y - length y := by
  rw [defect_entropy, defect_entropy, add_sub_cancel_right, add_sub_cancel_right,
    ← run_swap x y, entropy_run]
  have eq :
      entropy (pack x y) (fun i p => p.1 - (e i).symm p.2) =
      entropy (pack x y) (fun i p => (mirrorGate (e i) p).1) := by
    apply B.eval_congr
    filter_upwards with i
    exact StateSpace.entropy_congr _
      (fun _ _ h => congrArg (e i) (congrArg Neg.neg h))
      (fun _ _ h => neg_injective ((e i).injective h))
  refine eq.le.trans (entropy_le_perturb _ _ hx hy ?_)
  change B.Near (fun i (p : X i × Y i) => e i (-(p.1 - (e i).symm p.2))) _
  simp only [neg_sub]
  exact (he.map_sub _ _).congr_right fun _ _ => by simp

/-- Reciprocity of defect for a quasi-additive equivalence and its inverse. -/
theorem reciprocity (he : B.QuasiAdditive (fun i p => e i p))
    (hx : x.Bounded) (hy : y.Bounded) :
    defect (fun i p => e i p) x y - length y =
      defect (fun i p => (e i).symm p) y x - length x :=
  le_antisymm (reciprocity_le (e := fun i => (e i).symm) he.symm hy hx) (reciprocity_le he hx hy)

variable [∀ i, AddCommGroup (Z i)]

theorem defect_zero_comp {z : StateFamily B Z} {f : ∀ i, X i → Y i} {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded)
    (hf : defect f x y = 0) (hg' : defect g y z = 0) :
    defect (fun i p => g i (f i p)) x z = 0 :=
  le_antisymm (by simpa [hf, hg'] using defect_comp f hg hx hy hz) (defect_nonneg ..)

theorem Admissible.retract {f : ∀ i, X i → Y i} {g : ∀ i, Y i → X i}
    (hx : x.Admissible) (hy : y.Bounded)
    (hf : B.QuasiAdditive f) (hfg : B.Near (fun i p => f i (g i p)) (fun _ => id))
    (hf' : defect f x y = 0) (hg' : defect g y x = 0) : y.Admissible := by
  refine ⟨hy, ?_, ?_⟩
  · rw [← defect_near hfg hy hy]
    exact defect_zero_comp hf hy hx.bounded hy hg' hf'
  · refine (defect_near ((hf.map_neg g).trans hfg.neg) hy hy).symm.trans ?_
    exact defect_zero_comp hf hy hx.bounded hy
      (defect_zero_comp Scale.QuasiAdditive.id.neg hy hx.bounded hx.bounded hg' hx.self_neg) hf'

variable [∀ i, Alphabet (Y i)]

/-- Capped image candidate: comparator with spectator at u. -/
@[expose] def forward (f : ∀ i, X i → Y i) (u : ℝ) (x : StateFamily B X) :=
  graphQuotient f x (anchor B Y u)

theorem Bounded.forward (hx : x.Bounded) (f : ∀ i, X i → Y i) (u : ℝ) :
    (forward f u x).Bounded :=
  hx.graphQuotient (live_anchor B Y u).bounded f

theorem Admissible.transit (hx : x.Admissible) (hc : Caps l u x)
    (he : B.QuasiAdditive (fun i p => e i p)) :
    let y := forward (fun i p => e i p) u x
    y.Admissible ∧ defect (fun i p => e i p) x y = 0 ∧ defect (fun i p => (e i).symm p) y x = 0 := by
  intro y
  have hy : y.Bounded := hx.bounded.forward _ _
  let g := fun i p => (e i).symm p
  let z := anchor B Y u
  have hz : z.Bounded := (live_anchor B Y u).bounded
  have hg : defect g y x = 0 := by
    apply le_antisymm _ (defect_nonneg ..)
    refine (defect_graphQuotient_out (fun i p => e i p) g x z x).trans ?_
    have near : B.Near (fun i (p : X i × Y i) => g i (e i p.1 + p.2))
        (fun i p => p.1 + g i p.2) :=
      (he.symm.map_add _ _).congr_right fun _ _ => by simp [g]
    rw [defect_near near (hx.bounded.pack hz) hx.bounded]
    refine (defect_row (fun _ => id) g x z x).trans ?_
    have zg : defect g z x = 0 :=
      defect_eq_zero_of_caps g (caps_anchor B Y le_rfl le_rfl).lower hc.upper
    rw [hx.self_id, zg, add_zero]
  have hf : defect (fun i p => e i p) x y = 0 := by
    apply le_antisymm _ (defect_nonneg ..)
    have hlen : y.length ≤ x.length := length_graphQuotient_of_equiv e x z
    have hr := reciprocity he hx.bounded hy
    dsimp only [g] at hg
    rw [hg] at hr
    exact (sub_le_sub_iff_right y.length).mp
      (by rw [hr]; exact sub_le_sub le_rfl hlen)
  exact ⟨hx.retract hy he (.of_forall fun _ _ => Equiv.apply_symm_apply ..) hf hg, hf, hg⟩

omit [∀ i, Alphabet (Y i)] in
theorem Admissible.move (hx : x.Admissible) (he : B.QuasiAdditive (fun i p => e i p))
    (h : (run e x).Bounded) :
    (run e x).Admissible ∧ defect (fun i p => e i p) x (run e x) = 0 ∧
      defect (fun i p => (e i).symm p) (run e x) x = 0 := by
  have hg : defect (fun i p => (e i).symm p) (run e x) x = 0 := by
    rw [defect_run]
    simp only [Equiv.symm_apply_apply]
    exact hx.self_id
  have hf : defect (fun i p => e i p) x (run e x) = 0 := by
    have hr := reciprocity he hx.bounded h
    rw [hg, length_run] at hr
    exact sub_left_inj.mp hr
  exact ⟨hx.retract h he (.of_forall fun _ _ => Equiv.apply_symm_apply ..) hf hg, hf, hg⟩

variable (e : ∀ i, X i ≃+ Y i)
omit [∀ i, Alphabet (Y i)]

theorem Caps.run (hx : Caps l u x) : Caps l u (run (fun i => (e i).toEquiv) x) :=
  hx.mono fun i h => h.run (e i)

theorem Bounded.run (hx : x.Bounded) : (run (fun i => (e i).toEquiv) x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.run e⟩

end StateFamily
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end

end

/-!
# Action of quasi-additive equivalences on limit states
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence.Schanuel
open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {s : Scale ι}
variable {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*} {W : ι → Type*}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]

variable {e : ∀ i, X i ≃ Y i}

/-- Alias to `QuasiAdditive` for equivalences. -/
abbrev QuasiAdditiveEquiv (s : Scale ι) (e : ∀ i, X i ≃ Y i) : Prop :=
  s.QuasiAdditive (fun i p => e i p)

namespace QuasiAdditiveEquiv

theorem quasi (he : s.QuasiAdditiveEquiv e) : s.QuasiAdditive (fun i p => e i p) := he

theorem refl : s.QuasiAdditiveEquiv (fun i => Equiv.refl (X i)) := QuasiAdditive.id

theorem symm (he : s.QuasiAdditiveEquiv e) : s.QuasiAdditiveEquiv (fun i => (e i).symm) :=
  he.quasi.symm

theorem trans (he : s.QuasiAdditiveEquiv e) {d : ∀ i, Y i ≃ Z i} (hd : s.QuasiAdditiveEquiv d) :
    s.QuasiAdditiveEquiv (fun i => (e i).trans (d i)) :=
  hd.quasi.comp he.quasi

theorem prod (he : s.QuasiAdditiveEquiv e) {d : ∀ i, Z i ≃ W i} (hd : s.QuasiAdditiveEquiv d) :
    s.QuasiAdditiveEquiv (fun i => (e i).prodCongr (d i)) :=
  he.quasi.prod hd.quasi

theorem addEquiv (e : ∀ i, X i ≃+ Y i) : s.QuasiAdditiveEquiv (fun i => (e i).toEquiv) :=
  QuasiAdditive.addEquiv e

end QuasiAdditiveEquiv

variable {U V : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
variable {f : ∀ i, U i → V i}

theorem QuasiAdditive.shear (hf : s.QuasiAdditive f) : s.QuasiAdditiveEquiv (fun i => shear (f i)) :=
  QuasiAdditive.fst.pair (QuasiAdditive.snd.sub (hf.comp .fst))

theorem QuasiAdditive.mix (hf : s.QuasiAdditive f) : s.QuasiAdditiveEquiv (fun i => mixQuot (f i)) :=
  (hf.row .id).pair .fst
end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

variable {e : ∀ i, X i ≃ Y i}

namespace StateFamily

theorem Represents.map {f : ∀ i, X i → Y i} {x : StateFamily B X} {y : StateFamily B Y}
    {a : LimitState B X} {b : LimitState B Y} (hx : x.Represents a) (hy : y.Represents b) (hf : B.QuasiAdditive f)
    (h : defect f x y = 0) : LimitState.Map f a b :=
  ⟨hf, (hx.defect_eq hy hf).symm.trans h⟩

end StateFamily

namespace LimitState

private theorem exists_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    ∃ b : LimitState B Y, Map (fun i p => e i p) a b ∧ Map (fun i p => (e i).symm p) b a := by
  obtain ⟨l, u, hc⟩ := a.live_rep.bounded
  obtain ⟨hy, h, k⟩ := a.live_rep.transit hc he.quasi
  exact ⟨_, a.represents.map hy.represents he.quasi h, hy.represents.map a.represents he.symm.quasi k⟩

open Classical in
/-- Relabel action via an equivalence (assumed quasi-additive in API). -/
def relabel (e : ∀ i, X i ≃ Y i) (a : LimitState B X) : LimitState B Y :=
  if he : B.QuasiAdditiveEquiv e then (exists_relabel he a).choose else anchor B Y 0

theorem map_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    Map (fun i p => e i p) a (relabel e a) := by
  rw [relabel, dite_eq_left he]
  exact (exists_relabel he a).choose_spec.1

theorem map_relabel_symm (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    Map (fun i p => (e i).symm p) (relabel e a) a := by
  rw [relabel, dite_eq_left he]
  exact (exists_relabel he a).choose_spec.2

variable {a a' : LimitState B X} {b : LimitState B Y} {c : LimitState B Z}

theorem le_relabel (he : B.QuasiAdditiveEquiv e) :
    b ≤ relabel e a ↔ Map (fun i p => e i p) a b :=
  ⟨fun h => (map_relabel he a).anti_right h,
    fun h => le_of_map_id ((h.comp (map_relabel_symm he a)).congr
      fun i => (e i).apply_symm_apply)⟩

theorem relabel_le (he : B.QuasiAdditiveEquiv e) :
    relabel e a ≤ b ↔ Map (fun i p => (e i).symm p) b a :=
  ⟨fun h => (map_relabel_symm he a).mono_left h,
    fun h => le_of_map_id (((map_relabel he a).comp h).congr
      fun i => (e i).apply_symm_apply)⟩

theorem relabel_eq_iff (he : B.QuasiAdditiveEquiv e) :
    relabel e a = b ↔ Map (fun i p => e i p) a b ∧ Map (fun i p => (e i).symm p) b a := by
  rw [le_antisymm_iff, and_comm, le_relabel he, relabel_le he]

theorem reciprocity (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => e i p) a b - length b =
      defect (fun i p => (e i).symm p) b a - length a :=
  StateFamily.reciprocity he.quasi a.live_rep.bounded b.live_rep.bounded

theorem length_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    length (relabel e a) = length a := by
  have h := reciprocity he a (relabel e a)
  rw [(map_relabel he a).vanishes, (map_relabel_symm he a).vanishes] at h
  exact sub_right_inj.mp h

theorem relabel_eq_of_length (he : B.QuasiAdditiveEquiv e)
    (h : Map (fun i p => e i p) a b) (h' : length a ≤ length b) :
    relabel e a = b :=
  (eq_of_length_le ((le_relabel he).mpr h) ((length_relabel he a).le.trans h')).symm

theorem map_from_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Y i → Z i} :
    Map f (relabel e a) c ↔ Map (fun i p => f i (e i p)) a c :=
  ⟨fun h => h.comp (map_relabel he a), fun h =>
    (h.comp (map_relabel_symm he a)).congr fun _ _ => congrArg _ (Equiv.apply_symm_apply ..)⟩

theorem map_to_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Z i → Y i} :
    Map f c (relabel e a) ↔ Map (fun i p => (e i).symm (f i p)) c a :=
  ⟨fun h => (map_relabel_symm he a).comp h, fun h =>
    ((map_relabel he a).comp h).congr fun _ _ => Equiv.apply_symm_apply ..⟩

theorem defect_from_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Y i → Z i} (hf : B.QuasiAdditive f)
    (a : LimitState B X) (c : LimitState B Z) :
    defect f (relabel e a) c = defect (fun i p => f i (e i p)) a c := by
  apply le_antisymm _ ((map_relabel he a).defect_comp_le hf c)
  simpa using (map_relabel_symm he a).defect_comp_le (hf.comp he.quasi) c

theorem defect_to_relabel (he : B.QuasiAdditiveEquiv e) (f : ∀ i, Z i → Y i)
    (c : LimitState B Z) (a : LimitState B X) :
    defect f c (relabel e a) = defect (fun i p => (e i).symm (f i p)) c a := by
  apply le_antisymm _ ((map_relabel_symm he a).defect_precomp_le f c)
  simpa using (map_relabel he a).defect_precomp_le (fun i p => (e i).symm (f i p)) c

theorem defect_via_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => e i p) a b = D b (relabel e a) :=
  (defect_from_relabel he .id a b).symm

theorem D_relabel (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    D (relabel e a) (relabel e a') = D a a' := by
  rw [← defect_via_relabel he, defect_to_relabel he]
  simp only [Equiv.symm_apply_apply]; rfl

theorem relabel_le_relabel (he : B.QuasiAdditiveEquiv e) :
    relabel e a ≤ relabel e a' ↔ a ≤ a' := by
  rw [le_def, D_relabel he, ← le_def]

theorem relabel_mono (he : B.QuasiAdditiveEquiv e) (h : a ≤ a') : relabel e a ≤ relabel e a' :=
  (relabel_le_relabel he).mpr h

theorem relabel_anchor (he : B.QuasiAdditiveEquiv e) (t : ℝ) :
    relabel e (anchor B X t) = anchor B Y t :=
  (relabel_eq_iff he).mpr ⟨map_anchor he.quasi t, map_anchor he.symm.quasi t⟩

theorem Band.relabel {l u : ℝ} (h : Band l u a) (he : B.QuasiAdditiveEquiv e) :
    Band l u (relabel e a) :=
  ⟨h.ordered,
    by rw [← relabel_anchor he]; exact relabel_mono he h.lower,
    by rw [← relabel_anchor he]; exact relabel_mono he h.upper⟩

theorem relabel_symm_cancel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    relabel (fun i => (e i).symm) (relabel e a) = a :=
  (relabel_eq_iff he.symm).mpr ⟨map_relabel_symm he a, map_relabel he a⟩

@[simp] theorem relabel_refl (a : LimitState B X) :
    relabel (fun _ => Equiv.refl _) a = a :=
  (relabel_eq_iff .refl).mpr ⟨map_self a, map_self a⟩

theorem relabel_trans {d : ∀ i, Y i ≃ Z i} (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d) (a : LimitState B X) :
    relabel (fun i => (e i).trans (d i)) a = relabel d (relabel e a) :=
  (relabel_eq_iff (he.trans hd)).mpr
    ⟨(map_relabel hd _).comp (map_relabel he _),
      (map_relabel_symm he _).comp (map_relabel_symm hd _)⟩

theorem relabel_near {d : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e)
    (h : B.Near (fun i p => e i p) (fun i p => d i p)) (a : LimitState B X) :
    relabel e a = relabel d a := by
  have hd : B.QuasiAdditiveEquiv d := h.quasi he.quasi
  exact relabel_eq_of_length he ((map_relabel hd a).of_near h.symm) (length_relabel hd a).ge

theorem relabel_prod {d : ∀ i, Z i ≃ W i} (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (a : LimitState B X) (c : LimitState B Z) :
    relabel (fun i => (e i).prodCongr (d i)) (pack a c) =
      pack (relabel e a) (relabel d c) :=
  (relabel_eq_iff (he.prod hd)).mpr
    ⟨(map_relabel he _).prod (map_relabel hd _),
      (map_relabel_symm he _).prod (map_relabel_symm hd _)⟩

theorem relabel_shift (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (s : ℝ) :
    relabel e (shift a s) = shift (relabel e a) s :=
  (relabel_eq_iff he).mpr ⟨(map_relabel he _).shift s, (map_relabel_symm he _).shift s⟩

theorem relabel_geo (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) (t : I) :
    relabel e (geo a a' t) = geo (relabel e a) (relabel e a') t :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).geo (map_relabel he _) t,
      (map_relabel_symm he _).geo (map_relabel_symm he _) t⟩

theorem relabel_inf (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    relabel e (a ⊓ a') = relabel e a ⊓ relabel e a' :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).inf (map_relabel he _),
      (map_relabel_symm he _).inf (map_relabel_symm he _)⟩

theorem relabel_sup (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    relabel e (a ⊔ a') = relabel e a ⊔ relabel e a' :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).sup (map_relabel he _),
      (map_relabel_symm he _).sup (map_relabel_symm he _)⟩

end LimitState

namespace StateFamily

variable {x : StateFamily B X} {a : LimitState B X}

theorem Represents.transit {l u : ℝ} (hx : x.Represents a) (hc : Caps l u x) (he : B.QuasiAdditiveEquiv e) :
    (forward (fun i p => e i p) u x).Represents (a.relabel e) := by
  obtain ⟨hy, h, k⟩ := hx.live.transit hc he.quasi
  exact ⟨hy, ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map hy.represents he.quasi h, hy.represents.map hx he.symm.quasi k⟩).symm⟩

theorem Represents.move (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : (run e x).Bounded) :
    (run e x).Represents (a.relabel e) := by
  obtain ⟨hy, h, k⟩ := hx.live.move he.quasi hy
  exact ⟨hy, ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map hy.represents he.quasi h, hy.represents.map hx he.symm.quasi k⟩).symm⟩

theorem Represents.run (hx : x.Represents a) (e : ∀ i, X i ≃+ Y i) :
    (run (fun i => (e i).toEquiv) x).Represents (a.relabel (fun i => (e i).toEquiv)) :=
  hx.move (.addEquiv e) (hx.live.bounded.run e)

end StateFamily

namespace LimitState

variable {f : ∀ i, X i → Y i} {a : LimitState B X} {b : LimitState B Y}

theorem Map.shear (hf : Map f a b) :
    relabel (fun i => shear (f i)) (pack a b) = pack a b :=
  relabel_eq_of_length hf.quasi.shear
    ((map_fst a b).pair ((map_snd a b).sub (hf.comp (map_fst a b)))) le_rfl

end LimitState
