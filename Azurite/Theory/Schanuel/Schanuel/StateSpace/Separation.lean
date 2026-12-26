/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/StateSpace/Separation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Bounds
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Alphabet
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Reading
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Tactic
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Grading

set_option linter.all false -- as in the upstream build

section

/-!
# The shear test (§D4)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

attribute [local instance] proveReading proveDefectLaw

lemma disp_free {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    displacement f x y = 0 ↔ Free (x ⊠ y) (shear f) :=
  dist_eq_zero

lemma disp_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    0 ≤ displacement f x y := dist_nonneg

lemma ok_defect_eq_zero_of_caps {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    defect f x y = 0 :=
  defect_eq_zero f x y (ok_fix_shear f hx hy)

lemma free_length {A : StateSpace} {X : Type} [AddCommGroup X] {x y : A X}
    (h : Free (x ⊠ y) (shear id)) : A.length y ≤ A.length x := by
  have h₀ : D y x = 0 := defect_eq_zero id x y h
  have h₁ : 0 ≤ D x y := defect_nonneg id y x
  linarith [D_sub x y]

lemma ok_Lower_le_length {A : StateSpace} {X : Type} {l : ℝ} {x : A X} (h : Lower l x) :
    l * width X ≤ A.length x := by
  have := A.alphabet x
  let := groupFor X
  rw [← A.length_anchor X l]
  apply free_length
  exact from_lower h id

lemma ok_Upper_length_le {A : StateSpace} {X : Type} [AddCommGroup X] {u : ℝ} {x : A X} (h : Upper u x) :
    A.length x ≤ u * width X := by
  have := A.alphabet x
  rw [← A.length_anchor X u]
  exact free_length (h id)

/-! ## Displacement estimate -/

lemma ok_displacement_sq_le {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    displacement f x y ^ 2 ≤ 2 * (u-l) * defect f x y := by
  have := A.alphabet y
  have hs := sub_nonneg.mpr hl
  have hy' : Upper _ _ := ok_Upper_shift hy (-(u-l))
  rw [show u + -(u-l) = l by ring] at hy'
  have hfix := ok_fix_shear f hx hy'
  have hd :
      dist (run (shear f) (x ⊠ y)) (x ⊠ A.shift y (-(u-l))) ^ 2 =
        (u-l)^2 * width Y := by
    rw [← hfix, dist_run, dist_pack_left, dist_comm, A.dist_shift_sq]
    rw [dist_self]
    ring
  have h := dist_shift_right (run (shear f) (x ⊠ y)) x (A.shift y (-(u-l))) hs
  rw [A.shift_shift, neg_add_cancel, A.shift_zero, hd, length_shift] at h
  rw [displacement, defect_run_expr]
  linear_combination h

/-! ## Signed swap -/

section

variable {A : StateSpace} {X : Type}

/-- Three-gate circuit: forward, reverse inverse, forward. -/
def weave (g : Perm (X × X)) : Perm (X × X) :=
  let d := prodComm X X
  (g.trans (d.trans (g.symm.trans d))).trans g

lemma toll_weave (g : Perm (X × X)) (x y : A X) :
    toll (x ⊠ y) (weave g) ≤ 2 * toll (x ⊠ y) g + toll (y ⊠ x) g := by
  let b := (prodComm X X).trans (g.symm.trans (prodComm X X))
  have hb : toll (x ⊠ y) b = toll (y ⊠ x) g := calc
    _ = toll (y ⊠ x) g.symm := by
      -- the order of ingredients is exchanged
      apply toll_via
      · exact run_swap x y
      · intro; rfl
    _ = _ := toll_symm ..
  refine (toll_trans _ (g.trans b) g).trans ?_
  have ht := toll_trans (x ⊠ y) g b
  rw [hb] at ht
  linarith

variable [AddCommGroup X]

lemma signed (x y : A X) :
    dist y x ^ 2 + dist (run (Equiv.neg X) x) y ^ 2 ≤
      (2 * displacement id x y + displacement id y x) ^ 2 := by
  have h : run (weave (shear id)) (x ⊠ y) = y ⊠ run (Equiv.neg X) x := by
    state_circuit
    apply Equiv.ext
    intro p
    simp [weave]
    rfl
  rw [← sq_pack, ← h]
  exact pow_le_pow_left₀ dist_nonneg (toll_weave (shear id) x y) 2

end

lemma ok_dist_le_displacement {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    dist x y ≤ 2 * displacement id x y + displacement id y x := by
  have := disp_nonneg id x y
  have := disp_nonneg id y x
  rw [dist_comm]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (signed x y)

lemma one_way {A : StateSpace} {X : Type} [AddCommGroup X] {x y : A X} {l u : ℝ}
    (h : Free (x ⊠ y) (shear id)) (hy : Lower l y) (hx : Upper u x) (hlu : l ≤ u)
    (d : dist (run (Equiv.neg X) x) y = dist y x) :
    dist y x ^ 2 ≤ (u-l) * (A.length x - A.length y) := by
  have e : defect id y x = A.length x - A.length y := by
    have h₀ := defect_eq_zero id x y h
    rw [← D_sub, D, D, h₀, sub_zero]
  have s := signed x y
  rw [d, (disp_free ..).mpr h, mul_zero, zero_add] at s
  have ht := ok_displacement_sq_le id hy hx hlu
  rw [e] at ht
  linarith

lemma ok_Caps_dist_upper {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    dist x (A.anchor X u) ^ 2 ≤ (u-l) * (u * width X - A.length x) := by
  rw [← A.length_anchor X u]
  apply one_way (hx.upper id) hx.lower (ok_upper_anchor A u) hx.ordered
  rw [run_anchor, dist_comm]

lemma ok_Caps_dist_lower {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    dist x (A.anchor X l) ^ 2 ≤ (u-l) * (A.length x - l * width X) := by
  rw [← A.length_anchor X l, dist_comm]
  apply one_way (from_lower hx.lower id) (ok_lower_anchor A l) hx.upper hx.ordered
  rw [dist_comm, ← A.run_anchor (Equiv.neg X) l, dist_run, run_anchor]

/-! ## Perturbation estimates -/

/-- Refinement bounds defect in terms of area cost for sending the label-function:
the joint entropy of the target with that label-function is unchanged by shear. -/
lemma defect_le_sqrt {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) (x : A X) (y : A Y) :
    defect f x y ≤ √(shannon f) * displacement f x y := by
  have := A.alphabet y
  have hr : Refines (Prod.map f (id : Y → Y)) Prod.snd :=
    fun _ _ h => congrArg (Prod.snd : Y × Y → Y) h
  have hs : entropy (x ⊠ y) (Prod.map f id) =
      entropy (run (shear f) (x ⊠ y)) (Prod.map f id) :=
    lineup_map (shear id) (e := shear f) rfl (fun _ => rfl)
  have h := entropy_refines_lip hr (x ⊠ y) (run (shear f) (x ⊠ y))
  rw [hs, total_right, shannon_prod, shannon_id, shannon_snd, add_sub_cancel_right,
    dist_comm] at h
  rw [defect_run_expr, displacement]
  linarith

lemma ok_defect_le {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    defect f x y ≤ 8 * (u-l) * shannon f := by
  have ht := sub_nonneg.mpr hl
  have hf := shannon_nonneg f
  calc
    _ ≤ 2 * (u-l) * shannon f := by
      rcases (defect_nonneg f x y).eq_or_lt with he | he
      · rw [← he]
        positivity
      apply le_of_mul_le_mul_right _ he
      rw [← pow_two]
      refine (pow_le_pow_left₀ he.le (defect_le_sqrt ..) 2).trans ?_
      rw [mul_pow, Real.sq_sqrt hf]
      linear_combination (shannon f) * ok_displacement_sq_le f hx hy hl
    _ ≤ _ := by gcongr; norm_num

lemma ok_defect_le_perturb {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f g : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    defect f x y ≤ defect g x y + 8 * (u-l) * shannon (fun p => f p - g p) := by
  have := A.alphabet y
  have h := defect_add g (fun p => f p - g p) x y (A.anchor Y u)
  have k := ok_defect_le (fun p => f p - g p) hx (ok_upper_anchor A u) hl
  have hz : D y (A.anchor Y u) = 0 := defect_eq_zero _ _ _ (hy id)
  rw [hz, add_zero] at h
  simp only [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl k)

lemma ok_entropy_le_perturb {A : StateSpace} {X K Y : Type} [Alphabet X] [AddCommGroup Y] [Alphabet Y]
    (e : X × Y ≃ Y × K) (f : X → Y)
    {l u : ℝ} {x : A X} {y : A Y} (hx : Lower l x) (hy : Caps l u y) :
    entropy (x ⊠ y) (fun p => (e p).1) ≤
    entropy (x ⊠ y) (fun p => p.2 - f p.1) +
      8 * (u-l) * shannon (fun p => (e p).1 - (p.2 - f p.1)) := by
  let z := A.anchor Y u
  let g (p : X × Y) := (e p).1 - (p.2 - f p.1)
  refine (entropy_key (x ⊠ y) z e g Equiv.addRight).trans ?_
  refine add_le_add (le_of_eq ?_) (ok_defect_le g (ok_Lower_pack hx hy.lower)
    (ok_upper_anchor A u) hy.ordered)
  have h := (free (hy.upper id)).inv
  have h' : x ⊠ run (shear id).symm (z ⊠ y) = x ⊠ z ⊠ y :=
    congrArg (x ⊠ ·) h.eq
  calc
    _ = entropy (x ⊠ run (shear id).symm (z ⊠ y)) (fun p => p.2.2 - f p.1) := by
      apply lineup
      · route_state
      · intro p
        simp [g]
        abel
    _ = _ := by
      rw [h', ← entropy_pack_left (x ⊠ y) z]
      apply lineup
      · route_state
      · intro; rfl

theorem proveControlLaw : ControlLaw where
  Lower_mono := @ok_Lower_mono
  Upper_mono := @ok_Upper_mono
  Caps_mono := @ok_Caps_mono
  lower_pack := @ok_lower_pack
  Lower_pack := @ok_Lower_pack
  Lower_run := @ok_Lower_run
  Lower_shift := @ok_Lower_shift
  upper_pack := @ok_upper_pack
  Upper_pack := @ok_Upper_pack
  Upper_run := @ok_Upper_run
  isClosed_caps := @ok_isClosed_caps
  Caps_pack := @ok_Caps_pack
  Caps_run := @ok_Caps_run
  Caps_shift := @ok_Caps_shift
  Lower_chord := @ok_Lower_chord
  lower_wCenter := @ok_lower_wCenter
  Caps_chord := @ok_Caps_chord
  caps_wCenter := @ok_caps_wCenter
  lower_iff := @ok_lower_iff
  upper_iff := @ok_upper_iff
  lower_anchor := @ok_lower_anchor
  upper_anchor := @ok_upper_anchor
  caps_anchor := @ok_caps_anchor
  lower_read := @ok_lower_read
  Lower_le_length := @ok_Lower_le_length
  Upper_length_le := @ok_Upper_length_le
  displacement_sq_le := @ok_displacement_sq_le
  fix_shear := @ok_fix_shear
  defect_eq_zero_of_caps := @ok_defect_eq_zero_of_caps
  defect_le := @ok_defect_le
  defect_le_perturb := @ok_defect_le_perturb
  entropy_le_perturb := @ok_entropy_le_perturb
  dist_le_displacement := @ok_dist_le_displacement
  Caps_dist_lower := @ok_Caps_dist_lower
  Caps_dist_upper := @ok_Caps_dist_upper

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
end
end

end

section

/-!
# Grading and triangular gates (§D)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

attribute [local instance] proveReading proveDefectLaw proveControlLaw proveSplitLaw proveGradeLaw

/-!
When grading after two different gates whose discrepancy respects the first coordinate,
we can forget the discrepancy provided it is free after raising.
-/

section
variable {A : StateSpace} {X Q K Y R L T : Type}

lemma grade_eq_of_raise (x y : A (Q × K)) (s : ℝ≥0) (h : raise s x = raise s y) :
    grade x = grade y := by
  apply dist_eq_zero.mp
  rw [← raise_isometry s (grade_product x) (grade_product y), ← grade_raise, ← grade_raise, h, dist_self]

/-- Flow to a statistic makes the statistic hotter (for control purposes). -/
lemma send_wave [Alphabet T] {l : ℝ} {x : A X} (hx : Lower l x) (π : X → Q)
    (s : ℝ≥0) (g : Q → Perm T) :
    Free (wave π s x ⊠ A.anchor T (l+s)) (byKey (g ∘ π)) := by
  have h := (free (hx (g ∘ π))).wave (Prod.map π id) s (byKey g) fun _ => rfl
  rwa [wave_prod, wave_id, shift_anchor] at h

def Responds (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L) : Prop :=
  gradeQuotient d (run f x) = run g (gradeQuotient e x) ∧ gradeKernel d (run f x) = run h (gradeKernel e x)

lemma correct [Alphabet T] [AddCommGroup T]
    (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    {l u : ℝ} {x : A X} (hx : Lower l x) (lu : l ≤ u)
    (b : T → Perm X) (add : ∀ r t p, b (r+t) p = b r (b t p))
    (stable : ∀ t p, (e (b t p)).1 = (e p).1)
    (upper : Free (A.anchor T u ⊠ x) (byKey b))
    (α : Q → T)
    (k : ∀ q k, d (f (b (α q) (e.symm (q,k)))) = (g q, h k)) :
    Responds e d x f g h := by
  let π p := (e p).1
  let a := f.trans d
  let c := e.trans (prodCongr g h)
  let m := c.trans a.symm
  have am p : a (m p) = c p := a.apply_symm_apply _
  have m_eq p : m p = b (α (π p)) p := by
    obtain ⟨⟨q,r⟩,rfl⟩ := e.symm.surjective p
    apply a.injective
    rw [am]
    simp [π, c, a, k]
  have cp p : (c p).1 = g (π p) := rfl
  have ap p : (a p).1 = g (π p) := by
    obtain ⟨p,rfl⟩ := m.surjective p
    rw [am, cp, m_eq]
    exact congrArg g (stable _ _).symm
  let s : ℝ≥0 := ⟨u-l, sub_nonneg.mpr lu⟩
  have free_m : Free (wave π s x) m := by
    apply echo (A.anchor T u) (fun p => α (π p)) b _ _ add
      (fun t p => congrArg α (stable t p)) m_eq
    · have hs : l+s = u := add_sub_cancel l u
      have send := send_wave hx π s (fun q => Equiv.subRight (α q))
      rw [hs] at send
      exact send
    · rw [← wave_right]
      apply upper.wave _ _ (Equiv.refl Q) fun p => stable p.1 p.2
  have eq : grade (run a x) = grade (run c x) := by
    apply grade_eq_of_raise _ _ s
    have ac := run_target free_m.eq c a fun p => (am p).symm
    rw [run_wave _ _ _ cp, run_wave _ _ _ ap] at ac
    exact ac.symm
  rw [run_trans f d, run_trans e (prodCongr g h),
      grade_run, grade_pack e, run_prod] at eq
  exact grade_agrees _ _ _ _ eq

variable [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
  {e : X ≃ Q × K} (he : GoodChart e)

def slide (he : GoodChart e) (k : K) : Perm X :=
  Equiv.addRight (he.incl k)

lemma slide_add (r t : K) (p : X) :
    slide he (r+t) p = slide he r (slide he t p) := by
  simp [slide, add_assoc, add_comm (he.incl r)]

lemma slide_stable (t : K) (p : X) :
    (e (slide he t p)).1 = (e p).1 := by
  simp [slide, he.add]

lemma slide_symm (t : K) (q : Q) (k : K) :
    slide he t (e.symm (q,k)) = e.symm (q,k+t) :=
  he.add_symm q k t

lemma slide_upper [Alphabet K] {u : ℝ} {x : A X} (hx : Upper u x) :
    Free (A.anchor K u ⊠ x) (byKey (slide he)) := by
  apply (free (hx he.incl)).inv.same
  intro; rfl

end

section

variable {A : StateSpace} {X Q K Y R L : Type}
  [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]

def Accepted (e : X ≃ Q × K) (d : Y ≃ R × L)
    (x : A X) (y : A Y) (f : X → Y) (g : Q → R) (h : K → L) : Prop :=
  Responds (zipChart e d) (zipChart e d) (x ⊠ y) (shear f) (shear g) (shear h)

variable {e : X ≃ Q × K} {d : Y ≃ R × L} {x : A X} {y : A Y}
  {f : X → Y} {g : Q → R} {h : K → L}

lemma accept_exact (k : ∀ q t r s,
    d (d.symm (r,s) - f (e.symm (q,t))) = (r - g q, s - h t)) :
    Accepted e d x y f g h := by
  apply pair_run
  intro qr ts
  simp [k]

lemma accept (hd : GoodChart d) (H : Triangular e d f g h)
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    Accepted e d x y f g h := by
  obtain ⟨a,k⟩ := H
  obtain ⟨c,sub⟩ := hd.sub
  have := (alphabets (run d y)).2
  let b (t : L) := (Equiv.refl X).prodCongr (slide hd t)
  let α (p : Q × R) := a p.1 - c p.2 (g p.1)
  refine correct _ _ _ _ _ (hx.pack hy.lower) hy.ordered b ?_ ?_ ?_ α ?_
  · intro r t p; exact Prod.ext rfl (slide_add hd r t p.2)
  · intro t p; simp [b, slide_stable]
  · apply ((slide_upper hd hy.upper).pad x).via
    · route_state
    · intro; rfl
  · rintro ⟨q,r⟩ ⟨t,s⟩
    have k' : f (e.symm (q,t)) = d.symm (g q, h t + a q) := by
      apply d.injective
      simp [k]
    simp [b, α, slide_symm, k', sub]
    abel

lemma Accepted.zero (H : Accepted e d x y f g h) (hz : Free (x ⊠ y) (shear f)) :
    Free (gradeQuotient e x ⊠ gradeQuotient d y) (shear g) ∧
    Free (gradeKernel e x ⊠ gradeKernel d y) (shear h) := by
  obtain ⟨q,k⟩ := H
  rw [hz.eq, gradeQuotient_zip] at q
  rw [hz.eq, gradeKernel_zip] at k
  exact ⟨q.symm, k.symm⟩

lemma Accepted.cost (H : Accepted e d x y f g h) :
    defect g (gradeQuotient e x) (gradeQuotient d y) +
    defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y := by
  have hg := entropy_grade (zipChart e d) (run (shear f) (x ⊠ y)) Prod.snd Prod.snd
  rw [H.1, H.2, gradeQuotient_zip, gradeKernel_zip, entropy_run, entropy_run, entropy_run] at hg
  unfold defect
  rw [add_add_add_comm, grade_length]
  refine add_le_add (hg.trans_eq ?_) le_rfl
  exact entropy_congr _ (fun _ _ hz => d.injective hz) (fun _ _ hz => congrArg d hz)

lemma accept_outQ (e : X ≃ Q × K) (x : A X) (y : A Y) (g : Q → Y) :
    Accepted e (allQ Y) x y (fun p => g (e p).1) g (fun _ => 0) := by
  apply accept_exact
  intros; simp

lemma accept_inK (hd : GoodChart d) (x : A X) (y : A Y) (h : X → L) :
    Accepted (allK X) d x y (fun p => d.symm (0,h p)) (fun _ => 0) h := by
  apply accept_exact
  intro _ t r s
  rw [allK_symm_apply, sub_zero, sub_eq_add_neg, ← hd.incl_apply, ← map_neg hd.incl,
    hd.incl_apply, hd.add_symm, d.apply_symm_apply, sub_eq_add_neg]

lemma accept_inQ (hd : GoodChart d) {l u : ℝ} (hx : Lower l x) (hy : Caps l u y)
    (f : X → Y) (g : X → R) (k : ∀ p, (d (f p)).1 = g p) :
    Accepted (allQ X) d x y f g (fun _ => 0) := by
  refine accept hd ⟨fun p => (d (f p)).2, fun p _ => ?_⟩ hx hy
  rw [allQ_symm_apply, zero_add]
  exact Prod.ext (k p) rfl

lemma accept_outK (e : X ≃ Q × K) {l u : ℝ} (hx : Lower l x) (hy : Caps l u y)
    (f : X → Y) (h : K → Y) (a : Q → Y) (k : ∀ q t, f (e.symm (q,t)) = h t + a q) :
    Accepted e (allK Y) x y f (fun _ => 0) h :=
  accept GoodChart.allK ⟨a, fun q t => Prod.ext rfl (k q t)⟩ hx hy

end

lemma ok_defect_grade {A : StateSpace} {X Q K Y R L : Type} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
    {e : X ≃ Q × K} {d : Y ≃ R × L}
    {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
    (H : Triangular e d f g h) {x : A X} {y : A Y}
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    defect g (gradeQuotient e x) (gradeQuotient d y) +
    defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y :=
  (accept hd H hx hy).cost

lemma ok_defect_gradeQuotient_out {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
    (e : X ≃ Q × K) (x : A X) (y : A Y) (f : Q → Y) :
    defect f (gradeQuotient e x) y ≤ defect (fun p => f (e p).1) x y := by
  simpa only [defect_zero, add_zero, gradeQuotient_allQ] using (accept_outQ e x y f).cost

lemma ok_defect_gradeKernel_in {A : StateSpace} {X Q K Y : Type} [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y]
    {e : Y ≃ Q × K} (he : GoodChart e)
    (x : A X) (y : A Y) (f : X → K) :
    defect f x (gradeKernel e y) ≤ defect (fun p => e.symm (0, f p)) x y := by
  simpa only [defect_zero, zero_add, gradeKernel_allK] using (accept_inK he x y f).cost

lemma ok_defect_gradeQuotient_in {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    {l u : ℝ} {x : A X} (hx : Caps l u x) :
    defect (fun p => (e p).1) x (gradeQuotient e x) ≤ D x x := by
  have H := (accept_inQ he hx.lower hx id (fun p => (e p).1) (fun _ => rfl)).cost
  rw [defect_zero, add_zero, gradeQuotient_allQ] at H
  exact H

lemma ok_defect_gradeKernel_out {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    {l u : ℝ} {x : A X} (hx : Caps l u x) :
    defect (fun k => e.symm (0, k)) (gradeKernel e x) x ≤ D x x := by
  have H := (accept_outK e hx.lower hx id (fun k => e.symm (0,k)) (fun q => e.symm (q,0))
    (fun q k => (he.split q k).trans (add_comm ..))).cost
  rw [defect_zero, zero_add, gradeKernel_allK] at H
  exact H

/-! ## Caps and grading -/

lemma ok_Lower_gradeQuotient {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
    Lower l (gradeQuotient e x) := by
  have := (alphabets (run e x)).1
  let := groupFor Q
  rw [lower_iff]
  have H := ((accept_outQ e x (A.anchor Q l) id).zero (from_lower hx _)).1
  rw [gradeQuotient_allQ] at H
  exact H

section

variable {A : StateSpace} {X Q K : Type} [AddCommGroup K]

lemma lowerK_from [Alphabet K] (e : X ≃ Q × K) {l t : ℝ} {x : A X}
    (hx : Lower l x) (ht : l ≤ t)
    (f : X → K) (a : Q → K) (k : ∀ q r, f (e.symm (q,r)) = r + a q)
    (hf : Free (x ⊠ A.anchor K t) (shear f)) :
    Lower t (gradeKernel e x) := by
  have H := ((accept_outK e hx (caps_anchor A ht le_rfl) f id a k).zero hf).2
  rw [gradeKernel_allK] at H
  rw [lower_iff]; exact H

variable [AddCommGroup X] [AddCommGroup Q]

lemma upperQ_from [Alphabet Q] {e : X ≃ Q × K} (he : GoodChart e) {l u t : ℝ} {x : A X}
    (hx : Caps l u x) (ht : l ≤ t)
    (f : Q → X) (k : ∀ q, (e (f q)).1 = q)
    (hf : Free (A.anchor Q t ⊠ x) (shear f)) :
    Upper t (gradeQuotient e x) := by
  have H := ((accept_inQ he (Lower.mono (lower_anchor A t) ht) hx f id k).zero hf).1
  rw [gradeQuotient_allQ] at H
  rw [upper_iff]; exact H

end

lemma ok_Lower_gradeKernel {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
    Lower l (gradeKernel e x) := by
  have := (alphabets (run e x)).2
  let := groupFor K
  apply lowerK_from e hx le_rfl (fun p => (e p).2) (fun _ => 0)
  · intros; simp
  · exact from_lower hx _

lemma ok_Caps_gradeQuotient {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {x : A X} (hx : Caps l u x)
    {e : X ≃ Q × K} (he : GoodChart e) :
    Caps l u (gradeQuotient e x) := by
  have := (alphabets (run e x)).1
  refine ⟨hx.ordered, ok_Lower_gradeQuotient hx.lower e, ?_⟩
  apply upperQ_from he hx hx.ordered (fun q => e.symm (q,0))
  · intro; simp
  · exact hx.upper _

lemma ok_Caps_gradeKernel {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {x : A X} (hx : Caps l u x)
    {e : X ≃ Q × K} (he : GoodChart e) :
    Caps l u (gradeKernel e x) := by
  refine ⟨hx.ordered, ok_Lower_gradeKernel hx.lower e, ?_⟩
  intro T _ f
  have H := ((accept_inK he (A.anchor T u) x f).zero (free (hx.upper _))).2
  rwa [gradeKernel_allK] at H

lemma ok_upper_gradeQuotient_mix {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X)
    {u : ℝ} {y : A Y} (hy : Upper u y) :
    Upper u (gradeQuotient (mixQuot f) (x ⊠ y)) := by
  intro T _ g
  let a := A.anchor T u
  let b (t : T) := (Equiv.refl X).prodCongr (Equiv.subRight (g t))
  have hb : Free (a ⊠ x ⊠ y) (byKey b) := by
    apply ((free (hy g)).pad x).via
    · change run _ (A.anchor T u ⊠ x ⊠ y) = _
      route_state
    · intro; rfl
  let c := zipChart (allQ T) (mixQuot f)
  have h : ∀ q k, c (byKey b (c.symm (q,k))) = (shear g q, Equiv.refl _ k) := by
    rintro ⟨t,r⟩ ⟨_,s⟩
    simp [c, b, ← add_sub_assoc]
  have H := gradeQuotient_run c c _ _ _ h (a ⊠ x ⊠ y)
  unfold c at H
  rw [hb.eq, gradeQuotient_zip, gradeQuotient_allQ] at H
  exact H.symm

/-! ## Comparator -/

lemma ok_length_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    A.length (lowOut x y) = A.length x - D x y := by
  have h := entropy_run (prodComm X X) (y ⊠ x) (fun p => p.1 - p.2)
  have swap : run (prodComm X X) (y ⊠ x) = x ⊠ y := run_swap y x
  rw [swap] at h
  rw [lowOut, gradeQuotient_length, D, defect, sub_add_eq_sub_sub_swap, sub_self, zero_sub]
  exact congrArg Neg.neg h

lemma common_caps {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x y : A X} (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (min l l') (max u u') (x ⊠ y) :=
  (hx.mono (min_le_left ..) (le_max_left ..)).pack (hy.mono (min_le_right ..) (le_max_right ..))

lemma ok_Caps_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (min l l') (min u u') (lowOut x y) := by
  have := A.alphabet x
  have h := common_caps hx hy
  refine ⟨min_le_min hx.ordered hy.ordered, ok_Lower_gradeQuotient h.lower _, ?_⟩
  rcases min_choice u u' with h1|h2
  · rw [h1]
    apply upperQ_from GoodChart.diff h ((min_le_left ..).trans hx.ordered) (fun p => (p,0))
    · intro; simp
    · apply ((free (hx.upper id)).pad y).via
      · route_state
      · intro; simp
  · rw [h2]
    apply upperQ_from GoodChart.diff h ((min_le_right ..).trans hy.ordered) (fun p => (0,-p))
    · intro; simp
    · apply ((free (hy.upper (fun p : X => -p))).pad x).via
      · route_state
      · intro; simp

lemma ok_Caps_highOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (max l l') (max u u') (highOut x y) := by
  have := A.alphabet x
  have h := common_caps hx hy
  refine ⟨max_le_max hx.ordered hy.ordered, ?_, (ok_Caps_gradeKernel h GoodChart.diff).upper⟩
  rcases max_choice l l' with h1|h2
  · rw [h1]
    apply lowerK_from (diffChart X) h.lower (min_le_left ..) Prod.fst id
    · intros; exact add_comm _ _
    · apply ((from_lower hx.lower id).pad y).via
      · route_state
      · intro; rfl
  · rw [h2]
    apply lowerK_from (diffChart X) h.lower (min_le_right ..) Prod.snd (fun _ => 0)
    · intros; simp
    · apply ((from_lower hy.lower id).pad x).via
      · route_state
      · intro; rfl

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
end
end

end

/-!
# Quantitative splitting after raising
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

attribute [local instance] proveReading proveDefectLaw proveControlLaw proveSplitLaw proveGradeLaw

/-- Grading a keyed product state with an anchor.
The key becomes perfectly usable after flowing the first register. -/
lemma grade_key {A : StateSpace} {Q K : Type} [Alphabet K] {l : ℝ} {q : A Q}
    (hq : Lower l q) (g : Q → Perm K) (t : ℝ) :
    grade (run (byKey g) (q ⊠ A.anchor K t)) = q ⊠ A.anchor K t := by
  let s := (t-l).toNNReal
  have hot : Lower t (A.shift q s) := by
    apply Lower.mono (hq.shift s)
    have : t-l ≤ s := by simp [s]
    linarith
  refine (grade_eq_of_raise _ (q ⊠ A.anchor K t) s ?_).trans (grade_fixed _ ?_)
  · rw [raise_wave, ← run_wave _ _ (f := Prod.fst) (Equiv.refl Q) (fun _ => rfl),
      ← raise_wave, raise_pack]
    exact hot g
  · exact ⟨_,_,rfl⟩

lemma ok_dist_capUpper {A : StateSpace} {X Y : Type} [AddCommGroup Y] [Alphabet Y]
    (e : X ≃ Y) {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
    dist (gradeQuotient (mixQuot e) (x ⊠ A.anchor Y t)) (run e x) ≤
    displacement id (A.anchor Y t) (run e x) := by
  have := A.alphabet x
  let b := A.anchor Y t ⊠ run e x
  let swap := (prodComm Y Y).trans (e.symm.prodCongr (Equiv.refl Y))
  have actual : run swap b = x ⊠ A.anchor Y t := by
    unfold b
    state_circuit
    apply Equiv.ext; rintro ⟨_,_⟩; simp [swap]
  let z := run swap (run (shear id) b)
  let g (q : Y) := e.trans ((Equiv.subLeft q).trans e.symm)
  have ideal : run (mixQuot e) z = run (byKey g) (run e x ⊠ A.anchor X t) := by
    rw [← A.run_anchor e.symm]
    unfold z b
    state_circuit
    apply Equiv.ext; rintro ⟨_,_⟩; simp [swap,g]
  have agree : gradeQuotient (mixQuot e) z = run e x :=
    (grade_agrees _ _ _ _ ((congrArg grade ideal).trans (grade_key (hx.run e) g t))).1
  conv_lhs => arg 2; rw [← agree]
  refine (dist_gradeQuotient _ _ _).trans_eq ?_
  rw [dist_comm, ← actual]
  exact dist_run swap (run (shear id) b) b

lemma ok_dist_gradeQuotient_mix {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
    {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
    dist (gradeQuotient (mixQuot id) (x ⊠ A.anchor X t)) x ≤ displacement id (A.anchor X t) x := by
  have h := ok_dist_capUpper (Equiv.refl X) hx t
  rw [show run (Equiv.refl X) x = x from run_id x] at h
  exact h

/-! ## Pure kernel shear -/

section

variable {A : StateSpace} {X Q K : Type}
  [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K] {e : X ≃ Q × K}

lemma pure_cost (he : GoodChart e) {l u : ℝ} {x : A X} (hx : Caps l u x)
    (s : ℝ≥0) (hs : u-l ≤ s) :
    let π p := (e p).1
    let y := wave π s x
    toll (y ⊠ y) (shear (fun p => he.incl (e p).2)) ≤ displacement id x x := by
  intro π y
  have := A.alphabet x
  let f (q : Q) := e.symm (q,0)
  let g := shear (f ∘ π)
  have key : Free (y ⊠ x) g := by
    apply relay (A.anchor X (l+s))
    · exact send_wave hx.lower π s (fun q => Equiv.subRight (f q))
    · exact Upper.mono hx.upper (by linarith : u ≤ l + s) id
  let k := shear (fun p => he.incl (e p).2)
  have k_eq : k = g.symm.trans (shear id) := by
    apply Equiv.ext
    rintro ⟨p,r⟩
    obtain ⟨⟨q,t⟩,rfl⟩ := e.symm.surjective p
    simp [k,g,π,f,he.incl_apply]
    rw [he.split q t]
    abel
  calc
    toll (y ⊠ y) k ≤ toll (y ⊠ x) k := by
      rw [show y ⊠ y = wave (fun p => π p.2) s (y ⊠ x) from (wave_right π s x y).symm]
      apply toll_wave _ _ _ _ (Equiv.refl Q)
      intro p
      simp [π,k, ← he.proj_apply, he.incl_apply]
    _ = toll (y ⊠ x) (shear id) := by rw [k_eq, toll, run_trans, key.inv.eq]; rfl
    _ ≤ toll (x ⊠ x) (shear id) := by
      unfold y
      rw [← wave_left]
      exact toll_wave _ _ _ _ (Equiv.refl Q) (fun _ => rfl)

end

section

variable {A : StateSpace} {Q K : Type} [AddCommGroup K]

def wash (Q K : Type) [AddCommGroup K] : Perm ((Q × K) × (Q × K)) :=
  byKey (fun p => (Equiv.refl Q).prodCongr (Equiv.subRight p.2))

lemma weave_wash (x y : A (Q × K)) :
    run (weave (wash Q K)) (x ⊠ y) =
     run ((Equiv.refl (Q × K)).prodCongr (prodComm K Q))
      (run (prodProdProdComm ..)
        (run ((Equiv.refl Q).prodCongr (Equiv.neg K)) x ⊠ run (prodComm Q K) y)) := by
  state_circuit
  apply Equiv.ext
  rintro ⟨⟨_,_⟩,_,_⟩
  simp [weave, wash]

lemma weave_splits (x y : A (Q × K)) :
    ∃ p ∈ products, ∃ v : A (Q × K),
      splitState (run (weave (wash Q K)) (x ⊠ y)) = p ⊠ v := by
  rw [weave_wash, split_run, split_tensor]
  unfold splitState
  rw [shuffle, run_prod]
  exact ⟨_, ⟨_,_, run_id _⟩, _, rfl⟩

lemma wash_bound (x : A (Q × K)) :
    dist x (grade x) ≤ 6 * toll (x ⊠ x) (wash Q K) := by
  let d := toll (x ⊠ x) (wash Q K)
  obtain ⟨p,hp,v,h⟩ := weave_splits x x
  have hxp : dist x p ≤ 3*d := calc
    _ ≤ dist (x ⊠ x) (p ⊠ v) := by
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [sq_pack]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ toll (x ⊠ x) (weave (wash Q K)) := by
      have hs := dist_split (run (weave (wash Q K)) (x ⊠ x)) (x ⊠ x)
      rw [h, split_pack, dist_comm] at hs
      exact hs
    _ ≤ 2*d + d := toll_weave _ _ _
    _ = _ := by ring
  have c := grade_contract x p
  rw [grade_fixed p hp] at c
  change _ ≤ 6*d
  linarith [dist_triangle_right x (grade x) p]

end

lemma ok_separation {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {e : X ≃ Q × K} (he : GoodChart e)
    {x : A X} (hx : Caps l u x) {s : ℝ≥0} (hs : u-l ≤ s) :
    dist (raise s (run e x)) (A.shift (gradeQuotient e x) s ⊠ gradeKernel e x) ≤ 6 * displacement id x x := by
  rw [← raise_pack, ← grade_pack, ← grade_raise]
  refine (wash_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let y := wave (fun p => (e p).1) s x
  have eq : raise s (run e x) = run e y :=
    (run_wave s x (g := Prod.fst) (e := e) (f := fun p => (e p).1) (Equiv.refl Q) (fun _ => rfl)).symm
  rw [eq]
  refine Eq.trans_le ?_ (pure_cost he hx s hs)
  symm
  apply toll_via (run_prod e e y y)
  rintro ⟨p,r⟩
  obtain ⟨⟨q,k⟩,rfl⟩ := e.symm.surjective r
  simp [wash, sub_eq_add_neg]
  rw [← map_neg, he.incl_apply, he.add_symm, e.apply_symm_apply]

theorem proveFlagLaw : FlagLaw where
  defect_grade := @ok_defect_grade
  Lower_gradeQuotient := @ok_Lower_gradeQuotient
  Lower_gradeKernel := @ok_Lower_gradeKernel
  upper_gradeQuotient_mix := @ok_upper_gradeQuotient_mix
  Caps_gradeQuotient := @ok_Caps_gradeQuotient
  Caps_gradeKernel := @ok_Caps_gradeKernel
  length_lowOut := @ok_length_lowOut
  Caps_lowOut := @ok_Caps_lowOut
  Caps_highOut := @ok_Caps_highOut
  dist_gradeQuotient_mix := @ok_dist_gradeQuotient_mix
  separation := @ok_separation
  defect_gradeQuotient_out := @ok_defect_gradeQuotient_out
  defect_gradeKernel_in := @ok_defect_gradeKernel_in
  defect_gradeQuotient_in := @ok_defect_gradeQuotient_in
  defect_gradeKernel_out := @ok_defect_gradeKernel_out
  dist_capUpper := @ok_dist_capUpper

/-- Wire calculus on any StateSpace. -/
theorem proveCalculus : Facts :=
  @Facts.mk proveReading proveDefectLaw proveControlLaw proveSplitLaw proveGradeLaw proveFlagLaw

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
