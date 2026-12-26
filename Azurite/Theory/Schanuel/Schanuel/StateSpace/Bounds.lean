/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/StateSpace/Bounds.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Reading
import Azurite.Theory.Schanuel.Schanuel.CAT.Busemann
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Tactic
public import Azurite.Theory.Schanuel.Schanuel.DigitPhase.LoopCost

set_option linter.all false -- as in the upstream build

section

/-!
# Shear defects and entropy (§D3)
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

attribute [local instance] proveReading

section

variable {X Y Z W : Type}

/-- Synthesizes a gate in goals of the form `run ?gate s = t` with assignable
metavariable `?gate` and states `s,t` made of the same atomic states (matches
occurrences greedily in case of repeats; see `state_circuit`). -/
scoped macro "route_state" : tactic =>
  `(tactic| (state_circuit; first | exact self_seq_inv_cancel _ _ | rfl))

variable {A : StateSpace} {x : A X} {y : A Y}

lemma lineup_map {f : X → Z} {g : Y → W} (d : Z ≃ W)
    {e : X ≃ Y} (h : run e x = y) (k : ∀ p, g (e p) = d (f p)) :
    entropy x f = entropy y g := by
  rw [← h, entropy_run]
  apply entropy_congr
  · intro p q h
    dsimp only
    rw [k, k, h]
  · intro p q h
    dsimp only at h
    rw [k, k] at h
    exact d.injective h

lemma lineup {f : X → Z} {g : Y → Z} {e : X ≃ Y}
    (h : run e x = y) (k : ∀ p, g (e p) = f p) :
    entropy x f = entropy y g :=
  lineup_map (Equiv.refl Z) h k

lemma total_left (x : A X) (y : A Y) :
    entropy (x ⊠ y) Prod.fst = - A.length x :=
  (entropy_pack_left x y id).trans (entropy_id _)

lemma total_right (x : A X) (y : A Y) :
    entropy (x ⊠ y) Prod.snd = - A.length y :=
  (entropy_pack_right x y id).trans (entropy_id _)

lemma defect_run_expr [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    defect f x y = entropy (run (shear f) (x ⊠ y)) Prod.snd + A.length y := by
  rw [entropy_run]
  rfl

end

lemma ok_D_sub {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    D x y - D y x = A.length x - A.length y := by
  have h : entropy (y ⊠ x) (fun p => p.2 - p.1) = entropy (x ⊠ y) (fun p => p.2 - p.1) := by
    apply lineup_map (Equiv.neg X)
    · route_state
    · simp
  simp [D, defect, h]

lemma ok_defect_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    0 ≤ defect f x y := by
  have h := entropy_axes (x ⊠ y) (shear f)
  simp only [shear_apply, length_pack, total_left] at h
  unfold defect
  linarith

lemma ok_defect_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (x : A X) (y : A Y) :
    defect (fun _ => 0) x y = 0 := by
  simp [defect, total_right]

lemma ok_defect_eq_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y)
    (h : run (shear f) (x ⊠ y) = x ⊠ y) :
    defect f x y = 0 := by
  rw [defect_run_expr, h, total_right, neg_add_cancel]

lemma ok_defect_shift {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) (s : ℝ) :
    defect f (A.shift x s) (A.shift y s) = defect f x y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [defect_run_expr, defect_run_expr, ← shift_pack, run_shift, entropy_shift,
    length_shift, shannon_snd]
  ring

lemma ok_continuous_defect {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) :
    Continuous (fun p : A X × A Y => defect f p.1 p.2) :=
  ((continuous_entropy _).comp continuous_pack).add (A.continuous_length.comp continuous_snd)

lemma ok_defect_chord {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x x' : A X) (y y' : A Y) (t : I) :
    defect f (chord x x' t) (chord y y' t) ≤
    (1 - t : ℝ) * defect f x y + t * defect f x' y' := by
  rw [defect, ← chord_pack, length_chord]
  unfold defect
  linear_combination entropy_chord (x ⊠ y) (x' ⊠ y') t (fun p => p.2 - f p.1)

open MeasureTheory in
lemma ok_defect_wCenter {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x : C(Circle,A X)) (y : C(Circle,A Y)) :
    defect f (wCenter x) (wCenter y) ≤ ∫ z, defect f (x z) (y z) ∂circleMeasure := by
  have := A.alphabet (wCenter y)
  let z : C(Circle,A (X × Y)) :=
    ⟨fun p => x p ⊠ y p, continuous_pack.comp (x.continuous.prodMk y.continuous)⟩
  have hp := PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)
  unfold defect
  rw [hp, integral_add]
  · apply add_le_add (entropy_wCenter z _)
    simp_rw [length_neg]
    exact (A.anchorLine Y).neg.bus_wCenter y
  · exact loop_integrable ((continuous_entropy _).comp z.continuous)
  · exact loop_integrable (A.continuous_length.comp y.continuous)

lemma ok_defect_run {A : StateSpace} {X Y Z : Type} [AddCommGroup Y]
    (e : X ≃ Z) (x : A X) (y : A Y) (f : Z → Y) :
    defect f (run e x) y = defect (fun p => f (e p)) x y := by
  unfold defect
  apply congrArg (· + _)
  symm
  apply lineup
  · route_state
  · intro; rfl

lemma ok_defect_run_target {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (e : Y ≃+ Z) (x : A X) (y : A Y) (f : X → Z) :
    defect f x (run e.toEquiv y) = defect (fun p => e.symm (f p)) x y := by
  rw [defect, defect, length_run]
  apply congrArg (· + _)
  symm
  apply lineup_map e.toEquiv
  · route_state
  · simp

lemma ok_defect_pack {A : StateSpace} {X Y Z W : Type} [AddCommGroup Z] [AddCommGroup W]
    (f : X → Z) (g : Y → W) (x : A X) (y : A Y) (z : A Z) (w : A W) :
    defect (Prod.map f g) (x ⊠ y) (z ⊠ w) = defect f x z + defect g y w := by
  rw [defect, defect, defect, length_pack, add_add_add_comm _ (A.length z),
    ← entropy_pack]
  apply congrArg (· + _)
  apply lineup
  · route_state
  · intro; rfl

lemma ok_defect_pack_src {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1) (x ⊠ y) z = defect f x z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_left (x ⊠ z) y]
  apply lineup
  · route_state
  · intro; rfl

lemma defect_pack_src_right {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.2) (x ⊠ y) z = defect f y z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_right x (y ⊠ z)]
  apply lineup
  · route_state
  · intro; rfl

lemma ok_defect_pack_tgt {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p, 0)) x (y ⊠ z) = defect f x y := by
  have h : entropy (x ⊠ y ⊠ z) (fun p => p.2 - (f p.1, 0)) =
      entropy (x ⊠ y) (fun p => p.2 - f p.1) + entropy z id := by
    rw [← entropy_pack]
    apply lineup
    · route_state
    · intro p
      exact Prod.ext rfl (sub_zero _).symm
  rw [defect, h, entropy_id, length_pack, defect]
  ring

open Equiv
local infixr:70 " ≫ₑ " => Equiv.trans

lemma ok_entropy_key {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
    (x : A X) (y : A Y) (e : X ≃ Q × K) (f : X → Y) (g : Y → Equiv.Perm Q) :
    entropy x (fun p => (e p).1) ≤
    entropy (x ⊠ y) (fun p => g (p.2 - f p.1) (e p.1).1) + defect f x y := by
  let q (a : X) := (e a).1
  let d := e.trans (Equiv.prodComm ..)
  let v (p : X × Y) := p.2 - f p.1
  let u p := g (v p) (q p.1)
  have h₁ :
      entropy (x ⊠ y) (fun p => q p.1) - A.length (x ⊠ y) ≤
        entropy (x ⊠ y) (fun p => (v p, q p.1)) +
        entropy (x ⊠ y) (fun p => d p.1) :=
    entropy_total_le (x ⊠ y)
      (shear f ≫ₑ prodComm .. ≫ₑ prodCongr (Equiv.refl _) d ≫ₑ (prodAssoc ..).symm)
  have h₂ :
      entropy (x ⊠ y) (fun p => (v p, u p)) ≤
      entropy (x ⊠ y) v + entropy (x ⊠ y) u :=
    entropy_pair_le (x ⊠ y)
      (shear f ≫ₑ prodComm .. ≫ₑ prodCongr (Equiv.refl _) e ≫ₑ (prodAssoc ..).symm ≫ₑ
        prodCongr (byKey g) (Equiv.refl _))
  have eq :
      entropy (x ⊠ y) (fun p => (v p, q p.1)) =
        entropy (x ⊠ y) (fun p => (v p, u p)) :=
    lineup_map (byKey g) (run_id _) (fun _ => rfl)
  rw [entropy_pack_left, entropy_pack_left, length_pack, eq, total_entropy] at h₁
  change entropy x q ≤ entropy (x ⊠ y) u + (entropy (x ⊠ y) v + A.length y)
  linarith

lemma ok_defect_triangle {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y → Z) (h : X → Z)
    (x : A X) (y : A Y) (z : A Z) :
    defect h x z ≤ defect f x y +
    defect (fun p => h p.1 + g (p.2 - f p.1)) (x ⊠ y) z := by
  have ht :
      entropy (x ⊠ z) (fun p => p.2 - h p.1) ≤
        entropy ((x ⊠ z) ⊠ y) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) +
        defect (fun p => f p.1) (x ⊠ z) y :=
    ok_entropy_key (x ⊠ z) y (shear h ≫ₑ prodComm ..) (fun p => f p.1)
      (fun v => Equiv.subRight (g v))
  have hr : entropy ((x ⊠ z) ⊠ y) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) =
      entropy ((x ⊠ y) ⊠ z) (fun p => p.2 - (h p.1.1 + g (p.1.2 - f p.1.1))) := by
    apply lineup
    · route_state
    · intro p
      exact (sub_sub p.1.2 _ _).symm
  rw [hr, ok_defect_pack_src] at ht
  unfold defect at ht ⊢
  linarith

lemma ok_defect_comp {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y →+ Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => g (f p)) x z ≤ defect f x y + defect g y z := by
  have h := ok_defect_triangle f g (fun p => g (f p)) x y z
  simpa [defect_pack_src_right] using h

lemma ok_defect_col {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p,g p)) x (y ⊠ z) ≤ defect f x y + defect g x z := by
  have h :
      entropy (x ⊠ y ⊠ z) (fun p => p.2 - (f p.1,g p.1)) ≤
      entropy (x ⊠ y ⊠ z) (fun p => p.2.1 - f p.1) +
        entropy (x ⊠ y ⊠ z) (fun p => p.2.2 - g p.1) :=
    entropy_pair_le (x ⊠ y ⊠ z) (shear (fun p => (f p,g p)) ≫ₑ prodComm ..)
  have hl : entropy (x ⊠ y ⊠ z) (fun p => p.2.1 - f p.1) =
      entropy (x ⊠ y) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack_left (x ⊠ y) z]
    apply lineup
    · route_state
    · intro; rfl
  have hr : entropy (x ⊠ y ⊠ z) (fun p => p.2.2 - g p.1) =
      entropy (x ⊠ z) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack_left (x ⊠ z) y]
    apply lineup
    · route_state
    · intro; rfl
  rw [hl, hr] at h
  unfold defect
  rw [length_pack]
  linarith

lemma ok_defect_row {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (g : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1 + g p.2) (x ⊠ y) z ≤ defect f x z + defect g y z := by
  let s := (x ⊠ y) ⊠ z
  let u (p : (X × Y) × Z) := p.2 - (f p.1.1 + g p.1.2)
  have h : entropy s u - A.length s ≤
      entropy s (fun p => (p.1.1, u p)) + entropy s (fun p => (p.1.2, u p)) :=
    entropy_total_le s (shear (fun p => f p.1 + g p.2))
  have hl : entropy s (fun p => (p.1.1, u p)) =
      entropy x id + entropy (y ⊠ z) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear f)
    · route_state
    · intro p
      simp [u, sub_sub, add_comm]
  have hr : entropy s (fun p => (p.1.2, u p)) =
      entropy y id + entropy (x ⊠ z) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear g)
    · route_state
    · intro p
      simp [u, sub_sub]
  rw [hl, hr, entropy_id, entropy_id] at h
  unfold s u at h
  rw [length_pack, length_pack] at h
  unfold defect
  linarith

lemma ok_defect_add {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f g : X → Y) (x : A X) (y z : A Y) :
    defect (fun p => f p + g p) x y ≤ defect f x y + defect g x z + D y z := by
  have h := ok_defect_triangle g id (fun p => f p + g p) x z y
  simp only [id, add_assoc, add_sub_cancel] at h
  have k := ok_defect_row f id x z y
  simpa only [D, add_assoc, add_left_comm] using h.trans (add_le_add_right k _)

theorem proveDefectLaw : DefectLaw where
  defect_nonneg := @ok_defect_nonneg
  defect_zero := @ok_defect_zero
  defect_eq_zero := @ok_defect_eq_zero
  defect_shift := @ok_defect_shift
  D_sub := @ok_D_sub
  continuous_defect := @ok_continuous_defect
  defect_chord := @ok_defect_chord
  defect_wCenter := @ok_defect_wCenter
  defect_run := @ok_defect_run
  defect_run_target := @ok_defect_run_target
  defect_pack := @ok_defect_pack
  defect_pack_src := @ok_defect_pack_src
  defect_pack_tgt := @ok_defect_pack_tgt
  defect_row := @ok_defect_row
  defect_col := @ok_defect_col
  entropy_key := @ok_entropy_key
  defect_triangle := @ok_defect_triangle
  defect_comp := @ok_defect_comp
  defect_add := @ok_defect_add

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
end
end

end

/-!
# Control tests for lower and upper caps (§D4)
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

section
variable {A : StateSpace} {X Y Z W : Type}

/-! ## Helpers: displacement and stability of gates -/

def toll (x : A X) (g : Perm X) : ℝ := dist (run g x) x

def Free (x : A X) (g : Perm X) : Prop := run g x = x

lemma run_trans (e : X ≃ Y) (d : Y ≃ Z) (x : A X) :
    run (e.trans d) x = run d (run e x) := run_seq e d x

lemma undo (e : X ≃ Y) (x : A X) :
    run e.symm (run e x) = x := run_inv e x

lemma undo' (e : X ≃ Y) (y : A Y) :
    run e (run e.symm y) = y := run_inv' e y

lemma free {x : A X} {g : Perm X} (h : run g x = x) : Free x g := h

lemma Free.eq {x : A X} {g : Perm X} (h : Free x g) : run g x = x := h

lemma free_toll (x : A X) (g : Perm X) : Free x g ↔ toll x g = 0 :=
  dist_eq_zero.symm

lemma free_of_le {x : A X} {g : Perm X} (h : toll x g ≤ 0) : Free x g :=
  (free_toll _ _).mpr (le_antisymm h dist_nonneg)

lemma toll_symm (x : A X) (g : Perm X) : toll x g.symm = toll x g := by
  unfold toll
  rw [← dist_run g (run _ _) x, undo', dist_comm]

lemma toll_trans (x : A X) (g h : Perm X) :
    toll x (g.trans h) ≤ toll x g + toll x h := by
  unfold toll
  rw [run_trans, ← dist_run h (run g _) x]
  exact dist_triangle ..

lemma run_target {x : A X} {y : A Y} {e : X ≃ Y} (he : run e x = y)
    (g : X ≃ Z) (h : Y ≃ Z) (k : ∀ p, g p = h (e p)) : run g x = run h y := by
  have : g = e.trans h := Equiv.ext k
  rw [this, run_trans, he]

lemma run_conjugate {x : A X} {y : A Y} {e : X ≃ Y} {g : X ≃ Z} {h : Y ≃ W}
    {d : Z ≃ W} (he : run e x = y) (k : ∀ p, d (g p) = h (e p)) :
    run d (run g x) = run h y := by
  rw [← run_trans]
  exact run_target he (g.trans d) h k

lemma toll_via {x : A X} {y : A Y} {g : Perm X} {h : Perm Y} {e : X ≃ Y}
    (he : run e x = y) (k : ∀ p, e (g p) = h (e p)) : toll x g = toll y h := by
  unfold toll
  rw [← dist_run e (run g _) x, run_conjugate he k, he]

lemma toll_pad (x : A X) (g : Perm X) (y : A Y) :
    toll (x ⊠ y) (prodCongr g (Equiv.refl Y)) = toll x g := by
  have : run (prodCongr g (Equiv.refl Y)) (x ⊠ y) = run g x ⊠ y := by
    state_circuit
    exact Equiv.ext fun _ => rfl
  unfold toll
  rw [this, dist_pack_right]

lemma run_prod (e : X ≃ Z) (d : Y ≃ W) (x : A X) (y : A Y) :
    run (prodCongr e d) (x ⊠ y) = run e x ⊠ run d y := by
  state_circuit
  exact Equiv.ext fun _ => rfl

namespace Free

variable {x : A X} {g : Perm X}

lemma inv (h : Free x g) : Free x g.symm := by
  rw [free_toll, toll_symm, ← free_toll]
  exact h

lemma trans (h : Free x g) {f : Perm X} (hf : Free x f) : Free x (g.trans f) := by
  rw [Free, run_trans, h.eq, hf.eq]

lemma via {y : A Y} {d : Perm Y} (hy : Free y d)
    {e : X ≃ Y} (he : run e x = y) (k : ∀ p, e (g p) = d (e p)) : Free x g := by
  rw [free_toll, toll_via he k, ← free_toll]
  exact hy

lemma same {f : Perm X} (hf : Free x f) (k : ∀ p, g p = f p) : Free x g := by
  rw [Equiv.ext k]
  exact hf

lemma pad (h : Free x g) (y : A Y) : Free (x ⊠ y) (prodCongr g (Equiv.refl Y)) := by
  rw [free_toll, toll_pad, ← free_toll]
  exact h

lemma unpad (y : A Y) (h : Free (x ⊠ y) (prodCongr g (Equiv.refl Y))) : Free x g := by
  rw [free_toll, toll_pad, ← free_toll] at h
  exact h

end Free

/-! ## The commutator trick -/

/-- The auxiliary label $Y$ (on state $y$) allows an echo:
if the original state $x$ can translate $Y$ by a function $f$ of its label,
and $Y$ controls an action $b$ preserving $f$, then we can apply the action
with parameter $f$. -/
lemma echo [AddCommGroup Y] {x : A X} (y : A Y) (f : X → Y) (b : Y → Perm X)
    (hf : Free (x ⊠ y) (shear f)) (hb : Free (y ⊠ x) (byKey b))
    (add : ∀ u v p, b (u+v) p = b u (b v p))
    (stable : ∀ u p, f (b u p) = f p)
    {g : Perm X} (k : ∀ p, g p = b (f p) p) :
    Free x g := by
  let d := prodComm X Y
  have h : Free (x ⊠ y) (d.trans ((byKey b).trans d.symm)) := by
    apply hb.via
    · route_state
    · intro; rfl
  apply Free.unpad y
  apply (hf.inv.trans (h.trans (hf.trans h.inv))).same
  rintro ⟨p,q⟩
  simp [d, stable, k, add]

lemma relay [AddCommGroup Y] {x : A X} {y : A Y} (z : A Y) (f : X → Y)
    (send : Free (x ⊠ z) (shear f))
    (receive : Free (z ⊠ y) (shear id)) :
    Free (x ⊠ y) (shear f) := by
  apply echo z (fun p => f p.1) (fun u => prodCongr (Equiv.refl _) (Equiv.subRight u))
  · apply (send.pad y).via
    · route_state
    · intro; rfl
  · apply (receive.pad x).via
    · route_state
    · intro; rfl
  · simp [sub_sub, add_comm]
  · intros; rfl
  · intro; rfl

lemma from_lower [AddCommGroup Y] [Alphabet Y] {l : ℝ} {x : A X} (h : Lower l x)
    (f : X → Y) : Free (x ⊠ A.anchor Y l) (shear f) := h _

end

lemma ok_fix_shear {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    run (shear f) (x ⊠ y) = x ⊠ y := by
  have := A.alphabet y
  exact relay (A.anchor Y l) f (from_lower hx f) (hy id)

/-! ## One-gate tests -/

lemma ok_lower_anchor (A : StateSpace) {X : Type} [Alphabet X] (t : ℝ) :
    Lower t (A.anchor X t) := by
  intro Y _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
    Upper t (A.anchor X t) := by
  intro Y _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (u : ℝ) (x : A X) :
    Upper u x ↔ run (shear id) (A.anchor X u ⊠ x) = A.anchor X u ⊠ x := by
  refine ⟨fun h => h id, ?_⟩
  intro h Y _ f
  exact relay _ f (ok_upper_anchor A u f) h

/-- Cost to control permutations of fresh anchors.
The lookup lemma (`DigitPhase.LoopCost.read_bill`) is a reusable circuit construction
we apply to this cost. -/
def costs {A : StateSpace} {X : Type} (x : A X) (l : ℝ) : DigitPhase.LoopCost X where
  bill {Y} _ f := toll (x ⊠ A.anchor Y l) (byKey f)
  free {Y} _ g := by
    apply le_of_eq
    rw [← free_toll]
    have h : Free (A.anchor Y l) g := A.run_anchor g l
    apply (h.pad x).via
    · route_state
    · intro; rfl
  mul_le f g := by
    rw [show byKey (f*g) = (byKey g).trans (byKey f) from Equiv.ext fun _ => rfl, add_comm]
    apply toll_trans
  inv_le f := by
    rw [show byKey f⁻¹ = (byKey f).symm from Equiv.ext fun _ => rfl, toll_symm]
  pad {Y Z V} _ _ _ f g e h := by
    rw [← A.run_anchor e.symm l, A.anchor_prod, ← toll_pad (x ⊠ A.anchor Y l) _ (A.anchor Z l)]
    apply toll_via
    · route_state
    · intro p
      simp [h]

lemma ok_lower_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (l : ℝ) (x : A X) :
    Lower l x ↔ run (shear id) (x ⊠ A.anchor X l) = x ⊠ A.anchor X l := by
  refine ⟨fun h => from_lower h id, ?_⟩
  intro h Y _ f
  have ht := (costs x l).read_bill f id
  have ha : Free (x ⊠ A.anchor X l) (byKey fun p => Equiv.addRight p) := by
    apply (free h).inv.same
    intro
    rfl
  apply free_of_le
  refine ht.trans ?_
  unfold costs
  rw [free_toll] at ha
  simp [ha]

open scoped Alphabet in
@[implicit_reducible] def groupFor (X : Type) [Alphabet X] : AddCommGroup X := by
  letI := Fintype.ofFinite X
  exact (Fintype.equivFin X).addCommGroup

/-! ## Tensor products -/

section
variable {A : StateSpace} {X Y Z W : Type}

lemma shuffle (x : A X) (y : A Y) (z : A Z) (w : A W) :
    run (prodProdProdComm ..) ((x ⊠ y) ⊠ z ⊠ w) = (x ⊠ z) ⊠ y ⊠ w := by
  state_circuit
  exact Equiv.ext fun _ => rfl

lemma pack_eq (x x' : A X) (y y' : A Y) :
    x ⊠ y = x' ⊠ y' ↔ x = x' ∧ y = y' := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, sq_pack,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp

variable [AddCommGroup X] [AddCommGroup Y]

lemma shear_id_pack (x x' : A X) (y y' : A Y) :
    run (shear id) ((x ⊠ y) ⊠ x' ⊠ y') = (x ⊠ y) ⊠ x' ⊠ y' ↔
    run (shear id) (x ⊠ x') = x ⊠ x' ∧ run (shear id) (y ⊠ y') = y ⊠ y' := by
  let d := prodCongr (shear (@id X)) (shear (@id Y))
  rw [← (run_injective (prodProdProdComm ..)).eq_iff,
    run_conjugate (h := d) (shuffle x y x' y') ?_,
    shuffle, run_prod, pack_eq]
  intro; rfl

end

lemma ok_lower_pack {A : StateSpace} {X Y : Type} (l : ℝ) (x : A X) (y : A Y) :
    Lower l (x ⊠ y) ↔ Lower l x ∧ Lower l y := by
  have := A.alphabet x
  have := A.alphabet y
  let := groupFor X
  let := groupFor Y
  rw [ok_lower_iff, ok_lower_iff, ok_lower_iff, anchor_prod, shear_id_pack]

lemma ok_upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (t : ℝ) (x : A X) (y : A Y) :
    Upper t (x ⊠ y) ↔ Upper t x ∧ Upper t y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [ok_upper_iff, ok_upper_iff, ok_upper_iff, anchor_prod, shear_id_pack]

lemma caps_iff {A : StateSpace} {X : Type} [AddCommGroup X] (x : A X) (l u : ℝ) :
    Caps l u x ↔ l ≤ u ∧ Lower l x ∧ Upper u x :=
  ⟨fun h => ⟨h.ordered, h.lower, h.upper⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma ok_caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (l u : ℝ) (x : A X) (y : A Y) :
    Caps l u (x ⊠ y) ↔ Caps l u x ∧ Caps l u y := by
  rw [caps_iff, caps_iff, caps_iff, ok_lower_pack, ok_upper_pack]
  tauto

lemma ok_Lower_pack {A : StateSpace} {X Y : Type}
    {t : ℝ} {x : A X} {y : A Y} (hx : Lower t x) (hy : Lower t y) :
    Lower t (x ⊠ y) :=
  (ok_lower_pack ..).mpr ⟨hx,hy⟩

lemma ok_Upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} {y : A Y} (hx : Upper t x) (hy : Upper t y) :
    Upper t (x ⊠ y) :=
  (ok_upper_pack ..).mpr ⟨hx,hy⟩

lemma ok_Caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} {y : A Y} (hx : Caps l u x) (hy : Caps l u y) :
    Caps l u (x ⊠ y) :=
  (ok_caps_pack ..).mpr ⟨hx,hy⟩

/-! ## Waves: asymptotic flow towards readings -/

section

variable {A : StateSpace} {X Y Z W : Type}

def wave (f : X → Y) (s : ℝ≥0) (x : A X) : A X :=
  letI := A.alphabet x
  (A.readRay f).flow s x

lemma wave_eq [Alphabet X] (f : X → Y) (s : ℝ≥0) (x : A X) :
    wave f s x = (A.readRay f).flow s x := rfl

lemma wave_contract (f : X → Y) (s : ℝ≥0) (x y : A X) :
    dist (wave f s x) (wave f s y) ≤ dist x y :=
  letI := A.alphabet x
  (A.readRay f).dist_flow_le s x y

lemma wave_prod (f : X → Y) (g : Z → W) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (Prod.map f g) s (x ⊠ z) = wave f s x ⊠ wave g s z := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_prod, Ray.flow_pack]
  rfl

lemma wave_left (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.1) s (x ⊠ z) = wave f s x ⊠ z := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_left, Ray.flow_pack, flow_const]
  rfl

lemma wave_id (s : ℝ≥0) (x : A X) :
    wave id s x = A.shift x s :=
  letI := A.alphabet x
  flow_id A s x

lemma wave_fst (s : ℝ≥0) (x : A X) (y : A Y) :
    wave Prod.fst s (x ⊠ y) = A.shift x s ⊠ y :=
  letI := A.alphabet x
  letI := A.alphabet y
  flow_fst A s x y

lemma wave_right (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.2) s (z ⊠ x) = z ⊠ wave f s x := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_right, Ray.flow_pack, flow_const]
  rfl

lemma run_wave (s : ℝ≥0) (x : A X) {f : X → Z} {g : Y → W}
    {e : X ≃ Y} (d : Z ≃ W) (k : ∀ p, g (e p) = d (f p)) :
    run e (wave f s x) = wave g s (run e x) := by
  have := A.alphabet x
  have := A.alphabet (run e x)
  have h : A.readRay (fun p => g (e p)) = A.readRay f := by
    apply ray_congr
    · intro p q h
      dsimp only at h
      rw [k, k] at h
      exact d.injective h
    · intro p q h
      dsimp only
      rw [k, k, h]
  rw [wave_eq, wave_eq, ray_run A e g, h, Ray.flow_map]

lemma Free.wave {x : A X} {e : Perm X} (h : Free x e) (f : X → Y) (s : ℝ≥0)
    (d : Perm Y) (k : ∀ p, f (e p) = d (f p)) :
    Free (wave f s x) e := by
  rw [Free, run_wave _ _ d k, h.eq]

lemma toll_wave (x : A X) (e : Perm X) (f : X → Y) (s : ℝ≥0) (d : Perm Y)
    (k : ∀ p, f (e p) = d (f p)) :
    toll (wave f s x) e ≤ toll x e := by
  rw [toll, run_wave _ _ d k]
  apply wave_contract

lemma free_shift (x : A X) (e : Perm X) (s : ℝ) :
    Free (A.shift x s) e ↔ Free x e := by
  rw [free_toll, toll, run_shift, dist_shift_shift, dist_eq_zero]
  rfl

end

/-! ## Cap transport -/

lemma ok_lower_read (A : StateSpace) {X Y : Type} [Alphabet X] (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
    Lower 0 (A.read f t) := by
  intro Z _ g
  let s : ℝ≥0 := ⟨t,ht⟩
  have : wave f s (A.anchor X 0) = A.read f t := by
    simpa [wave_eq] using! (A.readRay f).flow_ray 0 s
  rw [← this, ← wave_left]
  apply (free (ok_lower_anchor A 0 g)).wave _ _ (Equiv.refl Y)
  intro; rfl

lemma ok_Lower_shift {A : StateSpace} {X : Type} {t : ℝ} {x : A X} (hx : Lower t x) (s : ℝ) :
    Lower (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Upper_shift {A : StateSpace} {X : Type} [AddCommGroup X] {t : ℝ} {x : A X} (hx : Upper t x) (s : ℝ) :
    Upper (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Caps_shift {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (s : ℝ) :
    Caps (l+s) (u+s) (A.shift x s) :=
  ⟨by linarith [hx.ordered], ok_Lower_shift hx.lower s, ok_Upper_shift hx.upper s⟩

lemma ok_Lower_mono {A : StateSpace} {X : Type} {l k : ℝ} {x : A X} (h : Lower l x) (hk : k ≤ l) :
    Lower k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨l-k, sub_nonneg.mpr hk⟩
  apply (free_shift _ _ s).mp
  rw [shift_pack, shift_anchor, show k + (s : ℝ) = l by change k + (l-k) = _; ring,
    ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl X) (fun _ => rfl)

lemma ok_Upper_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {u k : ℝ} {x : A X} (h : Upper u x) (hk : u ≤ k) :
    Upper k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨k-u, sub_nonneg.mpr hk⟩
  have he : k = u + (s : ℝ) := by change k = u + (k-u); ring
  rw [he, ← shift_anchor, ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl Y) (fun _ => rfl)

lemma ok_Caps_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x : A X} (h : Caps l u x) (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  ⟨hl.trans (h.ordered.trans hu), ok_Lower_mono h.lower hl, ok_Upper_mono h.upper hu⟩

lemma ok_caps_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X]
    {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (A.anchor X t) :=
  ⟨hl.trans hu, ok_Lower_mono (ok_lower_anchor A t) hl, ok_Upper_mono (ok_upper_anchor A t) hu⟩

lemma ok_Lower_run {A : StateSpace} {X Y : Type} {t : ℝ} {x : A X} (hx : Lower t x) (e : X ≃ Y) :
    Lower t (run e x) := by
  intro Z _ f
  apply (free (hx (fun p => f (e p)))).via
  · route_state
  · intro
    simp

lemma ok_Upper_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} (hx : Upper t x) (e : X ≃+ Y) :
    Upper t (run e.toEquiv x) := by
  intro Z _ f
  apply (free (hx (fun p => e.symm (f p)))).via
  · route_state
  · intro
    simp

lemma ok_Caps_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (e : X ≃+ Y) :
    Caps l u (run e.toEquiv x) :=
  ⟨hx.ordered, ok_Lower_run hx.lower e.toEquiv, ok_Upper_run hx.upper e⟩

/-! ## Closure -/

lemma ok_isClosed_lower {A : StateSpace} {X : Type} (t : ℝ) :
    IsClosed {x : A X | Lower t x} := by
  unfold Lower
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => x ⊠ A.anchor Y t) :=
    (isometry_pack_right _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_upper {A : StateSpace} {X : Type} [AddCommGroup X] (t : ℝ) :
    IsClosed {x : A X | Upper t x} := by
  unfold Upper
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => A.anchor Y t ⊠ x) :=
    (isometry_pack_left _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_caps {A : StateSpace} {X : Type} [AddCommGroup X] (l u : ℝ) :
    IsClosed {x : A X | Caps l u x} := by
  simp only [caps_iff, Set.ofPred_and]
  exact isClosed_const.inter ((ok_isClosed_lower _).inter (ok_isClosed_upper _))

lemma ok_Lower_chord {A : StateSpace} {X : Type} {v : ℝ} {x y : A X}
    (hx : Lower v x) (hy : Lower v y) (t : I) :
    Lower v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Upper_chord {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} {x y : A X}
    (hx : Upper v x) (hy : Upper v y) (t : I) :
    Upper v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Caps_chord {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l u y) (t : I) :
    Caps l u (chord x y t) :=
  ⟨hx.ordered, ok_Lower_chord hx.lower hy.lower t, ok_Upper_chord hx.upper hy.upper t⟩

lemma free_wCenter_pack {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (y : C(Circle,A Y))
    (e : Perm (X × Y)) (h : ∀ z, Free (x z ⊠ y z) e) :
    Free (wCenter x ⊠ wCenter y) e := by
  let z : C(Circle, A (X × Y)) := ⟨fun t => x t ⊠ y t, by fun_prop⟩
  rw [PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)]
  exact (PreservesInterpolation.wMap_run (R := Type) (A := X × Y) (B := X × Y) e).map z z h

lemma ok_lower_wCenter {A : StateSpace} {X : Type} {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Lower v (x z)) :
    Lower v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_upper_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Upper v (x z)) :
    Upper v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_caps_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Caps l u (x z)) :
    Caps l u (wCenter x) :=
  ⟨(hx 1).ordered, ok_lower_wCenter x (fun z => (hx z).lower),
    ok_upper_wCenter x (fun z => (hx z).upper)⟩

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
