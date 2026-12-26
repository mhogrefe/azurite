/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Broadcast/StableCore.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Circuit.Metric
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Interpolation
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Alphabet
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Ultralimit
import Azurite.Theory.Schanuel.Schanuel.CAT.Busemann
import Azurite.Theory.Schanuel.Schanuel.Circuit.Particle
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Antilipschitz
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Transmission
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Readout
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Model
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Subfamily

set_option linter.all false -- as in the upstream build

section

/-!
# Raw old registers

Raw wires on Type, by modeling alphabets as old registers and using ancient
states there. The health condition is being parallel to the anchor line.
We also supply the limit API and lifting of W-symmetries preserving templates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT DyadicLimit Filter Topology

variable (B : Broadcast)

def oldModel : Model B.Reg where
  c := 1
  pos := zero_lt_one
  obj := B.old
  map := B.oldPerm
  zip := B.oldZip
  nil := ⟨Equiv.refl _, fun _ => Subsingleton.elim (α := B Unit) ..⟩
  map_id _ := rfl
  map_symm _ := rfl
  map_trans _ _ := rfl
  map_par _ _ := rfl
  map_swap _ _ := rfl
  map_assoc _ _ _ := rfl
  map_left _ := rfl
  map_right _ := rfl
  map_shuttle _ _ := rfl

def Raw := B.oldModel.St B.Late

namespace Raw

variable {B} {X Y : Type}

local notation:max "S" B:max => Model.St (oldModel B) (Late B)

instance : MetricSpace (B.Raw X) := inferInstanceAs (MetricSpace (S B X))
instance : Space (B.Raw X) := inferInstanceAs (Space (S B X))
instance : CompleteSpace (B.Raw X) := inferInstanceAs (CompleteSpace (S B X))
instance : WSpace (B.Raw X) := inferInstanceAs (WSpace (S B X))
instance : DiskSpace (B.Raw X) := inferInstanceAs (DiskSpace (S B X))
instance : Wires B.Raw := inferInstanceAs (Wires (S B))
instance : IsometricGates B.Raw := inferInstanceAs (IsometricGates (S B))
instance : Nice B.Raw := inferInstanceAs (Nice (S B))
instance : Saturated B.Raw := inferInstanceAs (Saturated (S B))
instance : PreservesInterpolation B.Raw := inferInstanceAs (PreservesInterpolation (S B))

theorem alphabet (x : B.Raw X) : Alphabet X := x.ok

section
variable [Alphabet X]

def late : B.Raw X ≃ B.Late (B.old X) :=
  B.oldModel.valEquiv B.Late X

theorem dist_late (x y : B.Raw X) : dist (late x) (late y) = dist x y :=
  (one_mul _).symm

theorem isometry_late : Isometry (late (B := B) (X := X)) :=
  Isometry.of_dist_eq dist_late

theorem wMap_late : WMap (late (B := B) (X := X)) :=
  Model.wMap_val (M := B.oldModel) (E := B.Late)

theorem isometry_late_symm : Isometry (late (B := B) (X := X)).symm := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← dist_late, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem wMap_late_symm : WMap (late (B := B) (X := X)).symm where
  continuous := isometry_late_symm.continuous
  map u v h := by
    apply late.injective
    rw [Equiv.apply_symm_apply]
    exact (wMap_late.map v u (fun z => by rw [← h, Equiv.apply_symm_apply])).symm

variable [Alphabet Y]

theorem late_run (e : X ≃ Y) (x : B.Raw X) :
    late (run e x) = run (B.oldPerm e) (late x) := rfl

theorem late_pack (x : B.Raw X) (y : B.Raw Y) :
    late (x ⊠ y) = run (B.oldZip X Y) (late x ⊠ late y) := rfl

end

instance [Alphabet X] : Nonempty (B.Raw X) :=
  Nonempty.map late.symm inferInstance

instance [Subsingleton X] : Subsingleton (B.Raw X) :=
  ⟨fun x y =>
    letI := x.alphabet
    letI : Subsingleton (B.old X).X := ‹Subsingleton X›
    late.injective (Subsingleton.elim ..)⟩

/-! ## Raw limits -/

def Lim (b : ℕ → B X) (x : B.Raw X) : Prop :=
  letI := x.alphabet
  Late.Lim b (late x)

def rep (x : B.Raw X) : ℕ → B X :=
  letI := x.alphabet
  (late x).rep

theorem lim_rep (x : B.Raw X) : Lim x.rep x :=
  letI := x.alphabet
  (late x).lim_rep

local notation "U" => (hyperfilter ℕ : Filter ℕ)

variable {x y : B.Raw X} {b c : ℕ → B X}

theorem exists_lim [Alphabet X] (h : UL.Near (hyperfilter ℕ) b (fun n => B.ghz X (-n) 0)) :
    ∃ x : B.Raw X, Lim b x := by
  obtain ⟨a, ha⟩ := Late.exists_of_near (B.old X) h
  exact ⟨late.symm a, ha⟩

theorem Lim.unique (hx : Lim b x) (hy : Lim b y) : x = y :=
  letI := x.alphabet
  late.injective (Late.Lim.unique hx hy)

theorem Lim.congr (hx : Lim b x) (h : ∀ᶠ n in U, b n = c n) : Lim c x :=
  Late.Lim.congr hx h

theorem Lim.eq (hx : Lim b x) (hy : Lim c y) (h : ∀ n, b n = c n) : x = y :=
  (hx.congr (Eventually.of_forall h)).unique hy

theorem Lim.dist (hx : Lim b x) (hy : Lim c y) :
    Tendsto (fun n => dist (b n) (c n)) U (𝓝 (dist x y)) := by
  let := x.alphabet
  rw [← dist_late]
  exact Late.Lim.dist hx hy

theorem Lim.run (hx : Lim b x) (e : X ≃ Y) :
    Lim (fun n => run e (b n)) (run e x) :=
  letI := x.alphabet
  letI : Alphabet Y := Alphabet.of_equiv e
  Late.Lim.run hx (B.oldPerm e)

theorem Lim.pack (hx : Lim b x) {c : ℕ → B Y} {y : B.Raw Y} (hy : Lim c y) :
    Lim (fun n => b n ⊠ c n) (x ⊠ y) :=
  letI := x.alphabet
  letI := y.alphabet
  ((Late.Lim.pack hx hy).run (B.oldZip X Y)).congr (Eventually.of_forall fun _ => run_id _)

/-! ## Anchor and health -/

section
variable (B X Y) [Alphabet X] [Alphabet Y]

def axis : Line (B.Raw X) :=
  (B.ancLine X).map isometry_late_symm

theorem late_axis (t : ℝ) : late (axis B X t) = B.anc X t := rfl

theorem axis_speed : (axis B X).speed = √(width X) := rfl

theorem lim_axis (t : ℝ) : Lim (fun n => B.ghz X (-n) t) (axis B X t) := B.lim_anc X t

theorem axis_prod : axis B (X × Y) = (axis B X).pack (axis B Y) :=
  Line.ext fun t => late.injective (B.anc_prod X Y t)

variable {X Y}

theorem run_axis (e : X ≃ Y) (t : ℝ) : run e (axis B X t) = axis B Y t :=
  late.injective (B.run_anc e t)

end

def Healthy (x : B.Raw X) : Prop :=
  letI := x.alphabet
  x ∈ (axis B X).parallel

theorem healthy_axis (B : Broadcast) (X : Type) [Alphabet X] (t : ℝ) :
    Healthy (axis B X t) :=
  (axis B X).mem_parallel t

theorem closed_healthy : IsClosed {x : B.Raw X | Healthy x} := by
  cases isEmpty_or_nonempty (B.Raw X)
  · exact isClosed_discrete _
  · let := (Classical.ofNonempty (α := B.Raw X)).alphabet
    exact (axis B X).isClosed_parallel

theorem geo_healthy : Geoconvex {x : B.Raw X | Healthy x} := by
  intro x hx y hy
  let := x.alphabet
  exact (axis B X).geoconvex_parallel hx hy

theorem wet_healthy : WClosed {x : B.Raw X | Healthy x} := fun u hu =>
  letI := (u 1).alphabet
  (axis B X).wClosed_parallel u hu

theorem healthy_pack (x : B.Raw X) (y : B.Raw Y) :
    Healthy (x ⊠ y) ↔ Healthy x ∧ Healthy y := by
  let := x.alphabet
  let := y.alphabet
  change _ ∈ (axis B (X × Y)).parallel ↔ _
  rw [axis_prod]
  exact Line.mem_parallel_pack ..

theorem healthy_map [Alphabet X] [Alphabet Y] {f : B.Raw X → B.Raw Y} (hi : Isometry f)
    (ha : ∀ t, f (axis B X t) = axis B Y t) (x : B.Raw X) :
    Healthy (f x) ↔ Healthy x := by
  have h : (axis B X).map hi = axis B Y := Line.ext ha
  change f x ∈ (axis B Y).parallel ↔ _
  rw [← h]
  exact Line.map_mem_parallel ..

theorem healthy_run (e : X ≃ Y) (x : B.Raw X) : Healthy (run e x) ↔ Healthy x :=
  letI := x.alphabet
  letI : Alphabet Y := Alphabet.of_equiv e
  healthy_map (X := X) (Y := Y) (B := B) (f := run e) (isometry_run (X := B.Raw) e)
    (run_axis B e) x

end Raw

/-! ## Isometric actions on broadcast registers -/

structure IsometricAction (X : Type) where
  push : B X → B X
  isometry : Isometry push
  wet : WMap push
  fixed [Alphabet X] {a b : ℝ} (h : a ≤ b) : push (B.ghz X a b) = B.ghz X a b

variable {B} {X : Type}

open Raw

namespace IsometricAction

/-- To construct a button we may work on actual alphabets. -/
def extend (f : ∀ [Alphabet X], B.IsometricAction X) : B.IsometricAction X where
  push x :=
    letI := B.alphabet x
    f.push x
  isometry :=
    Isometry.of_dist_eq fun x y =>
      letI := B.alphabet x
      f.isometry.dist_eq x y
  wet := by
    cases isEmpty_or_nonempty (B X)
    · exact ⟨continuous_of_discreteTopology, fun u => isEmptyElim (u 1)⟩
    · let : Alphabet X := B.alphabet Classical.ofNonempty
      exact f.wet
  fixed h := f.fixed h

variable (p : B.IsometricAction X)

theorem exists_press :
    ∃ g : B.Raw X → B.Raw X, Isometry g ∧ WMap g ∧
      ∀ ⦃b x⦄, Lim b x → Lim (fun n => p.push (b n)) (g x) := by
  cases isEmpty_or_nonempty (B.Raw X)
  · exact ⟨id, isometry_id, ⟨continuous_id, fun u => isEmptyElim (u 1)⟩, fun _ x => isEmptyElim x⟩
  let := (Classical.ofNonempty (α := B.Raw X)).alphabet
  have hb : (fun n => p.push ((B.old X).base n)) = (B.old X).base :=
    funext fun n => p.fixed (neg_nonpos.mpr <| Nat.cast_nonneg n)
  obtain ⟨g, gi, gw, gl⟩ := Late.lift (B.old X) (B.old X) (fun _ => p.push)
    (fun _ => p.isometry) (fun _ => p.wet) (by rw [hb])
  exact ⟨late.symm ∘ g ∘ late, isometry_late_symm.comp (gi.comp isometry_late),
    wMap_late_symm.comp (gw.comp wMap_late), fun _ _ h => gl h⟩

def press : B.Raw X → B.Raw X := p.exists_press.choose

theorem isometry_press : Isometry p.press := p.exists_press.choose_spec.1

theorem wet_press : WMap p.press := p.exists_press.choose_spec.2.1

end IsometricAction

theorem Raw.Lim.press {b : ℕ → B X} {x : B.Raw X} (hx : Lim b x) (p : B.IsometricAction X) :
    Lim (fun n => p.push (b n)) (p.press x) :=
  p.exists_press.choose_spec.2.2 hx

theorem IsometricAction.fixed_axis (p : B.IsometricAction X) [Alphabet X] (t : ℝ) :
    p.press (axis B X t) = axis B X t :=
  (((lim_axis B X t).press p).congr
    ((eventually_bottom t).mono fun _ => p.fixed)).unique (lim_axis B X t)

theorem IsometricAction.healthy_press (p : B.IsometricAction X) (x : B.Raw X) :
    Healthy (p.press x) ↔ Healthy x :=
  letI := x.alphabet
  healthy_map p.isometry_press p.fixed_axis x

end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
end
end

end

section

/-!
# Replica actions

ReplicaSwap n exchanges a replica bit with the external copy bit, on a register doubled.
Turn n flips that replica bit on the first factor, on a product register.
This file spells out the abstract compatibility requirements on such actions, with
a view to implementing exactly two consequences:
* Turning one bit preserves the condition that folding bits going to infinity
  approximately fix the tensor square.
* On such states, approximate invariance under turns in the tail detects exact
  invariance of the tensor square under swapping a factor.

All requirements are made on the broadcast registry, then lifted to the
ancient registry (Raw wires).
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT Raw Filter

/-- Swap the first components of the two copies. -/
def switch (X Y : Type) : (X ◇ Y) ◇ X ◇ Y ⇝ (X ◇ Y) ◇ X ◇ Y where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor product of paired states. -/
def join {X Y Z W : Type} {S : Type → Type*} [Wires S] (x : S (X × Y)) (z : S (Z × W)) :
    S ((X × Z) × (Y × W)) :=
  run (Equiv.prodProdProdComm ..) (x ⊠ z)

structure ReplicaSwap (B : Broadcast) where
  /-- ReplicaSwap replica. -/
  fan {X : Type} (n : ℕ) : B.IsometricAction (X × X)
  /-- Flip first factor at replica. -/
  turn {X Y : Type} (n : ℕ) : B.IsometricAction (X × Y)
  fan_run {X Y : Type} (e : X ⇝ Y) (x : B (X × X)) (n : ℕ) :
    (fan n).push (run (e ⨷ e) x) = run (e ⨷ e) ((fan n).push x)
  fan_join {X Y : Type} (x : B (X × X)) (y : B (Y × Y)) (n : ℕ) :
    (fan n).push (join x y) = join ((fan n).push x) ((fan n).push y)
  turn_join {X Y Z W : Type} (x : B (X × Y)) (z : B (Z × W)) (n : ℕ) :
    (turn n).push (join x z) = join ((turn n).push x) ((turn n).push z)
  switch_fan {X Y : Type} (x : B (X × Y)) (n : ℕ) :
    run (switch X Y) ((fan n).push (x ⊠ x)) =
      (fan n).push ((turn n).push x ⊠ (turn n).push x)
  /-- Turning at another bit preserves the fan defect. -/
  fan_turn {X Y : Type} (x : B (X × Y)) {m n : ℕ} (h : m ≠ n) :
    dist ((fan n).push ((turn m).push x ⊠ (turn m).push x))
        ((turn m).push x ⊠ (turn m).push x) =
      dist ((fan n).push (x ⊠ x)) (x ⊠ x)

namespace ReplicaSwap

variable {B : Broadcast} (D : B.ReplicaSwap) {X Y Z W : Type}

theorem press_run (e : X ⇝ Y) (x : B.Raw (X × X)) (n : ℕ) :
    (D.fan n).press (run (e ⨷ e) x) = run (e ⨷ e) ((D.fan n).press x) :=
  ((x.lim_rep.run _).press _).eq ((x.lim_rep.press _).run _) (fun _ => D.fan_run ..)

theorem press_join (x : B.Raw (X × X)) (y : B.Raw (Y × Y)) (n : ℕ) :
    (D.fan n).press (join x y) = join ((D.fan n).press x) ((D.fan n).press y) :=
  (((x.lim_rep.pack y.lim_rep).run _).press _).eq
    (((x.lim_rep.press _).pack (y.lim_rep.press _)).run _)
    (fun _ => D.fan_join ..)

theorem turn_press_join (x : B.Raw (X × Y)) (z : B.Raw (Z × W)) (n : ℕ) :
    (D.turn n).press (join x z) = join ((D.turn n).press x) ((D.turn n).press z) :=
  (((x.lim_rep.pack z.lim_rep).run _).press _).eq
    (((x.lim_rep.press _).pack (z.lim_rep.press _)).run _)
    (fun _ => D.turn_join ..)

theorem switch_press (x : B.Raw (X × Y)) (n : ℕ) :
    run (switch X Y) ((D.fan n).press (x ⊠ x)) =
      (D.fan n).press ((D.turn n).press x ⊠ (D.turn n).press x) :=
  (((x.lim_rep.pack x.lim_rep).press _).run _).eq
    (((x.lim_rep.press _).pack (x.lim_rep.press _)).press _)
    (fun _ => D.switch_fan ..)

theorem press_turn (x : B.Raw (X × Y)) {m n : ℕ} (h : m ≠ n) :
    dist ((D.fan n).press ((D.turn m).press x ⊠ (D.turn m).press x))
        ((D.turn m).press x ⊠ (D.turn m).press x) =
      dist ((D.fan n).press (x ⊠ x)) (x ⊠ x) := by
  have h₁ := x.lim_rep.pack x.lim_rep
  have h₂ := (x.lim_rep.press (D.turn m)).pack (x.lim_rep.press (D.turn m))
  exact tendsto_nhds_unique
    (((h₂.press (D.fan n)).dist h₂).congr fun _ => D.fan_turn _ h)
    ((h₁.press (D.fan n)).dist h₁)

/-! ## Replica condition -/

open Topology

/-- Stability under folding the replica bits far out. -/
def Stable (x : B.Raw X) : Prop :=
  Tendsto (fun n => (D.fan n).press (x ⊠ x)) atTop (𝓝 (x ⊠ x))

theorem stable_axis (X : Type) [Alphabet X] (t : ℝ) : D.Stable (axis B X t) := by
  rw [Stable, ← Line.pack_apply, ← axis_prod]
  exact tendsto_const_nhds.congr fun n => ((D.fan n).fixed_axis t).symm

variable {D}

theorem Stable.act (e : X ⇝ Y) {x : B.Raw X} (hx : D.Stable x) :
    D.Stable (run e x) := by
  rw [Stable, ← run_par e e]
  exact (((continuous_run (X := B.Raw) (e ⨷ e)).tendsto _).comp hx).congr
    (fun _ => (D.press_run ..).symm)

theorem Stable.turn {x : B.Raw (X × Y)} (hx : D.Stable x) (m : ℕ) :
    D.Stable ((D.turn m).press x) := by
  rw [Stable, tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  exact (D.press_turn x hn.ne).symm

section Pairing

variable {R : Type*} [GateSystem R] {S : R → Type*}
  [Wires S]

private theorem run_weave {A B C D : R} (a : S A) (b : S B) (c : S C) (d : S D) :
    run weaveG ((a ⊠ b) ⊠ (c ⊠ d)) = (a ⊠ c) ⊠ (b ⊠ d) := by
  simp only [weaveG, wakeG, run_seq, run_assoc, run_inv_assoc, run_par, run_id, run_swap]

private theorem run_cross {A B : R} (a : S A) (b : S B) :
    run crossG ((a ⊠ b) ⊠ (a ⊠ b)) = (a ⊠ b) ⊠ (a ⊠ b) := by
  rw [crossG, run_seq, run_par, run_swap, run_id, run_seq, run_weave, run_par, run_swap, run_id]

variable [∀ X, MetricSpace (S X)] [IsometricGates S] [Nice S]

theorem pair_embed (A B : R) : IsEmbedding (fun p : S A × S B => p.1 ⊠ p.2) := by
  refine AntilipschitzWith.isEmbedding (K := 1) ?_ continuous_pack
  refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
  rw [Prod.dist_eq, NNReal.coe_one, one_mul]
  refine max_le ?_ ?_
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem pair_tendsto {A B : R} {ι : Type*} {f : ι → S A} {g : ι → S B} {l : Filter ι}
    {a : S A} {b : S B} :
    Tendsto (fun i => f i ⊠ g i) l (𝓝 (a ⊠ b)) ↔
      Tendsto f l (𝓝 a) ∧ Tendsto g l (𝓝 b) := by
  change Tendsto ((fun p : S A × S B => p.1 ⊠ p.2) ∘ fun i => (f i, g i)) l
    (𝓝 ((a, b).1 ⊠ (a, b).2)) ↔ _
  rw [← (pair_embed A B).tendsto_nhds_iff]
  exact ⟨fun h => ⟨h.fst_nhds, h.snd_nhds⟩, fun h => h.1.prodMk_nhds h.2⟩

end Pairing

theorem join_pack {S : Type → Type*} [Wires S] (x : S X) (y : S Y) (z : S Z) (w : S W) :
    join (x ⊠ y) (z ⊠ w) = (x ⊠ z) ⊠ (y ⊠ w) := run_weave x y z w

variable (D)

theorem stable_pack (x : B.Raw X) (y : B.Raw Y) :
    D.Stable (x ⊠ y) ↔ D.Stable x ∧ D.Stable y := by
  rw [Stable, ← join_pack]
  simp only [press_join]
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [join, dist_run]
  rw [← tendsto_iff_dist_tendsto_zero, pair_tendsto]
  rfl

/-! ## Closure -/

theorem fan_equi : Equicontinuous (fun n => (D.fan (X := X) n).press) :=
  (LipschitzWith.uniformEquicontinuous _ 1
    (fun n => (D.fan n).isometry_press.lipschitzWith)).equicontinuous

theorem stable_closed : IsClosed {x : B.Raw X | D.Stable x} :=
  ((D.fan_equi (X := X)).isClosed_setOfPred_tendsto (l := atTop) continuous_id).preimage
    ((continuous_pack (X := B.Raw) (A := X) (B := X)).comp (continuous_id.prodMk continuous_id))

theorem stable_geo : Geoconvex {x : B.Raw X | D.Stable x} := by
  simp only [Geoconvex, Set.mem_ofPred_eq, Stable]
  intro x hx y hy t
  rw [← chord_pack]
  exact (CAT.tendsto_chord hx hy tendsto_const_nhds).congr
    (fun n => ((D.fan n).isometry_press.map_chord _ _ _).symm)

private theorem wet_fixed {ι : Type*} {l : Filter ι} {S : Type*} [MetricSpace S] [WSpace S]
    {f : ι → S → S} (hw : ∀ i, WMap (f i)) (hc : Equicontinuous f) :
    WClosed {x : S | Tendsto (fun i => f i x) l (𝓝 x)} := by
  intro u hu
  let v (i : ι) : C(Circle, S) := ⟨_, (hw i).continuous.comp u.continuous⟩
  have hv : Equicontinuous (fun i z => v i z) := fun z U h =>
    (u.continuous.tendsto z).eventually (hc (u z) U h)
  have ht : Tendsto v l (𝓝 u) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (UniformFun.tendsto_iff_tendstoUniformly.mp ((hv.tendsto_uniformFun_iff_pi l u).mpr
        (tendsto_pi_nhds.mpr hu)))
  exact ((continuous_wCenter.tendsto u).comp ht).congr
    (fun i => ((hw i).map u (v i) (fun _ => rfl)).symm)

theorem stable_wet : WClosed {x : B.Raw X | D.Stable x} := by
  intro u hu
  let v : C(Circle, B.Raw (X × X)) := ⟨_, continuous_pack.comp
    (u.continuous.prodMk u.continuous)⟩
  change D.Stable (wCenter u)
  rw [Stable, PreservesInterpolation.wMap_pack.map u u v (fun _ => rfl)]
  exact wet_fixed (l := atTop) (fun n => (D.fan n).wet_press) D.fan_equi v hu

/-! ## Splitting detector -/

theorem switch_iff (x : B.Raw (X × Y)) :
    run (switch X Y) (x ⊠ x) = x ⊠ x ↔ ∃ a : B.Raw X, ∃ b : B.Raw Y, x = a ⊠ b := by
  have hc : switch X Y = swapG ⨟ crossG := rfl
  rw [hc, run_seq, run_swap]
  let := x.alphabet
  let : Alphabet X := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
  let : Alphabet Y := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_left ..)
  refine ⟨Saturated.split_of_cross (X := B.Raw) (A := X) (B := Y) x, ?_⟩
  rintro ⟨a, b, rfl⟩
  exact run_cross a b

variable {D}

/-- On replica-stable states, convergence to turn invariance detects products. -/
theorem Stable.detect {x : B.Raw (X × Y)} (hx : D.Stable x) :
    Tendsto (fun n => (D.turn n).press x) atTop (𝓝 x) ↔
      ∃ a : B.Raw X, ∃ b : B.Raw Y, x = a ⊠ b := by
  let y n := (D.turn n).press x
  have h : Tendsto (fun n => dist (y n ⊠ y n) (x ⊠ x)) atTop
      (𝓝 (dist (run (switch X Y) (x ⊠ x)) (x ⊠ x))) := by
    unfold Stable at hx
    refine (((continuous_run (X := B.Raw) (switch X Y)).tendsto _ |>.comp hx).dist hx).congr
      fun n => ?_
    rw [Function.comp_apply, switch_press, (D.fan n).isometry_press.dist_eq]
  rw [← switch_iff, ← dist_eq_zero]
  have hp : Tendsto (fun n => y n ⊠ y n) atTop (𝓝 (x ⊠ x)) ↔ Tendsto y atTop (𝓝 x) :=
    pair_tendsto.trans ⟨And.left, fun h => ⟨h, h⟩⟩
  rw [← hp, tendsto_iff_dist_tendsto_zero]
  exact ⟨tendsto_nhds_unique h, fun e => e ▸ h⟩

end ReplicaSwap
end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
end
end

end

/-!
# The classical core

With replica actions and readings, we construct a `StateSpace` with a `Transmission`.
Compatibility requirements wrapped in `Broadcast.Design`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT Raw Filter Topology

variable {B : Broadcast} {X Y Z W : Type}

namespace ReplicaSwap

variable (D : B.ReplicaSwap)

/-! ## The healthy stable core -/

def Good (x : B.Raw X) := Healthy x ∧ D.Stable x

theorem good_axis (X : Type) [Alphabet X] (t : ℝ) : D.Good (axis B X t) :=
  ⟨healthy_axis .., D.stable_axis ..⟩

theorem good_pack (x : B.Raw X) (y : B.Raw Y) : D.Good (x ⊠ y) ↔ D.Good x ∧ D.Good y := by
  rw [Good, healthy_pack, stable_pack]
  exact and_and_and_comm

def core : Subfamily B.Raw where
  carrier _ := {x | D.Good x}
  pack_mem hx hy := (D.good_pack ..).mpr ⟨hx, hy⟩
  run_mem e x h := ⟨(healthy_run e x).mpr h.1, h.2.act e⟩
  vac_mem :=
    (show vac (X := B.Raw) = axis B Unit 0 from Subsingleton.elim ..).symm ▸ D.good_axis Unit 0

instance : D.core.Round where
  closed _ := closed_healthy.inter D.stable_closed
  geo _ := geo_healthy.inter D.stable_geo
  wet _ u h := ⟨wet_healthy u (fun z => (h z).1), D.stable_wet u (fun z => (h z).2)⟩

def root (X : Type) [Alphabet X] (t : ℝ) : D.core.obj X :=
  ⟨axis B X t, D.good_axis X t⟩

theorem rooted [Alphabet X] (l : Line (D.core.obj X))
    (h : ∀ t, l t = D.root X t) (x : D.core.obj X) : x ∈ l.parallel := by
  have hl : l.map Subfamily.isometry_val = axis B X :=
    Line.ext fun t => congrArg (fun y => y.1) (h t)
  rw [← l.map_mem_parallel Subfamily.isometry_val, hl]
  exact x.2.1

def rotate (n : ℕ) (x : D.core.obj (X × Y)) : D.core.obj (X × Y) :=
  ⟨(D.turn n).press x.1, ((D.turn n).healthy_press _).mpr x.2.1, x.2.2.turn n⟩

theorem isometry_rotate (n : ℕ) : Isometry (D.rotate (X := X) (Y := Y) n) :=
  Isometry.of_dist_eq fun x y => (D.turn n).isometry_press.dist_eq x.1 y.1

theorem detect (x : D.core.obj (X × Y)) :
    Tendsto (fun n => D.rotate n x) atTop (𝓝 x) ↔
      ∃ a : D.core.obj X, ∃ b : D.core.obj Y, x = a ⊠ b := by
  rw [Subfamily.isometry_val.isEmbedding.tendsto_nhds_iff]
  refine x.2.2.detect.trans ?_
  constructor
  · rintro ⟨a, b, h⟩
    have hg : D.Good (a ⊠ b) := h ▸ x.2
    obtain ⟨ha, hb⟩ := (D.good_pack ..).mp hg
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext h⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.1, b.1, rfl⟩

end ReplicaSwap

variable {ι : Type} {w : Presentation.ThermalScale ι}

/-- Ingredients of a state space with transmission. -/
structure Design (E : ThermalSystem w) (P : Pattern w) (B : Broadcast) where
  fold : B.ReplicaSwap
  link : Link E P B
  readout : Readout E P
  /-- Replica acts trivially on paired readings. -/
  fixed {X Y : Type} [Alphabet X] (f : X → Y) (n : ℕ)
      {b t : ℝ} (hb : b ≤ 0) (ht : 0 ≤ t) :
    (fold.fan n).push (link.early.symm (readout.read (Prod.map f f) b 0 t)) =
      link.early.symm (readout.read (Prod.map f f) b 0 t)
  /-- Turn is by a localized block gate. -/
  gate (X : Type) [Alphabet X] (n : ℕ) :
    ∃ g : P.block X ⇝ P.block X,
      ∀ (Y : Type) [Alphabet Y] (x : B (X × Y)),
        link.act (invG (P.zip X Y) ⨟ g ⨷ idG ⨟ P.zip X Y) x = (fold.turn n).push x

namespace Design

variable {E : ThermalSystem w} {P : Pattern w} (D : Design E P B)

/-! ## Readings in raw wires -/

section
variable [Alphabet X] {t : ℝ}

def arc (f : X → Y) (t : ℝ) (n : ℕ) : B X :=
  D.link.early.symm (D.readout.read f (-n) 0 t)

theorem arc_law {f : X → Y} {g : X → Z} (h : Refines f g) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (n : ℕ) :
    dist (D.arc f s n) (D.arc g t n) ^ 2 =
      (s - t) ^ 2 * shannon g + s ^ 2 * (shannon f - shannon g) := by
  have h₀ : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  rw [← D.link.dist_early_sq, arc, arc, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    D.readout.dist_read_read_sq h h₀ hs h₀ ht]
  ring

theorem arc_zero (f : X → Y) (n : ℕ) : D.arc f 0 n = B.ghz X (-n) 0 := by
  have h₀ : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  rw [arc, D.readout.read_diag f h₀, ← D.link.early_ghz X h₀, Equiv.symm_apply_apply]

theorem exists_point (f : X → Y) (t : ℝ) :
    ∃ x, 0 ≤ t → Lim (D.arc f t) x := by
  by_cases ht : 0 ≤ t
  · suffices ∃ x, Lim (D.arc f t) x by exact ⟨this.choose, fun _ => this.choose_spec⟩
    refine Raw.exists_lim ⟨√(t ^ 2 * shannon f),
      Eventually.of_forall fun n => Real.le_sqrt_of_sq_le ?_⟩
    dsimp only
    rw [← D.arc_zero f, D.arc_law (.refl f) ht le_rfl]
    exact le_of_eq (by ring)
  · exact ⟨axis B X 0, fun h => (ht h).elim⟩

def point (f : X → Y) (t : ℝ) : B.Raw X := (D.exists_point f t).choose

theorem lim_point (f : X → Y) (ht : 0 ≤ t) : Lim (D.arc f t) (D.point f t) :=
  (D.exists_point f t).choose_spec ht

theorem point_law {f : X → Y} {g : X → Z} (h : Refines f g) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    dist (D.point f s) (D.point g t) ^ 2 =
      (s - t) ^ 2 * shannon g + s ^ 2 * (shannon f - shannon g) :=
  tendsto_nhds_unique (((D.lim_point f hs).dist (D.lim_point g ht)).pow 2)
    (tendsto_const_nhds.congr fun n => (D.arc_law h hs ht n).symm)

theorem point_zero (f : X → Y) : D.point f 0 = axis B X 0 :=
  (D.lim_point f le_rfl).eq (lim_axis ..) (D.arc_zero f)

theorem point_pair [Alphabet Z] (f : X → Y) (g : Z → W) (ht : 0 ≤ t) :
    D.point (Prod.map f g) t = D.point f t ⊠ D.point g t := by
  refine (D.lim_point _ ht).eq ((D.lim_point _ ht).pack (D.lim_point _ ht)) fun n => ?_
  apply D.link.early.injective
  simp only [Link.early_pack, arc, Equiv.apply_symm_apply]
  exact D.readout.read_pair _ _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht

theorem run_point [Alphabet Y] (e : X ≃ Y) (f : X → Z) (ht : 0 ≤ t) :
    run e (D.point f t) = D.point (f ∘ e.symm) t := by
  refine ((D.lim_point _ ht).run e).eq (D.lim_point _ ht) fun n => ?_
  apply D.link.early.injective
  simp only [Link.early_run, arc, Equiv.apply_symm_apply]
  exact D.readout.run_read _ _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht

theorem dist_point_axis (f : X → Y) (ht : 0 ≤ t) (s : ℝ) :
    dist (D.point f t) (axis B X s) ^ 2 =
      (t - s) ^ 2 * shannon f + (0 - s) ^ 2 * (width X - shannon f) := by
  refine tendsto_nhds_unique (((D.lim_point _ ht).dist (lim_axis ..)).pow 2)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_bottom s] with n hs
  rw [← D.link.dist_early_sq, D.link.early_ghz X hs, arc, Equiv.apply_symm_apply]
  exact (D.readout.dist_read_ghz_sq _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht hs).symm

theorem point_id (ht : 0 ≤ t) : D.point (@id X) t = axis B X t := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, D.dist_point_axis _ ht, shannon_id]
  ring

open scoped NNReal in
theorem healthy_point (f : X → Y) (ht : 0 ≤ t) : Healthy (D.point f t) := by
  refine tendsto_nhds_unique
    (((axis B X).pos.tendsto_sq (D.point f t)).add ((axis B X).neg.tendsto_sq (D.point f t))) ?_
  have hs : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.map_coe_atTop.le
  refine (tendsto_const_nhds (x := t ^ 2 * shannon f) |>.div_atTop hs).congr fun s => ?_
  rw [Line.pos_apply, Line.neg_apply, D.dist_point_axis _ ht, D.dist_point_axis _ ht,
    Line.pos_speed, Line.neg_speed, axis_speed, mul_pow, Real.sq_sqrt (width_nonneg _)]
  ring

theorem stable_point (f : X → Y) (ht : 0 ≤ t) : D.fold.Stable (D.point f t) := by
  rw [ReplicaSwap.Stable, ← D.point_pair f f ht]
  refine tendsto_const_nhds.congr fun n => Eq.symm ?_
  have h := D.lim_point (Prod.map f f) ht
  exact (h.press _).eq h (fun m => D.fixed f n (neg_nonpos.mpr (Nat.cast_nonneg m)) ht)

/-! ## Assembly -/

def reading (f : X → Y) (t : ℝ) : D.fold.core.obj X :=
  ⟨D.point f (max 0 t), D.healthy_point f (le_max_left ..), D.stable_point f (le_max_left ..)⟩

theorem val_reading (f : X → Y) (ht : 0 ≤ t) : (D.reading f t).1 = D.point f t := by
  change D.point f (max 0 t) = _
  rw [max_eq_right ht]

end

def arena : StateSpace where
  S := D.fold.core.obj
  alphabet x := x.1.alphabet
  anchor := D.fold.root
  dist_anchor_sq X _ s t := by
    change dist (axis B X s) (axis B X t) ^ 2 = _
    rw [Line.dist_eq, axis_speed, mul_pow, Real.sq_sqrt (width_nonneg _), Real.dist_eq, sq_abs]
  anchor_prod X Y _ _ t := Subtype.ext (congrArg (fun l : Line _ => l t) (axis_prod B X Y))
  run_anchor e t := Subtype.ext (run_axis B e t)
  healthy := D.fold.rooted
  read := D.reading
  dist_read_sq f _ _ hs ht := by
    rw [← Subfamily.isometry_val.dist_eq, D.val_reading _ hs, D.val_reading _ ht,
      D.point_law (.refl f) hs ht]
    ring
  read_zero f := Subtype.ext ((D.val_reading f le_rfl).trans (D.point_zero f))
  read_id _ _ _ ht := Subtype.ext ((D.val_reading _ ht).trans (D.point_id ht))
  read_pair f g _ ht := Subtype.ext (by
    rw [Subfamily.val_pack, D.val_reading _ ht, D.val_reading _ ht, D.val_reading _ ht,
      D.point_pair f g ht])
  run_read e f _ ht := Subtype.ext (by
    rw [Subfamily.val_run, D.val_reading _ ht, D.val_reading _ ht, D.run_point e f ht])
  dist_read_of_refines h _ ht := by
    rw [← Subfamily.isometry_val.dist_eq, D.val_reading _ ht, D.val_reading _ ht,
      D.point_law h ht ht]
    ring
  flipPair := D.fold.rotate
  isometry_flipPair := D.fold.isometry_rotate
  flipPair_pack n x z := Subtype.ext (D.fold.turn_press_join x.1 z.1 n)
  tendsto_flipPair_iff := D.fold.detect

def transmission : Transmission E P B D.arena where
  toLink := D.link
  put x := late x.1
  isometry_put := isometry_late.comp Subfamily.isometry_val
  wMap_put := wMap_late.comp Subfamily.wMap_val
  put_pack x y := late_pack x.1 y.1
  put_run e x := late_run e x.1
  put_anchor X _ t := late_axis B X t
  lim_flipPair X _ n := by
    obtain ⟨g, hg⟩ := D.gate X n
    refine ⟨g, fun Y _ x _ h => ?_⟩
    have hx : Lim _ x.1 := h
    exact (hx.press (D.fold.turn n)).congr (Eventually.of_forall fun _ => (hg Y _).symm)

end Design
end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
