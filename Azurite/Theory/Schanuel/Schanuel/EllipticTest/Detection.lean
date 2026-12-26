/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticTest/Detection.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Return.GaussianGL
public import Azurite.Theory.Schanuel.Schanuel.Return.Rotation
public import Azurite.Theory.Schanuel.Schanuel.Growth.Geodesics
public import Azurite.Theory.Schanuel.Schanuel.Growth.Root
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Calibration
import Azurite.Theory.Schanuel.Schanuel.CAT.Disk

set_option linter.all false -- as in the upstream build

section

/-!
# Label spaces and vertical actions

A `Strand` records label spaces at each scale and a Gaussian matrix action.
We define products, equivalences and the action of return maps on states.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth Circuit Return CAT
open scoped Alphabet unitInterval

variable {ι : Type} {B : ScaledFamily ι}

structure Strand (B : ScaledFamily ι) where
  X : ι → Type
  alphabet : ∀ i, Alphabet (X i)
  rot : ∀ i, GaussianGL →* Equiv.Perm (X i)

attribute [instance] Strand.alphabet

variable {S T U V : Strand B}

namespace Strand

/-- StateFamily states on a strand -/
abbrev At (S : Strand B) := StateFamily B S.X

abbrev hot (S : Strand B) : S.At := StateFamily.anchor B S.X 1

/-- Vertical action on the states. -/
abbrev act (S : Strand B) (i : ι) (g : GaussianGL) : B.arena i (S.X i) → B.arena i (S.X i) :=
  run (S.rot i g)

/-- Vertical action of a return script. -/
abbrev repaint (p : RotationTree ι GaussianGL) (x : S.At) : S.At :=
  fun i => p.run i (S.act i) (x i)

lemma repaint_apply (p : RotationTree ι GaussianGL) (x : S.At) (i : ι) :
    repaint p x i = p.run i (S.act i) (x i) := rfl

/-- A script applied with any family of gates fixes the hot point. -/
lemma run_hot {Γ : Type} (p : RotationTree ι Γ) (i : ι) (g : Γ → Equiv.Perm (S.X i)) :
    p.run i (fun a => run (g a)) (S.hot i) = S.hot i := by
  refine p.run_prop (P := (· = S.hot i)) ?_ ?_ ?_ i rfl
  · intro a x hx
    rw [hx]
    exact (B.arena i).run_anchor _ _
  · intro t x y hx hy
    rw [hx, hy, chord_same]
  · intro f hf
    rw [show f = ContinuousMap.const _ (S.hot i) from ContinuousMap.ext hf, wCenter_const]

lemma repaint_hot (S : Strand B) (p : RotationTree ι GaussianGL) :
    repaint p S.hot = S.hot :=
  funext fun i => run_hot p i (S.rot i)

abbrev prod (S T : Strand B) : Strand B where
  X i := S.X i × T.X i
  alphabet i := inferInstance
  rot i := {
    toFun g := Equiv.prodCongr (S.rot i g) (T.rot i g)
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := fun _ _ => by rw [map_mul, map_mul]; rfl }

abbrev mate (x : S.At) (y : T.At) : (S.prod T).At := x.pack y

lemma hot_prod (S T : Strand B) : (S.prod T).hot = mate S.hot T.hot :=
  funext fun i => (B.arena i).anchor_prod ..

lemma mate_apply (x : S.At) (y : T.At) (i : ι) : mate x y i = x i ⊠ y i := rfl

lemma sq_mate (x x' : S.At) (y y' : T.At) :
    StateFamily.sq (mate x y) (mate x' y') = x.sq x' + y.sq y' := by
  simp only [StateFamily.sq, ← Scale.eval_add]
  exact B.eval_congr (.of_forall fun i => Nice.sq_pack (x i) (x' i) (y i) (y' i))

lemma d_mate_right (x x' : S.At) (y : T.At) :
    StateFamily.distRoot (mate x y) (mate x' y) = x.distRoot x' :=
  B.root.eval_congr (.of_forall fun i => dist_pack_right (x i) (x' i) (y i))

lemma d_mate_left (x : S.At) (y y' : T.At) :
    StateFamily.distRoot (mate x y) (mate x y') = y.distRoot y' :=
  B.root.eval_congr (.of_forall fun i => dist_pack_left (x i) (y i) (y' i))

/-- Chord, typed. -/
abbrev weft (x y : S.At) (t : I) : S.At := x.geo y t

lemma weft_self (x : S.At) (t : I) : weft x x t = x :=
  funext fun _ => chord_same ..

lemma weft_mate (x x' : S.At) (y y' : T.At) (t : I) :
    weft (mate x y) (mate x' y') t = mate (weft x x' t) (weft y y' t) :=
  funext fun i => chord_pack (x i) (x' i) (y i) (y' i) t

lemma run_pair {Γ X Y : Type} {A : StateSpace} (p : RotationTree ι Γ) (i : ι)
    (e : Γ → Equiv.Perm X) (f : Γ → Equiv.Perm Y) (x : A X) (y : A Y) :
    p.run i (fun g => run (Equiv.prodCongr (e g) (f g))) (x ⊠ y) =
      p.run i (fun g => run (e g)) x ⊠ p.run i (fun g => run (f g)) y := by
  refine p.run_rel₃ (R := fun u v w => u = v ⊠ w) ?_ ?_ ?_ i rfl
  · rintro g _ v w rfl
    exact run_par (e g) (f g) v w
  · rintro t _ v w _ v' w' rfl rfl
    exact chord_pack v v' w w' t
  · intro u v w hu
    exact (PreservesInterpolation.wMap_pack.map v w u (fun z => (hu z).symm)).symm

lemma repaint_mate (p : RotationTree ι GaussianGL) (x : S.At) (y : T.At) :
    repaint p (mate x y) = mate (repaint p x) (repaint p y) :=
  funext fun i => run_pair p i (S.rot i) (T.rot i) (x i) (y i)

/-- Equivalence of strands -/
structure Zip (S T : Strand B) where
  perm : ∀ i, S.X i ≃ T.X i
  rotates : ∀ i g a, perm i (S.rot i g a) = T.rot i g (perm i a)

namespace Zip

abbrev send (e : Zip S T) (x : S.At) : T.At := fun i => run (e.perm i) (x i)

lemma hot (e : Zip S T) : e.send S.hot = T.hot :=
  funext fun i => (B.arena i).run_anchor (e.perm i) 1

lemma send_sq (e : Zip S T) (x y : S.At) :
    StateFamily.sq (e.send x) (e.send y) = x.sq y :=
  B.eval_congr (.of_forall fun i => congrArg (· ^ 2) (dist_run (e.perm i) (x i) (y i)))

lemma repaint_send (e : Zip S T) (p : RotationTree ι GaussianGL) (x : S.At) :
    repaint p (e.send x) = e.send (repaint p x) := by
  funext i
  symm
  refine p.run_rel (actX := S.act i) (actY := T.act i)
    (R := fun u v => run (e.perm i) u = v) ?_ ?_ ?_ i rfl
  · rintro g u _ rfl
    rw [act, act, ← run_seq, ← run_seq]
    congr 1
    exact Equiv.ext (e.rotates i g)
  · rintro t u _ u' _ rfl rfl
    exact run_chord (e.perm i) u u' t
  · intro u v h
    exact (PreservesInterpolation.wMap_run (e.perm i)).map u v h

abbrev refl (S : Strand B) : Zip S S where
  perm _ := Equiv.refl _
  rotates _ _ _ := rfl

lemma refl_send (x : S.At) : (refl S).send x = x :=
  funext fun i => run_id (x i)

abbrev symm (e : Zip S T) : Zip T S where
  perm i := (e.perm i).symm
  rotates i g a := (e.perm i).symm_apply_eq.mpr (by rw [e.rotates, Equiv.apply_symm_apply])

lemma symm_send (e : Zip S T) (x : S.At) : e.symm.send (e.send x) = x :=
  funext fun i => run_inv (e.perm i) (x i)

abbrev trans (e : Zip S T) (f : Zip T U) : Zip S U where
  perm i := (e.perm i).trans (f.perm i)
  rotates i g a := by rw [Equiv.trans_apply, e.rotates, f.rotates]; rfl

lemma trans_send (e : Zip S T) (f : Zip T U) (x : S.At) :
    (e.trans f).send x = f.send (e.send x) :=
  funext fun i => run_seq (e.perm i) (f.perm i) (x i)

abbrev prod (e : Zip S U) (f : Zip T V) : Zip (S.prod T) (U.prod V) where
  perm i := Equiv.prodCongr (e.perm i) (f.perm i)
  rotates i g a := Prod.ext (e.rotates i g a.1) (f.rotates i g a.2)

lemma prod_send (e : Zip S U) (f : Zip T V) (x : S.At) (y : T.At) :
    (e.prod f).send (mate x y) = mate (e.send x) (f.send y) :=
  funext fun i => run_par (e.perm i) (f.perm i) (x i) (y i)

end Zip

/-- Equivalence of states via equivalence of strands -/
def Alike (x : S.At) (y : T.At) : Prop :=
  ∃ e : Zip S T, e.send x = y

namespace Alike

variable {x : S.At} {y : T.At} {z : U.At}

lemma refl (x : S.At) : Alike x x :=
  ⟨_, Zip.refl_send x⟩

lemma symm : Alike x y → Alike y x := by
  rintro ⟨e, rfl⟩
  exact ⟨_, e.symm_send x⟩

lemma trans : Alike x y → Alike y z → Alike x z := by
  rintro ⟨e, rfl⟩ ⟨f, rfl⟩
  exact ⟨_, e.trans_send f x⟩

lemma prod {x' : U.At} {y' : V.At} :
    Alike x x' → Alike y y' → Alike (mate x y) (mate x' y') := by
  rintro ⟨e, rfl⟩ ⟨f, rfl⟩
  exact ⟨_, e.prod_send f x y⟩

variable (x y z)

lemma swap : Alike (mate x y) (mate y x) :=
  ⟨⟨fun _ => Equiv.prodComm .., fun _ _ _ => rfl⟩,
    funext fun i => run_swap (x i) (y i)⟩

lemma assoc : Alike (mate (mate x y) z) (mate x (mate y z)) :=
  ⟨⟨fun _ => Equiv.prodAssoc .., fun _ _ _ => rfl⟩,
    funext fun i => run_assoc (x i) (y i) (z i)⟩

lemma shuffle (w : V.At) :
    Alike (mate (mate x y) (mate z w)) (mate (mate x z) (mate y w)) := by
  refine (assoc ..).trans (.trans (.prod (.refl x) ?_) (.symm (.assoc ..)))
  exact (assoc ..).symm.trans (.trans (.prod (.swap y z) (.refl w)) (.assoc ..))

end Alike

/-- A family of commuting gates, e.g. for a "horizontal" action -/
structure Tow (S : Strand B) (Γ : Type) where
  gate : ∀ i, Γ → Equiv.Perm (S.X i)
  comm : ∀ i a g, Commute (gate i a) (S.rot i g)

namespace Tow

variable {Γ : Type} (e : Tow S Γ)

abbrev pull (p : RotationTree ι Γ) (x : S.At) : S.At :=
  fun i => p.run i (fun a => run (e.gate i a)) (x i)

abbrev pad (T : Strand B) : Tow (S.prod T) Γ where
  gate i a := Equiv.prodCongr (e.gate i a) (Equiv.refl _)
  comm i a g := Equiv.ext fun x =>
    Prod.ext (DFunLike.congr_fun (e.comm i a g).eq x.1) rfl

lemma pad_pull_hot (T : Strand B) (p : RotationTree ι Γ) (x : S.At) :
    (e.pad T).pull p (mate x T.hot) = mate (e.pull p x) T.hot := by
  funext i
  refine (run_pair p i (e.gate i) (fun _ => Equiv.refl _) (x i) (T.hot i)).trans ?_
  rw [run_hot]
  rfl

end Tow

end Strand

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
end
end

end

section

/-!
# Pass by tests

Part of the EllipticTest argument.

We axiomatize the following situation. Some states are privileged (base states).
In our application these satisfy a vertical return condition and a finiteness condition.
All we care about here is that they are closed under product, include the hot point,
and are preserved by equivalences of strands.

A probe is a nonnegative measurement on arena states which is Lipschitz,
quasiconvex, W-quasiconvex, and invariant under alphabet permutations commuting
with our designated vertical group. For tests which measure macroscopic states, we just
use probes at each scale. Now `Pass x ε` says that every test bounded above by b on
base states is bounded above by b+ε at x.

Pass has various stability properties, such as under horizontal action (scripts
with commuting gates). Perhaps less obvious, Pass survives **products**: given a
test on a product, we can "plug in" one of the inputs to see it as a test on
the other strand, and similarly for the other input. Sandwiching them gives the result.

The final calibration predicate needs to do one more relaxation: Pass with arbitrarily
small tolerance at the expense of allowing padding with an auxiliary strand.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Circuit Return CAT
open scoped Alphabet unitInterval

namespace EllipticReturn.Probe

variable {A : StateSpace} {X Y G : Type} [Group G]
variable {ρ : G →* Equiv.Perm X} {Δ : A X → ℝ}

lemma continuous (h : Probe ρ Δ) : Continuous Δ :=
  have ht : LipschitzWith 10 Δ := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using h.lip x y
  ht.continuous

lemma bigger {H : Type} [Group H] (τ : H →* Equiv.Perm X) (j : G →* H)
    (h : Probe (τ.comp j) Δ) : Probe τ Δ :=
  {h with invariant := fun e he => h.invariant e (fun g => he (j g))}

lemma precomp (h : Probe ρ Δ) {τ : G →* Equiv.Perm Y} {f : A Y → A X}
    (hf : Isometry f) (hw : WMap f)
    (he : ∀ e : Equiv.Perm Y, (∀ g, Commute e (τ g)) →
      ∃ e' : Equiv.Perm X, (∀ g, Commute e' (ρ g)) ∧ ∀ x, f (run e x) = run e' (f x)) :
    Probe τ (fun x => Δ (f x)) where
  nonneg _ := h.nonneg _
  lip x y := (h.lip (f x) (f y)).trans_eq (by rw [hf.dist_eq])
  chord_le x y t := by
    rw [hf.map_chord]
    exact h.chord_le ..
  w_le u b hu := by
    let v : C(Circle, A X) := ⟨_, hw.continuous.comp u.continuous⟩
    rw [hw.map u v (fun _ => rfl)]
    exact h.w_le v b hu
  invariant e he' x := by
    obtain ⟨e', hcomm, hx⟩ := he e he'
    rw [hx, h.invariant _ hcomm]

lemma relabel (h : Probe ρ Δ) {τ : G →* Equiv.Perm Y}
    (e : Y ≃ X) (he : ∀ g a, e (τ g a) = ρ g (e a)) :
    Probe τ (fun x => Δ (run e x)) := by
  refine h.precomp (isometry_run (show Y ⇝ X from e)) (PreservesInterpolation.wMap_run (show Y ⇝ X from e))
    (fun p hp => ?_)
  refine ⟨e.symm.trans (p.trans e), fun g => ?_, fun x => ?_⟩
  · apply Equiv.ext
    intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    change e (p (e.symm (ρ g (e b)))) = ρ g (e (p (e.symm (e b))))
    rw [← he, ← he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg e (DFunLike.congr_fun (hp g).eq b)
  · change run e (run p x) = run (invG e ⨟ p ⨟ e) (run e x)
    rw [run_seq, run_inv, run_seq]

end EllipticReturn.Probe

namespace EllipticTest

open EllipticReturn Strand Filter

variable {ι : Type} {B : ScaledFamily ι} {S T : Strand B}

/-- A test for macroscopic states. -/
structure Trial (S : Strand B) where
  Δ : ∀ i, B.arena i (S.X i) → ℝ
  ok : ∀ᶠ i in B.U, Probe (S.rot i) (Δ i)

namespace Trial

/-- Numerical value of the test -/
def val (d : Trial S) (x : S.At) : RealGerm B.U :=
  B.root.eval fun i => d.Δ i (x i)

lemma val_nonneg (d : Trial S) (x : S.At) : 0 ≤ d.val x :=
  B.root.eval_nonneg (d.ok.mono fun _ h => h.nonneg _)

lemma val_sub (d : Trial S) (x y : S.At) :
    |d.val x - d.val y| ≤ 10 * x.distRoot y := by
  rw [val, val, ← Scale.eval_sub, ← Scale.eval_abs, StateFamily.distRoot,
    ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 10, ← B.root.eval_const_mul]
  exact B.root.eval_mono (d.ok.mono fun _ h => h.lip ..)

lemma val_weft (d : Trial S) (x y : S.At) (t : I) :
    d.val (weft x y t) ≤ max (d.val x) (d.val y) := by
  rw [val, val, val, ← Scale.eval_max]
  exact B.root.eval_mono (d.ok.mono fun _ h => h.chord_le ..)

lemma val_pull (d : Trial S) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) (x : S.At) :
    d.val (e.pull p x) ≤ d.val x := by
  refine B.root.eval_mono (d.ok.mono fun i h => ?_)
  refine p.run_prop (P := fun y => d.Δ i y ≤ d.Δ i (x i)) ?_ ?_ ?_ i le_rfl
  · intro a y hy
    rwa [h.invariant _ (e.comm i a)]
  · intro t y z hy hz
    exact (h.chord_le y z t).trans (max_le hy hz)
  · intro u hu
    exact h.w_le u _ hu

/-- Pull a trial back along a relabeling -/
abbrev back (d : Trial T) (e : Zip S T) : Trial S where
  Δ i x := d.Δ i (run (e.perm i) x)
  ok := d.ok.mono fun i h => h.relabel (e.perm i) (e.rotates i)

/-- Plug in an input on the left -/
abbrev plugLeft (d : Trial (S.prod T)) (x : S.At) : Trial T where
  Δ i y := d.Δ i (x i ⊠ y)
  ok := d.ok.mono fun i h => by
    refine h.precomp (isometry_pack_left (x i)) ⟨(isometry_pack_left (x i)).continuous, ?_⟩ ?_
    · intro u v hu
      simpa only [wCenter_const] using
        PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ (x i)) u v hu
    · intro e he
      refine ⟨Equiv.prodCongr (Equiv.refl _) e, ?_, ?_⟩
      · exact fun g => Equiv.ext fun a => Prod.ext rfl (DFunLike.congr_fun (he g).eq a.2)
      · intro y
        refine Eq.trans ?_ (run_par idG e (x i) y).symm
        rw [run_id]

end Trial

/-- Base states -/
abbrev BaseFam (B : ScaledFamily ι) := ∀ ⦃S : Strand B⦄, S.At → Prop

structure Grounded (P : BaseFam B) : Prop where
  hot (S : Strand B) : P (Strand.hot S)
  zip {S T : Strand B} (e : Zip S T) {x : S.At} : P x → P (e.send x)
  mate {S T : Strand B} {x : S.At} {y : T.At} : P x → P y → P (mate x y)

def Pass (P : BaseFam B) (x : S.At) (ε : ℝ) : Prop :=
  ∀ (d : Trial S) (b : RealGerm B.U), (∀ y, P y → d.val y ≤ b) →
    d.val x ≤ b + algebraMap ℝ _ ε

namespace Pass

variable {P : BaseFam B} {x x' : S.At} {y : T.At} {ε ε' : ℝ}

lemma mono (hx : Pass P x ε) (h : ε ≤ ε') : Pass P x ε' :=
  fun d b hb => (hx d b hb).trans (add_le_add le_rfl ((algebraMap_strictMono _).monotone h))

lemma base (hx : P x) : Pass P x 0 :=
  fun _ _ hb => by rw [map_zero, add_zero]; exact hb x hx

lemma weft (hx : Pass P x ε) (hx' : Pass P x' ε) (t : I) :
    Pass P (Strand.weft x x' t) ε :=
  fun d b hb => (d.val_weft x x' t).trans (max_le (hx d b hb) (hx' d b hb))

lemma tow (hx : Pass P x ε) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) :
    Pass P (e.pull p x) ε :=
  fun d b hb => (d.val_pull e p x).trans (hx d b hb)

lemma close (hx : Pass P x ε) {r : ℝ} (hd : x.distRoot x' ≤ algebraMap ℝ _ r) :
    Pass P x' (ε + 10 * r) := by
  rw [StateFamily.distRoot_comm] at hd
  intro d b hb
  rw [map_add, ← add_assoc, map_mul, map_ofNat]
  exact ((sub_le_iff_le_add').mp (abs_le.mp (d.val_sub x' x)).2).trans
    (add_le_add (hx d b hb) (mul_le_mul_of_nonneg_left hd (by norm_num)))

lemma alike (hx : Pass P x ε) (h : Grounded P) (e : Alike x y) :
    Pass P y ε := by
  obtain ⟨f, rfl⟩ := e
  exact fun d b hb => hx (d.back f) b (fun _ hz => hb _ (h.zip f hz))

lemma base_mate (hx : P x) (hy : Pass P y ε) (h : Grounded P) :
    Pass P (mate x y) ε :=
  fun d b hb => hy (d.plugLeft x) b (fun _ hz => hb _ (h.mate hx hz))

lemma mate_base (hx : Pass P x ε) (hy : P y) (h : Grounded P) :
    Pass P (mate x y) ε :=
  (base_mate hy hx h).alike h (.swap ..)

/-- Product of passes -/
lemma prod (hx : Pass P x ε) (hy : Pass P y ε') (h : Grounded P) :
    Pass P (mate x y) (ε + ε') := by
  intro d b hb
  rw [map_add, ← add_assoc]
  exact hy (d.plugLeft x) _ (fun _ hz => hx.mate_base hz h d b hb)

end Pass

/-!
## Stabilization

We relax by allowing padding with the hot state on an auxiliary strand.
This enables a cancellation principle by dilution; see below.
-/

def Padded (P : BaseFam B) (x : S.At) (ε : ℝ) : Prop :=
  ∃ T : Strand B, Pass P (mate x T.hot) ε

def Steady (P : BaseFam B) (x : S.At) : Prop :=
  ∀ ε > 0, Padded P x ε

variable {P : BaseFam B} {x x' : S.At} {y : T.At} {ε ε' : ℝ}

lemma Padded.cancel_hot (hx : Padded P (mate x T.hot) ε) (h : Grounded P) : Padded P x ε := by
  obtain ⟨U, hU⟩ := hx
  refine ⟨T.prod U, ?_⟩
  rw [hot_prod]
  exact hU.alike h (.assoc ..)

lemma Padded.close (hx : Padded P x ε) {r : ℝ} (hd : x.distRoot x' ≤ algebraMap ℝ _ r) :
    Padded P x' (ε + 10 * r) := by
  obtain ⟨U, hU⟩ := hx
  exact ⟨U, hU.close (by rwa [d_mate_right])⟩

lemma Pass.steady (hx : Pass P x 0) (h : Grounded P) : Steady P x :=
  fun _ he => ⟨S, (hx.mate_base (h.hot S) h).mono he.le⟩

namespace Steady

lemma base (hx : P x) (h : Grounded P) : Steady P x :=
  (Pass.base hx).steady h

lemma hot (h : Grounded P) (S : Strand B) : Steady P S.hot :=
  base (h.hot S) h

lemma of_approx (hx : ∀ r > (0:ℝ), ∃ z : S.At, Steady P z ∧ z.distRoot x ≤ algebraMap ℝ _ r) :
    Steady P x := by
  intro ε he
  obtain ⟨z, hz, hd⟩ := hx (ε / 20) (by positivity)
  rw [show ε = ε / 2 + 10 * (ε / 20) by ring]
  exact (hz _ (half_pos he)).close hd

lemma of_approx_sq
    (hx : ∀ r > (0:ℝ), ∃ z : S.At, Steady P z ∧ z.sq x ≤ algebraMap ℝ _ r) :
    Steady P x := by
  refine of_approx (fun r hr => ?_)
  obtain ⟨z, hz, hd⟩ := hx (r^2) (by positivity)
  exact ⟨z, hz, (z.distRoot_le_iff _ hr.le).mpr hd⟩

lemma congr (hx : Steady P x) (hd : x.sq x' = 0) : Steady P x' :=
  of_approx_sq fun _ hr => ⟨x, hx, by
    rw [hd, ← map_zero (algebraMap ℝ (RealGerm B.U))]
    exact (algebraMap_strictMono _).monotone hr.le⟩

lemma prod (hx : Steady P x) (hy : Steady P y) (h : Grounded P) :
    Steady P (mate x y) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx _ (half_pos he)
  obtain ⟨V, hV⟩ := hy _ (half_pos he)
  refine ⟨U.prod V, ?_⟩
  rw [hot_prod, ← add_halves ε]
  exact (hU.prod hV h).alike h (.shuffle ..)

lemma chord (hx : Steady P x) (hx' : Steady P x') (h : Grounded P) (t : I) :
    Steady P (weft x x' t) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  obtain ⟨V, hV⟩ := hx' ε he
  refine ⟨U.prod V, ?_⟩
  rw [← weft_self (U.prod V).hot t, ← weft_mate, hot_prod]
  apply Pass.weft
  · exact (hU.mate_base (h.hot V) h).alike h (.assoc ..)
  · exact (hV.mate_base (h.hot U) h).alike h
      (.trans (.assoc ..) (.prod (.refl _) (.swap ..)))

lemma alike (hx : Steady P x) (h : Grounded P) (e : Alike x y) : Steady P y := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  exact ⟨U, hU.alike h (e.prod (.refl _))⟩

lemma tow (hx : Steady P x) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) :
    Steady P (e.pull p x) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  exact ⟨U, by rw [← e.pad_pull_hot]; exact hU.tow _ _⟩

/-! ## Dilution and cancellation -/

/-- Dilute a spectator: average with itself in a separate register. -/
private lemma dilute (hx : Steady P (mate x y)) (h : Grounded P) :
    ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧ z.sq U.hot = y.sq T.hot / 2 := by
  have h₁ := (hx.prod (hot h T) h).alike h (.assoc ..)
  have h₂ := h₁.alike h (.prod (.refl _) (.swap ..))
  have h₃ := h₁.chord h₂ h halfTime
  rw [weft_mate, weft_self, weft_mate] at h₃
  refine ⟨T.prod T, _, h₃, ?_⟩
  rw [hot_prod, sq_mate]
  rw [StateFamily.sq, StateFamily.sq, StateFamily.sq, ← Scale.eval_add,
    ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← B.eval_div_const]
  refine B.eval_congr (.of_forall fun i => ?_)
  simp only [weft, StateFamily.geo, dist_chord_left, dist_chord_right, coe_halfTime]
  rw [dist_comm (T.hot i) (y i)]
  ring

open scoped Topology in
private lemma dilute_arbitrarily (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : y.sq T.hot ≤ algebraMap ℝ _ C) (r : ℝ) (hr : 0 < r) :
    ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧ z.sq U.hot ≤ algebraMap ℝ _ r := by
  have hN (n : ℕ) : ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧
      z.sq U.hot ≤ algebraMap ℝ _ (C / 2^n) := by
    induction n with
    | zero => rw [pow_zero, div_one]; exact ⟨_, _, hx, hd⟩
    | succ n ih =>
      obtain ⟨U, z, hz, hc⟩ := ih
      obtain ⟨V, t, ht, he⟩ := dilute hz h
      refine ⟨V, t, ht, ?_⟩
      rw [he, pow_succ, ← div_div, map_div₀, map_ofNat]
      gcongr
  have ht : Tendsto (fun n : ℕ => C / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  obtain ⟨U, z, hz, hc⟩ := hN n
  exact ⟨U, z, hz, hc.trans ((algebraMap_strictMono _) hn).le⟩

lemma fst (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : y.sq T.hot ≤ algebraMap ℝ _ C) :
    Steady P x := by
  intro ε he
  obtain ⟨U, z, hz, hc⟩ := dilute_arbitrarily hx h hd ((ε / 20)^2) (by positivity)
  rw [show ε = ε / 2 + 10 * (ε / 20) by ring]
  refine ((hz _ (half_pos he)).close (x' := mate x U.hot) ?_).cancel_hot h
  rw [d_mate_left]
  exact (z.distRoot_le_iff _ (by positivity)).mpr hc

lemma snd (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : x.sq S.hot ≤ algebraMap ℝ _ C) :
    Steady P y :=
  (hx.alike h (.swap ..)).fst h hd

end Steady

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# Detection

Further properties of steady states for the EllipticTest argument.

* Pass is closed under W disk interpolation.
* Steady states are invariant under any rotation fixing all base states
  (via a displacement probe).
* A criterion for vanishing spin of steady states, given a supply of spin probes.

In the last bullet the hypothesis goes across all strands, as we will apply on a padded
strand where the state has Pass with a specified tolerance. The resulting spin information
descends to the original strand.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Growth Return Circuit Filter Metric
open scoped Alphabet

namespace EllipticReturn.Probe

variable {A : StateSpace} {X G : Type} [Group G] {Δ : A X → ℝ}

lemma rim {ρ : G →* Equiv.Perm X} (h : Probe ρ Δ)
    {f : ℂ → A X} (hf : WHolo f (closedBall 0 1)) :
    ∃ w : Circle, ∀ z ∈ closedBall (0 : ℂ) 1, Δ (f z) ≤ Δ (f w) := by
  let u : C(Circle, A X) := ⟨_, hf.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)⟩
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (h.continuous.comp u.continuous).continuousOn
  refine ⟨w, fun z hz => ?_⟩
  rw [hf.eq_fill u (fun _ => rfl) hz]
  rcases disk_cases hz with hj|⟨v,rfl⟩
  · rw [fill_eq hj]
    exact h.w_le _ _ (fun _ => hw (Set.mem_univ _))
  · rw [fill_circle]
    exact hw (Set.mem_univ v)

lemma movement (ρ : G →* Equiv.Perm X) (g : G) :
    Probe ρ (fun x : A X => dist (run (ρ g) x) x) where
  nonneg _ := dist_nonneg
  lip x y := by
    rw [← Real.dist_eq]
    refine (dist_dist_dist_le ..).trans ?_
    rw [dist_run]
    linarith [dist_nonneg (x := x) (y := y)]
  invariant e he x := by
    have hc : (e ⨟ ρ g : X ⇝ X) = ρ g ⨟ e := (he g).eq.symm
    rw [← run_seq, hc, run_seq, dist_run]
  chord_le x y t := by
    rw [run_chord]
    refine (dist_chord_le ..).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ (dist (run (ρ g) y) y)) (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left (le_max_right (dist (run (ρ g) x) x) _) t.2.1)).trans ?_)
    rw [← add_mul, sub_add_cancel, one_mul]
  w_le u b hu := by
    have hb : 0 ≤ b := dist_nonneg.trans (hu 1)
    have hm : WMap (fun x : A X => run (ρ g) x) := PreservesInterpolation.wMap_run _
    let v : C(Circle, A X) := ⟨_, hm.continuous.comp u.continuous⟩
    rw [hm.map u v (fun _ => rfl)]
    refine (lipschitz_wCenter.dist_le_mul v u).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact (ContinuousMap.dist_le hb).mpr hu

end EllipticReturn.Probe

namespace EllipticTest

open EllipticReturn Strand

variable {ι : Type} {B : ScaledFamily ι} {S : Strand B} {P : BaseFam B} {x : S.At}

lemma Pass.rim {ε : ℝ} (f : ∀ i, ℂ → B.arena i (S.X i))
    (hf : ∀ i, WHolo (f i) (closedBall 0 1))
    (hr : ∀ w : ι → Circle, Pass P (fun i => f i (w i) : S.At) ε)
    (z : ι → ℂ) (hz : ∀ i, z i ∈ closedBall (0 : ℂ) 1) :
    Pass P (fun i => f i (z i) : S.At) ε := by
  intro d b hb
  have h (i : ι) (hi : Probe (S.rot i) (d.Δ i)) :
      ∃ w : Circle, d.Δ i (f i (z i)) ≤ d.Δ i (f i w) := by
    obtain ⟨w, hw⟩ := hi.rim (hf i)
    exact ⟨w, hw _ (hz i)⟩
  choose! w hw using h
  refine le_trans ?_ (hr w d b hb)
  exact B.root.eval_mono (d.ok.mono hw)

abbrev turnBy (g : GaussianGL) (x : S.At) : S.At :=
  fun i => S.act i g (x i)

private lemma turn_hot (g : GaussianGL) (S : Strand B) :
    turnBy g S.hot = S.hot :=
  funext fun i => (B.arena i).run_anchor _ _

private lemma turn_mate (g : GaussianGL) (x : S.At) {T : Strand B} (y : T.At) :
    turnBy g (mate x y) = mate (turnBy g x) (turnBy g y) :=
  funext fun i => run_par (S.rot i g) (T.rot i g) (x i) (y i)

lemma Steady.movement (hx : Steady P x) (g : GaussianGL)
    (h : ∀ (T : Strand B) (y : T.At), P y → StateFamily.sq (turnBy g y) y = 0) :
    StateFamily.sq (turnBy g x) x = 0 := by
  rw [← StateFamily.distRoot_eq_zero_iff]
  apply le_antisymm _ (StateFamily.distRoot_nonneg ..)
  rw [← x.distRoot_self]
  refine trim_gap ?_
  intro ε he
  change StateFamily.distRoot (turnBy g x) x ≤ x.distRoot x + algebraMap ℝ _ ε
  rw [StateFamily.distRoot_self]
  obtain ⟨T, ht⟩ := hx ε he
  let d : Trial (S.prod T) :=
    ⟨_, .of_forall fun i => Probe.movement ((S.prod T).rot i) g⟩
  have hpass : StateFamily.distRoot (turnBy g (mate x T.hot)) (mate x T.hot) ≤ 0 + algebraMap ℝ _ ε :=
    ht d 0 fun y hy => ((StateFamily.distRoot_eq_zero_iff ..).mpr (h _ y hy)).le
  rwa [turn_mate, turn_hot, d_mate_right] at hpass

/-- A way of producing small spin probes for arbitrary tolerance -/
def HasSpinner (P : BaseFam B) [∀ i, (B.arena i).Buffered] (g : GaussianGL) : Prop :=
  ∀ (S : Strand B), ∀ ε > (0 : ℝ), ∃ d : Trial S,
    (∀ᶠ i in B.U, ∀ x, VanishingTail x (S.hot i) →
      LengthTransfer.TangentBound (S.hot i) x (S.rot i g) (3 * d.Δ i x)) ∧
    ∀ x, P x → d.val x ≤ algebraMap ℝ _ ε

/-- Macroscopically vanishing spin -/
def SpinFree (x : S.At) (g : GaussianGL) : Prop :=
  ∀ ε > (0 : ℝ), ∃ r : ι → ℝ,
    (∀ᶠ i in B.U, LengthTransfer.TangentBound (S.hot i) (x i) (S.rot i g) (r i)) ∧
    ∃ w ≤ ε, B.root.eval r = algebraMap ℝ _ w

private lemma unpad_spin (x : S.At) {T : Strand B} (i : ι) (g : GaussianGL) (r : ℝ)
    (h : LengthTransfer.TangentBound ((S.prod T).hot i) (mate x T.hot i) ((S.prod T).rot i g) r) :
    LengthTransfer.TangentBound (S.hot i) (x i) (S.rot i g) r := by
  intro ε he
  obtain ⟨t, ht, hd⟩ := h ε he
  rw [hot_prod, mate_apply, mate_apply,
    chord_pack (S.hot i) (x i) (T.hot i) (T.hot i), chord_same] at hd
  let p := chord (S.hot i) (x i) t
  change dist (run (S.rot i g ⨷ T.rot i g) (p ⊠ T.hot i)) (p ⊠ T.hot i) ≤ _ at hd
  have heq : run (T.rot i g) (T.hot i) = T.hot i := (B.arena i).run_anchor _ _
  rw [run_par, heq, dist_pack_right] at hd
  exact ⟨t, ht, hd⟩

lemma Steady.spin_free [∀ i, (B.arena i).Buffered] (hx : Steady P x) {g : GaussianGL}
    (h : HasSpinner P g)
    (hl : ∀ᶠ i in B.U, VanishingTail (x i) (S.hot i)) :
    SpinFree x g := by
  intro ε he
  have ht : 0 < ε / 6 := by positivity
  obtain ⟨T, htpass⟩ := hx _ ht
  obtain ⟨d, hd, hok⟩ := h (S.prod T) _ ht
  let y := mate x T.hot
  refine ⟨fun i => 3 * d.Δ i (y i), ?_, ?_⟩
  · filter_upwards [hl, hd] with i hli hdi
    apply unpad_spin (T := T)
    apply hdi
    rw [hot_prod, mate_apply, mate_apply]
    exact hli.pack (.refl _)
  · have hu : d.val y ≤ algebraMap ℝ _ (ε / 6 + ε / 6) := by
      rw [map_add]
      exact htpass d _ hok
    obtain ⟨u, ⟨-, hu'⟩, eu⟩ := B.root.read_nonneg (d.val_nonneg _) hu
    exact ⟨3 * u, by linarith, by rw [Scale.eval_const_mul, eu, map_mul]⟩

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel
