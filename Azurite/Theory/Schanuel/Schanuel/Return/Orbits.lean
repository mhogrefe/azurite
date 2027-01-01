/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Return/Orbits.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Return.Rotation
public import Azurite.Theory.Schanuel.Schanuel.Growth.Morphisms
import Azurite.Theory.Schanuel.Schanuel.StateSpace.Disk
public import Azurite.Theory.Schanuel.Schanuel.Return.GaussianGL
public import Azurite.Theory.Schanuel.Schanuel.Register.Coordinates
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Grading

set_option linter.all false -- as in the upstream build

section

/-!
# Applying scripts on arenas

A brush script over additive permutations acts on label states, and descends
to macroscopic objects. The action preserves length and temperature bands,
commutes with shifts, and contracts D and distance. In particular it
transports arrows that intertwine the rotations.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Return.RotationTree
open CAT Growth Filter
open scoped Alphabet unitInterval

variable {ι Γ : Type*}

section arena
variable {A : StateSpace} {X Y : Type}
  [AddCommGroup X] [AddCommGroup Y]

def applyStateSpace (p : RotationTree ι Γ) (i : ι) (r : Γ → X ≃+ X) (x : A X) : A X :=
  p.run i (fun g => Circuit.run (r g).toEquiv) x

variable (p : RotationTree ι Γ) (i : ι) (r : Γ → X ≃+ X)

theorem dist_applyStateSpace (x y : A X) :
    dist (p.applyStateSpace i r x) (p.applyStateSpace i r y) ≤ dist x y := by
  apply dist_run_le
  intro g; exact Circuit.isometry_run _

theorem fixed_applyStateSpace (x : A X)
    (h : ∀ g, Circuit.run (r g).toEquiv x = x) :
    p.applyStateSpace i r x = x := by
  refine run_prop (P := fun y => y = x) ?_ ?_ ?_ _ _ rfl
  · rintro g y rfl; exact h g
  · rintro t y z rfl rfl; simp
  · intro u hu
    rw [show u = ContinuousMap.const _ x from ContinuousMap.ext hu, wCenter_const]

theorem applyStateSpace_anchor [Alphabet X] (t : ℝ) :
    p.applyStateSpace i r (A.anchor X t) = A.anchor X t := by
  apply fixed_applyStateSpace
  intro g; exact A.run_anchor _ _

theorem length_applyStateSpace (x : A X) :
    A.length (p.applyStateSpace i r x) = A.length x := by
  refine run_prop (P := fun y => A.length y = A.length x) ?_ ?_ ?_ _ _ rfl
  · intro g a ha; rw [StateSpace.length_run, ha]
  · intro t a b ha hb
    rw [StateSpace.length_chord, ha, hb, ← add_mul, sub_add_cancel, one_mul]
  · intro u hu
    rw [StateSpace.length_wCenter]
    simp [hu]

theorem applyStateSpace_shift (x : A X) (t : ℝ) :
    p.applyStateSpace i r (A.shift x t) = A.shift (p.applyStateSpace i r x) t := by
  symm
  refine run_rel (R := fun a b => A.shift a t = b) ?_ ?_ ?_ _ _ rfl
  · rintro g a _ rfl; exact (A.run_shift ..).symm
  · rintro s a _ c _ rfl rfl; exact (A.isometry_shift t).map_chord ..
  · intro u v hu; exact (A.wMap_shift t).map _ _ hu

variable [StateSpace.Facts]

theorem caps_applyStateSpace {l u : ℝ} {x : A X} (h : StateSpace.Caps l u x) :
    StateSpace.Caps l u (p.applyStateSpace i r x) := by
  refine run_prop (P := StateSpace.Caps l u) ?_ ?_ ?_ _ _ h
  · intro g a ha; exact ha.run _
  · intro t a b ha hb; exact ha.chord hb _
  · intro v hv; exact StateSpace.caps_wCenter _ hv

open MeasureTheory in
theorem defect_applyStateSpace (s : Γ → Y ≃+ Y)
    (f : X → Y) (h : ∀ g a, f (r g a) = s g (f a))
    (x : A X) (y : A Y) :
    StateSpace.defect f (p.applyStateSpace i r x) (p.applyStateSpace i s y) ≤ StateSpace.defect f x y := by
  refine run_rel (R := fun a b => StateSpace.defect f a b ≤ StateSpace.defect f x y) ?_ ?_ ?_ _ _ le_rfl
  · intro g a b hab
    rw [StateSpace.defect_run, StateSpace.defect_run_target]
    have : (fun x => (s g).symm (f ((r g).toEquiv x))) = f := by
      funext x
      change (s g).symm (f (r g x)) = _
      rw [h, AddEquiv.symm_apply_apply]
    rwa [this]
  · intro t a b a' b' hab hab'
    refine (StateSpace.defect_chord ..).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hab' t.2.1)).trans ?_
    rw [← add_mul, sub_add_cancel, one_mul]
  · intro u v huv
    refine (StateSpace.defect_wCenter ..).trans ?_
    calc
      _ ≤ ∫ _z : Circle, StateSpace.defect f x y ∂circleMeasure := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) (.of_forall huv)
        exact Eventually.of_forall fun _ => StateSpace.defect_nonneg ..
      _ = _ := by simp

open scoped Circuit

variable (s : Γ → Y ≃+ Y)

omit [StateSpace.Facts] in
theorem applyStateSpace_run (e : X ≃ Y) (h : ∀ g a, e (r g a) = s g (e a)) (x : A X) :
    p.applyStateSpace i s (Circuit.run e x) = Circuit.run e (p.applyStateSpace i r x) := by
  symm
  refine run_rel (R := fun (a : A X) (b : A Y) => Circuit.run e a = b) ?_ ?_ ?_ _ _ rfl
  · rintro g a _ rfl
    rw [← Circuit.run_seq, ← Circuit.run_seq]
    congr 1
    exact Equiv.ext (h g)
  · rintro t a _ c _ rfl rfl; exact Circuit.run_chord ..
  · intro u v hu; exact (Circuit.PreservesInterpolation.wMap_run _).map _ _ hu

omit [StateSpace.Facts] in
theorem applyStateSpace_pack (x : A X) (y : A Y) :
    p.applyStateSpace i (fun g => (r g).prodCongr (s g)) (x ⊠ y)
      = p.applyStateSpace i r x ⊠ p.applyStateSpace i s y := by
  refine run_rel₃ (R := fun a (b : A X) (c : A Y) => a = b ⊠ c) ?_ ?_ ?_ _ _ rfl
  · rintro g _ b c rfl
    exact Circuit.run_par _ _ _ _
  · rintro t _ b c _ b' c' rfl rfl; exact Circuit.chord_pack ..
  · intro u v w hu
    exact (Circuit.PreservesInterpolation.wMap_pack.map v w u (fun z => (hu z).symm)).symm

end arena

variable {B : ScaledFamily ι} {X Y : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable (p : RotationTree ι Γ)
  (r : ∀ i, Γ → X i ≃+ X i)
  (s : ∀ i, Γ → Y i ≃+ Y i)

def applyRaw (x : StateFamily B X) : StateFamily B X :=
  fun i => p.applyStateSpace i (r i) (x i)

theorem sq_applyRaw (x y : StateFamily B X) :
    StateFamily.sq (p.applyRaw r x) (p.applyRaw r y) ≤ StateFamily.sq x y :=
  B.eval_mono (.of_forall fun _ =>
    pow_le_pow_left₀ dist_nonneg (dist_applyStateSpace ..) 2)

theorem length_applyRaw (x : StateFamily B X) :
    StateFamily.length (p.applyRaw r x) = StateFamily.length x :=
  B.eval_congr (.of_forall fun _ => length_applyStateSpace ..)

theorem applyRaw_anchor [∀ i, Alphabet (X i)] (t : ℝ) :
    p.applyRaw r (StateFamily.anchor B X t) = StateFamily.anchor B X t :=
  funext fun _ => applyStateSpace_anchor ..

theorem applyRaw_shift (x : StateFamily B X) (t : ℝ) :
    p.applyRaw r (StateFamily.shift x t) = StateFamily.shift (p.applyRaw r x) t :=
  funext fun _ => applyStateSpace_shift ..

theorem applyRaw_pack (x : StateFamily B X) (y : StateFamily B Y) :
    p.applyRaw (fun i g => (r i g).prodCongr (s i g)) (StateFamily.pack x y)
      = StateFamily.pack (p.applyRaw r x) (p.applyRaw s y) :=
  funext fun _ => applyStateSpace_pack ..

variable [StateSpace.Facts]

theorem caps_applyRaw {x : StateFamily B X} {l u : ℝ} (hx : StateFamily.Caps l u x) :
    StateFamily.Caps l u (p.applyRaw r x) :=
  hx.mono fun _ h => caps_applyStateSpace _ _ _ h

theorem defect_applyRaw (x : StateFamily B X) (y : StateFamily B Y) (f : ∀ i, X i → Y i)
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a)) :
    StateFamily.defect f (p.applyRaw r x) (p.applyRaw s y) ≤ StateFamily.defect f x y :=
  B.eval_mono (h.mono fun _ h => defect_applyStateSpace _ _ _ _ _ h _ _)

theorem D_applyRaw (x y : StateFamily B X) :
    StateFamily.D (p.applyRaw r x) (p.applyRaw r y) ≤ StateFamily.D x y :=
  defect_applyRaw p r r y x _ (.of_forall fun _ _ _ => rfl)

theorem live_applyRaw {x : StateFamily B X} (hx : x.Admissible) :
    (p.applyRaw r x).Admissible where
  bounded := by
    obtain ⟨_, _, h⟩ := hx.bounded
    exact ⟨_, _, caps_applyRaw _ _ h⟩
  self_id := le_antisymm ((D_applyRaw _ _ x x).trans_eq hx.self_id) (StateFamily.defect_nonneg ..)
  self_neg := by
    refine le_antisymm ?_ (StateFamily.defect_nonneg ..)
    rw [← hx.self_neg]
    exact defect_applyRaw _ _ _ _ _ _ (.of_forall fun _ _ _ => (map_neg ..).symm)

theorem equivalent_applyRaw {x y : StateFamily B X} (h : x.Equivalent y) :
    (p.applyRaw r x).Equivalent (p.applyRaw r y) :=
  ⟨le_antisymm ((D_applyRaw ..).trans_eq h.le) (StateFamily.D_nonneg ..),
    le_antisymm ((D_applyRaw ..).trans_eq h.ge) (StateFamily.D_nonneg ..)⟩

variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

def applyObj (x : LimitState B X) : LimitState B X := (p.applyRaw r x.rep).obj

theorem represents_apply {x : StateFamily B X} {a : LimitState B X} (hx : x.Represents a) :
    (p.applyRaw r x).Represents (p.applyObj r a) :=
  (live_applyRaw p r a.live_rep).represents.congr (live_applyRaw p r hx.live)
    (equivalent_applyRaw _ _ (hx.equivalent a.represents))

theorem length_applyObj (x : LimitState B X) :
    (p.applyObj r x).length = x.length :=
  (represents_apply p r x.represents).length_eq.symm.trans (length_applyRaw ..)

theorem D_applyObj (x y : LimitState B X) :
    LimitState.D (p.applyObj r x) (p.applyObj r y) ≤ LimitState.D x y :=
  ((represents_apply p r x.represents).D_eq (represents_apply p r y.represents)).symm.le.trans
    (D_applyRaw p r x.rep y.rep)

theorem applyObj_mono : Monotone (p.applyObj (B := B) r) :=
  fun _ _ h => LimitState.le_def.mpr
    (le_antisymm ((D_applyObj ..).trans_eq (LimitState.le_def.mp h)) (LimitState.D_nonneg ..))

theorem applyObj_anchor (t : ℝ) :
    p.applyObj r (LimitState.anchor B X t) = LimitState.anchor B X t :=
  (represents_apply p r (StateFamily.represents_anchor ..)).unique (StateFamily.represents_anchor ..) (applyRaw_anchor ..)

theorem applyObj_band {l u : ℝ} {x : LimitState B X} (h : LimitState.Band l u x) :
    LimitState.Band l u (p.applyObj r x) :=
  ⟨h.ordered, by simpa only [applyObj_anchor] using p.applyObj_mono r h.lower,
    by simpa only [applyObj_anchor] using p.applyObj_mono r h.upper⟩

theorem applyObj_shift (x : LimitState B X) (t : ℝ) :
    p.applyObj r (x.shift t) = (p.applyObj r x).shift t :=
  (represents_apply p r (x.represents.shift t)).unique ((represents_apply p r x.represents).shift t) (applyRaw_shift ..)

theorem applyObj_pack (x : LimitState B X) (y : LimitState B Y) :
    p.applyObj (fun i g => (r i g).prodCongr (s i g)) (x.pack y)
      = (p.applyObj r x).pack (p.applyObj s y) :=
  (represents_apply _ _ (x.represents.pack y.represents)).unique
    ((represents_apply p r x.represents).pack (represents_apply p s y.represents)) (applyRaw_pack ..)

theorem defect_applyObj {f : ∀ i, X i → Y i} (hf : B.QuasiAdditive f)
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a))
    (x : LimitState B X) (y : LimitState B Y) :
    LimitState.defect f (p.applyObj r x) (p.applyObj s y) ≤ LimitState.defect f x y := by
  rw [← (represents_apply p r x.represents).defect_eq (represents_apply p s y.represents) hf]
  exact defect_applyRaw p r s x.rep y.rep f h

theorem map_applyObj {x : LimitState B X} {y : LimitState B Y} {f : ∀ i, X i → Y i}
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a))
    (hf : LimitState.Map f x y) :
    LimitState.Map f (p.applyObj r x) (p.applyObj s y) :=
  ⟨hf.quasi, le_antisymm ((defect_applyObj p r s hf.quasi h x y).trans_eq hf.vanishes)
    (LimitState.defect_nonneg ..)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Return.RotationTree
end
end

end

section

/-!
# Rotors on label registers

Exact permutation action on dyadic twins (pairs of slots), formulas,
commutation with horizontal action on slots; and rounding of Gaussian
matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix

namespace Line

variable {n : ℕ}

/-- Gaussian integer to line (integer representatives modulo). -/
def wrapG (n : ℕ) : GaussianInt →+ Line n where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' _ _ := Prod.ext (by simp) (by simp)

theorem wrapG_apply (z : GaussianInt) : wrapG n z = ((z.re : Bits n), (z.im : Bits n)) := rfl

theorem rd_toComplex (z : GaussianInt) :
    rd n (GaussianInt.toComplex z) = wrapG n z := by
  cases z; simp [rd, wrapG_apply]

theorem actG_wrapG (z w : GaussianInt) :
    actG z (wrapG n w) = wrapG n (z*w) := by
  simp [actG_apply, wrapG_apply]
  constructor <;> ring

def valueG (x : Line n) : GaussianInt := ⟨x.1.val, x.2.val⟩

theorem toComplex_valueG (x : Line n) : GaussianInt.toComplex (valueG x) = value x := by
  apply Complex.ext <;> simp [valueG, value]

@[simp] theorem wrapG_valueG (x : Line n) : wrapG n (valueG x) = x := by
  rw [← rd_toComplex, toComplex_valueG, rd_value]

end Line

theorem ComplexDigits.round_Gaussian {n : ℕ} {α β : Type} [Fintype β]
    (M : Matrix α β GaussianInt) (x : ComplexDigits n β) :
    round (M.map GaussianInt.toComplex) x = actG M x := by
  funext i
  simp only [round_apply, Matrix.map_apply, ← Line.toComplex_valueG, ← map_mul, ← map_sum]
  rw [Line.rd_toComplex, map_sum]
  simp only [← Line.actG_wrapG, Line.wrapG_valueG, actG_apply]

namespace Return

variable {n : ℕ} {α β : Type}

/-- Like `spin`, but just requiring finiteness. -/
def rotorAct (n : ℕ) (α : Type) [Finite α] :
    GaussianGL →* Equiv.Perm (ComplexDigits n (α ⊕ α)) := by
  classical
  letI := Fintype.ofFinite α
  exact spin n α

theorem rotorAct_eq [Fintype α] [DecidableEq α] :
    rotorAct n α = spin n α := by
  unfold rotorAct
  congr 1 <;> exact Subsingleton.elim _ _

variable [Finite α] [Finite β]

def rotorAdd (n : ℕ) (α : Type) [Finite α] (g : GaussianGL) :
    ComplexDigits n (α ⊕ α) ≃+ ComplexDigits n (α ⊕ α) where
  toEquiv := rotorAct n α g
  map_add' x y := by
    classical
    let := Fintype.ofFinite α
    change rotorAct n α g (x+y) = rotorAct n α g x + rotorAct n α g y
    rw [rotorAct_eq]
    simp only [spin_apply, map_add]

@[simp] theorem rotorAdd_apply (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    rotorAdd n α g x = rotorAct n α g x := rfl

theorem rotorAdd_toEquiv (g : GaussianGL) :
    (rotorAdd n α g).toEquiv = rotorAct n α g := rfl

theorem rotorAct_inl (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α g x (.inl i) =
    Line.actG (g.1 0 0) (x (.inl i)) + Line.actG (g.1 0 1) (x (.inr i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, spin_inl]

theorem rotorAct_inr (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α g x (.inr i) =
    Line.actG (g.1 1 0) (x (.inl i)) + Line.actG (g.1 1 1) (x (.inr i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, spin_inr]

theorem rotorAct_map {m : ℕ} (f : Bits n →+ Bits m) (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    (fun i => Prod.map f f (rotorAct n α g x i)) =
    rotorAct m α g (fun i => Prod.map f f (x i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, rotorAct_eq, spin_map]

theorem rotorAct_precomp (g : GaussianGL) (f : β → α) (x : ComplexDigits n (α ⊕ α)) :
    rotorAct n α g x ∘ Sum.map f f = rotorAct n β g (x ∘ Sum.map f f) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [rotorAct_eq, rotorAct_eq, spin_precomp]

namespace Twin

/-- Slot shuffle for pairing twins: reorder
`(α₀,α₁,β₀,β₁)` to `(α₀,β₀,α₁,β₁)`. -/
def shuffle (α β : Type) : (α ⊕ α) ⊕ β ⊕ β ≃ (α ⊕ β) ⊕ α ⊕ β :=
  Equiv.sumSumSumComm ..

/-- Paired twin labels. -/
def binary (n : ℕ) (α β : Type) :
    (ComplexDigits n (α ⊕ α) × ComplexDigits n (β ⊕ β)) ≃+ ComplexDigits n ((α ⊕ β) ⊕ α ⊕ β) :=
  (ComplexDigits.binary ..).symm.trans (ComplexDigits.reindex _ (shuffle ..))

omit [Finite α] [Finite β] in
theorem binary_symm_apply (x : ComplexDigits n ((α ⊕ β) ⊕ α ⊕ β)) :
    (binary n α β).symm x =
    (x ∘ Sum.map Sum.inl Sum.inl, x ∘ Sum.map Sum.inr Sum.inr) :=
  Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
    (funext fun | .inl _ => rfl | .inr _ => rfl)

theorem binary_rotor (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (y : ComplexDigits n (β ⊕ β)) :
    binary n α β (rotorAct n α g x, rotorAct n β g y) =
      rotorAct n (α ⊕ β) g (binary n α β (x,y)) := by
  apply (binary ..).symm.injective
  rw [AddEquiv.symm_apply_apply, binary_symm_apply, rotorAct_precomp, rotorAct_precomp]
  have h := (binary n α β).symm_apply_apply (x,y)
  rw [binary_symm_apply, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- Horizontal label action on both parts of a twin. -/
def both {α : Type} (σ : Equiv.Perm (ComplexDigits n α)) : Equiv.Perm (ComplexDigits n (α ⊕ α)) :=
  (ComplexDigits.binary _ _ _).toEquiv.trans ((σ.prodCongr σ).trans (ComplexDigits.binary ..).symm.toEquiv)

omit [Finite α] in
theorem binary_both (σ : Equiv.Perm (ComplexDigits n α)) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (both σ x) =
      (σ (ComplexDigits.binary n α α x).1, σ (ComplexDigits.binary n α α x).2) :=
  (ComplexDigits.binary n α α).apply_symm_apply _

omit [Finite α] in
theorem both_permG [Fintype α] [DecidableEq α]
    (M : GL α GaussianInt) (x : ComplexDigits n (α ⊕ α)) :
    both (ComplexDigits.permG n α M) x = ComplexDigits.actG (fromBlocks M.1 0 0 M.1) x := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (ComplexDigits.binary n α α).symm.surjective x
  apply (ComplexDigits.binary n α α).injective
  rw [binary_both, AddEquiv.apply_symm_apply, ComplexDigits.binary_symm_apply, ComplexDigits.actG_four,
    ComplexDigits.actG_zero, ComplexDigits.actG_zero, add_zero, zero_add]
  rfl

theorem rotor_both_permG {α : Type} [Fintype α] [DecidableEq α] (g : GaussianGL)
    (M : GL α GaussianInt) (x : ComplexDigits n (α ⊕ α)) :
    rotorAct n α g (both (ComplexDigits.permG n α M) x) =
      both (ComplexDigits.permG n α M) (rotorAct n α g x) := by
  rw [rotorAct_eq, both_permG, both_permG, spin_apply, spin_apply,
    ← ComplexDigits.actG_mul, ← ComplexDigits.actG_mul, mat_interchange]

theorem rotor_both (g h : GaussianGL) (x : ComplexDigits n ((α ⊕ α) ⊕ α ⊕ α)) :
    rotorAct n (α ⊕ α) g (both (rotorAct n α h) x) =
      both (rotorAct n α h) (rotorAct n (α ⊕ α) g x) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq (α := α)]
  exact rotor_both_permG g (Twin.gl α h) x

end Twin

/-- The Gaussian unit i. -/
def imag : GaussianIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by decide
  inv_val := by decide

def phase (u v : GaussianIntˣ) : GaussianGL where
  val := diagonal ![(u:GaussianInt), (v:GaussianInt)]
  inv := diagonal ![(↑u⁻¹:GaussianInt), (↑v⁻¹:GaussianInt)]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp

end Return

namespace ComplexDigits
variable {n : ℕ} {α : Type}

def slotG (n : ℕ) (α : Type) : GaussianInt →+ (ComplexDigits n α →+ ComplexDigits n α) where
  toFun z :=
    { toFun := fun x i => Line.actG z (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  map_zero' := AddMonoidHom.ext fun _ => funext fun _ => Line.actG_zero _
  map_add' := fun _ _ => AddMonoidHom.ext fun _ => funext fun _ => Line.actG_add ..

theorem actG_scalar_eq [Fintype α] [DecidableEq α] (z : GaussianInt) :
    actG (scalar α z) = slotG n α z :=
  AddMonoidHom.ext fun _ => funext fun _ => actG_scalar ..

theorem slotG_mul (z w : GaussianInt) (x : ComplexDigits n α) :
    slotG n α (z*w) x = slotG n α z (slotG n α w x) :=
  funext fun _ => Line.actG_mul ..

@[simp] theorem slotG_one (x : ComplexDigits n α) : slotG n α 1 x = x :=
  funext fun _ => Line.actG_one _

def slotPhase (n : ℕ) (α : Type) (u : GaussianIntˣ) : ComplexDigits n α ≃+ ComplexDigits n α where
  toFun := slotG n α u
  invFun := slotG n α ↑u⁻¹
  map_add' := map_add _
  left_inv x := by rw [← slotG_mul]; simp
  right_inv x := by rw [← slotG_mul]; simp

theorem slotPhase_apply (u : GaussianIntˣ) (x : ComplexDigits n α) :
    slotPhase n α u x = slotG n α u x := rfl

@[simp] theorem slotPhase_one (x : ComplexDigits n α) : slotPhase n α 1 x = x := slotG_one x

theorem slotPhase_neg_one (x : ComplexDigits n α) : slotPhase n α (-1) x = -x := by
  simp [slotPhase_apply]

end ComplexDigits

namespace Return
variable {n : ℕ} {α : Type} [Finite α]

theorem rotorAct_phase_inl (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α (phase u v) x (.inl i) = Line.actG u (x (.inl i)) := by
  simp [rotorAct_inl, phase]

theorem rotorAct_phase_inr (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α (phase u v) x (.inr i) = Line.actG v (x (.inr i)) := by
  simp [rotorAct_inr, phase]

theorem binary_phase (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (rotorAct n α (phase u v) x)
    = Prod.map (ComplexDigits.slotPhase _ _ u) (ComplexDigits.slotPhase _ _ v) (ComplexDigits.binary n α α x) :=
  Prod.ext (funext (rotorAct_phase_inl u v x)) (funext (rotorAct_phase_inr u v x))

theorem rotorAct_binary (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (rotorAct n α g x) =
      let y := ComplexDigits.binary n α α x
      (ComplexDigits.slotG _ _ (g.1 0 0) y.1 + ComplexDigits.slotG _ _ (g.1 0 1) y.2,
       ComplexDigits.slotG _ _ (g.1 1 0) y.1 + ComplexDigits.slotG _ _ (g.1 1 1) y.2) :=
  Prod.ext (funext (rotorAct_inl g x)) (funext (rotorAct_inr g x))

end Return
end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# Joint fixed points of rotations

A rotation acts simultaneously on two copies of the register. We define
metric fixed points for a family of such actions at a given bit width.
Eligibility requires the seed and its high-bit restriction to be fixed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β : Type}

/-- Constant permutation script. -/
def RotationTree.const (g : GaussianGL) : RotationTree ι GaussianGL :=
  .brush fun _ => .const g

/-- Script class including two particular constant scripts ensuring phase
invariance and splitting. -/
structure Charged (s : RotationTree ι GaussianGL → Prop) : Prop where
  imag_ok : s (.const (phase imag imag))
  reflect_ok : s (.const (phase (-1) 1))

variable {B : ScaledFamily ι} {n : ι → ℕ} [Finite α]

def paintRaw (p : RotationTree ι GaussianGL)
    (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α)) :=
  p.applyRaw (fun i => rotorAdd (n i) α) x

theorem paintRaw_apply (p : RotationTree ι GaussianGL)
    (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) (i : ι) :
    paintRaw p x i = p.run i (fun g => Circuit.run (rotorAct (n i) α g)) (x i) := rfl

variable [StateSpace.Facts]

/-- Macroscopic script action. -/
def paint (p : RotationTree ι GaussianGL) (x : Register B n (α ⊕ α)) : Register B n (α ⊕ α) :=
  p.applyObj (fun i => rotorAdd (n i) α) x

/-- Metric fixedness (not a priori order fixedness!). -/
def MetricFixed (s : RotationTree ι GaussianGL → Prop) (x : Register B n (α ⊕ α)) : Prop :=
  ∀ p, s p → (paint p x).sq x = 0

/-- Growth bound on the permutations occurring at script leaves. -/
def BoundedGaussianGL (M : DigitScale ι) (g : ι → GaussianGL) : Prop :=
  M.Wide (matrixGerm M.U (fun i => (g i).1.map GaussianInt.toComplex)) ∧
  M.Wide (matrixGerm M.U (fun i => (g i)⁻¹.val.map GaussianInt.toComplex))

/-- Script eligible if rotations satisfy growth bounds and seed dimer is
metrically fixed both at full width and on high bits. -/
structure Eligible (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) (p : RotationTree ι GaussianGL) : Prop where
  wide : p.Limited (BoundedGaussianGL M)
  full : (paint p seed).sq seed = 0
  high : (paint p (Register.highBits m seed)).sq (Register.highBits m seed) = 0

theorem fast_seed (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) : MetricFixed (Eligible M m seed) seed :=
  fun _ h => h.full

theorem fast_seed_high (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) :
    MetricFixed (Eligible M m seed) (Register.highBits m seed) :=
  fun _ h => h.high

/-- Invariance under i, as a macroscopic arrow. -/
def ImaginaryInvariant (x : Register B n α) : Prop :=
  LimitState.Map (fun i => ComplexDigits.slotG (n i) α imag) x x

theorem paint_represents (p : RotationTree ι GaussianGL)
    {a : Register B n (α ⊕ α)} {x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))} (h : x.Represents a) :
    (paintRaw p x).Represents (paint p a) :=
  p.represents_apply _ h

variable (p : RotationTree ι GaussianGL)

theorem length_paint (x : Register B n (α ⊕ α)) : (paint p x).length = x.length :=
  p.length_applyObj ..

theorem D_paint (x y : Register B n (α ⊕ α)) : (paint p x).D (paint p y) ≤ x.D y :=
  p.D_applyObj ..

theorem paint_mono : Monotone (paint (α := α) (B := B) (n := n) p) :=
  p.applyObj_mono _

theorem paint_anchor (t : ℝ) :
    paint p (LimitState.anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) t) = LimitState.anchor B _ t :=
  p.applyObj_anchor ..

theorem paint_band {l u : ℝ} {x : Register B n (α ⊕ α)} (h : LimitState.Band l u x) :
    LimitState.Band l u (paint p x) :=
  p.applyObj_band _ h

theorem paint_shift (x : Register B n (α ⊕ α)) (t : ℝ) :
    paint p (x.shift t) = (paint p x).shift t :=
  p.applyObj_shift ..

variable [Finite β]

theorem paint_map {m : ι → ℕ} {x : Register B n (α ⊕ α)} {y : Register B m (β ⊕ β)}
    {f : ∀ i, ComplexDigits (n i) (α ⊕ α) → ComplexDigits (m i) (β ⊕ β)}
    (h : ∀ᶠ i in B.U, ∀ g a, f i (rotorAct _ _ g a) = rotorAct _ _ g (f i a))
    (hf : LimitState.Map f x y) :
    LimitState.Map f (paint p x) (paint p y) :=
  p.map_applyObj _ _ h hf

theorem paint_highBits {m : ι → ℕ} (h : m ≤ n) (x : Register B n (α ⊕ α)) :
    Register.highBits m (paint p x) ≤ paint p (Register.highBits m x) :=
  (Register.highBits_le h).mpr <|
    paint_map p (.of_forall fun i g _ => rotorAct_map (Bits.high (h i)) g _) (Register.map_high h x)

theorem RotationTree.applyObj_relabel {Γ : Type} {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    (p : RotationTree ι Γ) (r : ∀ i, Γ → X i ≃+ X i) (s : ∀ i, Γ → Y i ≃+ Y i)
    (e : ∀ i, X i ≃+ Y i) (h : ∀ i g a, e i (r i g a) = s i g (e i a))
    (x : LimitState B X) :
    p.applyObj s (LimitState.relabel (fun i => (e i).toEquiv) x) =
      LimitState.relabel (fun i => (e i).toEquiv) (p.applyObj r x) :=
  (p.represents_apply s (x.represents.run e)).unique ((p.represents_apply r x.represents).run e)
    (funext fun i => p.applyStateSpace_run i _ _ (e i).toEquiv (h i) _)

/-- Pairing twin states horizontally (i.e. pairing then reshuffling).
For products this will equal the pair of pairs. -/
def braid (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    Register B n ((α ⊕ β) ⊕ α ⊕ β) :=
  Register.reindex (Twin.shuffle ..) (Register.pair x y)

theorem braid_rel (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    braid x y =
      LimitState.relabel (fun _ => (Twin.binary ..).toEquiv) (x.pack y) :=
  (LimitState.relabel_trans (.addEquiv _) (.addEquiv _) _).symm

theorem paint_braid (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    paint p (braid x y) = braid (paint p x) (paint p y) := by
  rw [braid_rel, braid_rel]
  unfold paint
  rw [← RotationTree.applyObj_pack]
  exact p.applyObj_relabel _ _ _ (fun _ g a => Twin.binary_rotor g a.1 a.2) _

omit [StateSpace.Facts] in
theorem paintRaw_const (g : GaussianGL) (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) :
    paintRaw (.const g) x = StateFamily.run (fun i => rotorAct (n i) α g) x := by
  funext i
  rw [paintRaw_apply, RotationTree.const, RotationTree.run, BoundaryRotation.const_run]
  rfl

theorem paint_const (g : GaussianGL) (x : Register B n (α ⊕ α)) :
    paint (.const g) x =
      LimitState.relabel (fun i => rotorAct (n i) α g) x :=
  (paint_represents (.const g) x.represents).unique (x.represents.run (fun i => rotorAdd (n i) α g))
    (paintRaw_const ..)

/-- Phase rotation (Gaussian unit) of one tray. -/
def dye (u : GaussianIntˣ) (x : Register B n α) : Register B n α :=
  LimitState.relabel (fun _ => (ComplexDigits.slotPhase _ _ u).toEquiv) x

theorem dye_eq (u : GaussianIntˣ) (x : Register B n α) :
    dye u x = x ↔ LimitState.Map (fun i => ComplexDigits.slotG (n i) α u) x x :=
  ⟨fun h => (LimitState.le_relabel (.addEquiv _)).mp h.ge,
    fun h => LimitState.relabel_eq_of_length (.addEquiv _) h le_rfl⟩

theorem dye_imag (x : Register B n α) : dye imag x = x ↔ ImaginaryInvariant x := dye_eq ..

theorem dye_one (x : Register B n α) : dye 1 x = x := by
  exact (dye_eq ..).mpr ((LimitState.map_id_iff.mpr le_rfl).congr_eventually
    (.of_forall fun _ _ => (ComplexDigits.slotG_one _).symm))

theorem dye_neg_one (x : Register B n α) : dye (-1) x = x := by
  exact (dye_eq ..).mpr ((LimitState.map_neg_self x).congr_eventually
    (.of_forall fun _ _ => (ComplexDigits.slotPhase_neg_one _).symm))

theorem paint_phase (u v : GaussianIntˣ) (x y : Register B n α) :
    paint (.const (phase u v)) (Register.pair x y) = Register.pair (dye u x) (dye v y) := by
  rw [paint_const]
  simp_rw [← rotorAdd_toEquiv]
  unfold Register.pair dye
  rw [← LimitState.relabel_prod (.addEquiv _) (.addEquiv _),
    ← LimitState.relabel_trans (.addEquiv _) (.addEquiv (fun _ => rotorAdd _ _ _)),
    ← LimitState.relabel_trans (.prod (.addEquiv _) (.addEquiv _)) (.addEquiv _)]
  congr 1
  funext i
  ext z : 1
  exact (ComplexDigits.binary ..).eq_symm_apply.mpr (by
    change ComplexDigits.binary _ _ _ (rotorAct _ _ (phase u v) ((ComplexDigits.binary ..).symm z)) = _
    rw [binary_phase, AddEquiv.apply_symm_apply]
    rfl)

open Matrix in
theorem arrow_scalarG [DecidableEq α] (g : GaussianInt) (x y : Register B n α) :
    Register.Arrow (constGerm B.U (GaussianInt.toComplex g) • (1 : Matrix α α (UltraGerm B.U ℂ))) x y ↔
      LimitState.Map (fun i => ComplexDigits.slotG (n i) α g) y x := by
  let := Fintype.ofFinite α
  let z := (scalar α g).map GaussianInt.toComplex
  have e : matrixGerm B.U (fun _ => zᵀ) =
      constGerm B.U (GaussianInt.toComplex g) • (1 : Matrix α α (UltraGerm B.U ℂ)) := by
    rw [matrixGerm_const]
    ext i j
    by_cases h : i = j
    · subst j; simp [z, scalar_apply]
    · simp [z, scalar_apply, h]
  rw [← e, Register.arrow_flicker]
  congr! 3
  funext a
  simp only [transpose_transpose, z, ComplexDigits.round_Gaussian, ComplexDigits.actG_scalar_eq]

theorem imaginaryInvariant_iff [DecidableEq α] (x : Register B n α) :
    ImaginaryInvariant x ↔ Register.Arrow (constGerm B.U Complex.I • (1 : Matrix α α (UltraGerm B.U ℂ))) x x := by
  have e : GaussianInt.toComplex imag = Complex.I := by apply Complex.ext <;> simp [imag]
  rw [← e, arrow_scalarG]
  rfl

variable {M : DigitScale ι} {m : ι → ℕ}

theorem imaginaryInvariant_maxwell {x : Register M.toScaledFamily n α} (h : Register.Maxwell M x) :
    ImaginaryInvariant x := by
  classical
  exact (imaginaryInvariant_iff _).mpr (h _ (M.K.log.sub_const _))

theorem highBits_fixed (h : m ≤ n) {x : Register B n (α ⊕ α)} (hx : paint p x = x) :
    paint p (Register.highBits m x) = Register.highBits m x := by
  have hh := paint_highBits p h x
  rw [hx] at hh
  exact (LimitState.eq_of_length_le hh (length_paint ..).le).symm

omit [StateSpace.Facts] in
theorem BoundedGaussianGL.const (M : DigitScale ι) (g : GaussianGL) : BoundedGaussianGL M (fun _ => g) :=
  ⟨LogScale.All.constGerm _, LogScale.All.constGerm _⟩

theorem eligible_fixed {seed : FullRegister M (Unit ⊕ Unit)} (h : m ≤ M.width)
    (hw : p.Limited (BoundedGaussianGL M)) (he : paint p seed = seed) :
    Eligible M m seed p where
  wide := hw
  full := by rw [he, ← LimitState.sq_rep]; simp [StateFamily.sq]
  high := by rw [highBits_fixed _ h he, ← LimitState.sq_rep]; simp [StateFamily.sq]

theorem charged_eligible (h : m ≤ M.width) {x y : FullRegister M Unit}
    (hx : ImaginaryInvariant x) (hy : ImaginaryInvariant y) :
    Charged (Eligible M m (Register.pair x y)) := by
  constructor
  · exact eligible_fixed _ h (RotationTree.limited_brush.mpr fun _ => BoundedGaussianGL.const ..)
      (by rw [paint_phase, (dye_imag _).mpr hx, (dye_imag _).mpr hy])
  · exact eligible_fixed _ h (RotationTree.limited_brush.mpr fun _ => BoundedGaussianGL.const ..)
      (by rw [paint_phase, dye_neg_one, dye_one])

end OAI.NumberTheory.Transcendence.Schanuel.Return
