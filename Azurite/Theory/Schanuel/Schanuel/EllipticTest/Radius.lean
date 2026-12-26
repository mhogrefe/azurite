/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticTest/Radius.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Return.Orbits
public import Azurite.Theory.Schanuel.Schanuel.Growth.Recurrence
import Azurite.Theory.Schanuel.Schanuel.Growth.SquaredDistance
public import Azurite.Theory.Schanuel.Schanuel.EllipticTest.Detection
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.CayleyBasis
import Azurite.Theory.Schanuel.Schanuel.Growth.RootDistance
import Azurite.Theory.Schanuel.Schanuel.Register.ProductLaws
import Azurite.Theory.Schanuel.Schanuel.LengthTransfer.Radial
import Azurite.Theory.Schanuel.Schanuel.Circuit.Truncation

set_option linter.all false -- as in the upstream build

section

/-!
# Calibration on twins

Transporting steadiness to macroscopic twins (`TwinTest`). Assuming a base family of
privileged states across all strands as in `Pass`. The final EllipticTest predicate specializes
both to independent halves and to a designated base family.

We show in particular that `TwinTest` is preserved by a simultaneous paint action
on the two halves, because the corresponding gates commute with the vertical gates
(the two rotors operate on different indices). It is also preserved and reflected
by pairing independent twins slotwise (the `braid` operation) in a finite-distance
component.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth LimitState Register Return Strand
open scoped Alphabet unitInterval

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ} {α β : Type} [Finite α] [Finite β]

variable (B n α) in
abbrev loom : Strand B where
  X i := ComplexDigits (n i) (α ⊕ α)
  alphabet _ := inferInstance
  rot i := rotorAct (n i) α

variable [StateSpace.Facts]

local notation "Lα" => loom B n α
local notation "Lβ" => loom B n β

def TwinTest (P : BaseFam B) (x : Register B n (α ⊕ α)) : Prop :=
  Steady (S := Lα) P x.rep

variable {P : BaseFam B} {x x' : Register B n (α ⊕ α)} {y : Register B n (β ⊕ β)}

namespace TwinTest

lemma steady (hx : TwinTest P x) : Steady (S := Lα) P x.rep := hx

lemma via {a : (loom B n α).At} (ha : a.Represents x) :
    TwinTest P x ↔ Steady P a :=
  ⟨fun hx => hx.steady.congr (by rw [x.represents.sq_eq ha, sq_self]),
   fun h => h.congr (by rw [ha.sq_eq x.represents, sq_self])⟩

lemma geo (hx : TwinTest P x) (hx' : TwinTest P x') (h : Grounded P) (t : I) :
    TwinTest P (LimitState.geo x x' t) :=
  (via (x.represents.geo x'.represents t)).mpr (hx.steady.chord hx'.steady h t)

lemma lim {u : ℕ → Register B n (α ⊕ α)} (hu : ∀ k, TwinTest P (u k)) (h : SqLim u x) :
    TwinTest P x := by
  refine Steady.of_approx_sq fun r hr => ?_
  obtain ⟨k, hk⟩ := (h r hr).exists
  exact ⟨_, (hu k).steady, hk⟩

omit [StateSpace.Facts] in
private abbrev zipper (B : ScaledFamily ι) (n : ι → ℕ) (α β : Type) [Finite α] [Finite β] :
    Zip ((loom B n α).prod (loom B n β)) (loom B n (α ⊕ β)) where
  perm i := (Twin.binary (n i) α β).toEquiv
  rotates _ g a := Twin.binary_rotor g a.1 a.2

private lemma via_braid (h : Grounded P) :
    TwinTest P (Return.braid x y) ↔
      Steady P (mate (S := Lα) (T := Lβ) x.rep y.rep) := by
  let z := zipper B n α β
  let a := mate (S := Lα) (T := Lβ) x.rep y.rep
  have ha : (z.send a).Represents (Return.braid x y) := by
    rw [braid_rel]
    exact (x.represents.pack y.represents).run (fun _ => Twin.binary ..)
  rw [via ha]
  have e : Alike a (z.send a) := ⟨z, rfl⟩
  exact ⟨fun hh => hh.alike h e.symm, fun hh => hh.alike h e⟩

lemma braid (hx : TwinTest P x) (hy : TwinTest P y) (h : Grounded P) :
    TwinTest P (Return.braid x y) :=
  (via_braid h).mpr (hx.steady.prod hy.steady h)

lemma fst (hb : TwinTest P (Return.braid x y)) (h : Grounded P)
    {c : ℝ} (hd : y.sq (anchor _ _ 1) ≤ algebraMap ℝ _ c) :
    TwinTest P x :=
  ((via_braid h).mp hb).fst h ((y.represents.sq_eq (StateFamily.represents_anchor ..)).trans_le hd)

lemma snd (hb : TwinTest P (Return.braid x y)) (h : Grounded P)
    {c : ℝ} (hd : x.sq (anchor _ _ 1) ≤ algebraMap ℝ _ c) :
    TwinTest P y :=
  ((via_braid h).mp hb).snd h ((x.represents.sq_eq (StateFamily.represents_anchor ..)).trans_le hd)

/-! ## Horizontal painting -/

private abbrev gate (m : ℕ) (α : Type) [Finite α] (g : GaussianGL) :
    ComplexDigits m ((α ⊕ α) ⊕ α ⊕ α) ≃+ ComplexDigits m ((α ⊕ α) ⊕ α ⊕ α) :=
  (ComplexDigits.binary ..).trans
    (((rotorAdd _ _ g).prodCongr (rotorAdd _ _ g)).trans (ComplexDigits.binary ..).symm)

private abbrev double (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] :
    Tow (loom B n (α ⊕ α)) GaussianGL where
  gate i g := (gate (n i) α g).toEquiv
  comm _ g h := Equiv.ext fun u => (Twin.rotor_both h g u).symm

lemma paint (hx : TwinTest P (pair x x')) (p : RotationTree ι GaussianGL) :
    TwinTest P (pair (Return.paint p x) (Return.paint p x')) := by
  suffices TwinTest P (p.applyObj (fun i => gate (n i) α) (pair x x')) by
    unfold pair Return.paint
    rw [← RotationTree.applyObj_pack,
      ← p.applyObj_relabel _ (fun i => gate (n i) α) (fun _ => (ComplexDigits.binary ..).symm)]
    · exact this
    · intro i g a
      simp only [gate, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact (via (p.represents_apply _ (pair x x').represents)).mpr
    (hx.steady.tow (double ..) p)

end TwinTest
end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
end
end

end

/-!
# Radial lengths of calibrated pairs

Translation by 2 has a Cayley matrix with off-diagonal entries `i` and `-i`.
Invariance under `i` gives the hypotheses of the radial comparison estimate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth LimitState Register Return EllipticReturn Circuit Filter CAT
open scoped Alphabet Topology

section gate

variable {m : ℕ} {α : Type} [Finite α]

/-- Cayley translation gate on a pair. -/
private def swing (m : ℕ) (α : Type) [Finite α] :
    ComplexDigits m α × ComplexDigits m α ≃+ ComplexDigits m α × ComplexDigits m α :=
  (ComplexDigits.binary ..).symm.trans
    ((rotorAdd _ _ (cayley M)).trans (ComplexDigits.binary ..))

private abbrev ji (x : ComplexDigits m α) := ComplexDigits.slotG _ _ gI x

private lemma swing_apply (x y : ComplexDigits m α) :
    swing m α (x, y) = (x - ji x + ji y, -ji x + (y + ji y)) := by
  rw [swing, AddEquiv.trans_apply, AddEquiv.trans_apply, rotorAdd_apply, rotorAct_binary,
    AddEquiv.apply_symm_apply, cayley_M]
  simp [ji]

omit [Finite α] in
private lemma ji_twice (x : ComplexDigits m α) : ji (ji x) = -x := by
  simp [ji, ← ComplexDigits.slotG_mul, show gI * gI = -1 by decide]

private lemma swing_left (x : ComplexDigits m α) :
    swing m α (ji x, 0) + (-x + -ji x, 0) = (0, x) := by
  have h : ji (0 : ComplexDigits m α) = 0 := map_zero _
  rw [swing_apply, ji_twice, h]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

private lemma swing_right (x : ComplexDigits m α) :
    swing m α (0, -ji x) + (0, -x + ji x) = (x, 0) := by
  have h : ji (0 : ComplexDigits m α) = 0 := map_zero _
  have hm : ji (-ji x) = -ji (ji x) := map_neg _ _
  rw [swing_apply, hm, ji_twice, h]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

private lemma spin_swing {A : StateSpace} (x y : A (ComplexDigits m α)) {r : ℝ}
    (h : LengthTransfer.TangentBound (A.anchor _ 1)
      (run (ComplexDigits.binary ..).symm.toEquiv (x ⊠ y)) (rotorAct _ _ (cayley M)) r) :
    LengthTransfer.TangentBound (A.anchor _ 1) (x ⊠ y) (swing m α).toEquiv r := by
  let e : ComplexDigits m (α ⊕ α) ⇝ ComplexDigits m α × ComplexDigits m α := (ComplexDigits.binary ..).toEquiv
  have he : e ⨟ (swing m α).toEquiv = rotorAct _ _ (cayley M) ⨟ e := by
    apply Equiv.ext
    intro z
    change swing m α (ComplexDigits.binary _ _ _ z) = _
    rw [swing, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rfl
  rw [← run_inv' e (x ⊠ y), ← A.run_anchor e 1]
  exact h.run e he

end gate

private lemma liquid {A : StateSpace} [A.Buffered] {X : Type} [Alphabet X] [AddCommGroup X]
    {x : A X} {l u : ℝ} (hx : StateSpace.Caps l u x) :
    VanishingTail x (A.anchor _ 1) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s, s * tailNorm x (A.anchor _ 1) s ≤ C := ⟨_, hx.tailNorm_anchor 1⟩
  refine liquid_of_exists fun ε he => ?_
  obtain ⟨s, hs⟩ := exists_gt (max 0 (C / ε))
  exact ⟨s, le_of_mul_le_mul_left ((hC s).trans
    ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hs)).le) ((le_max_left _ _).trans_lt hs)⟩

variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts]
variable {n : ι → ℕ} {α : Type} [Finite α]

private lemma radial (x : Register B n α)
    (h : ∃ c : ℝ, sq (anchor _ _ 1) x ≤ algebraMap ℝ _ c) :
    ∃ u : ℝ, sq (anchor _ _ 1) x = algebraMap ℝ _ (u^2) ∧
      Tendsto (fun i => √(B.weight i) * dist ((B.arena i).anchor _ 1) (x.rep i)) B.U (𝓝 u) := by
  have he := distRoot_real_of_sq h.choose_spec
  rw [← (StateFamily.represents_anchor ..).distRoot_eq x.represents] at he
  refine ⟨_, ?_, B.root.eval_tendsto_iff.mp he.symm⟩
  rw [← (StateFamily.represents_anchor ..).sq_eq x.represents]
  exact B.eval_sq_eq_of_root he.symm

variable [∀ i, (B.arena i).Buffered] {P : BaseFam B} {x y : Register B n α}

lemma TwinTest.gauge (h : TwinTest P (pair x y)) (hp : HasSpinner P (cayley M))
    (hx : ImaginaryInvariant x) (hy : ImaginaryInvariant y)
    (dx : ∃ c : ℝ, sq (anchor _ _ 1) x ≤ algebraMap ℝ _ c)
    (dy : ∃ c : ℝ, sq (anchor _ _ 1) y ≤ algebraMap ℝ _ c) :
    sq (anchor _ _ 1) x = sq (anchor _ _ 1) y := by
  let z : (loom B n α).At :=
    (x.rep.pack y.rep).run (fun _ => (ComplexDigits.binary ..).symm.toEquiv)
  have hz : z.Represents (pair x y) := represents_pair x.represents y.represents
  obtain ⟨_, _, hc⟩ := hz.live.bounded
  have hs := ((via hz).mp h).spin_free hp (hc.mono fun _ => liquid)

  obtain ⟨u, eu, hu⟩ := radial x dx
  obtain ⟨v, ev, hv⟩ := radial y dy
  suffices |u - v| ≤ 0 by
    rw [eu, ev, sub_eq_zero.mp (abs_nonpos_iff.mp this)]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨r, hr, w, hw, heq⟩ := hs (ε / 6) (by positivity)
  have mx : Map (fun _ => ji) x x := hx
  have my : Map (fun _ => ji) y y := hy
  calc
    |u - v| ≤ 6 * w := LengthTransfer.radial_bound x.represents y.represents
      (hr.mono fun i => spin_swing (x.rep i) (y.rep i))
      (fun _ => swing_left) (fun _ => swing_right) mx ((map_neg_self x).add mx.neg)
      my.neg ((map_neg_self y).add my) hu hv (B.root.eval_tendsto_iff.mp heq)
    _ ≤ 0 + ε := by linarith

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
