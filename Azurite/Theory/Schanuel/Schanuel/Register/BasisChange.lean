/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Register/BasisChange.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Register.PushPull
public import Azurite.Theory.Schanuel.Schanuel.Register.Radius
import Azurite.Theory.Schanuel.Schanuel.Growth.Contractions

set_option linter.all false -- as in the upstream build

/-!
# Change of basis for registers

For matrix g and inverse h, both small, pushing by g acts by lattice
isometry on the 0-1 band. (Even without an upper cap, if desired.)
This step does not require padding or full plate width.

For padded x and wide GL g (inverse h), we characterize transport y = turn g x
by mutual arrows: g from x to y, h from y to x. This gives an isometric
action respecting length differences.

One-way operations (non-GL) still use push and pull. Turn is push truncating
from below by a step; in general for non-GL it need not be padded.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

/-! ## Small GL -/

namespace Register

/-! ### General push and pull -/

section
variable [Finite α] [Finite β]
variable (g : Matrix β α (UltraGerm M.U ℂ))

lemma push_anchor_zero (n : ι → ℕ) :
    push (B := M.toScaledFamily) (n := n) g (anchor _ _ 0) = anchor _ _ 0 :=
  le_antisymm ((arrow_anchor ..).push_le le_rfl) (push_lower ..)

lemma length_push_le {x : Register M.toScaledFamily n α} (hx : anchor _ _ 0 ≤ x) :
    (push g x).length ≤ x.length := by
  have := D_push g x (anchor _ _ 0)
  rw [push_anchor_zero, D_of_le hx, D_of_le (push_lower ..), length_anchor, length_anchor] at this
  simpa using this

end

/-! ### Small GL -/

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.SmallGL g h)
include e
variable {x x' : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}

lemma push_push (hx : anchor _ _ 0 ≤ x) : push h (push g x) = x := by
  rw [← push_mul e.bwd e.fwd, e.left, push_one hx]

lemma arrow_push_inv (hx : anchor _ _ 0 ≤ x) : Arrow h (push g x) x := by
  simpa only [push_push e hx] using arrow_push h (push g x)

lemma le_push (hx : anchor _ _ 0 ≤ x) :
    y ≤ push g x ↔ Arrow h y x :=
  ⟨fun h => (arrow_push_inv e hx).weaken h le_rfl,
    fun a => by simpa only [e.right, arrow_one] using (arrow_push ..).mul a e.fwd e.bwd⟩

lemma push_eq_iff (hx : anchor _ _ 0 ≤ x) (hy : anchor _ _ 0 ≤ y) :
    push g x = y ↔ Arrow g x y ∧ Arrow h y x :=
  le_antisymm_iff.trans (and_congr (push_le hy) (le_push e hx))

lemma push_eq_pull (hx : Band 0 1 x) : push g x = pull h x :=
  le_antisymm
    ((arrow_push_inv e hx.lower).le_pull (band_push g hx).upper)
    ((le_push e hx.lower).mpr (arrow_pull ..))

lemma length_push (hx : anchor _ _ 0 ≤ x) : (push g x).length = x.length :=
  le_antisymm (length_push_le g hx) (by
    simpa only [push_push e hx] using length_push_le h (push_lower g x))

lemma push_step (n s : ι → ℕ) :
    push g (step M.toScaledFamily n α s) = step M.toScaledFamily n β s :=
  (push_eq_iff e (band_step ..).lower (band_step ..).lower).mpr
    ⟨arrow_step_self M n s e.fwd, arrow_step_self M n s e.bwd⟩

lemma arrow_to_push [Finite γ] {z : Register M.toScaledFamily n γ} {p : Matrix β γ (UltraGerm M.U ℂ)}
    (hx : anchor _ _ 0 ≤ x) (hp : M.Small p) :
    Arrow p z (push g x) ↔ Arrow (h * p) z x :=
  ⟨fun a => (arrow_push_inv e hx).mul a e.bwd hp,
    fun a => by simpa only [← Matrix.mul_assoc, e.right, Matrix.one_mul]
      using (arrow_push ..).mul a e.fwd (e.bwd.mul hp)⟩

end Register

namespace FullRegister

open Register

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}

variable {x : FullRegister M α}

lemma Boxed.push {d} (hx : Boxed d x) (e : M.SmallGL g h) :
    Boxed d (push g x) :=
  ⟨(push_step e _ _).symm.le.trans (push_mono g hx.1),
    (push_mono g hx.2).trans (push_step e _ _).le⟩

lemma Padded.push (hx : Padded x) (e : M.SmallGL g h) :
    Padded (push g x) :=
  let ⟨d,hd,h⟩ := hx
  ⟨d,hd,h.push e⟩

lemma turn_eq_push (e : M.SmallGL g h) (hx : Padded x) :
    turn g x = push g x :=
  sup_eq_left.mpr (hx.push e).half.1

end FullRegister
/-! ## Wide GL -/

namespace FullRegister

open Register Growth.LimitState

section

variable [Finite α] [Finite β]
variable {g : Matrix β α (UltraGerm M.U ℂ)}
variable {x x' : FullRegister M α} {y : FullRegister M β}

omit [DigitScale.Facts] in
lemma step_le_turn (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) :
    step M.toScaledFamily M.width β (M.N + M.half) ≤ turn g x := le_sup_right

lemma arrow_turn (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) :
    Arrow g x (turn g x) :=
  (arrow_push ..).weaken le_rfl le_sup_left

lemma turn_le (hy : Padded y) : turn g x ≤ y ↔ Arrow g x y := by
  rw [turn, sup_le_iff, and_iff_left hy.half.1, push_le hy.band.lower]

variable (g)

variable {g}
variable {d c : ι → ℕ}

lemma boxed_add (M : DigitScale ι) (α : Type) [Finite α] (d) :
    Boxed (M := M) d (step M.toScaledFamily M.width α (M.N + d)) :=
  boxed_step (.of_forall fun _ => (Nat.sub_le ..).trans (Nat.le_add_right ..))
    (.of_forall fun _ => le_rfl)

lemma boxed_sub (M : DigitScale ι) (α : Type) [Finite α] (d) :
    Boxed (M := M) d (step M.toScaledFamily M.width α (M.N - d)) :=
  boxed_step (.of_forall fun _ => le_rfl)
    (.of_forall fun _ => (Nat.sub_le ..).trans (Nat.le_add_right ..))

lemma padded_add (α : Type) [Finite α] (hd : M.Fringe d) :
    Padded (M := M) (step M.toScaledFamily M.width α (M.N + d)) :=
  ⟨d,hd,boxed_add ..⟩

lemma padded_sub (α : Type) [Finite α] (hd : M.Fringe d) :
    Padded (M := M) (step M.toScaledFamily M.width α (M.N - d)) :=
  ⟨d,hd,boxed_sub ..⟩

lemma step_arrow_in (hy : Boxed d y) (hg : M.Reach c g) :
    Arrow g (step M.toScaledFamily M.width α (M.N + (d+c))) y :=
  Arrow.weaken (hg.arrow_step _ (.of_forall fun _ => (Nat.add_assoc ..).le)) le_rfl hy.1

lemma step_arrow_out (hx : Boxed d x) (hg : M.Reach c g) (hdc : M.Fringe (d+c)) :
    Arrow g x (step M.toScaledFamily M.width β (M.N - (d+c))) := by
  refine Arrow.weaken (hg.arrow_step _ (hdc.le_N.mono fun i hi => ?_)) hx.2 le_rfl
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  omega

lemma arrow_lower (hg : M.Wide g) (hy : Padded y) :
    Arrow g (step M.toScaledFamily M.width α (M.N + M.half)) y :=
  let ⟨_,hd,hy⟩ := hy
  let ⟨_,hc,r⟩ := hg.reach
  (step_arrow_in hy r).weaken (padded_add α (hd.add hc)).half.1 le_rfl

end

section
variable [Finite α] [Fintype β] [Finite γ]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
variable {x : FullRegister M α} {z : FullRegister M γ}

lemma arrow_from_turn (hg : M.Wide g) (hh : M.Wide h)
    (hx : Padded x) (hz : Padded z) :
    Arrow h (turn g x) z ↔ Arrow (h * g) x z := by
  refine ⟨fun a => a.mul_wide (arrow_turn ..) hh hg hx hz, fun a => ?_⟩
  exact map_to_sup.mpr
    ⟨(map_to_back (M.quasi_q ..)).mpr
      ⟨(map_anchor (M.quasi_q ..) 0).mono_left hz.band.lower,
        (arrow_mul_wide_iff hh hg hx.half.2 hz.half.1).mp a⟩,
      (arrow_lower hh hz).map⟩

end

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.WideGL g h)
include e
variable {x x' : FullRegister M α} {y : FullRegister M β}

lemma arrow_turn_inv (hx : Padded x) : Arrow h (turn g x) x := by
  rw [arrow_from_turn e.fwd e.bwd hx hx, e.left, arrow_one]

lemma le_turn (hx : Padded x) (hy : Padded y) :
    y ≤ turn g x ↔ Arrow h y x := by
  refine ⟨fun h => (arrow_turn_inv e hx).weaken h le_rfl, fun a => ?_⟩
  rw [← arrow_one, ← e.right,
    arrow_mul_wide_iff e.fwd e.bwd hy.half.2 (step_le_turn ..)]
  exact a.map.comp (arrow_turn ..).map

/-- Characterization by mutual arrows. -/
lemma turn_eq_iff (hx : Padded x) (hy : Padded y) :
    turn g x = y ↔ Arrow g x y ∧ Arrow h y x :=
  le_antisymm_iff.trans (and_congr (turn_le hy) (le_turn e hx hy))

omit e in
lemma Boxed.turn {d c} (hx : Boxed d x) (hd : M.Fringe d)
    (e : M.WideGL g h) (hc : M.Fringe c)
    (rg : M.Reach c g) (rh : M.Reach c h) :
    Boxed (d+c) (turn g x) :=
  ⟨(le_turn e ⟨d,hd,hx⟩ (padded_add β (hd.add hc))).mpr (step_arrow_in hx rh),
    (turn_le (padded_sub β (hd.add hc))).mpr (step_arrow_out hx rg (hd.add hc))⟩

omit e in
lemma Padded.turn (hx : Padded x) (e : M.WideGL g h) : Padded (turn g x) :=
  let ⟨d,hd,hx⟩ := hx
  let ⟨a,ha,rg⟩ := DigitScale.Wide.reach e.fwd
  let ⟨b,hb,rh⟩ := DigitScale.Wide.reach e.bwd
  ⟨d+(a+b), hd.add (ha.add hb), hx.turn hd e (ha.add hb)
    (rg.mono (.of_forall fun _ => Nat.le_add_right ..))
    (rh.mono (.of_forall fun _ => Nat.le_add_left ..))⟩

omit e in
lemma Tight.turn (hx : Tight x) (e : M.SlimGL g h) : Tight (turn g x) :=
  let ⟨d,hd,hx⟩ := hx
  let ⟨a,ha,rg⟩ := DigitScale.Slim.reach e.fwd
  let ⟨b,hb,rh⟩ := DigitScale.Slim.reach e.bwd
  ⟨d+(a+b), hd.add (ha.add hb), hx.turn hd.fringe e.wide (ha.add hb).fringe
    (rg.mono (.of_forall fun _ => Nat.le_add_right ..))
    (rh.mono (.of_forall fun _ => Nat.le_add_left ..))⟩

/-! ### Action -/

lemma turn_turn (hx : Padded x) : turn h (turn g x) = x :=
  (turn_eq_iff e.symm (hx.turn e) hx).mpr ⟨arrow_turn_inv e hx, arrow_turn ..⟩

end FullRegister

/-! ### Scalar bounds -/

namespace DigitScale

omit [StateSpace.Facts] [Facts]

lemma Slack.dyGL (α : Type) [Fintype α] [DecidableEq α] {d} (h : M.Slack d) :
    M.SlimGL (M.dy d • (1 : Matrix α α (UltraGerm M.U ℂ))) ((M.dy d)⁻¹ • 1) :=
  ⟨InversePair.one.smul (mul_inv_cancel₀ (M.dy_ne_zero d)),
    h.dy.smul_one, (M.sub_inv_dy _ d).toMild.smul_one⟩

lemma Fringe.dyGL (α : Type) [Fintype α] [DecidableEq α] {d} (h : M.Fringe d) :
    M.WideGL (M.dy d • (1 : Matrix α α (UltraGerm M.U ℂ))) ((M.dy d)⁻¹ • 1) :=
  ⟨InversePair.one.smul (mul_inv_cancel₀ (M.dy_ne_zero d)),
    h.dy.smul_one, (M.sub_inv_dy _ d).smul_one⟩

end DigitScale

namespace FullRegister

open Register

variable [Fintype α] [DecidableEq α]
variable {x y : FullRegister M α}

lemma boxed_frame {d} (hd : M.Fringe d) (hx : Boxed d x) (hy : Boxed d y) :
    turn ((M.dy (d+d))⁻¹ • 1) x ≤ y ∧ y ≤ turn (M.dy (d+d) • 1) x := by
  have px : Padded x := ⟨d,hd,hx⟩
  have py : Padded y := ⟨d,hd,hy⟩
  rw [turn_le py, le_turn ((hd.add hd).dyGL _) px py]
  refine ⟨arrow_boxed hx hy hd.le_N ?_, arrow_boxed hy hx hd.le_N ?_⟩ <;>
    rw [smul_smul, mul_inv_cancel₀ (M.dy_ne_zero _), one_smul] <;>
    exact .sub_one

end FullRegister

/-! ## Squared distances -/

namespace Register

section
variable [Finite α] [Finite β]

lemma sq_push (g : Matrix β α (UltraGerm M.U ℂ)) (x x' : Register M.toScaledFamily n α) :
    sq (push g x) (push g x') ≤ sq x x' :=
  sq_back (M.quasi_q ..) _ _ _

end

end Register

namespace FullRegister

open Register

lemma sq_turn_le [Finite α] [Finite β] (g : Matrix β α (UltraGerm M.U ℂ)) (x x' : FullRegister M α) :
    sq (turn g x) (turn g x') ≤ sq x x' :=
  (sq_sup_left ..).trans (sq_push ..)

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.WideGL g h)
include e
variable {x x' : FullRegister M α}

lemma sq_turn (hx : Padded x) (hx' : Padded x') :
    sq (turn g x) (turn g x') = sq x x' :=
  le_antisymm (sq_turn_le ..) (by
    simpa only [turn_turn e hx, turn_turn e hx'] using sq_turn_le h (turn g x) (turn g x'))

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
