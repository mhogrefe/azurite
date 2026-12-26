/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ScalarTest/Bounds.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.PhaseTest.Attainment
public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Column
public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.IntegerBand
public import Azurite.Theory.Schanuel.Schanuel.Signs.Defs
import Azurite.Theory.Schanuel.Schanuel.Register.UnitScalars
public import Azurite.Theory.Schanuel.Schanuel.Growth.Disc
import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Boundary
import Azurite.Theory.Schanuel.Schanuel.Growth.DigitGrading
import Azurite.Theory.Schanuel.Schanuel.Signs.Basic
import Azurite.Theory.Schanuel.Schanuel.Register.Blocks
public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Activation
public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Lifting
public import Azurite.Theory.Schanuel.Schanuel.Microstates.Lifting
import Azurite.Theory.Schanuel.Schanuel.Signs.Diamond
import Azurite.Theory.Schanuel.Schanuel.Register.ProductSteps
import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Endpoints
import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Metric
import Azurite.Theory.Schanuel.Schanuel.ScalarTest.HighBits
import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Permutation
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Amplification

set_option linter.all false -- as in the upstream build

section

/-!
# Scalar arrow decoder
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

open MovingFlags DigitPhase

local notation "spot" => W.bandTest s M.N

variable [StateSpace.Facts] [MatrixAction.LocalBound] [DecodingBounds] {t : ι → ℂ}

local notation "torch" => seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))

private theorem lamp_iff (hq : M.QuasiAdditive (q M.N torch))
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (M.N i) Unit)} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a) (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1) :
    Arrow torch spot a ↔ W.Wave x (fun i y => twist s (t i) * color s (y ())) := by
  rw [← matrixGerm_one, ← matrixGerm_smul] at hq ⊢
  rw [W.arrow_bandTest s hc hx (B := 1) _ hq]
  · simp only [Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  · exact ht.mono fun i hi => by simpa

theorem steady_bandTest (hq : M.QuasiAdditive (q M.N torch)) (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1) :
    Arrow torch spot spot := by
  obtain ⟨x,hx,hc⟩ := (W.bandTest_band s (broad_N M)).exists_rep
  rw [W.lamp_iff s hq hc hx ht]
  exact ((W.bandTest_le s (broad_N M) hc hx).mp le_rfl).smul (t := fun i => twist s (t i)) 1
    (by simpa only [norm_twist])

theorem edge_bandTest (hq : M.QuasiAdditive (q M.N torch))
    {a : Register M.toScaledFamily M.N Unit} (ha : a.Band 0 1) (h : Arrow torch spot a)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ a.length := by
  obtain ⟨x,hx,hc⟩ := ha.exists_rep
  rw [← hx.length_eq]
  rw [W.lamp_iff s hq hc hx (ht.mono fun _ => And.right)] at h
  exact W.edge_length_bus s (broad_N M) hc hb (by simpa only [norm_twist]) h

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# Active and Maxwell
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

open FullRegister MovingFlags

theorem seed_band : (W.fullTest s).Band 0 1 := W.day_band s (broad_N M)

theorem seed_above : marker _ _ ≤ W.fullTest s := W.day_above s (broad_N M)

theorem seed_low : lowBits M.N (W.fullTest s) = W.bandTest s M.N :=
  W.day_low s (broad_N M)

theorem arrow_fullTest {α : Type} [Finite α] {g : Matrix α Unit (UltraGerm M.U ℂ)} (hg : M.Small g)
    {y : FullRegister M α} (hy : y.Band 0 1) (hy' : marker _ _ ≤ y) :
    Arrow g (W.fullTest s) y ↔ Arrow g (W.bandTest s M.N) (lowBits M.N y) := by
  rw [arrow_low_iff (show M.N ≤ M.width from fun i => Nat.le_add_right ..) hg (W.seed_band s) hy
    (W.seed_above s) hy', seed_low]

variable [MatrixAction.LocalBound]

theorem seed_maxwell : Maxwell M (W.fullTest s) := by
  refine maxwell_of_unit_ball (W.seed_band s).lower fun t ht => ?_
  rw [arrow_fullTest _ _ (M.K.log.sub_of_bounded 1 ht).smul_one (W.seed_band s) (W.seed_above s),
    seed_low]
  exact W.steady_bandTest s (M.quasi_q ..) ht

theorem seed_edge {β : ℝ} (hp : 0 < β) (hb : β < 1) {t : ι → ℂ}
    (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 3) ≤ Signs.active (marker M Unit) (W.fullTest s) (seqGerm M.U t) := by
  let g := seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))
  have hg : M.Small g := (M.K.log.sub_of_bounded 1 (ht.mono fun _ => And.right)).smul_one
  have hk : M.N ≤ M.width := fun _ => Nat.le_add_right ..
  let y := push g (W.fullTest s) ⊔ marker M Unit
  have hy : y.Band 0 1 := (band_push g (W.seed_band s)).sup (band_marker ..)
  have ha := (W.arrow_fullTest s hg hy le_sup_right).mp
    ((arrow_push g (W.fullTest s)).weaken le_rfl le_sup_left)
  rw [Signs.active, D_via_sup]
  change _ ≤ y.length - (marker M Unit).length
  refine le_trans ?_ (le_of_eq (length_above_step hk hy le_sup_right))
  refine le_trans ?_ (W.edge_bandTest s (M.quasi_q ..) (hy.lowBits hk) ha ⟨hp.le,hb.le⟩ ht)
  exact algebraMap_mono _ (by linarith)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# Amplification on a deep bus
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

open scoped Matrix

private theorem row {α : Type} [Fintype α] [DecidableEq α]
    {g : Matrix α α ℂ} (h : InversePair g gᴴ) (j : α) :
    ∑ i, ‖g j i‖ ^ 2 ≤ 1 := by
  have e := Matrix.ext_iff.mpr h.right j j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at e
  apply le_of_eq
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, starRingEnd_apply] using e

theorem unitary_disp [StateSpace.Facts] (haw : PhaseTest.PhaseAttainment) (W : ScalarTest M) (s : Bool)
    (J : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (g : ∀ i, Matrix (J i) (J i) ℂ) (hg : ∀ i, InversePair (g i) (g i)ᴴ) :
    M.eval (fun i =>
      let z : M.arena i (ComplexDigits (M.N i) (J i)) := Circuit.packPi fun _ => W.rawTest s M.N i
      StateSpace.displacement (ComplexDigits.round (g i)) z z ^ 2 / Fintype.card (J i)) = 0 := by
  obtain ⟨B,_,h⟩ := MatrixAction.halo haw W.C
  have he : M.eval (fun i => MatrixAction.ampError B (M.k i)) = 0 := by
    unfold MatrixAction.ampError
    change M.eval (fun i => _ + √(M.r i) * _) = 0
    rw [Scale.eval_add, DigitScale.eval_const, eval_sqrt_mul (negligible_const ..), zero_add]
  apply le_antisymm _ (M.eval_nonneg (.of_forall fun _ => div_nonneg (sq_nonneg _) (by positivity)))
  rw [← abs_zero, ← he, ← Scale.eval_abs]
  apply M.eval_mono
  filter_upwards [broad_N M, dyadic_tiny_N M] with i hn ht
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (J i))).eq_or_lt with he|hp
  · rw [← he, div_zero]; apply abs_nonneg
  · refine le_trans ?_ (le_abs_self _)
    exact (div_le_iff₀' hp).mpr
      ((h (W.actionFamily i) s _).amp hn ht _ (row (hg i)))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# A varying arrow from the seed propagates holomorphically
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable {X : ι → Type} [∀ i, Alphabet (X i)]

open Metric

variable (W : ScalarTest M) [MatrixAction.LocalBound]

private theorem rim_wave [StateSpace.Facts] [∀ i, AddCommGroup (X i)]
    {a : (ι → ClosedUnitDisc) → LimitState M.toScaledFamily X} (ha : Disc a)
    {f : ∀ i, ℂ → X i → ℂ}
    (hc : ∀ i y, ContinuousOn (fun z => f i z y) (closedBall 0 1))
    (hd : ∀ i y, DifferentiableOn ℂ (fun z => f i z y) (ball 0 1))
    {P : (ι → ClosedUnitDisc) → Prop}
    (h : ∀ z {x : StateFamily M.toScaledFamily X}, x.Caps 0 1 → x.Represents (a z) →
      (P z ↔ W.Wave x (fun i => f i (z i))))
    (hr : ∀ ζ, P (rim ζ)) (z) : P z := by
  obtain ⟨p,hp,hcap,hs⟩ := ha
  let x (z : ι → ClosedUnitDisc) : StateFamily M.toScaledFamily X := fun i => p i (z i)
  have hh (z) : P z ↔ W.Wave (x z) (fun i => f i (z i)) :=
    h z (.of_forall fun i => hcap i _ (z i).property) (hs z)
  choose ζ hζ using fun i => (W.actionFamily i).pay_rim (hp i) (fun t _ =>
    MatrixAction.LocalBound.soft _ (by norm_num) (by norm_num) (StateSpace.Lower.switchable
      (hcap i _ (sphere_subset_closedBall t.property)).lower))
    (hc i) (hd i) (z i).property
  exact (hh z).mpr (wave (((hh _).mp (hr ζ)).negligible.add (negligible_const M 1)) (.of_forall hζ))

variable [StateSpace.Facts] [DecodingBounds] {α : Type} [Fintype α]
open Register MovingFlags

/-- Arrow propagation for a bounded holomorphic column.
Explicit quasi proviso here to separate expenses from the digit arithmetic. -/
theorem bandTest_iridescent
    {g : ι → ℂ → Matrix α Unit ℂ}
    (hd : ∀ i j, DiffContOnCl ℂ (fun z => g i z j ()) (ball 0 1))
    {B : ℝ} (hb : ∀ z : ι → ClosedUnitDisc, ∀ᶠ i in M.U, ∀ j, ‖g i (z i) j ()‖ ≤ B)
    {a : (ι → ClosedUnitDisc) → Register M.toScaledFamily M.N α} (ha : Disc a) :
    let G (z : ι → ClosedUnitDisc) := matrixGerm M.U (fun i => g i (z i))
    let P z := Arrow (G z) (W.bandTest true M.N) (a z)
    (∀ z, M.QuasiAdditive (q M.N (G z))) → (∀ ζ, P (rim ζ)) → ∀ z, P z := by
  intro G P hq
  refine W.rim_wave ha (f := fun i z y => ∑ j, g i z j () * color true (y j)) ?_ ?_ ?_
  · intro i y
    exact continuousOn_finsetSum _ fun j _ => ((hd i j).continuousOn_ball).mul_const _
  · intro i y
    exact DifferentiableOn.fun_sum fun j _ => ((hd i j).differentiableOn).mul_const _
  · intro z _ hc hx
    exact W.arrow_bandTest true hc hx (hb z) (hq z)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# Rim criterion for positivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

open Signs FullRegister Metric MovingFlags

variable [MatrixAction.LocalBound]

local notation "dob" => Unit ⊕ Unit
local notation "pairSeed" => pair (marker M Unit) (W.fullTest true)

/-- Graph positivity by reinterpolating the rim.
Here the generic facts about graph are explicit. -/
theorem rosy {f : ι → ℂ → ℂ}
    (hd : ∀ i, DiffContOnCl ℂ (f i) (ball 0 1))
    (hb : ∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) :
    let G (z : ι → ClosedUnitDisc) := graph (marker _ _) (W.fullTest true) (seqGerm M.U (fun i => f i (z i)))
    HasContinuousRep G →
    (∀ z, (G z).length = (pairSeed).length) →
    (∀ z, marker _ _ ≤ G z) →
    Disc G := by
  intro G hc hl ha
  have hj := hc.disc_discExtension
  have he := hj.length_of_rim (a := (pairSeed).length) fun ζ => by rw [hc.discExtension_rim, hl]
  have hg := (Disc.const (band_marker ..)).le_of_rim hj fun ζ => hc.discExtension_rim ζ ▸ ha _
  refine SubDisc.disc ⟨hc, ?_⟩ hl
  have hN : M.N ≤ M.width := fun _ => Nat.le_add_right ..
  have hb' := hj.lowBits hN (a := (pairSeed).length - (marker M dob).length) (fun z =>
    (length_above_step hN (hj.band z) (hg z)).trans (congrArg (· - _) (he z)))
  let g (i : ι) (w : ℂ) := (rise (f i w)).submatrix id Sum.inr
  have iff (z) : G z ≤ discExtension G z ↔ Arrow (matrixGerm M.U (fun i => g i (z i)))
      (W.bandTest true M.N) (lowBits M.N (discExtension G z)) := by
    have hr := flicker_rise (R := ℂ) M.U _ ▸ small_rise (small_slope M hb z)
    change push (rise (seqGerm M.U fun i => f i (z i))) pairSeed ≤ _ ↔ _
    rw [← flicker_rise, push_le (hj.band z).lower, arrow_from_pair]
    exact (and_iff_right ((arrow_marker M fun i j => hr i (.inl j)).weaken le_rfl (hg z))).trans
      (W.arrow_fullTest true (fun i j => hr i (.inr j)) (hj.band z) (hg z))
  obtain ⟨C, hC⟩ := hb
  refine fun z => (iff z).mpr (W.bandTest_iridescent (g := g) (B := max C 1)
    (fun i => Sum.rec (fun _ => hd i) fun _ => diffContOnCl_const)
    (fun y => .of_forall fun i j => ?_)
    hb' (fun _ => M.quasi_q ..) (fun ζ => (iff _).mp (hc.discExtension_rim ζ).ge) z)
  rcases j with a | a
  · exact le_max_of_le_left (hC i _ (mem_closedBall_zero_iff.1 (y i).2))
  · exact (norm_one (α := ℂ)).trans_le (le_max_right _ _)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# The activations, assembled
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open ScalarTest

theorem ScalarTest.Bounds.of_estimates [DigitScale.Facts] [DigitPhase.DecodingBounds] [MatrixAction.LocalBound] : ScalarTest.Bounds where
  fullTest_maxwell W s := W.seed_maxwell s
  fullTest_tight W s := W.fenced s
  fullTest_conj W s := W.day_conj s (broad_N _)
  fullTest_length W s := W.day_length s (broad_N _)
  fullTest_inf W := W.day_inf (broad_N _)
  fullTest_band W s := W.seed_band s
  fullTest_edge W s := W.seed_edge s
  fullTest_glint W s := W.day_glint s (broad_N _)
  high_fullTest_glint {_} {M} _ W s L h hL := by
    change (Register.highBits (L + M.N) (W.day s M.N)).rep.sq _ = _
    rw [W.sunrise s h (broad hL)]
    exact W.day_glint s (broad hL)
  low_fullTest W _ h hL := W.low_dark h (broad hL)
  fullTest_pos {ι} {M} _ W := by
    intro f hd hb
    have hx := FullRegister.band_marker M Unit
    have hy := W.seed_band true
    apply W.rosy hd hb
    · exact Signs.clouded_graph hx hy f fun i => (hd i).continuousOn_ball
    · intro z; rw [Signs.length_graph hx hy (Signs.small_slope M hb z), Register.length_pair]
    · intro z
      rw [← FullRegister.pair_marker]
      exact (Signs.graph_between hx hy (FullRegister.maxwell_marker M Unit) (W.seed_maxwell true)
        (W.seed_above true) (Signs.small_slope M hb z)).1

theorem ScalarTest.Lift.of_estimates [Microstates.Seed] [ScalarTest.Bounds] [DigitPhase.DecodingBounds] (h : PhaseTest.PhaseAttainment) :
    ScalarTest.Lift where
  fullTest_liftable W s := by
    have hs := W.fullTest_glint s
    rw [spark_eq_run] at hs
    exact FullRegister.liftable_of_low (W.fullTest_band s) _ (W.rawTest_caps s _) hs (W.unitary_disp h s)

end OAI.NumberTheory.Transcendence.Schanuel
