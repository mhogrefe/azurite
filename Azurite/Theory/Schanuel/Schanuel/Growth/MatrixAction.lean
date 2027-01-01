/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/MatrixAction.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.Schanuel.Schanuel.Growth.DiscOperations
public import Azurite.Theory.Schanuel.Schanuel.Register.PushPull
import Azurite.Theory.Schanuel.Schanuel.Growth.Adjunction

set_option linter.all false -- as in the upstream build

/-!
# Matrix actions on discs of digit registers
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter MovingFlags Growth
open scoped Alphabet Matrix

variable {ι α β : Type} [StateSpace.Facts] {M : DigitScale ι}
variable {K : Type*} {n : ι → ℕ}

variable [DigitScale.Facts]

section

variable [Finite α] [Finite β]

theorem Register.discContraction_push (g : Matrix β α (UltraGerm M.U ℂ)) :
    DiscContraction (Register.push g : Register M.toScaledFamily n α → _) :=
  LimitState.discContraction_back (M.quasi_q ..)

variable {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α}

theorem Growth.Disc.push (hx : Disc x) (g : Matrix β α (UltraGerm M.U ℂ)) {a : RealGerm M.U}
    (hl : ∀ z, (Register.push g (x z)).length = a) :
    Disc (fun z => Register.push g (x z)) :=
  hx.back (M.quasi_q ..) hl

end

section

variable [Finite α]

theorem Register.discContraction_strip (s : α → ι → ℕ) (b : ι → ℕ) :
    DiscContraction (Register.strip s b : Register M.toScaledFamily n α → _) :=
  LimitState.discContraction_forward (M.quasi_slice ..)

theorem Growth.HasContinuousRep.strip [TopologicalSpace K]
    {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    (s : α → ι → ℕ) (b : ι → ℕ) :
    HasContinuousRep (fun z => Register.strip s b (x z)) :=
  hx.forward (M.quasi_slice ..)

end

/-! ## Small GL -/

namespace Growth

omit [DigitScale.Facts] in
/-- Disk preservation when there's a retraction on the image. -/
theorem DiscContraction.disc_of_retract {ι' : Type*} {B : ScaledFamily ι'} {X Y : ι' → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {F : LimitState B X → LimitState B Y} {G : LimitState B Y → LimitState B X}
    (h : DiscContraction F) (h' : DiscContraction G)
    {x} (hx : Disc x) (e : ∀ z, G (F (x z)) = x z) :
    Disc (fun z => F (x z)) := by
  have d (z w) : LimitState.D (F (x z)) (F (x w)) = LimitState.D (x z) (x w) :=
    le_antisymm (h.D_le ..) (by simpa [e] using h'.D_le (F (x z)) (F (x w)))
  refine h.disc_of_length hx
    (c := (F (x 0)).length - (x 0).length) (fun z => ?_)
  linarith [d z 0,d 0 z,LimitState.D_sub (x z) (x 0),LimitState.D_sub (F (x z)) (F (x 0))]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}

theorem Disc.push_gl {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α} (hx : Disc x)
    (hg : M.SmallGL g h) :
    Disc (fun z => Register.push g (x z)) :=
  (Register.discContraction_push g).disc_of_retract (Register.discContraction_push h) hx (fun z => by
    rw [← Register.push_mul hg.bwd hg.fwd,hg.left,Register.push_one (hx.band z).lower])

end Growth

/-! ## Varying families -/

variable [PseudoMetricSpace K] [CompactSpace K] [Finite α]

section

variable [Fintype β] {g : ι → K → Matrix β α ℂ}

omit [StateSpace.Facts] [DigitScale.Facts] in
private theorem near_round (M : DigitScale ι) (n : ι → ℕ) (G : ι → Matrix β α ℂ) :
    M.Near (Register.q n (matrixGerm M.U G))
      (fun i => ComplexDigits.round (G i)ᵀ) :=
  .of_eventually ((Register.q_flicker ..).mono fun _ h => congrFun h)

omit [StateSpace.Facts] in
theorem DigitScale.locallyClose_round (n : ι → ℕ) (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    M.LocallyClose (fun i z => ComplexDigits.round (n := n i) (g i z)ᵀ) where
  quasi z := (near_round M n (fun i => g i (z i))).quasi (M.quasi_q ..)
  small := by
    let := Fintype.ofFinite α
    let f (i : ι) (z : K) (a : β × α) := 2 ^ n i * g i z a.1 a.2
    have δ (i : ι) : ∃ d : ℝ, 0 < d ∧ (Continuous (g i) →
        ∀ ⦃z w⦄, dist z w < d → dist (f i z) (f i w) < 1) := by
      by_cases h : Continuous (g i)
      · have c : Continuous (f i) :=
          continuous_pi fun _ => continuous_const.mul (h.matrix_elem _ _)
        obtain ⟨d,r,e⟩ := Metric.uniformContinuous_iff.mp
          (CompactSpace.uniformContinuous_of_continuous c) 1 one_pos
        exact ⟨d,r, fun _ => e⟩
      · exact ⟨1,one_pos,fun h' => (h h').elim⟩
    choose d r e using δ
    refine ⟨d,r, fun z w h => ?_⟩
    refine (near_round M n (fun i => g i (z i))).symm.trans
      ((M.q_near ?_).trans (near_round M n (fun i => g i (w i))))
    intro a b
    change M.K.log.Sub (seqGerm M.U (fun i => 2 ^ n i * (g i (z i) a b - g i (w i) a b)))
    refine M.K.log.sub_of_bounded 1 ?_
    filter_upwards [hg] with i hi
    rw [mul_sub, ← dist_eq_norm]
    exact (dist_le_pi_dist (f i (z i)) (f i (w i)) (a,b)).trans (e i hi (h i)).le

end

namespace Growth

variable [Finite β]

theorem HasContinuousRep.push_vary {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    {g : ι → K → Matrix β α ℂ}
    (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    HasContinuousRep (fun z => Register.push (matrixGerm M.U fun i => g i (z i)) (x z)) := by
  let := Fintype.ofFinite β
  exact (hx.back_vary (DigitScale.locallyClose_round n hg)).congr (fun z =>
    (LimitState.back_near (M.quasi_q ..) (near_round M n (fun i => g i (z i))) 0 (x z)).symm)

end Growth
end OAI.NumberTheory.Transcendence.Schanuel
