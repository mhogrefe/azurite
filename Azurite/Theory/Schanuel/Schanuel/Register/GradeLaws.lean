/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Register/GradeLaws.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Grading
public import Azurite.Theory.Schanuel.Schanuel.Growth.ExactIntervals

set_option linter.all false -- as in the upstream build

/-!
# Bit grades: pair, shifts and joints

-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace Register

open Growth.LimitState

variable {ι α β : Type} {B : ScaledFamily ι} {n m : ι → ℕ}
variable [StateSpace.Facts] [Finite α] [Finite β]

lemma length_sub_highBits_iff {a b : ι → ℕ} (e : n = a + b) {x y : Register B n α} (h : x ≤ y) :
    (highBits b y).length - (highBits b x).length = y.length - x.length ↔
      lowBits a y = lowBits a x := by
  simp only [lowBits_eq_gradeQuotient e,highBits_eq_gradeKernel e]
  exact length_sub_gradeKernel_iff (tile_bitsChart _) h

variable (h : m ≤ n)
include h

lemma intervalContraction_highBits : IntervalContraction (highBits m : Register B n α → _) :=
  IntervalContraction.of_sup (D_highBits h) (highBits_sup h)

lemma lowBits_shift (x : Register B n α) (t : ℝ) :
    lowBits m (x.shift t) = (lowBits m x).shift t := by
  simp only [lowBits_grade h]
  exact gradeQuotient_shift (tile_bitsChart _) _ _

lemma highBits_shift (x : Register B n α) (t : ℝ) :
    highBits m (x.shift t) = (highBits m x).shift t := by
  simp only [highBits_grade h]
  exact gradeKernel_shift (tile_bitsChart _) _ _

lemma lowBits_eq_forward {x : Register B n α} {t} (hx : x ≤ anchor B _ t) :
    lowBits m x = forward (fun i => ComplexDigits.low (h i)) t x := by
  have hy := lowBits_mono h hx
  rw [lowBits_anchor h] at hy
  exact le_antisymm ((map_low h x).le_forward hy)
    ((le_lowBits h).mpr (map_forward (map_low h x).quasi ..))

lemma strip_zero {x : Register B n α} (hx : x ≤ anchor B _ 1) :
    strip (fun _ => 0) m x = lowBits m x := by
  rw [strip,lowBits_eq_forward h hx]
  exact congrArg (fun f => forward f 1 x) (funext fun i => funext (ComplexDigits.cut_zero_eq_low (h i)))

lemma lowBits_conj (x : Register B n α) :
    lowBits m (conj x) = conj (lowBits m x) := by
  refine eq_of_forall_le_iff fun z => ?_
  rw [conj,conj,le_lowBits h,map_from_relabel (.addEquiv _),le_relabel (.addEquiv _),
    map_lowBits h]
  apply iff_of_eq; congr 1
  exact funext fun i => funext (ComplexDigits.low_bar (h i))

lemma lowBits_pair (x : Register B n α) (y : Register B n β) :
    lowBits m (pair x y) = pair (lowBits m x) (lowBits m y) := by
  refine eq_of_forall_le_iff fun z => ?_
  rw [pair,pair,le_lowBits h,map_from_relabel (.addEquiv _),
    le_relabel (.addEquiv _),map_from_pack,map_from_pack,map_lowBits h,map_lowBits h]
  · congr! 4
    all_goals ext i <;> cases i <;> simp [ComplexDigits.low_apply]
  · exact (Scale.QuasiAdditiveEquiv.addEquiv _).quasi
  · exact Scale.QuasiAdditive.comp (.of_additive fun i => map_add (ComplexDigits.low (h i)))
      (Scale.QuasiAdditiveEquiv.addEquiv _).quasi

lemma highBits_pair (x : Register B n α) (y : Register B n β) :
    highBits m (pair x y) = pair (highBits m x) (highBits m y) := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [pair,pair,highBits_le h,map_to_relabel (.addEquiv _),
    relabel_le (.addEquiv _),map_to_pack,map_to_pack,map_highBits h,map_highBits h]
  rfl

end Register
end OAI.NumberTheory.Transcendence.Schanuel
