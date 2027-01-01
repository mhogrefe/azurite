/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ScalarTest/Column.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Register
import Azurite.Theory.Schanuel.Schanuel.DigitPhase.Rounding

set_option linter.all false -- as in the upstream build

/-!
# Rounded column decoder
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

theorem dyadic_tiny {k : ℝ} (hk : 2 ≤ k) {n : ℕ} (hn : 10 * k ≤ n) :
    2 / 2^n ≤ Real.exp (-4*k) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by simp) (by simp),
    Real.log_pow]
  have ht : (0:ℝ) < 2 := by norm_num
  linarith [Real.log_le_sub_one_of_pos ht,
    mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht)
      (Nat.cast_nonneg (α := ℝ) n)]

theorem dyadic_tiny_N (M : DigitScale ι) :
    ∀ᶠ i in M.U, 2 / 2^(M.N i) ≤ Real.exp (-4*M.k i) :=
  (M.deep 10).mono fun _ => dyadic_tiny (M.two_le _)

variable [StateSpace.Facts] [MatrixAction.LocalBound] [DecodingBounds]

open MovingFlags Register
open scoped Matrix

variable {α : Type} [Fintype α]

theorem arrow_bandTest (W : ScalarTest M) (s : Bool)
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (M.N i) α)} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a)
    {g : ι → Matrix α Unit ℂ} {B : ℝ} (h : ∀ᶠ i in M.U, ∀ j, ‖g i j ()‖ ≤ B)
    (hq : M.QuasiAdditive (q M.N (matrixGerm M.U g))) :
    Arrow (matrixGerm M.U g) (W.bandTest s M.N) a ↔
      W.Wave x (fun i y => ∑ j, twist s (g i j ()) * color s (y j)) := by
  rw [Arrow, W.map_bandTest s (broad_N M) hc hx hq]
  refine wave_equiv (W.wave_tiny_carry hc (2 + ∑ _j : α, B * 2) ?_)
  filter_upwards [dyadic_tiny_N M, h, q_flicker M.U M.N g] with i ht hi he y
  rw [Pi.sub_apply, Pi.sub_apply, he]
  obtain ⟨d,hd,hg⟩ := color_round s (g i)ᵀ y ()
  refine ⟨(norm_sub_le ..).trans (add_le_add (color_le ..) ?_), d, hd, hg.trans ht⟩
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul, norm_twist]
  exact mul_le_mul_of_nonneg (hi j) (color_le ..) (norm_nonneg _) (by norm_num)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
