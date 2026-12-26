/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Register/ProductSteps.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.ProductMaps
public import Azurite.Theory.Schanuel.Schanuel.Growth.Adjunction
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Products
public import Azurite.Theory.Schanuel.Schanuel.Register.Step
public import Azurite.Theory.Schanuel.Schanuel.Register.Blocks

set_option linter.all false -- as in the upstream build

section

/-!
Register products and label operations commute whenever the label maps split componentwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts]

namespace Register

variable {ι : Type} {B : ScaledFamily ι} {n m : ι → ℕ}

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')
variable {f : ∀ i, ComplexDigits (n i) α → ComplexDigits (m i) β}
variable {g : ∀ i, ComplexDigits (n i) α' → ComplexDigits (m i) β'}
variable (h : B.QuasiAdditive f)
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.reindex _ d) (f i p) =
    g i ((ComplexDigits.reindex _ e) p))

include h sq

theorem back_on_reindex (t : ℝ)
    (x : Register B m β) :
    back g t (reindex d x) = reindex e (back f t x) := by
  unfold reindex
  rw [back_relabel_square h (.addEquiv _) (.addEquiv _) (.of_eventually sq)]

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]
variable {f₁ : ∀ i, ComplexDigits (n i) α₁ → ComplexDigits (m i) β₁} {f₂ : ∀ i, ComplexDigits (n i) α₂ → ComplexDigits (m i) β₂}
variable {g : ∀ i, ComplexDigits (n i) (α₁ ⊕ α₂) → ComplexDigits (m i) (β₁ ⊕ β₂)}
variable (h₁ : B.QuasiAdditive f₁) (h₂ : B.QuasiAdditive f₂)
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.binary _ β₁ β₂).symm (Prod.map (f₁ i) (f₂ i) p) =
    g i ((ComplexDigits.binary _ α₁ α₂).symm p))

include h₁ h₂ sq

theorem forward_on_pair (t : ℝ)
    (x₁ : Register B n α₁) (x₂ : Register B n α₂) :
    forward g t (pair x₁ x₂) = pair (forward f₁ t x₁) (forward f₂ t x₂) := by
  unfold pair
  rw [forward_relabel_square (h₁.prod h₂) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_pack h₁ h₂]

theorem back_on_pair (t : ℝ)
    (x₁ : Register B m β₁) (x₂ : Register B m β₂) :
    back g t (pair x₁ x₂) = pair (back f₁ t x₁) (back f₂ t x₂) := by
  unfold pair
  rw [back_relabel_square (h₁.prod h₂) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_pack h₁ h₂]

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]
variable {f : ∀ j, ∀ i, ComplexDigits (n i) (α j) → ComplexDigits (m i) (β j)}
variable {g : ∀ i, ComplexDigits (n i) (Sigma α) → ComplexDigits (m i) (Sigma β)}
variable (h : ∀ j, B.QuasiAdditive (f j))
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.sigma _ β).symm (fun j => f j i (p j)) =
    g i ((ComplexDigits.sigma _ α).symm p))

include h sq

theorem back_on_deck (t : ℝ)
    (x : ∀ j, Register B m (β j)) :
    back g t (deck x) = deck (fun j => back (f j) t (x j)) := by
  unfold deck
  rw [back_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_packPi h]

end

section
variable {J : Type} [Finite J]

variable {f : J → ∀ i, ComplexDigits (n i) Unit → ComplexDigits (m i) Unit}
variable {g : ∀ i, ComplexDigits (n i) J → ComplexDigits (m i) J}
variable (h : ∀ j, B.QuasiAdditive (f j))
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.singles _ J).symm (fun j => f j i (p j)) =
    g i ((ComplexDigits.singles _ J).symm p))

include h sq

theorem forward_on_lineup (t : ℝ)
    (x : J → Register B n Unit) :
    forward g t (lineup x) = lineup (fun j => forward (f j) t (x j)) := by
  unfold lineup
  rw [forward_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_packPi h]

theorem back_on_lineup (t : ℝ)
    (x : J → Register B m Unit) :
    back g t (lineup x) = lineup (fun j => back (f j) t (x j)) := by
  unfold lineup
  rw [back_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_packPi h]

end
end Register
end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
Digit operations on products: pushes, pulls, steps and turns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts] [DigitScale.Facts] {ι : Type} {M : DigitScale ι}

namespace Register

variable {n : ι → ℕ}

/-! ## Arrow component criteria -/

theorem arrow_to_lineup {J : Type} [Finite J]
    {γ : Type} [Finite γ] {g : Matrix J γ (UltraGerm M.U ℂ)}
    {x : J → Register M.toScaledFamily n Unit} {y : Register M.toScaledFamily n γ} :
    Arrow g y (lineup x) ↔
      ∀ j, Arrow (g.submatrix (fun _ : Unit => j) id) y (x j) :=
  arrow_to_lineup_aux (M.quasi_q n g)

theorem arrow_lineup_lineup {I J : Type} [Finite I] [Finite J]
    {g : Matrix I J (UltraGerm M.U ℂ)}
    {x : J → Register M.toScaledFamily n Unit} {y : I → Register M.toScaledFamily n Unit} :
    Arrow g (lineup x) (lineup y) ↔
      ∀ i j, Arrow (g i j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j) (y i) := by
  rw [arrow_to_lineup]
  apply forall_congr'
  intro i
  rw [arrow_from_lineup]
  apply forall_congr'
  intro j
  apply iff_of_eq
  congr 1
  ext
  simp

/-! ## Block maps -/

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')

theorem push_reindex (g : Matrix β α (UltraGerm M.U ℂ))
    (x : Register M.toScaledFamily n α) :
    push (Matrix.reindex d e g) (reindex e x) =
      reindex d (push g x) :=
  back_on_reindex d e (M.quasi_q n g)
    (q_reindex e d n g) 0 x

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

theorem push_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    push (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) =
      pair (push g₁ x₁) (push g₂ x₂) :=
  back_on_pair (M.quasi_q n g₁) (M.quasi_q n g₂)
    (q_pair n g₁ g₂) 0 x₁ x₂

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]

theorem push_deck [DecidableEq J] (g : ∀ j, Matrix (β j) (α j) (UltraGerm M.U ℂ))
    (x : ∀ j, Register M.toScaledFamily n (α j)) :
    push (Matrix.blockDiagonal' g) (deck x) =
      deck (fun j => push (g j) (x j)) :=
  back_on_deck (fun j => M.quasi_q n (g j))
    (q_deck n g) 0 x

end

section

variable {J : Type} [Finite J]

theorem push_lineup [DecidableEq J] (g : J → UltraGerm M.U ℂ)
    (x : J → Register M.toScaledFamily n Unit) :
    push (Matrix.diagonal g) (lineup x) =
      lineup (fun j => push (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) :=
  back_on_lineup (fun j => M.quasi_q n (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))
    (q_lineup n g) 0 x

theorem push_lineup_scalar
    [DecidableEq J]
    (z : UltraGerm M.U ℂ) (x : J → Register M.toScaledFamily n Unit) :
    push (z • (1 : Matrix J J (UltraGerm M.U ℂ))) (lineup x) =
      lineup (fun j => push (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  rw [Matrix.smul_one_eq_diagonal, push_lineup]

end

/-! ## Step and strip -/

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem pair_step (s : ι → ℕ) :
    pair (step M.toScaledFamily n α₁ s) (step M.toScaledFamily n α₂ s) = step M.toScaledFamily n (α₁ ⊕ α₂) s := by
  symm
  rw [step, ← pair_anchor (α₁ := α₁) (α₂ := α₂)]
  apply forward_on_pair
    (M.quasi_place s 0 n α₁) (M.quasi_place s 0 n α₂)
  exact .of_forall fun i p => by funext a; cases a <;> rfl

end

section

variable {J : Type} [Finite J]

theorem strip_lineup (s : J → ι → ℕ) (b : ι → ℕ)
    (x : J → Register M.toScaledFamily n Unit) :
    strip s b (lineup x) =
      lineup (fun j => strip (fun _ => s j) b (x j)) := by
  apply forward_on_lineup
    (fun j => M.quasi_slice n (fun _ => s j) b (α := Unit))
  exact .of_forall fun i p => rfl

theorem lineup_step (s : ι → ℕ) :
    lineup (fun _ => step M.toScaledFamily n Unit s) = step M.toScaledFamily n J s := by
  symm
  rw [step, ← lineup_anchor]
  apply forward_on_lineup
    (fun _ => M.quasi_place s 0 n Unit)
  exact .of_forall fun i p => rfl

end

end Register

/-! ## Plates -/

namespace FullRegister

open Register

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

theorem pair_marker :
    pair (marker M α₁) (marker M α₂) = marker M (α₁ ⊕ α₂) :=
  pair_step _

theorem turn_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (x₁ : FullRegister M α₁) (x₂ : FullRegister M α₂) :
    turn (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) =
      pair (turn g₁ x₁) (turn g₂ x₂) := by
  unfold turn
  rw [push_pair, pair_sup, pair_step]

variable {x₁ : FullRegister M α₁} {x₂ : FullRegister M α₂}

theorem boxed_pair {r} :
    Boxed r (pair x₁ x₂) ↔ Boxed r x₁ ∧ Boxed r x₂ := by
  unfold Boxed
  rw [← pair_step (M.N+r), ← pair_step (M.N-r), pair_le_pair, pair_le_pair]
  exact and_and_and_comm

theorem tight_pair : Tight (pair x₁ x₂) ↔ Tight x₁ ∧ Tight x₂ := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨a,b⟩ := boxed_pair.mp h
    exact ⟨⟨r,hr,a⟩,⟨r,hr,b⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨r,hr,g⟩ := a.common b
    exact ⟨r,hr,boxed_pair.mpr g⟩

theorem padded_pair : Padded (pair x₁ x₂) ↔ Padded x₁ ∧ Padded x₂ := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨a,b⟩ := boxed_pair.mp h
    exact ⟨⟨r,hr,a⟩,⟨r,hr,b⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨r,hr,g⟩ := a.common b
    exact ⟨r,hr,boxed_pair.mpr g⟩

end

section
variable {J : Type} [Finite J]

theorem lineup_marker :
    lineup (fun _ => marker M Unit) = marker M J :=
  lineup_step _

variable {x : J → FullRegister M Unit}

theorem boxed_lineup {r} :
    Boxed r (lineup x) ↔ ∀ j, Boxed r (x j) := by
  unfold Boxed
  rw [← lineup_step (M.N+r), ← lineup_step (M.N-r), lineup_le_lineup, lineup_le_lineup, forall_and]

theorem tight_lineup : Tight (lineup x) ↔ ∀ j, Tight (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_lineup.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Tight.uniform h
    exact ⟨r,hr,boxed_lineup.mpr g⟩

end

end FullRegister
end OAI.NumberTheory.Transcendence.Schanuel
