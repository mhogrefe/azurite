/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.AssignBit
public import Azurite.AzNat.Equiv.ClearBit

@[expose] public section

/-!
# Correctness of `assignBit` and `flipBit`

`toNat_assignBit`/`testBit_toNat_assignBit`: assigning a bit changes exactly that bit;
`toNat_flipBit`: flipping bit `i` is XOR with `2 ^ i`.
-/

namespace Azurite.AzNat

theorem toNat_assignBit (n : AzNat) (i : Nat) (b : Bool) :
    (n.assignBit i b).toNat = if b then n.toNat ||| 2 ^ i else Nat.ldiff n.toNat (2 ^ i) := by
  cases b
  · exact toNat_clearBit n i
  · exact toNat_setBit n i

/-- Bit `j` of `assignBit n i b` is `b` at `j = i` and bit `j` of `n` elsewhere. -/
theorem testBit_toNat_assignBit (n : AzNat) (i j : Nat) (b : Bool) :
    (n.assignBit i b).toNat.testBit j = if j = i then b else n.toNat.testBit j := by
  rw [toNat_assignBit]
  by_cases hji : j = i
  · subst hji
    cases b <;> simp [Nat.testBit_or, Nat.testBit_ldiff]
  · have hij : ¬ i = j := fun h => hji h.symm
    cases b <;> simp [Nat.testBit_or, Nat.testBit_ldiff, hji, hij]

/-- Assigning the current value of a bit leaves the number unchanged. -/
theorem assignBit_testBit (n : AzNat) (i : Nat) : n.assignBit i (n.testBit i) = n := by
  apply toNat_injective
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_toNat_assignBit, testBit_eq_toNat_testBit]
  by_cases hji : j = i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hji), hji]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hji)]

theorem toNat_flipBit (n : AzNat) (i : Nat) :
    (n.flipBit i).toNat = n.toNat ^^^ 2 ^ i := by
  have hb := testBit_eq_toNat_testBit n i
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hji : j = i
  · subst hji
    unfold flipBit
    cases h : n.testBit j
    · rw [h] at hb
      simp [toNat_setBit, Nat.testBit_or, Nat.testBit_xor, ← hb]
    · rw [h] at hb
      simp [toNat_clearBit, Nat.testBit_ldiff, Nat.testBit_xor, ← hb]
  · have hij : ¬ i = j := fun h => hji h.symm
    unfold flipBit
    cases n.testBit i
    · simp [toNat_setBit, Nat.testBit_or, Nat.testBit_xor, hij]
    · simp [toNat_clearBit, Nat.testBit_ldiff, Nat.testBit_xor, hij]

/-- Flipping a bit twice is the identity. -/
theorem flipBit_flipBit (n : AzNat) (i : Nat) : (n.flipBit i).flipBit i = n := by
  apply toNat_injective
  rw [toNat_flipBit, toNat_flipBit, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end Azurite.AzNat
