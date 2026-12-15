/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.Squarefree
public import Azurite.AzNat.Equiv.Factor.Moebius

@[expose] public section

/-!
# Correctness of `isSquarefree`

On a list with positive exponents, "every exponent is at most `1`" is "every exponent is `1`",
which is when `moebiusOfFactor f ≠ 0` (`isSquarefreeOfFactor_eq_moebiusOfFactor_ne_zero`). So
**`isSquarefree_eq_moebius_ne_zero`**: `isSquarefree n = (moebius n ≠ 0)`, and with Mathlib's
`moebius_ne_zero_iff_squarefree`, **`isSquarefree_iff`**: `isSquarefree n = true ↔
Squarefree n.toNat` (both false at `0`).
-/

namespace Azurite.AzNat

open ArithmeticFunction

theorem isSquarefreeOfFactor_nil : isSquarefreeOfFactor [] = true := rfl

/-- With positive exponents, `isSquarefreeOfFactor f` is `moebiusOfFactor f ≠ 0`. -/
theorem isSquarefreeOfFactor_eq_moebiusOfFactor_ne_zero (f : List (AzNat × ℕ))
    (hpos : ∀ pe ∈ f, 0 < pe.2) :
    isSquarefreeOfFactor f = decide (moebiusOfFactor f ≠ 0) := by
  have hall : f.all (·.2 ≤ 1) = f.all (·.2 == 1) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor <;> intro h pe hpe <;> have h1 := hpos pe hpe <;> have h2 := h pe hpe <;>
      simp only [decide_eq_true_eq, beq_iff_eq] at h2 ⊢ <;> omega
  unfold isSquarefreeOfFactor moebiusOfFactor
  rw [hall]
  split_ifs with h <;> simp [h]

/-- **`isSquarefreeOfFactor` decides squarefreeness of the product**, for distinct primes with
positive exponents. -/
theorem isSquarefreeOfFactor_iff (f : List (AzNat × ℕ)) (hp : ∀ pe ∈ f, pe.1.toNat.Prime)
    (hpos : ∀ pe ∈ f, 0 < pe.2) (hnd : (f.map (·.1.toNat)).Nodup) :
    isSquarefreeOfFactor f = true ↔ Squarefree (f.map fun pe => pe.1.toNat ^ pe.2).prod := by
  rw [isSquarefreeOfFactor_eq_moebiusOfFactor_ne_zero f hpos, decide_eq_true_iff,
    moebiusOfFactor_eq f hp hpos hnd, moebius_ne_zero_iff_squarefree]

/-- **`isSquarefree n` is `μ(n) ≠ 0`.** -/
theorem isSquarefree_eq_moebius_ne_zero (n : AzNat) :
    isSquarefree n = decide (moebius n ≠ 0) := by
  unfold isSquarefree moebius
  by_cases h0 : n.size = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact isSquarefreeOfFactor_eq_moebiusOfFactor_ne_zero _ fun _ h => factor_pos h

/-- **`isSquarefree` is Mathlib's `Squarefree`** (both are false at `0`). -/
theorem isSquarefree_iff (n : AzNat) : isSquarefree n = true ↔ Squarefree n.toNat := by
  rw [isSquarefree_eq_moebius_ne_zero, decide_eq_true_iff, moebius_eq,
    moebius_ne_zero_iff_squarefree]

theorem isSquarefree_zero : isSquarefree 0 = false := rfl

end Azurite.AzNat
