/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.KroneckerSymbol
public import Azurite.AzNat.Equiv.JacobiSym

@[expose] public section

/-!
# Equivalence: the Kronecker symbol

`kroneckerSymbol_eq`: `kroneckerSymbol x y` is `1` or `0` for `y = 0` (by whether `x = 1`), and
otherwise `χ₈(x)^v · jacobiSym x (y / 2^v)` with `v = padicValNat 2 y`; Mathlib's `ZMod.χ₈` is
`(x/2)` (it vanishes on even `x`).  `kroneckerSymbol_of_odd`: for odd `y` it is Mathlib's
`jacobiSym`.
-/

namespace Azurite.AzNat

open Nat

/-- **The `AzNat` Kronecker symbol**: `(x/0) = [x = 1]`, and `(x/2^v m) = χ₈(x)^v (x/m)` for
odd `m`. -/
theorem kroneckerSymbol_eq (x y : AzNat) :
    kroneckerSymbol x y = if y.toNat = 0 then (if x.toNat = 1 then 1 else 0)
      else ZMod.χ₈ (x.toNat : ZMod 8) ^ padicValNat 2 y.toNat
        * jacobiSym x.toNat (y.toNat / 2 ^ padicValNat 2 y.toNat) := by
  unfold kroneckerSymbol
  by_cases hy : y = 0
  · have hy' : y.toNat = 0 := (eq_zero_iff_toNat y).mp hy
    rw [ite_eq_left hy', hy, trailingZeros_zero]
    dsimp only
    by_cases hx : x = 1
    · rw [ite_eq_left hx, ite_eq_left ((eq_one_iff_toNat x).mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx ((eq_one_iff_toNat x).mpr h))]
  · have hy' : y.toNat ≠ 0 := fun h => hy ((eq_zero_iff_toNat y).mpr h)
    rw [trailingZeros_eq_padicValNat y hy, ite_eq_right hy', Nat.padicValNat_def]
    dsimp only
    set v := multiplicity 2 y.toNat with hv
    have hodd : y.toNat / 2 ^ v % 2 = 1 := odd_div_pow_padicValNat_two hy'
    have hsh : (y >>> v).toNat = y.toNat / 2 ^ v := by
      rw [toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
    by_cases hv0 : v = 0
    · rw [ite_eq_left hv0, hv0]
      simp only [pow_zero, Nat.div_one, one_mul]
      rw [hv0, pow_zero, Nat.div_one] at hodd
      exact jacobi_eq x y hodd
    · rw [ite_eq_right hv0]
      by_cases hx : x.modPow2 1 = 0
      · have hx' : x.toNat % 2 = 0 := by
          have := congrArg toNat hx
          rwa [toNat_modPow2, toNat_zero, pow_one] at this
        rw [ite_eq_left hx, ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_left hx', zero_pow hv0,
          zero_mul]
      · have hx' : x.toNat % 2 = 1 := by
          by_contra h
          apply hx
          apply (eq_zero_iff_toNat _).mpr
          rw [toNat_modPow2, pow_one]
          omega
        rw [ite_eq_right hx, chi8_pow _ _ hx', jacobi_eq x _ (by rw [hsh]; exact hodd), hsh]
        have h8 : ∀ c : ℕ, x.modPow2 3 = ofNat c ↔ x.toNat % 8 = c := fun c => by
          constructor
          · intro h
            have := congrArg toNat h
            rwa [toNat_modPow2, toNat_ofNat] at this
          · intro h
            exact toNat_injective (by rw [toNat_modPow2, toNat_ofNat]; exact h)
        simp only [h8]

/-- **For odd `y` the Kronecker symbol is the Jacobi symbol.** -/
theorem kroneckerSymbol_of_odd (x y : AzNat) (hy : y.toNat % 2 = 1) :
    kroneckerSymbol x y = jacobiSym x.toNat y.toNat := by
  have h0 : padicValNat 2 y.toNat = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr hy)
  rw [kroneckerSymbol_eq, ite_eq_right (by omega), h0, pow_zero, one_mul, pow_zero, Nat.div_one]

end Azurite.AzNat
