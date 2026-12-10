/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.HammingDistance
public import Azurite.AzNat.Equiv.Bitwise
public import Azurite.AzNat.Equiv.CountOnes
public import Azurite.AzNat.Equiv.ShiftRight
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Correctness of `hammingDistance`

`hammingDistance_eq`: the number of ones of `a.toNat ^^^ b.toNat`; also
`hammingDistance_eq_countOnes_xor`, `hammingDistance_comm`, `hammingDistance_eq_zero_iff`.
-/

namespace Azurite.AzNat

lemma hammingDistanceLoop_eq (a b : AzNat) (i k acc : Nat) :
    hammingDistanceLoop a b i k acc =
      ((List.range' i k).map fun j => a.limbs.getD j 0 ^^^ b.limbs.getD j 0).foldl
        (fun acc x => acc + countOnesLimb x) acc := by
  induction k generalizing i acc with
  | zero => rfl
  | succ k ih => rw [hammingDistanceLoop, ih, List.range'_succ, List.map_cons, List.foldl_cons]

lemma zipLimbs_xor_toList (a b : AzNat) (n : Nat) :
    (zipLimbs (· ^^^ ·) n a b).toList =
      (List.range' 0 n).map fun j => a.limbs.getD j 0 ^^^ b.limbs.getD j 0 := by
  apply List.ext_getElem
  · simp [zipLimbs]
  · intro j h1 h2
    simp [zipLimbs]

theorem hammingDistance_eq_countOnes_xor (a b : AzNat) :
    hammingDistance a b = (a ^^^ b).countOnes := by
  rw [countOnes_eq, toNat_xor', ← toNat_xor, xor, toNat_ofLimbs, hammingDistance,
    hammingDistanceLoop_eq, ← zipLimbs_xor_toList, foldl_countOnesLimb,
    Nat.zero_add]

/-- `hammingDistance a b` is the number of ones of `a ^^^ b`. -/
theorem hammingDistance_eq (a b : AzNat) :
    hammingDistance a b = (a.toNat ^^^ b.toNat).bits.count true := by
  rw [hammingDistance_eq_countOnes_xor, countOnes_eq, toNat_xor']

theorem hammingDistance_comm (a b : AzNat) : hammingDistance a b = hammingDistance b a := by
  rw [hammingDistance_eq, hammingDistance_eq, Nat.xor_comm]

theorem hammingDistance_eq_zero_iff (a b : AzNat) : hammingDistance a b = 0 ↔ a = b := by
  rw [hammingDistance_eq, List.count_eq_zero]
  constructor
  · intro h
    apply toNat_injective
    apply Nat.eq_of_testBit_eq
    intro j
    have hj : (a.toNat ^^^ b.toNat).testBit j = false := by
      rw [Nat.testBit_eq_inth]
      rcases Nat.lt_or_ge j (a.toNat ^^^ b.toNat).bits.length with hl | hl
      · rw [List.getI_eq_getElem _ hl]
        cases hb : (a.toNat ^^^ b.toNat).bits[j]
        · rfl
        · exact absurd (hb ▸ List.getElem_mem hl) h
      · exact List.getI_eq_default _ hl
    rw [Nat.testBit_xor] at hj
    cases ha : a.toNat.testBit j <;> cases hb' : b.toNat.testBit j <;> simp_all
  · rintro rfl
    simp

end Azurite.AzNat
