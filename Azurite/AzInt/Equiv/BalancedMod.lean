/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.BalancedMod
public import Azurite.AzInt.Equiv.Add
public import Azurite.AzNat.Equiv.CompareDouble
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Sub
public import Azurite.AzNat.Equiv.Pow2
public import Mathlib.Data.Int.GCD

@[expose] public section

/-!
# Correctness of `balancedMod`

`toInt_balancedMod`: the value is `x % y` when `2 (x % y) ≤ y`, else `x % y - y`.  From it:
`balancedMod_modEq` (congruent to `x` modulo `y`), `balancedMod_bounds` (`-y < 2r ≤ y` for
`y ≠ 0`), and `eq_toInt_balancedMod` (those two properties determine it).  In Lean's own terms
it is `-Int.bmod (-x) y` (`toInt_balancedMod_eq_neg_bmod`): `Int.bmod` takes the other half,
`[-y/2, y/2)`, at a tie.
-/

namespace Azurite.AzNat

/-- **The value of `balancedMod`**: `x % y` when `2 (x % y) ≤ y`, else `x % y - y` (`x` for
`y = 0`). -/
theorem toInt_balancedMod (x y : AzNat) :
    (balancedMod x y).toInt = if 2 * (x.toNat % y.toNat) ≤ y.toNat
      then ((x.toNat % y.toNat : ℕ) : ℤ) else ((x.toNat % y.toNat : ℕ) : ℤ) - y.toNat := by
  unfold balancedMod
  by_cases hy : y.limbs.size = 0
  · have hy0 : y.toNat = 0 := (toNat_eq_zero_iff y).mpr hy
    simp only [hy, ↓reduceIte, AzInt.toInt_mkNorm_true, hy0, Nat.mod_zero]
    split_ifs with h
    · rfl
    · simp
  · have hyp : 0 < y.toNat := Nat.pos_of_ne_zero fun h => hy ((toNat_eq_zero_iff y).mp h)
    have hlt : x.toNat % y.toNat < y.toNat := Nat.mod_lt _ hyp
    simp only [hy, ↓reduceIte]
    rw [cmpDouble_eq_compare_toNat, toNat_mod]
    rcases lt_trichotomy y.toNat (2 * (x.toNat % y.toNat)) with h | h | h
    · rw [compare_lt_iff_lt.mpr h]
      have hne : y - x % y ≠ 0 := fun e => by
        have := congrArg toNat e
        rw [toNat_sub, toNat_mod, toNat_zero] at this; omega
      simp only [AzInt.toInt_mkNorm_false _ hne, toNat_sub, toNat_mod,
        show ¬ 2 * (x.toNat % y.toNat) ≤ y.toNat by omega, ↓reduceIte]
      push_cast [hlt.le]; ring
    · rw [compare_eq_iff_eq.mpr h]
      simp [AzInt.toInt_mkNorm_true, toNat_mod, h.symm.le]
    · rw [compare_gt_iff_gt.mpr h]
      simp [AzInt.toInt_mkNorm_true, toNat_mod, h.le]

/-- `balancedMod x y` is congruent to `x` modulo `y`. -/
theorem balancedMod_modEq (x y : AzNat) :
    (balancedMod x y).toInt ≡ x.toNat [ZMOD y.toNat] := by
  rw [toInt_balancedMod]
  have h : ((x.toNat % y.toNat : ℕ) : ℤ) ≡ x.toNat [ZMOD y.toNat] := by
    rw [Int.natCast_emod]; exact Int.mod_modEq _ _
  split_ifs
  · exact h
  · exact (Int.ModEq.sub_right _ h).trans (by
      simp [Int.ModEq])

/-- For `y ≠ 0`, `-y < 2 · balancedMod x y ≤ y`. -/
theorem balancedMod_bounds (x y : AzNat) (hy : y.toNat ≠ 0) :
    -(y.toNat : ℤ) < 2 * (balancedMod x y).toInt ∧ 2 * (balancedMod x y).toInt ≤ y.toNat := by
  have hlt : x.toNat % y.toNat < y.toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero hy)
  rw [toInt_balancedMod]
  split_ifs with h <;> omega

/-- Congruence to `x` modulo `y` and `-y < 2t ≤ y` determine `balancedMod x y`. -/
theorem eq_toInt_balancedMod (x y : AzNat) (t : ℤ) (hy : y.toNat ≠ 0)
    (hm : t ≡ x.toNat [ZMOD y.toNat]) (h1 : -(y.toNat : ℤ) < 2 * t) (h2 : 2 * t ≤ y.toNat) :
    t = (balancedMod x y).toInt := by
  obtain ⟨b1, b2⟩ := balancedMod_bounds x y hy
  have hd : (y.toNat : ℤ) ∣ t - (balancedMod x y).toInt :=
    ((balancedMod_modEq x y).trans hm.symm).dvd
  obtain ⟨k, hk⟩ := hd
  have hyp : (0 : ℤ) < y.toNat := by exact_mod_cast Nat.pos_of_ne_zero hy
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; linarith
  · nlinarith

/-- **`balancedMod` in Lean's terms**: `-Int.bmod (-x) y` (`Int.bmod` breaks the tie the other
way). -/
theorem toInt_balancedMod_eq_neg_bmod (x y : AzNat) :
    (balancedMod x y).toInt = -Int.bmod (-(x.toNat : ℤ)) y.toNat := by
  by_cases hy : y.toNat = 0
  · rw [toInt_balancedMod, hy]; simp
  · have hyp : 0 < y.toNat := Nat.pos_of_ne_zero hy
    have l1 := Int.le_bmod (x := -(x.toNat : ℤ)) hyp
    have l2 := Int.bmod_lt (x := -(x.toNat : ℤ)) hyp
    symm
    apply eq_toInt_balancedMod x y _ hy
    · have : Int.bmod (-(x.toNat : ℤ)) y.toNat ≡ -(x.toNat : ℤ) [ZMOD y.toNat] :=
        Int.bmod_emod
      simpa using this.neg
    · omega
    · omega

/-! ### Modulo `2^k` -/

/-- `balancedModPow2 n k`: `n mod 2^k`, minus `2^k` when it exceeds `2^(k−1)`. -/
theorem toInt_balancedModPow2 (n : AzNat) (k : ℕ) :
    (balancedModPow2 n k).toInt = if 2 * (n.toNat % 2 ^ k) ≤ 2 ^ k
      then ((n.toNat % 2 ^ k : ℕ) : ℤ) else ((n.toNat % 2 ^ k : ℕ) : ℤ) - 2 ^ k := by
  rw [balancedModPow2, toInt_balancedMod, toNat_pow2]; push_cast; rfl

/-- **`balancedModPow2` is congruent to `n` modulo `2^k`.** -/
theorem balancedModPow2_modEq (n : AzNat) (k : ℕ) :
    (balancedModPow2 n k).toInt ≡ n.toNat [ZMOD 2 ^ k] := by
  have := balancedMod_modEq n (AzNat.pow2 k)
  rwa [toNat_pow2, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **`balancedModPow2` lies in `(−2^(k−1), 2^(k−1)]`**: `−2^k < 2r ≤ 2^k`. -/
theorem balancedModPow2_bounds (n : AzNat) (k : ℕ) :
    -(2 ^ k : ℤ) < 2 * (balancedModPow2 n k).toInt ∧ 2 * (balancedModPow2 n k).toInt ≤ 2 ^ k := by
  have := balancedMod_bounds n (AzNat.pow2 k) (by rw [toNat_pow2]; positivity)
  rwa [toNat_pow2, Nat.cast_pow, Nat.cast_ofNat] at this

/-- `balancedModPow2 n 0 = 0`. -/
theorem balancedModPow2_zero (n : AzNat) : (balancedModPow2 n 0).toInt = 0 := by
  rw [toInt_balancedModPow2]; simp [Nat.mod_one]

/-- Congruence and the bounds determine `balancedModPow2 n k`. -/
theorem eq_toInt_balancedModPow2 (n : AzNat) (k : ℕ) (t : ℤ) (hm : t ≡ n.toNat [ZMOD 2 ^ k])
    (h1 : -(2 ^ k : ℤ) < 2 * t) (h2 : 2 * t ≤ 2 ^ k) : t = (balancedModPow2 n k).toInt := by
  apply eq_toInt_balancedMod n (AzNat.pow2 k) t (by rw [toNat_pow2]; positivity)
  all_goals rw [toNat_pow2]; push_cast
  · exact hm
  · exact h1
  · exact h2

end Azurite.AzNat
