/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.MulShrRound
public import Azurite.AzNat.Equiv.ShiftRightRound
public import Azurite.AzNat.Equiv.IsMultipleOfPow2
public import Azurite.AzNat.Equiv.TestBit
public import Azurite.AzNat.Equiv.Parity
public import Azurite.AzNat.Equiv.ModPow2
public import Azurite.AzNat.Equiv.Size
public import Azurite.AzNat.Equiv.Mul.ShortProduct
public import Azurite.AzNat.Equiv.Mul.Dispatch

@[expose] public section

/-!
# Correctness of `mulShrRound`

`mulShrRound_eq`: `mulShrRound a b k mode = (a * b).shiftRightRound mode k`, so the value is
`a · b / 2^k` rounded in `mode` (`toNat_mulShrRound`) and the `Ordering` compares it with that
quotient (`snd_mulShrRound`).  The short-product branch rests on `shiftRightRound_of_cell`
(values strictly between the same two half-integers round alike, `cellRound`),
`roundingSafe_spec` and MCA Theorem 3.5 (`mulHigh_spec`).
-/

namespace Azurite.AzNat

open Azurite.RoundingTarget

/-- The rounding of any value strictly between `j/2` and `(j+1)/2`. -/
def cellRound (mode : RoundingMode) (j : Nat) : Nat × Ordering :=
  match mode with
  | .Floor | .Down => (j / 2, .lt)
  | .Ceiling | .Up => (j / 2 + 1, .gt)
  | .Nearest => if j % 2 = 1 then (j / 2 + 1, .gt) else (j / 2, .lt)

/-- Every value strictly between `j/2` and `(j+1)/2` rounds the same way: `X / 2^sh` with
`j 2^(sh-1) < X < (j+1) 2^(sh-1)` rounds to `cellRound mode j`. -/
theorem shiftRightRound_of_cell (X : AzNat) (mode : RoundingMode) (sh j : Nat) (hsh : 1 ≤ sh)
    (h1 : j * 2 ^ (sh - 1) < X.toNat) (h2 : X.toNat < (j + 1) * 2 ^ (sh - 1)) :
    ((X.shiftRightRound mode sh).1.toNat, (X.shiftRightRound mode sh).2) = cellRound mode j := by
  have hp : 0 < 2 ^ (sh - 1) := Nat.two_pow_pos _
  have hq : X.toNat / 2 ^ (sh - 1) = j :=
    Nat.div_eq_of_lt_le h1.le (by rw [Nat.add_mul]; nlinarith)
  have hsh2 : (2 : Nat) ^ sh = 2 ^ (sh - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hdiv : X.toNat / 2 ^ sh = j / 2 := by
    rw [hsh2, ← Nat.div_div_eq_div_mul, hq]
  have hnd1 : ¬ 2 ^ (sh - 1) ∣ X.toNat := by
    rintro ⟨c, hc⟩
    rw [hc] at h1 h2
    have : j < c := by nlinarith
    have : c < j + 1 := by nlinarith
    omega
  have hnd : ¬ 2 ^ sh ∣ X.toNat :=
    fun h => hnd1 (Nat.dvd_trans (by rw [hsh2]; exact Nat.dvd_mul_right _ _) h)
  have hbit : X.testBit (sh - 1) = decide (j % 2 = 1) := by
    rw [testBit_eq_toNat_testBit, Nat.testBit_eq_decide_div_mod_eq, hq]
  have hm1 : X.isMultipleOfPow2 (sh - 1) = false := by
    rw [isMultipleOfPow2_eq]; simpa using hnd1
  have hm : X.isMultipleOfPow2 sh = false := by
    rw [isMultipleOfPow2_eq]; simpa using hnd
  have hs : (X.shiftRight sh).toNat = j / 2 := by rw [toNat_shiftRight, hdiv]
  have hs1 : ((X.shiftRight sh).addUInt64 1).toNat = j / 2 + 1 := by
    rw [toNat_addUInt64, hs]; rfl
  have hsh0 : ¬ sh = 0 := by omega
  rw [shiftRightRound_fst, shiftRightRound_snd]
  cases mode <;> simp only [cellRound, hm, hm1, hbit, hsh0, Bool.false_eq_true, ↓reduceIte, hs, hs1]
  by_cases hj : j % 2 = 1 <;> simp [hj, hs, hs1]

/-- What `roundingSafe` gives: `C` and `C + E` lie strictly between consecutive multiples of
`2^t`. -/
theorem roundingSafe_spec {C : AzNat} {E t : Nat} (h : roundingSafe C E t = true) :
    (C.toNat / 2 ^ t) * 2 ^ t < C.toNat ∧ C.toNat + E < (C.toNat / 2 ^ t + 1) * 2 ^ t := by
  unfold roundingSafe at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨hr, hs⟩ := h
  have hr' : C.toNat % 2 ^ t ≠ 0 := by
    rw [← toNat_modPow2]; exact fun h0 => hr ((toNat_eq_zero_iff _).mp h0)
  rw [← size_toNat, Nat.size_le, toNat_add, toNat_ofNat, toNat_modPow2] at hs
  have hdm := Nat.div_add_mod C.toNat (2 ^ t)
  constructor
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

/-- **Correctness of `mulShrRound`**: it is `(a * b).shiftRightRound mode k`, value and
`Ordering`. -/
theorem mulShrRound_eq (a b : AzNat) (k : Nat) (mode : RoundingMode) :
    mulShrRound a b k mode = (a * b).shiftRightRound mode k := by
  unfold mulShrRound
  dsimp only
  set n := max a.limbs.size b.limbs.size with hn
  split_ifs with hc hs
  · obtain ⟨hbase, hk⟩ := hc
    set C := mulHigh shortProductBase a b n with hC
    have hA : a.toNat < 2 ^ (64 * n) :=
      lt_of_lt_of_le (toNat_lt_pow a) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hB : b.toNat < 2 ^ (64 * n) :=
      lt_of_lt_of_le (toNat_lt_pow b) (Nat.pow_le_pow_right (by norm_num) (by omega))
    obtain ⟨hlo, hhi⟩ := mulHigh_spec shortProductBase (by decide) a b n hA hB
    rw [← hC] at hlo hhi
    set s := k - 64 * n with hs_def
    obtain ⟨hc1, hc2⟩ := roundingSafe_spec hs
    set t := s - 1 with ht
    set j := C.toNat / 2 ^ t with hj
    have hk1 : 2 ^ (k - 1) = 2 ^ t * 2 ^ (64 * n) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hP1 : j * 2 ^ (k - 1) < (a * b).toNat := by
      rw [toNat_mul, hk1, ← Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc1 (Nat.two_pow_pos _)) hlo
    have hP2 : (a * b).toNat < (j + 1) * 2 ^ (k - 1) := by
      rw [toNat_mul, hk1, ← Nat.mul_assoc]
      refine lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ ?_)
      omega
    have e1 := shiftRightRound_of_cell (a * b) mode k j (by omega) hP1 hP2
    have e2 := shiftRightRound_of_cell C mode s j (by omega)
      (by rw [show s - 1 = t from rfl]; exact hc1) (by rw [show s - 1 = t from rfl]; omega)
    rw [← e2] at e1
    simp only [Prod.mk.injEq] at e1
    exact Prod.ext (toNat_injective e1.1.symm) e1.2.symm
  · rfl
  · rfl

/-- The value of `mulShrRound`: `a · b / 2^k` rounded in `mode`. -/
theorem toNat_mulShrRound (a b : AzNat) (k : Nat) (mode : RoundingMode) :
    (((mulShrRound a b k mode).1).toNat : EReal) =
      (round natBotSet mode
        (((a.toNat * b.toNat : ℕ) : ℝ) / ((2 : ℝ) ^ k))).val := by
  rw [mulShrRound_eq, AzNat.toNat_shiftRightRound, toNat_mul]

/-- The `Ordering` of `mulShrRound`: the rounded value against `a · b / 2^k`. -/
theorem snd_mulShrRound (a b : AzNat) (k : Nat) (mode : RoundingMode) :
    (mulShrRound a b k mode).2 =
      Ord.compare ((((mulShrRound a b k mode).1.toNat : ℕ) : ℝ))
        (((a.toNat * b.toNat : ℕ) : ℝ) / 2 ^ k) := by
  rw [mulShrRound_eq, AzNat.snd_shiftRightRound, toNat_mul]

end Azurite.AzNat
