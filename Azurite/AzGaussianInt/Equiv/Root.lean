/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Root
public import Azurite.AzGaussianInt.Equiv.Div
public import Azurite.AzNat.Equiv.TrailingZeros
public import Azurite.AzNat.Equiv.PerfectPower
public import Azurite.AzNat.Equiv.Gcd
public import Azurite.AzInt.Equiv.ShiftLeft
public import Azurite.AzInt.Equiv.ShiftRight

@[expose] public section

/-!
# Specifications of the roots of Gaussian integers

* `onePlusI_pow_mul_unique`: a decomposition `z = (1 + i)^e x` with an odd norm of `x` determines `e` and `x`.
* `mulOnePlusIPow_eq`: `mulOnePlusIPow w e = (1 + i)^e w`.

The specifications of `removeOnePlusI`, `contentAndPrimitivePart`, `oddRoot`, `checkedRoot` and `checkedRoots` are not proved
yet.
-/

namespace Azurite.AzGaussianInt

/-! ### Parts of some numbers -/

theorem natCast_re_toInt (n : ℕ) : ((n : AzGaussianInt)).re.toInt = n := by
  simp

theorem natCast_im_toInt (n : ℕ) : ((n : AzGaussianInt)).im.toInt = 0 := by
  simp

theorem i_re : (i : AzGaussianInt).re.toInt = 0 := AzInt.toInt_zero
theorem i_im : (i : AzGaussianInt).im.toInt = 1 := AzInt.toInt_one
theorem onePlusI_re : onePlusI.re.toInt = 1 := AzInt.toInt_one
theorem onePlusI_im : onePlusI.im.toInt = 1 := AzInt.toInt_one

/-- `(1 + i)² = 2i`. -/
theorem onePlusI_sq : onePlusI * onePlusI = ((2 : ℕ) : AzGaussianInt) * i := by
  apply ext_toInt <;>
    simp only [mul_re_toInt, mul_im_toInt, onePlusI_re, onePlusI_im, natCast_re_toInt, natCast_im_toInt, i_re, i_im] <;>
    norm_num

theorem onePlusI_pow_two_mul (s : ℕ) : onePlusI ^ (2 * s) = ((2 ^ s : ℕ) : AzGaussianInt) * i ^ s := by
  rw [pow_mul, sq, onePlusI_sq, mul_pow, Nat.cast_pow]

theorem i_pow_mod (k : ℕ) : (i : AzGaussianInt) ^ k = i ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, i_pow_four, one_pow, one_mul]

theorem norm_onePlusI : (absSquared onePlusI).toNat = 2 := by
  have h := normInt onePlusI
  rw [onePlusI_re, onePlusI_im] at h
  exact_mod_cast h

theorem absSquared_pow (z : AzGaussianInt) (n : ℕ) : (absSquared (z ^ n)).toNat = (absSquared z).toNat ^ n := by
  induction n with
  | zero =>
    have h := normInt 1
    rw [show (1 : AzGaussianInt).re.toInt = 1 from AzInt.toInt_one,
      show (1 : AzGaussianInt).im.toInt = 0 from AzInt.toInt_zero] at h
    rw [pow_zero, pow_zero]
    exact_mod_cast h
  | succ n ih => rw [pow_succ, absSquared_mul, ih, pow_succ]

theorem absSquared_mulIPow (z : AzGaussianInt) (k : ℕ) : (absSquared (mulIPow z k)).toNat = (absSquared z).toNat := by
  have : ((absSquared (mulIPow z k)).toNat : ℤ) = (absSquared z).toNat := by
    rw [normInt, normInt]
    rcases mulIPow_cases z k with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      simp only [mulI_re, mulI_im, divI_re, divI_im, neg_re_toInt, neg_im_toInt] <;> ring
  exact_mod_cast this

/-- The norm of `(1 + i)^e x`. -/
theorem norm_onePlusI_pow_mul (e : ℕ) (x : AzGaussianInt) :
    (absSquared (onePlusI ^ e * x)).toNat = 2 ^ e * (absSquared x).toNat := by
  rw [absSquared_mul, absSquared_pow, norm_onePlusI]

/-- **The decomposition is unique.** -/
theorem onePlusI_pow_mul_unique {e e' : ℕ} {x x' : AzGaussianInt} (h : onePlusI ^ e * x = onePlusI ^ e' * x')
    (hx : Odd (absSquared x).toNat) (hx' : Odd (absSquared x').toNat) : e = e' ∧ x = x' := by
  have hn : 2 ^ e * (absSquared x).toNat = 2 ^ e' * (absSquared x').toNat := by
    rw [← norm_onePlusI_pow_mul, ← norm_onePlusI_pow_mul, h]
  have key : ∀ {a b c d : ℕ}, 2 ^ a * c = 2 ^ b * d → Odd c → Odd d → a ≤ b := by
    intro a b c d h hc hd
    by_contra hlt
    obtain ⟨t, rfl⟩ : ∃ t, a = b + (t + 1) := ⟨a - b - 1, by omega⟩
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rw [← h2, pow_succ] at hd
    exact absurd hd (by simp [Nat.odd_iff, Nat.mul_assoc, Nat.mul_mod])
  have he : e = e' := le_antisymm (key hn hx hx') (key hn.symm hx' hx)
  subst he
  have hp : onePlusI ^ e ≠ 0 := pow_ne_zero _ (by decide)
  exact ⟨rfl, mul_left_cancel₀ hp h⟩

/-- `(1 + i)^e w`. -/
theorem mulOnePlusIPow_eq (w : AzGaussianInt) (e : ℕ) : mulOnePlusIPow w e = onePlusI ^ e * w := by
  have h2 : (⟨w.re <<< (e / 2), w.im <<< (e / 2)⟩ : AzGaussianInt) = ((2 ^ (e / 2) : ℕ) : AzGaussianInt) * w := by
    apply ext_toInt <;>
      simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt, AzInt.toInt_hShiftLeft] <;>
      push_cast <;> ring
  have hu : mulIPow (⟨w.re <<< (e / 2), w.im <<< (e / 2)⟩ : AzGaussianInt) (e / 2) = onePlusI ^ (2 * (e / 2)) * w := by
    rw [mulIPow_eq, h2, onePlusI_pow_two_mul]; ring
  unfold mulOnePlusIPow
  dsimp only
  rw [hu]
  split_ifs with ho
  · have he : e = 2 * (e / 2) + 1 := by omega
    conv_rhs => rw [he, pow_succ, mul_assoc, mul_comm onePlusI, ← mul_assoc]
    generalize onePlusI ^ (2 * (e / 2)) * w = u
    apply ext_toInt
    · show (AzInt.sub _ _).toInt = _
      rw [mul_re_toInt, onePlusI_re, onePlusI_im]
      exact (AzInt.toInt_sub _ _).trans (by ring)
    · show (AzInt.add _ _).toInt = _
      rw [mul_im_toInt, onePlusI_re, onePlusI_im]
      exact (AzInt.toInt_add _ _).trans (by ring)
  · have he : e = 2 * (e / 2) := by omega
    rw [← he]

end Azurite.AzGaussianInt
