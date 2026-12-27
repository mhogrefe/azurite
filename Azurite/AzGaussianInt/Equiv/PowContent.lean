/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
module

public import Azurite.AzGaussianInt.Equiv.Root

@[expose] public section

/-!
# The content of a power of a Gaussian integer

The content of `z = a + bi` is `gcd(a, b)`.  A primitive number (content `1`) has an odd norm, or it is `1 + i` times a
primitive number with an odd norm (`Primitive.odd_or_onePlusI`), since `(1 + i)² = 2i`.  So the content of `zⁿ` is the `n`-th
power of the content of `z`, times `1` or `2^⌊n/2⌋` (`pow_content`).  This is what decides the denominator of a power of a
Gaussian rational (`AzGaussianRat/Equiv/Root.lean`).
-/

namespace Azurite.AzGaussianInt

open AbsSquared

theorem natCast_dvd_parts {g : ℕ} {z : AzGaussianInt} (h : ((g : ℕ) : AzGaussianInt) ∣ z) :
    (g : ℤ) ∣ z.re.toInt ∧ (g : ℤ) ∣ z.im.toInt := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨⟨y.re.toInt, ?_⟩, ⟨y.im.toInt, ?_⟩⟩
  · rw [mul_re_toInt, natCast_re_toInt, natCast_im_toInt, zero_mul, sub_zero]
  · rw [mul_im_toInt, natCast_re_toInt, natCast_im_toInt, zero_mul, add_zero]

/-- A natural number that divides a primitive number is `1`. -/
theorem Primitive.eq_one_of_natCast_dvd {P : AzGaussianInt} (hP : Primitive P) {g : ℕ}
    (h : ((g : ℕ) : AzGaussianInt) ∣ P) : g = 1 := by
  obtain ⟨h1, h2⟩ := natCast_dvd_parts h
  have := Int.dvd_coe_gcd h1 h2
  unfold Primitive at hP
  rw [hP] at this
  exact Nat.dvd_one.mp (by exact_mod_cast this)

/-- A divisor of a primitive number is primitive. -/
theorem Primitive.of_dvd {P x : AzGaussianInt} (hP : Primitive P) (h : x ∣ P) : Primitive x :=
  hP.eq_one_of_natCast_dvd ((natCast_gcd_dvd x).trans h)

/-- A unit multiple of a primitive number is primitive. -/
theorem primitive_mulIPow {P : AzGaussianInt} (hP : Primitive P) (k : ℕ) : Primitive (mulIPow P k) := by
  refine Primitive.of_dvd (P := mulIPow (mulIPow P k) (3 * k)) ?_ ⟨i ^ (3 * k), (mulIPow_eq _ _).trans (mul_comm _ _)⟩
  rw [mulIPow_mulIPow, mulIPow_congr P (show (k + 3 * k) % 4 = 0 % 4 by omega)]
  exact hP

/-- **`(1 + i) X` is primitive** for a primitive `X` with an odd norm. -/
theorem Primitive.onePlusI_mul {X : AzGaussianInt} (hX : Primitive X) (ho : Odd (absSquared X).toNat) :
    Primitive (onePlusI * X) := by
  rw [odd_absSquared_iff] at ho
  unfold Primitive at hX ⊢
  rw [mul_re_toInt, mul_im_toInt, onePlusI_re, onePlusI_im, one_mul, one_mul]
  set x := X.re.toInt
  set y := X.im.toInt
  have h1 := Int.gcd_dvd_left (x - y) (y + x)
  have h2 := Int.gcd_dvd_right (x - y) (y + x)
  set d := Int.gcd (x - y) (y + x)
  have hx : (d : ℤ) ∣ 2 * x := by
    have := dvd_add h1 h2
    rwa [show x - y + (y + x) = 2 * x by ring] at this
  have hy : (d : ℤ) ∣ 2 * y := by
    have := dvd_sub h2 h1
    rwa [show y + x - (x - y) = 2 * y by ring] at this
  have h3 := Int.dvd_coe_gcd hx hy
  rw [Int.gcd_mul_left, hX] at h3
  have h4 : d ∣ 2 := by exact_mod_cast h3
  rcases (Nat.dvd_prime Nat.prime_two).mp h4 with h5 | h5
  · exact h5
  · exfalso
    rw [h5] at h2
    have he : Even (y + x) := (even_iff_two_dvd).mpr (by exact_mod_cast h2)
    rw [Int.even_add] at he
    rw [Int.odd_add, Int.odd_mul, Int.even_mul] at ho
    rcases Int.even_or_odd x with hxe | hxo
    · exact (Int.not_even_iff_odd.mpr (ho.mpr (Or.inl (he.mpr hxe)) |>.1)) hxe
    · have hyo : Odd y := Int.not_even_iff_odd.mp fun hye => (Int.not_even_iff_odd.mpr hxo) (he.mp hye)
      exact (Int.not_even_iff_odd.mpr hyo) ((ho.mp ⟨hxo, hxo⟩).elim id id)

/-- **A primitive number has an odd norm, or is `1 + i` times a primitive number with an odd norm.** -/
theorem Primitive.odd_or_onePlusI {P : AzGaussianInt} (hP : Primitive P) :
    Odd (absSquared P).toNat ∨ ∃ P₀, P = onePlusI * P₀ ∧ Primitive P₀ ∧ Odd (absSquared P₀).toNat := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    have h : Int.gcd (0 : AzGaussianInt).re.toInt (0 : AzGaussianInt).im.toInt = 1 := hP
    rw [show (0 : AzGaussianInt).re.toInt = 0 from AzInt.toInt_zero,
      show (0 : AzGaussianInt).im.toInt = 0 from AzInt.toInt_zero] at h
    exact absurd h (by decide)
  obtain ⟨h1, h2⟩ := removeOnePlusI_spec hP0
  set e := (removeOnePlusI P).2
  set x := (removeOnePlusI P).1
  rcases Nat.lt_or_ge e 2 with he | he
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · left
      rw [h1, h0, pow_zero, one_mul]; exact h2
    · right
      have he1 : e = 1 := by omega
      rw [he1, pow_one] at h1
      exact ⟨x, h1, hP.of_dvd ⟨onePlusI, by rw [h1, mul_comm]⟩, h2⟩
  · exfalso
    have hd : ((2 : ℕ) : AzGaussianInt) ∣ P := by
      refine ⟨i * onePlusI ^ (e - 2) * x, ?_⟩
      conv_lhs => rw [h1, show e = 2 + (e - 2) by omega, pow_add, sq, onePlusI_sq]
      ring
    exact absurd (hP.eq_one_of_natCast_dvd hd) (by decide)

/-- **A nonzero number is its content times a primitive number.** -/
theorem exists_primitive {R : AzGaussianInt} (hR : R ≠ 0) :
    Int.gcd R.re.toInt R.im.toInt ≠ 0 ∧
      ∃ Q, R = ((Int.gcd R.re.toInt R.im.toInt : ℕ) : AzGaussianInt) * Q ∧ Primitive Q := by
  obtain ⟨c0, hRc, hP⟩ := contentAndPrimitivePart_spec hR
  have hc : Int.gcd R.re.toInt R.im.toInt = (contentAndPrimitivePart R).1.toNat := by
    have h1 := congrArg (fun z : AzGaussianInt => z.re.toInt) hRc
    have h2 := congrArg (fun z : AzGaussianInt => z.im.toInt) hRc
    simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt, zero_mul, sub_zero, add_zero] at h1 h2
    rw [h1, h2, Int.gcd_mul_left, hP, mul_one, Int.natAbs_natCast]
  rw [hc]
  exact ⟨c0, _, hRc, hP⟩

/-- **The content of a power**: `Rⁿ = cⁿ 2^h Q` with the content `c` of `R`, a primitive `Q`, and `h = 0` or `h = ⌊n/2⌋`. -/
theorem pow_content {R : AzGaussianInt} (hR : R ≠ 0) (n : ℕ) :
    ∃ h Q, R ^ n = (((Int.gcd R.re.toInt R.im.toInt) ^ n * 2 ^ h : ℕ) : AzGaussianInt) * Q ∧ Primitive Q ∧
      (h = 0 ∨ h = n / 2) := by
  obtain ⟨c0, hRc, hP⟩ := contentAndPrimitivePart_spec hR
  set c := (contentAndPrimitivePart R).1.toNat
  set P := (contentAndPrimitivePart R).2
  have hc : Int.gcd R.re.toInt R.im.toInt = c := by
    have h1 := congrArg (fun z : AzGaussianInt => z.re.toInt) hRc
    have h2 := congrArg (fun z : AzGaussianInt => z.im.toInt) hRc
    simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt, zero_mul, sub_zero, add_zero] at h1 h2
    rw [h1, h2, Int.gcd_mul_left, hP, mul_one, Int.natAbs_natCast]
  rw [hc]
  rcases hP.odd_or_onePlusI with ho | ⟨P₀, hP₀, hp, ho⟩
  · refine ⟨0, P ^ n, ?_, primitive_pow (isCoprime_conj hP ho) n, Or.inl rfl⟩
    conv_lhs => rw [hRc, mul_pow]
    push_cast; ring
  · have hπ : onePlusI ^ n = ((2 ^ (n / 2) : ℕ) : AzGaussianInt) * i ^ (n / 2) * onePlusI ^ (n % 2) := by
      conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, onePlusI_pow_two_mul]
    have hpn : Primitive (P₀ ^ n) := primitive_pow (isCoprime_conj hp ho) n
    refine ⟨n / 2, mulIPow (onePlusI ^ (n % 2) * P₀ ^ n) (n / 2), ?_, primitive_mulIPow ?_ _, Or.inr rfl⟩
    · conv_lhs => rw [hRc, mul_pow, hP₀, mul_pow, hπ]
      rw [mulIPow_eq]
      push_cast; ring
    · rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · rw [h0, pow_zero, one_mul]; exact hpn
      · rw [h1, pow_one]
        exact hpn.onePlusI_mul (by rw [absSquared_pow]; exact ho.pow)

end Azurite.AzGaussianInt
