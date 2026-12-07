/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Pow
public import Azurite.AzGaussianRat.Equiv.Arith
public import Azurite.AzNat.Equiv.Pow

@[expose] public section

/-!
# Powers of Gaussian rationals agree with Mathlib

`toGaussianRat_pow : (pow z k).toGaussianRat = z.toGaussianRat ^ k` and
`toGaussianRat_powNeg : (powNeg z k).toGaussianRat = z.toGaussianRat⁻¹ ^ k`, hence
`toGaussianRat_zpow` for integer exponents.

The proofs go through `gaussianIntVal n = a + bω`, the value of a Gaussian integer `n = a + bi`
in `ℚ(i)`, which is multiplicative (`gaussianIntVal_mul`), so that it commutes with the
sliding-window power (`gaussianIntVal_pow`). The value of `ofNumDen n d` times `d` is
`gaussianIntVal n` (`toGaussianRat_ofNumDen_mul`), and the denominator is then cancelled.
-/

namespace Azurite.AzGaussianRat

/-- The value `a + bω` in `ℚ(i)` of a Gaussian integer `a + bi`. -/
def gaussianIntVal (n : AzGaussianInt) : GaussianRat := ⟨(n.re.toInt : ℚ), (n.im.toInt : ℚ)⟩

theorem gaussianIntVal_one : gaussianIntVal 1 = 1 := by
  ext
  · show ((1 : AzInt).toInt : ℚ) = 1; simp
  · show ((0 : AzInt).toInt : ℚ) = 0; simp

theorem gaussianIntVal_mul (n m : AzGaussianInt) :
    gaussianIntVal (n * m) = gaussianIntVal n * gaussianIntVal m := by
  ext
  · simp only [gaussianIntVal, toInt_mul_re, QuadraticAlgebra.re_mul]
    push_cast; ring
  · simp only [gaussianIntVal, toInt_mul_im, QuadraticAlgebra.im_mul]
    push_cast; ring

theorem gaussianIntVal_pow (n : AzGaussianInt) (k : ℕ) :
    gaussianIntVal (n.pow k) = gaussianIntVal n ^ k :=
  map_slidingWindowPow gaussianIntVal gaussianIntVal_one gaussianIntVal_mul n k

theorem gaussianIntVal_conj (n : AzGaussianInt) :
    gaussianIntVal n.conj = star (gaussianIntVal n) := by
  ext <;> simp [gaussianIntVal, AzInt.toInt_neg]

theorem gaussianIntVal_scaleNum (n : AzGaussianInt) (c : AzNat) :
    gaussianIntVal (scaleNum n c) = gaussianIntVal n * (c.toNat : GaussianRat) := by
  ext <;> simp [gaussianIntVal, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]

/-- `n · conj n = |n|²` in `ℚ(i)`. -/
theorem gaussianIntVal_mul_star (n : AzGaussianInt) :
    gaussianIntVal n * star (gaussianIntVal n)
      = ((AbsSquared.absSquared n).toNat : GaussianRat) := by
  ext
  · simp only [gaussianIntVal, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.re_natCast, absSquared_cast]
    ring
  · simp only [gaussianIntVal, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.im_natCast]
    ring

theorem natCast_ne_zero_gaussianRat {n : ℕ} (h : n ≠ 0) : (n : GaussianRat) ≠ 0 := fun h' => by
  have := congrArg QuadraticAlgebra.re h'
  rw [QuadraticAlgebra.re_natCast] at this
  exact h (by exact_mod_cast this)

/-- **The value of `ofNumDen n d`, times `d`, is `n`.** -/
theorem toGaussianRat_ofNumDen_mul (n : AzGaussianInt) {d : AzNat} (hd : d ≠ 0) :
    (ofNumDen n d).toGaussianRat * (d.toNat : GaussianRat) = gaussianIntVal n := by
  have hd' : (d.toNat : ℚ) ≠ 0 := by exact_mod_cast toNat_ne_zero_of_ne hd
  rw [toGaussianRat_ofNumDen _ _ hd]
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      gaussianIntVal]
    field_simp
    ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      gaussianIntVal]
    field_simp
    ring

theorem toGaussianRat_mul_den (z : AzGaussianRat) :
    z.toGaussianRat * (z.den.toNat : GaussianRat) = gaussianIntVal z.num := by
  have hd' : (z.den.toNat : ℚ) ≠ 0 := by exact_mod_cast z.den_toNat_ne_zero
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      toGaussianRat_re, toGaussianRat_im, gaussianIntVal]
    field_simp
    ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      toGaussianRat_re, toGaussianRat_im, gaussianIntVal]
    field_simp
    ring

theorem pow_ne_zero_azNat {d : AzNat} (hd : d ≠ 0) (k : ℕ) : d.pow k ≠ 0 :=
  ne_zero_of_toNat_ne (by rw [AzNat.toNat_pow]; exact pow_ne_zero _ (toNat_ne_zero_of_ne hd))

/-- **`pow z k = zᵏ`.** -/
theorem toGaussianRat_pow (z : AzGaussianRat) (k : ℕ) :
    (pow z k).toGaussianRat = z.toGaussianRat ^ k := by
  have hd := pow_ne_zero_azNat z.den_nz k
  have hD : (z.den.toNat : GaussianRat) ^ k ≠ 0 :=
    pow_ne_zero _ (natCast_ne_zero_gaussianRat z.den_toNat_ne_zero)
  have h := toGaussianRat_ofNumDen_mul (z.num.pow k) hd
  rw [gaussianIntVal_pow, ← toGaussianRat_mul_den, mul_pow, AzNat.toNat_pow, Nat.cast_pow] at h
  exact mul_right_cancel₀ hD h

theorem toGaussianRat_eq_zero_of_absSquared {z : AzGaussianRat}
    (h : AbsSquared.absSquared z.num = 0) : z.toGaussianRat = 0 := by
  have hv : gaussianIntVal z.num = 0 := by
    have hc := absSquared_cast z.num
    rw [h, AzNat.toNat_zero, Nat.cast_zero] at hc
    have ha : (z.num.re.toInt : ℚ) = 0 := by
      nlinarith [mul_self_nonneg (z.num.re.toInt : ℚ), mul_self_nonneg (z.num.im.toInt : ℚ)]
    have hb : (z.num.im.toInt : ℚ) = 0 := by
      nlinarith [mul_self_nonneg (z.num.re.toInt : ℚ), mul_self_nonneg (z.num.im.toInt : ℚ)]
    ext
    · exact ha
    · exact hb
  have h2 := toGaussianRat_mul_den z
  rw [hv] at h2
  exact (mul_eq_zero.mp h2).resolve_right (natCast_ne_zero_gaussianRat z.den_toNat_ne_zero)

/-- **`powNeg z k = z⁻ᵏ`.** -/
theorem toGaussianRat_powNeg (z : AzGaussianRat) (k : ℕ) :
    (powNeg z k).toGaussianRat = z.toGaussianRat⁻¹ ^ k := by
  set N := AbsSquared.absSquared z.num with hN
  by_cases hN0 : N = 0
  · by_cases hk : k = 0
    · subst hk
      have h1 : N.pow 0 ≠ 0 := ne_zero_of_toNat_ne (by rw [AzNat.toNat_pow, pow_zero]; omega)
      have h := toGaussianRat_ofNumDen_mul (scaleNum (z.num.conj.pow 0) (z.den.pow 0)) h1
      rw [gaussianIntVal_scaleNum, gaussianIntVal_pow, AzNat.toNat_pow, AzNat.toNat_pow, pow_zero,
        pow_zero, pow_zero, Nat.cast_one, mul_one, mul_one] at h
      unfold powNeg
      rw [← hN, h, pow_zero]
    · have h0 : N.pow k = 0 := AzNat.toNat_injective (by
        rw [AzNat.toNat_pow, hN0, AzNat.toNat_zero, zero_pow hk])
      unfold powNeg
      rw [← hN, h0, toGaussianRat_ofNumDen_zero, toGaussianRat_eq_zero_of_absSquared hN0,
        inv_zero, zero_pow hk]
  · have h0 := pow_ne_zero_azNat hN0 k
    have hNk : ((N.toNat : GaussianRat)) ^ k ≠ 0 :=
      pow_ne_zero _ (natCast_ne_zero_gaussianRat (toNat_ne_zero_of_ne hN0))
    have hz : z.toGaussianRat ≠ 0 := by
      intro hz
      have h2 := toGaussianRat_mul_den z
      rw [hz, zero_mul] at h2
      have h3 := gaussianIntVal_mul_star z.num
      rw [← h2, zero_mul] at h3
      exact natCast_ne_zero_gaussianRat (toNat_ne_zero_of_ne hN0) h3.symm
    have h := toGaussianRat_ofNumDen_mul (scaleNum (z.num.conj.pow k) (z.den.pow k)) h0
    rw [gaussianIntVal_scaleNum, gaussianIntVal_pow, gaussianIntVal_conj, AzNat.toNat_pow,
      AzNat.toNat_pow, Nat.cast_pow, Nat.cast_pow] at h
    have key : z.toGaussianRat⁻¹ * (N.toNat : GaussianRat)
        = star (gaussianIntVal z.num) * (z.den.toNat : GaussianRat) := by
      rw [← gaussianIntVal_mul_star, ← toGaussianRat_mul_den]
      field_simp
    apply mul_right_cancel₀ hNk
    unfold powNeg
    rw [← hN, h, ← mul_pow, ← mul_pow, key]

/-- **`zpow z k = zᵏ`** for an integer `k`. -/
theorem toGaussianRat_zpow (z : AzGaussianRat) (k : ℤ) :
    (zpow z k).toGaussianRat = z.toGaussianRat ^ k := by
  cases k with
  | ofNat k => rw [zpow, toGaussianRat_pow, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc k => rw [zpow, toGaussianRat_powNeg, zpow_negSucc, inv_pow]

end Azurite.AzGaussianRat
