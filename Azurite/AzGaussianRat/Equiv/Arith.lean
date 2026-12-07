/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Arith
public import Azurite.AzGaussianRat.Equiv.Unary
public import Azurite.AzGaussianRat.Equiv.Parts
public import Azurite.AzGaussianInt.Equiv.Arith
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant

@[expose] public section

/-!
# Arithmetic of Gaussian rationals agrees with Mathlib

`toGaussianRat` maps `+`, `−`, `*`, `⁻¹` and `/` of `AzGaussianRat` to those of Mathlib's field
`ℚ(i) = QuadraticAlgebra ℚ (-1) 0` (a field because `−1` is not a square in `ℚ`,
`not_isSquare_neg_one`). Each result is `ofNumDen` of a numerator and a denominator, whose value
is the quotient (`toGaussianRat_ofNumDen`); a zero denominator gives `0`
(`toGaussianRat_ofNumDen_zero`), which matches `0⁻¹ = 0` and `z / 0 = 0` in Mathlib.
-/

namespace Azurite

theorem not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

instance : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one_rat⟩

namespace AzGaussianRat

theorem toGaussianRat_ofNumDen_zero (n : AzGaussianInt) : (ofNumDen n 0).toGaussianRat = 0 := by
  unfold ofNumDen
  rw [dite_eq_left_iff.mpr (fun h => absurd rfl h)]
  exact toGaussianRat_zero

@[simp] theorem toInt_scaleNum_re (n : AzGaussianInt) (c : AzNat) :
    (scaleNum n c).re.toInt = n.re.toInt * c.toNat := by
  simp [scaleNum, AzInt.toInt_mul, toInt_toAzInt]

@[simp] theorem toInt_scaleNum_im (n : AzGaussianInt) (c : AzNat) :
    (scaleNum n c).im.toInt = n.im.toInt * c.toNat := by
  simp [scaleNum, AzInt.toInt_mul, toInt_toAzInt]

theorem toNat_ne_zero_of_ne {d : AzNat} (h : d ≠ 0) : d.toNat ≠ 0 := fun h' =>
  h (AzNat.toNat_injective (h'.trans AzNat.toNat_zero.symm))

theorem ne_zero_of_toNat_ne {d : AzNat} (h : d.toNat ≠ 0) : d ≠ 0 := fun h' => h (by
  rw [h']; rfl)

/-- The product of two Gaussian integers, componentwise. -/
theorem toInt_mul_re (n m : AzGaussianInt) :
    (n * m).re.toInt = n.re.toInt * m.re.toInt - n.im.toInt * m.im.toInt := by
  have h := congrArg Zsqrtd.re (AzGaussianInt.toGaussianInt_mul n m)
  simp only [AzGaussianInt.toGaussianInt_re, AzGaussianInt.toGaussianInt_im, Zsqrtd.re_mul] at h
  rw [h]; ring

theorem toInt_mul_im (n m : AzGaussianInt) :
    (n * m).im.toInt = n.re.toInt * m.im.toInt + n.im.toInt * m.re.toInt := by
  have h := congrArg Zsqrtd.im (AzGaussianInt.toGaussianInt_mul n m)
  simp only [AzGaussianInt.toGaussianInt_re, AzGaussianInt.toGaussianInt_im, Zsqrtd.im_mul] at h
  exact h

/-- `|n|²` in `ℚ`. -/
theorem absSquared_cast (n : AzGaussianInt) :
    ((AbsSquared.absSquared n).toNat : ℚ)
      = (n.re.toInt : ℚ) * n.re.toInt + (n.im.toInt : ℚ) * n.im.toInt := by
  have h := AzGaussianInt.toNat_absSquared_cast n
  rw [Zsqrtd.norm_def] at h
  have h' : ((AbsSquared.absSquared n).toNat : ℤ)
      = n.re.toInt * n.re.toInt + n.im.toInt * n.im.toInt := by
    rw [show AbsSquared.absSquared n = AzGaussianInt.absSquared n from rfl, h]
    simp only [AzGaussianInt.toGaussianInt_re, AzGaussianInt.toGaussianInt_im]
    ring
  exact_mod_cast h'

@[simp] theorem toGaussianRat_add (z w : AzGaussianRat) :
    (z + w).toGaussianRat = z.toGaussianRat + w.toGaussianRat := by
  have hz := z.den_toNat_ne_zero
  have hw := w.den_toNat_ne_zero
  set G := Nat.gcd z.den.toNat w.den.toNat with hG
  have hG0 : G ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hz)).ne'
  have hgN : (AzNat.gcd z.den w.den).toNat = G := AzNat.toNat_gcd _ _
  have h1 : z.den.toNat / G * G = z.den.toNat := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : w.den.toNat / G * G = w.den.toNat := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  generalize hp : z.den.toNat / G = p at h1
  generalize hq : w.den.toNat / G = q at h2
  have hq0 : q ≠ 0 := by rintro rfl; rw [Nat.zero_mul] at h2; exact hw h2.symm
  have hden : z.den * (w.den / AzNat.gcd z.den w.den) ≠ 0 := by
    apply ne_zero_of_toNat_ne
    rw [AzNat.toNat_mul, AzNat.toNat_div, hgN, hq]
    exact Nat.mul_ne_zero hz hq0
  show (add z w).toGaussianRat = _
  unfold add
  simp only
  rw [toGaussianRat_ofNumDen _ _ hden]
  have cz : (z.den.toNat : ℚ) = p * G := by exact_mod_cast h1.symm
  have cw : (w.den.toNat : ℚ) = q * G := by exact_mod_cast h2.symm
  have hp0 : (p : ℚ) ≠ 0 := by
    rintro h; rw [h, zero_mul] at cz; exact_mod_cast hz (by exact_mod_cast cz)
  have hq0' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0
  have hG0' : (G : ℚ) ≠ 0 := by exact_mod_cast hG0
  ext <;>
  · simp only [AzGaussianInt.add_re, AzGaussianInt.add_im, AzInt.toInt_add, toInt_scaleNum_re,
      toInt_scaleNum_im, AzNat.toNat_mul, AzNat.toNat_div, hgN, hp, hq, toGaussianRat_re,
      toGaussianRat_im, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    rw [cz, cw]
    field_simp

@[simp] theorem toGaussianRat_sub (z w : AzGaussianRat) :
    (z - w).toGaussianRat = z.toGaussianRat - w.toGaussianRat := by
  show (add z (-w)).toGaussianRat = _
  rw [show add z (-w) = z + -w from rfl, toGaussianRat_add, toGaussianRat_neg, sub_eq_add_neg]

@[simp] theorem toGaussianRat_mul (z w : AzGaussianRat) :
    (z * w).toGaussianRat = z.toGaussianRat * w.toGaussianRat := by
  have hz := z.den_toNat_ne_zero
  have hw := w.den_toNat_ne_zero
  have hden : z.den * w.den ≠ 0 := ne_zero_of_toNat_ne (by
    rw [AzNat.toNat_mul]; exact Nat.mul_ne_zero hz hw)
  have hz' : (z.den.toNat : ℚ) ≠ 0 := by exact_mod_cast hz
  have hw' : (w.den.toNat : ℚ) ≠ 0 := by exact_mod_cast hw
  show (mul z w).toGaussianRat = _
  unfold mul
  rw [toGaussianRat_ofNumDen _ _ hden]
  ext
  · simp only [toInt_mul_re, AzNat.toNat_mul, toGaussianRat_re, toGaussianRat_im,
      QuadraticAlgebra.re_mul]
    push_cast
    field_simp
    ring
  · simp only [toInt_mul_im, AzNat.toNat_mul, toGaussianRat_re, toGaussianRat_im,
      QuadraticAlgebra.im_mul]
    push_cast
    field_simp
    ring

@[simp] theorem toGaussianRat_inv (z : AzGaussianRat) : z⁻¹.toGaussianRat = z.toGaussianRat⁻¹ := by
  show (inv z).toGaussianRat = _
  unfold inv
  by_cases hN : AbsSquared.absSquared z.num = 0
  · rw [hN, toGaussianRat_ofNumDen_zero]
    have h := absSquared_cast z.num
    rw [hN, AzNat.toNat_zero, Nat.cast_zero] at h
    have ha : (z.num.re.toInt : ℚ) = 0 := by
      nlinarith [mul_self_nonneg (z.num.re.toInt : ℚ), mul_self_nonneg (z.num.im.toInt : ℚ)]
    have hb : (z.num.im.toInt : ℚ) = 0 := by
      nlinarith [mul_self_nonneg (z.num.re.toInt : ℚ), mul_self_nonneg (z.num.im.toInt : ℚ)]
    have h0 : z.toGaussianRat = 0 := by
      ext
      · rw [toGaussianRat_re, ha, zero_div]; rfl
      · rw [toGaussianRat_im, hb, zero_div]; rfl
    rw [h0, inv_zero]
  · rw [toGaussianRat_ofNumDen _ _ hN]
    have hN' : ((AbsSquared.absSquared z.num).toNat : ℚ) ≠ 0 := by
      exact_mod_cast toNat_ne_zero_of_ne hN
    have hd : (z.den.toNat : ℚ) ≠ 0 := by exact_mod_cast z.den_toNat_ne_zero
    have hcast := absSquared_cast z.num
    have hN2 : (z.num.re.toInt : ℚ) ^ 2 + (z.num.im.toInt : ℚ) ^ 2 ≠ 0 := by
      rw [sq, sq, ← hcast]; exact hN'
    symm
    apply inv_eq_of_mul_eq_one_right
    ext
    · simp only [QuadraticAlgebra.re_mul, toGaussianRat_re, toGaussianRat_im, toInt_scaleNum_re,
        toInt_scaleNum_im, AzGaussianInt.conj_re, AzGaussianInt.conj_im, AzInt.toInt_neg,
        QuadraticAlgebra.re_one]
      push_cast
      rw [hcast] at hN' ⊢
      field_simp
    · simp only [QuadraticAlgebra.im_mul, toGaussianRat_re, toGaussianRat_im, toInt_scaleNum_re,
        toInt_scaleNum_im, AzGaussianInt.conj_re, AzGaussianInt.conj_im, AzInt.toInt_neg,
        QuadraticAlgebra.im_one]
      push_cast
      rw [hcast] at hN' ⊢
      field_simp
      ring

@[simp] theorem toGaussianRat_div (z w : AzGaussianRat) :
    (z / w).toGaussianRat = z.toGaussianRat / w.toGaussianRat := by
  rw [div_eq_mul_inv, ← toGaussianRat_inv]
  show (div z w).toGaussianRat = _
  unfold div
  by_cases hN : AbsSquared.absSquared w.num = 0
  · have hinv : w⁻¹.toGaussianRat = 0 := by
      show (inv w).toGaussianRat = 0
      unfold inv
      rw [hN, toGaussianRat_ofNumDen_zero]
    have h0 : z.den * AbsSquared.absSquared w.num = 0 := by
      rw [hN]
      apply AzNat.toNat_injective
      rw [AzNat.toNat_mul, AzNat.toNat_zero, Nat.mul_zero]
    rw [h0, toGaussianRat_ofNumDen_zero, hinv, mul_zero]
  · have hz := z.den_toNat_ne_zero
    have hden : z.den * AbsSquared.absSquared w.num ≠ 0 := ne_zero_of_toNat_ne (by
      rw [AzNat.toNat_mul]; exact Nat.mul_ne_zero hz (toNat_ne_zero_of_ne hN))
    have hinv : w⁻¹.toGaussianRat = ⟨((w.num.re.toInt * w.den.toNat : ℤ) : ℚ)
        / ((AbsSquared.absSquared w.num).toNat : ℚ), ((-w.num.im.toInt * w.den.toNat : ℤ) : ℚ)
        / ((AbsSquared.absSquared w.num).toNat : ℚ)⟩ := by
      show (inv w).toGaussianRat = _
      unfold inv
      rw [toGaussianRat_ofNumDen _ _ hN]
      simp [AzInt.toInt_neg]
    rw [toGaussianRat_ofNumDen _ _ hden, hinv]
    have hN' : ((AbsSquared.absSquared w.num).toNat : ℚ) ≠ 0 := by
      exact_mod_cast toNat_ne_zero_of_ne hN
    have hz' : (z.den.toNat : ℚ) ≠ 0 := by exact_mod_cast hz
    ext
    · simp only [QuadraticAlgebra.re_mul, toGaussianRat_re, toGaussianRat_im, toInt_scaleNum_re,
        toInt_mul_re, AzGaussianInt.conj_re, AzGaussianInt.conj_im, AzInt.toInt_neg,
        AzNat.toNat_mul]
      push_cast
      field_simp
      ring
    · simp only [QuadraticAlgebra.im_mul, toGaussianRat_re, toGaussianRat_im, toInt_scaleNum_im,
        toInt_mul_im, AzGaussianInt.conj_re, AzGaussianInt.conj_im, AzInt.toInt_neg,
        AzNat.toNat_mul]
      push_cast
      field_simp
      ring

end AzGaussianRat

end Azurite
