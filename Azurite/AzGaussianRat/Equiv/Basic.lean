/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Construct
public import Azurite.AzInt.Instances
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# `AzGaussianRat ≃ ℚ(i)`

Mathlib's `ℚ(i)` is `QuadraticAlgebra ℚ (-1) 0` (`re + im·ω` with `ω² = −1`), abbreviated
`GaussianRat`. `toGaussianRat` sends `(a + bi)/d` to `a/d + (b/d)·ω`, and `ofGaussianRat` takes
`x + yω` to `ofNumDen` of `(x.num·y.den + y.num·x.den·i) / (x.den·y.den)`.

The round trip `ofGaussianRat (toGaussianRat z) = z` rests on the **uniqueness of the reduced
form** (`toGaussianRat_injective`): if `(a + bi)/d` and `(a' + b'i)/d'` are equal and both
reduced, then `d ∣ d'` because `d` divides `|a|·d'` and `|b|·d'`, hence `gcd(|a|, |b|)·d'`, and
is coprime to `gcd(|a|, |b|)`; by symmetry `d = d'`, and then the numerators agree. The value of
the normalizing constructor is `toGaussianRat_ofNumDen`.
-/

namespace Azurite

/-- Mathlib's Gaussian rationals `ℚ(i) = QuadraticAlgebra ℚ (-1) 0`. -/
abbrev GaussianRat : Type := QuadraticAlgebra ℚ (-1) 0

namespace AzGaussianRat

/-- The Gaussian rational `(a + bi)/d` as `a/d + (b/d)·ω` in `ℚ(i)`. -/
def toGaussianRat (z : AzGaussianRat) : GaussianRat :=
  ⟨(z.num.re.toInt : ℚ) / (z.den.toNat : ℚ), (z.num.im.toInt : ℚ) / (z.den.toNat : ℚ)⟩

/-- The reduced `AzGaussianRat` representing `x + yω ∈ ℚ(i)`. -/
def ofGaussianRat (q : GaussianRat) : AzGaussianRat :=
  ofNumDen ⟨AzInt.ofInt (q.re.num * q.im.den), AzInt.ofInt (q.im.num * q.re.den)⟩
    (AzNat.ofNat (q.re.den * q.im.den))

@[simp] theorem toGaussianRat_re (z : AzGaussianRat) :
    z.toGaussianRat.re = (z.num.re.toInt : ℚ) / (z.den.toNat : ℚ) := rfl

@[simp] theorem toGaussianRat_im (z : AzGaussianRat) :
    z.toGaussianRat.im = (z.num.im.toInt : ℚ) / (z.den.toNat : ℚ) := rfl

theorem den_toNat_ne_zero (z : AzGaussianRat) : z.den.toNat ≠ 0 := fun h =>
  z.den_nz (AzNat.toNat_injective (h.trans AzNat.toNat_zero.symm))

/-- The reduced invariant on the represented integers: `gcd(|a|, |b|)` is coprime to `d`. -/
theorem coprime_gcd (z : AzGaussianRat) :
    Nat.Coprime (Nat.gcd z.num.re.toInt.natAbs z.num.im.toInt.natAbs) z.den.toNat := by
  have h := (AzNat.coprime_iff _ _).mp z.reduced
  rwa [AzNat.toNat_gcd, ← AzInt.toNat_abs, ← AzInt.toNat_abs] at h

/-- Dividing the magnitude by an exact divisor `g` divides the integer by `g`. -/
theorem toInt_divAbs_mul (a : AzInt) (g : AzNat) (h : g.toNat ∣ a.abs.toNat) :
    (divAbs a g).toInt * g.toNat = a.toInt := by
  unfold divAbs
  have ha : a.toInt = if a.sign then (a.abs.toNat : ℤ) else -(a.abs.toNat : ℤ) := rfl
  cases hs : a.sign
  · have hA : a.abs ≠ 0 := fun h0 => by
      have := a.zero_sign h0
      rw [hs] at this
      exact Bool.false_ne_true this
    have hA' : a.abs.toNat ≠ 0 := fun h0 =>
      hA (AzNat.toNat_injective (h0.trans AzNat.toNat_zero.symm))
    have hq : a.abs / g ≠ 0 := by
      intro h0
      have h1 := congrArg AzNat.toNat h0
      rw [AzNat.toNat_div, AzNat.toNat_zero] at h1
      have := Nat.div_mul_cancel h
      rw [h1, Nat.zero_mul] at this
      exact hA' this.symm
    rw [AzInt.toInt_mkNorm_false _ hq, AzNat.toNat_div, ha, hs]
    simp only [Bool.false_eq_true, ite_false]
    rw [neg_mul, ← Nat.cast_mul, Nat.div_mul_cancel h]
  · rw [AzInt.toInt_mkNorm_true, AzNat.toNat_div, ha, hs]
    simp only [ite_true]
    rw [← Nat.cast_mul, Nat.div_mul_cancel h]

theorem div_eq_of_mul (x a : ℤ) (y D G : ℕ) (hx : x * G = a) (hy : y * G = D) (hG : G ≠ 0) :
    (x : ℚ) / (y : ℚ) = (a : ℚ) / (D : ℚ) := by
  subst hx hy
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG)]

/-- **The value of `ofNumDen n d`** is `n/d`. -/
theorem toGaussianRat_ofNumDen (n : AzGaussianInt) (d : AzNat) (hd : d ≠ 0) :
    (ofNumDen n d).toGaussianRat
      = ⟨(n.re.toInt : ℚ) / (d.toNat : ℚ), (n.im.toInt : ℚ) / (d.toNat : ℚ)⟩ := by
  have hd' : d.toNat ≠ 0 := fun h => hd (AzNat.toNat_injective (h.trans AzNat.toNat_zero.symm))
  set G := Nat.gcd (Nat.gcd n.re.abs.toNat n.im.abs.toNat) d.toNat with hG
  have hGd : G ∣ d.toNat := Nat.gcd_dvd_right _ _
  have hGa : G ∣ n.re.abs.toNat := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hGb : G ∣ n.im.abs.toNat := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hG0 : G ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd')).ne'
  have hgN : (AzNat.gcd (AzNat.gcd n.re.abs n.im.abs) d).toNat = G := by
    rw [AzNat.toNat_gcd, AzNat.toNat_gcd]
  unfold ofNumDen
  rw [dite_eq_right hd]
  ext
  · show ((divAbs n.re (AzNat.gcd (AzNat.gcd n.re.abs n.im.abs) d)).toInt : ℚ)
        / ((d / AzNat.gcd (AzNat.gcd n.re.abs n.im.abs) d).toNat : ℚ) = _
    refine div_eq_of_mul _ _ _ _ G ?_ ?_ hG0
    · rw [← hgN]; exact toInt_divAbs_mul _ _ (by rw [hgN]; exact hGa)
    · rw [AzNat.toNat_div, hgN]; exact Nat.div_mul_cancel hGd
  · show ((divAbs n.im (AzNat.gcd (AzNat.gcd n.re.abs n.im.abs) d)).toInt : ℚ)
        / ((d / AzNat.gcd (AzNat.gcd n.re.abs n.im.abs) d).toNat : ℚ) = _
    refine div_eq_of_mul _ _ _ _ G ?_ ?_ hG0
    · rw [← hgN]; exact toInt_divAbs_mul _ _ (by rw [hgN]; exact hGb)
    · rw [AzNat.toNat_div, hgN]; exact Nat.div_mul_cancel hGd

/-- Cross-multiplied equality of two represented values, as integers. -/
theorem cross_mul {z w : AzGaussianRat} (h : z.toGaussianRat = w.toGaussianRat) :
    z.num.re.toInt * w.den.toNat = w.num.re.toInt * z.den.toNat ∧
      z.num.im.toInt * w.den.toNat = w.num.im.toInt * z.den.toNat := by
  have hz : (z.den.toNat : ℚ) ≠ 0 := by exact_mod_cast z.den_toNat_ne_zero
  have hw : (w.den.toNat : ℚ) ≠ 0 := by exact_mod_cast w.den_toNat_ne_zero
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  rw [toGaussianRat_re, toGaussianRat_re, div_eq_div_iff hz hw] at hre
  rw [toGaussianRat_im, toGaussianRat_im, div_eq_div_iff hz hw] at him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

/-- In a reduced form, the denominator divides the denominator of any equal value. -/
theorem den_dvd {z w : AzGaussianRat}
    (hre : z.num.re.toInt * w.den.toNat = w.num.re.toInt * z.den.toNat)
    (him : z.num.im.toInt * w.den.toNat = w.num.im.toInt * z.den.toNat) :
    z.den.toNat ∣ w.den.toNat := by
  have ha : z.den.toNat ∣ z.num.re.toInt.natAbs * w.den.toNat := by
    have := congrArg Int.natAbs hre
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
    rw [this]; exact dvd_mul_left _ _
  have hb : z.den.toNat ∣ z.num.im.toInt.natAbs * w.den.toNat := by
    have := congrArg Int.natAbs him
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
    rw [this]; exact dvd_mul_left _ _
  have hg := Nat.dvd_gcd ha hb
  rw [Nat.gcd_mul_right] at hg
  exact (coprime_gcd z).symm.dvd_of_dvd_mul_left hg

/-- **The reduced form is unique**: `toGaussianRat` is injective. -/
theorem toGaussianRat_injective : Function.Injective toGaussianRat := by
  intro z w h
  obtain ⟨hre, him⟩ := cross_mul h
  have hd : z.den.toNat = w.den.toNat :=
    Nat.dvd_antisymm (den_dvd hre him) (den_dvd hre.symm him.symm)
  have hD : (z.den.toNat : ℤ) ≠ 0 := by exact_mod_cast z.den_toNat_ne_zero
  rw [hd] at hre him
  have ha := mul_right_cancel₀ (by rw [← hd]; exact hD) hre
  have hb := mul_right_cancel₀ (by rw [← hd]; exact hD) him
  apply ext
  · apply AzGaussianInt.ext
    · rw [← AzInt.ofInt_toInt z.num.re, ha, AzInt.ofInt_toInt]
    · rw [← AzInt.ofInt_toInt z.num.im, hb, AzInt.ofInt_toInt]
  · exact AzNat.toNat_injective hd

theorem toGaussianRat_ofGaussianRat (q : GaussianRat) : (ofGaussianRat q).toGaussianRat = q := by
  have hd : AzNat.ofNat (q.re.den * q.im.den) ≠ 0 := by
    intro h
    have := congrArg AzNat.toNat h
    rw [AzNat.toNat_ofNat, AzNat.toNat_zero] at this
    exact Nat.mul_ne_zero q.re.den_nz q.im.den_nz this
  unfold ofGaussianRat
  rw [toGaussianRat_ofNumDen _ _ hd]
  have hre : (q.im.den : ℚ) ≠ 0 := by exact_mod_cast q.im.den_nz
  have him : (q.re.den : ℚ) ≠ 0 := by exact_mod_cast q.re.den_nz
  ext
  · simp only [AzInt.toInt_ofInt, AzNat.toNat_ofNat]
    push_cast
    rw [mul_div_mul_right _ _ hre, Rat.num_div_den]
  · simp only [AzInt.toInt_ofInt, AzNat.toNat_ofNat]
    push_cast
    rw [mul_comm (q.re.den : ℚ), mul_div_mul_right _ _ him, Rat.num_div_den]

theorem ofGaussianRat_toGaussianRat (z : AzGaussianRat) : ofGaussianRat z.toGaussianRat = z :=
  toGaussianRat_injective (toGaussianRat_ofGaussianRat _)

/-- **`AzGaussianRat` is equivalent to Mathlib's `ℚ(i)`.** -/
def equivGaussianRat : AzGaussianRat ≃ GaussianRat where
  toFun := toGaussianRat
  invFun := ofGaussianRat
  left_inv := ofGaussianRat_toGaussianRat
  right_inv := toGaussianRat_ofGaussianRat

@[simp] theorem equivGaussianRat_apply (z : AzGaussianRat) :
    equivGaussianRat z = toGaussianRat z := rfl

@[simp] theorem equivGaussianRat_symm_apply (q : GaussianRat) :
    equivGaussianRat.symm q = ofGaussianRat q := rfl

theorem toGaussianRat_inj {z w : AzGaussianRat} : toGaussianRat z = toGaussianRat w ↔ z = w :=
  toGaussianRat_injective.eq_iff

@[simp] theorem toGaussianRat_ofAzGaussianInt (n : AzGaussianInt) :
    (ofAzGaussianInt n).toGaussianRat = ⟨(n.re.toInt : ℚ), (n.im.toInt : ℚ)⟩ := by
  ext <;> simp [ofAzGaussianInt]

@[simp] theorem toGaussianRat_zero : (0 : AzGaussianRat).toGaussianRat = 0 := by
  show (ofAzGaussianInt 0).toGaussianRat = 0
  rw [toGaussianRat_ofAzGaussianInt]
  ext <;> simp <;> rfl

@[simp] theorem toGaussianRat_one : (1 : AzGaussianRat).toGaussianRat = 1 := by
  show (ofAzGaussianInt 1).toGaussianRat = 1
  rw [toGaussianRat_ofAzGaussianInt]
  ext <;> simp <;> rfl

@[simp] theorem toGaussianRat_i : i.toGaussianRat = ⟨0, 1⟩ := by
  show (ofAzGaussianInt AzGaussianInt.i).toGaussianRat = _
  rw [toGaussianRat_ofAzGaussianInt]
  ext <;> simp [AzGaussianInt.i, AzInt.toInt_zero, AzInt.toInt_one]

end AzGaussianRat

end Azurite
