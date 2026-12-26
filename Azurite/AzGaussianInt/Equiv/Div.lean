/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Div
public import Azurite.AzGaussianInt.Equiv.Sqrt
public import Azurite.AzInt.Equiv.DivMod

@[expose] public section

/-!
# Specifications of the division and the greatest common divisor of Gaussian integers

* `divRem_spec`: `x = q y + r`, and `2 N(r) ≤ N(y)` for `y ≠ 0`.
* `gcd_dvd_left`, `gcd_dvd_right`, `dvd_gcd`, `gcd_isCanonical`: `gcd x y` is a greatest common divisor, in canonical
  unit form.  `gcd_unique`: it is the only one.
-/

namespace Azurite.AzGaussianInt

/-- The norm as an integer. -/
theorem normInt (z : AzGaussianInt) :
    ((absSquared z).toNat : ℤ) = z.re.toInt * z.re.toInt + z.im.toInt * z.im.toInt := toNat_absSquared_eq z

theorem sub_re_toInt (z w : AzGaussianInt) : (z - w).re.toInt = z.re.toInt - w.re.toInt := AzInt.toInt_sub _ _
theorem sub_im_toInt (z w : AzGaussianInt) : (z - w).im.toInt = z.im.toInt - w.im.toInt := AzInt.toInt_sub _ _
theorem conj_re_toInt (z : AzGaussianInt) : z.conj.re.toInt = z.re.toInt := rfl
theorem conj_im_toInt (z : AzGaussianInt) : z.conj.im.toInt = -z.im.toInt := AzInt.toInt_neg _

theorem divRem_add (x y : AzGaussianInt) : x = (divRem x y).1 * y + (divRem x y).2 := by
  unfold divRem
  split_ifs
  · simp
  · simp

/-- **The remainder is small**: `2 N(r) ≤ N(y)`. -/
theorem divRem_norm {x y : AzGaussianInt} (hy : y ≠ 0) :
    2 * (absSquared (divRem x y).2).toNat ≤ (absSquared y).toNat := by
  obtain ⟨N, hNe⟩ : ∃ N : ℤ, N = y.re.toInt * y.re.toInt + y.im.toInt * y.im.toInt := ⟨_, rfl⟩
  have hN : ((absSquared y).toNat : ℤ) = N := by rw [hNe]; exact normInt y
  have hN0 : 0 < N := by
    rw [hNe]
    have : ¬ (y.re.toInt = 0 ∧ y.im.toInt = 0) := fun h => hy ((eq_zero_iff_toInt y).mpr h)
    by_cases h1 : y.re.toInt = 0
    · have h2 : y.im.toInt ≠ 0 := fun h => this ⟨h1, h⟩
      nlinarith [mul_self_pos.mpr h2, mul_self_nonneg y.re.toInt]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg y.im.toInt]
  unfold divRem
  rw [ite_eq_right hy]
  dsimp only
  obtain ⟨q, hq⟩ : ∃ q : AzGaussianInt, q = ⟨((x * y.conj).re + (x * y.conj).re + (absSquared y).toAzInt).ediv
      ((absSquared y).toAzInt + (absSquared y).toAzInt),
    ((x * y.conj).im + (x * y.conj).im + (absSquared y).toAzInt).ediv
      ((absSquared y).toAzInt + (absSquared y).toAzInt)⟩ := ⟨_, rfl⟩
  rw [← hq]
  -- the parts of the quotient
  have floor_bounds : ∀ t : ℤ, -N ≤ 2 * (t - (2 * t + N) / (2 * N) * N) ∧ 2 * (t - (2 * t + N) / (2 * N) * N) < N := by
    intro t
    have h1 := Int.ediv_mul_le (2 * t + N) (show (2 * N) ≠ 0 by omega)
    have h2 := Int.lt_ediv_add_one_mul_self (2 * t + N) (show 0 < 2 * N by omega)
    constructor <;> nlinarith
  have hqre : q.re.toInt = (2 * (x * y.conj).re.toInt + N) / (2 * N) := by
    rw [hq]
    show (AzInt.ediv _ _).toInt = _
    rw [AzInt.toInt_ediv, AzInt.toInt_add, AzInt.toInt_add, AzInt.toInt_add, toInt_toAzInt', hN]
    congr 1 <;> ring
  have hqim : q.im.toInt = (2 * (x * y.conj).im.toInt + N) / (2 * N) := by
    rw [hq]
    show (AzInt.ediv _ _).toInt = _
    rw [AzInt.toInt_ediv, AzInt.toInt_add, AzInt.toInt_add, AzInt.toInt_add, toInt_toAzInt', hN]
    congr 1 <;> ring
  obtain ⟨a1, a2⟩ := floor_bounds (x * y.conj).re.toInt
  obtain ⟨b1, b2⟩ := floor_bounds (x * y.conj).im.toInt
  rw [← hqre] at a1 a2
  rw [← hqim] at b1 b2
  -- `r ȳ = t − q N`
  obtain ⟨r, hr⟩ : ∃ r, r = x - q * y := ⟨_, rfl⟩
  rw [← hr]
  have e1 : (r * y.conj).re.toInt = (x * y.conj).re.toInt - q.re.toInt * N := by
    rw [hr, hNe]
    simp only [mul_re_toInt, mul_im_toInt, sub_re_toInt, sub_im_toInt, conj_re_toInt, conj_im_toInt]
    ring
  have e2 : (r * y.conj).im.toInt = (x * y.conj).im.toInt - q.im.toInt * N := by
    rw [hr, hNe]
    simp only [mul_re_toInt, mul_im_toInt, sub_re_toInt, sub_im_toInt, conj_re_toInt, conj_im_toInt]
    ring
  -- `N(r) N(y) = N(r ȳ)`
  have e3 : ((absSquared r).toNat : ℤ) * N
      = (r * y.conj).re.toInt * (r * y.conj).re.toInt + (r * y.conj).im.toInt * (r * y.conj).im.toInt := by
    rw [normInt, hNe]
    simp only [mul_re_toInt, mul_im_toInt, conj_re_toInt, conj_im_toInt]
    ring
  rw [← e1] at a1 a2
  rw [← e2] at b1 b2
  have h4 : 4 * ((r * y.conj).re.toInt * (r * y.conj).re.toInt) ≤ N * N := by nlinarith
  have h5 : 4 * ((r * y.conj).im.toInt * (r * y.conj).im.toInt) ≤ N * N := by nlinarith
  have h6 : 2 * ((absSquared r).toNat : ℤ) * N ≤ N * N := by nlinarith
  have h7 : 2 * ((absSquared r).toNat : ℤ) ≤ N := le_of_mul_le_mul_right (by linarith) hN0
  rw [← hN] at h7
  exact_mod_cast h7

/-- `g` is a greatest common divisor of `x` and `y`. -/
def IsGcd (g x y : AzGaussianInt) : Prop := g ∣ x ∧ g ∣ y ∧ ∀ d, d ∣ x → d ∣ y → d ∣ g

theorem absSquared_eq_zero_iff' (z : AzGaussianInt) : (absSquared z).toNat = 0 ↔ z = 0 := by
  rw [eq_zero_iff_toInt]
  have h := normInt z
  constructor
  · intro h0
    rw [h0, Nat.cast_zero] at h
    constructor
    · exact mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg z.re.toInt, mul_self_nonneg z.im.toInt])
    · exact mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg z.re.toInt, mul_self_nonneg z.im.toInt])
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at h
    exact_mod_cast h

theorem gcdLoop_isGcd : ∀ (fuel : ℕ) (x y : AzGaussianInt), (absSquared y).toNat < 2 ^ fuel →
    IsGcd (gcdLoop fuel x y) x y
  | 0, x, y, h => by
    have hy : y = 0 := (absSquared_eq_zero_iff' y).mp (by simpa using h)
    rw [hy]
    exact ⟨dvd_refl _, dvd_zero _, fun d h1 _ => h1⟩
  | fuel + 1, x, y, h => by
    unfold gcdLoop
    by_cases hy : y = 0
    · rw [ite_eq_left hy, hy]
      exact ⟨dvd_refl _, dvd_zero _, fun d h1 _ => h1⟩
    · rw [ite_eq_right hy]
      have hn := divRem_norm (x := x) hy
      obtain ⟨g1, g2, g3⟩ := gcdLoop_isGcd fuel y (divRem x y).2 (by rw [pow_succ] at h; omega)
      have hx := divRem_add x y
      have hgx : gcdLoop fuel y (divRem x y).2 ∣ x := by
        have := dvd_add (Dvd.dvd.mul_left g1 (divRem x y).1) g2
        rwa [← hx] at this
      refine ⟨hgx, g1, fun d d1 d2 => g3 d d2 ?_⟩
      have : (divRem x y).2 = x - (divRem x y).1 * y := by rw [eq_sub_iff_add_eq, add_comm]; exact hx.symm
      rw [this]
      exact dvd_sub d1 (Dvd.dvd.mul_left d2 _)

/-- `i^k z` as a product. -/
theorem mulIPow_eq (z : AzGaussianInt) (k : ℕ) : mulIPow z k = i ^ k * z :=
  toGaussianInt_injective (by rw [toGaussianInt_mulIPow, toGaussianInt_mul, toGaussianInt_pow', toGaussianInt_i])

theorem i_pow_four : (i : AzGaussianInt) ^ 4 = 1 :=
  toGaussianInt_injective (by
    rw [toGaussianInt_pow', toGaussianInt_i, toGaussianInt_one]
    ext <;> simp [pow_succ])

theorem isUnit_i_pow (k : ℕ) : IsUnit ((i : AzGaussianInt) ^ k) :=
  (IsUnit.of_mul_eq_one (i ^ 3) (by rw [← _root_.pow_succ']; exact i_pow_four)).pow k

theorem IsGcd.canonicalizeUnit {g x y : AzGaussianInt} (h : IsGcd g x y) : IsGcd (canonicalizeUnit g) x y := by
  unfold AzGaussianInt.canonicalizeUnit
  rw [mulIPow_eq]
  have hu := isUnit_i_pow (canonicalUnitIPow g)
  exact ⟨(hu.mul_left_dvd).mpr h.1, (hu.mul_left_dvd).mpr h.2.1, fun d d1 d2 => (hu.dvd_mul_left).mpr (h.2.2 d d1 d2)⟩

/-- **`gcd x y` is a greatest common divisor.** -/
theorem gcd_isGcd (x y : AzGaussianInt) : IsGcd (gcd x y) x y :=
  (gcdLoop_isGcd _ x y (by
    have := Nat.lt_size_self (absSquared y).toNat
    rw [AzNat.size_toNat] at this
    exact this.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))).canonicalizeUnit

theorem gcd_dvd_left (x y : AzGaussianInt) : gcd x y ∣ x := (gcd_isGcd x y).1

theorem gcd_dvd_right (x y : AzGaussianInt) : gcd x y ∣ y := (gcd_isGcd x y).2.1

theorem dvd_gcd {d x y : AzGaussianInt} (h1 : d ∣ x) (h2 : d ∣ y) : d ∣ gcd x y := (gcd_isGcd x y).2.2 d h1 h2

/-- **`gcd x y` is in canonical unit form.** -/
theorem gcd_isCanonical (x y : AzGaussianInt) : IsCanonical (gcd x y) := canonicalizeUnit_isCanonical _

/-- The norm is multiplicative. -/
theorem absSquared_mul (a b : AzGaussianInt) :
    (absSquared (a * b)).toNat = (absSquared a).toNat * (absSquared b).toNat := by
  have : ((absSquared (a * b)).toNat : ℤ) = (absSquared a).toNat * (absSquared b).toNat := by
    rw [normInt, normInt, normInt, mul_re_toInt, mul_im_toInt]; ring
  exact_mod_cast this

/-- **The units** are the powers of `i`. -/
theorem exists_mulIPow_of_mul_eq_one {a b : AzGaussianInt} (h : a * b = 1) : ∃ k, ∀ z, a * z = mulIPow z k := by
  have h1 := absSquared_mul a b
  rw [h] at h1
  have h2 : (absSquared a).toNat = 1 := by
    have : (absSquared (1 : AzGaussianInt)).toNat = 1 := by
      have h := normInt 1
      rw [show (1 : AzGaussianInt).re.toInt = 1 from AzInt.toInt_one,
        show (1 : AzGaussianInt).im.toInt = 0 from AzInt.toInt_zero] at h
      exact_mod_cast h
    rw [this] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1.symm
  have h3 := normInt a
  rw [h2, Nat.cast_one] at h3
  have hr : -1 ≤ a.re.toInt ∧ a.re.toInt ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a.im.toInt]
  have hi : -1 ≤ a.im.toInt ∧ a.im.toInt ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a.re.toInt]
  have key : ∀ k : ℕ, a = mulIPow 1 k → ∀ z, a * z = mulIPow z k := fun k hk z => by
    rw [hk, mulIPow_eq, mulIPow_eq, mul_one]
  have one_re : (1 : AzGaussianInt).re.toInt = 1 := AzInt.toInt_one
  have one_im : (1 : AzGaussianInt).im.toInt = 0 := AzInt.toInt_zero
  obtain ⟨r1, r2⟩ := hr
  obtain ⟨i1, i2⟩ := hi
  have cases : (a.re.toInt = 1 ∧ a.im.toInt = 0) ∨ (a.re.toInt = 0 ∧ a.im.toInt = 1) ∨
      (a.re.toInt = -1 ∧ a.im.toInt = 0) ∨ (a.re.toInt = 0 ∧ a.im.toInt = -1) := by
    have e1 : a.re.toInt = -1 ∨ a.re.toInt = 0 ∨ a.re.toInt = 1 := by omega
    have e2 : a.im.toInt = -1 ∨ a.im.toInt = 0 ∨ a.im.toInt = 1 := by omega
    rcases e1 with e | e | e <;> rcases e2 with f | f | f <;> rw [e, f] at h3 <;> simp_all
  rcases cases with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · exact ⟨0, key 0 (ext_toInt (by simp [mulIPow, c1, one_re]) (by simp [mulIPow, c2, one_im]))⟩
  · exact ⟨1, key 1 (ext_toInt (by simp [mulIPow, c1, one_im]) (by simp [mulIPow, c2, one_re]))⟩
  · exact ⟨2, key 2 (ext_toInt (by simp [mulIPow, c1, one_re]) (by simp [mulIPow, c2, one_im]))⟩
  · exact ⟨3, key 3 (ext_toInt (by simp [mulIPow, c1, one_im]) (by simp [mulIPow, c2, one_re]))⟩

/-- Two numbers that divide each other have the same canonical associate. -/
theorem canonicalizeUnit_eq_of_dvd {g g' : AzGaussianInt} (h1 : g ∣ g') (h2 : g' ∣ g) :
    canonicalizeUnit g = canonicalizeUnit g' := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  by_cases h0 : g = 0
  · rw [h0, zero_mul] at ha
    rw [h0, ha]
  · have hab : b * a = 1 := by
      have : g * (b * a) = g * 1 := by
        rw [mul_one, mul_comm b a, ← mul_assoc, ← ha, ← hb]
      exact mul_left_cancel₀ h0 this
    obtain ⟨k, hk⟩ := exists_mulIPow_of_mul_eq_one hab
    have : g = mulIPow g' k := by rw [← hk, hb, mul_comm]
    rw [this, canonicalizeUnit_mulIPow]

/-- **The greatest common divisor in canonical unit form is unique.** -/
theorem gcd_unique {g x y : AzGaussianInt} (h : IsGcd g x y) (hc : IsCanonical g) : g = gcd x y := by
  have h' := gcd_isGcd x y
  have := canonicalizeUnit_eq_of_dvd (h'.2.2 g h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)
  rwa [hc.canonicalizeUnit_eq, (gcd_isCanonical x y).canonicalizeUnit_eq] at this

end Azurite.AzGaussianInt
