/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.TwoPowRoot
public import Azurite.Theory.Transcendental.CpowGaussian

@[expose] public section

/-!
# Dyadic real powers of Gaussian rationals

* `im_pow_ne_zero_of_odd`: an odd power of a Gaussian rational that is not real is not real.
* `irrational_or_zero_of_two_pow`: if `x ∉ ℚ(i)` but `x ^ 2 ^ k ∈ ℚ(i)`, a part of `x` is `0` or irrational.
-/

namespace Azurite

/-! ### Odd powers -/

/-- For integers `a`, `b` of different parity, `Im (a + bi)^m = b S` with an odd `S` for an odd `m`. -/
theorem exists_odd_im {a b : ℤ} (hab : (a + b) % 2 = 1) (k : ℕ) : ∃ R S : ℤ, S % 2 = 1 ∧
    ((a : ℂ) + b * Complex.I) ^ (2 * k + 1) = (R : ℂ) + (b * S : ℤ) * Complex.I := by
  induction k with
  | zero => exact ⟨a, 1, rfl, by push_cast; ring⟩
  | succ k ih =>
    obtain ⟨R, S, hS, h⟩ := ih
    refine ⟨R * (a * a - b * b) - b * S * (2 * a * b), S * (a * a - b * b) + 2 * (a * R), ?_, ?_⟩
    · have h1 : (a * a - b * b) % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one a with ha | ha
        · have hb : b % 2 = 1 := by omega
          rw [Int.sub_emod, Int.mul_emod a a, Int.mul_emod b b, ha, hb]; rfl
        · have hb : b % 2 = 0 := by omega
          rw [Int.sub_emod, Int.mul_emod a a, Int.mul_emod b b, ha, hb]; rfl
      rw [Int.add_mul_emod_self_left, Int.mul_emod, hS, h1]; rfl
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, h]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination ((R : ℂ) * b * b + b * S * (2 * a * b) + b * S * b * b * Complex.I) * hI

theorem im_int_pow_ne_zero (n : ℕ) : ∀ {a b : ℤ}, a.natAbs + b.natAbs ≤ n → b ≠ 0 → ∀ k : ℕ,
    (((a : ℂ) + b * Complex.I) ^ (2 * k + 1)).im ≠ 0 := by
  induction n with
  | zero => intro a b h hb; omega
  | succ n ih =>
    intro a b h hb k
    by_cases hab : (a + b) % 2 = 1
    · obtain ⟨R, S, hS, e⟩ := exists_odd_im hab k
      rw [e]
      have : ((R : ℂ) + (b * S : ℤ) * Complex.I).im = ((b * S : ℤ) : ℝ) := by simp
      rw [this]
      exact_mod_cast mul_ne_zero hb (by omega)
    rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
    · -- both are even
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d := ⟨b / 2, by omega⟩
      have h2 := ih (a := c) (b := d) (by omega) (by omega) k
      have e : (((2 * c : ℤ) : ℂ) + ((2 * d : ℤ) : ℂ) * Complex.I) ^ (2 * k + 1)
          = ((2 ^ (2 * k + 1) : ℝ) : ℂ) * ((c : ℂ) + d * Complex.I) ^ (2 * k + 1) := by
        push_cast; rw [← mul_pow]; congr 1; ring
      rw [e, Complex.im_ofReal_mul]
      exact mul_ne_zero (by positivity) h2
    · -- both are odd, and `(a + bi)² = 2 (c + di)` with an even `c` and an odd `d`
      intro h0
      obtain ⟨c, hc⟩ : ∃ c, a * a - b * b = 2 * (2 * c) := by
        obtain ⟨r, rfl⟩ : ∃ r, a = 2 * r + 1 := ⟨a / 2, by omega⟩
        obtain ⟨s, rfl⟩ : ∃ s, b = 2 * s + 1 := ⟨b / 2, by omega⟩
        exact ⟨r * r + r - s * s - s, by ring⟩
      have hd : (2 * c + a * b) % 2 = 1 := by
        rw [Int.add_comm, Int.add_mul_emod_self_left, Int.mul_emod, hb2, show a % 2 = 1 by omega]; rfl
      obtain ⟨R, S, hS, e⟩ := exists_odd_im hd k
      have hsq : ((a : ℂ) + b * Complex.I) ^ 2 = 2 * (((2 * c : ℤ) : ℂ) + ((a * b : ℤ) : ℂ) * Complex.I) := by
        have hc' : (a : ℂ) * a - b * b = 2 * (2 * c) := by exact_mod_cast hc
        push_cast
        linear_combination hc' + (b : ℂ) * b * Complex.I_mul_I
      have e2 : (((a : ℂ) + b * Complex.I) ^ (2 * k + 1)) ^ 2
          = ((2 ^ (2 * k + 1) : ℝ) : ℂ) * ((R : ℂ) + (a * b * S : ℤ) * Complex.I) := by
        rw [← pow_mul, mul_comm (2 * k + 1), pow_mul, hsq, mul_pow, e]; push_cast; ring
      have h3 := congrArg Complex.im e2
      rw [pow_two, Complex.mul_im, h0, Complex.im_ofReal_mul] at h3
      simp only [mul_zero, zero_mul, add_zero] at h3
      have h4 : ((R : ℂ) + (a * b * S : ℤ) * Complex.I).im = ((a * b * S : ℤ) : ℝ) := by simp
      rw [h4] at h3
      have h5 : ((a * b * S : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (mul_ne_zero (by omega) hb) (by omega)
      exact mul_ne_zero (by positivity) h5 h3.symm

/-- An odd power of a Gaussian rational that is not real is not real. -/
theorem im_pow_ne_zero_of_odd {a b : ℚ} (hb : b ≠ 0) {m : ℕ} (hm : m % 2 = 1) :
    ((⟨a, b⟩ : ℂ) ^ m).im ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  have hd : (0 : ℝ) < (a.den * b.den : ℕ) := by exact_mod_cast Nat.mul_pos a.den_pos b.den_pos
  have h := im_int_pow_ne_zero _ (a := a.num * b.den) (b := b.num * a.den) le_rfl
    (mul_ne_zero (Rat.num_ne_zero.mpr hb) (by exact_mod_cast a.den_ne_zero)) k
  intro h0
  refine h ?_
  have e : (((a.num * b.den : ℤ) : ℂ) + ((b.num * a.den : ℤ) : ℂ) * Complex.I)
      = (((a.den * b.den : ℕ) : ℝ) : ℂ) * ⟨a, b⟩ := by
    have ha' : (a : ℝ) * a.den = a.num := by exact_mod_cast Rat.mul_den_eq_num a
    have hb' : (b : ℝ) * b.den = b.num := by exact_mod_cast Rat.mul_den_eq_num b
    apply Complex.ext
    · simp; rw [← ha']; ring
    · simp; rw [← hb']; ring
  rw [e, mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul, h0, mul_zero]

/-! ### The field `ℚ(i)` -/

/-- `ℚ(i)` as a subfield of `ℂ`. -/
def gaussField : Subfield ℂ where
  carrier := {z | ∃ a b : ℚ, z = ⟨a, b⟩}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c, by apply Complex.ext <;> simp⟩
  one_mem' := ⟨1, 0, by apply Complex.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by apply Complex.ext <;> simp⟩
  zero_mem' := ⟨0, 0, by apply Complex.ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by apply Complex.ext <;> simp⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨a / (a * a + b * b), -b / (a * a + b * b), ?_⟩
    apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

theorem mem_gaussField {z : ℂ} : z ∈ gaussField ↔ ∃ a b : ℚ, z = ⟨a, b⟩ := Iff.rfl

theorem irrational_or_zero_of_two_pow (sn : Bool) {x : ℂ} {k : ℕ} (hx : x ∉ gaussField)
    (hk : x ^ 2 ^ k ∈ gaussField) : partOf sn x = 0 ∨ Irrational (partOf sn x) := by
  have hI : Complex.I ∈ gaussField := ⟨0, 1, by apply Complex.ext <;> simp⟩
  have hK : ∀ y ∈ gaussField, (starRingEnd ℂ) y ∈ gaussField := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a, -b, by apply Complex.ext <;> simp⟩
  by_cases h : Irrational (partOf sn x)
  · exact Or.inr h
  · left
    unfold Irrational at h
    rw [not_not] at h
    obtain ⟨q, hq⟩ := h
    have hm : ((partOf sn x : ℝ) : ℂ) ∈ gaussField := ⟨q, 0, by rw [← hq]; apply Complex.ext <;> simp⟩
    cases sn
    · exact re_eq_zero_of_two_pow_mem gaussField hI hK hx hk hm
    · exact im_eq_zero_of_two_pow_mem gaussField hI hK hx hk hm

end Azurite
