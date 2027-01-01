/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.BetaBracket
public import Azurite.AzComplexBigExpFloat.SumGamma
public import Azurite.AzComplexBigExpFloat.Equiv.GammaGaussianRat
public import Azurite.AzBigExpFloat.Equiv.BetaFloatRat
public import Azurite.Theory.Transcendental.BetaComplex

@[expose] public section

/-!
# Exact parts of the complex Beta function

A part of `B(a, b)` that is a rational number can be a rounding boundary, and Ziv's loop would not end there.  Two tests come before
the loop (`Theory/Transcendental/BetaComplex.lean`):

* **a part that is `0`** (`betaZeroPart` for floats, `betaZeroPartQ` for rational parts), at any size of the arguments:
  * `b = conj a`: `B` is real;
  * `a + b = 1`: `B` is real if `Re a` is a half-integer (`k + 1/2`), and purely imaginary if it is an integer;
  * `a` is real and `a + 2 Re b = 1` (or the same with `a` and `b` exchanged): `B` is real if `Re b` is a half-integer, and purely
    imaginary if it is an integer.  So `a` is an integer: `B(65, −32 + i)` is purely imaginary;
* **a rational function**: where `a` or `b` is a positive integer `n ≤ 64`, `B(n, z) = (n − 1)! / (z (z + 1) ⋯ (z + n − 1))`
  (`betaIntRat`, `betaExactQ?`).  `betaExact?` is the correctly rounded part for floats, which are rational numbers; it is not used where
  an exponent is beyond `2^14` in absolute value (`smallExp`), since the rational numbers would be that long.

For any positive integer `n` the rational function is also the fallback of the loop (`betaIntRound`, `betaIntRoundQ`): the loop is
cheaper for a large `n`, but it does not end where a part is a rounding boundary.  It gets a number of doublings (`betaIntFuel`) after
which the exact value costs less than going on.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-- The real and the imaginary part of `∏_{j<n} (x + j + iy)`. -/
def risingQ (x y : AzRat) : ℕ → AzRat × AzRat
  | 0 => (1, 0)
  | n + 1 => ((risingQ x y n).1 * (x + (n : AzRat)) - (risingQ x y n).2 * y,
      (risingQ x y n).1 * y + (risingQ x y n).2 * (x + (n : AzRat)))

theorem risingQ_spec (x y : AzRat) (n : ℕ) :
    (⟨((AzRat.toRat (risingQ x y n).1 : ℚ) : ℝ), ((AzRat.toRat (risingQ x y n).2 : ℚ) : ℝ)⟩ : ℂ)
      = ∏ j ∈ range n, ((⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩ : ℂ) + j) := by
  induction n with
  | zero =>
    simp only [risingQ, range_zero, prod_empty]
    apply Complex.ext <;> simp
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    apply Complex.ext
    · simp only [risingQ, AzRat.toRat_sub, AzRat.toRat_mul, AzRat.toRat_add, AzRat.toRat_natCast, Complex.mul_re, Complex.add_re,
        Complex.natCast_re, Complex.add_im, Complex.natCast_im]
      push_cast
      ring
    · simp only [risingQ, AzRat.toRat_mul, AzRat.toRat_add, AzRat.toRat_natCast, Complex.mul_im, Complex.add_re,
        Complex.natCast_re, Complex.add_im, Complex.natCast_im]
      push_cast
      ring

/-- A part of `(n − 1)! / ∏_{j<n} (x + j + iy)`. -/
def betaIntRat (im : Bool) (n : ℕ) (x y : AzRat) : AzRat :=
  if im then -((((n - 1).factorial : ℕ) : AzRat) * (risingQ x y n).2)
      / ((risingQ x y n).1 * (risingQ x y n).1 + (risingQ x y n).2 * (risingQ x y n).2)
  else (((n - 1).factorial : ℕ) : AzRat) * (risingQ x y n).1
      / ((risingQ x y n).1 * (risingQ x y n).1 + (risingQ x y n).2 * (risingQ x y n).2)

theorem betaIntRat_spec (im : Bool) {n : ℕ} (hn : 1 ≤ n) (x y : AzRat) (hy : ((AzRat.toRat y : ℚ) : ℝ) ≠ 0) :
    ((AzRat.toRat (betaIntRat im n x y) : ℚ) : ℝ) = partC im (Complex.Gamma (n : ℂ)
      * Complex.Gamma ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
      / Complex.Gamma ((n : ℂ) + ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩)) := by
  rw [CGamma.beta_nat_left (by simpa using hy) hn, ← risingQ_spec]
  cases im
  · simp only [betaIntRat, partC, Bool.false_eq_true, ↓reduceIte, AzRat.toRat_div, AzRat.toRat_mul, AzRat.toRat_add,
      AzRat.toRat_natCast, Complex.div_re, Complex.natCast_re, Complex.natCast_im, Complex.normSq_mk]
    push_cast
    ring
  · simp only [betaIntRat, partC, ↓reduceIte, AzRat.toRat_div, AzRat.toRat_mul, AzRat.toRat_add, AzRat.toRat_neg,
      AzRat.toRat_natCast, Complex.div_im, Complex.natCast_re, Complex.natCast_im, Complex.normSq_mk]
    push_cast
    ring

/-- Is `x` a positive integer? -/
def isPosIntAnyQ (x : AzRat) : Bool := decide (x.den = 1) && x.sign && decide (x.num ≠ 0)

theorem isPosIntAnyQ_spec {x : AzRat} (h : isPosIntAnyQ x = true) :
    1 ≤ x.num.toNat ∧ ((AzRat.toRat x : ℚ) : ℝ) = (x.num.toNat : ℝ) := by
  unfold isPosIntAnyQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hs⟩, hn⟩ := h
  have h1 : x.num.toNat ≠ 0 := fun h' => hn (AzNat.toNat_injective (by rw [h', AzNat.toNat_zero]))
  refine ⟨by omega, ?_⟩
  rw [AzRat.toRat_cast_eq, hs, hd]
  simp

/-- Is `x` a positive integer at most `64`? -/
def isPosIntQ (x : AzRat) : Bool := isPosIntAnyQ x && decide (x.num ≤ AzNat.ofNat 64)

theorem isPosIntQ_spec {x : AzRat} (h : isPosIntQ x = true) :
    1 ≤ x.num.toNat ∧ ((AzRat.toRat x : ℚ) : ℝ) = (x.num.toNat : ℝ) :=
  isPosIntAnyQ_spec (Bool.and_eq_true_iff.mp h).1

/-- A rational with denominator `1` is an integer. -/
theorem den_one_int {x : AzRat} (hd : x.den = 1) : ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k := by
  refine ⟨if x.sign then (x.num.toNat : ℤ) else -(x.num.toNat : ℤ), ?_⟩
  rw [AzRat.toRat_cast_eq, hd]
  simp

/-- **A part of `B(x + iy, u + iv)` as a rational number** for rational `x`, `y`, `u`, `v`, where one of the two arguments is a positive
integer `n`.  The numbers have about `n` times the bits of the other argument. -/
def betaIntQ? (im : Bool) (x y u v : AzRat) : Option AzRat :=
  if y.num = 0 ∧ isPosIntAnyQ x = true then some (betaIntRat im x.num.toNat u v)
  else if v.num = 0 ∧ isPosIntAnyQ u = true then some (betaIntRat im u.num.toNat x y)
  else none

theorem betaIntQ?_spec {im : Bool} {x y u v : AzRat}
    (hnr : ¬(((AzRat.toRat y : ℚ) : ℝ) = 0 ∧ ((AzRat.toRat v : ℚ) : ℝ) = 0)) {r : AzRat} (h : betaIntQ? im x y u v = some r) :
    ((AzRat.toRat r : ℚ) : ℝ) = partC im (Complex.Gamma ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
      * Complex.Gamma ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩
      / Complex.Gamma (⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
        + ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩)) := by
  set xv : ℝ := ((AzRat.toRat x : ℚ) : ℝ) with hxv
  set yv : ℝ := ((AzRat.toRat y : ℚ) : ℝ) with hyv
  set uv : ℝ := ((AzRat.toRat u : ℚ) : ℝ) with huv
  set vv : ℝ := ((AzRat.toRat v : ℚ) : ℝ) with hvv
  unfold betaIntQ? at h
  by_cases h1 : y.num = 0 ∧ isPosIntAnyQ x = true
  · rw [ite_eq_left h1] at h
    obtain rfl := Option.some.inj h
    have hy0 : yv = 0 := (AzRat.toRat_eq_zero_iff y).mpr h1.1
    obtain ⟨hn, hx⟩ := isPosIntAnyQ_spec h1.2
    have hv0 : vv ≠ 0 := fun hc => hnr ⟨hy0, hc⟩
    have e : (⟨xv, yv⟩ : ℂ) = (x.num.toNat : ℂ) := by
      rw [hy0, hxv, hx]
      rfl
    rw [e]
    exact betaIntRat_spec im hn u v hv0
  rw [ite_eq_right h1] at h
  by_cases h2 : v.num = 0 ∧ isPosIntAnyQ u = true
  · rw [ite_eq_left h2] at h
    obtain rfl := Option.some.inj h
    have hv0 : vv = 0 := (AzRat.toRat_eq_zero_iff v).mpr h2.1
    obtain ⟨hn, hu⟩ := isPosIntAnyQ_spec h2.2
    have hy0 : yv ≠ 0 := fun hc => hnr ⟨hc, hv0⟩
    have e : (⟨uv, vv⟩ : ℂ) = (u.num.toNat : ℂ) := by
      rw [hv0, huv, hu]
      rfl
    rw [e, mul_comm (Complex.Gamma ⟨xv, yv⟩), add_comm (⟨xv, yv⟩ : ℂ)]
    exact betaIntRat_spec im hn x y hy0
  rw [ite_eq_right h2] at h
  exact absurd h (by simp)

/-- **An exact part of `B(x + iy, u + iv)`** for rational `x`, `y`, `u`, `v`, where one of the two arguments is a positive integer at
most `64`. -/
def betaExactQ? (im : Bool) (x y u v : AzRat) : Option AzRat :=
  if (y.num = 0 ∧ isPosIntQ x = true) ∨ (v.num = 0 ∧ isPosIntQ u = true) then betaIntQ? im x y u v else none

theorem betaExactQ?_spec {im : Bool} {x y u v : AzRat}
    (hnr : ¬(((AzRat.toRat y : ℚ) : ℝ) = 0 ∧ ((AzRat.toRat v : ℚ) : ℝ) = 0)) {r : AzRat} (h : betaExactQ? im x y u v = some r) :
    ((AzRat.toRat r : ℚ) : ℝ) = partC im (Complex.Gamma ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
      * Complex.Gamma ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩
      / Complex.Gamma (⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
        + ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩)) := by
  unfold betaExactQ? at h
  split_ifs at h
  exact betaIntQ?_spec hnr h

/-- Is `x + iy` or `u + iv` a positive integer? -/
def betaIntArgQ (x y u v : AzRat) : Bool := (decide (y.num = 0) && isPosIntAnyQ x) || (decide (v.num = 0) && isPosIntAnyQ u)

/-- **The correctly rounded part of `B(x + iy, u + iv)` from its exact value**, where an argument is a positive integer (`NaN`
elsewhere).  Ziv's loop hands over to it. -/
def betaIntRoundQ (im : Bool) (x y u v : AzRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match betaIntQ? im x y u v with
  | some r => ofAzRatRound r p mode
  | none => (nan, .eq)

theorem betaIntRoundQ_eq {im : Bool} {x y u v : AzRat}
    (hnr : ¬(((AzRat.toRat y : ℚ) : ℝ) = 0 ∧ ((AzRat.toRat v : ℚ) : ℝ) = 0)) (h : betaIntArgQ x y u v = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaIntRoundQ im x y u v p mode
      = roundVal p mode (some ((partC im (Complex.Gamma ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
        * Complex.Gamma ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩
        / Complex.Gamma (⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
          + ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩)) : ℝ) : EReal)) := by
  obtain ⟨r, hr⟩ : ∃ r, betaIntQ? im x y u v = some r := by
    unfold betaIntArgQ at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold betaIntQ?
    by_cases h1 : y.num = 0 ∧ isPosIntAnyQ x = true
    · exact ⟨_, ite_eq_left h1⟩
    · rw [ite_eq_right h1, ite_eq_left (h.resolve_left h1)]
      exact ⟨_, rfl⟩
  unfold betaIntRoundQ
  rw [hr, ← betaIntQ?_spec hnr hr]
  exact ofAzRatRound_eq_roundVal _ _ _

/-- **How many doublings Ziv's loop gets before the exact value is computed**, for an integer below `2^e`, another argument of `s` bits,
and a start at `p + zivGuardBits` bits: until the working precision is about `1/16` of the bits
`2^e (s + e)` of the exact value.  (An estimate of where the costs meet, not measured; it does not affect the results.) -/
def betaIntFuel (e s p : ℕ) : ℕ := max 1 (e + (s + e).log2 - (p + zivGuardBits).log2 - 4)

/-! ### Parts that are zero -/

/-- The arguments `x + iy`, `u + iv` where the real part (`im = false`) or the imaginary part (`im = true`) of `B` is `0` by symmetry. -/
def BetaZero (im : Bool) (x y u v : ℝ) : Prop :=
  (y = 0 ∧ u + u + x = 1 ∧ if im then ∃ k : ℤ, u = k + 1 / 2 else ∃ k : ℤ, u = k) ∨
  (v = 0 ∧ x + x + u = 1 ∧ if im then ∃ k : ℤ, x = k + 1 / 2 else ∃ k : ℤ, x = k) ∨
  (y + v = 0 ∧ ((x + u = 1 ∧ if im then ∃ k : ℤ, x = k + 1 / 2 else ∃ k : ℤ, x = k) ∨ (im = true ∧ x = u)))

theorem partC_line {im : Bool} {b : ℝ} (hb : b ≠ 0) {x : ℝ}
    (h : if im then ∃ k : ℤ, x = k + 1 / 2 else ∃ k : ℤ, x = k) :
    partC im (Complex.Gamma ⟨1 - 2 * x, 0⟩ * Complex.Gamma ⟨x, b⟩ / Complex.Gamma (⟨1 - 2 * x, 0⟩ + ⟨x, b⟩)) = 0 := by
  cases im
  · exact CGamma.beta_line_re hb (by simpa using h)
  · exact CGamma.beta_line_im hb (by simpa using h)

theorem partC_eq_zero_of_betaZero {im : Bool} {x y u v : ℝ} (hnr : ¬(y = 0 ∧ v = 0)) (h : BetaZero im x y u v) :
    partC im (Complex.Gamma ⟨x, y⟩ * Complex.Gamma ⟨u, v⟩ / Complex.Gamma (⟨x, y⟩ + ⟨u, v⟩)) = 0 := by
  rcases h with ⟨hy, h1, h2⟩ | ⟨hv, h1, h2⟩ | ⟨h0, ⟨h1, h2⟩ | ⟨rfl, rfl⟩⟩
  · obtain rfl : x = 1 - 2 * u := by linarith
    subst hy
    exact partC_line (fun hv => hnr ⟨rfl, hv⟩) h2
  · obtain rfl : u = 1 - 2 * x := by linarith
    subst hv
    rw [mul_comm (Complex.Gamma ⟨x, y⟩), add_comm (⟨x, y⟩ : ℂ)]
    exact partC_line (fun hy => hnr ⟨hy, rfl⟩) h2
  · obtain rfl : v = -y := by linarith
    obtain rfl : u = 1 - x := by linarith
    cases im
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = k := by simpa using h2
      exact CGamma.beta_one_sub_re k y
    · exact CGamma.beta_one_sub_im (by simpa using h2) y
  · obtain rfl : v = -y := by linarith
    exact CGamma.beta_conj_im x y

/-- A number whose double is an integer, and that is none, is a half-integer. -/
theorem half_int_of_double {x : ℝ} (h2 : ∃ k : ℤ, x + x = k) (h1 : ¬ ∃ k : ℤ, x = k) : ∃ k : ℤ, x = k + 1 / 2 := by
  obtain ⟨m, hm⟩ := h2
  rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
  · refine absurd ⟨k, ?_⟩ h1
    rw [hk] at hm
    push_cast at hm
    linarith
  · refine ⟨k, ?_⟩
    rw [hk] at hm
    push_cast at hm
    linarith

/-- Is the rational `x` a half-integer (`im = true`) or an integer (`im = false`)? -/
def zeroLineQ (im : Bool) (x : AzRat) : Bool := if im then decide ((x + x).den = 1) && !decide (x.den = 1) else decide (x.den = 1)

theorem zeroLineQ_spec {im : Bool} {x : AzRat} (h : zeroLineQ im x = true) :
    if im then ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k + 1 / 2 else ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k := by
  unfold zeroLineQ at h
  cases im
  · exact den_one_int (by simpa using h)
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine half_int_of_double ?_ (not_exists_int_of_den_ne_one x h.2)
    obtain ⟨k, hk⟩ := den_one_int h.1
    refine ⟨k, ?_⟩
    rw [← hk, AzRat.toRat_add]
    push_cast
    rfl

/-- **Is a part of `B(x + iy, u + iv)` zero by symmetry?**  For rational `x`, `y`, `u`, `v`. -/
def betaZeroPartQ (im : Bool) (x y u v : AzRat) : Bool :=
  (decide (y.num = 0) && decide (u + u + x = 1) && zeroLineQ im u) ||
  (decide (v.num = 0) && decide (x + x + u = 1) && zeroLineQ im x) ||
  (decide ((y + v).num = 0) && ((decide (x + u = 1) && zeroLineQ im x) || (im && decide (x = u))))

theorem betaZeroPartQ_spec {im : Bool} {x y u v : AzRat}
    (hnr : ¬(((AzRat.toRat y : ℚ) : ℝ) = 0 ∧ ((AzRat.toRat v : ℚ) : ℝ) = 0)) (h : betaZeroPartQ im x y u v = true) :
    partC im (Complex.Gamma ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
      * Complex.Gamma ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩
      / Complex.Gamma (⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
        + ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩)) = 0 := by
  refine partC_eq_zero_of_betaZero hnr ?_
  have z : ∀ q : AzRat, q.num = 0 → ((AzRat.toRat q : ℚ) : ℝ) = 0 := fun q hq => by
    exact_mod_cast (AzRat.toRat_eq_zero_iff q).mpr hq
  have s1 : ∀ q r : AzRat, q + r = 1 → ((AzRat.toRat q : ℚ) : ℝ) + ((AzRat.toRat r : ℚ) : ℝ) = 1 := fun q r hq => by
    have := congrArg (fun t => ((AzRat.toRat t : ℚ) : ℝ)) hq
    simp only [AzRat.toRat_add, AzRat.toRat_one] at this
    exact_mod_cast this
  have sa : ∀ q r : AzRat, ((AzRat.toRat (q + r) : ℚ) : ℝ) = ((AzRat.toRat q : ℚ) : ℝ) + ((AzRat.toRat r : ℚ) : ℝ) := fun q r => by
    rw [AzRat.toRat_add]
    push_cast
    rfl
  unfold betaZeroPartQ at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact Or.inl ⟨z _ h1, by rw [← sa]; exact s1 _ _ h2, zeroLineQ_spec h3⟩
  · exact Or.inr (Or.inl ⟨z _ h1, by rw [← sa]; exact s1 _ _ h2, zeroLineQ_spec h3⟩)
  · exact Or.inr (Or.inr ⟨by rw [← sa]; exact z _ h1, Or.inl ⟨s1 _ _ h2, zeroLineQ_spec h3⟩⟩)
  · exact Or.inr (Or.inr ⟨by rw [← sa]; exact z _ h1, Or.inr ⟨h2, by rw [h3]⟩⟩)

/-- Is the finite float `x` a half-integer (`im = true`) or an integer (`im = false`)? -/
def zeroLine (im : Bool) (x : AzBigExpFloat) : Bool := if im then isInteger (exactAdd x x) && !isInteger x else isInteger x

theorem zeroLine_spec {im : Bool} {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (h : zeroLine im x = true) :
    if im then ∃ k : ℤ, xv = k + 1 / 2 else ∃ k : ℤ, xv = k := by
  unfold zeroLine at h
  cases im
  · exact (isInteger_iff_of_toVal hx).mp (by simpa using h)
  · simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine half_int_of_double ((isInteger_iff_of_toVal (toVal_exactAdd_coe hx hx)).mp h.1) fun hc => ?_
    rw [(isInteger_iff_of_toVal hx).mpr hc] at h
    exact Bool.noConfusion h.2

/-- **Is a part of `B(ar + i ai, br + i bi)` zero by symmetry?**  For finite floats. -/
def betaZeroPart (im : Bool) (ar ai br bi : AzBigExpFloat) : Bool :=
  (ai.isZero && isZeroSum [br, br, ar, -one] && zeroLine im br) ||
  (bi.isZero && isZeroSum [ar, ar, br, -one] && zeroLine im ar) ||
  (isZeroSum [ai, bi] && ((isZeroSum [ar, br, -one] && zeroLine im ar) || (im && le ar br && le br ar)))

theorem betaZeroPart_spec {im : Bool} {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (hnr : ¬(b = 0 ∧ d = 0)) (h : betaZeroPart im ar ai br bi = true) :
    partC im (Complex.Gamma ⟨a, b⟩ * Complex.Gamma ⟨c, d⟩ / Complex.Gamma (⟨a, b⟩ + ⟨c, d⟩)) = 0 := by
  refine partC_eq_zero_of_betaZero hnr ?_
  have z : ∀ {x : AzBigExpFloat} {xv : ℝ}, x.toVal = some (xv : EReal) → x.isZero = true → xv = 0 := fun hx h0 => by
    rw [isZero_iff_toVal, hx] at h0
    exact_mod_cast Option.some.inj h0
  unfold betaZeroPart at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  have m1 := toVal_neg_of_coe toVal_one'
  have s3 : ∀ {x y z : AzBigExpFloat} {xv yv zv : ℝ}, x.toVal = some (xv : EReal) → y.toVal = some (yv : EReal) → z.toVal = some (zv : EReal) →
      isZeroSum [x, y, z, -one] = true → xv + yv + zv = 1 := fun hx hy hz h => by
    have := (isZeroSum_iff (ListV.cons hx (ListV.cons hy (ListV.cons hz (ListV.single m1))))).mp h
    linarith
  rcases h with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, ⟨h2, h3⟩ | ⟨⟨h2, h3⟩, h4⟩⟩
  · exact Or.inl ⟨z hai h1, s3 hbr hbr har h2, zeroLine_spec hbr h3⟩
  · exact Or.inr (Or.inl
      ⟨z hbi h1, s3 har har hbr h2, zeroLine_spec har h3⟩)
  · exact Or.inr (Or.inr ⟨(isZeroSum_iff (listV_pair hai hbi)).mp h1,
      Or.inl ⟨by have := (isZeroSum_iff (ListV.cons har (ListV.cons hbr (ListV.single m1)))).mp h2; linarith, zeroLine_spec har h3⟩⟩)
  · exact Or.inr (Or.inr ⟨(isZeroSum_iff (listV_pair hai hbi)).mp h1,
      Or.inr ⟨h2, le_antisymm ((le_eq_true_iff har hbr).mp h3) ((le_eq_true_iff hbr har).mp h4)⟩⟩)

/-! ### Floats -/

/-- Is the exponent of `x` at most `2^14` in absolute value? -/
def smallExp (x : AzBigExpFloat) : Bool := x.isZero || decide ((expOf x).abs.toNat ≤ 16384)

/-- **An exact part of `B(ar + i ai, br + i bi)`**, correctly rounded, where one is known and the exponents are small. -/
def betaExact? (im : Bool) (ar ai br bi : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if smallExp ar && smallExp ai && smallExp br && smallExp bi then
    match ar.toAzRat?, ai.toAzRat?, br.toAzRat?, bi.toAzRat? with
    | some x, some y, some u, some v => (betaExactQ? im x y u v).map fun r => ofAzRatRound r p mode
    | _, _, _, _ => none
  else none

theorem betaExact?_spec {im : Bool} {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (hnr : ¬(b = 0 ∧ d = 0)) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (h : betaExact? im ar ai br bi p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma ⟨a, b⟩ * Complex.Gamma ⟨c, d⟩ / Complex.Gamma (⟨a, b⟩ + ⟨c, d⟩)) : ℝ) : EReal)) := by
  unfold betaExact? at h
  split_ifs at h
  split at h
  · next x y u v hx hy hu hv =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    have ex := toRat_of_toAzRat? hx har
    have ey := toRat_of_toAzRat? hy hai
    have eu := toRat_of_toAzRat? hu hbr
    have ev := toRat_of_toAzRat? hv hbi
    have := betaExactQ?_spec (im := im) (x := x) (y := y) (u := u) (v := v) (by rw [ey, ev]; exact hnr) hq
    rw [ex, ey, eu, ev] at this
    rw [ofAzRatRound_eq_roundVal, this]
  · exact absurd h (by simp)

/-- Is one of the finite floats `ar + i ai`, `br + i bi` a positive integer? -/
def betaIntArg (ar ai br bi : AzBigExpFloat) : Bool :=
  (ai.isZero && isInteger ar && lt zero ar) || (bi.isZero && isInteger br && lt zero br)

/-- `betaIntRoundQ` for finite floats, at any size of the exponents. -/
def betaIntRound (im : Bool) (ar ai br bi : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match ar.toAzRat?, ai.toAzRat?, br.toAzRat?, bi.toAzRat? with
  | some x, some y, some u, some v => betaIntRoundQ im x y u v p mode
  | _, _, _, _ => (nan, .eq)

theorem isPosIntAnyQ_of {x : AzRat} (h0 : 0 < ((AzRat.toRat x : ℚ) : ℝ)) (h1 : ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k) :
    isPosIntAnyQ x = true := by
  have hn : x.num ≠ 0 := fun h => by
    rw [coe_toRat_eq_zero_of_num_eq_zero x h] at h0
    exact lt_irrefl _ h0
  have hd : x.den = 1 := by
    by_contra hd
    exact not_exists_int_of_den_ne_one x hd h1
  unfold isPosIntAnyQ
  simp [hn, hd, (toRat_sign_iff x hn).mpr h0]

theorem betaIntRound_eq {im : Bool} {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (hnr : ¬(b = 0 ∧ d = 0)) (h : betaIntArg ar ai br bi = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaIntRound im ar ai br bi p mode
      = roundVal p mode (some ((partC im (Complex.Gamma ⟨a, b⟩ * Complex.Gamma ⟨c, d⟩ / Complex.Gamma (⟨a, b⟩ + ⟨c, d⟩)) : ℝ) : EReal)) := by
  obtain ⟨x, hx, ex⟩ := exists_toAzRat? har
  obtain ⟨y, hy, ey⟩ := exists_toAzRat? hai
  obtain ⟨u, hu, eu⟩ := exists_toAzRat? hbr
  obtain ⟨v, hv, ev⟩ := exists_toAzRat? hbi
  have z : ∀ {t : AzBigExpFloat} {tv : ℝ} {q : AzRat}, t.toVal = some (tv : EReal) → ((AzRat.toRat q : ℚ) : ℝ) = tv →
      t.isZero = true → q.num = 0 := fun {t tv q} ht e h0 => by
    rw [isZero_iff_toVal, ht] at h0
    have h1 : tv = 0 := by exact_mod_cast Option.some.inj h0
    rw [← e] at h1
    exact (AzRat.toRat_eq_zero_iff _).mp (by exact_mod_cast h1)
  have hQ : betaIntArgQ x y u v = true := by
    unfold betaIntArg at h
    unfold betaIntArgQ
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨z hai ey h1, isPosIntAnyQ_of (by rw [ex]; exact (lt_eq_true_iff toVal_zero' har).mp h3)
        (by rw [ex]; exact (isInteger_iff_of_toVal har).mp h2)⟩
    · exact Or.inr ⟨z hbi ev h1, isPosIntAnyQ_of (by rw [eu]; exact (lt_eq_true_iff toVal_zero' hbr).mp h3)
        (by rw [eu]; exact (isInteger_iff_of_toVal hbr).mp h2)⟩
  unfold betaIntRound
  rw [hx, hy, hu, hv]
  have := betaIntRoundQ_eq (im := im) (x := x) (y := y) (u := u) (v := v) (by rw [ey, ev]; exact hnr) hQ p mode
  rwa [ex, ey, eu, ev] at this

/-- The bits of a finite float as a rational number, at most. -/
def ratBits (x : AzBigExpFloat) : ℕ := x.precision?.getD 1 + (expOf x).abs.toNat

/-- `betaIntFuel` for floats. -/
def betaIntLevels (ar ai br bi : AzBigExpFloat) (p : ℕ) : ℕ :=
  if ai.isZero then betaIntFuel (expOf ar).abs.toNat (ratBits br + ratBits bi) p
  else betaIntFuel (expOf br).abs.toNat (ratBits ar + ratBits ai) p

end Azurite.AzBigExpFloat
