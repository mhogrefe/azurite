/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.BetaBracket
public import Azurite.AzComplexBigExpFloat.Equiv.GammaGaussianRat
public import Azurite.AzBigExpFloat.Equiv.BetaFloatRat
public import Azurite.Theory.Transcendental.BetaComplex

@[expose] public section

/-!
# Exact parts of the complex Beta function

A part of `B(a, b)` that is a rational number can be a rounding boundary, and Ziv's loop would not end there.  `betaExactQ?` gives the
part exactly for rational parts of the arguments in three cases (`Theory/Transcendental/BetaComplex.lean`):

* `a` or `b` is a positive integer `n ≤ 64`: `B(n, z) = (n − 1)! / (z (z + 1) ⋯ (z + n − 1))` (`betaIntRat`);
* `b = conj a`: the imaginary part is `0`;
* `a + b = 1` with an integer real part of `a`: the real part is `0`.

`betaExact?` is the correctly rounded exact part for floats, which are rational numbers; it is not used where an exponent is beyond
`2^14` in absolute value (`smallExp`), since the rational numbers would be that long.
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

/-- Is `x` a positive integer at most `64`? -/
def isPosIntQ (x : AzRat) : Bool := decide (x.den = 1) && x.sign && decide (x.num ≠ 0) && decide (x.num ≤ AzNat.ofNat 64)

theorem isPosIntQ_spec {x : AzRat} (h : isPosIntQ x = true) :
    1 ≤ x.num.toNat ∧ ((AzRat.toRat x : ℚ) : ℝ) = (x.num.toNat : ℝ) := by
  unfold isPosIntQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hs⟩, hn⟩, -⟩ := h
  have h1 : x.num.toNat ≠ 0 := fun h' => hn (AzNat.toNat_injective (by rw [h', AzNat.toNat_zero]))
  refine ⟨by omega, ?_⟩
  rw [AzRat.toRat_cast_eq, hs, hd]
  simp

theorem den_one_int {x : AzRat} (hd : x.den = 1) : ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k := by
  refine ⟨if x.sign then (x.num.toNat : ℤ) else -(x.num.toNat : ℤ), ?_⟩
  rw [AzRat.toRat_cast_eq, hd]
  simp

/-- **An exact part of `B(x + iy, u + iv)`** for rational `x`, `y`, `u`, `v`, where one is known. -/
def betaExactQ? (im : Bool) (x y u v : AzRat) : Option AzRat :=
  if y.num = 0 ∧ isPosIntQ x = true then some (betaIntRat im x.num.toNat u v)
  else if v.num = 0 ∧ isPosIntQ u = true then some (betaIntRat im u.num.toNat x y)
  else if (y + v).num = 0 then
    if im then (if x = u then some 0 else none)
    else (if x.den = 1 ∧ x + u = 1 then some 0 else none)
  else none

theorem betaExactQ?_spec {im : Bool} {x y u v : AzRat}
    (hnr : ¬(((AzRat.toRat y : ℚ) : ℝ) = 0 ∧ ((AzRat.toRat v : ℚ) : ℝ) = 0)) {r : AzRat} (h : betaExactQ? im x y u v = some r) :
    ((AzRat.toRat r : ℚ) : ℝ) = partC im (Complex.Gamma ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
      * Complex.Gamma ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩
      / Complex.Gamma (⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩
        + ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩)) := by
  set xv : ℝ := ((AzRat.toRat x : ℚ) : ℝ) with hxv
  set yv : ℝ := ((AzRat.toRat y : ℚ) : ℝ) with hyv
  set uv : ℝ := ((AzRat.toRat u : ℚ) : ℝ) with huv
  set vv : ℝ := ((AzRat.toRat v : ℚ) : ℝ) with hvv
  unfold betaExactQ? at h
  by_cases h1 : y.num = 0 ∧ isPosIntQ x = true
  · rw [ite_eq_left h1] at h
    obtain rfl := Option.some.inj h
    have hy0 : yv = 0 := (AzRat.toRat_eq_zero_iff y).mpr h1.1
    obtain ⟨hn, hx⟩ := isPosIntQ_spec h1.2
    have hv0 : vv ≠ 0 := fun hc => hnr ⟨hy0, hc⟩
    have e : (⟨xv, yv⟩ : ℂ) = (x.num.toNat : ℂ) := by
      rw [hy0, hxv, hx]
      rfl
    rw [e]
    exact betaIntRat_spec im hn u v hv0
  rw [ite_eq_right h1] at h
  by_cases h2 : v.num = 0 ∧ isPosIntQ u = true
  · rw [ite_eq_left h2] at h
    obtain rfl := Option.some.inj h
    have hv0 : vv = 0 := (AzRat.toRat_eq_zero_iff v).mpr h2.1
    obtain ⟨hn, hu⟩ := isPosIntQ_spec h2.2
    have hy0 : yv ≠ 0 := fun hc => hnr ⟨hc, hv0⟩
    have e : (⟨uv, vv⟩ : ℂ) = (u.num.toNat : ℂ) := by
      rw [hv0, huv, hu]
      rfl
    rw [e, mul_comm (Complex.Gamma ⟨xv, yv⟩), add_comm (⟨xv, yv⟩ : ℂ)]
    exact betaIntRat_spec im hn x y hy0
  rw [ite_eq_right h2] at h
  by_cases h3 : (y + v).num = 0
  swap
  · rw [ite_eq_right h3] at h
    exact absurd h (by simp)
  rw [ite_eq_left h3] at h
  have hyv0 : yv + vv = 0 := by
    have := (AzRat.toRat_eq_zero_iff (y + v)).mpr h3
    rw [AzRat.toRat_add] at this
    push_cast at this
    exact this
  have hv : vv = -yv := by linarith
  cases im
  · rw [ite_eq_right (by simp)] at h
    by_cases h4 : x.den = 1 ∧ x + u = 1
    swap
    · rw [ite_eq_right h4] at h
      exact absurd h (by simp)
    rw [ite_eq_left h4] at h
    obtain rfl := Option.some.inj h
    obtain ⟨k, hk⟩ := den_one_int h4.1
    have hu : uv = 1 - xv := by
      have := congrArg (fun q => ((AzRat.toRat q : ℚ) : ℝ)) h4.2
      simp only [AzRat.toRat_add, AzRat.toRat_one] at this
      push_cast at this
      linarith
    rw [hv, hu, hxv, hk]
    simpa [partC] using (CGamma.beta_one_sub_re k yv).symm
  · rw [ite_eq_left rfl] at h
    by_cases h4 : x = u
    swap
    · rw [ite_eq_right h4] at h
      exact absurd h (by simp)
    rw [ite_eq_left h4] at h
    obtain rfl := Option.some.inj h
    have hu : uv = xv := by rw [huv, ← h4]
    rw [hv, hu]
    simpa [partC] using (CGamma.beta_conj_im xv yv).symm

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

end Azurite.AzBigExpFloat
