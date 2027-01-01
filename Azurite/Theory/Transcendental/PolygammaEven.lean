/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.PolygammaValues
public import Mathlib.NumberTheory.Niven

@[expose] public section

/-!
# The polygamma functions of even order at rationals with denominator `3`, `4`, `6`

For an even `n ≥ 2` and a rational `x` with denominator `3`, `4` or `6`,

`ψ⁽ⁿ⁾(x) = ρ + r ψ⁽ⁿ⁾(1) + β π^(n+1)`

with `ρ, r` rational, `r ≠ 0`, and `β` algebraic (`polygammaR_rat_eq`).  Two facts give this:

* the reflection formula (DLMF 5.15.6), `ψ⁽ⁿ⁾(1 − x) − ψ⁽ⁿ⁾(x) = π dⁿ cot(πx)/dxⁿ` for an even
  `n`, where the derivative is `πⁿ` times an integer polynomial in `cot(πx)`
  (`iteratedDeriv_cot_pi`, `polygammaR_reflect_even`), an algebraic number at a rational `x`;
* the multiplication formula (DLMF 5.15.7), `∑_{k=1}^{m} ψ⁽ⁿ⁾(k/m) = m^(n+1) ψ⁽ⁿ⁾(1)`
  (`sum_polygammaR_div`), which for `m = 3, 4, 6` leaves `ψ⁽ⁿ⁾(a/m) + ψ⁽ⁿ⁾(1 − a/m)` as a
  rational multiple of `ψ⁽ⁿ⁾(1)` (the other terms are `ψ⁽ⁿ⁾(1)`, `ψ⁽ⁿ⁾(1/2)` and the sum for
  `m = 3`).

As `ψ⁽ⁿ⁾(1) = −n! ζ(n + 1)`, the value is irrational as soon as `ζ(n + 1)` is not of the form
`c + β π^(n+1)` with `c`, `β` algebraic (`PiZetaIndep`, `irrational_polygammaR_rat_of_indep`):
that is the algebraic independence of `π` and the odd zeta values.
-/

namespace Azurite

open Finset Polynomial
open scoped Nat

/-! ### The derivatives of the cotangent -/

/-- `dⁿ cot(πz)/dzⁿ = πⁿ Pₙ(cot(πz))`: `P₀ = X`, `Pₙ₊₁ = −(1 + X²) Pₙ′`. -/
noncomputable def cotPoly : ℕ → ℤ[X]
  | 0 => X
  | n + 1 => -(1 + X ^ 2) * derivative (cotPoly n)

theorem hasDerivAt_cot_pi {z : ℂ} (hz : Complex.sin (Real.pi * z) ≠ 0) :
    HasDerivAt (fun w : ℂ => Complex.cot (Real.pi * w))
      (-(Real.pi : ℂ) * (1 + Complex.cot (Real.pi * z) ^ 2)) z := by
  have e : (fun w : ℂ => Complex.cot (Real.pi * w)) =
      fun w => Complex.cos (Real.pi * w) / Complex.sin (Real.pi * w) :=
    funext fun w => Complex.cot_eq_cos_div_sin _
  rw [e, Complex.cot_eq_cos_div_sin]
  have hc : HasDerivAt (fun w : ℂ => Complex.cos (Real.pi * w))
      (-Complex.sin (Real.pi * z) * Real.pi) z := by
    simpa using ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).ccos
  have hs : HasDerivAt (fun w : ℂ => Complex.sin (Real.pi * w))
      (Complex.cos (Real.pi * z) * Real.pi) z := by
    simpa using ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).csin
  convert hc.div hs hz using 1
  field_simp
  ring

/-- **The derivatives of `cot(πz)`.** -/
theorem iteratedDeriv_cot_pi (n : ℕ) {z : ℂ} (hz : Complex.sin (Real.pi * z) ≠ 0) :
    iteratedDeriv n (fun w : ℂ => Complex.cot (Real.pi * w)) z =
      (Real.pi : ℂ) ^ n * aeval (Complex.cot (Real.pi * z)) (cotPoly n) := by
  induction n generalizing z with
  | zero => simp [cotPoly]
  | succ n ih =>
    have hU : IsOpen {w : ℂ | Complex.sin (Real.pi * w) ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have heq : iteratedDeriv n (fun w : ℂ => Complex.cot (Real.pi * w)) =ᶠ[nhds z]
        fun w => (Real.pi : ℂ) ^ n * aeval (Complex.cot (Real.pi * w)) (cotPoly n) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => ih hw
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have h1 := ((cotPoly n).hasDerivAt_aeval (Complex.cot (Real.pi * z))).comp z
      (hasDerivAt_cot_pi hz)
    have h2 : HasDerivAt
        (fun w => (Real.pi : ℂ) ^ n * aeval (Complex.cot (Real.pi * w)) (cotPoly n)) _ z :=
      h1.const_mul ((Real.pi : ℂ) ^ n)
    rw [h2.deriv]
    simp only [cotPoly, map_mul, map_neg, map_add, map_one, map_pow, aeval_X]
    ring

/-- **DLMF 5.15.6 for an even order, on the real line**:
`ψ⁽ⁿ⁾(1 − x) − ψ⁽ⁿ⁾(x) = π^(n+1) Pₙ(cot(πx))`. -/
theorem polygammaR_reflect_even {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ m) :
    polygammaR n (1 - x) - polygammaR n x =
      Real.pi ^ (n + 1) * aeval (Real.cot (Real.pi * x)) (cotPoly n) := by
  have hz : ∀ m : ℤ, (x : ℂ) ≠ m := fun m hm => hx m (by exact_mod_cast hm)
  have h := DLMF.dlmf_5_15_6 hn1 hz
  have hs : Complex.sin (Real.pi * (x : ℂ)) ≠ 0 := fun h0 => by
    obtain ⟨m, hm⟩ := (DLMF.sin_pi_eq_zero_iff _).mp h0
    exact hz m hm
  rw [iteratedDeriv_cot_pi n hs] at h
  have e1 : (-1 : ℂ) ^ (n - 1) = -1 := by
    obtain ⟨k, hk⟩ := hn
    have : n - 1 = 2 * (k - 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]
    simp
  have e2 : (-1 : ℂ) ^ n = 1 := hn.neg_one_pow
  have e3 : aeval (Complex.cot (Real.pi * (x : ℂ))) (cotPoly n) =
      ((aeval (Real.cot (Real.pi * x)) (cotPoly n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cot]
    exact aeval_algebraMap_apply ℂ (Real.cot (Real.pi * x)) (cotPoly n)
  rw [e1, e2, e3] at h
  have e4 : ((1 : ℂ) - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  have e5 : (1 : ℂ) * Real.pi * ((Real.pi : ℂ) ^ n *
      ((aeval (Real.cot (Real.pi * x)) (cotPoly n) : ℝ) : ℂ)) =
      ((Real.pi ^ (n + 1) * aeval (Real.cot (Real.pi * x)) (cotPoly n) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e4, e5] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re] at h'
  simp only [Complex.add_re, neg_mul, one_mul, Complex.neg_re] at h'
  unfold polygammaR
  linarith only [h']

/-! ### The multiplication formula at `1/m` -/

/-- **DLMF 5.15.7 at `z = 1/m`**: `∑_{k=1}^{m} ψ⁽ⁿ⁾(k/m) = m^(n+1) ψ⁽ⁿ⁾(1)`. -/
theorem sum_polygammaR_div {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ k ∈ range m, polygammaR n (((k : ℝ) + 1) / m) = (m : ℝ) ^ (n + 1) * polygammaR n 1 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1 : (m : ℂ) * (1 / (m : ℂ)) = ((1 : ℝ) : ℂ) := by
    rw [mul_one_div_cancel hm0]
    norm_num
  have hp : (m : ℂ) * (1 / (m : ℂ)) ∉ DLMF.gammaPoles := by
    rw [h1]
    exact not_mem_gammaPoles_ofReal fun k hk => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have h := DLMF.dlmf_5_15_7 hn hm hp
  rw [h1] at h
  have e : ∀ k : ℕ, (1 / (m : ℂ) + (k : ℂ) / m) = ((((k : ℝ) + 1) / m : ℝ) : ℂ) := fun k => by
    push_cast
    field_simp
    ring
  simp only [e] at h
  have hs : ∑ k ∈ range m, DLMF.polygamma n ((((k : ℝ) + 1) / m : ℝ) : ℂ) =
      (((m : ℝ) ^ (n + 1) : ℝ) : ℂ) * DLMF.polygamma n ((1 : ℝ) : ℂ) := by
    rw [h]
    push_cast
    field_simp
  have h' := congrArg Complex.re hs
  rw [Complex.re_ofReal_mul, Complex.re_sum] at h'
  exact h'

/-! ### Algebraic numbers -/

/-- `cot(πq)` is algebraic for a rational `q`. -/
theorem isAlgebraic_cot_pi_mul_rat (q : ℚ) : IsAlgebraic ℚ (Real.cot (Real.pi * q)) := by
  rw [Real.cot_eq_cos_div_sin, mul_comm, div_eq_mul_inv]
  exact ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp (Real.isAlgebraic_cos_rat_mul_pi q)).mul
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp (Real.isAlgebraic_sin_rat_mul_pi q)).inv

/-- The value of an integer polynomial at an algebraic number is algebraic. -/
theorem isAlgebraic_aeval_int {a : ℝ} (ha : IsAlgebraic ℚ a) (p : ℤ[X]) :
    IsAlgebraic ℚ (aeval a p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial k c =>
    rw [aeval_monomial]
    have e : algebraMap ℤ ℝ c = algebraMap ℚ ℝ (c : ℚ) := by simp
    rw [e]
    exact (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (c : ℚ)).mul (ha.pow k)

/-! ### The values -/

/-- A pair `x`, `1 − x` whose values sum to a multiple of `ψ⁽ⁿ⁾(1)`. -/
theorem polygammaR_pair {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) {x : ℚ}
    (hx : ∀ m : ℤ, (x : ℝ) ≠ m) {r : ℚ}
    (hsum : polygammaR n (x : ℝ) + polygammaR n (1 - (x : ℝ)) = r * polygammaR n 1) :
    (∃ β : ℝ, IsAlgebraic ℚ β ∧
      polygammaR n (x : ℝ) = (r / 2 : ℚ) * polygammaR n 1 + β * Real.pi ^ (n + 1)) ∧
    ∃ β : ℝ, IsAlgebraic ℚ β ∧
      polygammaR n (1 - (x : ℝ)) = (r / 2 : ℚ) * polygammaR n 1 + β * Real.pi ^ (n + 1) := by
  have hd := polygammaR_reflect_even hn hn1 hx
  have hA := isAlgebraic_aeval_int (isAlgebraic_cot_pi_mul_rat x) (cotPoly n)
  have h2 : IsAlgebraic ℚ (2 : ℝ) := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2
  refine ⟨⟨-(aeval (Real.cot (Real.pi * x)) (cotPoly n) * (2 : ℝ)⁻¹), (hA.mul h2.inv).neg, ?_⟩,
    ⟨aeval (Real.cot (Real.pi * x)) (cotPoly n) * (2 : ℝ)⁻¹, hA.mul h2.inv, ?_⟩⟩
  · push_cast
    linarith only [hd, hsum]
  · push_cast
    linarith only [hd, hsum]

/-- The sum of the pair `1/3`, `2/3`. -/
theorem polygammaR_third_sum {n : ℕ} (hn1 : 1 ≤ n) :
    polygammaR n (1 / 3) + polygammaR n (2 / 3) = (3 ^ (n + 1) - 1) * polygammaR n 1 := by
  have h := sum_polygammaR_div (n := n) (m := 3) hn1 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty] at h
  norm_num at h
  linarith only [h]

/-- The sum of the pair `1/4`, `3/4`. -/
theorem polygammaR_quarter_sum {n : ℕ} (hn1 : 1 ≤ n) :
    polygammaR n (1 / 4) + polygammaR n (3 / 4) =
      (4 ^ (n + 1) - 2 ^ (n + 1)) * polygammaR n 1 := by
  have h := sum_polygammaR_div (n := n) (m := 4) hn1 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty] at h
  norm_num at h
  have hh := polygammaR_half hn1
  linarith only [h, hh]

/-- The sum of the pair `1/6`, `5/6`. -/
theorem polygammaR_sixth_sum {n : ℕ} (hn1 : 1 ≤ n) :
    polygammaR n (1 / 6) + polygammaR n (5 / 6) =
      (6 ^ (n + 1) - 3 ^ (n + 1) - 2 ^ (n + 1) + 1) * polygammaR n 1 := by
  have h := sum_polygammaR_div (n := n) (m := 6) hn1 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty] at h
  norm_num at h
  have hh := polygammaR_half hn1
  have h3 := polygammaR_third_sum hn1
  linarith only [h, hh, h3]

/-- The two members of a pair. -/
theorem polygammaR_pair_eq {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) {a b : ℚ} (hab : a + b = 1)
    (ha0 : 0 < a) (ha1 : a < 1) {r : ℚ} (hr : r ≠ 0)
    (hsum : polygammaR n (a : ℝ) + polygammaR n (b : ℝ) = r * polygammaR n 1) {x : ℚ}
    (hx : x = a ∨ x = b) :
    ∃ r' : ℚ, r' ≠ 0 ∧ ∃ β : ℝ, IsAlgebraic ℚ β ∧
      polygammaR n (x : ℝ) = r' * polygammaR n 1 + β * Real.pi ^ (n + 1) := by
  have hb : (b : ℝ) = 1 - (a : ℝ) := by
    have : b = 1 - a := by linarith only [hab]
    rw [this]
    push_cast
    rfl
  have hint : ∀ m : ℤ, (a : ℝ) ≠ m := fun m hm => by
    have h0 : (0 : ℝ) < a := by exact_mod_cast ha0
    have h1 : (a : ℝ) < 1 := by exact_mod_cast ha1
    rw [hm] at h0 h1
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    have h1' : m < (1 : ℤ) := by exact_mod_cast h1
    omega
  rw [hb] at hsum
  obtain ⟨⟨β₁, hβ₁, h₁⟩, β₂, hβ₂, h₂⟩ := polygammaR_pair hn hn1 hint hsum
  have hr2 : r / 2 ≠ 0 := div_ne_zero hr (by norm_num)
  rcases hx with rfl | rfl
  · exact ⟨r / 2, hr2, β₁, hβ₁, h₁⟩
  · exact ⟨r / 2, hr2, β₂, hβ₂, by rw [hb]; exact h₂⟩

/-- The rationals in `(0, 1)` with denominator `3`, `4` or `6`. -/
theorem rat_den_three_four_six {x : ℚ} (h0 : 0 < x) (h1 : x < 1)
    (hd : x.den = 3 ∨ x.den = 4 ∨ x.den = 6) :
    x = 1 / 3 ∨ x = 2 / 3 ∨ x = 1 / 4 ∨ x = 3 / 4 ∨ x = 1 / 6 ∨ x = 5 / 6 := by
  have hnum : 0 < x.num := Rat.num_pos.mpr h0
  have hx := Rat.num_div_den x
  have hlt : x.num < x.den := by
    have hdpos : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have : (x.num : ℚ) / x.den < 1 := by rw [hx]; exact h1
    exact_mod_cast (div_lt_one hdpos).mp this
  have hred := x.reduced
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x.num = m := ⟨x.num.toNat, by omega⟩
  rw [hm] at hx hlt hnum
  rw [hm, Int.natAbs_natCast] at hred
  have hm0 : 0 < m := by exact_mod_cast hnum
  rcases hd with hd | hd | hd <;> rw [hd] at hlt hred hx <;>
  · have hmq : (m : ℤ) < _ := hlt
    norm_cast at hmq
    interval_cases m
    all_goals first
      | (rw [← hx]; norm_num; done)
      | (exfalso; revert hred; decide)

/-- **The values on `(0, 1)`.** -/
theorem polygammaR_base_eq {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) {x : ℚ} (h0 : 0 < x) (h1 : x < 1)
    (hd : x.den = 3 ∨ x.den = 4 ∨ x.den = 6) :
    ∃ r : ℚ, r ≠ 0 ∧ ∃ β : ℝ, IsAlgebraic ℚ β ∧
      polygammaR n (x : ℝ) = r * polygammaR n 1 + β * Real.pi ^ (n + 1) := by
  have h2 : (2 : ℚ) ≤ 2 ^ (n + 1) := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (3 : ℚ) ≤ 3 ^ (n + 1) := by
    calc (3 : ℚ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (4 : ℚ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by
    rw [← mul_pow]
    norm_num
  have h6 : (6 : ℚ) ^ (n + 1) = 2 ^ (n + 1) * 3 ^ (n + 1) := by
    rw [← mul_pow]
    norm_num
  have hx := rat_den_three_four_six h0 h1 hd
  have hx3 : (x = 1 / 3 ∨ x = 2 / 3) ∨ (x = 1 / 4 ∨ x = 3 / 4) ∨ (x = 1 / 6 ∨ x = 5 / 6) := by
    tauto
  rcases hx3 with hx | hx | hx
  · refine polygammaR_pair_eq hn hn1 (a := 1 / 3) (b := 2 / 3) (r := 3 ^ (n + 1) - 1)
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [h3]) ?_ hx
    have := polygammaR_third_sum (n := n) hn1
    push_cast
    exact this
  · refine polygammaR_pair_eq hn hn1 (a := 1 / 4) (b := 3 / 4) (r := 4 ^ (n + 1) - 2 ^ (n + 1))
      (by norm_num) (by norm_num) (by norm_num) (by rw [h4]; nlinarith only [h2]) ?_ hx
    have := polygammaR_quarter_sum (n := n) hn1
    push_cast
    exact this
  · refine polygammaR_pair_eq hn hn1 (a := 1 / 6) (b := 5 / 6)
      (r := 6 ^ (n + 1) - 3 ^ (n + 1) - 2 ^ (n + 1) + 1)
      (by norm_num) (by norm_num) (by norm_num) (by rw [h6]; nlinarith only [h2, h3]) ?_ hx
    have := polygammaR_sixth_sum (n := n) hn1
    push_cast
    exact this

/-- **`ψ⁽ⁿ⁾(x) = ρ + r ψ⁽ⁿ⁾(1) + β π^(n+1)`** for an even `n ≥ 2` and a rational `x` with
denominator `3`, `4` or `6`: `ρ`, `r ≠ 0` rational, `β` algebraic. -/
theorem polygammaR_rat_eq {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) {x : ℚ}
    (hd : x.den = 3 ∨ x.den = 4 ∨ x.den = 6) :
    ∃ ρ r : ℚ, r ≠ 0 ∧ ∃ β : ℝ, IsAlgebraic ℚ β ∧
      polygammaR n (x : ℝ) = ρ + r * polygammaR n 1 + β * Real.pi ^ (n + 1) := by
  have hden : (Int.fract x).den = x.den := Rat.den_intFract x
  have hf0 : 0 < Int.fract x := by
    rcases (Int.fract_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hden
      rw [← hden] at hd
      norm_num at hd
  have hf1 := Int.fract_lt_one x
  obtain ⟨r, hr, β, hβ, hb⟩ := polygammaR_base_eq hn hn1 hf0 hf1 (hden ▸ hd)
  have hfr : ∀ m : ℕ, ((Int.fract x : ℚ) : ℝ) ≠ -m := fun m hm => by
    have h0 : (0 : ℝ) < (Int.fract x : ℚ) := by exact_mod_cast hf0
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hxe : (x : ℝ) = ((Int.fract x : ℚ) : ℝ) + ((⌊x⌋ : ℤ) : ℝ) := by
    have : x = Int.fract x + (⌊x⌋ : ℚ) := (Int.fract_add_floor x).symm
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) this
  rcases le_or_gt 0 ⌊x⌋ with hj | hj
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, ⌊x⌋ = K := ⟨⌊x⌋.toNat, by omega⟩
    obtain ⟨ρ, hρ⟩ := polygammaR_sub_add_nat_rat hn1 hfr K
    refine ⟨-ρ, r, hr, β, hβ, ?_⟩
    rw [hxe, hK, Int.cast_natCast, Rat.cast_neg]
    linarith only [hρ, hb]
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, ⌊x⌋ = -(K : ℤ) := ⟨(-⌊x⌋).toNat, by omega⟩
    have hxn : ∀ m : ℕ, (x : ℝ) ≠ -m := fun m hm => by
      have hx' : x = ((-(m : ℤ) : ℤ) : ℚ) := by
        have : (x : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) := by rw [hm]; push_cast; rfl
        exact_mod_cast this
      rw [hx', Int.fract_intCast] at hf0
      exact lt_irrefl _ hf0
    obtain ⟨ρ, hρ⟩ := polygammaR_sub_add_nat_rat hn1 hxn K
    refine ⟨ρ, r, hr, β, hβ, ?_⟩
    have e : (x : ℝ) + K = ((Int.fract x : ℚ) : ℝ) := by
      rw [hxe, hK]
      push_cast
      ring
    rw [e] at hρ
    linarith only [hρ, hb]

/-! ### Irrationality from the independence of `π` and the odd zeta values -/

/-- `ψ⁽ⁿ⁾(1)` (which is `(−1)ⁿ⁺¹ n! ζ(n + 1)`) is not of the form `c + β π^(n+1)` with `c`, `β`
algebraic. -/
def PiZetaIndep (n : ℕ) : Prop :=
  ∀ c β : ℝ, IsAlgebraic ℚ c → IsAlgebraic ℚ β → polygammaR n 1 ≠ c + β * Real.pi ^ (n + 1)

theorem PiZetaIndep.irrational_one {n : ℕ} (h : PiZetaIndep n) : Irrational (polygammaR n 1) := by
  rintro ⟨t, ht⟩
  refine h (t : ℝ) 0 (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) t)
    (isAlgebraic_zero) ?_
  rw [← ht]
  simp

/-- **`ψ⁽ⁿ⁾(x)` is irrational** for an even `n ≥ 2` at a rational `x` with denominator `3`, `4`
or `6`, given the independence of `π` and `ζ(n + 1)`. -/
theorem irrational_polygammaR_rat_of_indep {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n)
    (hind : PiZetaIndep n) {x : ℚ} (hd : x.den = 3 ∨ x.den = 4 ∨ x.den = 6) :
    Irrational (polygammaR n (x : ℝ)) := by
  obtain ⟨ρ, r, hr, β, hβ, h⟩ := polygammaR_rat_eq hn hn1 hd
  rintro ⟨t, ht⟩
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hra : IsAlgebraic ℚ (r : ℝ) := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r
  refine hind (((t - ρ) / r : ℚ) : ℝ) (-β * (r : ℝ)⁻¹)
    (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) _) (hβ.neg.mul hra.inv) ?_
  have ht' : (t : ℝ) = polygammaR n (x : ℝ) := ht
  rw [h] at ht'
  push_cast
  field_simp
  linarith only [ht']

end Azurite
