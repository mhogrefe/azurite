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

public import Azurite.Theory.Transcendental.GaussianRatPow

@[expose] public section

/-!
# Gaussian rationals with one part much smaller than the other are not powers

For the powers of a complex float with a rational exponent `m/n`, where one part of the base can be smaller than the other by
an enormous factor, so that no root can be computed.

* `abs_im_pow_ge`: `|Im xᴺ| ≥ |Re x|^(N − 1) |Im x|` for `N |Im x| ≤ |Re x|`: with `θ = arg x` this is `|sin Nθ| ≥ (2/π) N |θ|`.
* `norm_pow_le_of_im`: for a Gaussian integer `ρ` with `Y = Im ρᴺ ≠ 0`, the norm of `ρᴺ` is at most `((N² + 1) Y²)ᴺ`, since
  `Im ρ` divides `Y`.
* `not_pow_of_gap`: so `2^e (X + Yi)` with `X` even, `Y` odd and `X² > ((N² + 1) Y²)ᴺ` is not an `N`-th power in `ℚ(i)`, for an
  odd `N ≥ 3`.  (The power of `2` is an `N`-th power itself, by the norms.)  `not_pow_of_gap'` has the parts exchanged.
* `irrational_cpow_of_gap`: both parts of `z ^ (m/n)` are irrational for such a `z`, if `N` divides `n`.
-/

namespace Azurite

open Complex

/-! ### The imaginary part of a power -/

/-- The imaginary part of a power of a Gaussian integer is a multiple of its imaginary part. -/
theorem im_dvd_pow_im (ρ : GaussianInt) (N : ℕ) : ρ.im ∣ (ρ ^ N).im := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (Dvd.dvd.mul_left (dvd_refl _) _) (Dvd.dvd.mul_right ih _)

/-- **If the imaginary part of `x` is small, that of `x ^ N` is not**: `|Im x ^ N| ≥ |Re x|^(N − 1) |Im x|` for
`N |Im x| ≤ |Re x|`. -/
theorem abs_im_pow_ge {x : ℂ} {N : ℕ} (hN : 2 ≤ N) (h : N * |x.im| ≤ |x.re|) :
    |x.re| ^ (N - 1) * |x.im| ≤ |(x ^ N).im| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  by_cases hd : x.im = 0
  · rw [hd, abs_zero, mul_zero]; exact abs_nonneg _
  have hc : x.re ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at h
    have : 0 < (N : ℝ) * |x.im| := mul_pos hN0 (abs_pos.mpr hd)
    linarith
  -- a positive real part
  wlog hpos : 0 < x.re generalizing x
  · have hneg : 0 < (-x).re := by rw [neg_re]; have := lt_of_le_of_ne (not_lt.mp hpos) hc; linarith
    have := this (x := -x) (by rwa [neg_im, neg_re, abs_neg, abs_neg]) (by rw [neg_im]; exact neg_ne_zero.mpr hd)
      (by rwa [neg_re, neg_ne_zero]) hneg
    rw [neg_re, neg_im, abs_neg, abs_neg, neg_pow] at this
    refine this.trans (le_of_eq ?_)
    rcases neg_one_pow_eq_or ℂ N with h1 | h1 <;> rw [h1]
    · rw [one_mul]
    · rw [neg_one_mul, neg_im, abs_neg]
  rw [abs_of_pos hpos] at h ⊢
  set θ := arg x
  have hx0 : x ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hθ : |θ| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  have htan : |Real.tan (|θ|)| ≤ 1 / N := by
    have h1 : Real.tan θ = x.im / x.re := tan_arg x
    have h2 : |Real.tan (|θ|)| = |Real.tan θ| := by
      rcases abs_choice θ with h' | h' <;> rw [h']
      rw [Real.tan_neg, abs_neg]
    rw [h2, h1, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos hN0]
    linarith
  have hθN : N * |θ| ≤ 1 := by
    have h1 : |θ| ≤ Real.tan |θ| := Real.le_tan (abs_nonneg θ) hθ
    have h2 := (le_abs_self _).trans htan
    have : |θ| ≤ 1 / N := h1.trans h2
    rw [le_div_iff₀ hN0] at this
    linarith
  have hsinN : 2 / Real.pi * (N * |θ|) ≤ |Real.sin (N * θ)| := by
    have h1 := Real.mul_le_sin (mul_nonneg hN0.le (abs_nonneg θ)) (hθN.trans (by linarith [Real.pi_gt_three]))
    have h2 : |Real.sin (N * θ)| = |Real.sin (N * |θ|)| := by
      rcases abs_choice θ with h' | h' <;> rw [h']
      rw [mul_neg, Real.sin_neg, abs_neg]
    rw [h2]
    exact h1.trans (le_abs_self _)
  have hsin : |x.im| / ‖x‖ ≤ |θ| := by
    have h1 : Real.sin θ = x.im / ‖x‖ := sin_arg x
    rw [← abs_of_pos hr, ← abs_div, ← h1]
    exact Real.abs_sin_le_abs
  have him : (x ^ N).im = ‖x‖ ^ N * Real.sin (N * θ) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I x, mul_pow, ← Complex.exp_natCast_mul, ← ofReal_pow]
    rw [show (N : ℂ) * ((arg x : ℂ) * I) = ((N * θ : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul,
      exp_ofReal_mul_I_im]
  rw [him, abs_mul, abs_of_pos (pow_pos hr N)]
  have hre : x.re ≤ ‖x‖ := (le_abs_self _).trans (abs_re_le_norm x)
  have hpi : 2 / Real.pi * N ≥ 1 := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.pi_lt_four]
  calc x.re ^ (N - 1) * |x.im| ≤ ‖x‖ ^ (N - 1) * |x.im| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hre _) (abs_nonneg _)
    _ = ‖x‖ ^ N * (|x.im| / ‖x‖) := by
        conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
        field_simp
    _ ≤ ‖x‖ ^ N * (2 / Real.pi * (N * |θ|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_pos hr N).le
        calc |x.im| / ‖x‖ ≤ |θ| := hsin
          _ ≤ 2 / Real.pi * N * |θ| := le_mul_of_one_le_left (abs_nonneg θ) hpi
          _ = 2 / Real.pi * (N * |θ|) := by ring
    _ ≤ ‖x‖ ^ N * |Real.sin (N * θ)| := mul_le_mul_of_nonneg_left hsinN (pow_pos hr N).le

/-- **The norm of a power is bounded by its imaginary part**, if this is not `0`. -/
theorem norm_pow_le_of_im {ρ : GaussianInt} {N : ℕ} (hN : 2 ≤ N) (hY : (ρ ^ N).im ≠ 0) :
    (ρ ^ N).re ^ 2 + (ρ ^ N).im ^ 2 ≤ ((N ^ 2 + 1 : ℤ) * (ρ ^ N).im ^ 2) ^ N := by
  have hnorm : (ρ ^ N).re ^ 2 + (ρ ^ N).im ^ 2 = (ρ.re ^ 2 + ρ.im ^ 2) ^ N := by
    have h := map_pow Zsqrtd.normMonoidHom ρ N
    have e : ∀ z : GaussianInt, Zsqrtd.normMonoidHom z = z.re ^ 2 + z.im ^ 2 := fun z => by
      show Zsqrtd.norm z = _
      rw [Zsqrtd.norm_def]; ring
    rwa [e, e] at h
  rw [hnorm]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  set Y := (ρ ^ N).im
  obtain ⟨k, hk⟩ := im_dvd_pow_im ρ N
  have hk : Y = ρ.im * k := hk
  have hd0 : ρ.im ≠ 0 := fun h0 => hY (by rw [hk, h0, zero_mul])
  have hk0 : k ≠ 0 := fun h0 => hY (by rw [hk, h0, mul_zero])
  have hdY : ρ.im ^ 2 ≤ Y ^ 2 := by
    rw [hk, mul_pow]
    have : 1 ≤ k ^ 2 := by have := sq_nonneg k; have := pow_pos (abs_pos.mpr hk0) 2; rw [sq_abs] at this; omega
    nlinarith [sq_nonneg ρ.im]
  have hN2 : (1 : ℤ) ≤ (N : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  by_cases hcase : (N : ℤ) ^ 2 * ρ.im ^ 2 ≤ ρ.re ^ 2
  · -- the imaginary part of the power is large
    have hR : (N : ℝ) * |(GaussianInt.toComplex ρ).im| ≤ |(GaussianInt.toComplex ρ).re| := by
      rw [← GaussianInt.intCast_im, ← GaussianInt.intCast_re]
      have h1 : ((N : ℝ) * |(ρ.im : ℝ)|) ^ 2 ≤ |(ρ.re : ℝ)| ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]; exact_mod_cast hcase
      exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp h1
    have hb := abs_im_pow_ge hN hR
    rw [← map_pow, ← GaussianInt.intCast_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at hb
    have hc1 : (1 : ℝ) ≤ |(ρ.re : ℝ)| := by
      have : ρ.re ≠ 0 := fun h0 => by
        rw [h0] at hcase
        have : 0 < (N : ℤ) ^ 2 * ρ.im ^ 2 := mul_pos (by omega) (pow_pos (abs_pos.mpr hd0) 2 |> fun h => by rwa [sq_abs] at h)
        omega
      have h1 : (1 : ℤ) ≤ |ρ.re| := Int.one_le_abs this
      exact_mod_cast h1
    have hd1 : (1 : ℝ) ≤ |(ρ.im : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |ρ.im| := Int.one_le_abs hd0
      exact_mod_cast h1
    have hcY : |(ρ.re : ℝ)| ≤ |(Y : ℝ)| := by
      refine le_trans ?_ hb
      calc |(ρ.re : ℝ)| = |(ρ.re : ℝ)| ^ 1 * 1 := by ring
        _ ≤ |(ρ.re : ℝ)| ^ (N - 1) * |(ρ.im : ℝ)| :=
          mul_le_mul (pow_le_pow_right₀ hc1 (by omega)) hd1 zero_le_one (by positivity)
    have hcY2 : ρ.re ^ 2 ≤ Y ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hcY 2
      rw [sq_abs, sq_abs] at this
      exact_mod_cast this
    nlinarith [sq_nonneg Y]
  · have : ρ.re ^ 2 + ρ.im ^ 2 ≤ ((N : ℤ) ^ 2 + 1) * ρ.im ^ 2 := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hdY (by positivity))

/-! ### Numbers that are not powers -/

theorem two_pow_mul_odd_inj {a b u v : ℕ} (hu : Odd u) (hv : Odd v) (h : 2 ^ a * u = 2 ^ b * v) : a = b := by
  have key : ∀ {a b u v : ℕ}, Odd u → 2 ^ a * u = 2 ^ b * v → ¬ a < b := fun {a b u v} hu h hlt => by
    have h' : 2 ^ a * u = 2 ^ a * (2 ^ (b - a) * v) := by
      rw [h, ← mul_assoc, ← pow_add, show a + (b - a) = b by omega]
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) h'] at hu
    exact Nat.not_even_iff_odd.mpr hu ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right v)
  have h1 := key hu h
  have h2 := key hv h.symm
  omega

/-- **A Gaussian integer with an odd small part and an even large part is not an `N`-th power**, also times a power of
`2`, for an odd `N ≥ 3`. -/
theorem not_pow_of_gap {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N) {X Y : ℤ} (hX : Even X) (hY : Odd Y)
    (hgap : ((N ^ 2 + 1 : ℤ) * Y ^ 2) ^ N < X ^ 2) (e : ℤ) {x : ℂ} (hx : x ∈ gaussField) :
    x ^ N ≠ ((2 : ℝ) ^ e : ℝ) * (⟨X, Y⟩ : ℂ) := by
  intro h
  have hN0 : N ≠ 0 := by omega
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN0
  -- remove the `N`-th power of `2`
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = e % N := ⟨(e % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg e hNz)⟩
  have hrN : r < N := by
    have := Int.emod_lt_of_pos e (by omega : (0 : ℤ) < N)
    omega
  have he : e = N * (e / N) + r := by rw [hr]; exact (Int.mul_ediv_add_emod e N).symm
  have h2 : (2 : ℂ) ∈ gaussField := ⟨2, 0, by apply Complex.ext <;> simp⟩
  have hx' : x * (2 : ℂ) ^ (-(e / N)) ∈ gaussField := mul_mem hx (zpow_mem h2 _)
  have key : (2 : ℝ) ^ e * (2 : ℝ) ^ (-(e / N) * (N : ℤ)) = 2 ^ r := by
    rw [← zpow_add₀ two_ne_zero, show e + -(e / N) * (N : ℤ) = r by linarith, zpow_natCast]
  have hpow : (x * (2 : ℂ) ^ (-(e / N))) ^ N = (⟨(2 ^ r * X : ℤ), (2 ^ r * Y : ℤ)⟩ : ℂ) := by
    have hc2 : (2 : ℂ) ^ (-(e / N) * (N : ℤ)) = (((2 : ℝ) ^ (-(e / N) * (N : ℤ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [mul_pow, h, ← zpow_natCast ((2 : ℂ) ^ (-(e / N))) N, ← zpow_mul, hc2, mul_right_comm, ← ofReal_mul, key]
    apply Complex.ext
    · rw [re_ofReal_mul]; push_cast; rfl
    · rw [im_ofReal_mul]; push_cast; rfl
  obtain ⟨c, d, hcd⟩ := exists_int_root hx' hN0 hpow
  set ρ : GaussianInt := ⟨c, d⟩
  have hρ : GaussianInt.toComplex ρ = x * (2 : ℂ) ^ (-(e / N)) := by
    rw [hcd]; apply Complex.ext <;> simp [ρ]
  have hρN : ρ ^ N = (⟨2 ^ r * X, 2 ^ r * Y⟩ : GaussianInt) := by
    apply GaussianInt.toComplex_injective
    rw [map_pow, hρ, hpow]
    apply Complex.ext <;> simp
  -- the norms: `r = 0`
  have hnorm : (c ^ 2 + d ^ 2) ^ N = 4 ^ r * (X ^ 2 + Y ^ 2) := by
    have h1 := map_pow Zsqrtd.normMonoidHom ρ N
    rw [hρN] at h1
    have e1 : Zsqrtd.normMonoidHom (⟨2 ^ r * X, 2 ^ r * Y⟩ : GaussianInt) = 4 ^ r * (X ^ 2 + Y ^ 2) := by
      show Zsqrtd.norm _ = _
      rw [Zsqrtd.norm_def, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    have e2 : Zsqrtd.normMonoidHom ρ = c ^ 2 + d ^ 2 := by
      show Zsqrtd.norm _ = _
      rw [Zsqrtd.norm_def]; ring
    rw [e1, e2] at h1
    exact h1.symm
  have hoddS : Odd (X ^ 2 + Y ^ 2) := (Int.even_pow.mpr ⟨hX, two_ne_zero⟩).add_odd hY.pow
  have hr0 : r = 0 := by
    have hm : (c ^ 2 + d ^ 2).natAbs ^ N = 2 ^ (2 * r) * (X ^ 2 + Y ^ 2).natAbs := by
      have := congrArg Int.natAbs hnorm
      rwa [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, show (4 : ℤ).natAbs = 2 ^ 2 by rfl, ← pow_mul] at this
    have ho : Odd (X ^ 2 + Y ^ 2).natAbs := Int.natAbs_odd.mpr hoddS
    have hm0 : (c ^ 2 + d ^ 2).natAbs ≠ 0 := fun h0 => by
      rw [h0, zero_pow hN0] at hm
      exact absurd hm.symm (mul_ne_zero (by positivity) ho.pos.ne')
    obtain ⟨k, o', ho', hko⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    rw [hko, mul_pow, ← pow_mul] at hm
    have h1 : 2 * r = k * N := (two_pow_mul_odd_inj ho'.pow ho hm).symm
    have hdvd : N ∣ r := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hodd) ⟨k, by rw [h1, mul_comm]⟩)
    exact Nat.eq_zero_of_dvd_of_lt hdvd hrN
  rw [hr0, pow_zero, one_mul, one_mul] at hρN
  have hb := norm_pow_le_of_im (ρ := ρ) (N := N) (by omega) (by
    rw [hρN]; exact fun h0 => by rw [show (⟨X, Y⟩ : GaussianInt).im = Y from rfl] at h0; rw [h0] at hY; exact absurd hY (by decide))
  rw [hρN] at hb
  have : (⟨X, Y⟩ : GaussianInt).re = X ∧ (⟨X, Y⟩ : GaussianInt).im = Y := ⟨rfl, rfl⟩
  rw [this.1, this.2] at hb
  nlinarith [sq_nonneg Y]

/-- The same with the parts exchanged. -/
theorem not_pow_of_gap' {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N) {X Y : ℤ} (hX : Even X) (hY : Odd Y)
    (hgap : ((N ^ 2 + 1 : ℤ) * Y ^ 2) ^ N < X ^ 2) (e : ℤ) {x : ℂ} (hx : x ∈ gaussField) :
    x ^ N ≠ ((2 : ℝ) ^ e : ℝ) * (⟨Y, X⟩ : ℂ) := by
  intro h
  have hI : (I : ℂ) ∈ gaussField := ⟨0, 1, by apply Complex.ext <;> simp⟩
  have hIN : (I ^ N) ^ N = I := by
    obtain ⟨j, rfl⟩ := hodd
    rw [← pow_mul, show (2 * j + 1) * (2 * j + 1) = 4 * (j * j + j) + 1 by ring, pow_add, pow_mul, I_pow_four, one_pow,
      one_mul, pow_one]
  refine not_pow_of_gap hodd hN hX.neg hY (by rwa [neg_sq]) e (mul_mem hx (pow_mem hI N)) ?_
  rw [mul_pow, h, hIN]
  apply Complex.ext <;> simp <;> ring

/-- **Both parts of `z ^ (m/n)` are irrational** for such a `z`, if `N` divides `n`. -/
theorem irrational_cpow_of_gap (sn : Bool) {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N) {X Y : ℤ} (hX : Even X) (hY : Odd Y)
    (hgap : ((N ^ 2 + 1 : ℤ) * Y ^ 2) ^ N < X ^ 2) (e : ℤ) {z : ℂ}
    (hz : z = ((2 : ℝ) ^ e : ℝ) * (⟨X, Y⟩ : ℂ) ∨ z = ((2 : ℝ) ^ e : ℝ) * (⟨Y, X⟩ : ℂ)) {m : ℤ} {n : ℕ} (hn : n ≠ 0)
    (hNn : N ∣ n) (hc : IsCoprime m (n : ℤ)) : Irrational (partOf sn (z ^ ((m / n : ℝ) : ℂ))) := by
  have hY0 : Y ≠ 0 := fun h0 => by rw [h0] at hY; exact absurd hY (by decide)
  have hXY : X ^ 2 ≠ Y ^ 2 := fun h => by
    have h1 : Even (X ^ 2) := Int.even_pow.mpr ⟨hX, two_ne_zero⟩
    rw [h] at h1
    exact Int.not_even_iff_odd.mpr hY.pow h1
  have hX0 : X ≠ 0 := fun h0 => by
    rw [h0] at hgap
    have : (0 : ℤ) ≤ ((N ^ 2 + 1 : ℤ) * Y ^ 2) ^ N := by positivity
    linarith
  have h2 : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos two_pos e
  have hmem : z ∈ gaussField := by
    have h2m : (((2 : ℝ) ^ e : ℝ) : ℂ) ∈ gaussField := by
      rw [ofReal_zpow]
      exact zpow_mem (show ((2 : ℝ) : ℂ) ∈ gaussField from ⟨2, 0, by apply Complex.ext <;> simp⟩) _
    rcases hz with rfl | rfl
    · exact mul_mem h2m ⟨X, Y, by apply Complex.ext <;> simp⟩
    · exact mul_mem h2m ⟨Y, X, by apply Complex.ext <;> simp⟩
  have hoff : OffAxes z := by
    have hXr : (X : ℝ) ≠ 0 := by exact_mod_cast hX0
    have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY0
    have hne : (X : ℝ) ^ 2 ≠ (Y : ℝ) ^ 2 := by exact_mod_cast hXY
    rcases hz with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [re_ofReal_mul]; exact mul_ne_zero h2.ne' hXr
      · rw [im_ofReal_mul]; exact mul_ne_zero h2.ne' hYr
      · rw [re_ofReal_mul, im_ofReal_mul, mul_pow, mul_pow]
        exact fun h => hne (mul_left_cancel₀ (pow_ne_zero 2 h2.ne') h)
    · refine ⟨?_, ?_, ?_⟩
      · rw [re_ofReal_mul]; exact mul_ne_zero h2.ne' hYr
      · rw [im_ofReal_mul]; exact mul_ne_zero h2.ne' hXr
      · rw [re_ofReal_mul, im_ofReal_mul, mul_pow, mul_pow]
        exact fun h => hne (mul_left_cancel₀ (pow_ne_zero 2 h2.ne') h).symm
  refine irrational_cpow_offAxes sn hmem hoff hn hc fun hK => ?_
  obtain ⟨k, rfl⟩ := hNn
  have hk : k ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
  have hp : ((z ^ ((N * k : ℕ) : ℂ)⁻¹) ^ k) ^ N = z := by
    rw [← pow_mul, mul_comm k N]; exact cpow_nat_inv_pow z hn
  rcases hz with h | h
  · exact not_pow_of_gap hodd hN hX hY hgap e (pow_mem hK k) (hp.trans h)
  · exact not_pow_of_gap' hodd hN hX hY hgap e (pow_mem hK k) (hp.trans h)

end Azurite
