/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.RationalPower
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-!
# Rational powers of Gaussian rationals: which parts are rational

Let `z ≠ 0` be a Gaussian rational and `u = m / n` in lowest terms.

* `irrational_cpow_offAxes`: if `z` is not on an axis or a diagonal, both parts of `z ^ u` are irrational unless the principal
  `n`-th root of `z` is in `ℚ(i)`.
* `cpow_axis_rational`: if `arg z = k π / 4` and a part `|z|^u c` of `z ^ u` is rational and not `0`, then `c²` is `1/4`, `1/2`,
  `3/4` or `1`, and `|z|² = t ^ n` for a positive rational number `t`.
* `exists_int_root`: an `n`-th root in `ℚ(i)` of a Gaussian integer is a Gaussian integer, and `eq_of_pow_eq_of_near`: different
  `n`-th roots are not close to each other.  So the principal root can be found by rounding.
* `cpow_unit_ne_zero`: for `|z| = 1` off the axes no part of `z ^ (u + vi)`, `u ≠ 0`, is `0`.
-/

namespace Azurite

open Complex

/-! ### Roots in `ℚ(i)` -/

theorem exists_int_of_integral {x : ℂ} (hK : x ∈ gaussField) (hi : IsIntegral ℤ x) :
    ∃ a b : ℤ, x = ⟨a, b⟩ := by
  obtain ⟨a, b, rfl⟩ := hK
  have hc : IsIntegral ℤ ((starRingEnd ℂ) (⟨a, b⟩ : ℂ)) :=
    hi.map ((starRingEnd ℂ : ℂ →+* ℂ).toIntAlgHom)
  have down : ∀ q : ℚ, IsIntegral ℤ (q : ℂ) → ∃ k : ℤ, q = k := fun q hq => by
    have h1 : IsIntegral ℤ q := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp
      (by simpa using hq)
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    exact ⟨k, by simpa using hk.symm⟩
  obtain ⟨s, hs⟩ := down (2 * a) (by
    have h := hi.add hc
    convert h using 1
    apply Complex.ext <;> simp; ring)
  obtain ⟨N, hN⟩ := down (a * a + b * b) (by
    have h := hi.mul hc
    convert h using 1
    apply Complex.ext <;> simp; ring)
  -- `2b` is an integer too
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * b = t := by
    have h1 : IsIntegral ℤ (2 * b : ℚ) := by
      refine IsIntegral.of_pow (n := 2) two_pos ?_
      have : (2 * b) ^ 2 = ((4 * N - s * s : ℤ) : ℚ) := by push_cast; rw [← hN, ← hs]; ring
      rw [this]; exact isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := 4 * N - s * s)
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    exact ⟨k, by simpa using hk.symm⟩
  have h4 : s * s + t * t = 4 * N := by
    have : (s : ℚ) * s + t * t = 4 * N := by rw [← hN, ← hs, ← ht]; ring
    exact_mod_cast this
  have hsq : ∀ t : ℤ, (t % 2 = 0 ∧ t * t % 4 = 0) ∨ (t % 2 = 1 ∧ t * t % 4 = 1) := fun t => by
    rcases Int.emod_two_eq_zero_or_one t with ht | ht
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      exact Or.inl ⟨ht, by rw [show 2 * s * (2 * s) = 4 * (s * s) by ring]; omega⟩
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      exact Or.inr ⟨ht, by rw [show (2 * s + 1) * (2 * s + 1) = 4 * (s * s + s) + 1 by ring]; omega⟩
  have h1 := hsq s
  have h2 := hsq t
  obtain ⟨s', rfl⟩ : ∃ r, s = 2 * r := ⟨s / 2, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ r, t = 2 * r := ⟨t / 2, by omega⟩
  refine ⟨s', t', ?_⟩
  have e1 : a = s' := by push_cast at hs; linarith
  have e2 : b = t' := by push_cast at ht; linarith
  rw [e1, e2]; push_cast; rfl

/-- A root in `ℚ(i)` of a Gaussian integer is a Gaussian integer. -/
theorem exists_int_root {x : ℂ} (hK : x ∈ gaussField) {n : ℕ} (hn : n ≠ 0) {a b : ℤ} (h : x ^ n = ⟨a, b⟩) :
    ∃ c d : ℤ, x = ⟨c, d⟩ := by
  refine exists_int_of_integral hK (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_)
  have hI : IsIntegral ℤ I := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [I_sq]; exact isIntegral_one.neg
  have e : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * I := by apply Complex.ext <;> simp
  rw [h, e]
  exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := a)).add
    ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := b)).mul hI)

/-- Different `n`-th roots of the same number have a distance of at least `4/n` times their absolute value. -/
theorem eq_of_pow_eq_of_near {x y : ℂ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) (hy : 1 ≤ ‖y‖)
    (hd : ‖x - y‖ < 4 / n) : x = y := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set ζ := x / y with hζ
  have h1 : ζ ^ n = 1 := by rw [hζ, div_pow, h, div_self (pow_ne_zero _ hy0)]
  have hnorm : ‖ζ‖ = 1 := by
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this
  have hexp : ζ = exp (arg ζ * I) := by
    have := norm_mul_exp_arg_mul_I ζ
    rwa [hnorm, ofReal_one, one_mul, eq_comm] at this
  suffices hA : arg ζ = 0 by
    rw [hA] at hexp
    simp only [ofReal_zero, zero_mul, exp_zero] at hexp
    exact (div_eq_one_iff_eq hy0).mp hexp
  by_contra hA
  -- `n arg ζ` is a multiple of `2π`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (n : ℝ) * arg ζ = k * (2 * Real.pi) := by
    have h2 : exp ((n : ℂ) * (arg ζ * I)) = 1 := by rw [exp_natCast_mul, ← hexp, h1]
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h2
    refine ⟨k, ?_⟩
    have := congrArg im hk
    simpa using this
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at hk
    exact hA ((mul_eq_zero.mp hk).resolve_left hn'.ne')
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hpi := Real.pi_pos
  have habs : 2 * Real.pi ≤ n * |arg ζ| := by
    have := congrArg abs hk
    rw [abs_mul, abs_mul, abs_of_pos hn', abs_of_pos (show 0 < 2 * Real.pi by positivity)] at this
    rw [this]; nlinarith
  have hsin : 2 / Real.pi * |arg ζ / 2| ≤ |Real.sin (arg ζ / 2)| :=
    Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith [abs_arg_le_pi ζ])
  have hdist : ‖ζ - 1‖ = 2 * |Real.sin (arg ζ / 2)| := by
    conv_lhs => rw [hexp, mul_comm]
    rw [norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h4 : 4 / (n : ℝ) ≤ ‖ζ - 1‖ := by
    rw [hdist, div_le_iff₀ hn']
    rw [abs_div, abs_two, div_mul_div_comm, div_le_iff₀ (by positivity)] at hsin
    nlinarith [abs_nonneg (Real.sin (arg ζ / 2))]
  have h5 : ‖x - y‖ = ‖ζ - 1‖ * ‖y‖ := by
    rw [← norm_mul, hζ, sub_mul, one_mul, div_mul_cancel₀ _ hy0]
  have : ‖ζ - 1‖ ≤ ‖x - y‖ := by rw [h5]; exact le_mul_of_one_le_right (norm_nonneg _) hy
  linarith

/-! ### Off the axes and the diagonals -/

theorem mem_of_coprime_zpow {K : Subfield ℂ} {x : ℂ} (hx : x ≠ 0) {m : ℤ} {n : ℕ} (hc : IsCoprime m (n : ℤ))
    (h1 : x ^ m ∈ K) (h2 : x ^ n ∈ K) : x ∈ K := by
  obtain ⟨r, s, hrs⟩ := hc
  have : x = (x ^ m) ^ r * (x ^ n) ^ s := by
    rw [← zpow_natCast x, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx]
    conv_lhs => rw [← zpow_one x]
    congr 1; rw [← hrs]; ring
  rw [this]
  exact K.mul_mem (zpow_mem h1 r) (zpow_mem h2 s)

theorem OffAxes.ne_zero {z : ℂ} (h : OffAxes z) : z ≠ 0 := fun h' => h.1 (by rw [h']; rfl)

theorem OffAxes.inv {z : ℂ} (h : OffAxes z) : OffAxes z⁻¹ := by
  have hN : normSq z ≠ 0 := (normSq_pos.mpr h.ne_zero).ne'
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_re]; exact div_ne_zero h1 hN
  · rw [inv_im]; exact div_ne_zero (neg_ne_zero.mpr h2) hN
  · rw [inv_re, inv_im, div_pow, div_pow, neg_sq]
    intro h
    exact h3 ((div_left_inj₀ (pow_ne_zero 2 hN)).mp h)

/-- `z ^ (m/n) = (z ^ (1/n)) ^ m`. -/
theorem cpow_div_eq (z : ℂ) (m : ℤ) (n : ℕ) : z ^ ((m / n : ℝ) : ℂ) = (z ^ ((n : ℕ) : ℂ)⁻¹) ^ m := by
  rw [← cpow_int_mul]
  congr 1
  push_cast; rfl

/-- **Off the axes and the diagonals** both parts of `z ^ (m/n)` are irrational, unless the principal `n`-th root of `z` is
in `ℚ(i)`. -/
theorem irrational_cpow_offAxes (sn : Bool) {z : ℂ} (hz : z ∈ gaussField) (h : OffAxes z) {m : ℤ} {n : ℕ} (hn : n ≠ 0)
    (hc : IsCoprime m (n : ℤ)) (hK : z ^ ((n : ℕ) : ℂ)⁻¹ ∉ gaussField) :
    Irrational (partOf sn (z ^ ((m / n : ℝ) : ℂ))) := by
  rw [cpow_div_eq]
  set x := z ^ ((n : ℕ) : ℂ)⁻¹ with hxd
  have hxn : x ^ n = z := cpow_nat_inv_pow z hn
  have hx0 : x ≠ 0 := fun h' => h.ne_zero (by rw [← hxn, h', zero_pow hn])
  have hX : x ^ m ∉ gaussField := fun h' => hK (mem_of_coprime_zpow hx0 hc h' (by rw [hxn]; exact hz))
  have hm : m ≠ 0 := by rintro rfl; exact hX (by rw [zpow_zero]; exact one_mem _)
  have e : (x ^ m) ^ n = z ^ m := by rw [← hxn, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  rcases Int.natAbs_eq m with h' | h'
  · exact irrational_parts sn hn (Int.natAbs_ne_zero.mpr hm) hz h (by rw [e]; conv_lhs => rw [h', zpow_natCast]) hX
  · exact irrational_parts sn hn (Int.natAbs_ne_zero.mpr hm) (inv_mem hz) h.inv
      (by rw [e]; conv_lhs => rw [h', zpow_neg, zpow_natCast, ← inv_pow]) hX

/-! ### On the axes and the diagonals -/

theorem partOf_exp (sn : Bool) (x y : ℝ) :
    partOf sn (exp (⟨x, y⟩ : ℂ)) = Real.exp x * (if sn then Real.sin y else Real.cos y) := by
  unfold partOf
  rw [exp_re, exp_im]
  cases sn <;> rfl

/-- The parts of a real power. -/
theorem partOf_cpow_real (sn : Bool) {z : ℂ} (hz : z ≠ 0) (u : ℝ) : partOf sn (z ^ (u : ℂ))
    = ‖z ^ (u : ℂ)‖ * (if sn then Real.sin (u * arg z) else Real.cos (u * arg z)) := by
  have e : z ^ (u : ℂ) = exp (⟨Real.log ‖z‖ * u, u * arg z⟩ : ℂ) := by
    rw [cpow_def_of_ne_zero hz]
    congr 1
    apply Complex.ext <;> simp [log_re, log_im]; ring
  rw [e, partOf_exp, norm_exp]

theorem norm_cpow_real_pow {z : ℂ} {m : ℤ} {n : ℕ} (hn : n ≠ 0) :
    ‖z ^ ((m / n : ℝ) : ℂ)‖ ^ n = ‖z‖ ^ m := by
  rw [cpow_div_eq, norm_zpow, ← zpow_natCast, zpow_comm, zpow_natCast, ← norm_pow, cpow_nat_inv_pow z hn]

/-- **On an axis or a diagonal**, `arg z = k π / 4`: if a part of `z ^ (m/n)` is rational and not `0`, the square of its cosine
or sine is `1/4`, `1/2`, `3/4` or `1`, and `|z|²` is the `n`-th power of a rational number. -/
theorem cpow_axis_rational (sn : Bool) {z : ℂ} (hz : z ∈ gaussField) (h0 : z ≠ 0) {k : ℤ} (hk : arg z = k * Real.pi / 4)
    {m : ℤ} {n : ℕ} (hn : n ≠ 0) (hc : IsCoprime m (n : ℤ)) {q : ℚ} (hq : partOf sn (z ^ ((m / n : ℝ) : ℂ)) = q)
    (hq0 : q ≠ 0) {c : ℝ} (hcv : c = if sn then Real.sin (m / n * arg z) else Real.cos (m / n * arg z)) :
    (c ^ 2 = 1 / 4 ∨ c ^ 2 = 1 / 2 ∨ c ^ 2 = 3 / 4 ∨ c ^ 2 = 1) ∧
      ∃ t : ℚ, 0 < t ∧ (t : ℝ) ^ n = ‖z‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hxn : (z ^ ((m / n : ℝ) : ℂ)) ^ n = z ^ m := by
    rw [cpow_div_eq, ← zpow_natCast, zpow_comm, zpow_natCast, cpow_nat_inv_pow z hn]
  have hp := partOf_cpow_real sn h0 (m / n)
  rw [← hcv] at hp
  obtain ⟨⟨N, hN⟩, h2⟩ := cosSq_of_rational_part sn hn (by rw [hxn]; exact zpow_mem hz m) hp
    (ψ := if sn then 2 * (m / n * arg z) + Real.pi else 2 * (m / n * arg z))
    (by
      refine ⟨if sn then 2 * (m / n) * (k / 4) + 1 else 2 * (m / n) * (k / 4), ?_⟩
      rw [hk]; cases sn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring)
    (by
      rw [hcv]
      cases sn
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Real.cos_two_mul _
      · simp only [↓reduceIte]; rw [Real.cos_add_pi, Real.cos_two_mul, Real.cos_sq']; ring) hq hq0
  refine ⟨h2, ?_⟩
  -- `|z|²` is rational, and `N ^ n = |z|^(2m)`
  obtain ⟨s, hs⟩ : ∃ s : ℚ, ‖z‖ ^ 2 = s := by
    obtain ⟨a, b, rfl⟩ := hz
    exact ⟨a * a + b * b, by rw [← normSq_eq_norm_sq, normSq_apply]; push_cast; rfl⟩
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by rw [← hs]; positivity
    exact_mod_cast this
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := by
      rw [← hN]
      have : z ^ ((m / n : ℝ) : ℂ) ≠ 0 := fun h' => hq0 (by
        have h3 := hq
        rw [h'] at h3
        have : (0 : ℝ) = q := by rw [← h3]; unfold partOf; cases sn <;> simp
        exact_mod_cast this.symm)
      have := norm_pos_iff.mpr this
      positivity
    exact_mod_cast this
  have hNs : N ^ n = s ^ m := by
    have : (N : ℝ) ^ n = (s : ℝ) ^ m := by
      rw [← hN, ← hs, ← pow_mul, mul_comm, pow_mul, norm_cpow_real_pow hn]
      rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
    exact_mod_cast this
  obtain ⟨α, β, hab⟩ := hc
  refine ⟨N ^ α * s ^ β, by positivity, ?_⟩
  have : (N ^ α * s ^ β) ^ n = s := by
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm, zpow_natCast, hNs, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hs0.ne', show m * α + β * (n : ℤ) = 1 by rw [← hab]; ring, zpow_one]
  rw [hs]
  exact_mod_cast this

/-! ### The unit circle -/

/-- A Gaussian rational with `|z| = 1` that is not on an axis is off the diagonals, too. -/
theorem offAxes_of_norm_one {z : ℂ} (hz : z ∈ gaussField) (h1 : ‖z‖ = 1) (hr : z.re ≠ 0) (hi : z.im ≠ 0) :
    OffAxes z := by
  refine ⟨hr, hi, fun h => ?_⟩
  obtain ⟨a, b, rfl⟩ := hz
  have h2 := normSq_eq_norm_sq (⟨a, b⟩ : ℂ)
  rw [h1, normSq_apply] at h2
  dsimp only at h h2
  have h3 : 2 * a ^ 2 = 1 := by
    have : (2 : ℝ) * a ^ 2 = 1 := by nlinarith
    exact_mod_cast this
  have h4 : IsSquare (2 : ℚ) := ⟨1 / a, by
    have ha : a ≠ 0 := by rintro rfl; norm_num at h3
    field_simp; linarith⟩
  have h5 : ¬ IsSquare (2 : ℚ) := by
    rw [Rat.isSquare_iff]
    rintro ⟨h6, -⟩
    obtain ⟨r, hr⟩ := h6
    have h7 : (2 : ℤ) = r * r := by simpa using hr
    have h8 : r.natAbs * r.natAbs = 2 := by have := congrArg Int.natAbs h7; rw [Int.natAbs_mul] at this; exact this.symm
    have : r.natAbs ≤ 2 := by nlinarith
    interval_cases r.natAbs <;> omega
  exact h5 h4

/-- **On the unit circle** off the axes, the cosine and the sine of `u arg z` are not `0` for a rational `u ≠ 0`. -/
theorem trig_mul_arg_ne_zero (sn : Bool) {z : ℂ} (hz : z ∈ gaussField) (h1 : ‖z‖ = 1) (hr : z.re ≠ 0)
    (hi : z.im ≠ 0) {u : ℚ} (hu : u ≠ 0) :
    (if sn then Real.sin (u * arg z) else Real.cos (u * arg z)) ≠ 0 := by
  intro h
  have hoff := offAxes_of_norm_one hz h1 hr hi
  -- `2 u arg z` is a multiple of `π`
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * (u * arg z) = j * Real.pi := by
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
      exact ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩
    · simp only [↓reduceIte] at h
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
      exact ⟨2 * k, by rw [← hk]; push_cast; ring⟩
  -- so a power of `z` is real
  obtain ⟨K, hK⟩ : ∃ K : ℕ, u.num = K ∨ u.num = -K := ⟨_, Int.natAbs_eq _⟩
  have hM : 2 * K ≠ 0 := by
    have := Rat.num_ne_zero.mpr hu
    omega
  refine (hoff.pow hz hM).2 ?_
  have hexp : z = exp (arg z * I) := by
    have := norm_mul_exp_arg_mul_I z
    rwa [h1, ofReal_one, one_mul, eq_comm] at this
  have hden : (u.den : ℝ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hu' : (u : ℝ) = u.num / u.den := by exact_mod_cast (Rat.num_div_den u).symm
  have h3 : 2 * (u.num : ℝ) * arg z = (j * u.den : ℤ) * Real.pi := by
    rw [hu'] at hj
    field_simp at hj
    push_cast; linarith
  have h4 : (z ^ (2 * K)).im = Real.sin ((2 * K : ℕ) * arg z) := by
    conv_lhs => rw [hexp]
    rw [← exp_natCast_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_im]
  rw [h4, Real.sin_eq_zero_iff]
  rcases hK with h5 | h5 <;> rw [h5] at h3
  · exact ⟨j * u.den, by rw [← h3]; push_cast; ring⟩
  · exact ⟨-(j * u.den), by rw [Int.cast_neg, neg_mul, ← h3]; push_cast; ring⟩

end Azurite
