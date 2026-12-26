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
# Powers of Gaussian rationals with an extremely small exponent

Let `z ≠ 0, 1` be a Gaussian rational and `u = m / n ≠ 0` a small rational number in lowest terms whose denominator is large
compared with the numerators and the denominator of `z`.

* `irrational_cpow_tiny_real`: both parts of `z ^ u` are irrational, except the imaginary part for `z > 0`, which is `0`.
* `irrational_cpow_tiny_nonreal`: both parts of `z ^ (u + vi)`, `v ≠ 0`, are irrational.

The first needs two facts about roots: a rational number other than `1` is not an `n`-th power for a large `n`
(`two_pow_le_of_rat_pow`), and on the unit circle the principal `n`-th root is not in `ℚ(i)` for a large `n`
(`root_not_mem_of_large`), because its imaginary part would be smaller than the denominator allows.
-/

namespace Azurite

open Complex

/-- If `t ^ n = A / D` for a rational `t > 0` other than `1`, then `2 ^ n ≤ max A D`. -/
theorem two_pow_le_of_rat_pow {t : ℚ} (ht : 0 < t) (h1 : t ≠ 1) {n A D : ℕ} (hA : A ≠ 0) (hD : D ≠ 0)
    (h : t ^ n = (A : ℚ) / D) : 2 ^ n ≤ max A D := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hden : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hnum : 0 < t.num := Rat.num_pos.mpr ht
  obtain ⟨α, hα⟩ : ∃ α : ℕ, t.num = α := ⟨t.num.toNat, (Int.toNat_of_nonneg hnum.le).symm⟩
  have hα0 : 0 < α := by omega
  have hcop : Nat.Coprime α t.den := by
    have := t.reduced
    rwa [hα, Int.natAbs_natCast] at this
  have e : α ^ n * D = A * t.den ^ n := by
    have h2 : ((α : ℚ) / t.den) ^ n = (A : ℚ) / D := by
      rw [← h]
      congr 1
      conv_rhs => rw [← Rat.num_div_den t, hα]
      push_cast; rfl
    rw [div_pow, div_eq_div_iff (pow_ne_zero n hden) hD'] at h2
    exact_mod_cast h2
  have hc : Nat.Coprime (α ^ n) (t.den ^ n) := Nat.Coprime.pow n n hcop
  have d1 : α ^ n ∣ A := hc.dvd_of_dvd_mul_right (Dvd.intro _ e)
  have d2 : t.den ^ n ∣ D := hc.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ e.symm)
  by_cases ha : α = 1
  · have hb : 2 ≤ t.den := by
      by_contra hc'
      have hd1 : t.den = 1 := by have := t.den_pos; omega
      refine h1 ?_
      rw [← Rat.num_div_den t, hα, ha, hd1]; simp
    exact ((Nat.pow_le_pow_left hb n).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) d2)).trans (le_max_right _ _)
  · have hb : 2 ≤ α := by omega
    exact ((Nat.pow_le_pow_left hb n).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) d1)).trans (le_max_left _ _)

/-- On the unit circle, the principal `n`-th root of `z ≠ 1` with the denominator `D` is not in `ℚ(i)` for `n ≥ 4D`. -/
theorem root_not_mem_of_large {z : ℂ} (h1 : ‖z‖ = 1) (hz1 : z ≠ 1) {D : ℕ} (hD : D ≠ 0) {a b : ℤ}
    (hab : (D : ℂ) * z = ⟨a, b⟩) {n : ℕ} (hn : 4 * D ≤ n) : z ^ ((n : ℕ) : ℂ)⁻¹ ∉ gaussField := by
  intro hK
  have hn0 : n ≠ 0 := by omega
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [h1]; exact one_pos)
  set x := z ^ ((n : ℕ) : ℂ)⁻¹ with hx
  -- `D x` is a Gaussian integer
  have hDK : (D : ℂ) * x ∈ gaussField := gaussField.mul_mem (by
    have := ratCast_mem_gaussField (D : ℚ)
    exact_mod_cast this) hK
  have hpow : ((D : ℂ) * x) ^ n = ⟨(((D : ℤ) ^ (n - 1) * a : ℤ) : ℝ), (((D : ℤ) ^ (n - 1) * b : ℤ) : ℝ)⟩ := by
    rw [mul_pow, hx, cpow_nat_inv_pow z hn0]
    have e : (D : ℂ) ^ n = (D : ℂ) ^ (n - 1) * D := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    rw [e, mul_assoc, hab]
    apply Complex.ext
    · have : ((D : ℂ) ^ (n - 1)) = (((D : ℝ) ^ (n - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, re_ofReal_mul]; push_cast; rfl
    · have : ((D : ℂ) ^ (n - 1)) = (((D : ℝ) ^ (n - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, im_ofReal_mul]; push_cast; rfl
  obtain ⟨c, d, hcd⟩ := exists_int_root hDK hn0 hpow
  -- the root
  have hθ0 : arg z ≠ 0 := fun h => hz1 (by
    have := norm_mul_exp_arg_mul_I z
    rw [h1, h] at this
    simpa using this.symm)
  have hxe : x = exp ((arg z / n : ℝ) * I) := by
    rw [hx, cpow_def_of_ne_zero hz0]
    congr 1
    have hl : log z = (arg z : ℂ) * I := by
      apply Complex.ext
      · rw [log_re, h1, Real.log_one]; simp
      · rw [log_im]; simp
    rw [hl]; push_cast; field_simp
  have him : (d : ℝ) = D * Real.sin (arg z / n) := by
    have h2 := congrArg im hcd
    rw [hxe, show ((D : ℂ)) = ((D : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, exp_ofReal_mul_I_im] at h2
    exact h2.symm
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hnD : (4 : ℝ) * D ≤ n := by exact_mod_cast hn
  have hang : |arg z / n| ≤ Real.pi / n := by
    rw [abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (abs_arg_le_pi z) hn'.le
  have hang0 : arg z / n ≠ 0 := div_ne_zero hθ0 hn'.ne'
  have hlt : Real.pi / n < 1 / D := by
    rw [div_lt_div_iff₀ hn' hD']; nlinarith
  have hsin0 : Real.sin (arg z / n) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    have hk0 : k ≠ 0 := by rintro rfl; exact hang0 (by rw [← hk]; simp)
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h3 : |arg z / n| = |(k : ℝ)| * Real.pi := by rw [← hk, abs_mul, abs_of_pos hpi]
    have h4 : Real.pi / n < 1 := hlt.trans_le (by rw [div_le_one hD']; exact hD1)
    have h5 : Real.pi ≤ |(k : ℝ)| * Real.pi := le_mul_of_one_le_left hpi.le this
    have h6 : Real.pi / n ≤ Real.pi / 4 := by
      apply div_le_div_of_nonneg_left hpi.le (by norm_num)
      linarith
    linarith
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at him
    exact hsin0 ((mul_eq_zero.mp him.symm).resolve_left hD'.ne')
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
  have hs : |Real.sin (arg z / n)| < 1 / D := (Real.abs_sin_le_abs.trans hang).trans_lt hlt
  rw [him, abs_mul, abs_of_pos hD'] at hd1
  rw [lt_div_iff₀ hD'] at hs
  linarith

/-- If a part of `z ^ (m/n)` is rational and not `0`, then `|z|²` is the `n`-th power of a rational number. -/
theorem exists_root_of_rational_part (sn : Bool) {z : ℂ} (hz : z ∈ gaussField) (h0 : z ≠ 0) {m : ℤ} {n : ℕ}
    (hn : n ≠ 0) (hc : IsCoprime m (n : ℤ)) {q : ℚ} (hq : partOf sn (z ^ ((m / n : ℝ) : ℂ)) = q) (hq0 : q ≠ 0) :
    ∃ t : ℚ, 0 < t ∧ (t : ℝ) ^ n = ‖z‖ ^ 2 := by
  have hxn : (z ^ ((m / n : ℝ) : ℂ)) ^ n = z ^ m := by
    rw [cpow_div_eq, ← zpow_natCast, zpow_comm, zpow_natCast, cpow_nat_inv_pow z hn]
  obtain ⟨N, hN⟩ := rational_normSq sn hn (by rw [hxn]; exact zpow_mem hz m) hq hq0
  rw [Complex.normSq_eq_norm_sq] at hN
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

/-- The cosine and the sine of a small angle that is not `0` are not among the rational values of Niven's theorem. -/
theorem trig_small_bounds {x : ℝ} (h0 : x ≠ 0) (hx : |x| < Real.pi / 6) :
    1 / 2 < Real.cos x ∧ Real.cos x < 1 ∧ 0 < |Real.sin x| ∧ |Real.sin x| < 1 / 2 := by
  have hpi := Real.pi_pos
  have h1 : 0 < |x| := abs_pos.mpr h0
  have hc : Real.cos x = Real.cos |x| := (Real.cos_abs x).symm
  have hs : |Real.sin x| = Real.sin |x| := by
    rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h' (by rw [h] at hx; linarith))]
    · rw [h, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h' (by rw [h] at hx; linarith))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two h1.le (by linarith) (by linarith)
  · rw [hc, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) h1
  · rw [hs]; exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  · rw [hs, ← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hx

/-- **A real exponent that is extremely small.**  For a Gaussian rational `z ≠ 0, 1` and `u = m / n` with `0 < |u| ≤ 1/8`: if
`|z|²` is not an `n`-th power, or `|z| = 1` and the principal `n`-th root of `z` is not in `ℚ(i)`, then the parts of `z ^ u` are
irrational, except the imaginary part for `z > 0`. -/
theorem irrational_cpow_tiny_real (sn : Bool) {z : ℂ} (hz : z ∈ gaussField) (h0 : z ≠ 0) {m : ℤ} {n : ℕ} (hn : n ≠ 0)
    (hc : IsCoprime m (n : ℤ)) (hm : m ≠ 0) (hu : |(m / n : ℝ)| ≤ 1 / 8)
    (H1 : ‖z‖ ≠ 1 → ∀ t : ℚ, 0 < t → (t : ℝ) ^ n ≠ ‖z‖ ^ 2) (H2 : ‖z‖ = 1 → z ^ ((n : ℕ) : ℂ)⁻¹ ∉ gaussField)
    (hz1 : z ≠ 1) (hs : ¬ (arg z = 0 ∧ sn = true)) : Irrational (partOf sn (z ^ ((m / n : ℝ) : ℂ))) := by
  have hpi := Real.pi_pos
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hu0 : (m / n : ℝ) ≠ 0 := div_ne_zero (by exact_mod_cast hm) hn'
  have hpart := partOf_cpow_real sn h0 (m / n)
  have hR : 0 < ‖z ^ ((m / n : ℝ) : ℂ)‖ := norm_pos_iff.mpr fun h => by
    have := norm_cpow_real_pow (z := z) (m := m) hn
    rw [h, norm_zero, zero_pow hn] at this
    exact (zpow_ne_zero m (norm_ne_zero_iff.mpr h0)) this.symm
  rintro ⟨q, hq⟩
  -- the part is not `0`
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, hpart] at hq
    have hcs := (mul_eq_zero.mp hq.symm).resolve_left hR.ne'
    by_cases hθ : arg z = 0
    · rw [hθ, mul_zero] at hcs
      cases sn
      · simp at hcs
      · exact hs ⟨hθ, rfl⟩
    · have hx0 : (m / n : ℝ) * arg z ≠ 0 := mul_ne_zero hu0 hθ
      have hx1 : |(m / n : ℝ) * arg z| < Real.pi / 6 := by
        rw [abs_mul]
        have := abs_arg_le_pi z
        have := abs_nonneg (m / n : ℝ)
        nlinarith [abs_nonneg (arg z)]
      obtain ⟨b1, -, b3, -⟩ := trig_small_bounds hx0 hx1
      cases sn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcs; linarith
      · simp only [↓reduceIte] at hcs; rw [hcs, abs_zero] at b3; exact lt_irrefl _ b3
  obtain ⟨t, ht, htn⟩ := exists_root_of_rational_part sn hz h0 hn hc hq.symm hq0
  by_cases hnorm : ‖z‖ = 1
  swap
  · exact H1 hnorm t ht htn
  have hθ : arg z ≠ 0 := fun h => hz1 (by
    have := norm_mul_exp_arg_mul_I z
    rw [hnorm, h] at this
    simpa using this.symm)
  have hx0 : (m / n : ℝ) * arg z ≠ 0 := mul_ne_zero hu0 hθ
  have hx1 : |(m / n : ℝ) * arg z| < Real.pi / 6 := by
    rw [abs_mul]
    have := abs_arg_le_pi z
    have := abs_nonneg (m / n : ℝ)
    nlinarith [abs_nonneg (arg z)]
  obtain ⟨b1, b2, b3, b4⟩ := trig_small_bounds hx0 hx1
  by_cases hax : z.re ≠ 0 ∧ z.im ≠ 0
  · -- off the axes
    have hoff := offAxes_of_norm_one hz hnorm hax.1 hax.2
    exact irrational_cpow_offAxes sn hz hoff hn hc (H2 hnorm) ⟨q, hq⟩
  · -- `z` is `−1`, `i` or `−i`, and the angle is a rational multiple of `π`
    have hR1 : ‖z ^ ((m / n : ℝ) : ℂ)‖ = 1 := by
      have := norm_cpow_real_pow (z := z) (m := m) hn
      rw [hnorm, one_zpow] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this
    obtain ⟨k, hk⟩ : ∃ k : ℚ, arg z = k * Real.pi := by
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := normSq_eq_norm_sq z
        rw [hnorm, normSq_apply] at this
        nlinarith
      by_cases hre : z.re = 0
      · have him : z.im = 1 ∨ z.im = -1 := by
          rw [hre] at hsq
          have : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases him with h | h
        · exact ⟨1 / 2, by rw [arg_eq_pi_div_two_iff.mpr ⟨hre, by rw [h]; norm_num⟩]; push_cast; ring⟩
        · exact ⟨-1 / 2, by rw [arg_eq_neg_pi_div_two_iff.mpr ⟨hre, by rw [h]; norm_num⟩]; push_cast; ring⟩
      · have him : z.im = 0 := by
          by_contra h; exact hax ⟨hre, h⟩
        have hre1 : z.re < 0 := by
          by_contra hge
          have hpos : 0 ≤ z.re := not_lt.mp hge
          exact hθ (arg_eq_zero_iff.mpr ⟨hpos, him⟩)
        exact ⟨1, by rw [arg_eq_pi_iff.mpr ⟨hre1, him⟩]; simp⟩
    rw [hpart, hR1, one_mul] at hq
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq
      have h2 := niven (θ := (m / n : ℝ) * arg z) ⟨m / n * k, by rw [hk]; push_cast; ring⟩ ⟨q, hq.symm⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with h | h | h | h | h <;> linarith
    · simp only [↓reduceIte] at hq
      have h2 := niven (θ := (m / n : ℝ) * arg z - Real.pi / 2) ⟨m / n * k - 1 / 2, by rw [hk]; push_cast; ring⟩
        ⟨q, by rw [Real.cos_sub_pi_div_two]; exact hq.symm⟩
      rw [Real.cos_sub_pi_div_two] at h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with h | h | h | h | h <;> rw [h] at b3 b4 <;> first | (norm_num at b3; done) | norm_num at b4

/-- **An extremely small real part of an exponent that is not real.**  For Gaussian rationals `z ≠ 0, 1` and `u + vi` with
`0 < |u| ≤ 1/8` and `v ≠ 0`, both parts of `z ^ (u + vi)` are irrational. -/
theorem irrational_cpow_tiny_nonreal (sn : Bool) {a b u v : ℚ} (h0 : (⟨a, b⟩ : ℂ) ≠ 0) (h1 : (⟨a, b⟩ : ℂ) ≠ 1)
    (hu0 : u ≠ 0) (hu : |(u : ℝ)| ≤ 1 / 8) (hv : v ≠ 0) :
    Irrational (partOf sn ((⟨a, b⟩ : ℂ) ^ (⟨u, v⟩ : ℂ))) := by
  by_cases hn : a * a + b * b = 1
  swap
  · exact irrational_cpow_part sn h0 hn hv
  have hpi := Real.pi_pos
  set z : ℂ := ⟨a, b⟩ with hzd
  have hnorm : ‖z‖ = 1 := by
    have h2 : (a : ℝ) * a + b * b = 1 := by exact_mod_cast hn
    rw [Complex.norm_def, Complex.normSq_apply]
    show √((a : ℝ) * a + b * b) = 1
    rw [h2, Real.sqrt_one]
  have hθ : arg z ≠ 0 := fun h => h1 (by
    have := norm_mul_exp_arg_mul_I z
    rw [hnorm, h] at this
    simpa using this.symm)
  have hx0 : (u : ℝ) * arg z ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hθ
  have hx1 : |(u : ℝ) * arg z| < Real.pi / 6 := by
    rw [abs_mul]
    have := abs_arg_le_pi z
    have := abs_nonneg (u : ℝ)
    nlinarith [abs_nonneg (arg z)]
  obtain ⟨b1, -, b3, -⟩ := trig_small_bounds hx0 hx1
  refine irrational_cpow_part_unit sn hn (fun ha => h1 ?_) hv ?_
  · have hb : b = 0 := by rw [ha] at hn; nlinarith
    rw [hzd, ha, hb]; apply Complex.ext <;> simp
  · rw [cpow_def_of_ne_zero h0]
    have e : log z * (⟨u, v⟩ : ℂ) = ⟨-(arg z * v), u * arg z⟩ := by
      apply Complex.ext
      · rw [mul_re, log_re, log_im, hnorm, Real.log_one]; simp
      · rw [mul_im, log_re, log_im, hnorm, Real.log_one]; simp; ring
    rw [e, partOf_exp]
    refine mul_ne_zero (Real.exp_pos _).ne' ?_
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; intro h; rw [h, abs_zero] at b3; exact lt_irrefl _ b3

end Azurite
