/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11
public import Azurite.Texts.DLMF.Chapter8.Section7

@[expose] public section

/-!
# DLMF §8.13: the real function `γ*(a, x)`

§8.13 is about the real zeros of `γ*(a, x)`, which is entire in `a` and `x`. The continuation
`incGammaStarCont` of §8.4 is built from principal powers and is only `γ*` off the cut, so here
`γ*` is defined on all of `ℝ²` by its series (DLMF 8.7.1):

* `rG s = 1/Γ(s)` (Lean's `Γ(−n) = 0` makes this the entire `1/Γ`), `rG_eq_mul`
  (`1/Γ(s) = s/Γ(s + 1)` for every `s`), `rG_sign` (the sign `(−1)^{m+1}` on `(−m − 1, −m)`);
* `gStar a x = e^{−x} ∑ xᵏ/Γ(a + k + 1)`; `ofReal_gStar` (it is `e^{−z} 𝐌(1, 1 + a, z)`),
  `gStar_eq_incGammaStarCont` (`x > 0`), `gStar_neg_nat` (`γ*(−n, x) = xⁿ`, DLMF 8.4.12),
  `gStar_zero_right` (`γ*(a, 0) = 1/Γ(a + 1)`), `gStar_zero_left` (`γ*(0, x) = 1`);
* **`hasDerivAt_gStar`**: `x ∂ₓγ* + a γ* = e^{−x}/Γ(a)`;
* `gG a x = ∑ (−x)ᵏ/(k!(a + k))` and `gStar_eq_rG_mul_gG`: `γ* = gG/Γ(a)` (the second form of
  8.7.1);
* the signs at the ends: `eventually_gStar_pos` (`x → +∞`), `eventually_gG_pos` (`x → −∞`,
  `a < 0`).
-/

open Complex Finset Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `1/Γ` on the real line -/

/-- `1/Γ(s)`; with Lean's convention `Γ(−n) = 0` this is the entire function `1/Γ`. -/
noncomputable def rG (s : ℝ) : ℝ := (Real.Gamma s)⁻¹

/-- `1/Γ(s) = s/Γ(s + 1)`, for every `s`. -/
theorem rG_eq_mul (s : ℝ) : rG s = s * rG (s + 1) := by
  unfold rG
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

theorem rG_pos {s : ℝ} (hs : 0 < s) : 0 < rG s := inv_pos.mpr (Real.Gamma_pos_of_pos hs)

/-- The sign of `1/Γ` on `(−m − 1, −m)` is `(−1)^{m+1}`. -/
theorem rG_sign : ∀ (m : ℕ) {s : ℝ}, -((m : ℝ) + 1) < s → s < -(m : ℝ) →
    0 < (-1) ^ (m + 1) * rG s
  | 0, s, h1, h2 => by
    simp only [CharP.cast_eq_zero, zero_add, neg_zero] at h1 h2
    have := rG_pos (s := s + 1) (by linarith)
    rw [rG_eq_mul s, zero_add, pow_one]
    nlinarith
  | m + 1, s, h1, h2 => by
    have ih := rG_sign m (s := s + 1) (by push_cast at h1 ⊢; linarith)
      (by push_cast at h2 ⊢; linarith)
    have hs : s < 0 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast at h2; linarith
    have e : (-1 : ℝ) ^ (m + 1 + 1) * rG s = -s * ((-1) ^ (m + 1) * rG (s + 1)) := by
      rw [rG_eq_mul s]; ring
    rw [e]
    exact mul_pos (neg_pos.mpr hs) ih

theorem ofReal_rG (s : ℝ) : ((rG s : ℝ) : ℂ) = (Gamma (s : ℂ))⁻¹ := by
  rw [rG, Complex.ofReal_inv, Complex.Gamma_ofReal]

/-! ### Summability -/

/-- `∑ kᵖ Rᵏ |1/Γ(a + k + 1)|` converges. -/
theorem summable_rG (a : ℝ) {R : ℝ} (hR : 0 ≤ R) (p : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ p * R ^ k * |rG (a + k + 1)| := by
  rcases hR.eq_or_lt with rfl | hR
  · refine summable_of_ne_finset_zero (s := Finset.range 1) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow hk0]
  · refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    set N : ℕ := ⌈2 ^ (p + 1) * R + |a|⌉₊ + 1 with hN
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkN : 2 ^ (p + 1) * R + |a| + 1 ≤ (k : ℝ) := by
      have h1 := Nat.le_ceil (2 ^ (p + 1) * R + |a|)
      have h2 : ((N : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      rw [hN] at h2
      push_cast at h2
      linarith
    have hpos : 0 < a + k + 1 := by
      have := neg_abs_le a
      have : 0 ≤ 2 ^ (p + 1) * R := by positivity
      linarith
    have hrec : rG (a + k + 1) = (a + k + 1) * rG (a + ((k + 1 : ℕ) : ℝ) + 1) := by
      rw [rG_eq_mul (a + k + 1)]; push_cast; ring_nf
    set r := |rG (a + ((k + 1 : ℕ) : ℝ) + 1)| with hr
    have hr' : |rG (a + k + 1)| = (a + k + 1) * r := by rw [hrec, abs_mul, abs_of_pos hpos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), hr']
    have hk1 : (1 : ℝ) ≤ k := by
      have := abs_nonneg a
      have : 0 ≤ 2 ^ (p + 1) * R := by positivity
      linarith
    have hpow : ((k + 1 : ℕ) : ℝ) ^ p ≤ 2 ^ p * (k : ℝ) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) p
    have hR2 : 2 ^ p * R ≤ 1 / 2 * (a + k + 1) := by
      have h3 : 2 ^ (p + 1) * R ≤ a + k + 1 := by linarith [neg_abs_le a]
      rw [pow_succ] at h3
      linarith
    have hr0 : 0 ≤ r := abs_nonneg _
    have hkp : 0 ≤ (k : ℝ) ^ p * R ^ k * r := by positivity
    calc ((k + 1 : ℕ) : ℝ) ^ p * R ^ (k + 1) * r
        ≤ 2 ^ p * (k : ℝ) ^ p * R ^ (k + 1) * r := by gcongr
      _ = (k : ℝ) ^ p * R ^ k * r * (2 ^ p * R) := by ring
      _ ≤ (k : ℝ) ^ p * R ^ k * r * (1 / 2 * (a + k + 1)) :=
          mul_le_mul_of_nonneg_left hR2 hkp
      _ = 1 / 2 * ((k : ℝ) ^ p * R ^ k * ((a + k + 1) * r)) := by ring

theorem summable_gH (a x : ℝ) : Summable fun k : ℕ => x ^ k * rG (a + k + 1) := by
  refine Summable.of_norm ((summable_rG a (abs_nonneg x) 0).congr fun k => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, pow_zero, one_mul]

theorem summable_gH_mul (a x : ℝ) : Summable fun k : ℕ => (k : ℝ) * x ^ k * rG (a + k + 1) := by
  refine Summable.of_norm ((summable_rG a (abs_nonneg x) 1).congr fun k => ?_)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    pow_one, Nat.abs_cast]

/-! ### The function -/

/-- `∑ xᵏ/Γ(a + k + 1)`. -/
noncomputable def gH (a x : ℝ) : ℝ := ∑' k : ℕ, x ^ k * rG (a + k + 1)

/-- **`γ*(a, x)` for real `a`, `x`** (DLMF 8.7.1): `e^{−x} ∑ xᵏ/Γ(a + k + 1)`. -/
noncomputable def gStar (a x : ℝ) : ℝ := Real.exp (-x) * gH a x

/-- The derivative of `gH` in `x`. -/
noncomputable def gHD (a x : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * x ^ (k - 1) * rG (a + k + 1)

theorem hasDerivAt_gH (a x : ℝ) : HasDerivAt (gH a) (gHD a x) x := by
  set R := |x| + 1 with hR
  have hR1 : 1 ≤ R := by linarith [abs_nonneg x]
  have hu : Summable fun k : ℕ => (k : ℝ) * R ^ (k - 1) * |rG (a + k + 1)| := by
    refine ((summable_rG a (R := R) (by linarith) 1).mul_left R⁻¹).congr fun k => ?_
    have hR0 : R ≠ 0 := by linarith
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_one, pow_succ]
      field_simp
  have h := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-R) R) hu isOpen_Ioo isPreconnected_Ioo
    (g := fun (k : ℕ) (y : ℝ) => y ^ k * rG (a + k + 1))
    (g' := fun (k : ℕ) (y : ℝ) => (k : ℝ) * y ^ (k - 1) * rG (a + k + 1))
    (fun k y _ => (hasDerivAt_pow k y).mul_const _)
    (fun k y hy => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        Nat.abs_cast]
      have : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      gcongr)
    (y₀ := 0) (y := x) ⟨by linarith, by linarith⟩ (summable_gH a 0)
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  exact h

/-- `x gH′ + a gH = 1/Γ(a) + x gH`. -/
theorem gH_ode (a x : ℝ) : x * gHD a x + a * gH a x = rG a + x * gH a x := by
  have h1 : x * gHD a x = ∑' k : ℕ, (k : ℝ) * x ^ k * rG (a + k + 1) := by
    rw [gHD, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have h2 : (∑' k : ℕ, (k : ℝ) * x ^ k * rG (a + k + 1)) + a * gH a x =
      ∑' k : ℕ, x ^ k * rG (a + k) := by
    rw [gH, ← tsum_mul_left, ← (summable_gH_mul a x).tsum_add ((summable_gH a x).mul_left a)]
    refine tsum_congr fun k => ?_
    rw [rG_eq_mul (a + k)]; ring
  have hs : Summable fun k : ℕ => x ^ k * rG (a + k) :=
    (summable_gH (a - 1) x).congr fun k => by ring_nf
  have h3 : ∑' k : ℕ, x ^ k * rG (a + k) = rG a + x * gH a x := by
    rw [hs.tsum_eq_zero_add, gH, ← tsum_mul_left]
    simp only [pow_zero, CharP.cast_eq_zero, add_zero, one_mul]
    congr 1
    refine tsum_congr fun k => ?_
    push_cast; ring_nf
  rw [h1, h2, h3]

/-- **The differential equation**: `x ∂ₓγ*(a, x) + a γ*(a, x) = e^{−x}/Γ(a)`. -/
theorem hasDerivAt_gStar (a x : ℝ) :
    ∃ D : ℝ, HasDerivAt (gStar a) D x ∧ x * D + a * gStar a x = Real.exp (-x) * rG a := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
    have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    simp only [mul_neg, mul_one] at this
    exact this
  refine ⟨-Real.exp (-x) * gH a x + Real.exp (-x) * gHD a x, he.mul (hasDerivAt_gH a x), ?_⟩
  have := gH_ode a x
  rw [gStar]
  linear_combination Real.exp (-x) * this

theorem differentiable_gStar (a : ℝ) : Differentiable ℝ (gStar a) := fun x => by
  obtain ⟨D, hD, -⟩ := hasDerivAt_gStar a x
  exact hD.differentiableAt

theorem continuous_gStar (a : ℝ) : Continuous (gStar a) := (differentiable_gStar a).continuous

/-! ### Values -/

theorem gStar_zero_right (a : ℝ) : gStar a 0 = rG (a + 1) := by
  rw [gStar, gH, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

/-- The complex form: `γ*(a, x) = e^{−x} ∑ xᵏ/Γ(a + k + 1)` with the complex `Γ`. -/
theorem ofReal_gH (a x : ℝ) :
    ((gH a x : ℝ) : ℂ) = ∑' k : ℕ, (x : ℂ) ^ k / Gamma ((a : ℂ) + k + 1) := by
  rw [gH, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ofReal_rG, div_eq_mul_inv]
  push_cast
  rfl

theorem ofReal_gStar (a x : ℝ) :
    ((gStar a x : ℝ) : ℂ) = cexp (-(x : ℂ)) * olverM 1 (1 + a) x := by
  rw [gStar, Complex.ofReal_mul, ofReal_gH, olverM_one_one_add, Complex.ofReal_exp,
    Complex.ofReal_neg]

/-- **`gStar` is DLMF's `γ*`** off the cut. -/
theorem gStar_eq_incGammaStarCont (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ((gStar a x : ℝ) : ℂ) = incGammaStarCont a x := by
  rw [dlmf_8_7_1 (a : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx), gStar, Complex.ofReal_mul,
    ofReal_gH, Complex.ofReal_exp, Complex.ofReal_neg]

/-- **DLMF 8.4.12**: `γ*(−n, x) = xⁿ`. -/
theorem gStar_neg_nat (n : ℕ) (x : ℝ) : gStar (-n) x = x ^ n := by
  apply Complex.ofReal_injective
  rw [ofReal_gStar, Complex.ofReal_pow]
  push_cast
  exact (olverM_neg_nat n x).2

theorem gStar_zero_left (x : ℝ) : gStar 0 x = 1 := by
  have := gStar_neg_nat 0 x
  simpa using this

/-! ### The second series -/

/-- `∑ (−x)ᵏ/(k!(a + k))`, so that `γ*(a, x) = gG(a, x)/Γ(a)`. -/
noncomputable def gG (a x : ℝ) : ℝ := ∑' k : ℕ, (-x) ^ k / (k ! * (a + k))

theorem ofReal_gG (a x : ℝ) : ((gG a x : ℝ) : ℂ) = incGammaSeries a x := by
  rw [gG, Complex.ofReal_tsum, incGammaSeries]
  refine tsum_congr fun k => ?_
  push_cast
  rfl

theorem summable_gG (a x : ℝ) : Summable fun k : ℕ => (-x) ^ k / (k ! * (a + k)) := by
  refine Summable.of_norm ((summable_norm_incGammaSeries (a : ℂ) (x : ℂ)).congr fun k => ?_)
  rw [← Complex.norm_real]
  push_cast
  rfl

theorem ne_neg_natCast_ofReal {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) : ∀ n : ℕ, (a : ℂ) ≠ -n := by
  intro n h
  apply ha n
  exact_mod_cast h

/-- **The second form of DLMF 8.7.1**: `γ*(a, x) = (1/Γ(a)) ∑ (−x)ᵏ/(k!(a + k))`,
`a ≠ 0, −1, …`. -/
theorem gStar_eq_rG_mul_gG {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (x : ℝ) :
    gStar a x = rG a * gG a x := by
  have ha' := ne_neg_natCast_ofReal ha
  have ha0 : (a : ℂ) ≠ 0 := by simpa using ha' 0
  have hG : Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero ha'
  apply Complex.ofReal_injective
  rw [ofReal_gStar, Complex.ofReal_mul, ofReal_rG, ofReal_gG, olverM_eq (one_add_ne_neg ha'),
    kummerM_one_one_add ha', incGammaSeries_eq ha', add_comm (1 : ℂ) (a : ℂ),
    Complex.Gamma_add_one _ ha0]
  field_simp

theorem natCast_ne_of_ne_neg {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (k : ℕ) : a + k ≠ 0 := fun h =>
  ha k (by linarith)

/-! ### Signs at the ends -/

/-- `γ*(a, x) > 0` for large `x`: `γ*(a, x) = x^{−a}(1 − Γ(a, x)/Γ(a))`, `Γ(a, x) → 0`. -/
theorem eventually_gStar_pos (a : ℝ) : ∀ᶠ x in atTop, 0 < gStar a x := by
  have hlim := tendsto_incGammaUpper_atTop (a : ℂ)
  have h2 : Tendsto (fun x : ℝ => 1 - incGammaUpper a x * (Gamma (a : ℂ))⁻¹) atTop (𝓝 1) := by
    have := (hlim.mul_const (Gamma (a : ℂ))⁻¹).const_sub 1
    simpa using this
  have h3 := h2.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h3, eventually_gt_atTop 0] with x hx hx0
  have he := gStar_eq_incGammaStarCont a hx0
  rw [incGammaStarCont] at he
  have hc : (x : ℂ) ^ (-(a : ℂ)) = ((x ^ (-a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx0.le]; push_cast; rfl
  have hre := congrArg Complex.re he
  rw [Complex.ofReal_re, hc, Complex.re_ofReal_mul] at hre
  rw [hre]
  refine mul_pos (Real.rpow_pos_of_pos hx0 _) ?_
  set w := 1 - incGammaUpper a x * (Gamma (a : ℂ))⁻¹ with hw
  have h4 : ‖w - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have h5 := Complex.abs_re_le_norm (w - 1)
  rw [Complex.sub_re, Complex.one_re] at h5
  linarith [(abs_le.mp (h5.trans h4.le)).1]

/-- For `a < 0` not an integer, `∑ (−x)ᵏ/(k!(a + k)) > 0` for large negative `x`: with
`m = ⌈−a⌉`, the term `yᵐ/(m!(a + m))` (`y = −x`) dominates the finitely many negative ones. -/
theorem eventually_gG_pos {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (ha0 : a < 0) :
    ∀ᶠ x in atBot, 0 < gG a x := by
  set m := ⌈-a⌉₊ with hm
  have hm1 : 1 ≤ m := by
    rw [hm, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]; linarith
  have ham : 0 < a + m := by
    have h1 : -a ≤ m := Nat.le_ceil (-a)
    rcases (show 0 ≤ a + m by linarith).eq_or_lt with h | h
    · exact absurd (by linarith : a = -m) (ha m)
    · exact h
  set C := ∑ k ∈ range m, 1 / ((k ! : ℝ) * |a + k|) with hC
  have hC0 : 0 ≤ C := sum_nonneg fun k _ => by positivity
  filter_upwards [eventually_le_atBot (-(1 + C * (m ! * (a + m))))] with x hx
  set y := -x with hy
  have hy1 : 1 ≤ y := by
    have : 0 ≤ C * (m ! * (a + m)) := by positivity
    linarith
  have hyC : C * (m ! * (a + m)) < y := by linarith
  have hterm : ∀ k : ℕ, (-x) ^ k / (k ! * (a + k)) = y ^ k / (k ! * (a + k)) := fun k => by
    rw [hy]
  -- the terms beyond `m` are nonnegative
  have hge : ∑ k ∈ range (m + 1), (-x) ^ k / (k ! * (a + k)) ≤ gG a x := by
    refine (summable_gG a x).sum_le_tsum _ (fun k hk => ?_)
    have hk : m + 1 ≤ k := by simpa using hk
    rw [hterm]
    have : 0 < a + k := by
      have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
      linarith
    positivity
  have hlow : ∀ k ∈ range m, -(y ^ (m - 1) * (1 / ((k ! : ℝ) * |a + k|))) ≤
      (-x) ^ k / (k ! * (a + k)) := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [hterm]
    have hak : a + k ≠ 0 := natCast_ne_of_ne_neg ha k
    have h1 : |y ^ k / (k ! * (a + k))| = y ^ k * (1 / ((k ! : ℝ) * |a + k|)) := by
      rw [abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity)]; ring
    have h2 : y ^ k ≤ y ^ (m - 1) := pow_le_pow_right₀ hy1 (by omega)
    have h3 := neg_abs_le (y ^ k / (k ! * (a + k)))
    rw [h1] at h3
    have h4 : 0 ≤ 1 / ((k ! : ℝ) * |a + k|) := by positivity
    nlinarith
  have hsplit : ∑ k ∈ range (m + 1), (-x) ^ k / (k ! * (a + k)) =
      ∑ k ∈ range m, (-x) ^ k / (k ! * (a + k)) + y ^ m / (m ! * (a + m)) := by
    rw [sum_range_succ, hterm]
  have hbig : y ^ (m - 1) * C < y ^ m / (m ! * (a + m)) := by
    have hym : y ^ m = y ^ (m - 1) * y := by rw [← pow_succ]; congr 1; omega
    rw [hym, lt_div_iff₀ (by positivity)]
    have : 0 < y ^ (m - 1) := by positivity
    nlinarith
  have hsum : -(y ^ (m - 1) * C) ≤ ∑ k ∈ range m, (-x) ^ k / (k ! * (a + k)) := by
    rw [hC, mul_sum, ← sum_neg_distrib]
    exact sum_le_sum hlow
  linarith

end Azurite.DLMF
