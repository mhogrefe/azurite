/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section13Cert

@[expose] public section

/-!
# DLMF Table 8.13.1: the double zeros `(a_n^*, x_n^*)`, certified

For each `n = 1, …, 6`, with `c ≈ a_n^*`, `r = 2·10⁻⁸`, `X₁ = x_n^* − 2·10⁻¹⁷`,
`X₂ = x_n^* + 10⁻⁹` (26-digit rationals, chosen with mpmath), `doubleZero_cert` gives
`c − r < a_n^* < c + r` and `X₁ < x_n^* < X₂`. Its hypotheses are signs of
`gG(a, X) = ∑ (−X)ᵏ/(k!(a + k))`, certified by exact rational partial sums (`serQ`, 45 terms,
evaluated by the kernel) with tails at most `2X^K/(K!(a + K))` (`gG_pos_of_q`, `gG_neg_of_q`), and,
on `[c − r, c + r]`, the second-order expansion `gG_ge_of_near` (`gG_pos_near_of_q`).

Several table entries are within `10⁻⁷` of a rounding boundary (`a_1^* = −1.644245257…`,
`x_4^* = 1.807535087…`, `a_6^* = −11.631255098…`), so the certified enclosures are of width
`4·10⁻⁸` in `a` and `10⁻⁹` in `x`.
-/

open Complex Finset Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### From rational partial sums to the series -/

theorem serQ_gG (Y : ℚ) (a : ℚ) (K : ℕ) :
    ((serQ Y (fun k => a + k) K).1 : ℝ) = ∑ k ∈ range K, (Y : ℝ) ^ k / (k ! * ((a : ℝ) + k)) := by
  rw [(serQ_spec Y _ K).1]; push_cast; rfl

theorem abs_gG_sub_le {a X : ℝ} (K : ℕ) (hX : 0 ≤ X) (haK : 0 < a + K) (h2X : 2 * X ≤ K + 1) :
    |gG a X - ∑ k ∈ range K, (-X) ^ k / (k ! * (a + k))| ≤ 2 * (X ^ K / K !) * (1 / (a + K)) := by
  refine abs_tsum_sub_sum_le_exp (summable_gG a X) hX (by positivity) h2X fun k hk => ?_
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hX, abs_mul, Nat.abs_cast,
    abs_of_pos (by linarith), div_mul_eq_div_div, div_eq_mul_one_div (X ^ k / k !)]
  gcongr

theorem gG_pos_of_q {a X : ℚ} (K : ℕ) (hX : 0 ≤ X) (haK : 0 < a + K) (h2X : 2 * X ≤ K + 1)
    (h : 0 < (serQ (-X) (fun k => a + k) K).1 - 2 * (X ^ K / K !) / (a + K)) :
    0 < gG (a : ℝ) (X : ℝ) := by
  have hb := abs_gG_sub_le (a := (a : ℝ)) (X := (X : ℝ)) K (by exact_mod_cast hX)
    (by exact_mod_cast haK) (by exact_mod_cast h2X)
  have h' : (0 : ℝ) < ((serQ (-X) (fun k => a + k) K).1 : ℝ) - 2 * ((X : ℝ) ^ K / K !) / (a + K) := by
    exact_mod_cast h
  rw [serQ_gG] at h'
  push_cast at h'
  have := (abs_le.mp hb).1
  rw [mul_one_div] at this
  linarith

theorem gG_neg_of_q {a X : ℚ} (K : ℕ) (hX : 0 ≤ X) (haK : 0 < a + K) (h2X : 2 * X ≤ K + 1)
    (h : (serQ (-X) (fun k => a + k) K).1 + 2 * (X ^ K / K !) / (a + K) < 0) :
    gG (a : ℝ) (X : ℝ) < 0 := by
  have hb := abs_gG_sub_le (a := (a : ℝ)) (X := (X : ℝ)) K (by exact_mod_cast hX)
    (by exact_mod_cast haK) (by exact_mod_cast h2X)
  have h' : ((serQ (-X) (fun k => a + k) K).1 : ℝ) + 2 * ((X : ℝ) ^ K / K !) / (a + K) < 0 := by
    exact_mod_cast h
  rw [serQ_gG] at h'
  push_cast at h'
  have := (abs_le.mp hb).2
  rw [mul_one_div] at this
  linarith

/-- A uniform distance to the poles on `[c − r, c + r] ⊂ I`. -/
theorem exists_dist_poles {n : ℕ} {c r : ℝ} (hr : 0 ≤ r) (hL : -2 * (n : ℝ) < c - r)
    (hU : c + r < 1 - 2 * (n : ℝ)) : ∃ d > 0, ∀ k : ℕ, d + r ≤ |c + k| := by
  refine ⟨min (c - r + 2 * n) (1 - 2 * n - (c + r)), lt_min (by linarith) (by linarith),
    fun k => ?_⟩
  rcases le_or_gt (2 * n) k with hk | hk
  · have : (2 * n : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_pos (by linarith)]; linarith [min_le_left (c - r + 2 * n) (1 - 2 * n - (c + r))]
  · have : (k : ℝ) ≤ 2 * n - 1 := by
      have : k + 1 ≤ 2 * n := hk
      have : ((k + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    rw [abs_of_neg (by linarith)]
    linarith [min_le_right (c - r + 2 * n) (1 - 2 * n - (c + r))]

theorem gG_pos_near_of_q {n : ℕ} {c r X : ℚ} (K : ℕ) (hX : 0 ≤ X) (hr : 0 ≤ r)
    (hL : -2 * (n : ℚ) < c - r) (hU : c + r < 1 - 2 * (n : ℚ)) (hcK : r < c + K)
    (h2X : 2 * X ≤ K + 1)
    (h : 0 < ((serQ (-X) (fun k => c + k) K).1 - 2 * (X ^ K / K !) / (c + K)) -
      r * (|(serQ (-X) (fun k => (c + k) ^ 2) K).1| + 2 * (X ^ K / K !) / (c + K) ^ 2) -
      r ^ 2 * ((serQ X (fun k => (|c + k| - r) * (c + k) ^ 2) K).1 +
        2 * (X ^ K / K !) / ((c + K - r) * (c + K) ^ 2))) :
    ∀ a : ℝ, (((c - r : ℚ)) : ℝ) ≤ a → a ≤ ((c + r : ℚ) : ℝ) → 0 < gG a X := by
  intro a ha1 ha2
  push_cast at ha1 ha2
  have hXr : (0 : ℝ) ≤ X := by exact_mod_cast hX
  have hrr : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : -2 * (n : ℝ) < c - r := by exact_mod_cast hL
  have hUr : (c : ℝ) + r < 1 - 2 * (n : ℝ) := by exact_mod_cast hU
  have hcKr : (r : ℝ) < c + K := by exact_mod_cast hcK
  have h2Xr : 2 * (X : ℝ) ≤ K + 1 := by exact_mod_cast h2X
  have hac : |a - c| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmain := gG_ge_of_near (n := n) hXr hrr hLr hUr hac
  obtain ⟨d, hd, hdk⟩ := exists_dist_poles hrr hLr hUr
  have hc0 : 0 < (c : ℝ) + K := by linarith
  -- `gG(c)`
  have hG := abs_gG_sub_le (a := (c : ℝ)) K hXr hc0 h2Xr
  -- `gD(c)`
  have hsD : Summable fun k : ℕ => (-(X : ℝ)) ^ k / (k ! * ((c : ℝ) + k) ^ 2) := by
    have := summable_of_dist (X := (X : ℝ)) (pow_pos hd 2) (g := fun k => ((c : ℝ) + k) ^ 2)
      fun k => by
        rw [abs_pow]; exact pow_le_pow_left₀ hd.le (by linarith [hdk k]) 2
    exact this
  have hD := abs_tsum_sub_sum_le_exp hsD hXr (w := 1 / ((c : ℝ) + K) ^ 2) (by positivity) h2Xr
    fun k hk => by
      have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hXr, abs_mul, Nat.abs_cast, abs_pow,
        abs_of_pos (by linarith), div_mul_eq_div_div, div_eq_mul_one_div ((X : ℝ) ^ k / k !)]
      gcongr
  -- `B`
  have hpos : ∀ k : ℕ, 0 < (|(c : ℝ) + k| - r) * ((c : ℝ) + k) ^ 2 := by
    intro k
    have h1 := hdk k
    have hck : (c : ℝ) + k ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1; linarith
    have : 0 < |(c : ℝ) + k| - r := by linarith
    positivity
  have hsB : Summable fun k : ℕ => (X : ℝ) ^ k / (k ! * ((|(c : ℝ) + k| - r) * ((c : ℝ) + k) ^ 2)) := by
    have := summable_of_dist (X := -(X : ℝ)) (mul_pos hd (pow_pos hd 2))
      (g := fun k => (|(c : ℝ) + k| - r) * ((c : ℝ) + k) ^ 2) fun k => by
        rw [abs_of_pos (hpos k)]
        have h1 : d ≤ |(c : ℝ) + k| - r := by linarith [hdk k]
        have h2 : d ^ 2 ≤ ((c : ℝ) + k) ^ 2 := by
          have := pow_le_pow_left₀ hd.le (show d ≤ |(c : ℝ) + k| by linarith [hdk k]) 2
          rwa [sq_abs] at this
        exact mul_le_mul h1 h2 (by positivity) (by linarith)
    simpa using this
  have hB := abs_tsum_sub_sum_le_exp hsB hXr (w := 1 / (((c : ℝ) + K - r) * ((c : ℝ) + K) ^ 2))
    (by have : 0 < (c : ℝ) + K - r := by linarith
        positivity) h2Xr
    fun k hk => by
      have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
      have hck : 0 < (c : ℝ) + k := by linarith
      have hpk := hpos k
      rw [abs_of_nonneg (div_nonneg (pow_nonneg hXr k) (mul_nonneg (Nat.cast_nonneg _) hpk.le)),
        abs_of_pos hck, div_mul_eq_div_div, div_eq_mul_one_div ((X : ℝ) ^ k / k !)]
      rw [abs_of_pos hck] at hpk
      have hK1 : 0 < (c : ℝ) + K - r := by linarith
      have hle : ((c : ℝ) + K - r) * ((c : ℝ) + K) ^ 2 ≤ ((c : ℝ) + k - r) * ((c : ℝ) + k) ^ 2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
          (by linarith)
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hle)
        (by positivity)
  -- the rational inequality
  have h' : (0 : ℝ) < (((serQ (-X) (fun k => c + k) K).1 : ℝ) - 2 * ((X : ℝ) ^ K / K !) / (c + K)) -
      r * (|((serQ (-X) (fun k => (c + k) ^ 2) K).1 : ℝ)| + 2 * ((X : ℝ) ^ K / K !) / (c + K) ^ 2) -
      r ^ 2 * (((serQ X (fun k => (|c + k| - r) * (c + k) ^ 2) K).1 : ℝ) +
        2 * ((X : ℝ) ^ K / K !) / ((c + K - r) * (c + K) ^ 2)) := by
    exact_mod_cast h
  rw [serQ_gG, (serQ_spec _ _ K).1, (serQ_spec _ _ K).1] at h'
  push_cast at h'
  rw [mul_one_div] at hG hD hB
  have hGl := (abs_le.mp hG).1
  have hDu : |gD (c : ℝ) X| ≤ |∑ k ∈ range K, (-(X : ℝ)) ^ k / (k ! * ((c : ℝ) + k) ^ 2)| +
      2 * ((X : ℝ) ^ K / K !) / ((c : ℝ) + K) ^ 2 := by
    have := abs_sub_abs_le_abs_sub (gD (c : ℝ) X)
      (∑ k ∈ range K, (-(X : ℝ)) ^ k / (k ! * ((c : ℝ) + k) ^ 2))
    rw [gD] at this ⊢
    linarith
  have hBu := (abs_le.mp hB).2
  have h3 : r * |gD (c : ℝ) X| ≤ r * (|∑ k ∈ range K, (-(X : ℝ)) ^ k / (k ! * ((c : ℝ) + k) ^ 2)| +
      2 * ((X : ℝ) ^ K / K !) / ((c : ℝ) + K) ^ 2) := mul_le_mul_of_nonneg_left hDu hrr
  have h4 : (r : ℝ) ^ 2 * ∑' k : ℕ, (X : ℝ) ^ k / (k ! * ((|(c : ℝ) + k| - r) * ((c : ℝ) + k) ^ 2)) ≤
      r ^ 2 * (∑ k ∈ range K, (X : ℝ) ^ k / (k ! * ((|(c : ℝ) + k| - r) * ((c : ℝ) + k) ^ 2)) +
        2 * ((X : ℝ) ^ K / K !) / (((c : ℝ) + K - r) * ((c : ℝ) + K) ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  linarith

/-! ### `n = 1` -/

theorem doubleZero_1 :
    (((-164424527761914755070622093 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroA 1 ∧ doubleZeroA 1 < (((-164424523761914755070622093 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) ∧
      (((15404496322882743647475999 / 50000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroX 1 ∧ doubleZeroX 1 < (((15404496372882744647475999 / 50000000000000000000000000 : ℚ) : ℚ) : ℝ) := by
  have hL := gG_pos_of_q (a := (-164424527761914755070622093 / 100000000000000000000000000 : ℚ)) (X := (15404496322882743647475999 / 50000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hc := gG_neg_of_q (a := (-164424525761914755070622093 / 100000000000000000000000000 : ℚ)) (X := (15404496322882743647475999 / 50000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hU := gG_pos_of_q (a := (-164424523761914755070622093 / 100000000000000000000000000 : ℚ)) (X := (15404496322882743647475999 / 50000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hnear := gG_pos_near_of_q (n := 1) (c := (-164424525761914755070622093 / 100000000000000000000000000 : ℚ)) (r := (1 / 50000000 : ℚ)) (X := (15404496372882744647475999 / 50000000000000000000000000 : ℚ)) 45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  have e1 : (((-164424527761914755070622093 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-164424525761914755070622093 / 100000000000000000000000000 : ℚ) - (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  have e2 : (((-164424523761914755070622093 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-164424525761914755070622093 / 100000000000000000000000000 : ℚ) + (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  refine doubleZero_cert (n := 1) (by norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) hL hc hU
    (by push_cast; norm_num) fun a ha => hnear a ?_ ?_
  · rw [← e1]; exact ha.1
  · rw [← e2]; exact ha.2

/-! ### `n = 2` -/

theorem doubleZero_2 :
    (((-363886617888298945428874331 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroA 2 ∧ doubleZeroA 2 < (((-363886613888298945428874331 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) ∧
      (((38998532368808340100914723 / 50000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroX 2 ∧ doubleZeroX 2 < (((38998532418808341100914723 / 50000000000000000000000000 : ℚ) : ℚ) : ℝ) := by
  have hL := gG_pos_of_q (a := (-363886617888298945428874331 / 100000000000000000000000000 : ℚ)) (X := (38998532368808340100914723 / 50000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hc := gG_neg_of_q (a := (-363886615888298945428874331 / 100000000000000000000000000 : ℚ)) (X := (38998532368808340100914723 / 50000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hU := gG_pos_of_q (a := (-363886613888298945428874331 / 100000000000000000000000000 : ℚ)) (X := (38998532368808340100914723 / 50000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hnear := gG_pos_near_of_q (n := 2) (c := (-363886615888298945428874331 / 100000000000000000000000000 : ℚ)) (r := (1 / 50000000 : ℚ)) (X := (38998532418808341100914723 / 50000000000000000000000000 : ℚ)) 45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  have e1 : (((-363886617888298945428874331 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-363886615888298945428874331 / 100000000000000000000000000 : ℚ) - (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  have e2 : (((-363886613888298945428874331 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-363886615888298945428874331 / 100000000000000000000000000 : ℚ) + (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  refine doubleZero_cert (n := 2) (by norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) hL hc hU
    (by push_cast; norm_num) fun a ha => hnear a ?_ ?_
  · rw [← e1]; exact ha.1
  · rw [← e2]; exact ha.2

/-! ### `n = 3` -/

theorem doubleZero_3 :
    (((-563573173568652525683023603 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroA 3 ∧ doubleZeroA 3 < (((-563573169568652525683023603 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) ∧
      (((128634431493786705967595717 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroX 3 ∧ doubleZeroX 3 < (((128634431593786707967595717 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) := by
  have hL := gG_pos_of_q (a := (-563573173568652525683023603 / 100000000000000000000000000 : ℚ)) (X := (128634431493786705967595717 / 100000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hc := gG_neg_of_q (a := (-563573171568652525683023603 / 100000000000000000000000000 : ℚ)) (X := (128634431493786705967595717 / 100000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hU := gG_pos_of_q (a := (-563573169568652525683023603 / 100000000000000000000000000 : ℚ)) (X := (128634431493786705967595717 / 100000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hnear := gG_pos_near_of_q (n := 3) (c := (-563573171568652525683023603 / 100000000000000000000000000 : ℚ)) (r := (1 / 50000000 : ℚ)) (X := (128634431593786707967595717 / 100000000000000000000000000 : ℚ)) 45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  have e1 : (((-563573173568652525683023603 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-563573171568652525683023603 / 100000000000000000000000000 : ℚ) - (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  have e2 : (((-563573169568652525683023603 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-563573171568652525683023603 / 100000000000000000000000000 : ℚ) + (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  refine doubleZero_cert (n := 3) (by norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) hL hc hU
    (by push_cast; norm_num) fun a ha => hnear a ?_ ?_
  · rw [← e1]; exact ha.1
  · rw [← e2]; exact ha.2

/-! ### `n = 4` -/

theorem doubleZero_4 :
    (((-763371600356024250077534693 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroA 4 ∧ doubleZeroA 4 < (((-763371596356024250077534693 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) ∧
      (((7230140347773372566007527 / 4000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroX 4 ∧ doubleZeroX 4 < (((7230140351773372646007527 / 4000000000000000000000000 : ℚ) : ℚ) : ℝ) := by
  have hL := gG_pos_of_q (a := (-763371600356024250077534693 / 100000000000000000000000000 : ℚ)) (X := (7230140347773372566007527 / 4000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hc := gG_neg_of_q (a := (-763371598356024250077534693 / 100000000000000000000000000 : ℚ)) (X := (7230140347773372566007527 / 4000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hU := gG_pos_of_q (a := (-763371596356024250077534693 / 100000000000000000000000000 : ℚ)) (X := (7230140347773372566007527 / 4000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hnear := gG_pos_near_of_q (n := 4) (c := (-763371598356024250077534693 / 100000000000000000000000000 : ℚ)) (r := (1 / 50000000 : ℚ)) (X := (7230140351773372646007527 / 4000000000000000000000000 : ℚ)) 45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  have e1 : (((-763371600356024250077534693 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-763371598356024250077534693 / 100000000000000000000000000 : ℚ) - (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  have e2 : (((-763371596356024250077534693 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-763371598356024250077534693 / 100000000000000000000000000 : ℚ) + (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  refine doubleZero_cert (n := 4) (by norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) hL hc hU
    (by push_cast; norm_num) fun a ha => hnear a ?_ ?_
  · rw [← e1]; exact ha.1
  · rw [← e2]; exact ha.2

/-! ### `n = 5` -/

theorem doubleZero_5 :
    (((-240807608554803614473806559 / 25000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroA 5 ∧ doubleZeroA 5 < (((-240807607554803614473806559 / 25000000000000000000000000 : ℚ) : ℚ) : ℝ) ∧
      (((14605772079292822120395223 / 6250000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroX 5 ∧ doubleZeroX 5 < (((14605772085542822245395223 / 6250000000000000000000000 : ℚ) : ℚ) : ℝ) := by
  have hL := gG_pos_of_q (a := (-240807608554803614473806559 / 25000000000000000000000000 : ℚ)) (X := (14605772079292822120395223 / 6250000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hc := gG_neg_of_q (a := (-240807608054803614473806559 / 25000000000000000000000000 : ℚ)) (X := (14605772079292822120395223 / 6250000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hU := gG_pos_of_q (a := (-240807607554803614473806559 / 25000000000000000000000000 : ℚ)) (X := (14605772079292822120395223 / 6250000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hnear := gG_pos_near_of_q (n := 5) (c := (-240807608054803614473806559 / 25000000000000000000000000 : ℚ)) (r := (1 / 50000000 : ℚ)) (X := (14605772085542822245395223 / 6250000000000000000000000 : ℚ)) 45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  have e1 : (((-240807608554803614473806559 / 25000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-240807608054803614473806559 / 25000000000000000000000000 : ℚ) - (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  have e2 : (((-240807607554803614473806559 / 25000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-240807608054803614473806559 / 25000000000000000000000000 : ℚ) + (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  refine doubleZero_cert (n := 5) (by norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) hL hc hU
    (by push_cast; norm_num) fun a ha => hnear a ?_ ?_
  · rw [← e1]; exact ha.1
  · rw [← e2]; exact ha.2

/-! ### `n = 6` -/

theorem doubleZero_6 :
    (((-1163125511828467532606247323 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroA 6 ∧ doubleZeroA 6 < (((-1163125507828467532606247323 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) ∧
      (((71787463320555070751139713 / 25000000000000000000000000 : ℚ) : ℚ) : ℝ) < doubleZeroX 6 ∧ doubleZeroX 6 < (((71787463345555071251139713 / 25000000000000000000000000 : ℚ) : ℚ) : ℝ) := by
  have hL := gG_pos_of_q (a := (-1163125511828467532606247323 / 100000000000000000000000000 : ℚ)) (X := (71787463320555070751139713 / 25000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hc := gG_neg_of_q (a := (-1163125509828467532606247323 / 100000000000000000000000000 : ℚ)) (X := (71787463320555070751139713 / 25000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hU := gG_pos_of_q (a := (-1163125507828467532606247323 / 100000000000000000000000000 : ℚ)) (X := (71787463320555070751139713 / 25000000000000000000000000 : ℚ)) 45 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  have hnear := gG_pos_near_of_q (n := 6) (c := (-1163125509828467532606247323 / 100000000000000000000000000 : ℚ)) (r := (1 / 50000000 : ℚ)) (X := (71787463345555071251139713 / 25000000000000000000000000 : ℚ)) 45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  have e1 : (((-1163125511828467532606247323 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-1163125509828467532606247323 / 100000000000000000000000000 : ℚ) - (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  have e2 : (((-1163125507828467532606247323 / 100000000000000000000000000 : ℚ) : ℚ) : ℝ) = (((-1163125509828467532606247323 / 100000000000000000000000000 : ℚ) + (1 / 50000000 : ℚ) : ℚ) : ℝ) := by norm_num
  refine doubleZero_cert (n := 6) (by norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) hL hc hU
    (by push_cast; norm_num) fun a ha => hnear a ?_ ?_
  · rw [← e1]; exact ha.1
  · rw [← e2]; exact ha.2

/-- **DLMF Table 8.13.1**: the double zeros `(a_n^*, x_n^*)` of `γ*(a, x)`, `n = 1, …, 6`, to 5D. -/
theorem dlmf_table_8_13_1 :
    |doubleZeroA 1 - (-1.64425 : ℝ)| < 5e-6 ∧ |doubleZeroX 1 - 0.30809| < 5e-6 ∧
    |doubleZeroA 2 - (-3.63887 : ℝ)| < 5e-6 ∧ |doubleZeroX 2 - 0.77997| < 5e-6 ∧
    |doubleZeroA 3 - (-5.63573 : ℝ)| < 5e-6 ∧ |doubleZeroX 3 - 1.28634| < 5e-6 ∧
    |doubleZeroA 4 - (-7.63372 : ℝ)| < 5e-6 ∧ |doubleZeroX 4 - 1.80754| < 5e-6 ∧
    |doubleZeroA 5 - (-9.63230 : ℝ)| < 5e-6 ∧ |doubleZeroX 5 - 2.33692| < 5e-6 ∧
    |doubleZeroA 6 - (-11.63126 : ℝ)| < 5e-6 ∧ |doubleZeroX 6 - 2.87150| < 5e-6 := by
  obtain ⟨a1l, a1u, x1l, x1u⟩ := doubleZero_1
  obtain ⟨a2l, a2u, x2l, x2u⟩ := doubleZero_2
  obtain ⟨a3l, a3u, x3l, x3u⟩ := doubleZero_3
  obtain ⟨a4l, a4u, x4l, x4u⟩ := doubleZero_4
  obtain ⟨a5l, a5u, x5l, x5u⟩ := doubleZero_5
  obtain ⟨a6l, a6u, x6l, x6u⟩ := doubleZero_6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num at a1l a1u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at x1l x1u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at a2l a2u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at x2l x2u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at a3l a3u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at x3l x3u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at a4l a4u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at x4l x4u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at a5l a5u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at x5l x5u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at a6l a6u ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at x6l x6u ⊢ <;> linarith

end Azurite.DLMF
