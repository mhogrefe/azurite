/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedBits
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The variance and kurtosis of the striped distribution

Closed forms for the moments `M_p(n) = stripedMoment β n p` of `stripedBits n m`
(`β = stripedCorr m = 1 − 2/m`), which give its variance `M_2/4`, fourth central moment `M_4/16`
and excess kurtosis `M_4/M_2² − 3` (`Azurite.Probability.StripedBits`).

The recursion `M_p(n + 1) = ∑_j C(p, j) 2^j e_j M_j(n)` is triangular with eigenvalues
`1, 2β, 4, 8β, 16`, which collide at `β = 1/2` (`m = 4`) and `β = 1/8` (`m = 16/7`). Written with
the geometric sums `G_r = geomSum r n = 1 + r + ⋯ + r^(n−1)` and the cross sum
`H = stripedCross β n = ∑_{i<n} 4^i (8β)^(n−1−i)`, the moments have one form for every `β`:

* `M_1 = G_{2β}` (`moment_one`);
* `M_2 = ((2 + β) G_4 − 2β G_{2β})/(2 − β)` (`moment_two`);
* `M_3 = ((2 + β) G_{2β} − 2(4 + 3β) G_{8β} + 4(2 + β) H)/(2 − β)` (`moment_three`);
* `M_4 = (6 + β)(8 + 7β) G_16/((8 − β)(2 − β)) − 2(2 + β) G_4/(2 − β)
    − 4β(4 + 3β) G_{2β}/((8 − β)(2 − β)) + 4β(13 + 8β) G_{8β}/(3(2 − β)) − 32β(2 + β) H/(3(2 − β))`
  (`moment_four`).

Away from the collisions these are combinations of `1, (2β)^n, 4^n, (8β)^n, 16^n`
(`moment_two_of_ne`, `moment_four_of_ne`); at `β = 1/2`,
`M_2 = (5 · 4^n − 6n − 5)/9` (`moment_two_half`) and
`M_4 = 299 · 16^n/675 − 20n 4^n/9 + 38 · 4^n/27 − 44n/45 − 1249/675` (`moment_four_half`); at
`β = 1/8`, `M_4 = (497 · 16^n − 2550 · 4^n + 2520n + 1653 + 400/4^n)/2025` (`moment_four_eighth`).

For the distribution (`n ≥ 1`, `m > 1`):

* the variance is `((2 + β)(4^n − 1) − 6β G_{2β})/(12(2 − β))` (`variance_eq`); for `m = 4` it is
  `(5 · 4^n − 6n − 5)/36` (`variance_four`), and for `m ≠ 4` it has the closed form
  `variance_eq_of_ne_four`;
* `Var(X)/4^n → (2 + β)/(12(2 − β))` (`tendsto_variance`);
* the excess kurtosis tends to `3(2 − β)(6 + β)(8 + 7β)/(5(8 − β)(2 + β)²) − 3`
  (`tendsto_excessKurtosis`): `−6/5` for `m = 2` (uniform) and `−2` as `m → ∞` (two points).
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Azurite.Probability

/-- The geometric sum `1 + r + ⋯ + r^(n−1)`. -/
noncomputable def geomSum (r : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, r ^ i

/-- The cross sum `∑_{i<n} 4^i (8β)^(n−1−i)`. -/
noncomputable def stripedCross (β : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, 4 ^ i * (8 * β) ^ (n - 1 - i)

namespace StripedBits

variable {β m r : ℝ} {n : ℕ}

/-! ### Geometric sums -/

theorem geomSum_zero (r : ℝ) : geomSum r 0 = 0 := by simp [geomSum]

theorem geomSum_succ (r : ℝ) (n : ℕ) : geomSum r (n + 1) = 1 + r * geomSum r n := by
  rw [geomSum, geom_sum_succ, geomSum]; ring

theorem pow_eq_geomSum (r : ℝ) (n : ℕ) : r ^ n = 1 + (r - 1) * geomSum r n := by
  have := mul_geom_sum r n
  rw [geomSum]; linarith

theorem geomSum_of_ne (hr : r ≠ 1) (n : ℕ) : geomSum r n = (r ^ n - 1) / (r - 1) :=
  geom_sum_eq hr n

theorem geomSum_one (n : ℕ) : geomSum 1 n = n := by simp [geomSum]

theorem geomSum_four (n : ℕ) : geomSum 4 n = (4 ^ n - 1) / 3 := by
  rw [geomSum_of_ne (by norm_num)]; norm_num

theorem geomSum_sixteen (n : ℕ) : geomSum 16 n = (16 ^ n - 1) / 15 := by
  rw [geomSum_of_ne (by norm_num)]; norm_num

theorem cross_zero (β : ℝ) : stripedCross β 0 = 0 := by simp [stripedCross]

theorem cross_succ (β : ℝ) (n : ℕ) :
    stripedCross β (n + 1) = 8 * β * stripedCross β n + 4 ^ n := by
  unfold stripedCross
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega, pow_succ]; ring
  · rw [show n + 1 - 1 - n = 0 by omega]; simp

theorem cross_of_ne (hβ : β ≠ 1 / 2) (n : ℕ) :
    stripedCross β n = (4 ^ n - (8 * β) ^ n) / (4 - 8 * β) := by
  have h : 4 - 8 * β ≠ 0 := by
    intro h; apply hβ; linarith
  induction n with
  | zero => simp [cross_zero]
  | succ n ih => rw [cross_succ, ih, pow_succ, pow_succ]; field_simp; ring

theorem cross_half (n : ℕ) : stripedCross (1 / 2) n = n * 4 ^ n / 4 := by
  induction n with
  | zero => simp [cross_zero]
  | succ n ih => rw [cross_succ, ih, pow_succ]; push_cast; ring

theorem cross_eighth (n : ℕ) : stripedCross (1 / 8) n = (4 ^ n - 1) / 3 := by
  induction n with
  | zero => simp [cross_zero]
  | succ n ih => rw [cross_succ, ih, pow_succ]; ring

/-! ### The moment recursion for `p ≤ 4` -/

theorem moment_zero (β : ℝ) (n : ℕ) : stripedMoment β n 0 = 1 := by
  induction n with
  | zero => simp [stripedMoment]
  | succ n ih => rw [stripedMoment]; simp [ih]

theorem moment_succ_one (β : ℝ) (n : ℕ) :
    stripedMoment β (n + 1) 1 = 1 + 2 * β * stripedMoment β n 1 := by
  rw [stripedMoment]
  norm_num [sum_range_succ, moment_zero, Nat.even_iff]

theorem moment_succ_two (β : ℝ) (n : ℕ) :
    stripedMoment β (n + 1) 2
      = 1 + 4 * β * stripedMoment β n 1 + 4 * stripedMoment β n 2 := by
  rw [stripedMoment]
  norm_num [sum_range_succ, moment_zero, Nat.even_iff, Nat.choose]

theorem moment_succ_three (β : ℝ) (n : ℕ) :
    stripedMoment β (n + 1) 3
      = 1 + 6 * β * stripedMoment β n 1 + 12 * stripedMoment β n 2
        + 8 * β * stripedMoment β n 3 := by
  rw [stripedMoment]
  norm_num [sum_range_succ, moment_zero, Nat.even_iff, Nat.choose]

theorem moment_succ_four (β : ℝ) (n : ℕ) :
    stripedMoment β (n + 1) 4
      = 1 + 8 * β * stripedMoment β n 1 + 24 * stripedMoment β n 2
        + 32 * β * stripedMoment β n 3 + 16 * stripedMoment β n 4 := by
  rw [stripedMoment]
  norm_num [sum_range_succ, moment_zero, Nat.even_iff, Nat.choose]

/-! ### Closed forms -/

/-- `M_1 = G_{2β}`. -/
theorem moment_one (β : ℝ) (n : ℕ) : stripedMoment β n 1 = geomSum (2 * β) n := by
  induction n with
  | zero => simp [stripedMoment, geomSum_zero]
  | succ n ih => rw [moment_succ_one, ih, geomSum_succ]

/-- `M_2 = ((2 + β) G_4 − 2β G_{2β})/(2 − β)`. -/
theorem moment_two (hβ : β ≠ 2) (n : ℕ) :
    stripedMoment β n 2 = ((2 + β) * geomSum 4 n - 2 * β * geomSum (2 * β) n) / (2 - β) := by
  have h2 : 2 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  induction n with
  | zero => simp [stripedMoment, geomSum_zero]
  | succ n ih =>
    rw [moment_succ_two, ih, moment_one, geomSum_succ, geomSum_succ]
    field_simp
    ring

/-- `M_3 = ((2 + β) G_{2β} − 2(4 + 3β) G_{8β} + 4(2 + β) H)/(2 − β)`. -/
theorem moment_three (hβ : β ≠ 2) (n : ℕ) :
    stripedMoment β n 3
      = ((2 + β) * geomSum (2 * β) n - 2 * (4 + 3 * β) * geomSum (8 * β) n
          + 4 * (2 + β) * stripedCross β n) / (2 - β) := by
  have h2 : 2 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  induction n with
  | zero => simp [stripedMoment, geomSum_zero, cross_zero]
  | succ n ih =>
    rw [moment_succ_three, ih, moment_one, moment_two hβ, geomSum_succ, geomSum_succ, cross_succ,
      pow_eq_geomSum 4 n]
    field_simp
    ring

/-- The cross sum is tied to two geometric sums: `(4 − 8β) H = 3 G_4 − (8β − 1) G_{8β}`. -/
theorem cross_rel (β : ℝ) (n : ℕ) :
    (4 - 8 * β) * stripedCross β n = 3 * geomSum 4 n - (8 * β - 1) * geomSum (8 * β) n := by
  induction n with
  | zero => simp [geomSum_zero, cross_zero]
  | succ n ih =>
    rw [cross_succ, geomSum_succ, geomSum_succ, pow_eq_geomSum 4 n]
    linear_combination 8 * β * ih

/-- `M_4` with the denominators cleared. -/
theorem moment_four_mul (hβ : β ≠ 2) (n : ℕ) :
    3 * (8 - β) * (2 - β) * stripedMoment β n 4
      = 3 * (6 + β) * (8 + 7 * β) * geomSum 16 n - 6 * (2 + β) * (8 - β) * geomSum 4 n
        - 12 * β * (4 + 3 * β) * geomSum (2 * β) n
        + 4 * β * (13 + 8 * β) * (8 - β) * geomSum (8 * β) n
        - 32 * β * (2 + β) * (8 - β) * stripedCross β n := by
  have h2 : 2 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  induction n with
  | zero => simp [stripedMoment, geomSum_zero, cross_zero]
  | succ n ih =>
    have e2 : (2 - β) * stripedMoment β n 2
        = (2 + β) * geomSum 4 n - 2 * β * geomSum (2 * β) n := by
      rw [moment_two hβ]; field_simp
    have e3 : (2 - β) * stripedMoment β n 3
        = (2 + β) * geomSum (2 * β) n - 2 * (4 + 3 * β) * geomSum (8 * β) n
          + 4 * (2 + β) * stripedCross β n := by
      rw [moment_three hβ]; field_simp
    have rel := cross_rel β n
    rw [moment_succ_four, moment_one, geomSum_succ, geomSum_succ, geomSum_succ, geomSum_succ,
      cross_succ, pow_eq_geomSum 4 n]
    linear_combination 72 * (8 - β) * e2 + 96 * β * (8 - β) * e3 + 16 * ih
      - 32 * β * (8 - β) * (2 + β) * rel

/-- `M_4`, for every `β`. -/
theorem moment_four (hβ : β ≠ 2) (hβ' : β ≠ 8) (n : ℕ) :
    stripedMoment β n 4
      = (6 + β) * (8 + 7 * β) * geomSum 16 n / ((8 - β) * (2 - β))
        - 2 * (2 + β) * geomSum 4 n / (2 - β)
        - 4 * β * (4 + 3 * β) * geomSum (2 * β) n / ((8 - β) * (2 - β))
        + 4 * β * (13 + 8 * β) * geomSum (8 * β) n / (3 * (2 - β))
        - 32 * β * (2 + β) * stripedCross β n / (3 * (2 - β)) := by
  have h2 : 2 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have h8 : 8 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ')
  have key := moment_four_mul hβ n
  generalize geomSum 16 n = a at *
  generalize geomSum 4 n = b at *
  generalize geomSum (2 * β) n = c at *
  generalize geomSum (8 * β) n = d at *
  generalize stripedCross β n = e at *
  generalize stripedMoment β n 4 = M at *
  field_simp
  linear_combination key

/-- `M_2` away from `β = 1/2`. -/
theorem moment_two_of_ne (hβ : β ≠ 2) (hβ' : β ≠ 1 / 2) (n : ℕ) :
    stripedMoment β n 2
      = (2 + β) * 4 ^ n / (3 * (2 - β)) - (1 + 2 * β) / (3 * (1 - 2 * β))
        + 2 * β * (2 * β) ^ n / ((1 - 2 * β) * (2 - β)) := by
  have h2 : 2 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have h1 : 1 - 2 * β ≠ 0 := by intro h; apply hβ'; linarith
  have h1' : 2 * β - 1 ≠ 0 := by intro h; apply hβ'; linarith
  rw [moment_two hβ, geomSum_four, geomSum_of_ne (by intro h; apply hβ'; linarith)]
  field_simp
  ring

/-- `M_2` at `β = 1/2` (`m = 4`). -/
theorem moment_two_half (n : ℕ) : stripedMoment (1 / 2) n 2 = (5 * 4 ^ n - 6 * n - 5) / 9 := by
  rw [moment_two (by norm_num), geomSum_four, show (2 : ℝ) * (1 / 2) = 1 by norm_num, geomSum_one]
  ring

/-- `M_4` away from `β = 1/2` and `β = 1/8`. -/
theorem moment_four_of_ne (hβ : β ≠ 2) (hβ' : β ≠ 8) (h2 : β ≠ 1 / 2) (h8 : β ≠ 1 / 8) (n : ℕ) :
    stripedMoment β n 4
      = (6 + β) * (8 + 7 * β) * 16 ^ n / (15 * (8 - β) * (2 - β))
        - 2 * (2 + β) * (1 + 2 * β) * 4 ^ n / (3 * (2 - β) * (1 - 2 * β))
        + (1 + 6 * β) * (7 + 8 * β) / (15 * (1 - 2 * β) * (1 - 8 * β))
        + 4 * β * (4 + 3 * β) * (2 * β) ^ n / ((8 - β) * (2 - β) * (1 - 2 * β))
        - 4 * β * (3 + 4 * β) * (8 * β) ^ n / ((2 - β) * (1 - 2 * β) * (1 - 8 * β)) := by
  have e2 : 2 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have e8 : 8 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ')
  have e1 : 1 - β * 2 ≠ 0 := by intro h; apply h2; linarith
  have e3 : 1 - β * 8 ≠ 0 := by intro h; apply h8; linarith
  rw [moment_four hβ hβ', geomSum_sixteen, geomSum_four,
    geomSum_of_ne (by intro h; apply h2; linarith),
    geomSum_of_ne (by intro h; apply h8; linarith), cross_of_ne h2]
  generalize (2 * β) ^ n = A
  generalize (8 * β) ^ n = C
  generalize (4 : ℝ) ^ n = B
  generalize (16 : ℝ) ^ n = E
  rw [show 2 * β - 1 = -(1 - 2 * β) by ring, show 8 * β - 1 = -(1 - 8 * β) by ring,
    show 4 - 8 * β = 4 * (1 - 2 * β) by ring]
  field_simp
  ring

/-- `M_4` at `β = 1/2` (`m = 4`). -/
theorem moment_four_half (n : ℕ) :
    stripedMoment (1 / 2) n 4
      = 299 * 16 ^ n / 675 - 20 * n * 4 ^ n / 9 + 38 * 4 ^ n / 27 - 44 * n / 45 - 1249 / 675 := by
  rw [moment_four (by norm_num) (by norm_num), geomSum_sixteen, geomSum_four,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (8 : ℝ) * (1 / 2) = 4 by norm_num, geomSum_one,
    geomSum_four, cross_half]
  ring

/-- `M_4` at `β = 1/8` (`m = 16/7`). -/
theorem moment_four_eighth (n : ℕ) :
    stripedMoment (1 / 8) n 4
      = (497 * 16 ^ n - 2550 * 4 ^ n + 2520 * n + 1653 + 400 / 4 ^ n) / 2025 := by
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [moment_four (by norm_num) (by norm_num), geomSum_sixteen, geomSum_four,
    show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num, show (8 : ℝ) * (1 / 8) = 1 by norm_num,
    geomSum_one, geomSum_of_ne (by norm_num), cross_eighth, one_div_pow]
  field_simp
  ring

/-! ### The statistics -/

theorem neg_one_lt_corr (hm : 1 < m) : -1 < stripedCorr m := by
  have : 2 / m < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  unfold stripedCorr; linarith

theorem corr_lt_one (hm : 1 < m) : stripedCorr m < 1 := by
  have : 0 < 2 / m := by have : 0 < m := by linarith
                         positivity
  unfold stripedCorr; linarith

theorem corr_four : stripedCorr 4 = 1 / 2 := by unfold stripedCorr; norm_num

/-- **The variance** is `((2 + β)(4^n − 1) − 6β G_{2β})/(12(2 − β))`, `β = 1 − 2/m`. -/
theorem variance_eq (hm : 1 < m) (hn : 1 ≤ n) :
    variance intVal (stripedBits n m)
      = ((2 + stripedCorr m) * (4 ^ n - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) n) / (12 * (2 - stripedCorr m)) := by
  have h1 := corr_lt_one hm
  have h2 : 2 - stripedCorr m ≠ 0 := by linarith
  rw [variance_eq_moment hm hn, moment_two (by linarith), geomSum_four]
  field_simp
  ring

/-- **The variance for `m = 4`** is `(5 · 4^n − 6n − 5)/36`. -/
theorem variance_four (hn : 1 ≤ n) :
    variance intVal (stripedBits n 4) = (5 * 4 ^ n - 6 * n - 5) / 36 := by
  rw [variance_eq_moment (by norm_num) hn, corr_four, moment_two_half]
  ring

/-- **The variance for `m ≠ 4`**, in closed form:
`(2 + β) 4^n/(12(2 − β)) − (1 + 2β)/(12(1 − 2β)) + β (2β)^n/(2(1 − 2β)(2 − β))`. -/
theorem variance_eq_of_ne_four (hm : 1 < m) (hm4 : m ≠ 4) (hn : 1 ≤ n) :
    variance intVal (stripedBits n m)
      = (2 + stripedCorr m) * 4 ^ n / (12 * (2 - stripedCorr m))
        - (1 + 2 * stripedCorr m) / (12 * (1 - 2 * stripedCorr m))
        + stripedCorr m * (2 * stripedCorr m) ^ n
          / (2 * (1 - 2 * stripedCorr m) * (2 - stripedCorr m)) := by
  have h1 := corr_lt_one hm
  have hne : stripedCorr m ≠ 1 / 2 := by
    intro h
    unfold stripedCorr at h
    have hm0 : m ≠ 0 := by linarith
    field_simp at h
    apply hm4; linarith
  rw [variance_eq_moment hm hn, moment_two_of_ne (by linarith) hne]
  generalize stripedCorr m = β at *
  have e2 : 2 - β ≠ 0 := by linarith
  have e1 : 1 - β * 2 ≠ 0 := by intro h; apply hne; linarith
  generalize (2 * β) ^ n = A
  generalize (4 : ℝ) ^ n = B
  field_simp
  ring

/-- **The fourth central moment for `m = 4`**. -/
theorem centralMoment_four_four (hn : 1 ≤ n) :
    centralMoment intVal 4 (stripedBits n 4)
      = (299 * 16 ^ n / 675 - 20 * n * 4 ^ n / 9 + 38 * 4 ^ n / 27 - 44 * n / 45 - 1249 / 675)
        / 16 := by
  rw [centralMoment_four_eq_moment (by norm_num) hn, corr_four, moment_four_half]

/-- **The standard deviation**. -/
theorem stdDev_eq (hm : 1 < m) (hn : 1 ≤ n) :
    stdDev intVal (stripedBits n m)
      = Real.sqrt (((2 + stripedCorr m) * (4 ^ n - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) n) / (12 * (2 - stripedCorr m))) := by
  rw [stdDev, variance_eq hm hn]

/-! ### Limits -/

theorem abs_geomSum_le {R : ℝ} (hr : |r| ≤ R) (hR : 2 ≤ R) (n : ℕ) :
    |geomSum r n| ≤ R ^ n - 1 := by
  induction n with
  | zero => simp [geomSum_zero]
  | succ n ih =>
    have h : |r * geomSum r n| ≤ R * (R ^ n - 1) := by
      rw [abs_mul]; exact mul_le_mul hr ih (abs_nonneg _) (by linarith)
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have hp : 1 ≤ R ^ n := one_le_pow₀ (by linarith)
    rw [geomSum_succ, pow_succ, abs_le]
    constructor <;> nlinarith

theorem abs_cross_le (hβ : |β| ≤ 1) (n : ℕ) : |stripedCross β n| ≤ 8 ^ n - 4 ^ n := by
  induction n with
  | zero => simp [cross_zero]
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ 8 ^ n - 4 ^ n := (abs_nonneg _).trans ih
    have h : |8 * β * stripedCross β n| ≤ 8 * (8 ^ n - 4 ^ n) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), mul_assoc]
      have : |β| * |stripedCross β n| ≤ 1 * (8 ^ n - 4 ^ n) :=
        mul_le_mul hβ ih (abs_nonneg _) (by norm_num)
      linarith
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have hp : (0 : ℝ) < 4 ^ n := by positivity
    rw [cross_succ, pow_succ, pow_succ, abs_le]
    constructor <;> linarith

/-- A sequence bounded by `R^n` is negligible against `S^n` for `S > R`. -/
theorem tendsto_div_pow {f : ℕ → ℝ} {R S : ℝ} (hR : 0 ≤ R) (hS : R < S)
    (hf : ∀ n, |f n| ≤ R ^ n) : Tendsto (fun n => f n / S ^ n) atTop (𝓝 0) := by
  have hS0 : 0 < S := lt_of_le_of_lt hR hS
  refine squeeze_zero_norm (a := fun n => (R / S) ^ n) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hS0).mpr hS))
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hS0, div_pow]
  exact div_le_div_of_nonneg_right (hf n) (by positivity)

/-- `M_2(n)/4^n → (2 + β)/(3(2 − β))`. -/
theorem tendsto_moment_two (hβ : |β| ≤ 1) :
    Tendsto (fun n => stripedMoment β n 2 / 4 ^ n) atTop (𝓝 ((2 + β) / (3 * (2 - β)))) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hβ
  have h2 : 2 - β ≠ 0 := by linarith
  have h1 : Tendsto (fun n => geomSum (2 * β) n / 4 ^ n) atTop (𝓝 0) :=
    tendsto_div_pow (R := 2) (by norm_num) (by norm_num) fun n =>
      (abs_geomSum_le (r := 2 * β) (R := 2)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) le_rfl n).trans
        (by linarith)
  have h4 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have key := (((h4.const_sub 1).const_mul ((2 + β) / 3)).sub (h1.const_mul (2 * β))).div_const
    (2 - β)
  have e : (fun n => stripedMoment β n 2 / 4 ^ n)
      = fun n => ((2 + β) / 3 * (1 - (1 / 4 : ℝ) ^ n) - 2 * β * (geomSum (2 * β) n / 4 ^ n))
        / (2 - β) := by
    funext n
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [moment_two (by linarith), geomSum_four, one_div_pow]
    field_simp
  rw [e]
  convert key using 2
  field_simp
  ring

/-- `M_4(n)/16^n → (6 + β)(8 + 7β)/(15(8 − β)(2 − β))`. -/
theorem tendsto_moment_four (hβ : |β| ≤ 1) :
    Tendsto (fun n => stripedMoment β n 4 / 16 ^ n) atTop
      (𝓝 ((6 + β) * (8 + 7 * β) / (15 * (8 - β) * (2 - β)))) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hβ
  have h2 : 2 - β ≠ 0 := by linarith
  have h8 : 8 - β ≠ 0 := by linarith
  have g1 : Tendsto (fun n => geomSum (2 * β) n / 16 ^ n) atTop (𝓝 0) :=
    tendsto_div_pow (R := 2) (by norm_num) (by norm_num) fun n =>
      (abs_geomSum_le (r := 2 * β) (R := 2)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) le_rfl n).trans
        (by linarith)
  have g3 : Tendsto (fun n => geomSum (8 * β) n / 16 ^ n) atTop (𝓝 0) :=
    tendsto_div_pow (R := 8) (by norm_num) (by norm_num) fun n =>
      (abs_geomSum_le (r := 8 * β) (R := 8)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith) (by norm_num) n).trans
        (by linarith)
  have g2 : Tendsto (fun n => geomSum 4 n / 16 ^ n) atTop (𝓝 0) :=
    tendsto_div_pow (R := 4) (by norm_num) (by norm_num) fun n =>
      (abs_geomSum_le (r := 4) (R := 4) (by norm_num) (by norm_num) n).trans (by linarith)
  have gH : Tendsto (fun n => stripedCross β n / 16 ^ n) atTop (𝓝 0) :=
    tendsto_div_pow (R := 8) (by norm_num) (by norm_num) fun n =>
      (abs_cross_le hβ n).trans (by have : (0 : ℝ) < 4 ^ n := by positivity
                                    linarith)
  have g4 : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have key := ((((((g4.const_sub 1).const_mul
    ((6 + β) * (8 + 7 * β) / (15 * (8 - β) * (2 - β)))).sub
    (g2.const_mul (2 * (2 + β) / (2 - β)))).sub
    (g1.const_mul (4 * β * (4 + 3 * β) / ((8 - β) * (2 - β))))).add
    (g3.const_mul (4 * β * (13 + 8 * β) / (3 * (2 - β))))).sub
    (gH.const_mul (32 * β * (2 + β) / (3 * (2 - β)))))
  have e : (fun n => stripedMoment β n 4 / 16 ^ n)
      = fun n => (6 + β) * (8 + 7 * β) / (15 * (8 - β) * (2 - β)) * (1 - (1 / 16 : ℝ) ^ n)
        - 2 * (2 + β) / (2 - β) * (geomSum 4 n / 16 ^ n)
        - 4 * β * (4 + 3 * β) / ((8 - β) * (2 - β)) * (geomSum (2 * β) n / 16 ^ n)
        + 4 * β * (13 + 8 * β) / (3 * (2 - β)) * (geomSum (8 * β) n / 16 ^ n)
        - 32 * β * (2 + β) / (3 * (2 - β)) * (stripedCross β n / 16 ^ n) := by
    funext n
    have h16 : (16 : ℝ) ^ n ≠ 0 := by positivity
    rw [moment_four (by linarith) (by linarith), geomSum_sixteen, one_div_pow]
    field_simp
  rw [e]
  convert key using 2
  ring

/-- **The variance grows like `4^n`**: `Var(X)/4^n → (2 + β)/(12(2 − β))`. -/
theorem tendsto_variance (hm : 1 < m) :
    Tendsto (fun n => variance intVal (stripedBits n m) / 4 ^ n) atTop
      (𝓝 ((2 + stripedCorr m) / (12 * (2 - stripedCorr m)))) := by
  have hβ : |stripedCorr m| ≤ 1 := abs_le.mpr ⟨(neg_one_lt_corr hm).le, (corr_lt_one hm).le⟩
  have key := (tendsto_moment_two hβ).div_const 4
  refine (key.congr' ?_).mono_right (le_of_eq ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [variance_eq_moment hm hn]; ring
  · congr 1
    have := corr_lt_one hm
    have h2 : 2 - stripedCorr m ≠ 0 := by linarith
    field_simp
    ring

/-- **The limiting excess kurtosis** is `3(2 − β)(6 + β)(8 + 7β)/(5(8 − β)(2 + β)²) − 3`. -/
theorem tendsto_excessKurtosis (hm : 1 < m) :
    Tendsto (fun n => excessKurtosis intVal (stripedBits n m)) atTop
      (𝓝 (3 * (2 - stripedCorr m) * (6 + stripedCorr m) * (8 + 7 * stripedCorr m)
        / (5 * (8 - stripedCorr m) * (2 + stripedCorr m) ^ 2) - 3)) := by
  have hl := neg_one_lt_corr hm
  have hu := corr_lt_one hm
  set β := stripedCorr m with hβdef
  have hβ : |β| ≤ 1 := abs_le.mpr ⟨hl.le, hu.le⟩
  have h2 : 2 - β ≠ 0 := by linarith
  have h8 : 8 - β ≠ 0 := by linarith
  have hp : 2 + β ≠ 0 := by linarith
  have key := ((tendsto_moment_four hβ).div ((tendsto_moment_two hβ).pow 2)
    (pow_ne_zero 2 (div_ne_zero hp (mul_ne_zero (by norm_num) h2)))).sub_const 3
  refine (key.congr' ?_).mono_right (le_of_eq ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [excessKurtosis_eq_moment hm hn, show (16 : ℝ) ^ n = (4 ^ n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, div_pow, div_div_div_cancel_right₀
        (pow_ne_zero 2 h4)]
  · congr 1
    field_simp
    ring

end StripedBits

end Azurite.Probability
