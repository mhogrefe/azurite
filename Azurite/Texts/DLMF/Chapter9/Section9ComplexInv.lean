/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9ComplexAsym

@[expose] public section

/-!
# Asymptotic inversion over `ℂ`

The complex counterparts of `inv_asymp6`, `twothirds_asymp6`: if `t = G₆(v) + O(|v|^{−11})` then
`v = t p(t^{−2}) + O(|t|^{−11})`, and `v^{2/3} = t^{2/3} P(t^{−2}) + O(|t|^{2/3−12})`, for polynomials
`p`, `P` satisfying the identities of `Section9Asym6PolyC`. `G₆` is expanding outside a disc
(`|G₆(x) − G₆(y)| ≥ |x − y|/2`), and fractional powers are compared through cubes near `1`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-- `|1/x^n − 1/y^n| ≤ n|x − y|/m^{n+1}` for `|x|, |y| ≥ m > 0`. -/
theorem norm_inv_pow_sub_le {x y : ℂ} {m : ℝ} (hm : 0 < m) (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) (n : ℕ) :
    ‖1 / x ^ n - 1 / y ^ n‖ ≤ n * ‖x - y‖ / m ^ (n + 1) := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hm.trans_le hx)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hm.trans_le hy)
  have hxi : ‖1 / x‖ ≤ 1 / m := by
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hm hx
  have hyi : ‖1 / y‖ ≤ 1 / m := by
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hm hy
  have e : 1 / x ^ n - 1 / y ^ n =
      (∑ i ∈ Finset.range n, (1 / x) ^ i * (1 / y) ^ (n - 1 - i)) * (1 / x - 1 / y) := by
    rw [geom_sum₂_mul, one_div_pow, one_div_pow]
  have hd : ‖1 / x - 1 / y‖ ≤ ‖x - y‖ / m ^ 2 := by
    rw [show 1 / x - 1 / y = (y - x) / (x * y) by field_simp, norm_div, norm_mul, norm_sub_rev]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : m ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have hs : ‖∑ i ∈ Finset.range n, (1 / x) ^ i * (1 / y) ^ (n - 1 - i)‖ ≤ n * (1 / m) ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range n, ‖(1 / x) ^ i * (1 / y) ^ (n - 1 - i)‖ ≤
        ∑ i ∈ Finset.range n, (1 / m) ^ (n - 1) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul, norm_pow, norm_pow]
          have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
          calc ‖1 / x‖ ^ i * ‖1 / y‖ ^ (n - 1 - i) ≤ (1 / m) ^ i * (1 / m) ^ (n - 1 - i) := by
                gcongr
            _ = (1 / m) ^ (n - 1) := by rw [← pow_add]; congr 1; omega
      _ = n * (1 / m) ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [e, norm_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  calc ‖∑ i ∈ Finset.range n, (1 / x) ^ i * (1 / y) ^ (n - 1 - i)‖ * ‖1 / x - 1 / y‖ ≤
      n * (1 / m) ^ (n - 1) * (‖x - y‖ / m ^ 2) := by gcongr
    _ = n * ‖x - y‖ / m ^ (n + 1) := by
        rw [one_div_pow]
        have : m ^ (n + 1) = m ^ (n - 1) * m ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [this]; field_simp

theorem norm_add5_le (a b c d e : ℂ) : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_add_le (a + b + c + d) e
  have h2 := norm_add_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith

/-- The threshold `W₀ = 1 + 2(|a₁| + 3|a₃| + 5|a₅| + 7|a₇| + 9|a₉|)`. -/
noncomputable def phaseW (a₁ a₃ a₅ a₇ a₉ : ℂ) : ℝ :=
  1 + 2 * (‖a₁‖ + 3 * ‖a₃‖ + 5 * ‖a₅‖ + 7 * ‖a₇‖ + 9 * ‖a₉‖)

theorem one_le_phaseW (a₁ a₃ a₅ a₇ a₉ : ℂ) : 1 ≤ phaseW a₁ a₃ a₅ a₇ a₉ := by
  unfold phaseW; have := norm_nonneg a₁; have := norm_nonneg a₃; have := norm_nonneg a₅
  have := norm_nonneg a₇; have := norm_nonneg a₉; linarith

/-- **`G₆` is expanding** outside the disc of radius `W₀`: `|G₆(x) − G₆(y)| ≥ |x − y|/2`. -/
theorem norm_phaseG6C_sub_ge (a₁ a₃ a₅ a₇ a₉ : ℂ) {x y : ℂ} (hx : phaseW a₁ a₃ a₅ a₇ a₉ ≤ ‖x‖)
    (hy : phaseW a₁ a₃ a₅ a₇ a₉ ≤ ‖y‖) :
    ‖x - y‖ / 2 ≤ ‖phaseG6C a₁ a₃ a₅ a₇ a₉ x - phaseG6C a₁ a₃ a₅ a₇ a₉ y‖ := by
  set m := phaseW a₁ a₃ a₅ a₇ a₉ with hmdef
  have hm1 := one_le_phaseW a₁ a₃ a₅ a₇ a₉
  have hm : 0 < m := by linarith
  have e : phaseG6C a₁ a₃ a₅ a₇ a₉ x - phaseG6C a₁ a₃ a₅ a₇ a₉ y = (x - y) +
      (a₁ * (1 / x ^ 1 - 1 / y ^ 1) + a₃ * (1 / x ^ 3 - 1 / y ^ 3) + a₅ * (1 / x ^ 5 - 1 / y ^ 5) +
        a₇ * (1 / x ^ 7 - 1 / y ^ 7) + a₉ * (1 / x ^ 9 - 1 / y ^ 9)) := by
    unfold phaseG6C; ring
  have hb : ∀ (a : ℂ) (n : ℕ), 1 ≤ n → ‖a * (1 / x ^ n - 1 / y ^ n)‖ ≤ n * ‖a‖ * ‖x - y‖ / m ^ 2 :=
    fun a n hn => by
      rw [norm_mul]
      calc ‖a‖ * ‖1 / x ^ n - 1 / y ^ n‖ ≤ ‖a‖ * (n * ‖x - y‖ / m ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (norm_inv_pow_sub_le hm hx hy n) (norm_nonneg _)
        _ ≤ ‖a‖ * (n * ‖x - y‖ / m ^ 2) := by
            gcongr
            omega
        _ = n * ‖a‖ * ‖x - y‖ / m ^ 2 := by ring
  have hsum : ‖a₁ * (1 / x ^ 1 - 1 / y ^ 1) + a₃ * (1 / x ^ 3 - 1 / y ^ 3) +
      a₅ * (1 / x ^ 5 - 1 / y ^ 5) + a₇ * (1 / x ^ 7 - 1 / y ^ 7) + a₉ * (1 / x ^ 9 - 1 / y ^ 9)‖ ≤
      (‖a₁‖ + 3 * ‖a₃‖ + 5 * ‖a₅‖ + 7 * ‖a₇‖ + 9 * ‖a₉‖) * ‖x - y‖ / m ^ 2 := by
    have h1 := hb a₁ 1 le_rfl
    have h3 := hb a₃ 3 (by norm_num)
    have h5 := hb a₅ 5 (by norm_num)
    have h7 := hb a₇ 7 (by norm_num)
    have h9 := hb a₉ 9 (by norm_num)
    push_cast at h1 h3 h5 h7 h9
    refine (norm_add5_le _ _ _ _ _).trans ?_
    have := add_le_add (add_le_add (add_le_add (add_le_add h1 h3) h5) h7) h9
    refine this.trans_eq ?_
    ring
  have hS : (‖a₁‖ + 3 * ‖a₃‖ + 5 * ‖a₅‖ + 7 * ‖a₇‖ + 9 * ‖a₉‖) * ‖x - y‖ / m ^ 2 ≤ ‖x - y‖ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmm : m ≤ m ^ 2 := by nlinarith
    have : 2 * (‖a₁‖ + 3 * ‖a₃‖ + 5 * ‖a₅‖ + 7 * ‖a₇‖ + 9 * ‖a₉‖) ≤ m := by rw [hmdef, phaseW]; linarith
    nlinarith [norm_nonneg (x - y)]
  rw [e]
  have := norm_sub_norm_le (x - y) (-(a₁ * (1 / x ^ 1 - 1 / y ^ 1) + a₃ * (1 / x ^ 3 - 1 / y ^ 3) +
      a₅ * (1 / x ^ 5 - 1 / y ^ 5) + a₇ * (1 / x ^ 7 - 1 / y ^ 7) + a₉ * (1 / x ^ 9 - 1 / y ^ 9)))
  rw [sub_neg_eq_add, norm_neg] at this
  linarith

theorem phaseG6C_mul_eq (a₁ a₃ a₅ a₇ a₉ : ℂ) {t P : ℂ} (ht : t ≠ 0) (hP : P ≠ 0) :
    phaseG6C a₁ a₃ a₅ a₇ a₉ (t * P) - t = t * (P ^ 10 + a₁ * (1 / t ^ 2) * P ^ 8 +
      a₃ * (1 / t ^ 2) ^ 2 * P ^ 6 + a₅ * (1 / t ^ 2) ^ 3 * P ^ 4 + a₇ * (1 / t ^ 2) ^ 4 * P ^ 2 +
        a₉ * (1 / t ^ 2) ^ 5 - P ^ 9) / P ^ 9 := by
  unfold phaseG6C
  field_simp

theorem norm_phaseG6C_sub_le (a₁ a₃ a₅ a₇ a₉ : ℂ) {v : ℂ} (hv : 1 ≤ ‖v‖) :
    ‖phaseG6C a₁ a₃ a₅ a₇ a₉ v - v‖ ≤ phaseW a₁ a₃ a₅ a₇ a₉ := by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
  have hb : ∀ (a : ℂ) (n : ℕ), ‖a / v ^ n‖ ≤ ‖a‖ := fun a n => by
    rw [norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hv)
  have e : phaseG6C a₁ a₃ a₅ a₇ a₉ v - v = a₁ / v ^ 1 + a₃ / v ^ 3 + a₅ / v ^ 5 + a₇ / v ^ 7 +
      a₉ / v ^ 9 := by unfold phaseG6C; ring
  rw [e, phaseW]
  have := hb a₁ 1; have := hb a₃ 3; have := hb a₅ 5; have := hb a₇ 7; have := hb a₉ 9
  have := norm_nonneg a₃; have := norm_nonneg a₅; have := norm_nonneg a₇; have := norm_nonneg a₉
  have := norm_nonneg a₁
  calc _ ≤ ‖a₁ / v ^ 1‖ + ‖a₃ / v ^ 3‖ + ‖a₅ / v ^ 5‖ + ‖a₇ / v ^ 7‖ + ‖a₉ / v ^ 9‖ :=
        norm_add5_le _ _ _ _ _
    _ ≤ _ := by linarith

/-- Near `0`, a continuous `p` with `p 0 = 1` stays within `1/2` of `1`, and `R` is bounded. -/
theorem exists_small_ball {p R : ℂ → ℂ} (hp : Continuous p) (hp0 : p 0 = 1) (hR : Continuous R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ CR : ℝ, 0 ≤ CR ∧ ∀ s : ℂ, ‖s‖ ≤ δ → ‖p s - 1‖ ≤ ε ∧ ‖R s‖ ≤ CR := by
  obtain ⟨δ, hδ, hpδ⟩ := Metric.continuous_iff.1 hp 0 ε hε
  obtain ⟨CR, hCR⟩ := (isCompact_closedBall (0 : ℂ) (δ / 2)).exists_bound_of_continuousOn
    hR.continuousOn
  refine ⟨δ / 2, by positivity, max CR 0, le_max_right _ _, fun s hs => ⟨?_, ?_⟩⟩
  · have := hpδ s (by rw [dist_zero_right]; linarith)
    rw [dist_eq_norm, hp0] at this; exact this.le
  · exact (hCR s (by rw [mem_closedBall, dist_zero_right]; exact hs)).trans (le_max_left _ _)

theorem norm_inv_sq_le {t : ℂ} {r : ℝ} (hr : 0 < r) (ht : r ≤ ‖t‖) : ‖1 / t ^ 2‖ ≤ 1 / r ^ 2 := by
  rw [norm_div, norm_one, norm_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le ht 2)

/-- **Complex asymptotic inversion with six terms**. -/
theorem inv_asympC {a₁ a₃ a₅ a₇ a₉ : ℂ} {K : ℝ} {p R : ℂ → ℂ} (hp : Continuous p) (hp0 : p 0 = 1)
    (hR : Continuous R)
    (hid : ∀ s, p s ^ 10 + a₁ * s * p s ^ 8 + a₃ * s ^ 2 * p s ^ 6 + a₅ * s ^ 3 * p s ^ 4 +
      a₇ * s ^ 4 * p s ^ 2 + a₉ * s ^ 5 - p s ^ 9 = s ^ 6 * R s) :
    ∃ C R₀ : ℝ, ∀ t v : ℂ, R₀ ≤ ‖t‖ → 1 ≤ ‖v‖ →
      ‖t - phaseG6C a₁ a₃ a₅ a₇ a₉ v‖ ≤ K / ‖v‖ ^ 11 → ‖v - t * p (1 / t ^ 2)‖ ≤ C / ‖t‖ ^ 11 := by
  set W := phaseW a₁ a₃ a₅ a₇ a₉ with hWdef
  have hW1 : 1 ≤ W := one_le_phaseW a₁ a₃ a₅ a₇ a₉
  have hK0 := abs_nonneg K
  obtain ⟨δ, hδ, CR, hCR0, hball⟩ := exists_small_ball hp hp0 hR (by norm_num : (0 : ℝ) < 1 / 2)
  set R₀ := max (4 * (W + |K| + 1)) (1 / Real.sqrt δ + 1)
  refine ⟨2 * (|K| * 2 ^ 11 + 512 * CR), R₀, fun t v ht hv he => ?_⟩
  have ht1 : 4 * (W + |K| + 1) ≤ ‖t‖ := (le_max_left _ _).trans ht
  have ht2 : 1 / Real.sqrt δ + 1 ≤ ‖t‖ := (le_max_right _ _).trans ht
  have htp : 0 < ‖t‖ := by linarith
  have ht0 : t ≠ 0 := norm_pos_iff.1 htp
  -- `|1/t²| ≤ δ`
  have hsδ : ‖1 / t ^ 2‖ ≤ δ := by
    have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
    have : 1 / Real.sqrt δ ≤ ‖t‖ := by linarith
    refine (norm_inv_sq_le (by positivity) this).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hδ.le]; field_simp
  obtain ⟨hP1, hRb⟩ := hball _ hsδ
  set P := p (1 / t ^ 2)
  have hPl : 1 / 2 ≤ ‖P‖ := by
    have := norm_sub_norm_le (1 : ℂ) P
    rw [norm_one, norm_sub_rev] at this; linarith
  have hP0 : P ≠ 0 := norm_pos_iff.1 (by linarith)
  -- `|v| ≥ |t|/2`
  have hKv : K / ‖v‖ ^ 11 ≤ |K| := by
    calc K / ‖v‖ ^ 11 ≤ |K| / ‖v‖ ^ 11 :=
          div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| := div_le_self (abs_nonneg _) (one_le_pow₀ hv)
  have hGv := norm_phaseG6C_sub_le a₁ a₃ a₅ a₇ a₉ hv
  have hvt : ‖t‖ / 2 ≤ ‖v‖ := by
    have h1 : ‖t‖ ≤ ‖t - phaseG6C a₁ a₃ a₅ a₇ a₉ v‖ + ‖phaseG6C a₁ a₃ a₅ a₇ a₉ v - v‖ + ‖v‖ := by
      have e : t = (t - phaseG6C a₁ a₃ a₅ a₇ a₉ v) + (phaseG6C a₁ a₃ a₅ a₇ a₉ v - v) + v := by ring
      calc ‖t‖ = ‖(t - phaseG6C a₁ a₃ a₅ a₇ a₉ v) + (phaseG6C a₁ a₃ a₅ a₇ a₉ v - v) + v‖ := by
            rw [← e]
        _ ≤ _ := norm_add₃_le
    linarith
  have hvW : W ≤ ‖v‖ := by linarith
  have htP : W ≤ ‖t * P‖ := by rw [norm_mul]; nlinarith
  -- `|G(tP) − t| ≤ 512 C_R/|t|^{11}`
  have hGt : ‖phaseG6C a₁ a₃ a₅ a₇ a₉ (t * P) - t‖ ≤ 512 * CR / ‖t‖ ^ 11 := by
    rw [phaseG6C_mul_eq a₁ a₃ a₅ a₇ a₉ ht0 hP0]
    have h := hid (1 / t ^ 2)
    simp only [mul_assoc] at h ⊢
    have e2 : P ^ 10 + a₁ * (1 / t ^ 2 * P ^ 8) + a₃ * ((1 / t ^ 2) ^ 2 * P ^ 6) +
        a₅ * ((1 / t ^ 2) ^ 3 * P ^ 4) + a₇ * ((1 / t ^ 2) ^ 4 * P ^ 2) + a₉ * (1 / t ^ 2) ^ 5 - P ^ 9 =
        (1 / t ^ 2) ^ 6 * R (1 / t ^ 2) := h
    rw [e2]
    simp only [norm_div, norm_mul, norm_pow, norm_one]
    have hP9 : (1 / 2 : ℝ) ^ 9 ≤ ‖P‖ ^ 9 := pow_le_pow_left₀ (by norm_num) hPl 9
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e3 : ‖t‖ * ((1 / ‖t‖ ^ 2) ^ 6 * ‖R (1 / t ^ 2)‖) * ‖t‖ ^ 11 = ‖R (1 / t ^ 2)‖ := by
      field_simp
    rw [e3]
    calc ‖R (1 / t ^ 2)‖ ≤ 512 * CR * (1 / 2) ^ 9 := by linarith
      _ ≤ 512 * CR * ‖P‖ ^ 9 := by gcongr
  -- combine
  have hev : K / ‖v‖ ^ 11 ≤ |K| * 2 ^ 11 / ‖t‖ ^ 11 := by
    calc K / ‖v‖ ^ 11 ≤ |K| / ‖v‖ ^ 11 :=
          div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| / (‖t‖ / 2) ^ 11 := by gcongr
      _ = |K| * 2 ^ 11 / ‖t‖ ^ 11 := by field_simp
  have hmain := norm_phaseG6C_sub_ge a₁ a₃ a₅ a₇ a₉ hvW htP
  have htri : ‖phaseG6C a₁ a₃ a₅ a₇ a₉ v - phaseG6C a₁ a₃ a₅ a₇ a₉ (t * P)‖ ≤
      ‖t - phaseG6C a₁ a₃ a₅ a₇ a₉ v‖ + ‖phaseG6C a₁ a₃ a₅ a₇ a₉ (t * P) - t‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (phaseG6C a₁ a₃ a₅ a₇ a₉ v) t
      (phaseG6C a₁ a₃ a₅ a₇ a₉ (t * P))
    rwa [norm_sub_rev (phaseG6C a₁ a₃ a₅ a₇ a₉ v) t,
      norm_sub_rev t (phaseG6C a₁ a₃ a₅ a₇ a₉ (t * P))] at this
  have : ‖v - t * P‖ ≤ 2 * (|K| * 2 ^ 11 / ‖t‖ ^ 11 + 512 * CR / ‖t‖ ^ 11) := by linarith
  refine this.trans_eq ?_
  ring

/-! ### The `2/3` power -/

/-- Near `1`, `|x − y| ≤ |x³ − y³|`. -/
theorem norm_sub_le_cube {x y : ℂ} (hx : ‖x - 1‖ ≤ 1 / 4) (hy : ‖y - 1‖ ≤ 1 / 4) :
    ‖x - y‖ ≤ ‖x ^ 3 - y ^ 3‖ := by
  set a := x - 1
  set b := y - 1
  have hxa : x = 1 + a := by rw [show a = x - 1 from rfl]; ring
  have hyb : y = 1 + b := by rw [show b = y - 1 from rfl]; ring
  have e : x ^ 3 - y ^ 3 = (x - y) * (3 + (3 * a + 3 * b + a ^ 2 + a * b + b ^ 2)) := by
    rw [hxa, hyb]; ring
  have hs : ‖3 * a + 3 * b + a ^ 2 + a * b + b ^ 2‖ ≤ 2 := by
    refine (norm_add5_le _ _ _ _ _).trans ?_
    simp only [norm_mul, norm_pow]
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h3]
    have := norm_nonneg a; have := norm_nonneg b
    nlinarith
  have hq : 1 ≤ ‖(3 : ℂ) + (3 * a + 3 * b + a ^ 2 + a * b + b ^ 2)‖ := by
    have := norm_sub_norm_le (3 : ℂ) (-(3 * a + 3 * b + a ^ 2 + a * b + b ^ 2))
    rw [sub_neg_eq_add, norm_neg, show ‖(3 : ℂ)‖ = 3 by norm_num] at this
    linarith
  rw [e, norm_mul]
  nlinarith [norm_nonneg (x - y)]

theorem cpow_two_thirds_cube (u : ℂ) : (u ^ (2 / 3 : ℂ)) ^ 3 = u ^ 2 := by
  rw [← cpow_nat_mul]; norm_num

/-- `u^{2/3}` stays within `1/4` of `1` near `1`. -/
theorem exists_cpow_near_one : ∃ δ > 0, ∀ u : ℂ, ‖u - 1‖ ≤ δ → ‖u ^ (2 / 3 : ℂ) - 1‖ ≤ 1 / 4 := by
  have hc : ContinuousAt (fun u : ℂ => u ^ (2 / 3 : ℂ)) 1 :=
    continuousAt_cpow_const (by simp [mem_slitPlane_iff])
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc (1 / 4) (by norm_num)
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  have := h (x := u) (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm, one_cpow] at this
  exact this.le

theorem mul_cpow_of_re_pos_C {t u : ℂ} (ht : 0 < t.re) (hu : 0 < u.re) (c : ℂ) :
    (t * u) ^ c = t ^ c * u ^ c := by
  have ht0 : t ≠ 0 := fun h => by rw [h, zero_re] at ht; exact lt_irrefl _ ht
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at hu; exact lt_irrefl _ hu
  have hat := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  have hau := abs_arg_lt_pi_div_two_iff.2 (Or.inl hu)
  rw [cpow_def_of_ne_zero (mul_ne_zero ht0 hu0), cpow_def_of_ne_zero ht0, cpow_def_of_ne_zero hu0,
    log_mul ht0 hu0 ⟨by linarith [abs_lt.1 hat, abs_lt.1 hau], by linarith [abs_lt.1 hat, abs_lt.1 hau]⟩,
    add_mul, Complex.exp_add]

/-- **The `2/3` power, complex form**. -/
theorem twothirds_asympC {p P R : ℂ → ℂ} (hp : Continuous p) (hp0 : p 0 = 1) (hP : Continuous P)
    (hP0 : P 0 = 1) (hR : Continuous R) (hid : ∀ s, P s ^ 3 - p s ^ 2 = s ^ 6 * R s) (C₀ : ℝ) :
    ∃ C R₀ : ℝ, ∀ t v : ℂ, R₀ ≤ ‖t‖ → 0 < t.re → ‖v - t * p (1 / t ^ 2)‖ ≤ C₀ / ‖t‖ ^ 11 →
      ‖v ^ (2 / 3 : ℂ) - t ^ (2 / 3 : ℂ) * P (1 / t ^ 2)‖ ≤ C * ‖t‖ ^ (2 / 3 : ℝ) / ‖t‖ ^ 12 := by
  obtain ⟨δ₁, hδ₁, hc1⟩ := exists_cpow_near_one
  set ε := min (δ₁ / 2) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, hδ, CR, hCR0, hball⟩ := exists_small_ball hp hp0 hR hε0
  obtain ⟨δ', hδ', CR', -, hballP⟩ := exists_small_ball hP hP0 hR (by norm_num : (0 : ℝ) < 1 / 4)
  have hC₀ := abs_nonneg C₀
  set R₀ := max (max (1 / Real.sqrt δ + 1) (1 / Real.sqrt δ' + 1)) (2 * (|C₀| / ε) + 2) with hR₀
  refine ⟨3 * |C₀| + CR, R₀, fun t v ht htre hv => ?_⟩
  have ht1 : 1 / Real.sqrt δ + 1 ≤ ‖t‖ := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht1' : 1 / Real.sqrt δ' + 1 ≤ ‖t‖ := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht2 : 2 * (|C₀| / ε) + 2 ≤ ‖t‖ := (le_max_right _ _).trans ht
  have htp : 1 ≤ ‖t‖ := by have := Real.sqrt_nonneg δ; have : 0 ≤ 1 / Real.sqrt δ := by positivity
                           linarith
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by linarith)
  have hsmall : ∀ d > 0, 1 / Real.sqrt d + 1 ≤ ‖t‖ → ‖1 / t ^ 2‖ ≤ d := fun d hd h => by
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
    refine (norm_inv_sq_le (by positivity) (by linarith : 1 / Real.sqrt d ≤ ‖t‖)).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hd.le]; field_simp
  obtain ⟨hp1, hRb⟩ := hball _ (hsmall δ hδ ht1)
  have hP1 := (hballP _ (hsmall δ' hδ' ht1')).1
  set s := 1 / t ^ 2
  set q := p s
  set u := v / t with hu
  have hvu : v = t * u := by rw [hu]; field_simp
  -- `|u − q| ≤ C₀/|t|^{12}`
  have huq : ‖u - q‖ ≤ |C₀| / ‖t‖ ^ 12 := by
    have : u - q = (v - t * q) / t := by rw [hu]; field_simp
    rw [this, norm_div]
    calc ‖v - t * q‖ / ‖t‖ ≤ C₀ / ‖t‖ ^ 11 / ‖t‖ := by gcongr
      _ ≤ |C₀| / ‖t‖ ^ 11 / ‖t‖ := by gcongr; exact le_abs_self _
      _ = |C₀| / ‖t‖ ^ 12 := by field_simp
  have huq' : ‖u - q‖ ≤ ε := by
    refine huq.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h12 : ‖t‖ ≤ ‖t‖ ^ 12 := le_self_pow₀ htp (by norm_num)
    have : |C₀| ≤ ε * ‖t‖ := by
      have := (div_le_iff₀ hε0).1 (show |C₀| / ε ≤ ‖t‖ by linarith); linarith
    nlinarith
  have hε1 : ε ≤ δ₁ / 2 := min_le_left _ _
  have hε2 : ε ≤ 1 / 4 := min_le_right _ _
  have hu1 : ‖u - 1‖ ≤ δ₁ := by
    have := norm_sub_le_norm_sub_add_norm_sub u q 1; linarith
  have hq1 : ‖q - 1‖ ≤ δ₁ := by linarith
  have hu12 : ‖u - 1‖ ≤ 1 / 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub u q 1; linarith
  have hure : 0 < u.re := by
    have := abs_re_le_norm (u - 1)
    rw [sub_re, one_re] at this
    have := abs_le.1 (this.trans hu12)
    linarith
  -- the three pieces
  have hx := hc1 u hu1
  have hy := hc1 q hq1
  have hz : ‖P s - 1‖ ≤ 1 / 4 := hP1
  have h1 : ‖u ^ (2 / 3 : ℂ) - q ^ (2 / 3 : ℂ)‖ ≤ 3 * ‖u - q‖ := by
    refine (norm_sub_le_cube hx hy).trans ?_
    rw [cpow_two_thirds_cube, cpow_two_thirds_cube, sq_sub_sq, norm_mul]
    have : ‖u + q‖ ≤ 3 := by
      have : u + q = (u - 1) + (q - 1) + 2 := by ring
      rw [this]
      refine (norm_add₃_le).trans ?_
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    gcongr
  have h2 : ‖q ^ (2 / 3 : ℂ) - P s‖ ≤ ‖s‖ ^ 6 * CR := by
    refine (norm_sub_le_cube hy hz).trans ?_
    rw [cpow_two_thirds_cube, show q ^ 2 - P s ^ 3 = -(s ^ 6 * R s) by rw [← hid]; ring, norm_neg,
      norm_mul, norm_pow]
    gcongr
  have hs6 : ‖s‖ ^ 6 = 1 / ‖t‖ ^ 12 := by
    rw [norm_div, norm_one, norm_pow, div_pow, one_pow, ← pow_mul]
  rw [hvu, mul_cpow_of_re_pos_C htre hure, ← mul_sub, norm_mul,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have hfin : ‖u ^ ((2 / 3 : ℝ) : ℂ) - P s‖ ≤ (3 * |C₀| + CR) / ‖t‖ ^ 12 := by
    have e : u ^ ((2 / 3 : ℝ) : ℂ) - P s = (u ^ (2 / 3 : ℂ) - q ^ (2 / 3 : ℂ)) +
        (q ^ (2 / 3 : ℂ) - P s) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [hs6] at h2
    have : 3 * ‖u - q‖ ≤ 3 * (|C₀| / ‖t‖ ^ 12) := by linarith
    calc _ ≤ 3 * (|C₀| / ‖t‖ ^ 12) + 1 / ‖t‖ ^ 12 * CR := by linarith
      _ = (3 * |C₀| + CR) / ‖t‖ ^ 12 := by ring
  calc ‖t‖ ^ (2 / 3 : ℝ) * ‖u ^ ((2 / 3 : ℝ) : ℂ) - P s‖ ≤
      ‖t‖ ^ (2 / 3 : ℝ) * ((3 * |C₀| + CR) / ‖t‖ ^ 12) := by gcongr
    _ = (3 * |C₀| + CR) * ‖t‖ ^ (2 / 3 : ℝ) / ‖t‖ ^ 12 := by ring

end Azurite.DLMF

