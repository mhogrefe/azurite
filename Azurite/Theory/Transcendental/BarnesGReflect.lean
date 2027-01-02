/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.BarnesG
public import Azurite.Theory.Transcendental.GammaTaylor

@[expose] public section

/-!
# The Barnes `G`-function: combined expansion, reflection, and the value near `0`

* `log_barnesGR_shift`: the logarithm of `G(x)` from the shifted argument `y = x + N − 1 > 0`, with Stirling's series put in, so that only `ln y` and `ln 2π` occur.
* `barnesGR_reflect`: for `0 < u < 1` and `m = 0, 1, 2, …`,
  `|G(u − m)| = G(2 + m − u) G(u) / G(2 − u) · (sin(πu)/π)^m`, and `G(u − m)` has the sign `(−1)^{m(m+1)/2}` (`barnesGR_sign`).
* `barnesGR_near_zero`: `x < G(x) < x + x²` for `0 < |x| ≤ 2^(−20)`, as for `1/Γ(x)`: `G(x) = x + cx² + O(x³)`, `c = (ln 2π − 1)/2 + γ = 0.996…`.
-/

open Complex Filter Topology Set Finset Azurite.CGamma
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The combined expansion -/

/-- `ln |G(x)|` from `y = x + N − 1`, with `μ` the function of Stirling's series. -/
theorem log_barnesGR_shift {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) {N : ℕ} {y : ℝ} (hy : y = x + N - 1) (hy0 : 0 < y) :
    Real.log |barnesGR x| = (y ^ 2 / 2 - 1 / 12 - N * (y + 1 / 2)) * Real.log y + (x - 1) * (Real.log (2 * π) / 2 + stirlingMu y) +
      (y * N - 3 / 4 * y ^ 2) + (glaisherR y).re + Real.log (∏ j ∈ range N, |x + j| ^ (j + 1)) := by
  have hY : x + N = y + 1 := by rw [hy]; ring
  have hG := barnesGR_eq_shift hx N
  rw [hY] at hG
  have hGY : 0 < barnesGR (y + 1) := barnesGR_pos (by linarith)
  have hΓ : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hP : |∏ j ∈ range N, (x + j) ^ (j + 1)| = ∏ j ∈ range N, |x + j| ^ (j + 1) := by
    rw [abs_prod]; exact prod_congr rfl fun j _ => abs_pow _ _
  have hP0 : 0 < ∏ j ∈ range N, |x + j| ^ (j + 1) := prod_pos fun j _ => pow_pos (abs_pos.mpr fun h => hx j (by linarith)) _
  rw [hG, abs_div, abs_mul, hP, abs_of_pos hGY, abs_of_pos (pow_pos hΓ N), Real.log_div (by positivity) (by positivity), Real.log_mul hGY.ne' hP0.ne', Real.log_pow,
    log_barnesGR_add_one hy0, Real.Gamma_add_one hy0.ne', Real.log_mul hy0.ne' (Real.Gamma_pos_of_pos hy0).ne', stirlingMu]
  have hN : (N : ℝ) = y + 1 - x := by linarith
  rw [hN]; ring

/-! ### Reflection -/

theorem ne_neg_of_mem_Ioo {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (m : ℕ) : ∀ k : ℕ, u - m ≠ -k := fun k h => by
  have h2 : ((m : ℤ) - k : ℤ) < (1 : ℤ) := by
    have : (((m : ℤ) - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h3 : (0 : ℤ) < (m : ℤ) - k := by
    have : ((0 : ℤ) : ℝ) < (((m : ℤ) - k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- `|Γ(u − m)|Γ(1 + m − u) = π/sin(πu)`. -/
theorem abs_Gamma_mul {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (m : ℕ) : |Real.Gamma (u - m)| * Real.Gamma (1 + m - u) = π / Real.sin (π * u) := by
  have hs : 0 < Real.sin (π * u) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h := Real.Gamma_mul_Gamma_one_sub (u - m)
  have hpos : 0 < Real.Gamma (1 + m - u) := Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  rw [show 1 - (u - m) = 1 + m - u by ring, show π * (u - m) = π * u - m * π by ring, Real.sin_sub_nat_mul_pi] at h
  have h2 := congrArg abs h
  rw [abs_mul, abs_of_pos hpos, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hs, abs_of_pos Real.pi_pos] at h2
  exact h2

/-- **The reflection formula.** -/
theorem barnesGR_reflect {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (m : ℕ) :
    |barnesGR (u - m)| = barnesGR (2 + m - u) * barnesGR u / barnesGR (2 - u) * (Real.sin (π * u) / π) ^ m := by
  have hs : 0 < Real.sin (π * u) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hG2 : 0 < barnesGR (2 - u) := barnesGR_pos (by linarith)
  have hGu : 0 < barnesGR u := barnesGR_pos h0
  induction m with
  | zero => simp only [Nat.cast_zero, sub_zero, add_zero, pow_zero, mul_one]; rw [abs_of_pos hGu]; field_simp
  | succ m ih =>
    have e1 := barnesGR_add_one (x := u - (m + 1 : ℕ)) (ne_neg_of_mem_Ioo h0 h1 (m + 1))
    have hm0 := Nat.cast_nonneg (α := ℝ) m
    have e2 := barnesGR_add_one (x := 2 + m - u) fun k h => by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have e3 := abs_Gamma_mul h0 h1 (m + 1)
    rw [show u - ((m + 1 : ℕ) : ℝ) + 1 = u - m by push_cast; ring] at e1
    rw [show 2 + (m : ℝ) - u + 1 = 2 + ((m + 1 : ℕ) : ℝ) - u by push_cast; ring] at e2
    rw [show 1 + ((m + 1 : ℕ) : ℝ) - u = 2 + m - u by push_cast; ring] at e3
    have hΓ : 0 < Real.Gamma (2 + m - u) := Real.Gamma_pos_of_pos (by linarith)
    have hΓ1 : 0 < |Real.Gamma (u - ((m + 1 : ℕ) : ℝ))| := by
      by_contra h
      have h4 : |Real.Gamma (u - ((m + 1 : ℕ) : ℝ))| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
      rw [h4, zero_mul] at e3
      exact (div_pos Real.pi_pos hs).ne e3
    rw [e1, abs_mul] at ih
    refine mul_left_cancel₀ hΓ1.ne' (ih.trans ?_)
    rw [e2, pow_succ]
    have e4 : |Real.Gamma (u - ((m + 1 : ℕ) : ℝ))| * Real.Gamma (2 + m - u) * (Real.sin (π * u) / π) = 1 := by
      rw [e3]; field_simp
    linear_combination (-(barnesGR (2 + m - u) * barnesGR u / barnesGR (2 - u) * (Real.sin (π * u) / π) ^ m)) * e4

/-- The sign `(−1)^{m(m+1)/2}`: negative for `m ≡ 1, 2 (mod 4)`. -/
def barnesNeg (m : ℕ) : Bool := m % 4 == 1 || m % 4 == 2

theorem barnesNeg_succ (m : ℕ) : barnesNeg (m + 1) = (barnesNeg m != (m % 2 == 0)) := by
  unfold barnesNeg
  have h : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : m % 2 = m % 4 % 2 := by omega
  rw [Nat.add_mod, h2]
  interval_cases m % 4 <;> rfl

/-- **The sign of `G`** at `x = u − m`, `0 < u < 1`, or `m = 0`, `0 < u`. -/
theorem barnesGR_sign {u : ℝ} (h0 : 0 < u) : ∀ m : ℕ, (m = 0 ∨ u < 1) → 0 < (if barnesNeg m then (-1 : ℝ) else 1) * barnesGR (u - m)
  | 0, _ => by simpa [barnesNeg] using barnesGR_pos h0
  | m + 1, h => by
    have h1 : u < 1 := h.resolve_left (by omega)
    have ih := barnesGR_sign h0 m (Or.inr h1)
    have e1 := barnesGR_add_one (x := u - (m + 1 : ℕ)) (ne_neg_of_mem_Ioo h0 h1 (m + 1))
    rw [show u - ((m + 1 : ℕ) : ℝ) + 1 = u - m by push_cast; ring] at e1
    rw [e1] at ih
    -- the sign of `Γ(u − m − 1)`
    have hs : 0 < Real.sin (π * u) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have h3 := Real.Gamma_mul_Gamma_one_sub (u - (m + 1 : ℕ))
    have hpos : 0 < Real.Gamma (1 - (u - ((m + 1 : ℕ) : ℝ))) := Real.Gamma_pos_of_pos (by push_cast; have := Nat.cast_nonneg (α := ℝ) m; linarith)
    rw [show π * (u - ((m + 1 : ℕ) : ℝ)) = π * u - ((m + 1 : ℕ) : ℝ) * π by ring, Real.sin_sub_nat_mul_pi] at h3
    set g := Real.Gamma (u - ((m + 1 : ℕ) : ℝ))
    have h4 : 0 < (-1) ^ (m + 1) * g := by
      have h5 : ((-1) ^ (m + 1) * g) * Real.Gamma (1 - (u - ((m + 1 : ℕ) : ℝ))) = π / Real.sin (π * u) := by
        rw [mul_assoc, h3]
        rcases neg_one_pow_eq_or ℝ (m + 1) with h | h <;> rw [h]
        · ring
        · rw [neg_one_mul, neg_one_mul, div_neg, neg_neg]
      exact pos_of_mul_pos_left (by rw [h5]; positivity) hpos.le
    rw [barnesNeg_succ]
    obtain ⟨G, hG⟩ : ∃ G, G = barnesGR (u - ((m + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
    rw [← hG] at ih ⊢
    rcases Nat.even_or_odd m with he | ho
    · have h6 : m % 2 = 0 := Nat.even_iff.mp he
      rw [(Even.add_one he).neg_one_pow] at h4
      have h7 : g < 0 := by linarith
      cases hb : barnesNeg m <;> simp only [hb, h6, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at ih ⊢ <;> simp <;> nlinarith
    · have h6 : m % 2 = 1 := Nat.odd_iff.mp ho
      rw [(Odd.add_one ho).neg_one_pow, one_mul] at h4
      cases hb : barnesNeg m <;> simp only [hb, h6, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at ih ⊢ <;> simp <;> nlinarith

/-! ### Near `0` -/

theorem log_two_pi_bounds : 1 < Real.log (2 * π) ∧ Real.log (2 * π) < 1.845 := by
  have hp := Real.pi_gt_three
  constructor
  · rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith [Real.exp_one_lt_d9]
  · rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.845 by norm_num) 5
    have h2 := Real.exp_one_gt_d9
    have h3 : Real.exp 1.845 = Real.exp 1 * Real.exp 0.845 := by rw [← Real.exp_add]; norm_num
    have h4 := Real.pi_lt_d4
    norm_num [sum_range_succ, Nat.factorial] at h1
    rw [h3]; nlinarith

/-- `c = (ln 2π − 1)/2 + γ` is between `0.9` and `0.9998`. -/
theorem barnes_c_bounds : 0.5 < (Real.log (2 * π) - 1) / 2 + Real.eulerMascheroniConstant ∧
    (Real.log (2 * π) - 1) / 2 + Real.eulerMascheroniConstant < 0.9998 := by
  obtain ⟨h1, h2⟩ := log_two_pi_bounds
  obtain ⟨h3, h4⟩ := dlmf_5_2_3_decimals
  constructor <;> linarith

/-- `|ln G(1 + x) − x (ln 2π − 1)/2| ≤ 4x²`. -/
theorem log_barnesGR_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) : ∃ L : ℝ, barnesGR (1 + x) = Real.exp L ∧ |L - x * ((Real.log (2 * π) - 1) / 2)| ≤ 4 * x ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  obtain ⟨L, hL, hG⟩ := barnesGR_add_one_eq_exp (y := x) (by linarith)
  refine ⟨L, by rw [add_comm]; exact hG, ?_⟩
  have hb : ∀ k : ℕ, ‖barnesLogTerm x k‖ ≤ 2 / 3 * ‖(x : ℂ)‖ ^ 3 * (1 / ((k : ℝ) + 1) ^ 2) := fun k => norm_barnesLogTerm_le (by
    rw [Complex.norm_real, Real.norm_eq_abs]; have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hsum : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have h1 : ‖∑' k, barnesLogTerm x k‖ ≤ 2 / 3 * ‖(x : ℂ)‖ ^ 3 * (π ^ 2 / 6) :=
    tsum_of_norm_bounded (hsum.mul_left _) hb
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : ((L - x * ((Real.log (2 * π) - 1) / 2) + (1 + Real.eulerMascheroniConstant) * x ^ 2 / 2 : ℝ) : ℂ) = ∑' k, barnesLogTerm x k := by
    have hlog : Complex.log (2 * π) = (Real.log (2 * π) : ℂ) := by rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
    rw [barnesLog, hlog] at hL
    push_cast
    linear_combination -hL
  rw [← h2, Complex.norm_real, Real.norm_eq_abs] at h1
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h3 : |x| ^ 3 ≤ x ^ 2 / 2 := by rw [pow_succ, sq_abs]; nlinarith [sq_nonneg x]
  have h4 : 2 / 3 * |x| ^ 3 * (π ^ 2 / 6) ≤ 2 * x ^ 2 := by
    have h5 : π ^ 2 / 6 ≤ 2 := by nlinarith
    have h6 : 0 ≤ |x| ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  have h7 := abs_le.mp (h1.trans h4)
  have h8 := sq_nonneg x
  rw [abs_le]
  constructor <;> nlinarith

/-- `x < xFK < x + x²` for `F = 1 + bx + O(x²)`, `K = 1 + gx + O(x²)`, `1/2 ≤ b + g ≤ 0.9998`. -/
theorem near_zero_of_factors {x b g F K : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2 ^ 20) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hg0 : 0 ≤ g) (hg1 : g ≤ 2 / 3)
    (c1 : 0.5 ≤ b + g) (c2 : b + g ≤ 0.9998) (hF : |F - (1 + b * x)| ≤ 5 * x ^ 2) (hK : |K - (1 + g * x)| ≤ 5 * x ^ 2) :
    x < x * (F * K) ∧ x * (F * K) < x + x ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = F - (1 + b * x) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = K - (1 + g * x) := ⟨_, rfl⟩
  rw [← hE] at hF
  rw [← hR] at hK
  have ha := abs_nonneg x
  have q := sq_nonneg x
  have hxs : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
  have hX : x ^ 2 ≤ |x| / 2 ^ 20 := by rw [hxs]; have := mul_le_mul_of_nonneg_left hx ha; linarith only [this]
  have hX1 : x ^ 2 ≤ 1 / 25 := by linarith only [hX, hx]
  have hx1 := abs_le.mp (hx.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2))
  have hbx : |b * x| ≤ 1 / 4 := by rw [abs_mul, abs_of_nonneg hb0]; nlinarith only [hb0, hb1, hx, ha]
  have hgx : |g * x| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg hg0]; nlinarith only [hg0, hg1, hx, ha]
  have t1 : |b * g * x ^ 2| ≤ x ^ 2 := by
    rw [abs_mul, abs_of_nonneg q, abs_of_nonneg (mul_nonneg hb0 hg0)]
    exact mul_le_of_le_one_left q (by nlinarith only [hb0, hb1, hg0, hg1])
  have b1 : |1 + g * x| ≤ 3 / 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hgx])
  have b2 : |1 + b * x| ≤ 3 / 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hbx])
  have t2 : |E * (1 + g * x)| ≤ 5 * x ^ 2 * (3 / 2) := by rw [abs_mul]; exact mul_le_mul hF b1 (abs_nonneg _) (by positivity)
  have t3 : |R * (1 + b * x)| ≤ 5 * x ^ 2 * (3 / 2) := by rw [abs_mul]; exact mul_le_mul hK b2 (abs_nonneg _) (by positivity)
  have t4 : |E * R| ≤ x ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul hF hK (abs_nonneg _) (by positivity)).trans ?_
    nlinarith only [q, hX1]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = b * g * x ^ 2 + E * (1 + g * x) + R * (1 + b * x) + E * R := ⟨_, rfl⟩
  have hQ1 : |Q| ≤ 17 * x ^ 2 := by
    rw [hQ]
    have h1 := abs_add_le (b * g * x ^ 2) (E * (1 + g * x))
    have h2 := abs_add_le (b * g * x ^ 2 + E * (1 + g * x)) (R * (1 + b * x))
    have h3 := abs_add_le (b * g * x ^ 2 + E * (1 + g * x) + R * (1 + b * x)) (E * R)
    linarith only [h1, h2, h3, t1, t2, t3, t4]
  have hQx : |x * Q| ≤ x ^ 2 * (1 / 10000) := by
    rw [abs_mul]
    have h1 : |x| * |Q| ≤ |x| * (17 * x ^ 2) := mul_le_mul_of_nonneg_left hQ1 ha
    have h2 : |x| * (17 * x ^ 2) ≤ 1 / 2 ^ 20 * (17 * x ^ 2) := mul_le_mul_of_nonneg_right hx (by positivity)
    linarith only [h1, h2, q]
  have hxQ := abs_le.mp hQx
  have hx2 : 0 < x ^ 2 := by positivity
  have e : x * (F * K) = x + (b + g) * x ^ 2 + x * Q := by
    rw [hQ, show F = E + (1 + b * x) by rw [hE]; ring, show K = R + (1 + g * x) by rw [hR]; ring]; ring
  have l1 : 0.5 * x ^ 2 ≤ (b + g) * x ^ 2 := mul_le_mul_of_nonneg_right c1 q
  have l2 : (b + g) * x ^ 2 ≤ 0.9998 * x ^ 2 := mul_le_mul_of_nonneg_right c2 q
  rw [e]
  constructor <;> linarith only [l1, l2, hxQ.1, hxQ.2, hx2]

/-- **`x < G(x) < x + x²`** for `0 < |x| ≤ 2^(−20)`. -/
theorem barnesGR_near_zero {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2 ^ 20) : x < barnesGR x ∧ barnesGR x < x + x ^ 2 := by
  have hx1 : |x| ≤ 1 / 2 := hx.trans (by norm_num)
  obtain ⟨L, hG, hL⟩ := log_barnesGR_one_add hx1
  obtain ⟨c1, c2⟩ := barnes_c_bounds
  obtain ⟨l1, l2⟩ := log_two_pi_bounds
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hxs : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
  have ha := abs_nonneg x
  -- `1/Γ(1 + x) = 1 + γx + O(x²)`
  have hE := (gamma_expansion true (z := x) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans (by norm_num))).1
  have hg2 : |gTay2 true| ≤ 4 := by
    unfold gTay2
    have hp := Real.pi_lt_d2
    have hp0 := Real.pi_gt_three
    rw [abs_le]; constructor <;> norm_num <;> nlinarith
  have hR : |(Real.Gamma (1 + x))⁻¹ - (1 + Real.eulerMascheroniConstant * x)| ≤ 5 * x ^ 2 := by
    have e : gTayF true x - poly2 1 (gTay1 true) (gTay2 true) x = (((Real.Gamma (1 + x))⁻¹ - (1 + Real.eulerMascheroniConstant * x) - gTay2 true * x ^ 2 : ℝ) : ℂ) := by
      simp only [gTayF, gTay1, poly2, ↓reduceIte]
      rw [show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
      push_cast; ring
    rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hE
    have h1 : 3072 * |x| ^ 3 ≤ x ^ 2 := by rw [hxs, pow_succ, sq]; nlinarith [mul_nonneg ha ha]
    have h2 := abs_le.mp (hE.trans h1)
    have h3 := abs_le.mp hg2
    have h4 := sq_nonneg x
    rw [abs_le]; constructor <;> nlinarith
  -- `G(1 + x) = 1 + bx + O(x²)`
  obtain ⟨b, hb⟩ : ∃ b, b = (Real.log (2 * π) - 1) / 2 := ⟨_, rfl⟩
  rw [← hb] at hL c1 c2
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb1 : b < 1 / 2 := by rw [hb]; linarith
  have hLx : |L| ≤ |x| := by
    have h1 : |x * b| ≤ |x| * (1 / 2) := by rw [abs_mul, abs_of_pos hb0]; exact mul_le_mul_of_nonneg_left hb1.le ha
    have h2 : 4 * x ^ 2 ≤ |x| * (1 / 2) := by rw [hxs]; nlinarith
    have h3 := abs_add_le (L - x * b) (x * b)
    rw [sub_add_cancel] at h3; linarith
  have hGe : |Real.exp L - (1 + b * x)| ≤ 5 * x ^ 2 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (hLx.trans (hx.trans (by norm_num)))
    have h2 : L ^ 2 ≤ x ^ 2 := by rw [← sq_abs L, ← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg L) hLx 2
    have h3 := abs_le.mp (h1.trans h2)
    have h4 := abs_le.mp hL
    rw [abs_le]; constructor <;> nlinarith
  -- the product
  have hΓ1 : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith [(abs_le.mp hx1).1])
  have hnz : ∀ m : ℕ, x ≠ -m := fun m h => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h; exact hx0 h
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [h, abs_neg, abs_of_nonneg (by linarith)] at hx1; linarith
  have hval : barnesGR x = x * (Real.exp L * (Real.Gamma (1 + x))⁻¹) := by
    have h1 := barnesGR_add_one hnz
    have h2 := Real.Gamma_add_one hx0
    rw [add_comm x 1] at h1 h2
    rw [← hG, h1, h2]
    have h3 : Real.Gamma x ≠ 0 := fun h => by rw [h2, h, mul_zero] at hΓ1; exact lt_irrefl _ hΓ1
    field_simp
  exact hval ▸ near_zero_of_factors hx0 hx hb0.le hb1.le (by linarith) hγ.le (by linarith) c2.le hGe hR

end Azurite.DLMF
