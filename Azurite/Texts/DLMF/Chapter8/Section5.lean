/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section4

@[expose] public section

/-!
# §8.5: confluent hypergeometric representations

The series `F(a, z) = ∑ (−z)ᵏ/(k!(a + k))` (`incGammaSeries`) carries everything:

* For `ℜa > 0`, `J_{a−1}(z) = F(a, z)` (`incGammaJ_eq_series`), from the Taylor series of the
  entire `J_{a−1}` at `0`: `J_b⁽ⁿ⁾ = (−1)ⁿ J_{b+n}` and `J_b(0) = 1/(b + 1)`.
* Kummer's transformation for `b = 1 + a` (`exp_mul_incGammaSeries`):
  `eᶻ F(a, z) = ∑ zⁿ/(a)_{n+1}`. It holds for every `a ≠ 0, −1, −2, …`, by the Cauchy product and
  `∑_{k≤n} C(n, k)(−1)ᵏ/(a + k) = n!/(a)_{n+1}` (`sum_choose_alt_div`, induction on `n` through
  Pascal's rule).
* `γ(a, z) = z^a F(a, z)` for the continued `γ` (`incGammaLowerCont_eq_series`), for every
  `a ≠ 0, −1, …`: by downward induction from `ℜa > 0`, since both sides satisfy the recurrence
  8.8.2.

Then 8.5.1 is `M(a, 1 + a, −z) = a F(a, z)` and `M(1, 1 + a, z) = a ∑ zⁿ/(a)_{n+1}`. 8.5.2 uses
Olver's `𝐌` (13.2.3, `olverM`) and the continuation `incGammaStarCont` of `γ*`; it holds for
every `a`, the values at `a = −n` from 8.4.12. 8.5.4 uses Whittaker's `M_{κ,μ}` (13.14.2,
`whittakerM`).

**Deferred.** 8.5.3 and 8.5.5 need Kummer's `U` (13.2.6) and Whittaker's `W_{κ,μ}` (13.14.3),
deferred with 6.11.2–6.11.3 and 7.11.5 to Chapter 13.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Pochhammer symbols off the poles -/

theorem add_natCast_ne_zero_of_ne_neg {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (n : ℕ) : a + n ≠ 0 :=
  fun h => ha n (eq_neg_of_add_eq_zero_left h)

theorem ascPochhammer_eval_ne_zero_of_ne_neg {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) :
    ∀ k : ℕ, (ascPochhammer ℂ k).eval a ≠ 0
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (ascPochhammer_eval_ne_zero_of_ne_neg ha k)
      (add_natCast_ne_zero_of_ne_neg ha k)

theorem ne_neg_add_one {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) : ∀ n : ℕ, a + 1 ≠ -n := fun n h =>
  ha (n + 1) (by push_cast; linear_combination h)

/-- `(a)_{k+1} = a (a + 1)ₖ`. -/
theorem ascPochhammer_succ_eval_left (a : ℂ) (k : ℕ) :
    (ascPochhammer ℂ (k + 1)).eval a = a * (ascPochhammer ℂ k).eval (a + 1) := by
  rw [ascPochhammer_succ_left]; simp

/-- **The alternating binomial sum** `∑_{k≤n} C(n, k)(−1)ᵏ/(a + k) = n!/(a)_{n+1}`,
`a ≠ 0, −1, −2, …`. -/
theorem sum_choose_alt_div {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k / (a + k) =
      n ! / (ascPochhammer ℂ (n + 1)).eval a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have ha1 := ne_neg_add_one ha
    have ha0 : a ≠ 0 := by simpa using ha 0
    -- Pascal's rule splits the sum into the sums for `n` at `a` and at `a + 1`
    have hA : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ (k + 1) / (a + (k + 1 : ℕ)) =
        -∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k / (a + 1 + k) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ, show a + ((k + 1 : ℕ) : ℂ) = a + 1 + k by push_cast; ring]
      ring
    have hB : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℂ) * (-1) ^ (k + 1) / (a + (k + 1 : ℕ))
        + 1 / a = ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k / (a + k) := by
      have h := sum_range_succ' (fun k => (n.choose k : ℂ) * (-1) ^ k / (a + k)) (n + 1)
      rw [sum_range_succ, Nat.choose_succ_self] at h
      simp only [zero_mul, zero_div, add_zero, Nat.choose_zero_right,
        pow_zero, Nat.cast_one, mul_one, CharP.cast_eq_zero] at h
      rw [h]
    have hsplit : ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℂ) * (-1) ^ k / (a + k) =
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k / (a + k) -
          ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k / (a + 1 + k) := by
      rw [sum_range_succ']
      simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, add_div, sum_add_distrib,
        Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, CharP.cast_eq_zero, add_zero]
      push_cast at hA hB
      linear_combination hA + hB
    rw [hsplit, ih ha, ih ha1]
    have hP := ascPochhammer_eval_ne_zero_of_ne_neg ha (n + 1)
    have hQ := ascPochhammer_eval_ne_zero_of_ne_neg ha1 (n + 1)
    have h1 : (ascPochhammer ℂ (n + 1 + 1)).eval a =
        (ascPochhammer ℂ (n + 1)).eval a * (a + (n + 1 : ℕ)) :=
      ascPochhammer_succ_eval _ _
    have h2 := ascPochhammer_succ_eval_left a (n + 1)
    rw [h1]
    have hn : a + ((n + 1 : ℕ) : ℂ) ≠ 0 := add_natCast_ne_zero_of_ne_neg ha (n + 1)
    rw [h1] at h2
    rw [div_sub_div _ _ hP hQ, div_eq_div_iff (mul_ne_zero hP hQ) (mul_ne_zero hP hn)]
    push_cast at h2 ⊢
    rw [Nat.factorial_succ]
    push_cast
    linear_combination (-(n ! : ℂ) * (ascPochhammer ℂ (n + 1)).eval a) * h2

/-! ### The series `F(a, z) = ∑ (−z)ᵏ/(k!(a + k))` -/

/-- The series `F(a, z) = ∑ (−z)ᵏ/(k!(a + k))` of `z^{−a} γ(a, z)`. -/
noncomputable def incGammaSeries (a z : ℂ) : ℂ := ∑' k : ℕ, (-z) ^ k / (k ! * (a + k))

/-- The series `∑ zⁿ/(a)_{n+1}` of `z^{−a} e^z γ(a, z)`. -/
noncomputable def incGammaKummerSum (a z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (ascPochhammer ℂ (n + 1)).eval a

theorem summable_norm_incGammaSeries (a z : ℂ) :
    Summable fun k : ℕ => ‖(-z) ^ k / (k ! * (a + k))‖ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_pow_div_factorial ‖z‖) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (⌈‖a‖⌉₊ + 1)] with k hk
  have hk' : ‖a‖ + 1 ≤ k := by
    have := Nat.le_ceil ‖a‖
    have hk2 : ((⌈‖a‖⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at hk2
    linarith
  have h1 : 1 ≤ ‖a + k‖ := by
    have h := norm_sub_le (a + k) a
    rw [add_sub_cancel_left, Complex.norm_natCast] at h
    linarith
  rw [norm_norm, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  calc ‖z‖ ^ k / (k ! * ‖a + k‖) ≤ ‖z‖ ^ k / (k ! * 1) := by
        gcongr
    _ = ‖z‖ ^ k / k ! := by rw [mul_one]

/-- **Kummer's transformation for `b = 1 + a`**: `eᶻ F(a, z) = ∑ zⁿ/(a)_{n+1}`,
`a ≠ 0, −1, −2, …`. -/
theorem exp_mul_incGammaSeries {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (ascPochhammer ℂ (n + 1)).eval a)
      (incGammaSeries a z * cexp z) := by
  set f : ℕ → ℂ := fun k => (-z) ^ k / (k ! * (a + k)) with hf
  set g : ℕ → ℂ := fun k => z ^ k / k ! with hg
  have hfs : Summable fun k => ‖f k‖ := summable_norm_incGammaSeries a z
  have hgs : Summable fun k => ‖g k‖ := by
    simpa [hg, norm_div, norm_pow, Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖z‖
  have hexp : ∑' k, g k = cexp z := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq
  have hterm : ∀ n : ℕ, ∑ k ∈ range (n + 1), f k * g (n - k) =
      z ^ n / (ascPochhammer ℂ (n + 1)).eval a := by
    intro n
    have hsum : ∑ k ∈ range (n + 1), f k * g (n - k) =
        z ^ n / n ! * ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k / (a + k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hc : (n.choose k : ℂ) * k ! * (n - k)! = n ! := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hak := add_natCast_ne_zero_of_ne_neg ha k
      have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      have hnk0 : ((n - k)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hC : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      simp only [hf, hg]
      rw [neg_pow, ← pow_mul_pow_sub z hkn, ← hc]
      field_simp
    rw [hsum, sum_choose_alt_div ha n]
    have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    field_simp
  have hcs := summable_norm_sum_mul_range_of_summable_norm hfs hgs
  have hval := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfs hgs
  simp only [hterm] at hcs hval
  rw [incGammaSeries, ← hexp, hval]
  exact hcs.of_norm.hasSum

theorem incGammaSeries_eq {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    incGammaSeries a z = cexp (-z) * incGammaKummerSum a z := by
  rw [incGammaKummerSum, (exp_mul_incGammaSeries ha z).tsum_eq, mul_comm (cexp (-z)), mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- `a ∑ zⁿ/(a)_{n+1} = 1 + z ∑ zⁿ/(a + 1)_{n+1}`. -/
theorem incGammaKummerSum_rec {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    a * incGammaKummerSum a z = 1 + z * incGammaKummerSum (a + 1) z := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hs := (exp_mul_incGammaSeries ha z).summable
  rw [incGammaKummerSum, tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs), incGammaKummerSum,
    mul_add, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · simp [ha0]
  · refine tsum_congr fun n => ?_
    rw [ascPochhammer_succ_eval_left a (n + 1)]
    have hQ := ascPochhammer_eval_ne_zero_of_ne_neg (ne_neg_add_one ha) (n + 1)
    field_simp
    ring

/-- **The recurrence of `F`**: `a F(a, z) − z F(a + 1, z) = e^{−z}`. -/
theorem incGammaSeries_rec {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    a * incGammaSeries a z - z * incGammaSeries (a + 1) z = cexp (-z) := by
  rw [incGammaSeries_eq ha, incGammaSeries_eq (ne_neg_add_one ha)]
  linear_combination cexp (-z) * incGammaKummerSum_rec ha z

/-! ### `J_{a−1}` as a power series -/

theorem incGammaJ_zero {b : ℂ} (hb : -1 < b.re) : incGammaJ b 0 = 1 / (b + 1) := by
  rw [incGammaJ]
  simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [integral_cpow (a := 0) (b := 1) (r := b) (Or.inl hb)]
  have hb0 : b + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  simp [zero_cpow hb0]

theorem iteratedDeriv_incGammaJ {b : ℂ} (hb : -1 < b.re) (n : ℕ) :
    iteratedDeriv n (incGammaJ b) = fun z => (-1) ^ n * incGammaJ (b + n) z := by
  induction n with
  | zero => funext z; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have hb' : -1 < (b + n).re := by
      simp only [add_re, natCast_re]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [((hasDerivAt_incGammaJ' hb' z).const_mul ((-1 : ℂ) ^ n)).deriv,
      show b + ((n + 1 : ℕ) : ℂ) = b + n + 1 by push_cast; ring]
    ring

/-- **`J_{a−1}(z) = F(a, z)`** for `ℜa > 0`. -/
theorem incGammaJ_eq_series {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    incGammaJ (a - 1) z = incGammaSeries a z := by
  have hb : -1 < (a - 1).re := by simp; linarith
  rw [← taylorSeries_eq_of_entire' (c := 0) (z := z) (differentiable_incGammaJ hb),
    incGammaSeries]
  refine tsum_congr fun k => ?_
  have hbk : -1 < (a - 1 + k).re := by
    simp only [add_re, sub_re, one_re, natCast_re]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [iteratedDeriv_incGammaJ hb]
  dsimp only
  rw [incGammaJ_zero hbk, sub_zero, neg_pow z k,
    show a - 1 + k + 1 = a + k by ring]
  have hak : a + k ≠ 0 := add_natCast_ne_zero_of_re_pos ha k
  have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

/-! ### `γ(a, z) = z^a F(a, z)` -/

/-- **`γ(a, z) = z^a F(a, z)`** for the continued `γ`, every `a ≠ 0, −1, −2, …`,
`z ∉ (−∞, 0]`. -/
theorem incGammaLowerCont_eq_series {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ}
    (hz : z ∈ slitPlane) : incGammaLowerCont a z = z ^ a * incGammaSeries a z := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < (a + N).re :=
    ⟨⌈-a.re⌉₊ + 1, by
      simp only [add_re, natCast_re]
      push_cast
      linarith [Nat.le_ceil (-a.re)]⟩
  induction N generalizing a with
  | zero =>
    simp only [CharP.cast_eq_zero, add_zero] at hN
    rw [incGammaLowerCont_eq hN hz, incGammaLower_eq_cpow_mul hz0, incGammaJ_eq_series hN]
  | succ N ih =>
    have ha1 := ne_neg_add_one ha
    have h1 := ih ha1 (by rw [add_assoc, add_comm 1]; exact_mod_cast hN)
    have ha0 : a ≠ 0 := by simpa using ha 0
    have hG : incGammaLowerCont (a + 1) z = a * incGammaLowerCont a z - z ^ a * cexp (-z) := by
      rw [incGammaLowerCont, incGammaLowerCont, Complex.Gamma_add_one a ha0,
        incGammaUpper_add_one a hz]
      ring
    have hF : z ^ (a + 1) * incGammaSeries (a + 1) z =
        z ^ a * (a * incGammaSeries a z - cexp (-z)) := by
      rw [cpow_add _ _ hz0, cpow_one]
      linear_combination (-z ^ a) * incGammaSeries_rec ha z
    exact mul_left_cancel₀ ha0 (by linear_combination -hG + h1 + hF)

/-! ### 8.5.1 -/

/-- **DLMF 13.2.2 at `b = 1 + a`**: `M(a, 1 + a, w) = a F(a, −w)`. -/
theorem kummerM_self_one_add {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (w : ℂ) :
    kummerM a (1 + a) w = a * incGammaSeries a (-w) := by
  rw [kummerM, incGammaSeries, ← tsum_mul_left]
  refine tsum_congr fun s => ?_
  have h := add_natCast_ne_zero_of_ne_neg ha s
  have hP := ascPochhammer_eval_ne_zero_of_ne_neg (ne_neg_add_one ha) s
  have hs0 : (s ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
  rw [add_comm 1 a, ascPochhammer_eval_div s h, mul_div_cancel_right₀ _ hP, neg_neg]
  field_simp

/-- `M(1, 1 + a, z) = a ∑ zⁿ/(a)_{n+1}`. -/
theorem kummerM_one_one_add {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    kummerM 1 (1 + a) z = a * incGammaKummerSum a z := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  rw [kummerM, incGammaKummerSum, ← tsum_mul_left]
  refine tsum_congr fun s => ?_
  have hP := ascPochhammer_eval_ne_zero_of_ne_neg (ne_neg_add_one ha) s
  have hs0 : (s ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
  rw [ascPochhammer_eval_one, add_comm 1 a, ascPochhammer_succ_eval_left]
  field_simp

/-- The two forms of 8.5.1 from `z^a F(a, z)`. -/
theorem cpow_mul_incGammaSeries_forms {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    z ^ a * incGammaSeries a z = a⁻¹ * z ^ a * cexp (-z) * kummerM 1 (1 + a) z ∧
      z ^ a * incGammaSeries a z = a⁻¹ * z ^ a * kummerM a (1 + a) (-z) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  rw [kummerM_one_one_add ha, kummerM_self_one_add ha, neg_neg, incGammaSeries_eq ha]
  constructor <;> field_simp

/-- **DLMF 8.5.1**: `γ(a, z) = a⁻¹ z^a e^{−z} M(1, 1 + a, z) = a⁻¹ z^a M(a, 1 + a, −z)`, for the
continued `γ`, `a ≠ 0, −1, −2, …`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_5_1 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont a z = a⁻¹ * z ^ a * cexp (-z) * kummerM 1 (1 + a) z ∧
      incGammaLowerCont a z = a⁻¹ * z ^ a * kummerM a (1 + a) (-z) := by
  rw [incGammaLowerCont_eq_series ha hz]
  exact cpow_mul_incGammaSeries_forms ha z

/-- **DLMF 8.5.1** for the principal `γ` (8.2.1), `ℜa > 0`, every `z`. -/
theorem dlmf_8_5_1_principal {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    incGammaLower a z = a⁻¹ * z ^ a * cexp (-z) * kummerM 1 (1 + a) z ∧
      incGammaLower a z = a⁻¹ * z ^ a * kummerM a (1 + a) (-z) := by
  have ha' : ∀ n : ℕ, a ≠ -n := fun n h => add_natCast_ne_zero_of_re_pos ha n (by rw [h]; ring)
  by_cases hz0 : z = 0
  · have ha0 : a ≠ 0 := by simpa using ha' 0
    subst hz0
    simp [incGammaLower, zero_cpow ha0]
  · rw [incGammaLower_eq_cpow_mul hz0, incGammaJ_eq_series ha]
    exact cpow_mul_incGammaSeries_forms ha' z

/-! ### 8.5.2 -/

/-- **DLMF 13.2.3**: Olver's function `𝐌(a, b, z) = ∑ (a)ₛ zˢ/(Γ(b + s) s!)` (with the entire
`1/Γ`). -/
noncomputable def olverM (a b z : ℂ) : ℂ :=
  ∑' s : ℕ, (ascPochhammer ℂ s).eval a / Gamma (b + s) * z ^ s / s !

/-- `Γ(b + s) = (b)ₛ Γ(b)` for `b ≠ 0, −1, −2, …`. -/
theorem Gamma_add_natCast_eq {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) :
    ∀ s : ℕ, Gamma (b + s) = (ascPochhammer ℂ s).eval b * Gamma b
  | 0 => by simp
  | s + 1 => by
    rw [show b + ((s + 1 : ℕ) : ℂ) = b + s + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (add_natCast_ne_zero_of_ne_neg hb s), Gamma_add_natCast_eq hb s,
      ascPochhammer_succ_eval]
    ring

/-- `𝐌(a, b, z) = M(a, b, z)/Γ(b)` for `b ≠ 0, −1, −2, …`. -/
theorem olverM_eq {a b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (z : ℂ) :
    olverM a b z = kummerM a b z / Gamma b := by
  rw [olverM, kummerM, ← tsum_div_const]
  refine tsum_congr fun s => ?_
  rw [Gamma_add_natCast_eq hb s]
  have hP := ascPochhammer_eval_ne_zero_of_ne_neg hb s
  have hG := Complex.Gamma_ne_zero hb
  field_simp

theorem one_add_ne_neg {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) : ∀ n : ℕ, 1 + a ≠ -n := fun n => by
  rw [add_comm]; exact ne_neg_add_one ha n

/-- 8.5.2 at `a = −n`: both sides are `zⁿ`. -/
theorem olverM_neg_nat (n : ℕ) (z : ℂ) :
    olverM (-n) (1 + -n) (-z) = z ^ n ∧ cexp (-z) * olverM 1 (1 + -n) z = z ^ n := by
  constructor
  · rw [olverM, tsum_eq_single n]
    · rw [show (1 : ℂ) + -n + n = 1 by ring, Complex.Gamma_one,
        ascPochhammer_eval_neg_eq_descPochhammer,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
      have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hm : ((-1 : ℂ) ^ n * (-z) ^ n) = z ^ n := by rw [← mul_pow, neg_one_mul, neg_neg]
      field_simp
      linear_combination hm
    · intro s hs
      rcases Nat.lt_or_gt_of_ne hs with h | h
      · rw [show (1 : ℂ) + -n + s = -((n - 1 - s : ℕ) : ℂ) by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
          Complex.Gamma_neg_nat_eq_zero]
        simp
      · rw [ascPochhammer_eval_neg_natCast_of_lt h]
        simp
  · set f : ℕ → ℂ := fun s => (ascPochhammer ℂ s).eval 1 / Gamma (1 + -n + s) * z ^ s / s !
      with hf
    have hzero : ∑ i ∈ range n, f i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [hf]
      dsimp only
      rw [show (1 : ℂ) + -n + i = -((n - 1 - i : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
        Complex.Gamma_neg_nat_eq_zero]
      simp
    have hshift : HasSum (fun m => f (m + n)) (z ^ n * cexp z) := by
      have h := (NormedSpace.expSeries_div_hasSum_exp z).mul_left (z ^ n)
      rw [← Complex.exp_eq_exp_ℂ] at h
      refine h.congr_fun fun m => ?_
      rw [hf]
      dsimp only
      rw [ascPochhammer_eval_one, show (1 : ℂ) + -n + ((m + n : ℕ) : ℂ) = m + 1 by push_cast; ring,
        Complex.Gamma_nat_eq_factorial, pow_add]
      have h1 : ((m + n) ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp
    have hS : HasSum f (z ^ n * cexp z) := by
      have := (hasSum_nat_add_iff' (f := f) n).mp (by rw [hzero, sub_zero]; exact hshift)
      exact this
    rw [olverM, hS.tsum_eq, mul_comm (z ^ n), ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]

/-- **DLMF 8.5.2**: `γ*(a, z) = e^{−z} 𝐌(1, 1 + a, z) = 𝐌(a, 1 + a, −z)`, every `a`,
`z ∉ (−∞, 0]` (`γ*` continued to all `a`, `incGammaStarCont`). -/
theorem dlmf_8_5_2 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaStarCont a z = cexp (-z) * olverM 1 (1 + a) z ∧
      incGammaStarCont a z = olverM a (1 + a) (-z) := by
  by_cases ha : ∀ n : ℕ, a ≠ -n
  · have hz0 := slitPlane_ne_zero hz
    have ha0 : a ≠ 0 := by simpa using ha 0
    have hG := Complex.Gamma_ne_zero ha
    have hza : z ^ a ≠ 0 := by
      rw [cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
    have hstar : incGammaStarCont a z = z ^ (-a) * incGammaLowerCont a z / Gamma a := by
      rw [incGammaStarCont, incGammaLowerCont]
      field_simp
    have hneg : z ^ (-a) * z ^ a = 1 := by
      rw [cpow_neg, inv_mul_cancel₀ hza]
    obtain ⟨h1, h2⟩ := dlmf_8_5_1 ha hz
    rw [olverM_eq (one_add_ne_neg ha), olverM_eq (one_add_ne_neg ha), add_comm 1 a,
      Complex.Gamma_add_one a ha0, hstar]
    rw [add_comm a 1]
    constructor
    · rw [h1]
      field_simp
      linear_combination (kummerM 1 (1 + a) z) * hneg
    · rw [h2]
      field_simp
      linear_combination (kummerM a (1 + a) (-z)) * hneg
  · push Not at ha
    obtain ⟨n, rfl⟩ := ha
    rw [dlmf_8_4_12]
    obtain ⟨h1, h2⟩ := olverM_neg_nat n z
    exact ⟨h2.symm, h1.symm⟩

/-! ### 8.5.4 -/

/-- **DLMF 13.14.2**: Whittaker's function
`M_{κ,μ}(z) = e^{−z/2} z^{1/2+μ} M(1/2 + μ − κ, 1 + 2μ, z)` (principal power). -/
noncomputable def whittakerM (κ μ z : ℂ) : ℂ :=
  cexp (-z / 2) * z ^ (1 / 2 + μ) * kummerM (1 / 2 + μ - κ) (1 + 2 * μ) z

/-- **DLMF 8.5.4**: `γ(a, z) = a⁻¹ z^{a/2−1/2} e^{−z/2} M_{a/2−1/2, a/2}(z)`, for the continued
`γ`, `a ≠ 0, −1, −2, …`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_5_4 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont a z =
      a⁻¹ * z ^ (a / 2 - 1 / 2) * cexp (-z / 2) * whittakerM (a / 2 - 1 / 2) (a / 2) z := by
  have hz0 := slitPlane_ne_zero hz
  have hp : (1 / 2 + a / 2 - (a / 2 - 1 / 2) : ℂ) = 1 := by ring
  have hq : (1 + 2 * (a / 2) : ℂ) = 1 + a := by ring
  have hc : z ^ (a / 2 - 1 / 2) * z ^ (1 / 2 + a / 2) = z ^ a := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have he : cexp (-z / 2) * cexp (-z / 2) = cexp (-z) := by
    rw [← Complex.exp_add]; ring_nf
  rw [whittakerM, hp, hq, (dlmf_8_5_1 ha hz).1]
  calc a⁻¹ * z ^ a * cexp (-z) * kummerM 1 (1 + a) z
      = a⁻¹ * (z ^ (a / 2 - 1 / 2) * z ^ (1 / 2 + a / 2)) * (cexp (-z / 2) * cexp (-z / 2)) *
          kummerM 1 (1 + a) z := by rw [hc, he]
    _ = _ := by ring

end Azurite.DLMF
