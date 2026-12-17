/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8Mono
public import Azurite.Texts.DLMF.Chapter9.Section7Taylor

@[expose] public section

/-!
# DLMF 9.8.20: the expansion of `M²`

  `M²(x) ∼ (1/(π(−x)^{1/2})) ∑_k (1·3·5⋯(6k−1))/(k! 96^k) x^{−3k}`,  `x → −∞`,

"the remainder after `n` terms does not exceed the `(n+1)`th term in absolute value and is of the
same sign", `n ≥ 0` (`dlmf_9_8_20`).

From `M² = π^{−3/2} ∫_0^∞ t^{−1/2} e^{xt} e^{−t³/12} dt`: expand `e^{−s}` (`s = t³/12`) with the
alternating Taylor remainder `R_n(s)` (`expRem`, `0 ≤ (−1)ⁿR_n(s) ≤ sⁿ/n!`), and integrate
termwise with `∫_0^∞ t^{3k−1/2} e^{xt} dt = Γ(3k + 1/2)|x|^{−3k−1/2}`,
`Γ(3k + 1/2) = (6k − 1)‼ √π/2^{3k}`.
-/

open Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The alternating remainder of `e^{−s}` -/

/-- `R_n(s) = e^{−s} − ∑_{k<n} (−s)^k/k!`. -/
noncomputable def expRem (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-s) - ∑ k ∈ range n, (-s) ^ k / (k ! : ℝ)

theorem hasDerivAt_expPartial (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ k ∈ range (n + 1), (-s) ^ k / (k ! : ℝ))
      (-∑ k ∈ range n, (-s) ^ k / (k ! : ℝ)) s := by
  induction n with
  | zero => simpa using hasDerivAt_const s (1 : ℝ)
  | succ n ih =>
    have h1 := (hasDerivAt_pow_div_factorial n (-s)).comp s (hasDerivAt_neg s)
    have h := ih.add h1
    simp only [sum_range_succ _ (n + 1)]
    refine h.congr_deriv ?_
    rw [sum_range_succ]; ring

theorem hasDerivAt_expRem (n : ℕ) (s : ℝ) :
    HasDerivAt (expRem (n + 1)) (-expRem n s) s := by
  have h := ((hasDerivAt_neg s).exp).sub (hasDerivAt_expPartial n s)
  refine h.congr_deriv ?_
  simp only [expRem]; ring

theorem expRem_succ_zero (n : ℕ) : expRem (n + 1) 0 = 0 := by
  simp [expRem, sum_range_succ']

/-- `0 ≤ (−1)ⁿ R_n(s) ≤ sⁿ/n!` for `s ≥ 0`. -/
theorem expRem_bounds (n : ℕ) : ∀ s : ℝ, 0 ≤ s →
    0 ≤ (-1) ^ n * expRem n s ∧ (-1) ^ n * expRem n s ≤ s ^ n / (n ! : ℝ) := by
  induction n with
  | zero =>
    intro s hs
    simp only [pow_zero, one_mul, expRem, range_zero, sum_empty, sub_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  | succ n ih =>
    intro s hs
    have hd : ∀ y, HasDerivAt (fun y => (-1) ^ (n + 1) * expRem (n + 1) y)
        ((-1) ^ n * expRem n y) y := fun y => by
      refine ((hasDerivAt_expRem n y).const_mul ((-1) ^ (n + 1))).congr_deriv ?_
      ring
    constructor
    · exact nonneg_of_hasDerivAt (F := fun y => (-1) ^ (n + 1) * expRem (n + 1) y)
        (by simp [expRem_succ_zero]) hd (fun y hy => (ih y hy).1) hs
    · have := nonneg_of_hasDerivAt (F := fun y => y ^ (n + 1) / ((n + 1)! : ℝ) -
        (-1) ^ (n + 1) * expRem (n + 1) y) (by simp [expRem_succ_zero])
        (fun y => (hasDerivAt_pow_div_factorial n y).sub (hd y))
        (fun y hy => sub_nonneg.2 (ih y hy).2) hs
      linarith

theorem abs_expRem_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : |expRem n s| ≤ s ^ n / (n ! : ℝ) := by
  have h := expRem_bounds n s hs
  have : |expRem n s| = (-1) ^ n * expRem n s := by
    rw [← abs_of_nonneg h.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [this]; exact h.2

theorem continuous_expRem (n : ℕ) : Continuous (expRem n) := by
  unfold expRem; fun_prop

/-! ### Moments -/

theorem integrableOn_rpow_mul_exp_mul {p x : ℝ} (hp : -1 < p) (hx : x < 0) :
    IntegrableOn (fun t : ℝ => t ^ p * Real.exp (x * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := p) (p := 1) (b := -x) hp one_pos
    (by linarith)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]; ring_nf

/-- `∫_0^∞ t^{a−1} e^{xt} dt = Γ(a)|x|^{−a}`. -/
theorem integral_rpow_mul_exp_mul {a x : ℝ} (ha : 0 < a) (hx : x < 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (x * t) = (1 / -x) ^ a * Real.Gamma a := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ring_nf

/-- `t^{−1/2} (t³/12)^k = t^{3k−1/2}/12^k`. -/
theorem rpow_neg_half_mul_cube_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t ^ (-1 / 2 : ℝ) * (t ^ 3 / 12) ^ k = t ^ ((3 * k : ℝ) + 1 / 2 - 1) / 12 ^ k := by
  rw [div_pow, ← pow_mul, mul_div_assoc', ← Real.rpow_natCast t (3 * k), ← Real.rpow_add ht]
  congr 2; push_cast; ring

/-! ### 9.8.20 -/

/-- `a_k = 1·3·5⋯(6k−1)/(k! 96^k)`. -/
noncomputable def airyMCoeff (k : ℕ) : ℝ := ((6 * k - 1)‼ : ℝ) / ((k ! : ℝ) * 96 ^ k)

theorem airyMCoeff_pos (k : ℕ) : 0 < airyMCoeff k := by
  unfold airyMCoeff
  have := Nat.doubleFactorial_pos (6 * k - 1)
  have := Nat.factorial_pos k
  positivity

/-- `π^{−3/2} (−1)^k Γ(3k + 1/2) |x|^{−3k−1/2}/(12^k k!) = a_k/(π|x|^{1/2} x^{3k})`. -/
theorem airyM_term_eq {x : ℝ} (hx : x < 0) (k : ℕ) :
    1 / (π * Real.sqrt π) * ((-1) ^ k / (12 ^ k * (k ! : ℝ)) *
      ((1 / -x) ^ ((3 * k : ℝ) + 1 / 2) * Real.Gamma ((3 * k : ℝ) + 1 / 2))) =
      1 / (π * Real.sqrt (-x)) * (airyMCoeff k / x ^ (3 * k)) := by
  have hy : 0 < -x := by linarith
  have hG := Real.Gamma_nat_add_half (3 * k)
  push_cast at hG
  rw [hG, Real.rpow_add (by positivity), show (1 / -x) ^ (3 * (k : ℝ)) = (1 / -x) ^ (3 * k) by
      rw [← Real.rpow_natCast]; push_cast; ring_nf,
    ← Real.sqrt_eq_rpow, Real.sqrt_div' 1 hy.le,
    Real.sqrt_one, show x ^ (3 * k) = (-1) ^ k * (-x) ^ (3 * k) by
      rw [show x = -1 * -x by ring, mul_pow, pow_mul]; norm_num [neg_one_pow_mul_eq_zero_iff]]
  rw [show (2 * (3 * k) - 1 : ℕ) = 6 * k - 1 by omega]
  unfold airyMCoeff
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hsy : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 hy
  have hp := Real.pi_pos
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show (96 : ℝ) ^ k = 12 ^ k * 2 ^ (3 * k) by rw [pow_mul, ← mul_pow]; norm_num]
  field_simp
  rw [h1, one_mul, ← mul_pow, show -(1 / x) * -x = 1 by rw [neg_mul_neg, one_div, inv_mul_cancel₀ hx.ne], one_pow]

/-- The unsigned term: `π^{−3/2} Γ(3k + 1/2)|x|^{−3k−1/2}/(12^k k!) = a_k/(π|x|^{1/2}|x|^{3k})`. -/
theorem airyM_term_eq_abs {x : ℝ} (hx : x < 0) (k : ℕ) :
    1 / (π * Real.sqrt π) * (1 / (12 ^ k * (k ! : ℝ)) *
      ((1 / -x) ^ ((3 * k : ℝ) + 1 / 2) * Real.Gamma ((3 * k : ℝ) + 1 / 2))) =
      1 / (π * Real.sqrt (-x)) * (airyMCoeff k / (-x) ^ (3 * k)) := by
  have h := airyM_term_eq hx k
  have hy : 0 < -x := by linarith
  have hx3 : x ^ (3 * k) = (-1) ^ k * (-x) ^ (3 * k) := by
    rw [show x = -1 * -x by ring, mul_pow, pow_mul]; norm_num
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hx3] at h
  have hyk : (0 : ℝ) < (-x) ^ (3 * k) := pow_pos hy _
  calc 1 / (π * Real.sqrt π) * (1 / (12 ^ k * (k ! : ℝ)) *
        ((1 / -x) ^ ((3 * k : ℝ) + 1 / 2) * Real.Gamma ((3 * k : ℝ) + 1 / 2)))
      = (-1) ^ k * (1 / (π * Real.sqrt π) * ((-1) ^ k / (12 ^ k * (k ! : ℝ)) *
        ((1 / -x) ^ ((3 * k : ℝ) + 1 / 2) * Real.Gamma ((3 * k : ℝ) + 1 / 2)))) := by
        linear_combination (-(1 / (π * Real.sqrt π) * (1 / (12 ^ k * (k ! : ℝ))) *
          ((1 / -x) ^ ((3 * k : ℝ) + 1 / 2) * Real.Gamma ((3 * k : ℝ) + 1 / 2)))) * h1
    _ = _ := by
        rw [h]
        field_simp

/-- **DLMF 9.8.20**: for `x < 0` and every `n`, the remainder after `n` terms of
`M²(x) ∼ (π(−x)^{1/2})⁻¹ ∑ a_k x^{−3k}` has the sign of the next term `(−1)ⁿ` and does not exceed
it in absolute value. -/
theorem dlmf_9_8_20 {x : ℝ} (hx : x < 0) (n : ℕ) :
    0 ≤ (-1) ^ n * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) *
        ∑ k ∈ range n, airyMCoeff k / x ^ (3 * k)) ∧
      (-1) ^ n * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) *
        ∑ k ∈ range n, airyMCoeff k / x ^ (3 * k)) ≤
        1 / (π * Real.sqrt (-x)) * (airyMCoeff n / (-x) ^ (3 * n)) := by
  have hy : 0 < -x := by linarith
  set g : ℕ → ℝ → ℝ := fun k t => (-1) ^ k / (12 ^ k * (k ! : ℝ)) *
    (t ^ ((3 * k : ℝ) + 1 / 2 - 1) * Real.exp (x * t)) with hg
  set r : ℝ → ℝ := fun t => t ^ (-1 / 2 : ℝ) * Real.exp (x * t) * expRem n (t ^ 3 / 12) with hr
  have hexp : ∀ k : ℕ, -1 < (3 * k : ℝ) + 1 / 2 - 1 := fun k => by
    have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hg_int : ∀ k, IntegrableOn (g k) (Ioi 0) := fun k =>
    (integrableOn_rpow_mul_exp_mul (hexp k) hx).const_mul _
  have hg_val : ∀ k, ∫ t in Ioi (0 : ℝ), g k t = (-1) ^ k / (12 ^ k * (k ! : ℝ)) *
      ((1 / -x) ^ ((3 * k : ℝ) + 1 / 2) * Real.Gamma ((3 * k : ℝ) + 1 / 2)) := by
    intro k
    simp only [hg]
    rw [integral_const_mul, integral_rpow_mul_exp_mul (by positivity) hx]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), airyNichF (-1 / 2) x t = (∑ k ∈ range n, g k t) + r t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hterm : ∀ k ∈ range n, g k t =
        t ^ (-1 / 2 : ℝ) * Real.exp (x * t) * ((-(t ^ 3 / 12)) ^ k / (k ! : ℝ)) := by
      intro k _
      simp only [hg]
      rw [neg_pow (t ^ 3 / 12) k, show t ^ (-1 / 2 : ℝ) * Real.exp (x * t) *
        ((-1) ^ k * (t ^ 3 / 12) ^ k / (k ! : ℝ)) = (-1) ^ k / (k ! : ℝ) *
        (t ^ (-1 / 2 : ℝ) * (t ^ 3 / 12) ^ k) * Real.exp (x * t) by ring,
        rpow_neg_half_mul_cube_pow ht0 k]
      have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum]
    simp only [hr, airyNichF, expRem]
    rw [show x * t - t ^ 3 / 12 = x * t + -(t ^ 3 / 12) by ring, Real.exp_add]
    ring
  have hsum_int : IntegrableOn (fun t => ∑ k ∈ range n, g k t) (Ioi 0) :=
    integrable_finsetSum (range n) fun k _ => hg_int k
  have hr_int : IntegrableOn r (Ioi 0) := by
    have h := (integrableOn_airyNichF (by norm_num : (-1 : ℝ) < -1 / 2) x).sub hsum_int
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hpt t ht]; ring
  have hJ : airyNichJ (-1 / 2) x = (∑ k ∈ range n, ∫ t in Ioi (0 : ℝ), g k t) +
      ∫ t in Ioi (0 : ℝ), r t := by
    unfold airyNichJ
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hsum_int hr_int,
      integral_finsetSum _ fun k _ => hg_int k]
  have hr1 : 0 ≤ (-1) ^ n * ∫ t in Ioi (0 : ℝ), r t := by
    rw [← integral_const_mul]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have := (expRem_bounds n (t ^ 3 / 12) (by positivity)).1
    simp only [hr]
    rw [show (-1) ^ n * (t ^ (-1 / 2 : ℝ) * Real.exp (x * t) * expRem n (t ^ 3 / 12)) =
      t ^ (-1 / 2 : ℝ) * Real.exp (x * t) * ((-1) ^ n * expRem n (t ^ 3 / 12)) by ring]
    positivity
  have hr2 : (-1) ^ n * ∫ t in Ioi (0 : ℝ), r t ≤ 1 / (12 ^ n * (n ! : ℝ)) *
      ((1 / -x) ^ ((3 * n : ℝ) + 1 / 2) * Real.Gamma ((3 * n : ℝ) + 1 / 2)) := by
    rw [← integral_const_mul, ← integral_rpow_mul_exp_mul (by positivity) hx,
      ← integral_const_mul]
    refine setIntegral_mono_on (hr_int.const_mul _)
      ((integrableOn_rpow_mul_exp_mul (hexp n) hx).const_mul _) measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have hb := (expRem_bounds n (t ^ 3 / 12) (by positivity)).2
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc (-1) ^ n * r t
        = t ^ (-1 / 2 : ℝ) * Real.exp (x * t) * ((-1) ^ n * expRem n (t ^ 3 / 12)) := by
          simp only [hr]; ring
      _ ≤ t ^ (-1 / 2 : ℝ) * Real.exp (x * t) * ((t ^ 3 / 12) ^ n / (n ! : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 / (12 ^ n * (n ! : ℝ)) * (t ^ ((3 * n : ℝ) + 1 / 2 - 1) * Real.exp (x * t)) := by
          rw [show t ^ (-1 / 2 : ℝ) * Real.exp (x * t) * ((t ^ 3 / 12) ^ n / (n ! : ℝ)) =
            (t ^ (-1 / 2 : ℝ) * (t ^ 3 / 12) ^ n) * Real.exp (x * t) / (n ! : ℝ) by ring,
            rpow_neg_half_mul_cube_pow ht0 n]
          field_simp
  have hS : 1 / (π * Real.sqrt (-x)) * ∑ k ∈ range n, airyMCoeff k / x ^ (3 * k) =
      1 / (π * Real.sqrt π) * ∑ k ∈ range n, ∫ t in Ioi (0 : ℝ), g k t := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hg_val, airyM_term_eq hx]
  rw [airyM_sq_eq_integral, hJ, hS, ← airyM_term_eq_abs hx n]
  have hc := airy_c_pos
  constructor
  · rw [show (-1) ^ n * (1 / (π * Real.sqrt π) * ((∑ k ∈ range n, ∫ t in Ioi (0 : ℝ), g k t) +
        ∫ t in Ioi (0 : ℝ), r t) - 1 / (π * Real.sqrt π) *
        ∑ k ∈ range n, ∫ t in Ioi (0 : ℝ), g k t) =
        1 / (π * Real.sqrt π) * ((-1) ^ n * ∫ t in Ioi (0 : ℝ), r t) by ring]
    positivity
  · rw [show (-1) ^ n * (1 / (π * Real.sqrt π) * ((∑ k ∈ range n, ∫ t in Ioi (0 : ℝ), g k t) +
        ∫ t in Ioi (0 : ℝ), r t) - 1 / (π * Real.sqrt π) *
        ∑ k ∈ range n, ∫ t in Ioi (0 : ℝ), g k t) =
        1 / (π * Real.sqrt π) * ((-1) ^ n * ∫ t in Ioi (0 : ℝ), r t) by ring]
    exact mul_le_mul_of_nonneg_left hr2 hc.le

end Azurite.DLMF
