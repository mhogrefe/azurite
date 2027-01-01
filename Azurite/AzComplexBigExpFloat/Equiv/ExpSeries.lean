/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ExpSeries
public import Azurite.AzComplexBigExpFloat.Equiv.Lift
public import Azurite.AzBigExpFloat.Equiv.EnclWidth
public import Azurite.AzBigExpFloat.Equiv.PowBracket
public import Azurite.AzNat.Equiv.Combinatorics.Binomial
public import Azurite.AzNat.Equiv.Combinatorics.RisingFallingFactorial
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Correctness of the enclosure of the exponential series

`expSeriesEncl_spec`: for finite `a`, `b` with `|a + ib| ≤ 2^g`, `g ≤ −1`, and `w ≥ 1`,
`expSeriesEncl im start a b g w` encloses `expRest im start (a + ib)`, the real or imaginary part of
`e^z` minus its terms of degree below `start` (`start ≥ 1`), and its width is at most
`(60 |v| + 64) 2^(−w)` for the enclosed value `v`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open scoped Nat

/-- The real part of `c`, or its imaginary part when `im`. -/
noncomputable def cPart (im : Bool) (c : ℂ) : ℝ := if im then c.im else c.re

theorem cPart_add (im : Bool) (a b : ℂ) : cPart im (a + b) = cPart im a + cPart im b := by
  cases im <;> simp [cPart]

theorem cPart_sub (im : Bool) (a b : ℂ) : cPart im (a - b) = cPart im a - cPart im b := by
  cases im <;> simp [cPart]

theorem cPart_sum (im : Bool) {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    cPart im (∑ i ∈ s, f i) = ∑ i ∈ s, cPart im (f i) := by
  cases im <;> simp [cPart]

theorem cPart_ofReal_mul (im : Bool) (r : ℝ) (c : ℂ) : cPart im ((r : ℂ) * c) = r * cPart im c := by
  cases im <;> simp [cPart]

theorem abs_cPart_le (im : Bool) (c : ℂ) : |cPart im c| ≤ ‖c‖ := by
  cases im
  · exact Complex.abs_re_le_norm c
  · exact Complex.abs_im_le_norm c

theorem iPowPart_eq (im : Bool) (j : ℕ) : ((iPowPart im j : ℤ) : ℝ) = cPart im (Complex.I ^ j) := by
  have h : Complex.I ^ j = Complex.I ^ (j % 4) := by
    conv_lhs => rw [← Nat.div_add_mod j 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h4 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  rw [h]
  unfold iPowPart
  generalize j % 4 = r at h4
  interval_cases r <;> cases im <;> simp [cPart, h3]

theorem fval_exactPowNat {x : AzBigExpFloat} (hx : x.isFinite = true) (n : ℕ) :
    (exactPowNat x n).toVal = some ((fval x ^ n : ℝ) : EReal) := by
  induction n with
  | zero => rw [pow_zero]; exact toVal_one'
  | succ n ih =>
    rw [exactPowNat, toVal_exactMul, ih, toVal_of_isFinite hx, Option.bind_some, Option.bind_some,
      Spec.mul_coe_coe, pow_succ]

theorem toVal_exactMul_coe {x y : AzBigExpFloat} {a b : ℝ} (hx : x.toVal = some (a : EReal))
    (hy : y.toVal = some (b : EReal)) : (exactMul x y).toVal = some ((a * b : ℝ) : EReal) := by
  rw [toVal_exactMul, hx, hy, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]

theorem toVal_neg_of_coe {x : AzBigExpFloat} {a : ℝ} (hx : x.toVal = some (a : EReal)) :
    (-x).toVal = some ((-a : ℝ) : EReal) := by
  rw [toVal_neg, hx, Option.map_some, EReal.coe_neg]

variable {a b : AzBigExpFloat}

theorem toVal_expSeriesTerm (im : Bool) {N n : ℕ} (hn : n ≤ N) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (j : ℕ) :
    (expSeriesTerm im N a b n j).toVal = some (((N ! : ℝ) / n ! * (n.choose j *
      (fval a ^ (n - j) * fval b ^ j) * cPart im (Complex.I ^ j)) : ℝ) : EReal) := by
  rw [← iPowPart_eq]
  unfold expSeriesTerm
  have hc : (ofAzNat (AzNat.factorialQuotient N n * AzNat.binomial (AzNat.ofNat n) j)).toVal
      = some (((N ! : ℝ) / n ! * n.choose j : ℝ) : EReal) := by
    rw [toVal_ofAzNat, AzNat.toNat_mul, AzNat.toNat_factorialQuotient N n hn, AzNat.toNat_binomial,
      AzNat.toNat_ofNat, Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hn)
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  have ht := toVal_exactMul_coe hc
    (toVal_exactMul_coe (fval_exactPowNat ha (n - j)) (fval_exactPowNat hb j))
  have hval : iPowPart im j = 0 ∨ iPowPart im j = 1 ∨ iPowPart im j = -1 := by
    unfold iPowPart; split <;> simp
  rcases hval with h | h | h
  · rw [h, ite_eq_left rfl, toVal_zero]; simp
  · rw [h, ite_eq_right one_ne_zero, ite_eq_right (by norm_num)]
    rw [ht]; congr 2; push_cast; ring
  · rw [h, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    rw [toVal_neg_of_coe ht]; congr 2; push_cast; ring

/-- `P((x + iy)ⁿ) = Σ_j C(n, j) x^(n−j) yʲ P(iʲ)`. -/
theorem cPart_pow (im : Bool) (x y : ℝ) (n : ℕ) :
    cPart im (((x : ℂ) + y * Complex.I) ^ n)
      = ∑ j ∈ range (n + 1), n.choose j * (x ^ (n - j) * y ^ j) * cPart im (Complex.I ^ j) := by
  rw [add_comm, add_pow, cPart_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← cPart_ofReal_mul]
  congr 1
  push_cast
  ring

theorem realSum_append (l l' : List AzBigExpFloat) :
    realSum (l ++ l') = realSum l + realSum l' := by
  simp [realSum]

theorem realSum_map_range (f : ℕ → AzBigExpFloat) (n : ℕ) :
    realSum ((List.range n).map f) = ∑ i ∈ range n, fval (f i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, realSum_append, ih, sum_range_succ]; simp [realSum]

theorem realSum_flatMap_range (f : ℕ → List AzBigExpFloat) (n : ℕ) :
    realSum ((List.range n).flatMap f) = ∑ i ∈ range n, realSum (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, realSum_append, ih, sum_range_succ]; simp

/-- The value of the list of terms: `N! Σ P(zⁿ)/n!` over the degrees `start ≤ n < start + M`. -/
theorem realSum_expSeriesTerms (im : Bool) (start M : ℕ) (ha : a.isFinite = true)
    (hb : b.isFinite = true) :
    realSum (expSeriesTerms im start M a b) = ((start + M - 1)! : ℝ) *
      ∑ i ∈ range M, cPart im (((fval a : ℂ) + fval b * Complex.I) ^ (start + i)) / (start + i)! := by
  unfold expSeriesTerms
  rw [realSum_flatMap_range, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : start + i ≤ start + M - 1 := by have := mem_range.mp hi; omega
  rw [realSum_map_range, cPart_pow, sum_div, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fval_of_toVal_coe (toVal_expSeriesTerm im hi' ha hb j)]
  ring

theorem isFinite_expSeriesTerms (im : Bool) (start M : ℕ) (ha : a.isFinite = true)
    (hb : b.isFinite = true) : ∀ x ∈ expSeriesTerms im start M a b, x.isFinite = true := by
  intro x hx
  unfold expSeriesTerms at hx
  obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hi
  exact isFinite_of_toVal_coe (toVal_expSeriesTerm im (by omega) ha hb j)

theorem Spec.sum_of_isFinite {l : List AzBigExpFloat} (h : ∀ x ∈ l, x.isFinite = true) :
    Spec.sum l = some ((realSum l : ℝ) : EReal) := by
  rw [Spec.sum_eq]
  have h1 : l.any isNaN = false := List.any_eq_false.mpr fun x hx => by
    have := h x hx; cases x <;> simp_all [isFinite, isNaN]
  have h2 : ∀ s, (l.any fun x => x == infinity s) = false := fun s =>
    List.any_eq_false.mpr fun x hx => by
      have := h x hx; cases x <;> simp_all [isFinite]
  rw [h1, h2, h2]
  simp

/-- `P(e^z)` minus its terms of degree below `start`. -/
noncomputable def expRest (im : Bool) (start : ℕ) (z : ℂ) : ℝ :=
  cPart im (Complex.exp z) - ∑ n ∈ range start, cPart im (z ^ n) / n !

/-- The tail of the series after the degrees below `n ≥ 2`. -/
theorem abs_expRest_tail (im : Bool) {z : ℂ} {t : ℝ} (hz : ‖z‖ ≤ t) (ht : t ≤ 1) (start M : ℕ)
    (hM : 2 ≤ start + M) :
    |expRest im start z - ∑ i ∈ range M, cPart im (z ^ (start + i)) / (start + i)!|
      ≤ t ^ (start + M) := by
  have h := Complex.exp_bound (hz.trans ht) (n := start + M) (by omega)
  have hdiv : ∀ n : ℕ, cPart im (z ^ n) / n ! = cPart im (z ^ n / (n ! : ℂ)) := fun n => by
    rw [div_eq_inv_mul, div_eq_inv_mul, ← cPart_ofReal_mul]; push_cast; rfl
  have e : expRest im start z - ∑ i ∈ range M, cPart im (z ^ (start + i)) / (start + i)!
      = cPart im (Complex.exp z - ∑ m ∈ range (start + M), z ^ m / (m ! : ℂ)) := by
    rw [cPart_sub, cPart_sum, sum_range_add, expRest, sub_sub]
    simp only [hdiv]
  rw [e]
  refine (abs_cPart_le _ _).trans (h.trans ?_)
  set n := start + M
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hM
  have hf : (2 : ℝ) ≤ n ! := by exact_mod_cast (Nat.factorial_le hM : 2 ! ≤ n !)
  have hc : ((n.succ : ℝ)) * ((n ! : ℝ) * n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    push_cast
    nlinarith
  calc ‖z‖ ^ n * ((n.succ : ℝ) * ((n ! : ℝ) * n)⁻¹) ≤ ‖z‖ ^ n * 1 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ t ^ n := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hz n

/-- The derivative of the exponential without its first `k + 1` terms is the one without `k` terms. -/
theorem hasDerivAt_exp_sub_sum (k : ℕ) (w : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp w - ∑ m ∈ range (k + 1), w ^ m / (m ! : ℂ))
      (Complex.exp w - ∑ m ∈ range k, w ^ m / (m ! : ℂ)) w := by
  refine (Complex.hasDerivAt_exp w).sub ?_
  induction k with
  | zero => simpa using hasDerivAt_const w (1 : ℂ)
  | succ k ih =>
    have h := (hasDerivAt_pow (k + 1) w).div_const ((k + 1)! : ℂ)
    have e : ((k + 1 : ℕ) : ℂ) * w ^ (k + 1 - 1) / ((k + 1)! : ℂ) = w ^ k / (k ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      push_cast at h1 ⊢
      rw [mul_div_mul_left _ _ h1]
    rw [e] at h
    have h2 := ih.add h
    rw [← sum_range_succ] at h2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    show ∑ m ∈ range (k + 1 + 1), v ^ m / (m ! : ℂ) = _
    rw [sum_range_succ]
    rfl

/-- **The tail of the imaginary part has a factor `b`.** -/
theorem abs_im_exp_tail {x y t : ℝ} (hz : ‖(x : ℂ) + y * Complex.I‖ ≤ t) (ht : t ≤ 1) {k : ℕ}
    (hk : 2 ≤ k) :
    |(Complex.exp ((x : ℂ) + y * Complex.I)
      - ∑ m ∈ range (k + 1), ((x : ℂ) + y * Complex.I) ^ m / (m ! : ℂ)).im| ≤ |y| * t ^ k := by
  set z := (x : ℂ) + y * Complex.I with hzd
  set E : ℂ → ℂ := fun w => Complex.exp w - ∑ m ∈ range (k + 1), w ^ m / (m ! : ℂ) with hE
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hz
  have hx : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) t := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ hz
    have := Complex.abs_re_le_norm z
    simpa [hzd] using this
  have hz' : z ∈ Metric.closedBall (0 : ℂ) t := mem_closedBall_zero_iff.mpr hz
  have hb : ∀ w ∈ Metric.closedBall (0 : ℂ) t,
      ‖Complex.exp w - ∑ m ∈ range k, w ^ m / (m ! : ℂ)‖ ≤ t ^ k := fun w hw => by
    have hw' : ‖w‖ ≤ t := mem_closedBall_zero_iff.mp hw
    have h := Complex.exp_bound (hw'.trans ht) (n := k) (by omega)
    refine h.trans ?_
    have h1 : ((k.succ : ℕ) : ℝ) * ((k ! : ℝ) * k)⁻¹ ≤ 1 := by
      have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hf : (2 : ℝ) ≤ k ! := by exact_mod_cast (Nat.factorial_le hk)
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      push_cast
      nlinarith
    calc ‖w‖ ^ k * (((k.succ : ℕ) : ℝ) * ((k ! : ℝ) * k)⁻¹) ≤ ‖w‖ ^ k * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ t ^ k := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hw' _
  have hmv := (convex_closedBall (0 : ℂ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hasDerivAt_exp_sub_sum k w).hasDerivWithinAt) hb hx hz'
  have hreal : (E x).im = 0 := by
    have : E x = ((Real.exp x - ∑ m ∈ range (k + 1), x ^ m / (m ! : ℝ) : ℝ) : ℂ) := by
      rw [hE]; push_cast; rfl
    rw [this, Complex.ofReal_im]
  have hd : ‖z - (x : ℂ)‖ = |y| := by
    rw [hzd, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hd, mul_comm] at hmv
  have him : (E z).im = (E z - E x).im := by
    rw [Complex.sub_im (E z) (E x), hreal, sub_zero]
  calc |(E z).im| = |(E z - E x).im| := by rw [← him]
    _ ≤ ‖E z - E x‖ := Complex.abs_im_le_norm _
    _ ≤ |y| * t ^ k := hmv

theorem expSeriesCount_tail {g : AzInt} (hg : g.toInt ≤ -1) (start w : ℕ) :
    ((2 : ℝ) ^ g.toInt) ^ (start + expSeriesCount g w) ≤ (1 / 2 : ℝ) ^ w := by
  have hm1 : 1 ≤ negExpNat g ∧ (negExpNat g : ℤ) ≤ -g.toInt := by
    have habs : (g.abs.toNat : ℤ) = -g.toInt := by
      have := AzInt.toNat_abs g
      omega
    unfold negExpNat
    rw [min_def]
    split_ifs with h
    · omega
    · have h' := (AzNat.lt_iff_toNat_lt _ _).mp (not_le.mp h)
      rw [AzNat.toNat_ofNat] at h' ⊢
      omega
  set m := negExpNat g with hm
  have h1 : (2 : ℝ) ^ g.toInt ≤ (1 / 2 : ℝ) ^ m := by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
  rw [← pow_mul]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have h2 := Nat.lt_div_mul_add (a := w) (b := m) hm1.1
  unfold expSeriesCount
  rw [← hm]
  nlinarith [Nat.zero_le start]

/-- The error propagation of `expSeriesEncl`: sum, division by `F`, widening by `T`. -/
theorem expSeries_arith {F u T v s s₁ s₂ q₁ q₂ r₁ r₂ : ℝ} (hF0 : 0 < F) (hu0 : 0 < u)
    (hu1 : u ≤ 1 / 2) (hT0 : 0 < T) (hTu : T ≤ u) (ht1 : -T ≤ v - s) (ht2 : v - s ≤ T)
    (h1a : s₁ ≤ F * s) (h1b : F * s ≤ s₁ + 2 * (F * |s|) * u)
    (h2a : F * s ≤ s₂) (h2b : s₂ ≤ F * s + 2 * (F * |s|) * u)
    (h3a : q₁ ≤ s₁ / F) (h3b : s₁ / F ≤ q₁ + 2 * |s₁ / F| * u)
    (h4a : s₂ / F ≤ q₂) (h4b : q₂ ≤ s₂ / F + 2 * |s₂ / F| * u)
    (h5a : r₁ ≤ q₁ - T) (h5b : q₁ - T ≤ r₁ + 2 * |q₁ - T| * u)
    (h6a : q₂ + T ≤ r₂) (h6b : r₂ ≤ q₂ + T + 2 * |q₂ + T| * u) :
    r₁ ≤ v ∧ v ≤ r₂ ∧ r₂ - r₁ ≤ (60 * |v| + 64) * u := by
  -- divide the first pair by `F`
  have k1 : s₁ / F ≤ s := by rw [div_le_iff₀ hF0]; linarith
  have k2 : s ≤ s₁ / F + 2 * |s| * u := by
    have : F * s / F ≤ (s₁ + 2 * (F * |s|) * u) / F := div_le_div_of_nonneg_right h1b hF0.le
    have e1 : F * s / F = s := by field_simp
    have e2 : (s₁ + 2 * (F * |s|) * u) / F = s₁ / F + 2 * |s| * u := by field_simp
    rwa [e1, e2] at this
  have k3 : s ≤ s₂ / F := by rw [le_div_iff₀ hF0]; linarith
  have k4 : s₂ / F ≤ s + 2 * |s| * u := by
    have : s₂ / F ≤ (F * s + 2 * (F * |s|) * u) / F := div_le_div_of_nonneg_right h2b hF0.le
    have e2 : (F * s + 2 * (F * |s|) * u) / F = s + 2 * |s| * u := by field_simp
    rwa [e2] at this
  have hσ0 : 0 ≤ |s| := abs_nonneg _
  have σ1 := neg_abs_le s
  have σ2 := le_abs_self s
  have hσv : |s| ≤ |v| + u := by
    have e : s = v - (v - s) := by ring
    have h1 : |s| ≤ |v| + |v - s| := by conv_lhs => rw [e]
                                        exact abs_sub _ _
    have h2 : |v - s| ≤ T := abs_le.mpr ⟨ht1, ht2⟩
    linarith
  generalize |s| = σ at *
  generalize s₁ / F = a₁ at *
  generalize s₂ / F = a₂ at *
  have hσu : σ * u ≤ σ * (1 / 2) := mul_le_mul_of_nonneg_left hu1 hσ0
  have hσu0 : 0 ≤ σ * u := mul_nonneg hσ0 hu0.le
  have m1 : |a₁| ≤ 2 * σ := abs_le.mpr ⟨by linarith, by linarith⟩
  have m2 : |a₂| ≤ 2 * σ := abs_le.mpr ⟨by linarith, by linarith⟩
  have n1 := mul_le_mul_of_nonneg_right m1 hu0.le
  have n2 := mul_le_mul_of_nonneg_right m2 hu0.le
  have p1 : |q₁ - T| ≤ 4 * σ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have p2 : |q₂ + T| ≤ 4 * σ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have n3 := mul_le_mul_of_nonneg_right p1 hu0.le
  have n4 := mul_le_mul_of_nonneg_right p2 hu0.le
  have hσuv := mul_le_mul_of_nonneg_right hσv hu0.le
  have huu : u * u ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left hu1 hu0.le
  have hvu : 0 ≤ |v| * u := mul_nonneg (abs_nonneg _) hu0.le
  refine ⟨by linarith, by linarith, ?_⟩
  linarith

/-- **The bound of the tail**, for both parts. -/
theorem expSeriesTail_spec (im : Bool) {start : ℕ} (hb : b.isNormal = true) {g : AzInt}
    (hg : g.toInt ≤ -1) (hbg : (expOf b).toInt ≤ g.toInt) {x : ℝ}
    (hz : ‖(x : ℂ) + fval b * Complex.I‖ ≤ (2 : ℝ) ^ g.toInt) (w : ℕ) :
    |expRest im start ((x : ℂ) + fval b * Complex.I) - ∑ i ∈ range (expSeriesCount g w),
      cPart im (((x : ℂ) + fval b * Complex.I) ^ (start + i)) / (start + i)!|
        ≤ (2 : ℝ) ^ (expSeriesTail im b g (start + expSeriesCount g w)).toInt ∧
      (2 : ℝ) ^ (expSeriesTail im b g (start + expSeriesCount g w)).toInt ≤ (1 / 2 : ℝ) ^ w := by
  have hM : 5 ≤ expSeriesCount g w := by unfold expSeriesCount; exact Nat.le_add_left _ _
  have hc := expSeriesCount_tail hg start w
  set M := expSeriesCount g w with hMd
  have ht1 : (2 : ℝ) ^ g.toInt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  cases im with
  | false =>
    have e : (expSeriesTail false b g (start + M)).toInt = g.toInt * ((start + M : ℕ) : ℤ) := by
      unfold expSeriesTail
      rw [ite_eq_right Bool.false_ne_true, AzInt.toInt_mul, AzNat.toInt_toAzInt, AzNat.toNat_ofNat]
    rw [e, zpow_mul, zpow_natCast]
    exact ⟨abs_expRest_tail false hz ht1 start M (by omega), hc⟩
  | true =>
    obtain ⟨k, hk⟩ : ∃ k, start + M = k + 1 := ⟨start + M - 1, by omega⟩
    have e : (expSeriesTail true b g (start + M)).toInt = (expOf b).toInt + g.toInt * (k : ℤ) := by
      unfold expSeriesTail
      rw [ite_eq_left rfl, AzInt.toInt_add, AzInt.toInt_mul, AzNat.toInt_toAzInt, AzNat.toNat_ofNat, hk,
        Nat.add_sub_cancel]
    have hpow : (0 : ℝ) < ((2 : ℝ) ^ g.toInt) ^ k := by positivity
    rw [e, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
    refine ⟨?_, ?_⟩
    · have h := abs_im_exp_tail hz ht1 (k := k) (by omega)
      have hdiv : ∀ z : ℂ, ∀ n : ℕ, cPart true (z ^ n) / n ! = cPart true (z ^ n / (n ! : ℂ)) :=
        fun z n => by rw [div_eq_inv_mul, div_eq_inv_mul, ← cPart_ofReal_mul]; push_cast; rfl
      have e2 : expRest true start ((x : ℂ) + fval b * Complex.I) - ∑ i ∈ range M,
          cPart true (((x : ℂ) + fval b * Complex.I) ^ (start + i)) / (start + i)!
          = (Complex.exp ((x : ℂ) + fval b * Complex.I)
            - ∑ m ∈ range (k + 1), ((x : ℂ) + fval b * Complex.I) ^ m / (m ! : ℂ)).im := by
        rw [← hk, show ∀ c : ℂ, c.im = cPart true c from fun c => by simp [cPart], cPart_sub, cPart_sum,
          sum_range_add, expRest, sub_sub]
        simp only [hdiv]
      rw [e2]
      exact h.trans (mul_le_mul_of_nonneg_right (abs_fval_bounds hb).2.le hpow.le)
    · refine le_trans ?_ hc
      rw [hk, pow_succ']
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hbg) hpow.le

/-- **The enclosure of the series.** -/
theorem expSeriesEncl_spec (im : Bool) {start : ℕ} (ha : a.isFinite = true) (hbn : b.isNormal = true)
    {g : AzInt} (hg : g.toInt ≤ -1) (hbg : (expOf b).toInt ≤ g.toInt)
    (hz : ‖(fval a : ℂ) + fval b * Complex.I‖ ≤ (2 : ℝ) ^ g.toInt) {t : AzBigExpFloat}
    (htf : t.isFinite = true) {w : ℕ} (hw : 1 ≤ w) :
    AEncl (expSeriesEncl im start a b g t w)
      (expRest im start ((fval a : ℂ) + fval b * Complex.I) - fval t)
      ((60 * |expRest im start ((fval a : ℂ) + fval b * Complex.I) - fval t| + 64)
        * (1 / 2 : ℝ) ^ w) := by
  have : NeZero w := ⟨by omega⟩
  have hb := ((isNormal_iff_isFinite_ne_zero b).mp hbn).1
  obtain ⟨htl, hTu⟩ := expSeriesTail_spec im (start := start) hbn hg hbg hz w
  set z := (fval a : ℂ) + fval b * Complex.I with hzdef
  set v := expRest im start z - fval t with hv
  set M := expSeriesCount g w with hM
  set u := (1 / 2 : ℝ) ^ w with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    calc u ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      _ = 1 / 2 := pow_one _
  have hM2 : 2 ≤ start + M := by
    rw [hM]; unfold expSeriesCount; generalize w / negExpNat g = k; omega
  set F : ℝ := ((start + M - 1)! : ℝ) with hF
  have hF0 : 0 < F := by positivity
  set s := ∑ i ∈ range M, cPart im (z ^ (start + i)) / (start + i)! - fval t with hs
  set T := (2 : ℝ) ^ (expSeriesTail im b g (start + M)).toInt with hT
  have hT0 : 0 < T := by positivity
  have htail : |v - s| ≤ T := by
    rw [hv, hs, sub_sub_sub_cancel_right]
    exact htl
  obtain ⟨ht1', ht2'⟩ := abs_le.mp htail
  -- the values of the ingredients
  have hFv : (ofAzNat (AzNat.factorial (start + M - 1))).toVal = some (F : EReal) := by
    rw [toVal_ofAzNat, AzNat.toNat_factorial]
  have hFt := toVal_neg_of_coe (toVal_exactMul_coe hFv (toVal_of_isFinite htf))
  unfold expSeriesEncl
  dsimp only
  rw [← hM]
  generalize hLdef : -exactMul (ofAzNat (AzNat.factorial (start + M - 1))) t ::
    expSeriesTerms im start M a b = L
  have hL : ∀ mode, sumPrecRound L w mode = roundVal w mode (some ((F * s : ℝ) : EReal)) :=
    fun mode => by
    have hfin : ∀ x ∈ L, x.isFinite = true := fun x hx => by
      rw [← hLdef] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact isFinite_of_toVal_coe hFt
      · exact isFinite_expSeriesTerms im start M ha hb x hx
    have hsum : realSum L = F * s := by
      rw [← hLdef, realSum_cons, fval_of_toVal_coe hFt, realSum_expSeriesTerms im start M ha hb, hs]
      ring
    rw [sumPrecRound_eq, Spec.sum_of_isFinite hfin, hsum]
  generalize ofAzNat (AzNat.factorial (start + M - 1)) = Ff at hFv
  have hTv : (powerOf2 (expSeriesTail im b g (start + M))).toVal = some (T : EReal) := by
    rw [toVal_powerOf2]
  obtain ⟨s₁, hs₁, h1a, h1b⟩ := roundVal_floor_abs w (F * s)
  obtain ⟨s₂, hs₂, h2a, h2b⟩ := roundVal_ceiling_abs w (F * s)
  rw [← hL] at hs₁ hs₂
  obtain ⟨q₁, hq₁, h3a, h3b⟩ := divFloor_abs hs₁ hFv hF0.ne' w
  obtain ⟨q₂, hq₂, h4a, h4b⟩ := divCeiling_abs hs₂ hFv hF0.ne' w
  obtain ⟨r₁, hr₁, h5a, h5b⟩ := subFloor_abs hq₁ hTv w
  obtain ⟨r₂, hr₂, h6a, h6b⟩ := addCeiling_abs hq₂ hTv w
  rw [← hu] at h1b h2b h3b h4b h5b h6b
  have hFs : |F * s| = F * |s| := by rw [abs_mul, abs_of_pos hF0]
  rw [hFs] at h1b h2b
  obtain ⟨c1, c2, c3⟩ := expSeries_arith hF0 hu0 hu1 hT0 hTu ht1' ht2' h1a h1b h2a h2b h3a h3b h4a
    h4b h5a h5b h6a h6b
  exact ⟨r₁, r₂, hr₁, hr₂, c1, c2, c3⟩

end Azurite.AzBigExpFloat
