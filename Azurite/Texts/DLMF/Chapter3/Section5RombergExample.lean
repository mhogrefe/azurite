/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter3.Section5Romberg
public import Azurite.Texts.DLMF.Chapter3.Section5ComplexGaussExampleTable

@[expose] public section

/-!
# DLMF §3.5(iii): the Example of Romberg integration, 3.5.14

`∫₀^∞e^{−pt}J₀(t)dt = 1/√(p² + 1)` (`dlmf_3_5_14`). "… is computed with `p = 1` on the interval `[0, 30]`. Using (3.5.10) with
`h = 30/4 = 7.5` we obtain `G₇(h)` with 14 correct digits. About `2⁹ = 512` function evaluations are needed": `dlmf_3_5_iii_example`,
`G₇(7.5)` and `1/√2 = 0.70710 67811 86547…` both lie in `(0.70710 67811 8654, 0.70710 67811 8655)`, and `G₇(7.5)` is a combination of the 513
values of the integrand at `30k/512` (`dlmf_3_5_iii_example_evals`).

The 513 values are enclosed exactly: `J₀(15k/256)` by 65 terms of its power series over a common denominator (Horner's rule in `ℤ`,
`hor`), `e^{−15k/256}` by a rounded recurrence with 90 bits (`expE`). The sums are evaluated by the kernel.
-/

open Finset MeasureTheory
open scoped Nat

namespace Azurite.DLMF

/-- **DLMF 3.5.14**: `∫₀^∞e^{−pt}J₀(t)dt = 1/√(p² + 1)`, `ℜp > 0`. -/
theorem dlmf_3_5_14 {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(p * t)) * (besselJ0 t : ℂ) = (p ^ 2 + 1) ^ (-(1 / 2 : ℂ)) := by
  have h := laplace_besselJ0 hp
  rw [lapG] at h
  rw [← h, laplace]

/-! ### Exact values of `J₀` -/

/-- Horner's rule for `∑_{i≤j}(−a/D)^i/i!²`: `(numerator, denominator)`. -/
def hor (a D : ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | j + 1, p => hor a D j (D * (j + 1) ^ 2 * p.2 - a * p.1, D * (j + 1) ^ 2 * p.2)

theorem hor_snd_eq (a a' D : ℤ) (j : ℕ) : ∀ p p' : ℤ × ℤ, p.2 = p'.2 → (hor a D j p).2 = (hor a' D j p').2 := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun p p' h => ih _ _ (by simp only [h])

theorem hor_snd_pos {D : ℤ} (hD : 0 < D) (a : ℤ) (j : ℕ) : ∀ p : ℤ × ℤ, 0 < p.2 → 0 < (hor a D j p).2 := by
  induction j with
  | zero => exact fun _ h => h
  | succ j ih => exact fun p h => ih _ (by simp only; positivity)

theorem hor_spec {D : ℤ} (hD : 0 < D) (a : ℤ) (j : ℕ) : ∀ p : ℤ × ℤ, 0 < p.2 →
    ((hor a D j p).1 : ℝ) / (hor a D j p).2 = ∑ i ∈ range j, (-((a : ℝ) / D)) ^ i / (i ! : ℝ) ^ 2 +
      (-((a : ℝ) / D)) ^ j / (j ! : ℝ) ^ 2 * (p.1 / p.2) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  induction j with
  | zero => intro p _; simp [hor]
  | succ j ih =>
    intro p hp
    have hp' : (0 : ℝ) < p.2 := by exact_mod_cast hp
    rw [hor, ih _ (by simp only; positivity), sum_range_succ, add_assoc]
    congr 1
    have hf : (0 : ℝ) < (j ! : ℝ) := by positivity
    rw [Nat.factorial_succ, pow_succ (-((a : ℝ) / D)) j]
    push_cast
    field_simp
    ring

/-- `J₀(t)` for `0 ≤ t ≤ 30`, `(t/2)² = a/D`, by 65 terms. -/
theorem abs_besselJ0_sub_hor_le {t : ℝ} {a D : ℤ} (hD : 0 < D) (ha : (t / 2) ^ 2 = a / D) (h15 : (t / 2) ^ 2 ≤ 225) :
    |besselJ0 t - (hor a D 64 (1, 1)).1 / (hor a D 64 (1, 1)).2| ≤ 1 / 10 ^ 28 := by
  set c : ℕ → ℝ := fun j => BZ.besselCoeff 0 j * (t / 2) ^ (2 * j + 0) with hc
  have hsum : Summable c := BZ.summable_besselJNat_term 0 t
  have hcv (j : ℕ) : c j = (-((a : ℝ) / D)) ^ j / (j ! : ℝ) ^ 2 := by
    rw [← ha]
    simp only [hc, BZ.besselCoeff, zero_add, add_zero]
    rw [pow_mul, neg_pow ((t / 2) ^ 2)]; ring
  have hr : ∀ j, 65 ≤ j → |c (j + 1)| ≤ |c j| / 2 := fun j hj => by
    simp only [hc]
    rw [besselCoeff_succ_term]
    set A := BZ.besselCoeff 0 j * (t / 2) ^ (2 * j + 0)
    have hj0 : (65 : ℝ) ≤ j := by exact_mod_cast hj
    have hj' : (66 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (t / 2)), abs_of_pos (by positivity : (0 : ℝ) < ((j : ℝ) + 1) ^ 2),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (t / 2) ^ 2 * 2 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    calc |A| * (t / 2) ^ 2 * 2 = |A| * ((t / 2) ^ 2 * 2) := by ring
      _ ≤ _ := by gcongr
  have htail := abs_tsum_sub_sum_le hsum hr
  have hs : ((hor a D 64 (1, 1)).1 : ℝ) / (hor a D 64 (1, 1)).2 = ∑ j ∈ range 65, c j := by
    rw [hor_spec hD a 64 (1, 1) one_pos, sum_range_succ _ 64]
    simp only [hcv, Int.cast_one, div_one, mul_one]
  rw [hs]
  refine (show |besselJ0 t - ∑ j ∈ range 65, c j| ≤ _ from htail).trans ?_
  rw [hcv, ← ha, abs_div, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg (t / 2)), abs_of_pos (by positivity)]
  calc 2 * (((t / 2) ^ 2) ^ 65 / ((65)! : ℝ) ^ 2) ≤ 2 * ((225 : ℝ) ^ 65 / ((65)! : ℝ) ^ 2) := by gcongr
    _ ≤ 1 / 10 ^ 28 := by rw [show ((65)! : ℝ) = ((65)! : ℕ) from rfl]; norm_num [Nat.factorial]

/-! ### `e^{−15k/256}` -/

/-- `⌊2⁹⁰e^{−15/256}⌋`. -/
def expE : ℕ := 1167488650781742664507607227

/-- `2⁹⁰e^{−15k/256}`, rounded down at each step. -/
def expSeq : ℕ → ℕ
  | 0 => 2 ^ 90
  | k + 1 => expSeq k * expE / 2 ^ 90

theorem abs_expE_sub_le : |(expE : ℝ) / 2 ^ 90 - Real.exp (-(15 / 256))| ≤ 1 / 2 ^ 90 := by
  have h := Real.exp_bound (x := -(15 / 256)) (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num) (n := 16) (by norm_num)
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 256)] at h
  have h2 : |(expE : ℝ) / 2 ^ 90 - ∑ m ∈ range 16, (-(15 / 256) : ℝ) ^ m / (m ! : ℝ)| ≤ 999 / 1000 / 2 ^ 90 := by
    simp only [sum_range_succ, range_zero, sum_empty, expE]
    rw [abs_le]; constructor <;> norm_num [Nat.factorial]
  have h3 : (15 / 256 : ℝ) ^ 16 * ((Nat.succ 16 : ℕ) / (((16)! : ℕ) * (16 : ℕ) : ℝ)) ≤ 1 / 1000 / 2 ^ 90 := by norm_num [Nat.factorial]
  rw [abs_sub_comm] at h
  calc _ ≤ _ := abs_sub_le _ (∑ m ∈ range 16, (-(15 / 256) : ℝ) ^ m / (m ! : ℝ)) _
    _ ≤ 999 / 1000 / 2 ^ 90 + 1 / 1000 / 2 ^ 90 := add_le_add h2 (h.trans h3)
    _ = _ := by ring

theorem abs_expSeq_sub_le (k : ℕ) : |(expSeq k : ℝ) / 2 ^ 90 - Real.exp (-(15 / 256 * (k : ℝ)))| ≤ 2 * (k : ℝ) / 2 ^ 90 := by
  induction k with
  | zero => simp only [expSeq]; norm_num
  | succ k ih =>
    set x := (expSeq k : ℝ) / 2 ^ 90
    set y := (expE : ℝ) / 2 ^ 90 with hy
    set e := Real.exp (-(15 / 256))
    set f := Real.exp (-(15 / 256 * (k : ℝ)))
    have hE : Real.exp (-(15 / 256 * ((k + 1 : ℕ) : ℝ))) = f * e := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := by rw [hy, expE]; norm_num
    have hf0 : 0 < f := Real.exp_pos _
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hf1 : f ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hfl : |(expSeq (k + 1) : ℝ) / 2 ^ 90 - x * y| ≤ 1 / 2 ^ 90 := by
      have h1 : expSeq (k + 1) * 2 ^ 90 ≤ expSeq k * expE := Nat.div_mul_le_self _ _
      have h2 : expSeq k * expE < (expSeq (k + 1) + 1) * 2 ^ 90 := by
        have := Nat.lt_div_mul_add (a := expSeq k * expE) (b := 2 ^ 90) (by positivity)
        rw [add_mul, one_mul]; exact this
      have h1' : (expSeq (k + 1) : ℝ) * 2 ^ 90 ≤ expSeq k * expE := by exact_mod_cast h1
      have h2' : (expSeq k : ℝ) * expE < (expSeq (k + 1) + 1) * 2 ^ 90 := by exact_mod_cast h2
      have e1 : x * y = (expSeq k : ℝ) * expE / 2 ^ 90 / 2 ^ 90 := by simp only [x, hy]; ring
      rw [e1, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)]
      gcongr
      rw [abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      · rw [sub_le_iff_le_add]
        have : (expSeq (k + 1) : ℝ) ≤ expSeq k * expE / 2 ^ 90 := by rw [le_div_iff₀ (by positivity)]; exact h1'
        linarith
    have h3 : |x * y - f * e| ≤ 2 * (k : ℝ) / 2 ^ 90 + 1 / 2 ^ 90 := by
      have e2 : x * y - f * e = (x - f) * y + f * (y - e) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hy0]; exact (mul_le_of_le_one_right (abs_nonneg _) hy1).trans ih
      · rw [abs_mul, abs_of_pos hf0]; exact (mul_le_of_le_one_left (abs_nonneg _) hf1).trans abs_expE_sub_le
    rw [hE]
    calc _ ≤ _ := abs_sub_le _ (x * y) _
      _ ≤ 1 / 2 ^ 90 + (2 * (k : ℝ) / 2 ^ 90 + 1 / 2 ^ 90) := add_le_add hfl h3
      _ = _ := by push_cast; ring

/-! ### The integrand -/

/-- The integrand `e^{−t}J₀(t)`. -/
noncomputable def romF (t : ℝ) : ℝ := Real.exp (-t) * besselJ0 t

/-- The common denominator. -/
def romDen : ℤ := (hor 0 (2 ^ 18) 64 (1, 1)).2

/-- `2⁹⁰romDen·romF(30k/512)`, approximately. -/
def romV (k : ℕ) : ℤ := (expSeq k : ℤ) * (hor (225 * k ^ 2) (2 ^ 18) 64 (1, 1)).1

theorem romDen_pos : 0 < romDen := hor_snd_pos (by norm_num) 0 64 (1, 1) one_pos

theorem abs_romF_sub_le {k : ℕ} (hk : k ≤ 512) : |romF (15 / 256 * (k : ℝ)) - (romV k : ℝ) / (2 ^ 90 * romDen)| ≤ 1 / 10 ^ 23 := by
  have hk' : (k : ℝ) ≤ 512 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hd : (hor (225 * k ^ 2) (2 ^ 18) 64 (1, 1)).2 = romDen := hor_snd_eq _ _ _ _ _ _ rfl
  have hJ := abs_besselJ0_sub_hor_le (t := 15 / 256 * (k : ℝ)) (a := 225 * k ^ 2) (D := 2 ^ 18) (by norm_num) (by push_cast; ring) (by
    have : 15 / 256 * (k : ℝ) / 2 ≤ 15 := by linarith
    calc (15 / 256 * (k : ℝ) / 2) ^ 2 ≤ 15 ^ 2 := by gcongr
      _ = 225 := by norm_num)
  rw [hd] at hJ
  have hE := abs_expSeq_sub_le k
  set u := Real.exp (-(15 / 256 * (k : ℝ)))
  set v := besselJ0 (15 / 256 * (k : ℝ))
  set v' := ((hor (225 * k ^ 2) (2 ^ 18) 64 (1, 1)).1 : ℝ) / romDen
  set u' := (expSeq k : ℝ) / 2 ^ 90
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hu0 : 0 < u := Real.exp_pos _
  have hv : |v| ≤ 1 := abs_besselJ0_le_one (by positivity)
  have hv' : |v'| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub v' v
    rw [abs_sub_comm v' v] at h1
    have : (1 : ℝ) / 10 ^ 28 ≤ 1 := by norm_num
    linarith
  have e : romF (15 / 256 * (k : ℝ)) - (romV k : ℝ) / (2 ^ 90 * romDen) = u * (v - v') + (u - u') * v' := by
    have : (romV k : ℝ) / (2 ^ 90 * romDen) = u' * v' := by simp only [romV, u', v']; push_cast; rw [div_mul_div_comm]
    rw [this, romF]; ring
  rw [e]
  have h2 : |u - u'| ≤ 1024 / 2 ^ 90 := by
    rw [abs_sub_comm]; refine hE.trans ?_; gcongr; linarith
  calc _ ≤ |u * (v - v')| + |(u - u') * v'| := abs_add_le _ _
    _ ≤ 1 * (1 / 10 ^ 28) + 1024 / 2 ^ 90 * 2 := by rw [abs_mul, abs_mul, abs_of_pos hu0]; gcongr
    _ ≤ 1 / 10 ^ 23 := by norm_num

/-! ### The Romberg table -/

/-- The scheme 3.5.10 from the values `T j = G₀(h/2ʲ)`. -/
def rombT {K : Type*} [Field K] (T : ℕ → K) : ℕ → ℕ → K
  | 0, j => T j
  | k + 1, j => rombT T k (j + 1) + (rombT T k (j + 1) - rombT T k j) / (4 ^ (k + 1) - 1)

theorem rombergG_eq_rombT (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) : ∀ j, rombergG f a b k (n * 2 ^ j) = rombT (fun j => trapezoidSum f a b (n * 2 ^ j)) k j := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro j
    have e : 2 * (n * 2 ^ j) = n * 2 ^ (j + 1) := by rw [pow_succ]; ring
    rw [rombergG, rombT, e, ih, ih]

theorem rombT_cast (T : ℕ → ℚ) (k : ℕ) : ∀ j, ((rombT T k j : ℚ) : ℝ) = rombT (fun j => ((T j : ℚ) : ℝ)) k j := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => intro j; simp only [rombT]; push_cast; rw [ih, ih]

theorem abs_rombT_sub_le {T T' : ℕ → ℝ} {δ : ℝ} {N : ℕ} (h : ∀ j ≤ N, |T j - T' j| ≤ δ) (k : ℕ) :
    ∀ j, j + k ≤ N → |rombT T k j - rombT T' k j| ≤ (5 / 3) ^ k * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  induction k with
  | zero => intro j hj; simpa [rombT] using h j hj
  | succ k ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have h2 := ih j (by omega)
    have hq : (3 : ℝ) ≤ 4 ^ (k + 1) - 1 := by
      have : (4 : ℝ) ^ 1 ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    set q : ℝ := 4 ^ (k + 1) - 1
    set B := (5 / 3 : ℝ) ^ k * δ
    have hB : 0 ≤ B := by positivity
    have e : rombT T (k + 1) j - rombT T' (k + 1) j = (rombT T k (j + 1) - rombT T' k (j + 1)) +
        ((rombT T k (j + 1) - rombT T' k (j + 1)) - (rombT T k j - rombT T' k j)) / q := by simp only [rombT, q]; ring
    rw [e]
    have h3 : |((rombT T k (j + 1) - rombT T' k (j + 1)) - (rombT T k j - rombT T' k j)) / q| ≤ 2 * B / 3 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < q)]
      exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (by linarith)) (by norm_num) hq
    calc _ ≤ B + 2 * B / 3 := (abs_add_le _ _).trans (add_le_add h1 h3)
      _ = _ := by rw [pow_succ]; simp only [B]; ring

/-- The values `romV k, romV (k + 1), …` (`m` of them), from `e = expSeq k`. -/
def romList : ℕ → ℕ → ℕ → List ℤ
  | 0, _, _ => []
  | m + 1, k, e => ((e : ℤ) * (hor (225 * k ^ 2) (2 ^ 18) 64 (1, 1)).1) :: romList m (k + 1) (e * expE / 2 ^ 90)

/-- `∑ V_k` over the multiples `k` of `s`. -/
def strideSum (s : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, v :: l => (if k % s = 0 then v else 0) + strideSum s (k + 1) l

theorem strideSum_romList (s m : ℕ) : ∀ k, strideSum s k (romList m k (expSeq k)) = ∑ i ∈ range m, if (k + i) % s = 0 then romV (k + i) else 0 := by
  induction m with
  | zero => intro k; simp [romList, strideSum]
  | succ m ih =>
    intro k
    rw [romList, strideSum, show expSeq k * expE / 2 ^ 90 = expSeq (k + 1) from rfl, ih, sum_range_succ', add_comm, add_zero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by ring]

theorem sum_stride {s : ℕ} (hs : 0 < s) (n : ℕ) (V : ℕ → ℤ) :
    ∑ i ∈ range (n * s + 1), (if i % s = 0 then V i else 0) = ∑ k ∈ range (n + 1), V (k * s) := by
  rw [← sum_filter]
  refine sum_nbij' (fun i => i / s) (fun k => k * s) (fun i hi => ?_) (fun k hk => ?_) (fun i hi => ?_) (fun k _ => ?_) fun i hi => ?_
  · have h1 := mem_range.1 (mem_filter.1 hi).1
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by rw [mul_comm]; omega)))
  · have h1 := mem_range.1 hk
    exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.mul_le_mul_right s (by omega))), Nat.mul_mod_left k s⟩
  · exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (mem_filter.1 hi).2)
  · exact Nat.mul_div_cancel k hs
  · rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (mem_filter.1 hi).2)]

/-- `G₀(7.5/2ʲ)`, approximately. -/
def romT (l : List ℤ) (j : ℕ) : ℚ :=
  30 * (2 * strideSum (2 ^ (7 - j)) 0 l - l.headD 0 - romV 512) / (4 * 2 ^ j * 2 * 2 ^ 90 * romDen)

theorem abs_trapezoid_romF_sub_le {j : ℕ} (hj : j ≤ 7) :
    |trapezoidSum romF 0 30 (4 * 2 ^ j) - ((romT (romList 513 0 (2 ^ 90)) j : ℚ) : ℝ)| ≤ 45 / 10 ^ 23 := by
  set n := 4 * 2 ^ j with hn
  set s := 2 ^ (7 - j) with hs
  have hns : n * s = 512 := by rw [hn, hs, mul_assoc, ← pow_add, show j + (7 - j) = 7 by omega]; norm_num
  have hs0 : 0 < s := by positivity
  have hn4 : 4 ≤ n := by have : 0 < 2 ^ j := by positivity
                         omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hnsR : (n : ℝ) * s = 512 := by exact_mod_cast hns
  have hD : (0 : ℝ) < romDen := by exact_mod_cast romDen_pos
  set W : ℕ → ℝ := fun k => (romV k : ℝ) / (2 ^ 90 * romDen) with hW
  have hhead : (romList 513 0 (2 ^ 90)).headD 0 = romV 0 := rfl
  have hstr : strideSum s 0 (romList 513 0 (2 ^ 90)) = ∑ k ∈ range (n + 1), romV (k * s) := by
    have := strideSum_romList s 513 0
    rw [show expSeq 0 = 2 ^ 90 from rfl] at this
    rw [this, ← sum_stride hs0 n, hns]
    simp only [zero_add]
  have eT : ((romT (romList 513 0 (2 ^ 90)) j : ℚ) : ℝ) = 30 / n * (∑ k ∈ range (n + 1), W (k * s) - W 0 / 2 - W 512 / 2) := by
    rw [romT, ← hs, hstr, hhead]
    simp only [hW]
    rw [← sum_div, hn]
    push_cast
    field_simp
  have hpt (k : ℕ) (hk : k ≤ n) : |romF (0 + (k : ℝ) * ((30 - 0) / n)) - W (k * s)| ≤ 1 / 10 ^ 23 := by
    have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
    have e : (0 : ℝ) + (k : ℝ) * ((30 - 0) / n) = 15 / 256 * ((k * s : ℕ) : ℝ) := by
      rw [sub_zero, zero_add, mul_div_assoc', div_eq_iff hn0]
      push_cast
      linear_combination (-(15 : ℝ) / 256 * k) * hnsR
    rw [e]; exact abs_romF_sub_le (by rw [← hns]; exact Nat.mul_le_mul_right s hk)
  have h0 := hpt 0 (Nat.zero_le _)
  have hN := hpt n le_rfl
  rw [hns] at hN
  rw [zero_mul] at h0
  have hS : |∑ k ∈ range (n + 1), romF (0 + (k : ℝ) * ((30 - 0) / n)) - ∑ k ∈ range (n + 1), W (k * s)| ≤ (n + 1) * (1 / 10 ^ 23) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => hpt k (by have := mem_range.1 hk; omega)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_rfl
  rw [eT, trapezoidSum]
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  set A := ∑ k ∈ range (n + 1), romF (0 + (k : ℝ) * ((30 - 0) / n))
  set B := ∑ k ∈ range (n + 1), W (k * s)
  set x := romF (0 + n * ((30 - 0) / n))
  have e : (30 - 0) / (n : ℝ) * (A - romF 0 / 2 - x / 2) - 30 / n * (B - W 0 / 2 - W 512 / 2) =
      30 / n * ((A - B) - (romF 0 - W 0) / 2 - (x - W 512) / 2) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have h4 : |(A - B) - (romF 0 - W 0) / 2 - (x - W 512) / 2| ≤ (n + 2) * (1 / 10 ^ 23) := by
    obtain ⟨a1, a2⟩ := abs_le.1 hS
    obtain ⟨b1, b2⟩ := abs_le.1 h0
    obtain ⟨c1, c2⟩ := abs_le.1 hN
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ 30 / (n : ℝ) * ((n + 2) * (1 / 10 ^ 23)) := by gcongr
    _ = (30 + 60 / n) * (1 / 10 ^ 23) := by field_simp; ring
    _ ≤ (30 + 60 / 4) * (1 / 10 ^ 23) := by gcongr
    _ ≤ _ := by norm_num

/-- The kernel computation. -/
theorem romT_check : 70710678118654 / 10 ^ 14 + 1 / 10 ^ 17 ≤ rombT (romT (romList 513 0 (2 ^ 90))) 7 0 ∧
    rombT (romT (romList 513 0 (2 ^ 90))) 7 0 ≤ 70710678118655 / 10 ^ 14 - 1 / 10 ^ 17 ∧
    72 / 10 ^ 16 ≤ 707106781186547524 / 10 ^ 18 - rombT (romT (romList 513 0 (2 ^ 90))) 7 0 ∧
    707106781186547525 / 10 ^ 18 - rombT (romT (romList 513 0 (2 ^ 90))) 7 0 ≤ 73 / 10 ^ 16 := by
  have h : (fun g : ℚ => decide (70710678118654 / 10 ^ 14 + 1 / 10 ^ 17 ≤ g ∧ g ≤ 70710678118655 / 10 ^ 14 - 1 / 10 ^ 17 ∧
      72 / 10 ^ 16 ≤ 707106781186547524 / 10 ^ 18 - g ∧ 707106781186547525 / 10 ^ 18 - g ≤ 73 / 10 ^ 16))
      (rombT (romT (romList 513 0 (2 ^ 90))) 7 0) = true := by decide +kernel
  exact of_decide_eq_true h

/-- **DLMF §3.5(iii), Example**: `G₇(7.5)` for `∫₀^{30}e^{−t}J₀(t)dt` agrees with `1/√2` in 14 digits: both are `0.70710 67811 8654…`; the error is
`−7.2… × 10^{−15}`. -/
theorem dlmf_3_5_iii_example : (30 - 0 : ℝ) / 4 = 7.5 ∧
    rombergG (fun t => Real.exp (-t) * besselJ0 t) 0 30 7 4 ∈ Set.Ioo (0.70710678118654 : ℝ) 0.70710678118655 ∧
    (1 : ℝ) / √(1 ^ 2 + 1) ∈ Set.Ioo (0.70710678118654 : ℝ) 0.70710678118655 ∧
    rombergG (fun t => Real.exp (-t) * besselJ0 t) 0 30 7 4 - 1 / √(1 ^ 2 + 1) ∈ Set.Ioo (-7.31e-15 : ℝ) (-7.19e-15) := by
  rw [show (fun t => Real.exp (-t) * besselJ0 t) = romF from rfl]
  have h := rombergG_eq_rombT romF 0 30 4 7 0
  rw [pow_zero, mul_one] at h
  have hb := abs_rombT_sub_le (N := 7) (T := fun j => trapezoidSum romF 0 30 (4 * 2 ^ j))
    (T' := fun j => ((romT (romList 513 0 (2 ^ 90)) j : ℚ) : ℝ)) (fun j hj => abs_trapezoid_romF_sub_le hj) 7 0 le_rfl
  rw [← h, ← rombT_cast] at hb
  obtain ⟨k1, k2, k3, k4⟩ := romT_check
  generalize rombT (romT (romList 513 0 (2 ^ 90))) 7 0 = g at hb k1 k2 k3 k4
  generalize rombergG romF 0 30 7 4 = G at hb ⊢
  have k1' := (Rat.cast_le (K := ℝ)).2 k1
  have k2' := (Rat.cast_le (K := ℝ)).2 k2
  have k3' := (Rat.cast_le (K := ℝ)).2 k3
  have k4' := (Rat.cast_le (K := ℝ)).2 k4
  push_cast at k1' k2' k3' k4'
  have hsmall : (5 / 3 : ℝ) ^ 7 * (45 / 10 ^ 23) ≤ 1 / 10 ^ 19 := by norm_num
  obtain ⟨h1, h2⟩ := abs_le.1 (hb.trans hsmall)
  have hq : (1 : ℝ) / √(1 ^ 2 + 1) = √(1 / 2) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; norm_num
  have q1 : (0.707106781186547524 : ℝ) < √(1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have q2 : √(1 / 2) < (0.707106781186547525 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hq]
  norm_num at q1 q2 k1' k2' k3' k4' h1 h2 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- "About `2⁹ = 512` function evaluations are needed": `G₇(30/4)` depends only on the 513 values of the integrand at `30k/512`. -/
theorem dlmf_3_5_iii_example_evals {f g : ℝ → ℝ} (h : ∀ k : ℕ, k ≤ 2 ^ 9 → f (30 * k / 2 ^ 9) = g (30 * k / 2 ^ 9)) :
    rombergG f 0 30 7 4 = rombergG g 0 30 7 4 := by
  have hf := rombergG_eq_rombT f 0 30 4 7 0
  have hg := rombergG_eq_rombT g 0 30 4 7 0
  rw [pow_zero, mul_one] at hf hg
  have hT : ∀ j ≤ 7, |trapezoidSum f 0 30 (4 * 2 ^ j) - trapezoidSum g 0 30 (4 * 2 ^ j)| ≤ 0 := fun j hj => by
    have hns : 4 * 2 ^ j * 2 ^ (7 - j) = 2 ^ 9 := by rw [mul_assoc, ← pow_add, show j + (7 - j) = 7 by omega]; norm_num
    have hpt (k : ℕ) (hk : k ≤ 4 * 2 ^ j) : f (0 + (k : ℝ) * ((30 - 0) / ((4 * 2 ^ j : ℕ) : ℝ))) = g (0 + (k : ℝ) * ((30 - 0) / ((4 * 2 ^ j : ℕ) : ℝ))) := by
      have e : (0 : ℝ) + k * ((30 - 0) / ((4 * 2 ^ j : ℕ) : ℝ)) = 30 * ((k * 2 ^ (7 - j) : ℕ) : ℝ) / 2 ^ 9 := by
        have hR : (4 * 2 ^ j * 2 ^ (7 - j) : ℝ) = 2 ^ 9 := by exact_mod_cast hns
        rw [← hR]; push_cast; field_simp; ring
      rw [e]; exact h _ (by rw [← hns]; exact Nat.mul_le_mul_right _ hk)
    have h0 := hpt 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    rw [trapezoidSum, trapezoidSum, h0, hpt _ le_rfl, sum_congr rfl fun k hk => hpt k (by have := mem_range.1 hk; omega), sub_self, abs_zero]
  have hb := abs_rombT_sub_le (N := 7) hT 7 0 le_rfl
  rw [← hf, ← hg, mul_zero] at hb
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hb (abs_nonneg _)))

end Azurite.DLMF
