/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18Sym

@[expose] public section

/-!
# DLMF §8.18(iii): bounds on `c₀` and `dc₀/dη`, uniformly in `x₀ ∈ [δ, 1 − δ]`

With `v = x − x₀`, `S = x₀(1 − x₀)`, `s = √S`:

* `symC0D p x = −1/η² + s x(1 − x) η/(x − p)³` is `dc₀/dη` (`dc₀/dx = symC0D · dη/dx`,
  `dη/dx = (x − p)/(x(1 − x)η)`).
* `symBeta p = 1/12 − 1/(12S)` is the value `c₀′(0)`.
* **`symC0_bound`**: there are `M` such that `|c₀| ≤ M` and `|c₀′ − β(1 − ηc₀)| ≤ M|η|` for
  all `x ∈ (0, 1)`, `x ≠ x₀`, `x₀ ∈ [δ, 1 − δ]`.

Near `x₀`: `η = v y/s` with `y = √(1 + w)`, `w = S(−2ψ)/v² − 1 = w₀ + ε`, where
`w₀ = −(2/3)tz + (1 − 3S)z²/2` (`t = 1 − 2x₀`, `z = v/S`) and `ε = O(v³)` from the fourth-order
expansion of `−ψ`. Then `1 − ηc₀ = y` and `c₀′ − βy = Φ/(v²y²)` with `Φ = −S + T y³`,
`T = S(1 + tz − (13S − 1)z²/12)`, and `Φ(S + Ty³) = T²(1 + w)³ − S²`; the polynomial identity
`symH_eq` (with `t² = 1 − 4S`) shows `T²(1 + w₀)³ − S² = S²z³A₃`. Away from `x₀`:
`|η| ≥ |v|` and `x(1 − x)η² ≤ 2`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `dc₀/dη` in terms of `x`. -/
noncomputable def symC0D (p x : ℝ) : ℝ :=
  -1 / symEta p x ^ 2 + Real.sqrt (p * (1 - p)) * (x * (1 - x)) * symEta p x / (x - p) ^ 3

/-- `β = c₀′(0) = 1/12 − 1/(12x₀(1 − x₀))`. -/
noncomputable def symBeta (p : ℝ) : ℝ := 1 / 12 - 1 / (12 * (p * (1 - p)))

/-- The quartic coefficient of `−ψ`. -/
noncomputable def symLam (p : ℝ) : ℝ := (1 / p ^ 3 + 1 / (1 - p) ^ 3) / 4

/-- The quotient polynomial `A₃`. -/
noncomputable def symA3 (t S z : ℝ) : ℝ :=
  1/1152 * z^7 + 5/6 * t + 5/192 * z^5 + 10/27 * t^3 + 25/96 * z^3 + 145/144 * z - 745/32 * S^3*z^3 - 625/72 * S*z - 507/128 * S^5*z^7 - 365/96 * S*z^3 - 125/64 * S^3*z^7 - 115/8 * S^3*z^5 - 95/243 * t^3*z^4 - 40/81 * t^3*z^2 - 35/18 * t^2*z - 35/1152 * S*z^7 - 25/54 * t^2*z^3 - 8/27 * t^5*z^2 - 5/6 * S*t - 5/8 * S*z^5 + 5/18 * t*z^4 + 5/108 * t^2*z^5 + 5/288 * t*z^6 + 20/27 * t^4*z + 50/81 * t^4*z^3 + 65/72 * t*z^2 + 215/576 * S^2*z^7 + 455/96 * S^2*z^5 + 585/128 * S^4*z^7 + 975/64 * S^4*z^5 + 1615/96 * S^2*z^3 + 2545/144 * S^2*z - 505/54 * S^2*t^2*z^3 - 295/108 * S^2*t^2*z^5 - 155/36 * S*t*z^2 - 125/243 * S^2*t^3*z^4 - 110/81 * S*t^4*z^3 - 95/36 * S*t*z^4 - 85/24 * S^3*t*z^6 - 55/12 * S^3*t*z^4 - 25/72 * S*t*z^6 - 20/81 * S*t^3*z^2 + 35/108 * S*t^2*z^5 + 65/32 * S^4*t*z^6 + 125/18 * S*t^2*z + 125/18 * S^2*t*z^4 + 130/27 * S*t^2*z^3 + 145/36 * S^3*t^2*z^5 + 245/72 * S^2*t*z^2 + 265/144 * S^2*t*z^6 + 310/243 * S*t^3*z^4

theorem symH_eq (t S z : ℝ) :
    (1 + t * z - (13 * S - 1) * z ^ 2 / 12) ^ 2 * (1 - 2 / 3 * t * z + (1 - 3 * S) * z ^ 2 / 2) ^ 3
      - 1 = z ^ 3 * symA3 t S z - 5 / 3 * (4 * S + t ^ 2 - 1) * z ^ 2 := by
  unfold symA3; ring

theorem exists_bound_symA3 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t S z : ℝ, |t| ≤ 1 → 0 ≤ S → S ≤ 1 → |z| ≤ 1 →
    |symA3 t S z| ≤ M := by
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => symA3 q.1 q.2.1 q.2.2)
      (Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    refine Continuous.continuousOn ?_
    unfold symA3; fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun t S z ht hS0 hS1 hz => ?_⟩
  have := hM (t, S, z) ⟨abs_le.1 ht, ⟨hS0, hS1⟩, abs_le.1 hz⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- `|ln(1 + u) − u + u²/2 − u³/3 + u⁴/4| ≤ 2|u|⁵` for `|u| ≤ ½`. -/
theorem abs_log_one_add_sub_le4 {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u + u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / 4| ≤ 2 * |u| ^ 5 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, abs_neg, sub_neg_eq_add]
    at h
  norm_num at h
  have h1 : 0 < 1 - |u| := by linarith
  have h2 : |u| ^ 5 / (1 - |u|) ≤ 2 * |u| ^ 5 := by
    rw [div_le_iff₀ h1]
    nlinarith [pow_nonneg (abs_nonneg u) 5, abs_nonneg u]
  refine le_trans (le_of_eq ?_) (h.trans h2)
  congr 1
  rw [add_comm 1 u]
  ring

/-- Fourth-order expansion of `−ψ` at `x₀`. -/
theorem symPsi_expand4 {p v : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hv1 : |v| ≤ p / 2)
    (hv2 : |v| ≤ (1 - p) / 2) :
    |-symPsi p (p + v) - v ^ 2 / (2 * (p * (1 - p))) - symKappa p * v ^ 3 - symLam p * v ^ 4| ≤
      2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) * |v| ^ 5 := by
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hu1 : |v / p| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]; linarith
  have hu2 : |-v / (1 - p)| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hp1, div_le_iff₀ hp1]; linarith
  have r1 := abs_log_one_add_sub_le4 hu1
  have r2 := abs_log_one_add_sub_le4 hu2
  have e1 : (p + v) / p = 1 + v / p := by field_simp
  have e2 : (1 - (p + v)) / (1 - p) = 1 + -v / (1 - p) := by field_simp; ring
  set R1 := Real.log (1 + v / p) - v / p + (v / p) ^ 2 / 2 - (v / p) ^ 3 / 3 + (v / p) ^ 4 / 4
  set R2 := Real.log (1 + -v / (1 - p)) - -v / (1 - p) + (-v / (1 - p)) ^ 2 / 2 -
    (-v / (1 - p)) ^ 3 / 3 + (-v / (1 - p)) ^ 4 / 4
  have hE : -symPsi p (p + v) - v ^ 2 / (2 * (p * (1 - p))) - symKappa p * v ^ 3 -
      symLam p * v ^ 4 = -(p * R1) - (1 - p) * R2 := by
    simp only [symPsi, symKappa, symLam, e1, e2, R1, R2]
    field_simp
    ring
  rw [hE]
  calc |-(p * R1) - (1 - p) * R2| ≤ p * |R1| + (1 - p) * |R2| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos hp1]
    _ ≤ p * (2 * |v / p| ^ 5) + (1 - p) * (2 * |-v / (1 - p)| ^ 5) := by gcongr
    _ = 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) * |v| ^ 5 := by
        rw [abs_div, abs_div, abs_neg, abs_of_pos hp0, abs_of_pos hp1]
        field_simp

/-- Size bounds on `z`, `w₀`, `w` near `x₀`. -/
theorem symLocal_sizes {δ S v t w w0 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hSδ : δ / 2 ≤ S)
    (hS4 : S ≤ 1 / 4) (ht1 : |t| ≤ 1) (hv : |v| ≤ δ ^ 4 / 64)
    (hw0 : w0 = -(2 / 3) * t * (v / S) + (1 - 3 * S) * (v / S) ^ 2 / 2)
    (hε : |w - w0| ≤ 2 / δ ^ 4 * |v| ^ 3) :
    |v / S| ≤ 1 / 256 ∧ |w| ≤ (4 / δ + 1) * |v| ∧ |w| ≤ 1 / 2 ∧ |w0| ≤ 1 / 2 := by
  have hS0 : 0 < S := by linarith
  have hδ3 : δ ^ 3 ≤ 1 / 8 := by
    calc δ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ = 1 / 8 := by norm_num
  have hδ4 : δ ^ 4 ≤ 1 / 16 := by
    calc δ ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
      _ = 1 / 16 := by norm_num
  have hva : 0 ≤ |v| := abs_nonneg v
  have hzabs : |v / S| ≤ 2 / δ * |v| := by
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
    calc |v| = 2 / δ * |v| * (δ / 2) := by field_simp
      _ ≤ 2 / δ * |v| * S := by gcongr
  have h2v : 2 / δ * |v| ≤ δ ^ 3 / 32 := by
    calc 2 / δ * |v| ≤ 2 / δ * (δ ^ 4 / 64) := by gcongr
      _ = δ ^ 3 / 32 := by field_simp; ring
  have hz1 : |v / S| ≤ 1 / 256 := by linarith
  set z := v / S
  have hza : 0 ≤ |z| := abs_nonneg z
  have hw0abs : |w0| ≤ 2 * |z| := by
    rw [hw0]
    have h1 : |(1 - 3 * S) * z ^ 2 / 2| ≤ |z| := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 : |1 - 3 * S| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h4 : |z| ^ 2 ≤ |z| := by nlinarith
      have h5 : |1 - 3 * S| * |z| ^ 2 ≤ 1 * |z| :=
        mul_le_mul h3 h4 (by positivity) zero_le_one
      linarith
    have h2 : |-(2 / 3) * t * z| ≤ |z| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      have := mul_le_mul_of_nonneg_right ht1 hza
      nlinarith [abs_nonneg t]
    exact (abs_add_le _ _).trans (by linarith)
  have hv3 : 2 / δ ^ 4 * |v| ^ 3 ≤ |v| := by
    have h1 : |v| ^ 2 ≤ (δ ^ 4 / 64) ^ 2 := by gcongr
    have h2 : 2 / δ ^ 4 * (δ ^ 4 / 64) ^ 2 = δ ^ 4 / 2048 := by field_simp; ring
    have h3 : 2 / δ ^ 4 * |v| ^ 2 ≤ 1 := by
      calc 2 / δ ^ 4 * |v| ^ 2 ≤ 2 / δ ^ 4 * (δ ^ 4 / 64) ^ 2 := by gcongr
        _ ≤ 1 := by rw [h2]; linarith
    calc 2 / δ ^ 4 * |v| ^ 3 = (2 / δ ^ 4 * |v| ^ 2) * |v| := by ring
      _ ≤ 1 * |v| := by gcongr
      _ = |v| := one_mul _
  have hwabs : |w| ≤ (4 / δ + 1) * |v| := by
    have h := abs_sub_abs_le_abs_sub w w0
    have : 2 * |z| ≤ 4 / δ * |v| := by
      have := hzabs; rw [show 4 / δ * |v| = 2 * (2 / δ * |v|) by ring]; linarith
    nlinarith
  have hvs : |v| ≤ 1 / 1024 := by linarith
  refine ⟨hz1, hwabs, ?_, by linarith⟩
  have : 4 / δ * |v| ≤ δ ^ 3 / 16 := by
    calc 4 / δ * |v| = 2 * (2 / δ * |v|) := by ring
      _ ≤ 2 * (δ ^ 3 / 32) := by gcongr
      _ = δ ^ 3 / 16 := by ring
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The core estimate: `|−S + T y³| ≤ (MA/S + 2/δ⁴)|v|³/S` from `T²(1 + w₀)³ − S² = S²z³A₃`. -/
theorem symLocal_phi {δ S v t w w0 y T MA : ℝ} (hδ : 0 < δ) (hS0 : 0 < S) (hS4 : S ≤ 1 / 4)
    (ht2 : t ^ 2 = 1 - 4 * S) (hz1 : |v / S| ≤ 1 / 256) (hMA : |symA3 t S (v / S)| ≤ MA)
    (hw0 : w0 = -(2 / 3) * t * (v / S) + (1 - 3 * S) * (v / S) ^ 2 / 2)
    (hε : |w - w0| ≤ 2 / δ ^ 4 * |v| ^ 3) (hwh : |w| ≤ 1 / 2) (hw0h : |w0| ≤ 1 / 2)
    (hy0 : 0 < y) (hy2 : y ^ 2 = 1 + w) (ht1 : |t| ≤ 1)
    (hT : T = S * (1 + t * (v / S) - (13 * S - 1) * (v / S) ^ 2 / 12)) :
    |-S + T * y ^ 3| * S ≤ (MA / S + 2 / δ ^ 4) * |v| ^ 3 := by
  set z := v / S with hz
  have hza : 0 ≤ |z| := abs_nonneg z
  have hq : |t * z - (13 * S - 1) * z ^ 2 / 12| ≤ 1 / 2 := by
    have h1 : |t * z| ≤ 1 / 256 := by
      rw [abs_mul]
      calc |t| * |z| ≤ 1 * (1 / 256) := mul_le_mul ht1 hz1 hza zero_le_one
        _ = 1 / 256 := one_mul _
    have h2 : |(13 * S - 1) * z ^ 2 / 12| ≤ 1 / 256 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      have h3 : |13 * S - 1| ≤ 12 := by rw [abs_le]; constructor <;> linarith
      have h4 : |z| ^ 2 ≤ 1 / 256 := by nlinarith
      have h5 : |13 * S - 1| * |z| ^ 2 ≤ 12 * (1 / 256) :=
        mul_le_mul h3 h4 (by positivity) (by norm_num)
      linarith
    exact (abs_sub _ _).trans (by linarith)
  have hT0 : 0 ≤ T := by rw [hT]; nlinarith [(abs_le.1 hq).1]
  have hT32 : T ≤ 3 / 8 := by rw [hT]; nlinarith [(abs_le.1 hq).2]
  have hprod : (-S + T * y ^ 3) * (S + T * y ^ 3) = T ^ 2 * (1 + w) ^ 3 - S ^ 2 := by
    rw [← hy2]; ring
  have hpoly : T ^ 2 * (1 + w0) ^ 3 - S ^ 2 = S ^ 2 * z ^ 3 * symA3 t S z := by
    have h := symH_eq t S z
    have h' : (1 + t * z - (13 * S - 1) * z ^ 2 / 12) ^ 2 *
        (1 - 2 / 3 * t * z + (1 - 3 * S) * z ^ 2 / 2) ^ 3 - 1 = z ^ 3 * symA3 t S z := by
      rw [h, ht2]; ring
    rw [hT, hw0]
    linear_combination S ^ 2 * h'
  have hpolyb : |T ^ 2 * (1 + w0) ^ 3 - S ^ 2| ≤ MA / S * |v| ^ 3 := by
    rw [hpoly, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < S ^ 2), abs_pow]
    have hz3 : S ^ 2 * |z| ^ 3 = |v| ^ 3 / S := by
      rw [hz, abs_div, abs_of_pos hS0, div_pow]; field_simp
    rw [hz3]
    calc |v| ^ 3 / S * |symA3 t S z| ≤ |v| ^ 3 / S * MA := by gcongr
      _ = MA / S * |v| ^ 3 := by ring
  have hdiffb : |T ^ 2 * ((1 + w) ^ 3 - (1 + w0) ^ 3)| ≤ 2 / δ ^ 4 * |v| ^ 3 := by
    have hfac : (1 + w) ^ 3 - (1 + w0) ^ 3 =
        (w - w0) * ((1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2) := by ring
    have hb : |(1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2| ≤ 27 / 4 := by
      have a1 := abs_le.1 hwh; have a2 := abs_le.1 hw0h
      rw [abs_le]; constructor <;> nlinarith
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ T ^ 2)]
    have hT2 : T ^ 2 ≤ 9 / 64 := by nlinarith
    have hp1 : |w - w0| * |(1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2| ≤
        2 / δ ^ 4 * |v| ^ 3 * (27 / 4) := mul_le_mul hε hb (abs_nonneg _) (by positivity)
    have hp2 : T ^ 2 * (|w - w0| * |(1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2|) ≤
        9 / 64 * (2 / δ ^ 4 * |v| ^ 3 * (27 / 4)) :=
      mul_le_mul hT2 hp1 (by positivity) (by norm_num)
    have : 0 ≤ 2 / δ ^ 4 * |v| ^ 3 := by positivity
    linarith
  have htot : |T ^ 2 * (1 + w) ^ 3 - S ^ 2| ≤ (MA / S + 2 / δ ^ 4) * |v| ^ 3 := by
    have : T ^ 2 * (1 + w) ^ 3 - S ^ 2 =
        (T ^ 2 * (1 + w0) ^ 3 - S ^ 2) + T ^ 2 * ((1 + w) ^ 3 - (1 + w0) ^ 3) := by ring
    rw [this, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hpolyb hdiffb)
  have hTy : 0 ≤ T * y ^ 3 := by positivity
  calc |-S + T * y ^ 3| * S ≤ |-S + T * y ^ 3| * (S + T * y ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |T ^ 2 * (1 + w) ^ 3 - S ^ 2| := by
        rw [← hprod, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < S + T * y ^ 3)]
    _ ≤ _ := htot

set_option maxHeartbeats 1000000 in
theorem symC0_local {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc δ (1 - δ), ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ p → |x - p| ≤ δ ^ 4 / 64 →
      |symC0 p x| ≤ M ∧
      |symC0D p x - symBeta p * (1 - symEta p x * symC0 p x)| ≤ M * |x - p| := by
  obtain ⟨MA, hMA0, hMA⟩ := exists_bound_symA3
  refine ⟨max (4 / δ + 1) (4 / δ * (2 * MA / δ + 2 / δ ^ 4)), by positivity, ?_⟩
  intro p hp x hx hxp hv
  have hp1δ : δ ≤ 1 - p := by linarith [hp.2]
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : 0 < 1 - p := by linarith
  have hpI : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hδ4 : δ ^ 4 / 64 ≤ δ / 2 := by
    have : δ ^ 4 ≤ δ := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ δ * 1 := by gcongr; exact pow_le_one₀ hδ.le (by linarith)
        _ = δ := mul_one δ
    linarith
  have hv1 : |x - p| ≤ p / 2 := by linarith [hp.1]
  have hv2 : |x - p| ≤ (1 - p) / 2 := by linarith
  have hexp := symPsi_expand4 hpI hv1 hv2
  rw [show p + (x - p) = x by ring] at hexp
  obtain ⟨S, hS⟩ : ∃ S, S = p * (1 - p) := ⟨_, rfl⟩
  obtain ⟨v, hvv⟩ : ∃ v, v = x - p := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - 2 * p := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (p * (1 - p)) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = symPsi p x := ⟨_, rfl⟩
  rw [← hS, ← hvv, ← hψ] at hexp
  rw [← hvv] at hv
  have hS0 : 0 < S := by rw [hS]; positivity
  have hSδ : δ / 2 ≤ S := by rw [hS]; nlinarith [hp.1]
  have hS4 : S ≤ 1 / 4 := by rw [hS]; nlinarith [sq_nonneg (p - 1 / 2)]
  have hs0 : 0 < s := by rw [hs, ← hS]; exact Real.sqrt_pos.2 hS0
  have hs2 : s ^ 2 = S := by rw [hs, ← hS]; exact Real.sq_sqrt hS0.le
  have hsle : s ≤ 1 / 2 := by nlinarith
  have ht2 : t ^ 2 = 1 - 4 * S := by rw [ht, hS]; ring
  have ht1 : |t| ≤ 1 := by rw [abs_le, ht]; constructor <;> linarith [hp.1]
  have hv0 : v ≠ 0 := by rw [hvv]; exact sub_ne_zero.2 hxp
  have hvpos : 0 < |v| := abs_pos.2 hv0
  have hv2pos : 0 < v ^ 2 := by positivity
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = -(2 / 3) * t * (v / S) + (1 - 3 * S) * (v / S) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = S * (-2 * ψ) / v ^ 2 - 1 := ⟨_, rfl⟩
  have hεeq : w - w0 = 2 * S * (-ψ - v ^ 2 / (2 * S) - symKappa p * v ^ 3 - symLam p * v ^ 4) /
      v ^ 2 := by
    rw [hw, hw0, ht, symKappa, symLam, hS]
    have := hp0.ne'; have := hp1.ne'
    field_simp
    ring
  have hε : |w - w0| ≤ 2 / δ ^ 4 * |v| ^ 3 := by
    have hC : 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ≤ 4 / δ ^ 4 := by
      have h1 : 1 / p ^ 4 ≤ 1 / δ ^ 4 := by gcongr; exact hp.1
      have h2 : 1 / (1 - p) ^ 4 ≤ 1 / δ ^ 4 := by gcongr
      have : 4 / δ ^ 4 = 2 * (1 / δ ^ 4 + 1 / δ ^ 4) := by ring
      rw [this]; linarith
    rw [hεeq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * S),
      abs_of_pos hv2pos, div_le_iff₀ hv2pos]
    have hv5 : 0 ≤ |v| ^ 5 := by positivity
    calc 2 * S * |-ψ - v ^ 2 / (2 * S) - symKappa p * v ^ 3 - symLam p * v ^ 4|
        ≤ 2 * S * (2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) * |v| ^ 5) := by gcongr
      _ ≤ 2 * (1 / 4) * (4 / δ ^ 4 * |v| ^ 5) := by gcongr
      _ = 2 / δ ^ 4 * |v| ^ 3 * v ^ 2 := by rw [← sq_abs v]; ring
  obtain ⟨hz1, hwabs, hwhalf, hw0half⟩ := symLocal_sizes hδ hδ1 hSδ hS4 ht1 hv hw0 hε
  -- `y = √(1 + w)`
  have hw1 : 0 < 1 + w := by linarith [(abs_le.1 hwhalf).1]
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (1 + w) := ⟨_, rfl⟩
  have hy2 : y ^ 2 = 1 + w := by rw [hy]; exact Real.sq_sqrt hw1.le
  have hy0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 hw1
  have hyhalf : 1 / 2 ≤ y := by nlinarith [(abs_le.1 hwhalf).1]
  have hψeq : -2 * ψ = (|v| * y / s) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs, hy2, hs2, hw]
    field_simp
    ring
  have hη : symEta p x = v * y / s := by
    have hsq : Real.sqrt (-2 * symPsi p x) = |v| * y / s := by
      rw [← hψ, hψeq, Real.sqrt_sq (by positivity)]
    unfold symEta
    rw [hsq]
    split_ifs with h
    · rw [abs_of_neg (by rw [hvv]; linarith)]; ring
    · have hgt : 0 < v := by
        rw [hvv]; rcases lt_or_gt_of_ne hxp with h' | h'
        · exact absurd h' h
        · linarith
      rw [abs_of_pos hgt]
  have hc0 : symC0 p x = s * (1 - y) / (v * y) := by
    rw [symC0, hη, ← hs, ← hvv]
    field_simp
  have hηc0 : 1 - symEta p x * symC0 p x = y := by
    rw [hη, hc0]; field_simp; ring
  have hc0D : symC0D p x = (-S + (S + t * v - v ^ 2) * y ^ 3) / (v ^ 2 * y ^ 2) := by
    rw [symC0D, hη, ← hs, ← hvv, show x * (1 - x) = S + t * v - v ^ 2 by
      rw [hS, ht, hvv]; ring]
    field_simp
    rw [hs2]
  have hβ : symBeta p = 1 / 12 - 1 / (12 * S) := by rw [symBeta, hS]
  -- `c₀`
  have h1y : |1 - y| ≤ |w| := by
    have : (1 - y) * (1 + y) = -w := by
      rw [show (1 - y) * (1 + y) = 1 - y ^ 2 by ring, hy2]; ring
    have h1 : |1 - y| * (1 + y) = |w| := by
      rw [← abs_of_pos (show (0 : ℝ) < 1 + y by linarith), ← abs_mul, this, abs_neg]
    calc |1 - y| = |1 - y| * 1 := (mul_one _).symm
      _ ≤ |1 - y| * (1 + y) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |w| := h1
  have hc0b : |symC0 p x| ≤ 4 / δ + 1 := by
    rw [hc0, abs_div, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hy0,
      div_le_iff₀ (by positivity)]
    have hk : 0 ≤ (4 / δ + 1) * |v| := by positivity
    have e1 : s * |1 - y| ≤ 1 / 2 * ((4 / δ + 1) * |v|) :=
      mul_le_mul hsle (h1y.trans hwabs) (abs_nonneg _) (by norm_num)
    have e2 : 1 / 2 * ((4 / δ + 1) * |v|) ≤ (4 / δ + 1) * (|v| * y) := by nlinarith
    linarith
  refine ⟨hc0b.trans (le_max_left _ _), ?_⟩
  -- `c₀′ − βy = Φ/(v²y²)`
  obtain ⟨T, hT⟩ : ∃ T, T = S * (1 + t * (v / S) - (13 * S - 1) * (v / S) ^ 2 / 12) :=
    ⟨_, rfl⟩
  have hTeq : S + t * v - v ^ 2 - symBeta p * v ^ 2 = T := by
    rw [hT, hβ]; field_simp; ring
  have hnum : symC0D p x - symBeta p * (1 - symEta p x * symC0 p x) =
      (-S + T * y ^ 3) / (v ^ 2 * y ^ 2) := by
    rw [hηc0, hc0D, ← hTeq]; field_simp; ring
  have hA := hMA t S (v / S) ht1 hS0.le (by linarith) (by linarith)
  have hΦ := symLocal_phi hδ hS0 hS4 ht2 hz1 hA hw0 hε hwhalf hw0half hy0 hy2 ht1 hT
  have hΦ' : |-S + T * y ^ 3| ≤ 2 / δ * ((2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3) := by
    have hMS : MA / S ≤ 2 * MA / δ := by
      rw [div_le_div_iff₀ hS0 hδ]; nlinarith
    have h1 : |-S + T * y ^ 3| * S ≤ (2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3 := by
      refine hΦ.trans ?_; gcongr
    have h2 : |-S + T * y ^ 3| ≤ (2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3 / S := by
      rw [le_div_iff₀ hS0]; exact h1
    refine h2.trans ?_
    rw [div_le_iff₀ hS0]
    have : 0 ≤ (2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3 := by positivity
    have h3 : 1 ≤ 2 / δ * S := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    calc (2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3 = (2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3 * 1 :=
          (mul_one _).symm
      _ ≤ (2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3 * (2 / δ * S) :=
          mul_le_mul_of_nonneg_left h3 this
      _ = _ := by ring
  rw [hnum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < v ^ 2 * y ^ 2),
    div_le_iff₀ (by positivity)]
  have hy2' : 1 / 2 ≤ y ^ 2 := by rw [hy2]; linarith [(abs_le.1 hwhalf).1]
  have hK : 0 ≤ 4 / δ * (2 * MA / δ + 2 / δ ^ 4) := by positivity
  calc |-S + T * y ^ 3| ≤ 2 / δ * ((2 * MA / δ + 2 / δ ^ 4) * |v| ^ 3) := hΦ'
    _ = 4 / δ * (2 * MA / δ + 2 / δ ^ 4) * |v| * (v ^ 2 * (1 / 2)) := by
        rw [← sq_abs v]; ring
    _ ≤ max (4 / δ + 1) (4 / δ * (2 * MA / δ + 2 / δ ^ 4)) * |v| * (v ^ 2 * y ^ 2) := by
        gcongr
        exact le_max_right _ _
    _ = _ := by rw [hvv]

theorem hasDerivAt_symPsi {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (symPsi p) (p / y - (1 - p) / (1 - y)) y := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have h1 : HasDerivAt (fun y => Real.log (y / p)) (1 / p / (y / p)) y :=
    ((hasDerivAt_id y).div_const p).log (div_pos hy.1 hp.1).ne'
  have h2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - p))) ((0 - 1) / (1 - p) / ((1 - y) / (1 - p))) y :=
    (((hasDerivAt_const y 1).sub (hasDerivAt_id y)).div_const (1 - p)).log (div_pos hy1 hp1).ne'
  have h := (h1.const_mul p).add (h2.const_mul (1 - p))
  unfold symPsi
  refine h.congr_deriv ?_
  have := hp.1.ne'; have := hp1.ne'; have := hy.1.ne'; have := hy1.ne'
  field_simp
  ring

/-- `ψ ≤ −(x − x₀)²/2`, i.e. `|η| ≥ |x − x₀|`. -/
theorem symPsi_le {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    symPsi p x ≤ -((x - p) ^ 2 / 2) := by
  set g : ℝ → ℝ := fun y => symPsi p y + (y - p) ^ 2 / 2
  have hg : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((p - y) * (1 / (y * (1 - y)) - 1)) y := by
    intro y hy
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    have h := (hasDerivAt_symPsi hp hy).add
      ((((hasDerivAt_id y).sub_const p).pow 2).div_const 2)
    refine h.congr_deriv ?_
    have := hy.1.ne'; have := hy1.ne'
    simp only [id, Nat.cast_ofNat]
    field_simp
    ring
  have hgp : g p = 0 := by
    simp only [g, symPsi, div_self hp.1.ne', div_self (show 1 - p ≠ 0 by linarith [hp.2]),
      Real.log_one]
    ring
  have hfac : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ 1 / (y * (1 - y)) - 1 := by
    intro y hy
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    have : y * (1 - y) ≤ 1 := by nlinarith [hy.1]
    rw [sub_nonneg, le_div_iff₀ (mul_pos hy.1 hy1)]; linarith
  have hcont : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt g y := fun y hy => (hg y hy).continuousAt
  rcases le_total p x with h | h
  · have hanti : AntitoneOn g (Icc p x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc p x) ?_ ?_ ?_
      · exact fun y hy => (hcont y ⟨by linarith [hp.1, hy.1], by linarith [hx.2, hy.2]⟩).continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hg y ⟨by linarith [hp.1, hy.1], by linarith [hx.2, hy.2]⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy
        have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1, hy.1], by linarith [hx.2, hy.2]⟩
        rw [(hg y hyI).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.1]) (hfac y hyI)
    have := hanti ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only [g] at this hgp
    linarith
  · have hmono : MonotoneOn g (Icc x p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x p) ?_ ?_ ?_
      · exact fun y hy => (hcont y ⟨by linarith [hx.1, hy.1], by linarith [hp.2, hy.2]⟩).continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hg y ⟨by linarith [hx.1, hy.1], by linarith [hp.2, hy.2]⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy
        have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hy.1], by linarith [hp.2, hy.2]⟩
        rw [(hg y hyI).deriv]
        exact mul_nonneg (by linarith [hy.2]) (hfac y hyI)
    have := hmono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only [g] at this hgp
    linarith

theorem abs_sub_le_abs_symEta {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |x - p| ≤ |symEta p x| := by
  have h := (dlmf_8_18_10 hp hx).1
  have hle := symPsi_le hp hx
  rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  linarith

/-- `x(1 − x)|η| ≤ 1`. -/
theorem mul_abs_symEta_le {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * (1 - x) * |symEta p x| ≤ 1 := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have h := (dlmf_8_18_10 hp hx).1
  -- `η² ≤ 2(ln(1/x) + ln(1/(1 − x)))`
  have hl1 : p * Real.log (x / p) ≥ p * Real.log x := by
    rw [Real.log_div hx.1.ne' hp.1.ne']
    have : Real.log p ≤ 0 := Real.log_nonpos hp.1.le hp.2.le
    nlinarith [hp.1]
  have hl2 : (1 - p) * Real.log ((1 - x) / (1 - p)) ≥ (1 - p) * Real.log (1 - x) := by
    rw [Real.log_div hx1.ne' hp1.ne']
    have : Real.log (1 - p) ≤ 0 := Real.log_nonpos hp1.le (by linarith [hp.1])
    nlinarith
  have hlx : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
  have hlx1 : Real.log (1 - x) ≤ 0 := Real.log_nonpos hx1.le (by linarith [hx.1])
  have hb1 : -Real.log x ≤ 1 / x - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hx.1)
    rw [Real.log_inv] at this; rw [one_div]; linarith
  have hb2 : -Real.log (1 - x) ≤ 1 / (1 - x) - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hx1)
    rw [Real.log_inv] at this; rw [one_div]; linarith
  have hη2 : symEta p x ^ 2 ≤ 2 * (-Real.log x - Real.log (1 - x)) := by
    have : symPsi p x ≥ p * Real.log x + (1 - p) * Real.log (1 - x) := by
      unfold symPsi; linarith
    nlinarith [hp.1, hp.2]
  have hxη : x * (1 - x) * symEta p x ^ 2 ≤ 4 := by
    have := hx.1.ne'; have := hx1.ne'
    have e1 : x * (1 - x) * (1 / x - 1) = (1 - x) ^ 2 := by field_simp
    have e2 : x * (1 - x) * (1 / (1 - x) - 1) = x ^ 2 := by
      first | (field_simp; done) | (field_simp; ring)
    have hxx : 0 < x * (1 - x) := mul_pos hx.1 hx1
    calc x * (1 - x) * symEta p x ^ 2 ≤ x * (1 - x) * (2 * (-Real.log x - Real.log (1 - x))) := by
          gcongr
      _ ≤ x * (1 - x) * (2 * ((1 / x - 1) + (1 / (1 - x) - 1))) := by gcongr; linarith
      _ = 2 * ((1 - x) ^ 2 + x ^ 2) := by rw [← e1, ← e2]; ring
      _ ≤ 4 := by nlinarith [hx.1, hx.2]
  have hxx : 0 < x * (1 - x) := mul_pos hx.1 hx1
  have hq : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  nlinarith [abs_nonneg (symEta p x), sq_abs (symEta p x),
    mul_nonneg hxx.le (abs_nonneg (symEta p x))]

/-- **Uniform bounds on the coefficients**: `|c₀| ≤ M` and `|c₀′ − β(1 − ηc₀)| ≤ M|η|` for
`x₀ ∈ [δ, 1 − δ]`, `x ∈ (0, 1)`, `x ≠ x₀`. -/
theorem symC0_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc δ (1 - δ), ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ p →
      |symC0 p x| ≤ M ∧
      |symC0D p x - symBeta p * (1 - symEta p x * symC0 p x)| ≤ M * |symEta p x| := by
  obtain ⟨ML, hML0, hML⟩ := symC0_local hδ hδ1
  set r := δ ^ 4 / 64 with hr
  have hr0 : 0 < r := by positivity
  set B := 1 / 12 + 1 / (6 * δ)
  set MF := (1 / r ^ 2 + 1 / r ^ 3 + B) / r + B * (2 / r)
  refine ⟨max ML (max (2 / r) MF), by positivity, fun p hp x hx hxp => ?_⟩
  have hpI : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hηv := abs_sub_le_abs_symEta hpI hx
  rcases le_or_gt |x - p| r with hnear | hfar
  · obtain ⟨h1, h2⟩ := hML p hp x hx hxp hnear
    exact ⟨h1.trans (le_max_left _ _), h2.trans
      (mul_le_mul (le_max_left _ _) hηv (abs_nonneg _) (by positivity))⟩
  · -- far from `x₀`
    have hp1 : 0 < 1 - p := by linarith [hp.2]
    have hS : δ / 2 ≤ p * (1 - p) := by nlinarith [hp.1, hp.2]
    have hs : Real.sqrt (p * (1 - p)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg (p - 1 / 2)]
    have hs0 : 0 ≤ Real.sqrt (p * (1 - p)) := Real.sqrt_nonneg _
    have hη : r < |symEta p x| := lt_of_lt_of_le hfar hηv
    have hη0 : 0 < |symEta p x| := lt_trans hr0 hη
    have hxp0 : 0 < |x - p| := lt_trans hr0 hfar
    have hc0 : |symC0 p x| ≤ 2 / r := by
      have h1 : 1 / |symEta p x| ≤ 1 / r := by gcongr
      have h2 : Real.sqrt (p * (1 - p)) / |x - p| ≤ 1 / r := by
        rw [div_le_div_iff₀ hxp0 hr0]; nlinarith
      calc |symC0 p x| ≤ |1 / symEta p x| + |Real.sqrt (p * (1 - p)) / (x - p)| :=
            abs_sub _ _
        _ = 1 / |symEta p x| + Real.sqrt (p * (1 - p)) / |x - p| := by
            rw [abs_div, abs_div, abs_one, abs_of_nonneg hs0]
        _ ≤ 1 / r + 1 / r := add_le_add h1 h2
        _ = 2 / r := by ring
    have hβ : |symBeta p| ≤ B := by
      have hS0 : 0 < p * (1 - p) := mul_pos (by linarith [hp.1]) hp1
      have h1 : 1 / (12 * (p * (1 - p))) ≤ 1 / (6 * δ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc |symBeta p| ≤ |1 / 12| + |1 / (12 * (p * (1 - p)))| := abs_sub _ _
        _ = 1 / 12 + 1 / (12 * (p * (1 - p))) := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12), abs_of_pos (by positivity)]
        _ ≤ B := by simp only [B]; linarith
    have hD : |symC0D p x| ≤ 1 / r ^ 2 + 1 / r ^ 3 := by
      have hm := mul_abs_symEta_le hpI hx
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hxx : 0 < x * (1 - x) := mul_pos hx.1 hx1
      have h1 : |-1 / symEta p x ^ 2| ≤ 1 / r ^ 2 := by
        rw [abs_div, abs_neg, abs_one, abs_pow]; gcongr
      have h2 : |Real.sqrt (p * (1 - p)) * (x * (1 - x)) * symEta p x / (x - p) ^ 3| ≤
          1 / r ^ 3 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_pos hxx, abs_pow]
        have hnum : Real.sqrt (p * (1 - p)) * (x * (1 - x)) * |symEta p x| ≤ 1 := by
          rw [mul_assoc]
          calc Real.sqrt (p * (1 - p)) * (x * (1 - x) * |symEta p x|) ≤ 1 / 2 * 1 :=
                mul_le_mul hs hm (by positivity) (by norm_num)
            _ ≤ 1 := by norm_num
        calc Real.sqrt (p * (1 - p)) * (x * (1 - x)) * |symEta p x| / |x - p| ^ 3
            ≤ 1 / |x - p| ^ 3 := by gcongr
          _ ≤ 1 / r ^ 3 := by gcongr
      calc |symC0D p x| ≤ |-1 / symEta p x ^ 2| +
            |Real.sqrt (p * (1 - p)) * (x * (1 - x)) * symEta p x / (x - p) ^ 3| :=
            abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
    refine ⟨hc0.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
    calc |symC0D p x - symBeta p * (1 - symEta p x * symC0 p x)|
        ≤ |symC0D p x| + |symBeta p| * (1 + |symEta p x| * |symC0 p x|) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul]; gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_one, abs_mul]
      _ ≤ (1 / r ^ 2 + 1 / r ^ 3) + B * (1 + |symEta p x| * (2 / r)) := by gcongr
      _ ≤ MF * |symEta p x| := by
          have h1 : 1 / r ^ 2 + 1 / r ^ 3 + B ≤ (1 / r ^ 2 + 1 / r ^ 3 + B) / r * |symEta p x| := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
            have : 0 ≤ 1 / r ^ 2 + 1 / r ^ 3 + B := by positivity
            nlinarith
          simp only [MF]; nlinarith
      _ ≤ max ML (max (2 / r) MF) * |symEta p x| := by
          gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

end Azurite.DLMF
