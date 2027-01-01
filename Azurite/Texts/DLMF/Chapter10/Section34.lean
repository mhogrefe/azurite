/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section30

@[expose] public section

/-!
# DLMF §10.34: Analytic continuation of `I_ν` and `K_ν`

The continuation is on the Riemann surface of `ln z` as in §10.11 (`z = eʷ`, `z e^{mπi} ↦ w + mπi`), with `besselIL`,
`besselKL` (§10.25), which are `I_ν`, `K_ν` on the principal sheet (`besselIL_log`, `besselKL_log`). 10.34.2 is 10.27.4 with
10.34.1, and 10.34.3, 10.34.4 combine it with its case `m = ±1` (`pi_I_mul_besselIL`). For `ν = n` the "limiting values" are
proved both ways: 10.34.5 and 10.34.6 hold for the integer-order `K_n`, and their right-hand sides are the limits of those of
10.34.2 and 10.34.4 as `ν → n`. The upper and lower signs of 10.34.3, 10.34.4, 10.34.6 are the two parts of a conjunction.

On the principal branch the case `m = ±1` gives `I_ν(−z)`, `K_ν(−z)` (`m = 1` for `−π < ph z ≤ 0`, `m = −1` for
`0 < ph z ≤ π`).
-/

open Complex Filter Topology ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-! ### 10.34.1–10.34.4 -/

/-- **DLMF 10.34.1**: `I_ν(z e^{mπi}) = e^{mνπi} I_ν(z)`, `m ∈ ℤ`. -/
theorem dlmf_10_34_1 (ν w : ℂ) (m : ℤ) :
    besselIL ν (w + m * π * I) = cexp (m * ν * π * I) * besselIL ν w :=
  besselIL_shift ν w m

/-- **DLMF 10.34.2** (`ν ∉ ℤ`): `K_ν(z e^{mπi}) = e^{−mνπi} K_ν(z) − πi sin(mνπ) csc(νπ) I_ν(z)`. -/
theorem dlmf_10_34_2 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (w : ℂ) (m : ℤ) :
    besselKL ν (w + m * π * I) =
      cexp (-(m * ν * π * I)) * besselKL ν w - π * I * sin (m * ν * π) / sin (ν * π) * besselIL ν w := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  have e : cexp (m * -ν * π * I) = cexp (-(m * ν * π * I)) := by ring_nf
  rw [besselKL_of_not_int hν, besselKL_of_not_int hν, dlmf_10_34_1, dlmf_10_34_1, e, sin_eq_exp (m * ν * π)]
  field_simp
  ring

/-- **DLMF 10.34.3**: `I_ν(z e^{mπi}) = (i/π)(±e^{mνπi} K_ν(z e^{±πi}) ∓ e^{(m∓1)νπi} K_ν(z))` (all `ν`). -/
theorem dlmf_10_34_3 (ν w : ℂ) (m : ℤ) :
    besselIL ν (w + m * π * I) =
      I / π * (cexp (m * ν * π * I) * besselKL ν (w + π * I) - cexp ((m - 1) * ν * π * I) * besselKL ν w) ∧
    besselIL ν (w + m * π * I) =
      I / π * (-(cexp (m * ν * π * I) * besselKL ν (w - π * I)) + cexp ((m + 1) * ν * π * I) * besselKL ν w) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨h1, h2⟩ := pi_I_mul_besselIL ν w
  have e1 : cexp ((m - 1) * ν * π * I) = cexp (m * ν * π * I) * cexp (-(ν * π * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp ((m + 1) * ν * π * I) = cexp (m * ν * π * I) * cexp (ν * π * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [dlmf_10_34_1, e1, e2]
  constructor <;> rw [div_mul_eq_mul_div, eq_div_iff hπ]
  · linear_combination (-I * cexp (m * ν * π * I)) * h1 + π * cexp (m * ν * π * I) * besselIL ν w * I_sq
  · linear_combination (-I * cexp (m * ν * π * I)) * h2 + π * cexp (m * ν * π * I) * besselIL ν w * I_sq

/-- **DLMF 10.34.4** (`ν ∉ ℤ`): `K_ν(z e^{mπi}) = csc(νπ)(±sin(mνπ) K_ν(z e^{±πi}) ∓ sin((m∓1)νπ) K_ν(z))`. -/
theorem dlmf_10_34_4 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (w : ℂ) (m : ℤ) :
    besselKL ν (w + m * π * I) =
      1 / sin (ν * π) * (sin (m * ν * π) * besselKL ν (w + π * I) - sin ((m - 1) * ν * π) * besselKL ν w) ∧
    besselKL ν (w + m * π * I) =
      1 / sin (ν * π) * (-(sin (m * ν * π) * besselKL ν (w - π * I)) + sin ((m + 1) * ν * π) * besselKL ν w) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  obtain ⟨h1, h2⟩ := pi_I_mul_besselIL ν w
  have a1 : sin ((m - 1) * ν * π) = sin (m * ν * π) * cos (ν * π) - cos (m * ν * π) * sin (ν * π) := by
    rw [← Complex.sin_sub]; congr 1; ring
  have a2 : sin ((m + 1) * ν * π) = sin (m * ν * π) * cos (ν * π) + cos (m * ν * π) * sin (ν * π) := by
    rw [← Complex.sin_add]; congr 1; ring
  have b1 : cexp (-(m * ν * π * I)) = cos (m * ν * π) - sin (m * ν * π) * I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have b2 : cexp (-(ν * π * I)) = cos (ν * π) - sin (ν * π) * I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have b3 : cexp (ν * π * I) = cos (ν * π) + sin (ν * π) * I := Complex.exp_mul_I _
  rw [b2] at h1
  rw [b3] at h2
  rw [dlmf_10_34_2 hν, a1, a2, b1]
  constructor <;> field_simp
  · linear_combination (-sin (m * ν * π)) * h1
  · linear_combination (-sin (m * ν * π)) * h2

/-! ### 10.34.5, 10.34.6: integer order -/

theorem neg_one_zpow_shift (m n : ℤ) : (-1 : ℂ) ^ (n * (m - 1)) = (-1) ^ (m * n) * (-1) ^ n ∧
    (-1 : ℂ) ^ (n * (m - 1) - 1) = -((-1) ^ (m * n) * (-1) ^ n) := by
  have h : (-1 : ℂ) ^ (n * (m - 1)) = (-1) ^ (m * n) * (-1) ^ n := by
    rw [show n * (m - 1) = m * n + -n by ring, zpow_add₀ (by norm_num), neg_one_zpow_neg']
  refine ⟨h, ?_⟩
  rw [zpow_sub_one₀ (by norm_num), h]; norm_num

/-- **DLMF 10.34.5**: `K_n(z e^{mπi}) = (−1)^{mn} K_n(z) + (−1)^{n(m−1)−1} mπi I_n(z)`. -/
theorem dlmf_10_34_5 (n : ℤ) (w : ℂ) (m : ℤ) :
    besselKL n (w + m * π * I) =
      (-1) ^ (m * n) * besselKL n w + (-1) ^ (n * (m - 1) - 1) * m * π * I * besselIL n w := by
  have hE : cexp (n * π * I / 2) * cexp (n * π * I / 2) = (-1) ^ n := by
    rw [← Complex.exp_add, ← cexp_int_mul_pi_I]; congr 1; ring
  have hE' : cexp (-(n * π * I / 2)) * cexp (n * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [(neg_one_zpow_shift m n).2, besselKL_eq_hankel, besselKL_eq_hankel,
    show w + m * π * I + π / 2 * I = w + π / 2 * I + m * π * I by ring, dlmf_10_11_7, (dlmf_10_27_7_L (n : ℂ) w).1,
    zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0), ← hE]
  generalize cexp (n * π * I / 2) = E at hE hE' ⊢
  generalize cexp (-(n * π * I / 2)) = E' at hE' ⊢
  generalize hankelH1L n (w + π / 2 * I) = H1
  generalize hankelH2L n (w + π / 2 * I) = H2
  generalize (-1 : ℂ) ^ (m * n) = a
  linear_combination (1 / 2 * a * m * π * I * E * (H1 + H2)) * hE'

/-- **DLMF 10.34.6**: `K_n(z e^{mπi}) = ±(−1)^{n(m−1)} m K_n(z e^{±πi}) ∓ (−1)^{nm}(m ∓ 1) K_n(z)`. -/
theorem dlmf_10_34_6 (n : ℤ) (w : ℂ) (m : ℤ) :
    besselKL n (w + m * π * I) =
      (-1) ^ (n * (m - 1)) * m * besselKL n (w + π * I) - (-1) ^ (n * m) * (m - 1) * besselKL n w ∧
    besselKL n (w + m * π * I) =
      -((-1) ^ (n * (m - 1)) * m * besselKL n (w - π * I)) + (-1) ^ (n * m) * (m + 1) * besselKL n w := by
  obtain ⟨h1, h2⟩ := pi_I_mul_besselIL (n : ℂ) w
  have hq := neg_one_zpow_sq n
  rw [show -((n : ℂ) * π * I) = ((-n : ℤ) : ℂ) * π * I by push_cast; ring, cexp_int_mul_pi_I, neg_one_zpow_neg'] at h1
  rw [cexp_int_mul_pi_I] at h2
  rw [dlmf_10_34_5, (neg_one_zpow_shift m n).1, (neg_one_zpow_shift m n).2, mul_comm n m]
  generalize (-1 : ℂ) ^ (m * n) = a
  generalize (-1 : ℂ) ^ n = b at *
  constructor
  · linear_combination (-(a * b * m)) * h1 - a * m * besselKL n w * hq
  · linear_combination (-(a * b * m)) * h2 + a * m * besselKL n w * hq

theorem eventually_ne_int (n : ℤ) : ∀ᶠ ν : ℂ in 𝓝[≠] (n : ℂ), ∀ k : ℤ, ν ≠ k := by
  have h1 : ∀ᶠ ν : ℂ in 𝓝[≠] (n : ℂ), ν ∈ Metric.ball (n : ℂ) 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with ν hν hne k hk
  subst hk
  rw [Metric.mem_ball, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast] at hν
  have h2 : |k - n| < 1 := by exact_mod_cast hν
  exact hne (by rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)]; rfl)

/-- "If `ν = n (∈ ℤ)`, then limiting values are taken in 10.34.2": the right-hand side of 10.34.2 tends to that of 10.34.5. -/
theorem dlmf_10_34_5_limit (n : ℤ) (w : ℂ) (m : ℤ) :
    Tendsto (fun ν : ℂ => cexp (-(m * ν * π * I)) * besselKL ν w -
        π * I * sin (m * ν * π) / sin (ν * π) * besselIL ν w) (𝓝[≠] (n : ℂ))
      (𝓝 ((-1) ^ (m * n) * besselKL n w + (-1) ^ (n * (m - 1) - 1) * m * π * I * besselIL n w)) := by
  rw [← dlmf_10_34_5]
  refine (((besselKL_entire_nu (w + m * π * I)).continuous.tendsto (n : ℂ)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_ne_int n] with ν hν
  exact dlmf_10_34_2 hν w m

/-- "Limiting values are taken in 10.34.4": the right-hand sides of 10.34.4 tend to those of 10.34.6. -/
theorem dlmf_10_34_6_limit (n : ℤ) (w : ℂ) (m : ℤ) :
    Tendsto (fun ν : ℂ => 1 / sin (ν * π) *
        (sin (m * ν * π) * besselKL ν (w + π * I) - sin ((m - 1) * ν * π) * besselKL ν w)) (𝓝[≠] (n : ℂ))
      (𝓝 ((-1) ^ (n * (m - 1)) * m * besselKL n (w + π * I) - (-1) ^ (n * m) * (m - 1) * besselKL n w)) ∧
    Tendsto (fun ν : ℂ => 1 / sin (ν * π) *
        (-(sin (m * ν * π) * besselKL ν (w - π * I)) + sin ((m + 1) * ν * π) * besselKL ν w)) (𝓝[≠] (n : ℂ))
      (𝓝 (-((-1) ^ (n * (m - 1)) * m * besselKL n (w - π * I)) + (-1) ^ (n * m) * (m + 1) * besselKL n w)) := by
  have h := ((besselKL_entire_nu (w + m * π * I)).continuous.tendsto (n : ℂ)).mono_left
    (nhdsWithin_le_nhds (s := {(n : ℂ)}ᶜ))
  rw [← (dlmf_10_34_6 n w m).1, ← (dlmf_10_34_6 n w m).2]
  constructor <;> refine h.congr' ?_ <;> filter_upwards [eventually_ne_int n] with ν hν
  · exact (dlmf_10_34_4 hν w m).1
  · exact (dlmf_10_34_4 hν w m).2

/-! ### 10.34.7: conjugation -/

theorem besselIL_conj (ν w : ℂ) : besselIL ν (conj w) = conj (besselIL (conj ν) w) := by
  rw [(dlmf_10_27_6_L ν _).1, (dlmf_10_27_6_L (conj ν) w).2, map_mul, ← besselJL_conj, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_sub, conj_conj, conj_ofReal, conj_I, map_ofNat]
  congr 2 <;> ring

theorem besselKL_conj (ν w : ℂ) : besselKL ν (conj w) = conj (besselKL (conj ν) w) := by
  rw [(dlmf_10_27_8_L ν _).1, (dlmf_10_27_8_L (conj ν) w).2, map_neg, map_mul, ← hankelH1L_conj, map_mul,
    ← Complex.exp_conj]
  simp only [map_neg, map_div₀, map_mul, map_sub, conj_conj, conj_ofReal, conj_I, map_ofNat]
  rw [show -(ν * π * -I / 2) = ν * π * I / 2 by ring, show conj w - π / 2 * -I = conj w + π / 2 * I by ring]
  ring

/-- **DLMF 10.34.7** on the whole Riemann surface (real `ν`). -/
theorem dlmf_10_34_7_surface (ν : ℝ) (w : ℂ) :
    besselIL ν (conj w) = conj (besselIL ν w) ∧ besselKL ν (conj w) = conj (besselKL ν w) := by
  constructor
  · rw [besselIL_conj, conj_ofReal]
  · rw [besselKL_conj, conj_ofReal]

/-- **DLMF 10.34.7**, complex `ν` ("replace `ν` by `ν̄` on the right-hand sides"), principal branches off the cut. -/
theorem dlmf_10_34_7_complex (ν : ℂ) {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) :
    besselI ν (conj z) = conj (besselI (conj ν) z) ∧ besselK ν (conj z) = conj (besselK (conj ν) z) := by
  have hc : conj z ≠ 0 := (map_ne_zero _).2 hz0
  rw [← besselIL_log ν hc, ← besselIL_log _ hz0, ← besselKL_log ν hc, ← besselKL_log _ hz0, Complex.log_conj _ hz]
  exact ⟨besselIL_conj ν _, besselKL_conj ν _⟩

/-- **DLMF 10.34.7** (real `ν`): `I_ν(z̄) = conj I_ν(z)`, `K_ν(z̄) = conj K_ν(z)`. -/
theorem dlmf_10_34_7 (ν : ℝ) {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) :
    besselI ν (conj z) = conj (besselI ν z) ∧ besselK ν (conj z) = conj (besselK ν z) := by
  have h := dlmf_10_34_7_complex (ν : ℂ) hz hz0
  rwa [conj_ofReal] at h

/-! ### `m = ±1` on the principal branch -/

theorem log_neg_of_arg {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ 0 → log (-z) = log z + π * I) ∧ (0 < arg z → log (-z) = log z - π * I) := by
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have i1 : (log z + π * I).im = arg z + π := by simp [Complex.log_im]
  have i2 : (log z - π * I).im = arg z - π := by simp [Complex.log_im]
  constructor <;> intro h
  · rw [← Complex.log_exp (x := log z + π * I) (by rw [i1]; linarith) (by rw [i1]; linarith),
      Complex.exp_add, Complex.exp_log hz, exp_pi_mul_I, mul_neg_one]
  · rw [← Complex.log_exp (x := log z - π * I) (by rw [i2]; linarith) (by rw [i2]; linarith),
      Complex.exp_sub, Complex.exp_log hz, exp_pi_mul_I, div_neg, div_one]

/-- 10.34.1, `m = ±1`, principal branch: `I_ν(−z) = e^{±νπi} I_ν(z)`, upper sign for `−π < ph z ≤ 0`, lower for
`0 < ph z ≤ π`. -/
theorem dlmf_10_34_1_principal (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ 0 → besselI ν (-z) = cexp (ν * π * I) * besselI ν z) ∧
    (0 < arg z → besselI ν (-z) = cexp (-(ν * π * I)) * besselI ν z) := by
  rw [← besselIL_log ν hz, ← besselIL_log ν (neg_ne_zero.2 hz)]
  exact ⟨fun h => by rw [(log_neg_of_arg hz).1 h, (besselIL_shift_one ν _).1],
    fun h => by rw [(log_neg_of_arg hz).2 h, (besselIL_shift_one ν _).2]⟩

/-- 10.34.2, `m = ±1`, principal branch (all `ν`): `K_ν(−z) = e^{∓νπi} K_ν(z) ∓ πi I_ν(z)`, upper sign for
`−π < ph z ≤ 0`, lower for `0 < ph z ≤ π`. -/
theorem dlmf_10_34_2_principal (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ 0 → besselK ν (-z) = cexp (-(ν * π * I)) * besselK ν z - π * I * besselI ν z) ∧
    (0 < arg z → besselK ν (-z) = cexp (ν * π * I) * besselK ν z + π * I * besselI ν z) := by
  rw [← besselIL_log ν hz, ← besselKL_log ν hz, ← besselKL_log ν (neg_ne_zero.2 hz)]
  obtain ⟨h1, h2⟩ := pi_I_mul_besselIL ν (log z)
  exact ⟨fun h => by rw [(log_neg_of_arg hz).1 h]; linear_combination h1,
    fun h => by rw [(log_neg_of_arg hz).2 h]; linear_combination -h2⟩

end Azurite.DLMF
