/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Azurite.Texts.DLMF.Chapter10.Section21Cross
public import Azurite.Texts.DLMF.Chapter10.Section22WSK
public import Azurite.Texts.DLMF.Chapter10.Section30
public import Azurite.Texts.DLMF.Chapter10.Section43Struve

@[expose] public section

/-!
# DLMF §10.43(i), (ii): indefinite integrals; integrals over `(0, x)` and `(x, ∞)`

* **10.43.1**, **10.43.3**: antiderivatives (`HasDerivAt`) on the cut plane for `𝒵_ν = AI_ν + Be^{νπi}K_ν` (`modBesselZ A B ν`),
  from 10.29.2. (10.43.2 is in `Section43Struve`.)
* **10.43.6**: by induction on `n`; the difference of consecutive right sides has derivative `e^{−x}(I_{n+1} − I_n)`.
* **10.43.7**–**10.43.10**: 10.43.3 and the limits at `0`, `∞`.

The sign `±` is a parameter `s` with `s² = 1`.
-/

open Complex Set Filter Topology MeasureTheory Asymptotics
open scoped Real

namespace Azurite.DLMF

/-! ### (i) Indefinite integrals -/

/-- **DLMF 10.43.1**: `∫ z^{ν+1}𝒵_ν(z)dz = z^{ν+1}𝒵_{ν+1}(z)`, `∫ z^{−ν+1}𝒵_ν(z)dz = z^{−ν+1}𝒵_{ν−1}(z)`. -/
theorem dlmf_10_43_1 (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => z ^ (ν + 1) * modBesselZ A B (ν + 1) z) (z ^ (ν + 1) * modBesselZ A B ν z) z ∧
    HasDerivAt (fun z => z ^ (-ν + 1) * modBesselZ A B (ν - 1) z) (z ^ (-ν + 1) * modBesselZ A B ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  constructor
  · refine ((hasDerivAt_cpow_id (ν + 1) hz).mul (hasDerivAt_modBesselZ_sub A B (ν + 1) hz)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    rw [cpow_add_one_eq hz0]; field_simp; ring
  · refine ((hasDerivAt_cpow_id (-ν + 1) hz).mul (hasDerivAt_modBesselZ A B (ν - 1) hz)).congr_deriv ?_
    simp only [add_sub_cancel_right, sub_add_cancel]
    rw [cpow_add_one_eq hz0]; field_simp; ring

/-- **DLMF 10.43.3** (`s = ±1`): `∫ e^{±z}z^ν𝒵_ν dz = e^{±z}z^{ν+1}(𝒵_ν ∓ 𝒵_{ν+1})/(2ν+1)` (`ν ≠ −½`),
`∫ e^{±z}z^{−ν}𝒵_ν dz = e^{±z}z^{−ν+1}(𝒵_ν ∓ 𝒵_{ν−1})/(1−2ν)` (`ν ≠ ½`). -/
theorem dlmf_10_43_3 (A B ν : ℂ) {s : ℂ} (hs : s ^ 2 = 1) {z : ℂ} (hz : z ∈ slitPlane) :
    (2 * ν + 1 ≠ 0 → HasDerivAt
      (fun z => cexp (s * z) * z ^ (ν + 1) / (2 * ν + 1) * (modBesselZ A B ν z - s * modBesselZ A B (ν + 1) z))
      (cexp (s * z) * z ^ ν * modBesselZ A B ν z) z) ∧
    (1 - 2 * ν ≠ 0 → HasDerivAt
      (fun z => cexp (s * z) * z ^ (-ν + 1) / (1 - 2 * ν) * (modBesselZ A B ν z - s * modBesselZ A B (ν - 1) z))
      (cexp (s * z) * z ^ (-ν) * modBesselZ A B ν z) z) := by
  have hz0 := slitPlane_ne_zero hz
  have hE : HasDerivAt (fun z => cexp (s * z)) (s * cexp (s * z)) z :=
    (((hasDerivAt_id z).const_mul s).cexp).congr_deriv (by simp; ring)
  constructor
  · intro h2
    refine (((hE.mul (hasDerivAt_cpow_id (ν + 1) hz)).div_const (2 * ν + 1)).mul
      ((hasDerivAt_modBesselZ A B ν hz).sub ((hasDerivAt_modBesselZ_sub A B (ν + 1) hz).const_mul s))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, add_sub_cancel_right]
    rw [cpow_add_one_eq hz0]
    generalize modBesselZ A B ν z = a
    generalize modBesselZ A B (ν + 1) z = b
    generalize cexp (s * z) = e
    generalize z ^ ν = p
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h2]
    field_simp
    linear_combination (-(e * p * z * b)) * hs
  · intro h2
    refine (((hE.mul (hasDerivAt_cpow_id (-ν + 1) hz)).div_const (1 - 2 * ν)).mul
      ((hasDerivAt_modBesselZ_sub A B ν hz).sub ((hasDerivAt_modBesselZ A B (ν - 1) hz).const_mul s))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, add_sub_cancel_right, sub_add_cancel]
    rw [cpow_add_one_eq hz0]
    generalize modBesselZ A B ν z = a
    generalize modBesselZ A B (ν - 1) z = b
    generalize cexp (s * z) = e
    generalize z ^ (-ν) = p
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h2]
    field_simp
    linear_combination (-(e * p * z * b)) * hs

/-- `𝒵` specialised to `I`. -/
theorem modBesselZ_I (ν z : ℂ) : modBesselZ 1 0 ν z = besselI ν z := by simp [modBesselZ]

/-- `𝒵` specialised to `K_ν`, `−K_{ν±1}`. -/
theorem modBesselZ_K (ν z : ℂ) : modBesselZ 0 (cexp (-(ν * π * I))) ν z = besselK ν z ∧
    modBesselZ 0 (cexp (-(ν * π * I))) (ν + 1) z = -besselK (ν + 1) z ∧
    modBesselZ 0 (cexp (-(ν * π * I))) (ν - 1) z = -besselK (ν - 1) z := by
  have h : cexp (-(ν * π * I)) * cexp (ν * π * I) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [modBesselZ]; linear_combination besselK ν z * h
  · rw [modBesselZ, (cexp_succ_pi ν).1]; linear_combination (-besselK (ν + 1) z) * h
  · rw [modBesselZ, (cexp_succ_pi ν).2]; linear_combination (-besselK (ν - 1) z) * h

/-! ### 10.43.6 -/

theorem continuous_besselI_nat (n : ℕ) : Continuous fun t : ℝ => besselI n (t : ℂ) := by
  have e : (fun t : ℝ => besselI n (t : ℂ)) = fun t : ℝ => (1 / 2 * (t : ℂ)) ^ n * besselE n (I * t) :=
    funext fun t => by rw [besselI_eq_mul_besselE, cpow_natCast]
  rw [e]
  exact (by fun_prop : Continuous fun t : ℝ => (1 / 2 * (t : ℂ)) ^ n).mul
    ((differentiable_besselE_z (n : ℂ)).continuous.comp (by fun_prop))

/-- `(e^{−z}(I_0 + 2∑_{k=1}^n I_k))′ = e^{−z}(I_{n+1} − I_n)`. -/
theorem hasDerivAt_exp_sum_besselI (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => cexp (-z) * (besselI 0 z + 2 * ∑ k ∈ Finset.Ico 1 (n + 1), besselI k z))
      (cexp (-z) * (besselI ((n + 1 : ℕ) : ℂ) z - besselI n z)) z := by
  have hE : HasDerivAt (fun z : ℂ => cexp (-z)) (-cexp (-z)) z :=
    ((hasDerivAt_id z).neg.cexp).congr_deriv (by simp)
  have hI : ∀ ν : ℂ, HasDerivAt (besselI ν) (besselI (ν + 1) z + ν / z * besselI ν z) z := fun ν => by
    have h := hasDerivAt_modBesselZ 1 0 ν hz
    simp only [modBesselZ_I] at h
    rwa [show modBesselZ 1 0 ν = besselI ν from funext (modBesselZ_I ν)] at h
  induction n with
  | zero =>
    have h := hE.mul (hI 0)
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    refine h.congr_deriv ?_
    push_cast; ring_nf
  | succ n ih =>
    have e : (fun z => cexp (-z) * (besselI 0 z + 2 * ∑ k ∈ Finset.Ico 1 (n + 1 + 1), besselI k z)) =
        fun z => cexp (-z) * (besselI 0 z + 2 * ∑ k ∈ Finset.Ico 1 (n + 1), besselI k z) +
          2 * (cexp (-z) * besselI ((n + 1 : ℕ) : ℂ) z) := funext fun z => by
      rw [Finset.sum_Ico_succ_top (by omega)]; ring
    rw [e]
    refine (ih.add ((hE.mul (hI ((n + 1 : ℕ) : ℂ))).const_mul 2)).congr_deriv ?_
    have hr := besselI_rec ((n + 1 : ℕ) : ℂ) (slitPlane_ne_zero hz)
    rw [show ((n + 1 : ℕ) : ℂ) - 1 = n by push_cast; ring] at hr
    rw [show ((n + 1 + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
    linear_combination (-cexp (-z)) * hr

/-- The right side of 10.43.6. -/
noncomputable def expInt43 (n : ℕ) (z : ℂ) : ℂ :=
  z * cexp (-z) * (besselI 0 z + besselI 1 z) + n * (cexp (-z) * besselI 0 z - 1) +
    2 * cexp (-z) * ∑ k ∈ Finset.Ico 1 n, ((n : ℂ) - k) * besselI k z

theorem expInt43_succ (n : ℕ) (z : ℂ) : expInt43 (n + 1) z =
    expInt43 n z + (cexp (-z) * (besselI 0 z + 2 * ∑ k ∈ Finset.Ico 1 (n + 1), besselI k z) - 1) := by
  have h : ∑ k ∈ Finset.Ico 1 (n + 1), (((n + 1 : ℕ) : ℂ) - k) * besselI k z =
      ∑ k ∈ Finset.Ico 1 n, ((n : ℂ) - k) * besselI k z + ∑ k ∈ Finset.Ico 1 (n + 1), besselI k z := by
    have h1 : ∑ k ∈ Finset.Ico 1 (n + 1), ((n : ℂ) - k) * besselI k z = ∑ k ∈ Finset.Ico 1 n, ((n : ℂ) - k) * besselI k z := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Finset.sum_Ico_succ_top hn, sub_self, zero_mul, add_zero]
    rw [← h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [expInt43, expInt43, h]; push_cast; ring

theorem hasDerivAt_expInt43 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (expInt43 n) (cexp (-z) * besselI n z) z := by
  induction n with
  | zero =>
    have h := (dlmf_10_43_3 1 0 0 (s := -1) (by norm_num) hz).1 (by norm_num)
    have e : expInt43 0 = fun z => cexp (-1 * z) * z ^ ((0 : ℂ) + 1) / (2 * 0 + 1) *
        (modBesselZ 1 0 0 z - -1 * modBesselZ 1 0 (0 + 1) z) := funext fun z => by
      rw [expInt43, modBesselZ_I, modBesselZ_I, zero_add, cpow_one, neg_one_mul, Nat.cast_zero, Finset.Ico_eq_empty (by omega),
        Finset.sum_empty]; ring
    rw [e]
    refine h.congr_deriv ?_
    rw [modBesselZ_I, cpow_zero, neg_one_mul]; simp
  | succ n ih =>
    rw [show expInt43 (n + 1) = fun z => expInt43 n z +
      (cexp (-z) * (besselI 0 z + 2 * ∑ k ∈ Finset.Ico 1 (n + 1), besselI k z) - 1) from funext (expInt43_succ n)]
    exact (ih.add ((hasDerivAt_exp_sum_besselI n hz).sub_const 1)).congr_deriv (by ring)

/-- **DLMF 10.43.6** (`n = 0, 1, 2, …`): `∫₀ˣ e^{−t}I_n(t)dt = xe^{−x}(I_0(x) + I_1(x)) + n(e^{−x}I_0(x) − 1) +
2e^{−x}∑_{k=1}^{n−1}(n − k)I_k(x)`. -/
theorem dlmf_10_43_6 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : ∫ t in (0 : ℝ)..x, cexp (-t) * besselI n t =
    x * cexp (-x) * (besselI 0 x + besselI 1 x) + n * (cexp (-x) * besselI 0 x - 1) +
      2 * cexp (-x) * ∑ k ∈ Finset.Ico 1 n, ((n : ℂ) - k) * besselI k x := by
  have c0 := continuous_besselI_nat 0
  have c1 := continuous_besselI_nat 1
  simp only [Nat.cast_zero, Nat.cast_one] at c0 c1
  have hc : Continuous fun t : ℝ => expInt43 n (t : ℂ) := by
    unfold expInt43
    have hs : Continuous fun t : ℝ => ∑ k ∈ Finset.Ico 1 n, ((n : ℂ) - k) * besselI k (t : ℂ) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_besselI_nat k)
    have he : Continuous fun t : ℝ => cexp (-(t : ℂ)) := by fun_prop
    exact (((continuous_ofReal.mul he).mul (c0.add c1)).add (continuous_const.mul ((he.mul c0).sub continuous_const))).add
      ((continuous_const.mul he).mul hs)
  have hi : Continuous fun t : ℝ => cexp (-(t : ℂ)) * besselI n (t : ℂ) :=
    (by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ))).mul (continuous_besselI_nat n)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hc.continuousOn
    (fun t ht => (hasDerivAt_expInt43 n (ofReal_mem_slitPlane ht.1)).comp_ofReal) (hi.intervalIntegrable _ _)]
  have h0 : expInt43 n ((0 : ℝ) : ℂ) = 0 := by
    have hs : ∑ k ∈ Finset.Ico 1 n, ((n : ℂ) - k) * besselI k 0 = 0 := Finset.sum_eq_zero fun k hk => by
      have : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
      rw [besselI_eq_mul_besselE, mul_zero, cpow_natCast, zero_pow this]; simp
    have hz : besselI 0 0 = 1 := by rw [besselI_eq_mul_besselE, mul_zero, mul_zero, cpow_zero, besselE_zero]; simp
    rw [expInt43, ofReal_zero, hs, hz]; simp
  rw [h0, sub_zero, expInt43]

/-! ### 10.43.7, 10.43.8 -/

theorem half_cpow_eq (c : ℂ) : (1 / 2 : ℂ) ^ c = 2 ^ (-c) := by
  have h : arg (2 : ℂ) ≠ π := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm
  rw [one_div, inv_cpow _ _ h, cpow_neg]

/-- `I_ν(t) = 2^{−ν}t^νE_ν(it)`, `t > 0`. -/
theorem besselI_ofReal_eq (ν : ℂ) {t : ℝ} (ht : 0 < t) :
    besselI ν t = (1 / 2 : ℂ) ^ ν * (t : ℂ) ^ ν * besselE ν (I * t) := by
  rw [besselI_eq_mul_besselE, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    mul_cpow_ofReal_nonneg (by norm_num) ht.le]

theorem continuous_besselE_I (ν : ℂ) : Continuous fun t : ℝ => besselE ν (I * (t : ℂ)) :=
  (differentiable_besselE_z ν).continuous.comp (by fun_prop)

theorem tendsto_ofReal_cpow_zero {c : ℂ} (hc : 0 < c.re) : Tendsto (fun t : ℝ => (t : ℂ) ^ c) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuousAt_ofReal_cpow_const 0 c (Or.inl hc)).tendsto
  rw [ofReal_zero, zero_cpow (fun h => by rw [h] at hc; simp at hc)] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_cexp_mul_zero (s : ℂ) : Tendsto (fun t : ℝ => cexp (s * t)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun t : ℝ => cexp (s * t) := by fun_prop
  have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

/-- **DLMF 10.43.7** (`s = ±1`, `ℜν > −½`): `∫₀ˣ e^{±t}t^νI_ν(t)dt = e^{±x}x^{ν+1}(I_ν(x) ∓ I_{ν+1}(x))/(2ν + 1)`. -/
theorem dlmf_10_43_7 {ν : ℂ} (hν : -(1 / 2) < ν.re) {s : ℂ} (hs : s ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ ν * besselI ν t) volume 0 x ∧
    ∫ t in (0 : ℝ)..x, cexp (s * t) * (t : ℂ) ^ ν * besselI ν t =
      cexp (s * x) * (x : ℂ) ^ (ν + 1) / (2 * ν + 1) * (besselI ν x - s * besselI (ν + 1) x) := by
  have h2 : 2 * ν + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hint : IntervalIntegrable (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ ν * besselI ν t) volume 0 x := by
    have hr : -1 < (2 * ν).re := by simp; linarith
    have h := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := x) hr).mul_continuousOn
      (g := fun t : ℝ => (1 / 2 : ℂ) ^ ν * cexp (s * t) * besselE ν (I * t))
      (((by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℂ) ^ ν * cexp (s * t)).mul (continuous_besselE_I ν)).continuousOn)
    refine h.congr fun t ht => ?_
    rw [uIoc_of_le hx.le] at ht
    rw [besselI_ofReal_eq ν ht.1, show 2 * ν = ν + ν by ring, cpow_add _ _ (ofReal_ne_zero.2 ht.1.ne')]; ring
  refine ⟨hint, ?_⟩
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (ν + 1) / (2 * ν + 1) *
      (besselI ν t - s * besselI (ν + 1) t)) (cexp (s * t) * (t : ℂ) ^ ν * besselI ν t) t := fun t ht => by
    have h := ((dlmf_10_43_3 1 0 ν hs (ofReal_mem_slitPlane ht)).1 h2).comp_ofReal
    simpa only [modBesselZ_I] using h
  have h0 : Tendsto (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (ν + 1) / (2 * ν + 1) *
      (besselI ν t - s * besselI (ν + 1) t)) (𝓝[>] 0) (𝓝 0) := by
    have hE : ∀ μ : ℂ, Tendsto (fun t : ℝ => besselE μ (I * t)) (𝓝[>] 0) (𝓝 (besselE μ (I * (0 : ℝ)))) := fun μ =>
      ((continuous_besselE_I μ).tendsto 0).mono_left nhdsWithin_le_nhds
    have a1 := tendsto_ofReal_cpow_zero (c := 2 * ν + 1) (by simp; linarith)
    have a2 := tendsto_ofReal_cpow_zero (c := 2 * ν + 2) (by simp; linarith)
    have h := ((tendsto_cexp_mul_zero s).div_const (2 * ν + 1)).mul (((a1.mul (hE ν)).const_mul ((1 / 2 : ℂ) ^ ν)).sub
      ((a2.mul (hE (ν + 1))).const_mul (s * (1 / 2 : ℂ) ^ (ν + 1))))
    simp only [zero_mul, mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have ea : (t : ℂ) ^ (2 * ν + 1) = (t : ℂ) ^ ν * (t : ℂ) ^ ν * t := by
      rw [cpow_add_one_eq htc, two_mul, cpow_add _ _ htc]
    have eb : (t : ℂ) ^ (2 * ν + 2) = (t : ℂ) ^ ν * (t : ℂ) ^ ν * t * t := by
      rw [show 2 * ν + 2 = 2 * ν + 1 + 1 by ring, cpow_add_one_eq htc, ea]
    rw [besselI_ofReal_eq ν ht0, besselI_ofReal_eq (ν + 1) ht0, ea, eb, cpow_add_one_eq htc]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun t ht => hd t ht.1) hint h0
    ((hd x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), sub_zero]

/-- **DLMF 10.43.8** (`s = ±1`, `ν ≠ ½`): `∫₀ˣ e^{±t}t^{−ν}I_ν(t)dt = −e^{±x}x^{−ν+1}(I_ν(x) ∓ I_{ν−1}(x))/(2ν − 1) ∓
2^{−ν+1}/((2ν − 1)Γ(ν))` (`1/Γ(ν) = 0` for `ν = 0, −1, …`). -/
theorem dlmf_10_43_8 {ν : ℂ} (hν : ν ≠ 1 / 2) {s : ℂ} (hs : s ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (-ν) * besselI ν t) volume 0 x ∧
    ∫ t in (0 : ℝ)..x, cexp (s * t) * (t : ℂ) ^ (-ν) * besselI ν t =
      -(cexp (s * x) * (x : ℂ) ^ (-ν + 1) / (2 * ν - 1) * (besselI ν x - s * besselI (ν - 1) x)) -
        s * (2 ^ (-ν + 1) / ((2 * ν - 1) * Gamma ν)) := by
  have h2 : 1 - 2 * ν ≠ 0 := fun h => hν (by linear_combination (-1 / 2 : ℂ) * h)
  have hq : ∀ t : ℝ, 0 < t → (t : ℂ) ^ (-ν) * (t : ℂ) ^ ν = 1 := fun t ht => by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), neg_add_cancel, cpow_zero]
  have hint : IntervalIntegrable (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (-ν) * besselI ν t) volume 0 x := by
    have hc : Continuous fun t : ℝ => (1 / 2 : ℂ) ^ ν * cexp (s * t) * besselE ν (I * t) :=
      (by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℂ) ^ ν * cexp (s * t)).mul (continuous_besselE_I ν)
    refine (hc.intervalIntegrable 0 x).congr fun t ht => ?_
    rw [uIoc_of_le hx.le] at ht
    rw [besselI_ofReal_eq ν ht.1]
    linear_combination (-((1 / 2 : ℂ) ^ ν * cexp (s * t) * besselE ν (I * t))) * hq t ht.1
  refine ⟨hint, ?_⟩
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (-ν + 1) / (1 - 2 * ν) *
      (besselI ν t - s * besselI (ν - 1) t)) (cexp (s * t) * (t : ℂ) ^ (-ν) * besselI ν t) t := fun t ht => by
    have h := ((dlmf_10_43_3 1 0 ν hs (ofReal_mem_slitPlane ht)).2 h2).comp_ofReal
    simpa only [modBesselZ_I] using h
  have h0 : Tendsto (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (-ν + 1) / (1 - 2 * ν) *
      (besselI ν t - s * besselI (ν - 1) t)) (𝓝[>] 0)
      (𝓝 (1 / (1 - 2 * ν) * (0 - s * (1 / 2 : ℂ) ^ (ν - 1) * (Gamma ν)⁻¹))) := by
    have hE : ∀ μ : ℂ, Tendsto (fun t : ℝ => besselE μ (I * t)) (𝓝[>] 0) (𝓝 (Gamma (μ + 1))⁻¹) := fun μ => by
      have := ((continuous_besselE_I μ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ofReal_zero, mul_zero, besselE_zero] at this
    have hE1 := hE (ν - 1)
    rw [sub_add_cancel] at hE1
    have a1 := tendsto_ofReal_cpow_zero (c := 1) (by simp)
    have h := ((tendsto_cexp_mul_zero s).div_const (1 - 2 * ν)).mul (((a1.mul (hE ν)).const_mul ((1 / 2 : ℂ) ^ ν)).sub
      (hE1.const_mul (s * (1 / 2 : ℂ) ^ (ν - 1))))
    simp only [zero_mul, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have q := hq t ht0
    have e1 : (t : ℂ) ^ ν = (t : ℂ) ^ (ν - 1) * t := by rw [← cpow_add_one_eq htc, sub_add_cancel]
    rw [besselI_ofReal_eq ν ht0, besselI_ofReal_eq (ν - 1) ht0, cpow_one, cpow_add_one_eq htc]
    rw [e1] at q ⊢
    linear_combination (-(cexp (s * t) / (1 - 2 * ν) * ((1 / 2 : ℂ) ^ ν * t * besselE ν (I * t) -
      s * (1 / 2 : ℂ) ^ (ν - 1) * besselE (ν - 1) (I * t)))) * q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun t ht => hd t ht.1) hint h0
    ((hd x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
  have e2 : (1 / 2 : ℂ) ^ (ν - 1) = 2 ^ (-ν + 1) := by rw [half_cpow_eq]; congr 1; ring
  rw [e2, show 2 * ν - 1 = -(1 - 2 * ν) by ring, div_mul_eq_div_div, div_neg, div_neg, div_eq_mul_inv _ (Gamma ν)]
  ring

/-! ### 10.43.9, 10.43.10 -/

theorem tendsto_ofReal_nhdsGT_ne : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp),
    eventually_nhdsWithin_of_forall fun _ ht => ofReal_ne_zero.2 (ne_of_gt ht)⟩

/-- `t^νK_ν(t) → 2^{ν−1}Γ(ν)` as `t → 0+`, `ℜν > 0`. -/
theorem tendsto_cpow_mul_besselK_zero {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ ν * besselK ν t) (𝓝[>] 0) (𝓝 (2 ^ (ν - 1) * Gamma ν)) := by
  have h := (IsEquivalent.refl (u := fun t : ℝ => (t : ℂ) ^ ν) (l := 𝓝[>] 0)).mul
    ((dlmf_10_30_2 hν).comp_tendsto tendsto_ofReal_nhdsGT_ne)
  refine h.symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have q : (t : ℂ) ^ ν * (t : ℂ) ^ (-ν) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht0.ne'), add_neg_cancel, cpow_zero]
  have e2 : (1 / 2 : ℂ) ^ (-ν) = 2 ^ ν := by rw [half_cpow_eq, neg_neg]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [show (1 / 2 * (t : ℂ)) = ((1 / 2 : ℝ) : ℂ) * t by push_cast; ring, mul_cpow_ofReal_nonneg (by norm_num) ht0.le,
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, e2, cpow_sub _ _ two_ne_zero, cpow_one]
  linear_combination (-(1 / 2 * Gamma ν * 2 ^ ν)) * q

/-- `t^{ν+1}K_ν(t) → 0` as `t → 0+`, `ℜν > −½`. -/
theorem tendsto_cpow_succ_mul_besselK_zero {ν : ℂ} (hν : -(1 / 2) < ν.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ (ν + 1) * besselK ν t) (𝓝[>] 0) (𝓝 0) := by
  set σ : ℝ := (|ν.re| + ν.re + 1) / 2 with hσ
  have h1 : |ν.re| < ν.re + 1 := by rw [abs_lt]; constructor <;> linarith
  have hσ0 : 0 < σ := by have := neg_abs_le ν.re; rw [hσ]; linarith
  have hσ1 : |ν.re| ≤ σ := by rw [hσ]; linarith
  have hσ2 : 0 < ((ν.re + 1 - σ : ℝ) : ℂ).re := by rw [ofReal_re, hσ]; linarith
  have h := ((tendsto_ofReal_cpow_zero hσ2).mul (tendsto_cpow_mul_besselK_zero (ν := (σ : ℂ)) (by simpa using hσ0))).norm
  rw [zero_mul, norm_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have b1 := norm_besselK_le ν ht0 (w := (t : ℂ)) (by simp)
  have b2 := besselKr_le_of_abs_le hσ1 ht0
  have p1 := besselKr_pos ν.re ht0
  have p2 := besselKr_pos σ ht0
  rw [← besselKr_eq _ ht0, norm_real, Real.norm_of_nonneg p1.le] at b1
  rw [← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 ht0.ne'), ← ofReal_add, sub_add_cancel, norm_mul, norm_mul,
    norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos ht0, ofReal_re, add_re, one_re, ← besselKr_eq _ ht0,
    norm_real, Real.norm_of_nonneg p2.le]
  exact mul_le_mul_of_nonneg_left (b1.trans b2) (by positivity)

/-- **DLMF 10.43.9** (`s = ±1`, `ℜν > −½`): `∫₀ˣ e^{±t}t^νK_ν(t)dt = e^{±x}x^{ν+1}(K_ν(x) ± K_{ν+1}(x))/(2ν + 1) ∓
2^νΓ(ν + 1)/(2ν + 1)`. -/
theorem dlmf_10_43_9 {ν : ℂ} (hν : -(1 / 2) < ν.re) {s : ℂ} (hs : s ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ ν * besselK ν t) volume 0 x ∧
    ∫ t in (0 : ℝ)..x, cexp (s * t) * (t : ℂ) ^ ν * besselK ν t =
      cexp (s * x) * (x : ℂ) ^ (ν + 1) / (2 * ν + 1) * (besselK ν x + s * besselK (ν + 1) x) -
        s * (2 ^ ν * Gamma (ν + 1) / (2 * ν + 1)) := by
  have h2 : 2 * ν + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hint : IntervalIntegrable (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ ν * besselK ν t) volume 0 x := by
    have h := (integral_besselK_mellin (s := ν + 1) (ν := ν) (by
      rw [add_re, one_re, abs_lt]; constructor <;> linarith) one_pos).1
    have h' : IntervalIntegrable (fun t : ℝ => besselK ν (((1 : ℝ) : ℂ) * t) * (t : ℂ) ^ (ν + 1 - 1)) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 (h.mono_set Ioc_subset_Ioi_self)
    refine (h'.mul_continuousOn (g := fun t : ℝ => cexp (s * t)) (by fun_prop)).congr fun t _ => ?_
    simp only [ofReal_one, one_mul, add_sub_cancel_right]; ring
  refine ⟨hint, ?_⟩
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (ν + 1) / (2 * ν + 1) *
      (besselK ν t + s * besselK (ν + 1) t)) (cexp (s * t) * (t : ℂ) ^ ν * besselK ν t) t := fun t ht => by
    have h := ((dlmf_10_43_3 0 (cexp (-(ν * π * I))) ν hs (ofReal_mem_slitPlane ht)).1 h2).comp_ofReal
    simpa only [(modBesselZ_K ν _).1, (modBesselZ_K ν _).2.1, mul_neg, sub_neg_eq_add] using h
  have h0 : Tendsto (fun t : ℝ => cexp (s * t) * (t : ℂ) ^ (ν + 1) / (2 * ν + 1) *
      (besselK ν t + s * besselK (ν + 1) t)) (𝓝[>] 0) (𝓝 (1 / (2 * ν + 1) * (0 + s * (2 ^ (ν + 1 - 1) * Gamma (ν + 1))))) := by
    refine (((tendsto_cexp_mul_zero s).div_const (2 * ν + 1)).mul ((tendsto_cpow_succ_mul_besselK_zero hν).add
      ((tendsto_cpow_mul_besselK_zero (ν := ν + 1) (by rw [add_re, one_re]; linarith)).const_mul s))).congr fun t => ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun t ht => hd t ht.1) hint h0
    ((hd x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), add_sub_cancel_right]
  ring

/-- `(2t/π)^{½}e^tK_ν(t) → 1` as `t → ∞`, complex `ν`. -/
theorem tendsto_besselK_scaled_atTop (ν : ℂ) :
    Tendsto (fun t : ℝ => ((√(2 / π) : ℝ) : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ) * cexp t * besselK ν t) atTop (𝓝 1) :=
  (dlmf_10_25_3_principal ν).comp (tendsto_norm_atTop_iff_cobounded.1 (tendsto_abs_atTop_atTop.congr fun x => by
    rw [norm_real, Real.norm_eq_abs]))

/-- `e^tt^cK_ν(t) = (½π)^{½}t^{c−½}·(→ 1)`. -/
theorem exp_mul_cpow_mul_besselK_eq (c ν : ℂ) {t : ℝ} (ht : 0 < t) : cexp t * (t : ℂ) ^ c * besselK ν t =
    ((√(2 / π) : ℝ) : ℂ)⁻¹ * (t : ℂ) ^ (c - 1 / 2) *
      (((√(2 / π) : ℝ) : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ) * cexp t * besselK ν t) := by
  have hπ := Real.pi_pos
  have h1 : ((√(2 / π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : (t : ℂ) ^ c = (t : ℂ) ^ (c - 1 / 2) * (t : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), sub_add_cancel]
  rw [h2]; field_simp

theorem tendsto_ofReal_cpow_atTop {c : ℂ} (hc : c.re < 0) : Tendsto (fun t : ℝ => (t : ℂ) ^ c) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (y := -c.re) (by linarith))
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_cpow_eq_rpow_re_of_pos ht, neg_neg]

/-- **DLMF 10.43.10** (`ℜν > ½`): `∫ₓ^∞ e^tt^{−ν}K_ν(t)dt = e^xx^{−ν+1}(K_ν(x) + K_{ν−1}(x))/(2ν − 1)`. -/
theorem dlmf_10_43_10 {ν : ℂ} (hν : 1 / 2 < ν.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => cexp t * (t : ℂ) ^ (-ν) * besselK ν t) (Ioi x) ∧
    ∫ t in Ioi x, cexp t * (t : ℂ) ^ (-ν) * besselK ν t =
      cexp x * (x : ℂ) ^ (-ν + 1) / (2 * ν - 1) * (besselK ν x + besselK (ν - 1) x) := by
  have h2 : 1 - 2 * ν ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hcont : ContinuousOn (fun t : ℝ => cexp t * (t : ℂ) ^ (-ν) * besselK ν t) (Ici x) := by
    have hK := continuousOn_besselK_scaled ν (z := 1) (by simp)
    simp only [one_mul] at hK
    exact (((by fun_prop : Continuous fun t : ℝ => cexp (t : ℂ)).continuousOn).mul (ws_continuousOn_cpow (-ν))).mul hK |>.mono
      fun t ht => hx.trans_le ht
  have hint : IntegrableOn (fun t : ℝ => cexp t * (t : ℂ) ^ (-ν) * besselK ν t) (Ioi x) := by
    have ho : (fun t : ℝ => cexp t * (t : ℂ) ^ (-ν) * besselK ν t) =O[atTop] fun t : ℝ => t ^ (-ν.re - 1 / 2) := by
      have h1 : (fun t : ℝ => (t : ℂ) ^ (-ν - 1 / 2)) =O[atTop] fun t : ℝ => t ^ (-ν.re - 1 / 2) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [norm_cpow_eq_rpow_re_of_pos ht, Real.norm_of_nonneg (by positivity), one_mul]
        simp
      have h3 := (h1.const_mul_left (((√(2 / π) : ℝ) : ℂ)⁻¹)).mul ((tendsto_besselK_scaled_atTop ν).isBigO_one ℝ)
      simp only [mul_one] at h3
      refine h3.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [exp_mul_cpow_mul_besselK_eq (-ν) ν ht]
    have hg : IntegrableAtFilter (fun t : ℝ => t ^ (-ν.re - 1 / 2)) atTop :=
      ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by linarith) one_pos⟩
    exact (LocallyIntegrableOn.integrableOn_of_isBigO_atTop (hcont.locallyIntegrableOn measurableSet_Ici) ho hg).mono_set Ioi_subset_Ici_self
  refine ⟨hint, ?_⟩
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => cexp t * (t : ℂ) ^ (-ν + 1) / (1 - 2 * ν) *
      (besselK ν t + besselK (ν - 1) t)) (cexp t * (t : ℂ) ^ (-ν) * besselK ν t) t := fun t ht => by
    have h := ((dlmf_10_43_3 0 (cexp (-(ν * π * I))) ν (s := 1) (by norm_num) (ofReal_mem_slitPlane ht)).2 h2).comp_ofReal
    simpa only [(modBesselZ_K ν _).1, (modBesselZ_K ν _).2.2, one_mul, sub_neg_eq_add] using h
  have hlim : Tendsto (fun t : ℝ => cexp t * (t : ℂ) ^ (-ν + 1) / (1 - 2 * ν) * (besselK ν t + besselK (ν - 1) t))
      atTop (𝓝 0) := by
    have a := tendsto_ofReal_cpow_atTop (c := -ν + 1 - 1 / 2) (by simp; linarith)
    have b : ∀ μ, Tendsto (fun t : ℝ => cexp t * (t : ℂ) ^ (-ν + 1) * besselK μ t) atTop (𝓝 0) := fun μ => by
      have h := (a.const_mul (((√(2 / π) : ℝ) : ℂ)⁻¹)).mul (tendsto_besselK_scaled_atTop μ)
      rw [mul_zero, zero_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [exp_mul_cpow_mul_besselK_eq (-ν + 1) μ ht]
    have h := ((b ν).add (b (ν - 1))).div_const (1 - 2 * ν)
    rw [add_zero, zero_div] at h
    exact h.congr fun t => by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd x hx).continuousAt.continuousWithinAt (fun t ht => hd t (hx.trans ht)) hint hlim,
    show 2 * ν - 1 = -(1 - 2 * ν) by ring, div_neg]
  ring

end Azurite.DLMF
