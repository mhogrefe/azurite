/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section51
public import Azurite.Texts.DLMF.Chapter10.Section30

@[expose] public section

/-!
# DLMF §10.52: Limiting forms of the spherical Bessel functions

* (i) `z → 0`, from every direction: **10.52.1**, **10.52.2** (`dlmf_10_52_1`, `dlmf_10_52_2`), from the limits of §10.47(iii) and
  `Γ(n + ½) = (2n − 1)!!√π/2ⁿ`. The convention `(−1)!! = 1` agrees with `(2 * 0 - 1)‼ = 0‼ = 1` in `ℕ`.
* (ii) `z → ∞`: **10.52.3** (`dlmf_10_52_3`), **10.52.4** (`dlmf_10_52_4`) and **10.52.6** (`dlmf_10_52_6`) hold as `|z| → ∞` in any
  manner, without restriction on `ph z`; for 10.52.3 the bound holds for all `|z| ≥ 1` (`dlmf_10_52_3_bound`), because the expansions
  10.49.6, 10.49.7 are finite. **10.52.5** (`dlmf_10_52_5`) holds in the sector `|ph z| ≤ ½π − δ`, and more generally as `ℜz → +∞`
  (`dlmf_10_52_5_re`).
-/

open Complex Filter Topology Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

/-! ### (i) `z → 0` -/

/-- `Γ(n + ½) = (2n − 1)!!√π/2ⁿ`. -/
theorem cGamma_nat_add_half (n : ℕ) :
    Gamma ((n : ℂ) + 1 / 2) = ((2 * n - 1)‼ : ℂ) * ((√π : ℝ) : ℂ) / 2 ^ n := by
  have h := congrArg ((↑) : ℝ → ℂ) (Real.Gamma_nat_add_half n)
  rw [← Complex.Gamma_ofReal] at h
  push_cast at h
  exact h

theorem doubleFactorial_cast_ne_zero (n : ℕ) : ((n‼ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos n).ne'

theorem isEquivalent_zero_of_div {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (n : ℕ)
    (h : Tendsto (fun z => f z / z ^ n) (𝓝[≠] 0) (𝓝 c)) : f ~[𝓝[≠] 0] fun z => c * z ^ n := by
  have := isEquivalent_of_tendsto_mul (f := f) (g := fun z => (z ^ n)⁻¹) hc
    (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => inv_ne_zero (pow_ne_zero n hz)) h
  simpa only [inv_inv] using this

/-- **DLMF 10.52.1**. -/
theorem dlmf_10_52_1 (n : ℕ) :
    sphJ n ~[𝓝[≠] 0] (fun z => z ^ n / ((2 * n + 1)‼ : ℂ)) ∧
    sphI1 n ~[𝓝[≠] 0] (fun z => z ^ n / ((2 * n + 1)‼ : ℂ)) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hd := doubleFactorial_cast_ne_zero (2 * n + 1)
  have e : ((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * (Gamma (n + 3 / 2))⁻¹ = ((2 * n + 1)‼ : ℂ)⁻¹ := by
    have h := cGamma_nat_add_half (n + 1)
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show (((n + 1 : ℕ) : ℂ) + 1 / 2) = n + 3 / 2 by push_cast; ring] at h
    rw [h, div_pow, one_pow, pow_succ]
    field_simp
  have h := sphJ_sphI1_at_zero n
  rw [e] at h
  have hf : (fun z : ℂ => z ^ n / ((2 * n + 1)‼ : ℂ)) = fun z => ((2 * n + 1)‼ : ℂ)⁻¹ * z ^ n := by
    funext z; rw [div_eq_mul_inv, mul_comm]
  rw [hf]
  exact ⟨isEquivalent_zero_of_div (inv_ne_zero hd) n h.1, isEquivalent_zero_of_div (inv_ne_zero hd) n h.2⟩

/-- **DLMF 10.52.2**. -/
theorem dlmf_10_52_2 (n : ℕ) {f : ℂ → ℂ} (hf : f ∈ [fun z => -sphY n z, fun z => I * sphH1 n z, fun z => -I * sphH2 n z,
      fun z => (-1) ^ n * sphI2 n z, fun z => 2 / π * sphK n z]) :
    f ~[𝓝[≠] 0] fun z => ((2 * n - 1)‼ : ℂ) / z ^ (n + 1) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  obtain ⟨hy, hk⟩ := sphY_sphK_at_zero n
  rw [cGamma_nat_add_half] at hy hk
  set d := ((2 * n - 1)‼ : ℂ) with hd
  have hd0 : d ≠ 0 := doubleFactorial_cast_ne_zero _
  rw [show -(2 ^ n * (d * ((√π : ℝ) : ℂ) / 2 ^ n) / ((√π : ℝ) : ℂ)) = -d by field_simp] at hy
  rw [show 2 ^ n / 2 * ((√π : ℝ) : ℂ) * (d * ((√π : ℝ) : ℂ) / 2 ^ n) = π / 2 * d by rw [← hs2]; field_simp] at hk
  have h0 : ∀ {g : ℂ → ℂ}, Continuous g → Tendsto (fun z : ℂ => z ^ (n + 1) * g z) (𝓝[≠] 0) (𝓝 0) := fun {g} hg => by
    have := ((continuous_pow (n + 1)).mul hg).tendsto 0
    simp only [Pi.mul_apply, zero_pow n.succ_ne_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hj := h0 (continuous_sphJ n)
  have hi := h0 (continuous_sphI1 n)
  suffices h : Tendsto (fun z => z ^ (n + 1) * f z) (𝓝[≠] 0) (𝓝 d) by
    refine (isEquivalent_of_tendsto_mul (g := fun z => z ^ (n + 1)) hd0
      (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => pow_ne_zero _ hz) (h.congr fun z => mul_comm _ _))
  have key : ∀ {a b : ℂ} {g : ℂ → ℂ}, Tendsto g (𝓝[≠] 0) (𝓝 a) → a = b →
      (∀ z ≠ 0, g z = z ^ (n + 1) * f z) → Tendsto (fun z => z ^ (n + 1) * f z) (𝓝[≠] 0) (𝓝 b) :=
    fun h e he => e ▸ h.congr' (eventually_nhdsWithin_of_forall he)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact key hy.neg (neg_neg d) fun z _ => by ring
  · refine key ((hj.const_mul I).sub hy) (by ring) fun z hz => ?_
    beta_reduce
    rw [(dlmf_10_47_10 n hz).1]; linear_combination (-(z ^ (n + 1) * sphY n z)) * I_sq
  · refine key ((hj.const_mul (-I)).sub hy) (by ring) fun z hz => ?_
    beta_reduce
    rw [(dlmf_10_47_10 n hz).2]; linear_combination (-(z ^ (n + 1) * sphY n z)) * I_sq
  · refine key ((hi.const_mul ((-1) ^ n)).add (hk.const_mul (2 / (π : ℂ)))) (by field_simp; ring) fun z hz => ?_
    beta_reduce
    rw [sphI2_eq_add n hz]
    linear_combination (-(2 / π * z ^ (n + 1) * sphK n z)) * neg_one_pow_sq n
  · exact key (hk.const_mul (2 / (π : ℂ))) (by field_simp) fun z _ => by ring

/-! ### (ii) `z → ∞` -/

/-- `T_n(x) = 1 + O(x)` for `|x| ≤ 1`. -/
theorem norm_sphT_sub_one_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℂ, ‖x‖ ≤ 1 → ‖sphT n x - 1‖ ≤ C * ‖x‖ := by
  refine ⟨∑ k ∈ Finset.range n, ‖hankelA (n + 1 / 2) (k + 1)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x hx => ?_⟩
  rw [sphT, Finset.sum_range_succ', hankelA_zero, pow_zero, mul_one, add_sub_cancel_right, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)) (norm_nonneg _)

/-- `𝗁⁽¹⁾_n(z) = i^{−n−1}e^{iz}/z + e^{−ℑz}O(z^{−2})` and `𝗁⁽²⁾_n(z) = i^{n+1}e^{−iz}/z + e^{ℑz}O(z^{−2})`, for all `|z| ≥ 1`. -/
theorem sphH_sub_le (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
    ‖sphH1 n z - (I ^ (n + 1))⁻¹ * cexp (I * z) / z‖ ≤ C * (Real.exp |z.im| / ‖z‖ ^ 2) ∧
    ‖sphH2 n z - I ^ (n + 1) * cexp (-(I * z)) / z‖ ≤ C * (Real.exp |z.im| / ‖z‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := norm_sphT_sub_one_le n
  refine ⟨C, hC, fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hz' : z ≠ 0 := norm_pos_iff.1 hz0
  have core : ∀ a w x : ℂ, ‖a‖ = 1 → ‖x‖ = 1 → w.re ≤ |z.im| →
      ‖a * cexp w / z * sphT n (x / z) - a * cexp w / z‖ ≤ C * (Real.exp |z.im| / ‖z‖ ^ 2) := fun a w x ha hx hw => by
    have h1 : ‖x / z‖ = ‖z‖⁻¹ := by rw [norm_div, hx, one_div]
    have h2 := h (x / z) (by rw [h1]; exact inv_le_one_of_one_le₀ hz)
    rw [h1] at h2
    rw [show a * cexp w / z * sphT n (x / z) - a * cexp w / z = a * cexp w / z * (sphT n (x / z) - 1) by ring, norm_mul,
      norm_div, norm_mul, ha, one_mul, Complex.norm_exp]
    calc Real.exp w.re / ‖z‖ * ‖sphT n (x / z) - 1‖ ≤ Real.exp |z.im| / ‖z‖ * (C * ‖z‖⁻¹) := by gcongr
      _ = C * (Real.exp |z.im| / ‖z‖ ^ 2) := by field_simp
  have hm : ((-I : ℂ) ^ (n + 1))⁻¹ = I ^ (n + 1) := by rw [← inv_pow, inv_neg, inv_I, neg_neg]
  constructor
  · rw [sphH1_eq_sphT n hz']
    exact core _ _ _ (by simp) (by simp) (by simpa using neg_le_abs z.im)
  · rw [sphH2_eq_sphT n hz', hm]
    exact core _ _ _ (by simp) (by simp) (by simpa using le_abs_self z.im)

/-- **DLMF 10.52.3** with one constant for all `|z| ≥ 1`, whatever the phase. -/
theorem dlmf_10_52_3_bound (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
    ‖sphJ n z - z⁻¹ * Complex.sin (z - 1 / 2 * n * π)‖ ≤ C * (Real.exp |z.im| / ‖z‖ ^ 2) ∧
    ‖sphY n z - -(z⁻¹ * Complex.cos (z - 1 / 2 * n * π))‖ ≤ C * (Real.exp |z.im| / ‖z‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := sphH_sub_le n
  refine ⟨C, hC, fun z hz => ?_⟩
  have hz' : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hz)
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  obtain ⟨h1, h2⟩ := h z hz
  have e1 : (I ^ (n + 1))⁻¹ * cexp (I * z) = -I * cexp ((z - 1 / 2 * n * π) * I) := by
    rw [cexp_sub_half_pi, pow_succ, mul_inv, inv_I]; ring
  have e2 : I ^ (n + 1) * cexp (-(I * z)) = I * cexp (-(z - 1 / 2 * n * π) * I) := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_neg, cexp_sub_half_pi, mul_inv, inv_inv, pow_succ]; ring
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨b1, b2⟩ := dlmf_10_47_10 n hz'
  set θ := z - 1 / 2 * n * π
  set X := sphH1 n z - -I * cexp (θ * I) / z with hX
  set Y := sphH2 n z - I * cexp (-θ * I) / z with hY
  have t : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖(a * X + b * Y) / 2‖ ≤ C * (Real.exp |z.im| / ‖z‖ ^ 2) := fun a b ha hb => by
    rw [norm_div, RCLike.norm_ofNat]
    have := norm_add_le (a * X) (b * Y)
    rw [norm_mul, norm_mul, ha, hb, one_mul, one_mul] at this
    linarith
  constructor
  · rw [show sphJ n z - z⁻¹ * Complex.sin θ = (1 * X + 1 * Y) / 2 by
      rw [hX, hY, b1, b2, Complex.sin]; field_simp; ring]
    exact t 1 1 (by simp) (by simp)
  · rw [show sphY n z - -(z⁻¹ * Complex.cos θ) = (-I * X + I * Y) / 2 by
      rw [hX, hY, b1, b2, Complex.cos]; field_simp; ring_nf; simp only [I_sq]; ring]
    exact t (-I) I (by simp) (by simp)

/-- **DLMF 10.52.3**, as `z → ∞` in any manner. -/
theorem dlmf_10_52_3 (n : ℕ) :
    (fun z => sphJ n z - z⁻¹ * Complex.sin (z - 1 / 2 * n * π)) =O[Bornology.cobounded ℂ]
      (fun z => Real.exp |z.im| * ‖z‖ ^ (-2 : ℤ)) ∧
    (fun z => sphY n z - -(z⁻¹ * Complex.cos (z - 1 / 2 * n * π))) =O[Bornology.cobounded ℂ]
      (fun z => Real.exp |z.im| * ‖z‖ ^ (-2 : ℤ)) := by
  obtain ⟨C, -, h⟩ := dlmf_10_52_3_bound n
  have hn := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1
  have e : ∀ z : ℂ, ‖Real.exp |z.im| * ‖z‖ ^ (-2 : ℤ)‖ = Real.exp |z.im| / ‖z‖ ^ 2 := fun z => by
    rw [Real.norm_of_nonneg (by positivity), zpow_neg, div_eq_mul_inv]; norm_cast
  exact ⟨IsBigO.of_bound C (hn.mono fun z hz => by rw [e]; exact (h z hz).1),
    IsBigO.of_bound C (hn.mono fun z hz => by rw [e]; exact (h z hz).2)⟩

theorem isEquivalent_of_mul_exp {f : ℂ → ℂ} {l : Filter ℂ} {c : ℂ} (hc : c ≠ 0) (hl : ∀ᶠ z in l, z ≠ 0) {w : ℂ → ℂ}
    (h : Tendsto (fun z => z * cexp (-w z) * f z) l (𝓝 c)) : f ~[l] fun z => c * z⁻¹ * cexp (w z) := by
  refine (isEquivalent_of_tendsto_mul (g := fun z => z * cexp (-w z)) hc
    (hl.mono fun z hz => mul_ne_zero hz (Complex.exp_ne_zero _)) (h.congr fun z => mul_comm _ _)).congr_right ?_
  exact Eventually.of_forall fun z => by
    beta_reduce
    rw [mul_inv, Complex.exp_neg, inv_inv, mul_assoc]

theorem eventually_cobounded_ne_zero : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 :=
  ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0).mono fun _ hz => norm_pos_iff.1 hz

/-- **DLMF 10.52.4**, as `z → ∞` in any manner. -/
theorem dlmf_10_52_4 (n : ℕ) :
    sphH1 n ~[Bornology.cobounded ℂ] (fun z => I ^ (-(n : ℤ) - 1) * z⁻¹ * cexp (I * z)) ∧
    sphH2 n ~[Bornology.cobounded ℂ] (fun z => I ^ (n + 1) * z⁻¹ * cexp (-(I * z))) := by
  refine ⟨isEquivalent_of_mul_exp (zpow_ne_zero _ I_ne_zero) eventually_cobounded_ne_zero (sphH1_at_infty n),
    isEquivalent_of_mul_exp (pow_ne_zero _ I_ne_zero) eventually_cobounded_ne_zero ?_⟩
  simpa only [neg_neg] using sphH2_at_infty n

/-- **DLMF 10.52.6**, as `z → ∞` in any manner. -/
theorem dlmf_10_52_6 (n : ℕ) :
    sphK n ~[Bornology.cobounded ℂ] fun z => 1 / 2 * π * z⁻¹ * cexp (-z) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine isEquivalent_of_mul_exp (mul_ne_zero (by norm_num) hπ) eventually_cobounded_ne_zero ?_
  simpa only [neg_neg, show (1 / 2 * π : ℂ) = π / 2 by ring] using sphK_at_infty n

theorem comap_re_atTop_le_cobounded : comap re atTop ≤ Bornology.cobounded ℂ := by
  rw [← tendsto_id', ← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_atTop_mono (fun z => (le_abs_self _).trans (abs_re_le_norm z)) tendsto_comap

/-- `ze^{−z}𝗂⁽²⁾_n(z) → ½` as `ℜz → +∞`. -/
theorem sphI2_at_infty (n : ℕ) :
    Tendsto (fun z : ℂ => z * cexp (-z) * sphI2 n z) (comap re atTop) (𝓝 (1 / 2)) := by
  have h3 : Tendsto (fun z : ℂ => cexp (-(2 * z))) (comap re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap.const_mul_atTop two_pos)
  have h := (sphI1_at_infty n).add
    ((h3.mul ((sphK_at_infty n).mono_left comap_re_atTop_le_cobounded)).const_mul ((-1) ^ n * (2 / (π : ℂ))))
  rw [zero_mul, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [comap_re_atTop_le_cobounded eventually_cobounded_ne_zero] with z hz
  have he : cexp (-(2 * z)) * cexp z = cexp (-z) := by rw [← Complex.exp_add]; congr 1; ring
  rw [sphI2_eq_add n hz, ← he]
  ring

/-- **DLMF 10.52.5**, as `ℜz → +∞`. -/
theorem dlmf_10_52_5_re (n : ℕ) :
    sphI1 n ~[comap re atTop] (fun z => 1 / 2 * z⁻¹ * cexp z) ∧
    sphI2 n ~[comap re atTop] (fun z => 1 / 2 * z⁻¹ * cexp z) :=
  have h0 := comap_re_atTop_le_cobounded eventually_cobounded_ne_zero
  ⟨isEquivalent_of_mul_exp (by norm_num) h0 (sphI1_at_infty n), isEquivalent_of_mul_exp (by norm_num) h0 (sphI2_at_infty n)⟩

/-- In a sector `|ph z| ≤ ½π − δ`, `z → ∞` means `ℜz → +∞`. -/
theorem cobounded_inf_sector_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ} ≤ comap re atTop := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  refine tendsto_iff_comap.1 (tendsto_atTop_mono' _ ?_
    ((tendsto_norm_cobounded_atTop.mono_left inf_le_left).const_mul_atTop hs))
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  rw [← Complex.norm_mul_cos_arg z, mul_comm, ← Real.cos_abs, ← Real.cos_pi_div_two_sub]
  exact mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz) (norm_nonneg _)

/-- **DLMF 10.52.5**, `|ph z| ≤ ½π − δ`. -/
theorem dlmf_10_52_5 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    sphI1 n ~[Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}] sphI2 n ∧
    sphI2 n ~[Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}] fun z => 1 / 2 * z⁻¹ * cexp z := by
  have hl := cobounded_inf_sector_le hδ hδ'
  have h := dlmf_10_52_5_re n
  exact ⟨(h.1.trans h.2.symm).mono hl, h.2.mono hl⟩

end Azurite.DLMF
