/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section10
public import Azurite.Texts.DLMF.Chapter2.Section11ExpintAsymp
public import Azurite.Texts.DLMF.Chapter2.Section1Generalized
public import Azurite.Texts.DLMF.Chapter5.Section11Gstar
public import Azurite.Texts.DLMF.Chapter1.Section14TableCos

@[expose] public section

/-!
# §8.11(i), (ii): asymptotic expansions for large `z` and for large `a`

**(i)** `Γ(a, z)` at `z = e^w` on the Riemann surface of the logarithm is
`incGammaUpperW a w = eiP (1 − a) w = ∫_z^∞ e^{−t} t^{a−1} dt` (§2.11(ii)), for every `a`; on the
principal sheet it is `incGammaUpper` (`incGammaUpperW_log`). The remainder `R_n` of 8.11.2 is
`incGammaRemW` (`incGammaRem` on the principal sheet). Since `u_k = (−1)^k (1 − a)_k`, 8.11.3 is
2.11.6 for `E_{1−a}(z) = z^{−a} Γ(a, z)` (`dlmf_8_11_3`).

For real `a` and `x > 0`, iterating 8.8.2 gives `R_n(a, x) = (u_n/xⁿ) R(a − n, x)` with
`R(b, x) = x^{1−b} e^x Γ(b, x)` (`incGammaRemR_eq`). By 8.10.1, `0 < R(a − n, x) ≤ 1` when
`n ≥ a − 1`: `R_n` has the sign of `u_n/xⁿ` and is at most it in absolute value
(`incGammaRemR_bound`).

**(ii)** 8.11.4 is 8.5.1 (`dlmf_8_11_4`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 8.11.1 -/

/-- **DLMF 8.11.1**: `u_k = (a − 1)(a − 2)⋯(a − k)`. -/
noncomputable def incGammaU (a : ℂ) (k : ℕ) : ℂ := ∏ j ∈ Finset.range k, (a - 1 - j)

/-- **DLMF 8.11.1**: `u_k = (−1)^k (1 − a)_k`. -/
theorem dlmf_8_11_1 (a : ℂ) (k : ℕ) :
    incGammaU a k = (-1) ^ k * (ascPochhammer ℂ k).eval (1 - a) := by
  induction k with
  | zero => simp [incGammaU]
  | succ k ih =>
    rw [incGammaU, Finset.prod_range_succ, ← incGammaU, ih, ascPochhammer_succ_eval, pow_succ]
    ring

/-! ### Bounds for the ray integral -/

theorem integral_exp_mul_one_add_rpow_le (q : ℝ) {x : ℝ} (hx : max q 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * (1 + t) ^ q ≤ 1 / (x - max q 0) := by
  set m := max q 0 with hm
  have hb : 0 < x - m := by linarith
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx
  rw [← integral_exp_neg_mul_Ioi hb]
  refine setIntegral_mono_on ((integrableOn_one_add_rpow_mul_exp_neg_mul q hx0).congr_fun
    (fun t _ => by ring) measurableSet_Ioi) (integrableOn_exp_neg_mul_Ioi hb) measurableSet_Ioi
    fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have h1 : (1 + t) ^ q ≤ Real.exp (m * t) := by
    calc (1 + t) ^ q ≤ (1 + t) ^ m :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      _ ≤ (Real.exp t) ^ m :=
          Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp t]) (le_max_right _ _)
      _ = Real.exp (m * t) := by rw [← Real.exp_mul, mul_comm]
  calc Real.exp (-(x * t)) * (1 + t) ^ q ≤ Real.exp (-(x * t)) * Real.exp (m * t) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-((x - m) * t)) := by rw [← Real.exp_add]; ring_nf

theorem norm_incGammaRayIntegral_le (a : ℂ) {x : ℝ} (hx : max (a.re - 1) 0 < x) :
    ‖incGammaRayIntegral a x‖ ≤ 1 / (x - max (a.re - 1) 0) := by
  refine (norm_integral_le_integral_norm _).trans
    (Eq.trans_le ?_ (integral_exp_mul_one_add_rpow_le _ hx))
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_mul, norm_ray_cpow (le_of_lt ht), Complex.norm_exp]
  congr 2
  simp

theorem tendsto_incGammaUpper_atTop (a : ℂ) :
    Tendsto (fun x : ℝ => incGammaUpper a x) atTop (𝓝 0) := by
  set m := max (a.re - 1) 0 with hm
  have hlim : Tendsto (fun x : ℝ => x ^ a.re * Real.exp (-1 * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re 1 one_pos
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (m + 1)] with x hx
  have hm0 : 0 ≤ m := le_max_right _ _
  have hx0 : 0 < x := by linarith
  rw [incGammaUpper_ofReal_eq_ray a hx0, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0,
    Complex.norm_exp]
  have hL := norm_incGammaRayIntegral_le a (show m < x by linarith)
  have hL1 : 1 / (x - m) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hp := Real.rpow_nonneg hx0.le a.re
  simp only [neg_re, ofReal_re]
  calc x ^ a.re * Real.exp (-x) * ‖incGammaRayIntegral a x‖ ≤ x ^ a.re * Real.exp (-x) * 1 :=
        mul_le_mul_of_nonneg_left (hL.trans hL1) (by positivity)
    _ = x ^ a.re * Real.exp (-1 * x) := by ring_nf

/-! ### `Γ(a, z)` on the Riemann surface of the logarithm -/

/-- `Γ(a, z)` at `z = e^w` on the Riemann surface of the logarithm, for every `a`:
`∫_z^∞ e^{−t} t^{a−1} dt = eiP (1 − a) w` (§2.11(ii)). -/
noncomputable def incGammaUpperW (a w : ℂ) : ℂ := eiP (1 - a) w

/-- On the principal sheet it is the principal value. -/
theorem incGammaUpperW_log (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpperW a (log z) = incGammaUpper a z := by
  set Φ : ℂ → ℂ := fun z => incGammaUpperW a (log z) - incGammaUpper a z with hΦ
  have hd : ∀ z ∈ slitPlane, HasDerivAt Φ 0 z := by
    intro z hz
    have hz0 := slitPlane_ne_zero hz
    have h := ((hasDerivAt_eiP (1 - a) (log z)).comp z (hasDerivAt_log hz)).sub
      (hasDerivAt_incGammaUpper a hz)
    refine h.congr_deriv ?_
    rw [eiF, exp_log hz0, show (1 - (1 - a)) * log z = log z * a by ring,
      ← cpow_def_of_ne_zero hz0, cpow_sub _ _ hz0, cpow_one]
    field_simp
    ring
  have hconst : ∀ w ∈ slitPlane, Φ w = Φ 1 := fun w hw =>
    isOpen_slitPlane.is_const_of_deriv_eq_zero isPreconnected_slitPlane
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hw one_mem_slitPlane
  have hlim : Tendsto (fun x : ℝ => Φ x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => incGammaUpperW a (log (x : ℂ))) atTop (𝓝 0) := by
      refine ((tendsto_eiP_atTop (1 - a)).comp Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply, incGammaUpperW]
      rw [ofReal_log hx.le]
    simpa using h1.sub (tendsto_incGammaUpper_atTop a)
  have hev : ∀ᶠ x : ℝ in atTop, Φ x = Φ 1 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact hconst x (ofReal_mem_slitPlane.2 hx)
  have h1 : Φ 1 = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)
  have h2 := hconst z hz
  rw [h1] at h2
  simpa [hΦ, sub_eq_zero] using h2

/-! ### 8.11.2, 8.11.3 -/

/-- `R_n(a, z)` of **8.11.2** at `z = e^w` on the Riemann surface:
`z^{1−a} e^z Γ(a, z) − ∑_{k<n} u_k/zᵏ`. -/
noncomputable def incGammaRemW (a : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  cexp ((1 - a) * w) * cexp (cexp w) * incGammaUpperW a w -
    ∑ k ∈ Finset.range n, incGammaU a k / cexp w ^ k

/-- `R_n(a, z)` of **8.11.2**, principal values. -/
noncomputable def incGammaRem (a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  z ^ (1 - a) * cexp z * incGammaUpper a z - ∑ k ∈ Finset.range n, incGammaU a k / z ^ k

theorem incGammaRemW_log (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaRemW a n (log z) = incGammaRem a n z := by
  have hz0 := slitPlane_ne_zero hz
  rw [incGammaRemW, incGammaRem, incGammaUpperW_log a hz, exp_log hz0, cpow_def_of_ne_zero hz0,
    mul_comm (log z)]

/-- **DLMF 8.11.2** on the Riemann surface (`z = e^w`, `z^{a−1} = e^{(a−1)w}`). -/
theorem dlmf_8_11_2_W (a : ℂ) (n : ℕ) (w : ℂ) :
    incGammaUpperW a w = cexp ((a - 1) * w) * cexp (-cexp w) *
      (∑ k ∈ Finset.range n, incGammaU a k / cexp w ^ k + incGammaRemW a n w) := by
  have h1 : cexp ((a - 1) * w) * cexp ((1 - a) * w) = 1 := by
    rw [← Complex.exp_add, show (a - 1) * w + (1 - a) * w = 0 by ring, Complex.exp_zero]
  have h2 : cexp (-cexp w) * cexp (cexp w) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [incGammaRemW]
  linear_combination (-(incGammaUpperW a w * cexp (-cexp w) * cexp (cexp w))) * h1 -
    incGammaUpperW a w * h2

/-- **DLMF 8.11.2**: `Γ(a, z) = z^{a−1} e^{−z} (∑_{k<n} u_k/zᵏ + R_n(a, z))` (principal values). -/
theorem dlmf_8_11_2 (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    incGammaUpper a z = z ^ (a - 1) * cexp (-z) *
      (∑ k ∈ Finset.range n, incGammaU a k / z ^ k + incGammaRem a n z) := by
  have h1 : z ^ (a - 1) * z ^ (1 - a) = 1 := by
    rw [← cpow_add _ _ hz, show a - 1 + (1 - a) = 0 by ring, cpow_zero]
  have h2 : cexp (-z) * cexp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [incGammaRem]
  linear_combination (-(incGammaUpper a z * cexp (-z) * cexp z)) * h1 - incGammaUpper a z * h2

/-- **DLMF 8.11.3**: `R_n(a, z) = O(z^{−n})` as `z → ∞` in `|ph z| ≤ 3π/2 − δ` (on the Riemann
surface, `z = e^w`, `ph z = ℑw`), for every `a`. -/
theorem dlmf_8_11_3 (a : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → 0 ≤ w.re →
      ‖incGammaRemW a n w‖ ≤ C / ‖cexp w‖ ^ n := by
  obtain ⟨C, hC⟩ := dlmf_2_11_6 (1 - a) n hδ hδ'
  refine ⟨C, fun w h1 h2 => ?_⟩
  have h := hC w h1 h2
  have hz0 : cexp w ≠ 0 := Complex.exp_ne_zero w
  have e1 : cexp w * cexp ((1 - a - 1) * w) = cexp ((1 - a) * w) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (cexp w) * cexp (-cexp w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have key : incGammaRemW a n w = cexp w * cexp (cexp w) * (genExpInt (1 - a) w -
      cexp (-cexp w) / cexp w * ∑ s ∈ Finset.range n,
        (-1) ^ s * (ascPochhammer ℂ s).eval (1 - a) / cexp w ^ s) := by
    simp only [incGammaRemW, incGammaUpperW, genExpInt, dlmf_8_11_1]
    rw [← e1]
    field_simp
    linear_combination (∑ s ∈ Finset.range n, (-1) ^ s * (ascPochhammer ℂ s).eval (1 - a) /
      cexp w ^ s) * e2
  rw [key, norm_mul, norm_mul]
  have hn : 0 < ‖cexp w‖ := norm_pos_iff.2 hz0
  have he : ‖cexp (cexp w)‖ * ‖cexp (-cexp w)‖ = 1 := by rw [← norm_mul, e2, norm_one]
  calc ‖cexp w‖ * ‖cexp (cexp w)‖ * ‖_‖
      ≤ ‖cexp w‖ * ‖cexp (cexp w)‖ * (C * (‖cexp (-cexp w)‖ / ‖cexp w‖ ^ (n + 1))) := by
        gcongr
    _ = C / ‖cexp w‖ ^ n := by
        rw [pow_succ]
        field_simp
        linear_combination C * he

/-! ### Real `a` and `x` -/

/-- `u_k` for real `a`. -/
noncomputable def incGammaUR (a : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (a - 1 - j)

theorem incGammaU_ofReal (a : ℝ) (k : ℕ) : incGammaU a k = incGammaUR a k := by
  simp [incGammaU, incGammaUR]

theorem incGammaUR_succ (a : ℝ) (k : ℕ) :
    incGammaUR a (k + 1) = (a - 1) * incGammaUR (a - 1) k := by
  rw [incGammaUR, Finset.prod_range_succ', incGammaUR]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => by ring

/-- `R_n(a, x)` for real `a`, `x > 0`. -/
noncomputable def incGammaRemR (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  incGammaRatio a x - ∑ k ∈ Finset.range n, incGammaUR a k / x ^ k

theorem incGammaRem_ofReal (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    incGammaRem a n x = incGammaRemR a n x := by
  rw [incGammaRem, incGammaRemR, incGammaRatio, incGammaUpper_ofReal a hx.le,
    show (1 : ℂ) - a = ((1 - a : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le,
    ← Complex.ofReal_exp]
  simp only [incGammaU_ofReal]
  push_cast
  ring

/-- `R_n(a, x) = (u_n/xⁿ) R(a − n, x)`, from 8.8.2. -/
theorem incGammaRemR_eq : ∀ (n : ℕ) (a : ℝ) {x : ℝ}, 0 < x →
    incGammaRemR a n x = incGammaUR a n / x ^ n * incGammaRatio (a - n) x
  | 0, a, x, hx => by simp [incGammaRemR, incGammaUR]
  | n + 1, a, x, hx => by
    have ih := incGammaRemR_eq n (a - 1) hx
    rw [incGammaRemR] at ih ⊢
    rw [Finset.sum_range_succ', incGammaRatio_rec a hx]
    simp only [incGammaUR_succ, pow_succ]
    have hu0 : incGammaUR a 0 = 1 := by simp [incGammaUR]
    rw [hu0, pow_zero, div_one, show a - ((n + 1 : ℕ) : ℝ) = a - 1 - n by push_cast; ring]
    have hx0 : x ≠ 0 := hx.ne'
    have hs : ∑ k ∈ Finset.range n, (a - 1) * incGammaUR (a - 1) k / (x ^ k * x) =
        (a - 1) / x * ∑ k ∈ Finset.range n, incGammaUR (a - 1) k / x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : x ^ k ≠ 0 := pow_ne_zero _ hx0
      field_simp
    rw [hs]
    have ih' : incGammaRatio (a - 1) x = ∑ k ∈ Finset.range n, incGammaUR (a - 1) k / x ^ k +
        incGammaUR (a - 1) n / x ^ n * incGammaRatio (a - 1 - n) x := by
      linarith
    rw [ih']
    field_simp
    ring

/-- **§8.11(i)**: for real `a`, `x > 0` and `n ≥ a − 1`, `R_n(a, x) = θ u_n/xⁿ` with
`0 < θ ≤ 1`: `R_n` has the sign of the first neglected term and is at most it in absolute
value. -/
theorem incGammaRemR_bound {a : ℝ} {n : ℕ} (hn : a - 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ incGammaRemR a n x = θ * (incGammaUR a n / x ^ n) := by
  refine ⟨incGammaRatio (a - n) x, incGammaRatio_pos _ hx, incGammaRatio_le_one (by linarith) hx,
    ?_⟩
  rw [incGammaRemR_eq n a hx, mul_comm]

theorem abs_incGammaRemR_le {a : ℝ} {n : ℕ} (hn : a - 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    |incGammaRemR a n x| ≤ |incGammaUR a n / x ^ n| := by
  obtain ⟨θ, h0, h1, h⟩ := incGammaRemR_bound hn hx
  rw [h, abs_mul, abs_of_pos h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

/-! ### 8.11.4 -/

/-- **DLMF 8.11.4**: `γ(a, z) = z^a e^{−z} ∑ zᵏ/(a)_{k+1}`, `a ≠ 0, −1, −2, …` (continued `γ`,
`z ∉ (−∞, 0]`). -/
theorem dlmf_8_11_4 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont a z = z ^ a * cexp (-z) * ∑' k : ℕ, z ^ k / (ascPochhammer ℂ (k + 1)).eval a := by
  rw [incGammaLowerCont_eq_series ha hz, incGammaSeries_eq ha, incGammaKummerSum]
  ring

/-- **DLMF 8.11.4**, principal `γ`, `ℜa > 0`, every `z`. -/
theorem dlmf_8_11_4_principal {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    incGammaLower a z = z ^ a * cexp (-z) * ∑' k : ℕ, z ^ k / (ascPochhammer ℂ (k + 1)).eval a := by
  have ha' : ∀ n : ℕ, a ≠ -n := fun n h => add_natCast_ne_zero_of_re_pos ha n (by rw [h]; ring)
  have ha0 : a ≠ 0 := by simpa using ha' 0
  rw [(dlmf_8_5_1_principal ha z).1, kummerM_one_one_add ha', incGammaKummerSum]
  field_simp

/-! ### 8.11.4 as `a → ∞` and 8.11.5 -/

/-- In `|ph a| ≤ π − δ`: `|a + m| ≥ sin(δ/2) |a|` for `m ∈ ℕ`. -/
theorem norm_add_natCast_ge {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) {a : ℂ} (ha : |arg a| ≤ π - δ)
    (m : ℕ) : Real.sin (δ / 2) * ‖a‖ ≤ ‖a + m‖ := by
  have hs0 : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc : -Real.cos (δ / 2) ≤ Real.cos (arg a) := by
    rw [← Real.cos_abs (arg a), ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)
  have hre : -(‖a‖ * Real.cos (δ / 2)) ≤ a.re := by
    rw [← norm_mul_cos_arg a]; nlinarith [norm_nonneg a]
  have hs2 := Real.sin_sq_add_cos_sq (δ / 2)
  have hN : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hM : ‖a + m‖ ^ 2 = (a.re + m) ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq : (Real.sin (δ / 2) * ‖a‖) ^ 2 ≤ ‖a + m‖ ^ 2 := by
    rw [hM, mul_pow]
    nlinarith [sq_nonneg ((m : ℝ) - ‖a‖ * Real.cos (δ / 2)), norm_nonneg a]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

theorem norm_ascPochhammer_add_ge {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) {a : ℂ}
    (ha : |arg a| ≤ π - δ) (n : ℕ) : ∀ k : ℕ,
    ‖(ascPochhammer ℂ n).eval a‖ * (Real.sin (δ / 2) * ‖a‖) ^ k ≤
      ‖(ascPochhammer ℂ (n + k)).eval a‖
  | 0 => by simp
  | k + 1 => by
    have hs0 : 0 ≤ Real.sin (δ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← add_assoc, ascPochhammer_succ_eval, norm_mul, pow_succ, ← mul_assoc]
    have h := norm_add_natCast_ge hδ hδπ ha (n + k)
    exact mul_le_mul (norm_ascPochhammer_add_ge hδ hδπ ha n k) h (by positivity) (norm_nonneg _)

theorem ne_neg_natCast_of_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) {a : ℂ} (ha0 : a ≠ 0)
    (ha : |arg a| ≤ π - δ) : ∀ m : ℕ, a ≠ -m := by
  intro m hm
  have h := norm_add_natCast_ge hδ hδπ ha m
  rw [hm, neg_add_cancel, norm_zero] at h
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : 0 < ‖(-m : ℂ)‖ := by rw [← hm]; exact norm_pos_iff.2 ha0
  nlinarith

/-- The tail of 8.11.4: for `|ph a| ≤ π − δ`, `|a| ≥ 2|z|/sin(δ/2)`,
`|γ(a, z) − z^a e^{−z} ∑_{k<n} zᵏ/(a)_{k+1}| ≤ 2|z|ⁿ |z^a e^{−z}|/|(a)_{n+1}|`. -/
theorem norm_incGammaLowerCont_sub_le {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ ≤ π) {a : ℂ} (ha0 : a ≠ 0) (ha : |arg a| ≤ π - δ)
    (hR : 2 * ‖z‖ / Real.sin (δ / 2) ≤ ‖a‖) :
    ‖incGammaLowerCont a z - z ^ a * cexp (-z) *
        ∑ k ∈ Finset.range n, z ^ k / (ascPochhammer ℂ (k + 1)).eval a‖ ≤
      2 * ‖z‖ ^ n * ‖z ^ a * cexp (-z)‖ / ‖(ascPochhammer ℂ (n + 1)).eval a‖ := by
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ha' := ne_neg_natCast_of_sector hδ hδπ ha0 ha
  have hP := ascPochhammer_eval_ne_zero_of_ne_neg ha'
  have hPn : 0 < ‖(ascPochhammer ℂ (n + 1)).eval a‖ := norm_pos_iff.2 (hP _)
  have hsa : 0 < Real.sin (δ / 2) * ‖a‖ := mul_pos hs (norm_pos_iff.2 ha0)
  have hq : ‖z‖ / (Real.sin (δ / 2) * ‖a‖) ≤ 1 / 2 := by
    rw [div_le_iff₀ hsa]
    rw [div_le_iff₀ hs] at hR
    linarith
  set f : ℕ → ℂ := fun k => z ^ k / (ascPochhammer ℂ (k + 1)).eval a with hf
  set c : ℝ := ‖z‖ ^ n / ‖(ascPochhammer ℂ (n + 1)).eval a‖ with hc
  have hg : ∀ j : ℕ, ‖f (j + n)‖ ≤ c * (1 / 2) ^ j := by
    intro j
    have hlow := norm_ascPochhammer_add_ge hδ hδπ ha (n + 1) j
    rw [show n + 1 + j = j + n + 1 by ring] at hlow
    have hq0 : 0 ≤ ‖z‖ / (Real.sin (δ / 2) * ‖a‖) := by positivity
    have hpow : (‖z‖ / (Real.sin (δ / 2) * ‖a‖)) ^ j ≤ (1 / 2) ^ j := pow_le_pow_left₀ hq0 hq j
    simp only [hf, hc, norm_div, norm_pow]
    have hden : 0 < ‖(ascPochhammer ℂ (n + 1)).eval a‖ * (Real.sin (δ / 2) * ‖a‖) ^ j := by
      positivity
    calc ‖z‖ ^ (j + n) / ‖(ascPochhammer ℂ (j + n + 1)).eval a‖
        ≤ ‖z‖ ^ (j + n) / (‖(ascPochhammer ℂ (n + 1)).eval a‖ * (Real.sin (δ / 2) * ‖a‖) ^ j) :=
          div_le_div_of_nonneg_left (by positivity) hden hlow
      _ = ‖z‖ ^ n / ‖(ascPochhammer ℂ (n + 1)).eval a‖ *
            (‖z‖ / (Real.sin (δ / 2) * ‖a‖)) ^ j := by
          rw [div_pow, pow_add]; field_simp
      _ ≤ ‖z‖ ^ n / ‖(ascPochhammer ℂ (n + 1)).eval a‖ * (1 / 2) ^ j := by gcongr
  have hgeo : HasSum (fun j : ℕ => c * (1 / 2 : ℝ) ^ j) (c * 2) :=
    hasSum_geometric_two.mul_left c
  have hsg : Summable fun j => f (j + n) := Summable.of_norm_bounded hgeo.summable hg
  have hsf : Summable f := (summable_nat_add_iff n).mp hsg
  rw [dlmf_8_11_4 ha' hz, ← hsf.sum_add_tsum_nat_add n]
  rw [show z ^ a * cexp (-z) * (∑ k ∈ Finset.range n, f k + ∑' k, f (k + n)) -
      z ^ a * cexp (-z) * ∑ k ∈ Finset.range n, f k = z ^ a * cexp (-z) * ∑' k, f (k + n) by ring,
    norm_mul]
  have ht := tsum_of_norm_bounded hgeo hg
  calc ‖z ^ a * cexp (-z)‖ * ‖∑' k, f (k + n)‖ ≤ ‖z ^ a * cexp (-z)‖ * (c * 2) := by gcongr
    _ = _ := by rw [hc]; ring

theorem eventually_closedSector {δ : ℝ} (R : ℝ) :
    ∀ᶠ a in Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)),
      a ≠ 0 ∧ |arg a| ≤ π - δ ∧ R ≤ ‖a‖ := by
  have h2 : ∀ᶠ a in Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)), R ≤ ‖a‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop R).filter_mono inf_le_left
  filter_upwards [h2, mem_inf_of_right (mem_principal_self _)] with a hR hX
  simp only [closedSectorDLMF, mem_ofPred_eq, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one] at hX
  exact ⟨hX.1, hX.2, hR⟩

/-- **DLMF 8.11.4** as a generalized asymptotic expansion (§2.1(v)) as `a → ∞` in
`|ph a| ≤ π − δ`, scale `z^a e^{−z}/(a)_{n+1}` (`z ∉ (−∞, 0]` fixed). -/
theorem dlmf_8_11_4_asymp {z : ℂ} (hz : z ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    IsGenAsympExpansionDLMF (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)))
      (fun n a => z ^ a * cexp (-z) / (ascPochhammer ℂ (n + 1)).eval a)
      (fun a => incGammaLowerCont a z)
      (fun k a => z ^ a * cexp (-z) * (z ^ k / (ascPochhammer ℂ (k + 1)).eval a)) := by
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hz0 := slitPlane_ne_zero hz
  have hE : ∀ a : ℂ, z ^ a * cexp (-z) ≠ 0 := fun a =>
    mul_ne_zero (cpow_ne_zero_of_ne hz0 _) (Complex.exp_ne_zero _)
  refine ⟨fun k => ?_, fun n => ?_⟩
  · have hlim : Tendsto (fun a : ℂ => (Real.sin (δ / 2) * ‖a‖)⁻¹)
        (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ))) (𝓝 0) :=
      ((tendsto_norm_cobounded_atTop.mono_left inf_le_left).const_mul_atTop hs).inv_tendsto_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_closedSector 1] with a ⟨ha0, ha, _⟩
    have hP := ascPochhammer_eval_ne_zero_of_ne_neg (ne_neg_natCast_of_sector hδ hδπ ha0 ha)
    have hk := norm_add_natCast_ge hδ hδπ ha (k + 1)
    have hk0 : a + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
      have := hP (k + 2)
      rw [show k + 2 = (k + 1) + 1 by ring, ascPochhammer_succ_eval] at this
      exact right_ne_zero_of_mul this
    have hsa : 0 < Real.sin (δ / 2) * ‖a‖ := mul_pos hs (norm_pos_iff.2 ha0)
    rw [show z ^ a * cexp (-z) / (ascPochhammer ℂ (k + 1 + 1)).eval a /
        (z ^ a * cexp (-z) / (ascPochhammer ℂ (k + 1)).eval a) = (a + ((k + 1 : ℕ) : ℂ))⁻¹ by
      rw [ascPochhammer_succ_eval]
      have := hP (k + 1)
      have := hE a
      have := cpow_ne_zero_of_ne hz0 a
      field_simp]
    rw [norm_inv]
    exact inv_anti₀ hsa hk
  · refine isBoundedUnder_of_eventually_le (a := 2 * ‖z‖ ^ n) ?_
    filter_upwards [eventually_closedSector (2 * ‖z‖ / Real.sin (δ / 2))] with a ⟨ha0, ha, hR⟩
    have hb := norm_incGammaLowerCont_sub_le hz n hδ hδπ ha0 ha hR
    have hP := ascPochhammer_eval_ne_zero_of_ne_neg (ne_neg_natCast_of_sector hδ hδπ ha0 ha)
    have hφ : 0 < ‖z ^ a * cexp (-z) / (ascPochhammer ℂ (n + 1)).eval a‖ :=
      norm_pos_iff.2 (div_ne_zero (hE a) (hP _))
    rw [← Finset.mul_sum, norm_div, div_le_iff₀ hφ]
    calc _ ≤ 2 * ‖z‖ ^ n * ‖z ^ a * cexp (-z)‖ / ‖(ascPochhammer ℂ (n + 1)).eval a‖ := hb
      _ = _ := by rw [norm_div]; ring

/-- **DLMF 8.11.5** (first `∼`): `P(a, z) ∼ z^a e^{−z}/Γ(1 + a)` as `a → ∞` in `|ph a| ≤ π − δ`
(`P = γ/Γ` with the continued `γ`; `z ∉ (−∞, 0]` fixed). -/
theorem dlmf_8_11_5 {z : ℂ} (hz : z ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    AsympEqDLMF (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)))
      (fun a => incGammaLowerCont a z / Gamma a) (fun a => z ^ a * cexp (-z) / Gamma (1 + a)) := by
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hz0 := slitPlane_ne_zero hz
  have hlim : Tendsto (fun a : ℂ => 2 * ‖z‖ * (Real.sin (δ / 2) * ‖a‖)⁻¹)
      (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ))) (𝓝 0) := by
    simpa using (((tendsto_norm_cobounded_atTop.mono_left inf_le_left).const_mul_atTop
      hs).inv_tendsto_atTop).const_mul (2 * ‖z‖)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [eventually_closedSector (2 * ‖z‖ / Real.sin (δ / 2))] with a ⟨ha0, ha, hR⟩
  have ha' := ne_neg_natCast_of_sector hδ hδπ ha0 ha
  have hb := norm_incGammaLowerCont_sub_le hz 1 hδ hδπ ha0 ha hR
  have hG := Complex.Gamma_ne_zero ha'
  have hE : z ^ a * cexp (-z) ≠ 0 := mul_ne_zero (cpow_ne_zero_of_ne hz0 _) (Complex.exp_ne_zero _)
  have hk := norm_add_natCast_ge hδ hδπ ha 1
  have ha1 : a + 1 ≠ 0 := by
    have := ha' 1; intro h; apply this; push_cast; linear_combination h
  have hsa : 0 < Real.sin (δ / 2) * ‖a‖ := mul_pos hs (norm_pos_iff.2 ha0)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, zero_add, pow_one] at hb
  rw [show (ascPochhammer ℂ 1).eval a = a by simp,
    show (ascPochhammer ℂ (1 + 1)).eval a = a * (a + 1) by simp [ascPochhammer_succ_eval]] at hb
  rw [add_comm 1 a, Complex.Gamma_add_one a ha0]
  have hza := cpow_ne_zero_of_ne hz0 a
  rw [norm_norm, show incGammaLowerCont a z / Gamma a / (z ^ a * cexp (-z) / (a * Gamma a)) - 1 =
      a / (z ^ a * cexp (-z)) * (incGammaLowerCont a z - z ^ a * cexp (-z) * (1 / a)) by
    field_simp]
  rw [norm_mul, norm_div]
  have hEn : 0 < ‖z ^ a * cexp (-z)‖ := norm_pos_iff.2 hE
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hn1 : 0 < ‖a + 1‖ := norm_pos_iff.2 ha1
  push_cast at hk
  calc ‖a‖ / ‖z ^ a * cexp (-z)‖ * ‖incGammaLowerCont a z - z ^ a * cexp (-z) * (1 / a)‖
      ≤ ‖a‖ / ‖z ^ a * cexp (-z)‖ * (2 * ‖z‖ * ‖z ^ a * cexp (-z)‖ / ‖a * (a + 1)‖) := by
        gcongr
    _ = 2 * ‖z‖ * ‖a + 1‖⁻¹ := by rw [norm_mul a]; field_simp
    _ ≤ 2 * ‖z‖ * (Real.sin (δ / 2) * ‖a‖)⁻¹ := by gcongr

/-- **DLMF 8.11.5** (second `∼`): `z^a e^{−z}/Γ(1 + a) ∼ (2πa)^{−1/2} e^{a−z} z^a a^{−a}` as
`a → ∞` in `|ph a| ≤ π − δ`, by Stirling's formula 5.11.3. DLMF writes `(z/a)^a`; with principal
values `(z/a)^a = z^a a^{−a}` when `|ph z − ph a| < π`. -/
theorem dlmf_8_11_5' {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    AsympEqDLMF (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)))
      (fun a => z ^ a * cexp (-z) / Gamma (1 + a))
      (fun a => (2 * π * a) ^ (-(1 / 2 : ℂ)) * cexp (a - z) * (z ^ a * a ^ (-a))) := by
  have hlim := (tendsto_scaledGamma hδ hδπ).inv₀ one_ne_zero
  rw [inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_closedSector 1] with a ⟨ha0, ha, _⟩
  have ha' := ne_neg_natCast_of_sector hδ hδπ ha0 ha
  have hG := Complex.Gamma_ne_zero ha'
  have hza := cpow_ne_zero_of_ne hz a
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h1 : (2 * π * a) ^ (-(1 / 2 : ℂ)) = ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (-(1 / 2 : ℂ)) := by
    rw [show (2 : ℂ) * π * a = ((2 * π : ℝ) : ℂ) * a by push_cast; ring,
      ofReal_mul_cpow_complex h2π ha0]
  have h2 : ((Real.sqrt (2 * π) : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow h2π.le,
      ← ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add h2π]
    norm_num
  have h3 : a ^ (a - 1 / 2) * a ^ (-(1 / 2 : ℂ)) * a ^ (-a) = a⁻¹ := by
    rw [← cpow_add _ _ ha0, ← cpow_add _ _ ha0, show a - 1 / 2 + -(1 / 2) + -a = -1 by ring,
      cpow_neg_one]
  have h4 : cexp (-a) * cexp (a - z) = cexp (-z) := by rw [← Complex.exp_add]; ring_nf
  have hsq : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  have hp1 := cpow_ne_zero_of_ne ha0 (a - 1 / 2)
  rw [scaledGamma, add_comm 1 a, Complex.Gamma_add_one a ha0, h1, ← h4]
  have hpB := cpow_ne_zero_of_ne ha0 (-(1 / 2 : ℂ))
  have hpC := cpow_ne_zero_of_ne ha0 (-a)
  have hP : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact zero_ne_one h2
  generalize a ^ (a - 1 / 2) = A at *
  generalize a ^ (-(1 / 2 : ℂ)) = B at *
  generalize a ^ (-a) = C at *
  generalize ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = P at *
  generalize ((Real.sqrt (2 * π) : ℝ) : ℂ) = S at *
  have hem := Complex.exp_ne_zero (-a)
  have hez := Complex.exp_ne_zero (a - z)
  field_simp
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  linear_combination a * A * B * C * h2 + a * h3 + hinv

end Azurite.DLMF
