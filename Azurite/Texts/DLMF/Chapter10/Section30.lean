/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section29

@[expose] public section

/-!
# DLMF §10.30: Limiting forms (modified Bessel functions)

* (i) `z → 0`: `IsEquivalent` along `𝓝[≠] 0`, principal values, every direction of approach. 10.30.1
  from the series; 10.30.2 and 10.30.3 from 10.7.7 and 10.7.2 by 10.27.8.
* (ii) `z → ∞`: with `N_ν(w) = (2/π)^{1/2} z^{1/2} e^z K_ν(z)`, `z = e^w` (`besselKNorm`), exactly
  `(2πz)^{1/2} I_ν(z) = e^z N_ν(ze^{πi}) + e^{−(ν+½)πi} e^{−z} N_ν(z)
     = e^z N_ν(ze^{−πi}) + e^{(ν+½)πi} e^{−z} N_ν(z)` (`besselIL_two_term`),
  and `N_ν = 1 + O(1/z)` for `|ph z| ≤ 3π/2 − δ` by 10.25.3. This gives 10.30.4 and 10.30.5 on the
  logarithmic surface with relative error `O(1/z)` (`_L`), and then for principal values.
-/

open Complex Filter Topology Set Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

/-! ### (i) `z → 0` -/

/-- **DLMF 10.30.1**: `I_ν(z) ∼ (½z)^ν/Γ(ν+1)` as `z → 0`, `ν ≠ −1, −2, …`. -/
theorem dlmf_10_30_1 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -((n + 1 : ℕ) : ℂ)) :
    besselI ν ~[𝓝[≠] 0] fun z => (1 / 2 * z) ^ ν / Gamma (ν + 1) := by
  have hΓ : Gamma (ν + 1) ≠ 0 := Complex.Gamma_ne_zero fun m h => hν m (by
    rw [show ν = ν + 1 - 1 by ring, h]; push_cast; ring)
  have ht : Tendsto (fun z => besselI ν z * ((1 / 2 * z) ^ ν)⁻¹) (𝓝[≠] 0) (𝓝 (Gamma (ν + 1))⁻¹) := by
    have h0 : besselIC ν 0 = (Gamma (ν + 1))⁻¹ := by simp [besselIC_eq]
    rw [← h0]
    refine (tendsto_qser (besselIC_entire ν)).congr' ?_
    filter_upwards [eventually_half_cpow_ne_zero ν] with z hz
    rw [besselI_eq_pseries, mul_comm ((1 / 2 * z) ^ ν), mul_assoc, mul_inv_cancel₀ hz, mul_one]
  refine (isEquivalent_of_tendsto_mul (inv_ne_zero hΓ)
    ((eventually_half_cpow_ne_zero ν).mono fun z hz => inv_ne_zero hz) ht).congr_right ?_
  filter_upwards with z
  rw [inv_inv, mul_comm, ← div_eq_mul_inv]

/-- Limits at `0` in two overlapping sectors. -/
theorem tendsto_nhdsNE_of_sectors {f f₁ f₂ : ℂ → ℂ} {c : ℂ} (h1 : Tendsto f₁ (𝓝[≠] 0) (𝓝 c))
    (h2 : Tendsto f₂ (𝓝[≠] 0) (𝓝 c)) (e1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), arg z ≤ π / 2 → f z = f₁ z)
    (e2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), -(π / 2) < arg z → f z = f₂ z) : Tendsto f (𝓝[≠] 0) (𝓝 c) := by
  intro s hs
  change ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ s
  filter_upwards [h1 hs, h2 hs, e1, e2] with z a1 a2 b1 b2
  rcases le_or_gt (arg z) (π / 2) with h | h
  · rw [b1 h]; exact a1
  · rw [b2 (by linarith [Real.pi_pos])]; exact a2

theorem tendsto_mul_nhdsNE_zero {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun z : ℂ => a * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun z : ℂ => a * z) (𝓝 0) (𝓝 (a * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0) using mul_ne_zero ha hz

theorem half_I_mul_cpow_of_arg (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ π / 2 → (1 / 2 * (I * z)) ^ ν = cexp (ν * π * I / 2) * (1 / 2 * z) ^ ν) ∧
    (-(π / 2) < arg z → (1 / 2 * (-I * z)) ^ ν = cexp (-(ν * π * I / 2)) * (1 / 2 * z) ^ ν) := by
  have hz' := half_mul_ne_zero hz
  have ha : arg (1 / 2 * z) = arg z := by
    rw [show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring]
    exact arg_ofReal_mul (by norm_num) z
  constructor <;> intro h <;> rw [← ha] at h
  · rw [show 1 / 2 * (I * z) = I * (1 / 2 * z) by ring,
      cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hz'), log_I_mul_of_arg hz' h,
      cpow_def_of_ne_zero hz', ← Complex.exp_add]
    congr 1; ring
  · rw [show 1 / 2 * (-I * z) = -I * (1 / 2 * z) by ring,
      cpow_def_of_ne_zero (neg_I_mul_ne hz'), log_neg_I_mul_of_arg hz' h,
      cpow_def_of_ne_zero hz', ← Complex.exp_add]
    congr 1; ring

/-- **DLMF 10.30.2**: `K_ν(z) ∼ ½Γ(ν)(½z)^{−ν}` as `z → 0`, `ℜν > 0`. -/
theorem dlmf_10_30_2 {ν : ℂ} (hν : 0 < ν.re) :
    besselK ν ~[𝓝[≠] 0] fun z => 1 / 2 * Gamma ν * (1 / 2 * z) ^ (-ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hΓ := Gamma_ne_zero_of_re_pos hν
  have hg : ∀ᶠ u in 𝓝[≠] (0 : ℂ), -(I / π) * Gamma ν * (1 / 2 * u) ^ (-ν) ≠ 0 :=
    (eventually_half_cpow_ne_zero (-ν)).mono fun u hu =>
      mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero hI hπ)) hΓ) hu
  have h1 := (isEquivalent_iff_tendsto_one hg).1 (dlmf_10_7_7 hν).1
  have h2 := (isEquivalent_iff_tendsto_one hg).1 (dlmf_10_7_7 hν).2
  refine isEquivalent_of_tendsto_one (tendsto_nhdsNE_of_sectors
    (h1.comp (tendsto_mul_nhdsNE_zero hI)) (h2.comp (tendsto_mul_nhdsNE_zero (neg_ne_zero.2 hI))) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0) h
    simp only [Pi.div_apply, Function.comp]
    have hp := half_cpow_ne_zero hz (-ν)
    have hE : cexp (ν * π * I / 2) * cexp (-ν * π * I / 2) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
    have hE0 := Complex.exp_ne_zero (-ν * π * I / 2)
    rw [(dlmf_10_27_8 ν hz).1 h, (half_I_mul_cpow_of_arg (-ν) hz).1 h, eq_div_of_mul_eq hE0 hE]
    generalize (1 / 2 * z) ^ (-ν) = p at hp ⊢
    field_simp
    linear_combination hankelH1 ν (I * z) * I_sq
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0) h
    simp only [Pi.div_apply, Function.comp]
    have hp := half_cpow_ne_zero hz (-ν)
    have hE : cexp (-(ν * π * I / 2)) * cexp (-(-ν * π * I / 2)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
    have hE0 := Complex.exp_ne_zero (-(-ν * π * I / 2))
    rw [(dlmf_10_27_8 ν hz).2 h, (half_I_mul_cpow_of_arg (-ν) hz).2 h, eq_div_of_mul_eq hE0 hE]
    generalize (1 / 2 * z) ^ (-ν) = p at hp ⊢
    field_simp
    linear_combination (-hankelH2 ν (-(I * z))) * I_sq

theorem eventually_log_ne_zero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), log z ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_norm_nhdsNE_zero (E := ℂ)).eventually
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with z (hz : z ≠ 0) hz1 h0
  have := congrArg Complex.re h0
  rw [log_re, zero_re] at this
  exact (Real.log_neg hz1.1 hz1.2).ne this

/-- **DLMF 10.30.3**: `K_0(z) ∼ −ln z` as `z → 0`. -/
theorem dlmf_10_30_3 : besselK 0 ~[𝓝[≠] 0] fun z => -log z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hg : ∀ᶠ u in 𝓝[≠] (0 : ℂ), 2 * I / π * log u ≠ 0 :=
    eventually_log_ne_zero.mono fun u hu => mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hI) hπ) hu
  have hm := tendsto_mul_nhdsNE_zero hI
  have hm' := tendsto_mul_nhdsNE_zero (neg_ne_zero.2 hI)
  have h1 := ((isEquivalent_iff_tendsto_one hg).1 dlmf_10_7_2.1).comp hm
  have h2 := ((isEquivalent_iff_tendsto_one hg).1 dlmf_10_7_2.2).comp hm'
  have hL : ∀ a : ℂ, Tendsto (fun z => 1 + a * (log z)⁻¹) (𝓝[≠] 0) (𝓝 1) := fun a => by
    simpa using (tendsto_inv_log_nhdsNE.const_mul a).const_add 1
  have k1 := h1.mul (hL (π / 2 * I))
  have k2 := h2.mul (hL (-(π / 2 * I)))
  rw [one_mul] at k1 k2
  refine isEquivalent_of_tendsto_one (tendsto_nhdsNE_of_sectors k1 k2 ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin, eventually_log_ne_zero, hm.eventually eventually_log_ne_zero]
      with z (hz : z ≠ 0) hl hl' h
    simp only [Pi.div_apply, Function.comp]
    have e : 1 + π / 2 * I * (log z)⁻¹ = log (I * z) / log z := by
      rw [log_I_mul_of_arg hz h]; field_simp
    rw [(dlmf_10_27_8 0 hz).1 h, e]
    simp only [zero_mul, zero_div, Complex.exp_zero, mul_one]
    field_simp
    linear_combination (-hankelH1 0 (I * z)) * I_sq
  · filter_upwards [self_mem_nhdsWithin, eventually_log_ne_zero, hm'.eventually eventually_log_ne_zero]
      with z (hz : z ≠ 0) hl hl' h
    simp only [Pi.div_apply, Function.comp]
    have e : 1 + -(π / 2 * I) * (log z)⁻¹ = log (-I * z) / log z := by
      rw [log_neg_I_mul_of_arg hz h]; field_simp; ring
    rw [(dlmf_10_27_8 0 hz).2 h, e]
    simp only [zero_mul, zero_div, neg_zero, Complex.exp_zero, mul_one]
    generalize -I * z = u at hl' ⊢
    field_simp
    linear_combination hankelH2 0 u * I_sq

/-! ### (ii) `z → ∞` -/

/-- `N_ν(w) = (2/π)^{1/2} e^{w/2} e^{z} K_ν`, `z = e^w`; `N_ν → 1` (10.25.3). -/
noncomputable def besselKNorm (ν w : ℂ) : ℂ :=
  ((√(2 / π) : ℝ) : ℂ) * cexp (w / 2) * cexp (cexp w) * besselKL ν w

/-- `πi I_ν(z) = e^{−νπi}K_ν(z) − K_ν(ze^{πi}) = K_ν(ze^{−πi}) − e^{νπi}K_ν(z)`. -/
theorem pi_I_mul_besselIL (ν w : ℂ) :
    π * I * besselIL ν w = cexp (-(ν * π * I)) * besselKL ν w - besselKL ν (w + π * I) ∧
    π * I * besselIL ν w = besselKL ν (w - π * I) - cexp (ν * π * I) * besselKL ν w := by
  have key : ∀ w, π * I * besselIL ν w =
      cexp (-(ν * π * I)) * besselKL ν w - besselKL ν (w + π * I) := fun w => by
    have hE : cexp (-(ν * π * I)) * cexp (ν * π * I / 2) = cexp (-(ν * π * I / 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [(dlmf_10_27_7_L ν w).1, (dlmf_10_27_8_L ν w).1, (dlmf_10_27_8_L ν (w + π * I)).2,
      show w + π * I - π / 2 * I = w + π / 2 * I by ring]
    linear_combination (-(π * I / 2 * hankelH1L ν (w + π / 2 * I))) * hE
  refine ⟨key w, ?_⟩
  have h := key (w - π * I)
  rw [(besselIL_shift_one ν w).2, sub_add_cancel] at h
  have hE : cexp (ν * π * I) * cexp (-(ν * π * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination cexp (ν * π * I) * h +
    (besselKL ν (w - π * I) - π * I * besselIL ν w) * hE

/-- `(2πz)^{1/2} I_ν` in terms of `N_ν`, exactly. -/
theorem besselIL_two_term (ν w : ℂ) :
    ((√(2 * π) : ℝ) : ℂ) * cexp (w / 2) * besselIL ν w = cexp (cexp w) * besselKNorm ν (w + π * I) +
      cexp (-((ν + 1 / 2) * π * I)) * cexp (-cexp w) * besselKNorm ν w ∧
    ((√(2 * π) : ℝ) : ℂ) * cexp (w / 2) * besselIL ν w = cexp (cexp w) * besselKNorm ν (w - π * I) +
      cexp ((ν + 1 / 2) * π * I) * cexp (-cexp w) * besselKNorm ν w := by
  have hs : ((√(2 * π) : ℝ) : ℂ) = π * ((√(2 / π) : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1
    rw [show 2 * π = π ^ 2 * (2 / π) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq Real.pi_pos.le]
  have hE : cexp (cexp w) * cexp (-cexp w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have a1 : cexp ((w + π * I) / 2) = I * cexp (w / 2) := by
    rw [show (w + π * I) / 2 = π / 2 * I + w / 2 by ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have a2 : cexp ((w - π * I) / 2) = -I * cexp (w / 2) := by
    rw [show (w - π * I) / 2 = -(π / 2 * I) + w / 2 by ring, Complex.exp_add,
      Complex.exp_neg (π / 2 * I), Complex.exp_pi_div_two_mul_I, inv_I]
  have b1 : cexp (w + π * I) = -cexp w := by rw [Complex.exp_add, exp_pi_mul_I]; ring
  have b2 : cexp (w - π * I) = -cexp w := by rw [Complex.exp_sub, exp_pi_mul_I]; ring
  have c1 : cexp (-((ν + 1 / 2) * π * I)) = -I * cexp (-(ν * π * I)) := by
    rw [show -((ν + 1 / 2) * π * I) = -(π / 2 * I) + -(ν * π * I) by ring, Complex.exp_add,
      Complex.exp_neg (π / 2 * I), Complex.exp_pi_div_two_mul_I, inv_I]
  have c2 : cexp ((ν + 1 / 2) * π * I) = I * cexp (ν * π * I) := by
    rw [show (ν + 1 / 2) * π * I = π / 2 * I + ν * π * I by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]
  obtain ⟨k1, k2⟩ := pi_I_mul_besselIL ν w
  simp only [besselKNorm]
  rw [hs, a1, a2, b1, b2, c1, c2]
  generalize ((√(2 / π) : ℝ) : ℂ) = c
  generalize cexp (w / 2) = q
  generalize cexp (cexp w) = X at hE ⊢
  generalize cexp (-cexp w) = Y at hE ⊢
  constructor
  · linear_combination (-I * c * q) * k1 + (π * c * q * besselIL ν w) * I_sq -
      (I * c * q * besselKL ν (w + π * I) - I * cexp (-(ν * π * I)) * c * q * besselKL ν w) * hE
  · linear_combination (-I * c * q) * k2 + (π * c * q * besselIL ν w) * I_sq -
      (-I * c * q * besselKL ν (w - π * I) + I * cexp (ν * π * I) * c * q * besselKL ν w) * hE

theorem norm_two_term_le {N₁ N₂ q : ℂ} {C B e : ℝ} (h1 : ‖N₁ - 1‖ ≤ C * e) (h2 : ‖N₂ - 1‖ ≤ C * e)
    (he0 : 0 ≤ e) (he : e ≤ 1) (hB : 0 ≤ B) (hq : ‖q‖ ≤ B * e) :
    ‖N₁ + q * N₂ - 1‖ ≤ (|C| + B * (|C| + 1)) * e := by
  have hC : C * e ≤ |C| * e := mul_le_mul_of_nonneg_right (le_abs_self C) he0
  have hC1 : |C| * e ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) he
  have h3 : ‖N₂‖ ≤ |C| + 1 := by
    have := norm_add_le (N₂ - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  calc ‖N₁ + q * N₂ - 1‖ = ‖(N₁ - 1) + q * N₂‖ := by congr 1; ring
    _ ≤ ‖N₁ - 1‖ + ‖q‖ * ‖N₂‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ |C| * e + B * e * (|C| + 1) :=
        add_le_add (h1.trans hC) (mul_le_mul hq h3 (norm_nonneg _) (mul_nonneg hB he0))
    _ = _ := by ring

theorem exp_neg_two_mul_le {r s x : ℝ} (hs : 0 < s) (hx : s * Real.exp r ≤ x) :
    Real.exp (-(2 * x)) ≤ s⁻¹ * Real.exp (-r) := by
  have h0 : 0 < s * Real.exp r := by positivity
  calc Real.exp (-(2 * x)) ≤ Real.exp (-(s * Real.exp r)) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp (s * Real.exp r))⁻¹ := Real.exp_neg _
    _ ≤ (s * Real.exp r)⁻¹ := inv_anti₀ h0 (by linarith [Real.add_one_le_exp (s * Real.exp r)])
    _ = _ := by rw [mul_inv, Real.exp_neg]

theorem sin_le_cos_of_abs_le {δ y : ℝ} (hδ' : δ ≤ π / 2) (hy : |y| ≤ π / 2 - δ) (hδ : 0 < δ) :
    Real.sin δ ≤ Real.cos y := by
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]) hy

/-- **DLMF 10.30.4** on the logarithmic surface, with relative error: `I_ν(z) ∼ e^z/(2πz)^{1/2}` as
`z = e^w → ∞` in `|ph z| ≤ ½π − δ`. -/
theorem dlmf_10_30_4_L (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ π / 2 - δ → R ≤ w.re →
      ‖((√(2 * π) : ℝ) : ℂ) * cexp (w / 2) * cexp (-cexp w) * besselIL ν w - 1‖ ≤
        C * Real.exp (-w.re) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_25_3 ν hδ hδ'
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set A := cexp (-((ν + 1 / 2) * π * I))
  refine ⟨|C| + ‖A‖ * (Real.sin δ)⁻¹ * (|C| + 1), max R 0, fun w h1 h2 => ?_⟩
  have hR := (le_max_left _ _).trans h2
  have h0 := (le_max_right _ _).trans h2
  have h3 := abs_le.1 h1
  have n1 := h (w + π * I) (by simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
                               rw [abs_le]; constructor <;> linarith) (by simpa using hR)
  have n2 := h w (by linarith) hR
  rw [show (w + π * I).re = w.re by simp] at n1
  have hq : ‖A * cexp (-(2 * cexp w))‖ ≤ ‖A‖ * (Real.sin δ)⁻¹ * Real.exp (-w.re) := by
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Complex.norm_exp, show (-(2 * cexp w)).re = -(2 * (cexp w).re) by simp, Complex.exp_re]
    refine exp_neg_two_mul_le hs ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sin_le_cos_of_abs_le hδ' h1 hδ) (Real.exp_pos _).le
  have hfin := norm_two_term_le n1 n2 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    (by positivity) hq
  refine (le_of_eq ?_).trans hfin
  congr 2
  have hE : cexp (cexp w) * cexp (-cexp w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e2 : cexp (-(2 * cexp w)) = cexp (-cexp w) * cexp (-cexp w) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hk := (besselIL_two_term ν w).1
  change _ = besselKNorm ν (w + π * I) + A * cexp (-(2 * cexp w)) * besselKNorm ν w
  rw [e2]
  linear_combination cexp (-cexp w) * hk + besselKNorm ν (w + π * I) * hE

/-- **DLMF 10.30.5** on the logarithmic surface, with relative error:
`I_ν(z) ∼ e^{±(ν+½)πi}e^{−z}/(2πz)^{1/2}` as `z = e^w → ∞` in `½π + δ ≤ ±ph z ≤ 3π/2 − δ`. -/
theorem dlmf_10_30_5_L (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C R : ℝ, ∀ w : ℂ, R ≤ w.re →
      (π / 2 + δ ≤ w.im → w.im ≤ 3 * π / 2 - δ →
        ‖((√(2 * π) : ℝ) : ℂ) * cexp (w / 2) * cexp (cexp w) * cexp (-((ν + 1 / 2) * π * I)) *
          besselIL ν w - 1‖ ≤ C * Real.exp (-w.re)) ∧
      (π / 2 + δ ≤ -w.im → -w.im ≤ 3 * π / 2 - δ →
        ‖((√(2 * π) : ℝ) : ℂ) * cexp (w / 2) * cexp (cexp w) * cexp ((ν + 1 / 2) * π * I) *
          besselIL ν w - 1‖ ≤ C * Real.exp (-w.re)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_25_3 ν hδ hδ'
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set A := cexp (-((ν + 1 / 2) * π * I)) with hA
  set A' := cexp ((ν + 1 / 2) * π * I) with hA'
  have hAA : A * A' = 1 := by rw [hA, hA', ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  set M := ‖A‖ + ‖A'‖ with hM
  have hq : ∀ a w : ℂ, ‖a‖ ≤ M → Real.sin δ ≤ -Real.cos w.im →
      ‖a * cexp (2 * cexp w)‖ ≤ M * (Real.sin δ)⁻¹ * Real.exp (-w.re) := fun a w ha hc => by
    rw [norm_mul, mul_assoc]
    refine mul_le_mul ha ?_ (norm_nonneg _) (by positivity)
    rw [Complex.norm_exp, show (2 * cexp w).re = -(2 * -(cexp w).re) by simp, Complex.exp_re]
    refine exp_neg_two_mul_le hs ?_
    rw [mul_comm, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  have hEE : ∀ w : ℂ, cexp (cexp w) * cexp (-cexp w) = 1 := fun w => by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e2 : ∀ w : ℂ, cexp (2 * cexp w) = cexp (cexp w) * cexp (cexp w) := fun w => by
    rw [← Complex.exp_add]; congr 1; ring
  refine ⟨|C| + M * (Real.sin δ)⁻¹ * (|C| + 1), max R 0, fun w h2 => ?_⟩
  have hR := (le_max_left _ _).trans h2
  have h0 := (le_max_right _ _).trans h2
  have he1 : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor <;> intro i1 i2
  · have n1 := h w (by rw [abs_le]; constructor <;> linarith) hR
    have n2 := h (w - π * I) (by simp only [sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
                                 rw [abs_le]; constructor <;> linarith) (by simpa using hR)
    rw [show (w - π * I).re = w.re by simp] at n2
    have hc : Real.sin δ ≤ -Real.cos w.im := by
      rw [← Real.cos_sub_pi]
      exact sin_le_cos_of_abs_le hδ' (by rw [abs_le]; constructor <;> linarith) hδ
    refine (le_of_eq ?_).trans (norm_two_term_le n1 n2 (Real.exp_pos _).le he1 (by positivity)
      (hq A w (by rw [hM]; linarith [norm_nonneg A']) hc))
    congr 2
    change _ = besselKNorm ν w + A * cexp (2 * cexp w) * besselKNorm ν (w - π * I)
    rw [e2]
    linear_combination (cexp (cexp w) * A) * (besselIL_two_term ν w).2 +
      (A * A' * besselKNorm ν w) * hEE w + besselKNorm ν w * hAA
  · have n1 := h w (by rw [abs_le]; constructor <;> linarith) hR
    have n2 := h (w + π * I) (by simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
                                 rw [abs_le]; constructor <;> linarith) (by simpa using hR)
    rw [show (w + π * I).re = w.re by simp] at n2
    have hc : Real.sin δ ≤ -Real.cos w.im := by
      rw [← Real.cos_add_pi]
      exact sin_le_cos_of_abs_le hδ' (by rw [abs_le]; constructor <;> linarith) hδ
    refine (le_of_eq ?_).trans (norm_two_term_le n1 n2 (Real.exp_pos _).le he1 (by positivity)
      (hq A' w (by rw [hM]; linarith [norm_nonneg A]) hc))
    congr 2
    change _ = besselKNorm ν w + A' * cexp (2 * cexp w) * besselKNorm ν (w + π * I)
    rw [e2]
    linear_combination (cexp (cexp w) * A') * (besselIL_two_term ν w).1 +
      (A * A' * besselKNorm ν w) * hEE w + besselKNorm ν w * hAA

/-! ### Principal values -/

/-- `f/g = 1 + O(1/z)` on `S` gives `f ∼ g` as `z → ∞` in `S`. -/
theorem isEquivalent_cobounded_of_le {f g : ℂ → ℂ} {S : Set ℂ} {C R : ℝ}
    (h : ∀ z ∈ S, z ≠ 0 → R ≤ (log z).re → ‖f z / g z - 1‖ ≤ C * Real.exp (-(log z).re)) :
    f ~[Bornology.cobounded ℂ ⊓ 𝓟 S] g := by
  refine isEquivalent_of_tendsto_one ?_
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ ⊓ 𝓟 S) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun z : ℂ => C * ‖z‖⁻¹) (Bornology.cobounded ℂ ⊓ 𝓟 S) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hn).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hn.eventually_gt_atTop 0, hn.eventually_ge_atTop (Real.exp R),
    mem_inf_of_right (mem_principal_self S)] with z hz hzR hzS
  have h1 := h z hzS (norm_pos_iff.1 hz)
    (by rw [log_re, ← Real.log_exp R]; exact Real.log_le_log (Real.exp_pos R) hzR)
  rwa [log_re, Real.exp_neg, Real.exp_log hz] at h1

theorem two_pi_mul_cpow_half_log {z : ℂ} (hz : z ≠ 0) :
    (2 * π * z) ^ (1 / 2 : ℂ) = ((√(2 * π) : ℝ) : ℂ) * cexp (log z / 2) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  rw [show (2 * π * z : ℂ) = ((2 * π : ℝ) : ℂ) * z by push_cast; ring,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hp.ne') hz), log_ofReal_mul hp hz,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **DLMF 10.30.4**: `I_ν(z) ∼ e^z/(2πz)^{1/2}` as `z → ∞` in `|ph z| ≤ ½π − δ`. -/
theorem dlmf_10_30_4 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    besselI ν ~[Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun z => cexp z / (2 * π * z) ^ (1 / 2 : ℂ) := by
  obtain ⟨C, R, h⟩ := dlmf_10_30_4_L ν hδ hδ'
  refine isEquivalent_cobounded_of_le (C := C) (R := R) fun z hz hz0 hR => ?_
  have h1 := h (log z) (by rw [log_im]; exact hz) hR
  rw [besselIL_log ν hz0, Complex.exp_log hz0] at h1
  convert h1 using 3
  rw [two_pi_mul_cpow_half_log hz0, Complex.exp_neg]
  have := Complex.exp_ne_zero z
  field_simp

/-- **DLMF 10.30.5**: `I_ν(z) ∼ e^{±(ν+½)πi}e^{−z}/(2πz)^{1/2}` as `z → ∞` in `½π + δ ≤ ±ph z`
(principal values, so `±ph z ≤ π`; the rest of DLMF's sector is in `dlmf_10_30_5_L`). -/
theorem dlmf_10_30_5 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    (besselI ν ~[Bornology.cobounded ℂ ⊓ 𝓟 {z | π / 2 + δ ≤ arg z}]
      fun z => cexp ((ν + 1 / 2) * π * I) * cexp (-z) / (2 * π * z) ^ (1 / 2 : ℂ)) ∧
    (besselI ν ~[Bornology.cobounded ℂ ⊓ 𝓟 {z | π / 2 + δ ≤ -arg z}]
      fun z => cexp (-((ν + 1 / 2) * π * I)) * cexp (-z) / (2 * π * z) ^ (1 / 2 : ℂ)) := by
  obtain ⟨C, R, h⟩ := dlmf_10_30_5_L ν hδ hδ'
  constructor
  · refine isEquivalent_cobounded_of_le (C := C) (R := R) fun z hz hz0 hR => ?_
    have h1 := (h (log z) hR).1 (by rw [log_im]; exact hz)
      (by rw [log_im]; linarith [arg_le_pi z])
    rw [besselIL_log ν hz0, Complex.exp_log hz0] at h1
    convert h1 using 3
    rw [two_pi_mul_cpow_half_log hz0, Complex.exp_neg z, Complex.exp_neg]
    have := Complex.exp_ne_zero z
    have := Complex.exp_ne_zero ((ν + 1 / 2) * π * I)
    field_simp
  · refine isEquivalent_cobounded_of_le (C := C) (R := R) fun z hz hz0 hR => ?_
    have h1 := (h (log z) hR).2 (by rw [log_im]; exact hz)
      (by rw [log_im]; linarith [neg_pi_lt_arg z])
    rw [besselIL_log ν hz0, Complex.exp_log hz0] at h1
    convert h1 using 3
    rw [two_pi_mul_cpow_half_log hz0, Complex.exp_neg z, Complex.exp_neg]
    have := Complex.exp_ne_zero z
    have := Complex.exp_ne_zero ((ν + 1 / 2) * π * I)
    field_simp

end Azurite.DLMF
