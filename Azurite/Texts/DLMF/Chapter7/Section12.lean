/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11ExpintAsymp
public import Azurite.Texts.DLMF.Chapter6.Section12Sine
public import Azurite.Texts.DLMF.Chapter7.Section11

@[expose] public section

/-!
# DLMF §7.12(i) Asymptotic Expansions: Complementary Error Function

The route is DLMF's own pointer (7.11.3 and §2.11).
- **Every `v ∈ ℂ`:** `√π erfc(eᵛ) = ∫_{e^{2v}}^∞ e^{−t} t^{−1/2} dt`
  (`sqrt_pi_mul_erfc_exp`, `eiP (1/2) (2v)` on the Riemann surface of `ln`). Both sides are entire
  in `v`, and they agree for `|ℑv| < π/2` by 7.11.3.
- **The exact remainder:** `eiP_expansion` (repeated integration by parts) gives the remainder
  after `n` terms as `(−1)ⁿ (½)ₙ eiP(½ + n, 2v)/√π` (`erfc_exp_sub_erfcAsymp`).
- **7.12.1:** follows from the sector bound `norm_eiP_le_sector` with `z²` in place of `z`.
  The bound `C |e^{−z²}|/|z|^{2n+1}` holds for every `z ≠ 0` in `|ph z| ≤ 3π/4 − δ`.
- **The bounds after 7.12.1:**
  - Ray bounds along `t = z²(1 + σe)`: `e = e^{−2i ph z}` for `|ph z| ≤ π/4`, and `e = ∓i` for
    `π/4 ≤ |ph z| < π/2`.
  - For `ph z = 0` the remainder is real with the sign `(−1)ⁿ` of the first neglected term.
-/

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-- The first `n` terms of 7.12.1: `e^{−z²}/√π ∑_{m<n} (−1)^m (½)_m/z^{2m+1}`. -/
noncomputable def erfcAsymp (n : ℕ) (z : ℂ) : ℂ :=
  cexp (-z ^ 2) / √π *
    ∑ m ∈ Finset.range n, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m + 1)

theorem erfcAsymp_succ_sub (n : ℕ) (z : ℂ) :
    erfcAsymp (n + 1) z - erfcAsymp n z =
      cexp (-z ^ 2) / √π * ((-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2) / z ^ (2 * n + 1)) := by
  rw [erfcAsymp, erfcAsymp, Finset.sum_range_succ]; ring

theorem norm_erfcAsymp_succ_sub (n : ℕ) (z : ℂ) :
    ‖erfcAsymp (n + 1) z - erfcAsymp n z‖ =
      ‖cexp (-z ^ 2)‖ / √π * (‖(ascPochhammer ℂ n).eval (1 / 2)‖ / ‖z‖ ^ (2 * n + 1)) := by
  rw [erfcAsymp_succ_sub, norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]

/-! ### `erfc` on the Riemann surface of the logarithm -/

theorem isOpen_abs_im_lt (c : ℝ) : IsOpen {v : ℂ | |v.im| < c} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- `√π erfc(eᵛ) = eiP(½, 2v) = ∫_{e^{2v}}^∞ e^{−t} t^{−1/2} dt` for every `v` (both sides are
entire, and agree for `|ℑv| < π/2` by 7.11.3). -/
theorem sqrt_pi_mul_erfc_exp (v : ℂ) : √π * erfc (cexp v) = eiP (1 / 2) (2 * v) := by
  have hF : AnalyticOnNhd ℂ (fun v : ℂ => (√π : ℂ) * erfc (cexp v)) univ :=
    ((dlmf_7_2_i_erfc_entire.comp differentiable_exp).const_mul _).differentiableOn.analyticOnNhd
      isOpen_univ
  have hG : AnalyticOnNhd ℂ (fun v : ℂ => eiP (1 / 2) (2 * v)) univ :=
    ((differentiable_eiP _).comp (differentiable_id.const_mul 2)).differentiableOn.analyticOnNhd
      isOpen_univ
  have hπ := Real.pi_pos
  have hev : (fun v : ℂ => (√π : ℂ) * erfc (cexp v)) =ᶠ[𝓝 0]
      fun v : ℂ => eiP (1 / 2) (2 * v) := by
    filter_upwards [(isOpen_abs_im_lt (π / 2)).mem_nhds (by simp [hπ] : |(0 : ℂ).im| < π / 2)]
      with v hv
    have hv' := abs_lt.1 (show |v.im| < π / 2 from hv)
    have hre : 0 < (cexp v).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨hv'.1, hv'.2⟩)
    have hsq : (cexp v) ^ 2 = cexp (2 * v) := by
      rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
    have hlog : Complex.log (cexp (2 * v)) = 2 * v :=
      Complex.log_exp (by simp; linarith) (by simp; linarith)
    rw [← eiP_half_log_sq hre, hsq, hlog]
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq hF hG hev) v

theorem cexp_half_add_mul (s : ℕ) (v : ℂ) :
    cexp (-((1 / 2 + s) * (2 * v))) = 1 / cexp v ^ (2 * s + 1) := by
  rw [← Complex.exp_natCast_mul, eq_div_iff (Complex.exp_ne_zero _), ← Complex.exp_add,
    show -((1 / 2 + (s : ℂ)) * (2 * v)) + ((2 * s + 1 : ℕ) : ℂ) * v = 0 by push_cast; ring,
    Complex.exp_zero]

/-- The exact remainder of 7.12.1: `erfc z − (first n terms) = (−1)ⁿ (½)ₙ eiP(½ + n, 2v)/√π`,
`z = eᵛ`. -/
theorem erfc_exp_sub_erfcAsymp (n : ℕ) (v : ℂ) :
    erfc (cexp v) - erfcAsymp n (cexp v) =
      (-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2) * eiP (1 / 2 + n) (2 * v) / √π := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h := sqrt_pi_mul_erfc_exp v
  rw [eiP_expansion] at h
  have hsq : cexp (2 * v) = cexp v ^ 2 := by
    rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
  have hsum : cexp (-cexp (2 * v)) * ∑ s ∈ Finset.range n,
      (-1) ^ s * (ascPochhammer ℂ s).eval (1 / 2) * cexp (-((1 / 2 + s) * (2 * v))) =
      √π * erfcAsymp n (cexp v) := by
    rw [erfcAsymp, hsq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [cexp_half_add_mul]
    field_simp
  rw [hsum] at h
  rw [eq_div_iff hs]
  linear_combination h

/-! ### 7.12.1 -/

/-- The sector bound behind 7.12.1, on the Riemann surface: for `|ℑv| ≤ 3π/4 − δ`,
`|erfc(eᵛ) − (first n terms)| ≤ C |e^{−e^{2v}}|/|eᵛ|^{2n+1}`. -/
theorem norm_erfc_exp_sub_erfcAsymp_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ v : ℂ, |v.im| ≤ 3 * π / 4 - δ →
      ‖erfc (cexp v) - erfcAsymp n (cexp v)‖ ≤
        C * (‖cexp (-cexp v ^ 2)‖ / ‖cexp v‖ ^ (2 * n + 1)) := by
  have hπ := Real.pi_pos
  set q : ℂ := 1 / 2 + n with hq_def
  have hq : 0 ≤ q.re := by simp [q]; positivity
  have hqi : q.im = 0 := by simp [q]
  set c := Real.sin (2 * δ / 2)
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨‖(ascPochhammer ℂ n).eval (1 / 2)‖ / √π * (c ^ (-q.re) / c), fun v hv => ?_⟩
  have hw : |(2 * v).im| ≤ 3 * π / 2 - 2 * δ := by
    rw [show (2 * v).im = 2 * v.im by simp, abs_mul, abs_two]; linarith
  have hb := norm_eiP_le_sector hq (δ := 2 * δ) (by linarith) (by linarith) hw
  rw [hqi, abs_zero, mul_zero, Real.exp_zero, mul_one] at hb
  set r := ‖cexp v‖
  have hr : 0 < r := norm_pos_iff.2 (Complex.exp_ne_zero v)
  have h1 : ‖cexp ((1 - q) * (2 * v))‖ = r / r ^ (2 * n) := by
    rw [show (1 - q) * (2 * v) = v - (2 * n : ℕ) * v by simp [q]; ring, Complex.exp_sub,
      Complex.exp_natCast_mul, norm_div, norm_pow]
  have h2 : Real.exp (2 * v).re = r ^ 2 := by
    rw [show (2 * v).re = v.re + v.re by simp; ring, Real.exp_add,
      show r = Real.exp v.re from Complex.norm_exp v, sq]
  have h3 : cexp (2 * v) = cexp v ^ 2 := by
    rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
  rw [h1, h2, h3] at hb
  rw [erfc_exp_sub_erfcAsymp, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hπ)]
  have hs : 0 < √π := Real.sqrt_pos.2 hπ
  calc ‖(ascPochhammer ℂ n).eval (1 / 2)‖ * ‖eiP q (2 * v)‖ / √π
      ≤ ‖(ascPochhammer ℂ n).eval (1 / 2)‖ * (r / r ^ (2 * n) *
          (‖cexp (-cexp v ^ 2)‖ * c ^ (-q.re)) / (r ^ 2 * c)) / √π := by gcongr
    _ = _ := by
        field_simp
        ring

/-- **DLMF 7.12.1**: `erfc z ∼ e^{−z²}/√π ∑ (−1)^m (½)_m/z^{2m+1}` and
`erfc(−z) ∼ 2 − e^{−z²}/√π ∑ (−1)^m (½)_m/z^{2m+1}` as `z → ∞` in `|ph z| ≤ 3π/4 − δ`.
After `n` terms both remainders are at most `C |e^{−z²}|/|z|^{2n+1}`, for every `z ≠ 0` in the
sector. -/
theorem dlmf_7_12_1 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ 3 * π / 4 - δ →
      ‖erfc z - erfcAsymp n z‖ ≤ C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (2 * n + 1)) ∧
        ‖erfc (-z) - (2 - erfcAsymp n z)‖ ≤ C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (2 * n + 1)) := by
  obtain ⟨C, hC⟩ := norm_erfc_exp_sub_erfcAsymp_le n hδ hδ'
  refine ⟨C, fun z hz harg => ?_⟩
  have h := hC (Complex.log z) (by rwa [log_im])
  rw [exp_log hz] at h
  refine ⟨h, ?_⟩
  rw [dlmf_7_4_2, show 2 - erfc z - (2 - erfcAsymp n z) = -(erfc z - erfcAsymp n z) by ring,
    norm_neg]
  exact h

/-! ### The remainder bounds after 7.12.1 -/

/-- `2 ln z − 2i ph z = 2 ln |z|`. -/
theorem two_log_sub_arg (z : ℂ) :
    2 * Complex.log z - (2 * arg z : ℝ) * I = ((2 * Real.log ‖z‖ : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [log_re, log_im]

/-- The ray bound of `eiP(½ + n, 2 ln z)` along `t = z²(1 + σe)`, `|1 + σe| ≥ 1`. -/
theorem exp_two_log {z : ℂ} (hz : z ≠ 0) : cexp (2 * Complex.log z) = z ^ 2 := by
  rw [show (2 : ℂ) * Complex.log z = ((2 : ℕ) : ℂ) * Complex.log z by norm_num,
    Complex.exp_natCast_mul, exp_log hz]

theorem norm_eiP_half_le_ray (n : ℕ) {z e : ℂ} (hz : z ≠ 0)
    (hslit : ∀ σ : ℝ, 0 ≤ σ → 1 + σ * e ∈ slitPlane) (hcb : ∀ σ : ℝ, 0 ≤ σ → 1 ≤ ‖1 + σ * e‖)
    (he : e ∈ slitPlane) (he1 : ‖e‖ = 1) (hdec : 0 < (z ^ 2 * e).re)
    (harg : |2 * arg z + arg e| < π / 2) :
    ‖eiP (1 / 2 + n) (2 * Complex.log z)‖ ≤
      ‖z‖ * ‖cexp (-z ^ 2)‖ / (‖z‖ ^ (2 * n) * (z ^ 2 * e).re) := by
  have hsq : cexp (2 * Complex.log z) = z ^ 2 := exp_two_log hz
  have h := norm_eiP_le_ray (p := 1 / 2 + n) (w := 2 * Complex.log z) (by simp; positivity)
    hslit one_pos hcb he (by rwa [hsq]) (by simpa [log_im] using harg)
  have e1 : ‖cexp ((1 - (1 / 2 + n)) * (2 * Complex.log z))‖ = ‖z‖ / ‖z‖ ^ (2 * n) := by
    rw [show (1 - (1 / 2 + (n : ℂ))) * (2 * Complex.log z) =
      Complex.log z - (2 * n : ℕ) * Complex.log z by push_cast; ring, Complex.exp_sub,
      Complex.exp_natCast_mul, exp_log hz, norm_div, norm_pow]
  have e2 : ((1 : ℂ) / 2 + n).im = 0 := by simp
  rw [e1, e2, abs_zero, mul_zero, Real.exp_zero, Real.one_rpow, mul_one, mul_one, hsq, he1,
    mul_one] at h
  refine h.trans (le_of_eq ?_)
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  field_simp

/-- The remainder of 7.12.1 at `z` through `eiP(½ + n, 2 ln z)`. -/
theorem erfc_sub_erfcAsymp {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    erfc z - erfcAsymp n z =
      (-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2) * eiP (1 / 2 + n) (2 * Complex.log z) / √π := by
  have h := erfc_exp_sub_erfcAsymp n (Complex.log z)
  rwa [exp_log hz] at h

/-- **DLMF §7.12(i)**: for `|ph z| ≤ π/4` the remainder of 7.12.1 is bounded in magnitude by the
first neglected term. -/
theorem dlmf_7_12_1_remainder_right {z : ℂ} (hz : z ≠ 0) (harg : |arg z| ≤ π / 4) (n : ℕ) :
    ‖erfc z - erfcAsymp n z‖ ≤ ‖erfcAsymp (n + 1) z - erfcAsymp n z‖ := by
  have hπ := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ha := abs_le.1 harg
  set θ : ℝ := -(2 * arg z)
  set e := cexp (θ * I)
  have hθI : θ ∈ Ioc (-π) π := ⟨by simp [θ]; linarith, by simp [θ]; linarith⟩
  have hargE : arg e = θ := by
    simp only [e]; rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I hθI
  have hre : e.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by simp [θ]; linarith,
    by simp [θ]; linarith⟩
  have he1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hre1 : ∀ σ : ℝ, 0 ≤ σ → 1 ≤ (1 + σ * e).re := fun σ hσ => by
    simp only [add_re, one_re, re_ofReal_mul, hre]
    nlinarith
  have hD : z ^ 2 * e = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := two_log_sub_arg z
    have : z ^ 2 * e = cexp (2 * Complex.log z - (2 * arg z : ℝ) * I) := by
      rw [Complex.exp_sub, exp_two_log hz, div_eq_mul_inv, ← Complex.exp_neg]
      simp only [e, θ]
      push_cast
      ring_nf
    rw [this, h1, ← ofReal_exp, show 2 * Real.log ‖z‖ = Real.log (‖z‖ ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  have hb := norm_eiP_half_le_ray n hz
    (fun σ hσ => mem_slitPlane_of_re_pos (by linarith [hre1 σ hσ]))
    (fun σ hσ => (hre1 σ hσ).trans (re_le_norm _))
    (mem_slitPlane_of_re_nonneg (by rw [hre]; exact hcos) (Complex.exp_ne_zero _)) he1
    (by rw [hD, ofReal_re]; positivity)
    (by rw [hargE]; simp [θ, hπ])
  rw [hD, ofReal_re] at hb
  rw [erfc_sub_erfcAsymp hz, norm_erfcAsymp_succ_sub, norm_div, norm_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 hπ)]
  calc ‖(ascPochhammer ℂ n).eval (1 / 2)‖ * ‖eiP (1 / 2 + n) (2 * Complex.log z)‖ / √π
      ≤ ‖(ascPochhammer ℂ n).eval (1 / 2)‖ *
          (‖z‖ * ‖cexp (-z ^ 2)‖ / (‖z‖ ^ (2 * n) * ‖z‖ ^ 2)) / √π := by gcongr
    _ = _ := by
        have : 0 < √π := Real.sqrt_pos.2 hπ
        field_simp
        ring

theorem im_sq_eq (z : ℂ) : (z ^ 2).im = ‖z‖ ^ 2 * Real.sin (2 * arg z) := by
  rw [Real.sin_two_mul, sq, mul_im, ← norm_mul_cos_arg z, ← norm_mul_sin_arg z]
  ring

/-- **DLMF §7.12(i)**: for `π/4 ≤ |ph z| < π/2` the remainder of 7.12.1 is bounded in magnitude
by `csc(2|ph z|)` times the first neglected term. -/
theorem dlmf_7_12_1_remainder_left {z : ℂ} (hz : z ≠ 0) (h1 : π / 4 ≤ |arg z|)
    (h2 : |arg z| < π / 2) (n : ℕ) :
    ‖erfc z - erfcAsymp n z‖ ≤
      (Real.sin (2 * |arg z|))⁻¹ * ‖erfcAsymp (n + 1) z - erfcAsymp n z‖ := by
  have hπ := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set L := Real.sin (2 * |arg z|)
  have hL0 : 0 < L := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hLe : L = |Real.sin (2 * arg z)| := sin_two_mul_abs_eq h2.le
  have hr : ∀ e : ℂ, e.re = 0 → ∀ σ : ℝ, (1 + σ * e).re = 1 := fun e he σ => by simp [he]
  obtain ⟨e, hes, hne, hslit, hcb, hdec, harg⟩ : ∃ e : ℂ, e ∈ slitPlane ∧ ‖e‖ = 1 ∧
      (∀ σ : ℝ, 0 ≤ σ → 1 + σ * e ∈ slitPlane) ∧ (∀ σ : ℝ, 0 ≤ σ → 1 ≤ ‖1 + σ * e‖) ∧
      (z ^ 2 * e).re = ‖z‖ ^ 2 * L ∧ |2 * arg z + arg e| < π / 2 := by
    rcases lt_or_gt_of_ne (show arg z ≠ 0 by intro h; rw [h, abs_zero] at h1; linarith) with
      h | h
    · have ha : -(π / 2) < arg z := by rw [abs_of_neg h] at h2; linarith
      have hs : Real.sin (2 * arg z) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith)
      refine ⟨I, by simp [mem_slitPlane_iff], by simp, fun σ _ => mem_slitPlane_of_re_pos
        (by rw [hr I (by simp)]; exact one_pos), fun σ _ => ?_, ?_, ?_⟩
      · rw [← hr I (by simp) σ]; exact re_le_norm _
      · rw [mul_I_re, im_sq_eq, hLe, abs_of_neg hs]; ring
      · rw [arg_I, abs_lt]; constructor <;> linarith
    · have ha : arg z < π / 2 := by rw [abs_of_pos h] at h2; exact h2
      have hs : 0 < Real.sin (2 * arg z) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith)
      refine ⟨-I, by simp [mem_slitPlane_iff], by simp, fun σ _ => mem_slitPlane_of_re_pos
        (by rw [hr (-I) (by simp)]; exact one_pos), fun σ _ => ?_, ?_, ?_⟩
      · rw [← hr (-I) (by simp) σ]; exact re_le_norm _
      · rw [mul_neg, neg_re, mul_I_re, neg_neg, im_sq_eq, hLe, abs_of_pos hs]
      · rw [arg_neg_I, abs_lt]; constructor <;> linarith
  have hb := norm_eiP_half_le_ray n hz hslit hcb hes hne (by rw [hdec]; positivity) harg
  rw [hdec] at hb
  rw [erfc_sub_erfcAsymp hz, norm_erfcAsymp_succ_sub, norm_div, norm_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 hπ)]
  calc ‖(ascPochhammer ℂ n).eval (1 / 2)‖ * ‖eiP (1 / 2 + n) (2 * Complex.log z)‖ / √π
      ≤ ‖(ascPochhammer ℂ n).eval (1 / 2)‖ *
          (‖z‖ * ‖cexp (-z ^ 2)‖ / (‖z‖ ^ (2 * n) * (‖z‖ ^ 2 * L))) / √π := by gcongr
    _ = _ := by
        have : 0 < √π := Real.sqrt_pos.2 hπ
        field_simp
        ring

theorem ascPochhammer_eval_ofReal (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl

/-- **DLMF §7.12(i)**: for `ph z = 0` the remainder of 7.12.1 is real, bounded in magnitude by the
first neglected term, and has the same sign `(−1)ⁿ` as that term. -/
theorem dlmf_7_12_1_remainder_real {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∃ r : ℝ, erfc x - erfcAsymp n x = r ∧ 0 < (-1) ^ n * r ∧
      |r| ≤ ‖erfcAsymp (n + 1) x - erfcAsymp n x‖ := by
  have hπ := Real.pi_pos
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set X : ℝ := x ^ 2
  have hX : 0 < X := by positivity
  set q : ℝ := 1 / 2 + n
  have hq : 0 ≤ q := by positivity
  set f : ℝ → ℝ := fun σ => Real.exp (-(X * (1 + σ))) * (1 + σ) ^ (-q) with hf
  have hfm : Measurable f := by fun_prop
  have hfint : IntegrableOn f (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 hX).const_mul (Real.exp (-X))).mono'
      hfm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun σ (hσ : 0 < σ) => ?_))
    have h1 : (1 + σ) ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_add,
      show -X + -X * σ = -(X * (1 + σ)) by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1
  have hJ : 0 < ∫ σ in Ioi (0 : ℝ), f σ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ (hσ : 0 < σ) =>
        by positivity)) hfint]
    have : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun σ (hσ : 0 < σ) =>
      ⟨(by positivity : 0 < f σ).ne', hσ⟩
    exact lt_of_lt_of_le (by simp) (measure_mono this)
  have hlog : 2 * Complex.log x = ((2 * Real.log x : ℝ) : ℂ) := by
    rw [← ofReal_log hx.le]; push_cast; ring
  have hexpw : cexp (2 * Complex.log x) = (X : ℂ) := by
    rw [exp_two_log hx0]; simp [X]
  have hray := eiP_eq_ray (p := 1 / 2 + n) (w := 2 * Complex.log x) (e := 1) (by simp; positivity)
    (fun σ hσ => mem_slitPlane_of_re_pos (by simp; linarith)) one_pos
    (fun σ hσ => by
      rw [mul_one, ← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith)
    (by simp [mem_slitPlane_iff]) (by rw [hexpw, mul_one, ofReal_re]; exact hX)
    (by rw [hlog, ofReal_im, arg_one]; simp [hπ])
  have hint : ∫ σ in Ioi (0 : ℝ), cexp (-(cexp (2 * Complex.log x) * (1 + σ * 1))) *
      (1 + σ * 1) ^ (-((1 : ℂ) / 2 + n)) = ((∫ σ in Ioi (0 : ℝ), f σ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have hσ' : (0 : ℝ) ≤ 1 + σ := by simp only [mem_Ioi] at hσ; linarith
    rw [hexpw, mul_one, show (1 : ℂ) + σ = ((1 + σ : ℝ) : ℂ) by push_cast; rfl,
      show -((1 : ℂ) / 2 + n) = ((-q : ℝ) : ℂ) by simp [q], ← ofReal_cpow hσ', hf]
    push_cast
    rfl
  have hpre : cexp ((1 - ((1 : ℂ) / 2 + n)) * (2 * Complex.log x)) * 1 =
      ((x / x ^ (2 * n) : ℝ) : ℂ) := by
    rw [mul_one, show (1 - ((1 : ℂ) / 2 + n)) * (2 * Complex.log x) =
      Complex.log x - (2 * n : ℕ) * Complex.log x by push_cast; ring, Complex.exp_sub,
      Complex.exp_natCast_mul, exp_log hx0]
    push_cast
    rfl
  rw [hint, hpre] at hray
  set P : ℝ := (ascPochhammer ℝ n).eval (1 / 2)
  have hP : 0 < P := ascPochhammer_pos n _ (by norm_num)
  have hPc : (ascPochhammer ℂ n).eval (1 / 2) = (P : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ascPochhammer_eval_ofReal]
  set r : ℝ := (-1) ^ n * P * (x / x ^ (2 * n) * ∫ σ in Ioi (0 : ℝ), f σ) / √π with hr
  have hR : erfc x - erfcAsymp n x = r := by
    rw [erfc_sub_erfcAsymp hx0, hray, hPc, hr]
    push_cast
    ring
  refine ⟨r, hR, ?_, ?_⟩
  · have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [hr, show (-1 : ℝ) ^ n * ((-1) ^ n * P * (x / x ^ (2 * n) * ∫ σ in Ioi (0 : ℝ), f σ) / √π) =
      ((-1) ^ n * (-1) ^ n) * (P * (x / x ^ (2 * n) * ∫ σ in Ioi (0 : ℝ), f σ) / √π) by ring, hsq,
      one_mul]
    have : 0 < √π := Real.sqrt_pos.2 hπ
    positivity
  · have hb := dlmf_7_12_1_remainder_right hx0 (by
      rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity) n
    rwa [hR, Complex.norm_real, Real.norm_eq_abs] at hb

end Azurite.DLMF
