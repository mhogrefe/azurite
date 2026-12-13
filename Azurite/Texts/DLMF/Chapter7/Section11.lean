/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11Expint
public import Azurite.Texts.DLMF.Chapter6.Section11
public import Azurite.Texts.DLMF.Chapter7.Section10

@[expose] public section

/-!
# DLMF §7.11 Relations to Other Functions

**Incomplete gamma functions and `E_p`.** For 7.11.1–7.11.3 all three right sides depend only on
`z²`, while `erf` is odd, so with principal branches they hold for `ℜz > 0` only. DLMF gives no
condition; the counterexamples at `z = −1` are `dlmf_7_11_1_neg`, `dlmf_7_11_2_neg`.
- 7.11.1: the lower incomplete gamma function `γ(a, z)` (`incGammaLower`, 8.2.1 along
  `[0, z]`), with `s = u²`.
- 7.11.2: from 7.7.4 at `a = 1`, using `Γ(a, z)` of §6.11.
- 7.11.3: `E_p` (`genExpInt` of §2.11, on the Riemann surface of `ln`, at `w = ln z²`). Both
  sides have the derivative `−2e^{−z²}` on `ℜz > 0` and tend to `0` at `+∞`.

**Confluent and generalized hypergeometric functions.** Kummer's `M` (13.2.2, `kummerM`) and
`pFq` (16.2.1, `hypergeomPFQ`) are defined by their series.
- 7.11.4, 7.11.6, 7.11.7 are the series 7.6.1, 7.6.2, 7.6.4, 7.6.6 term by term, combined
  with 7.5.8 for 7.11.6.
- 7.11.5, which involves Kummer's `U`, is deferred like 6.11.2–6.11.3.
-/

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 7.11.1 -/

/-- **DLMF 8.2.1**: `γ(a, z) = ∫_0^z t^{a−1} e^{−t} dt` along `[0, z]`, principal power. -/
noncomputable def incGammaLower (a z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (z * s) ^ (a - 1) * cexp (-(z * s)) * z

theorem image_sq_Ioo : (fun u : ℝ => u ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨√x, ⟨Real.sqrt_pos.2 h0, ?_⟩, Real.sq_sqrt h0.le⟩
    rw [Real.sqrt_lt' one_pos]; linarith

/-- **DLMF 7.11.1**: `erf z = γ(½, z²)/√π`, `ℜz > 0`. -/
theorem dlmf_7_11_1 {z : ℂ} (hz : 0 < z.re) : erf z = incGammaLower (1 / 2) (z ^ 2) / √π := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  set g : ℝ → ℂ := fun s => (z ^ 2 * s) ^ ((1 / 2 : ℂ) - 1) * cexp (-(z ^ 2 * s)) * z ^ 2
  have himg := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun u : ℝ => u ^ 2) (f' := fun u => 2 * u) measurableSet_Ioo
    (fun x _ => (hasDerivAt_pow 2 x).hasDerivWithinAt.congr_deriv (by simp))
    (fun a ha b hb h => by
      exact (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 h) g
  rw [image_sq_Ioo] at himg
  have hL : incGammaLower (1 / 2) (z ^ 2) = ∫ s in Ioo (0 : ℝ) 1, g s := by
    rw [incGammaLower, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, |2 * u| • g (u ^ 2) = 2 * (cexp (-(z * u) ^ 2) * z) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hzu : 0 < (z * u).re := by rw [mul_comm, re_ofReal_mul]; positivity
    have hzu0 : z * u ≠ 0 := fun h => by rw [h, zero_re] at hzu; exact lt_irrefl _ hzu
    have hsq : (z ^ 2 * ((u ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) = (z * u)⁻¹ := by
      rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg,
        show z ^ 2 * ((u ^ 2 : ℝ) : ℂ) = (z * u) ^ 2 by push_cast; ring,
        cpow_half_eq_of_sq rfl hzu]
    simp only [g]
    rw [hsq, abs_of_pos (by positivity), real_smul]
    push_cast
    field_simp
  have himg' : ∫ s in Ioo (0 : ℝ) 1, g s = ∫ u in Ioo (0 : ℝ) 1, 2 * (cexp (-(z * u) ^ 2) * z) :=
    himg.trans (setIntegral_congr_fun measurableSet_Ioo hpt)
  rw [hL, himg', integral_const_mul, erf_eq,
    erfPrim, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  field_simp

/-- 7.11.1 fails for `ℜz < 0`: at `z = −1` the two sides differ (the right side is even). -/
theorem dlmf_7_11_1_neg : erf (-1) ≠ incGammaLower (1 / 2) ((-1) ^ 2) / √π := by
  have h1 := dlmf_7_11_1 (z := 1) (by simp)
  rw [one_pow] at h1
  rw [neg_one_sq, ← h1, erf_neg]
  intro h
  have h2 : erf 1 = 0 := by linear_combination -h / 2
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, erf_ofReal] at h2
  have := BZ_erf_pos one_pos
  exact absurd (ofReal_eq_zero.1 h2) this.ne'

/-! ### 7.11.2 -/

/-- **DLMF 7.11.2**: `erfc z = Γ(½, z²)/√π`, `ℜz > 0` (7.7.4 at `a = 1`). -/
theorem dlmf_7_11_2 {z : ℂ} (hz : 0 < z.re) : erfc z = incGammaUpper (1 / 2) (z ^ 2) / √π := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h := dlmf_7_7_4 (a := 1) (by simp) hz
  simp only [div_one, one_mul, neg_mul, one_cpow] at h
  rw [show ((π : ℂ)) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) from ofReal_cpow_one_half Real.pi_pos.le] at h
  have hU : incGammaUpper (1 / 2) (z ^ 2) =
      cexp (-z ^ 2) * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ) := by
    rw [incGammaUpper, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg, add_comm (z ^ 2), neg_add,
      Complex.exp_add]
    ring
  rw [hU, h]
  have he : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp
  linear_combination (-erfc z) * he

/-- 7.11.2 fails for `ℜz < 0`: at `z = −1`. -/
theorem dlmf_7_11_2_neg : erfc (-1) ≠ incGammaUpper (1 / 2) ((-1) ^ 2) / √π := by
  have h1 := dlmf_7_11_2 (z := 1) (by simp)
  rw [one_pow] at h1
  rw [neg_one_sq, ← h1, dlmf_7_4_2]
  intro h
  have h2 : erfc 1 = 1 := by linear_combination -h / 2
  rw [dlmf_7_2_2] at h2
  have h3 : erf 1 = 0 := by linear_combination -h2
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, erf_ofReal] at h3
  exact (BZ_erf_pos one_pos).ne' (ofReal_eq_zero.1 h3)

/-! ### 7.11.3 -/

theorem cexp_half_log_sq {z : ℂ} (hz : 0 < z.re) : cexp (Complex.log (z ^ 2) * (1 / 2)) = z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  rw [← cpow_def_of_ne_zero (pow_ne_zero 2 hz0), cpow_half_eq_of_sq rfl hz]

/-- `E_{1/2}(z²)`'s integral part: `∫_{z²}^∞ e^{−t} t^{−1/2} dt = √π erfc z`, `ℜz > 0`. -/
theorem eiP_half_log_sq {z : ℂ} (hz : 0 < z.re) :
    eiP (1 / 2) (Complex.log (z ^ 2)) = √π * erfc z := by
  set Φ : ℂ → ℂ := fun z => eiP (1 / 2) (Complex.log (z ^ 2)) - √π * erfc z with hΦ
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hd : ∀ z : ℂ, 0 < z.re → HasDerivAt Φ 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
    have hlog : HasDerivAt (fun z => Complex.log (z ^ 2)) (2 * z / z ^ 2) z := by
      have := ((hasDerivAt_pow 2 z).clog (sq_mem_slitPlane hz))
      convert this using 1; simp
    have h := ((hasDerivAt_eiP (1 / 2) _).comp z hlog).sub
      ((hasDerivAt_erfc_complex z).const_mul (√π : ℂ))
    refine h.congr_deriv ?_
    have hexp : cexp (Complex.log (z ^ 2)) = z ^ 2 := Complex.exp_log (pow_ne_zero 2 hz0)
    have hhalf : cexp ((1 - 1 / 2) * Complex.log (z ^ 2)) = z := by
      rw [show (1 - 1 / 2 : ℂ) * Complex.log (z ^ 2) = Complex.log (z ^ 2) * (1 / 2) by ring,
        cexp_half_log_sq hz]
    simp only [eiF, hexp, hhalf]
    field_simp
    ring
  have hconst : ∀ w : ℂ, 0 < w.re → Φ w = Φ 1 := fun w hw =>
    isOpen_re_pos.is_const_of_deriv_eq_zero isPreconnected_re_pos
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hw (by simp : (0 : ℝ) < (1 : ℂ).re)
  -- `Φ(x) → 0` as `x → +∞`
  have hlim : Tendsto (fun x : ℝ => Φ x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => eiP (1 / 2) (Complex.log ((x : ℂ) ^ 2))) atTop (𝓝 0) := by
      have hl : Tendsto (fun x : ℝ => Real.log (x ^ 2)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_pow_atTop two_ne_zero)
      refine ((tendsto_eiP_atTop (1 / 2)).comp hl).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply]
      rw [← ofReal_pow, ofReal_log (by positivity)]
    have h2 : Tendsto (fun x : ℝ => erfc (x : ℂ)) atTop (𝓝 0) := by
      have := (continuous_ofReal.tendsto 0).comp dlmf_7_3_F1_top
      rw [ofReal_zero] at this
      exact this.congr fun x => (erfc_ofReal x).symm
    simpa [hΦ] using h1.sub (h2.const_mul (√π : ℂ))
  have hΦ1 : Φ 1 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (hconst x (by simpa using hx)).symm
  have := hconst z hz
  rw [hΦ1] at this
  simp only [hΦ] at this
  linear_combination this

/-- **DLMF 7.11.3**: `erfc z = (z/√π) E_{1/2}(z²)`, `ℜz > 0` (principal branch:
`E_p(z²) = genExpInt p (ln z²)`). -/
theorem dlmf_7_11_3 {z : ℂ} (hz : 0 < z.re) :
    erfc z = z / √π * genExpInt (1 / 2) (Complex.log (z ^ 2)) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  rw [genExpInt, eiP_half_log_sq hz,
    show (1 / 2 - 1 : ℂ) * Complex.log (z ^ 2) = -(Complex.log (z ^ 2) * (1 / 2)) by ring,
    Complex.exp_neg, cexp_half_log_sq hz]
  field_simp

/-! ### Kummer's `M` and the generalized hypergeometric series -/

/-- **DLMF 13.2.2**: Kummer's function `M(a, b, z) = ∑ (a)ₛ zˢ/((b)ₛ s!)`. -/
noncomputable def kummerM (a b z : ℂ) : ℂ :=
  ∑' s : ℕ, (ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b * z ^ s / s !

/-- **DLMF 16.2.1**: `pFq(a₁, …, a_p; b₁, …, b_q; z) = ∑ (a₁)ₖ⋯(a_p)ₖ zᵏ/((b₁)ₖ⋯(b_q)ₖ k!)`. -/
noncomputable def hypergeomPFQ (as bs : List ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (as.map fun a => (ascPochhammer ℂ k).eval a).prod /
    (bs.map fun b => (ascPochhammer ℂ k).eval b).prod * z ^ k / k !

theorem ascPochhammer_eval_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) :
    ∀ n : ℕ, (ascPochhammer ℂ n).eval a ≠ 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih fun h => ?_
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem add_natCast_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ) : a + n ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at this
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `a (a+1)ₛ = (a)ₛ (a + s)`. -/
theorem ascPochhammer_eval_shift (a : ℂ) (s : ℕ) :
    a * (ascPochhammer ℂ s).eval (a + 1) = (ascPochhammer ℂ s).eval a * (a + s) := by
  have h1 := ascPochhammer_succ_eval s a
  have h2 : (ascPochhammer ℂ (s + 1)).eval a = a * (ascPochhammer ℂ s).eval (a + 1) := by
    rw [ascPochhammer_succ_left]; simp
  rw [← h2, h1]

/-- `(a)ₛ = a/(a + s) · (a+1)ₛ`. -/
theorem ascPochhammer_eval_div {a : ℂ} (s : ℕ) (h : a + s ≠ 0) :
    (ascPochhammer ℂ s).eval a = a / (a + s) * (ascPochhammer ℂ s).eval (a + 1) := by
  rw [div_mul_eq_mul_div, eq_div_iff h, ascPochhammer_eval_shift]

/-- `(3/2)ₛ = (2s+1)!!/2ˢ`. -/
theorem ascPochhammer_three_halves (s : ℕ) :
    (ascPochhammer ℂ s).eval (3 / 2) = ((2 * s + 1)‼ : ℕ) / 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval, ih, show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by ring,
      Nat.doubleFactorial_add_two]
    push_cast
    field_simp
    ring

/-- `(½)ₙ n! = (2n)!/4ⁿ`. -/
theorem ascPochhammer_half_mul_factorial (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 2) * n ! = ((2 * n) ! : ℕ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast at ih ⊢
    rw [show (ascPochhammer ℂ n).eval (1 / 2) * (1 / 2 + n) * ((n + 1) * n !) =
      ((ascPochhammer ℂ n).eval (1 / 2) * n !) * ((1 / 2 + n) * (n + 1)) by ring, ih]
    field_simp
    ring

/-- `(3/2)ₙ n! = (2n+1)!/4ⁿ`. -/
theorem ascPochhammer_three_halves_mul_factorial (n : ℕ) :
    (ascPochhammer ℂ n).eval (3 / 2) * n ! = ((2 * n + 1) ! : ℕ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by
      ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast at ih ⊢
    rw [show (ascPochhammer ℂ n).eval (3 / 2) * (3 / 2 + n) * ((n + 1) * n !) =
      ((ascPochhammer ℂ n).eval (3 / 2) * n !) * ((3 / 2 + n) * (n + 1)) by ring, ih]
    field_simp
    ring

/-! ### 7.11.4 -/

theorem kummerM_half_eq (w : ℂ) :
    kummerM (1 / 2) (3 / 2) w = ∑' s : ℕ, w ^ s / (s ! * (2 * s + 1)) := by
  refine tsum_congr fun s => ?_
  have h2 : (1 / 2 + (s : ℂ)) ≠ 0 := add_natCast_ne_zero_of_re_pos (by norm_num) s
  have hP := ascPochhammer_eval_ne_zero_of_re_pos (a := 1 / 2 + 1) (by norm_num) s
  rw [ascPochhammer_eval_div s h2, show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num,
    mul_div_cancel_right₀ _ hP]
  have e : (1 / 2 : ℂ) / (1 / 2 + s) = 1 / (2 * s + 1) := by
    rw [div_eq_div_iff h2 (by norm_cast)]; ring
  have : (2 * (s : ℂ) + 1) ≠ 0 := by norm_cast
  rw [e]
  field_simp

theorem kummerM_one_eq (w : ℂ) :
    kummerM 1 (3 / 2) w = ∑' s : ℕ, 2 ^ s * w ^ s / ((2 * s + 1)‼ : ℕ) := by
  refine tsum_congr fun s => ?_
  rw [ascPochhammer_eval_one, ascPochhammer_three_halves]
  have : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : (((2 * s + 1)‼ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  field_simp

/-- **DLMF 7.11.4**: `erf z = (2z/√π) M(½, 3/2, −z²) = (2z/√π) e^{−z²} M(1, 3/2, z²)`. -/
theorem dlmf_7_11_4 (z : ℂ) :
    erf z = 2 * z / √π * kummerM (1 / 2) (3 / 2) (-z ^ 2) ∧
      erf z = 2 * z / √π * cexp (-z ^ 2) * kummerM 1 (3 / 2) (z ^ 2) := by
  constructor
  · rw [kummerM_half_eq, ← tsum_mul_left, ← (dlmf_7_6_1 z).tsum_eq]
    refine tsum_congr fun s => ?_
    rw [neg_pow (z ^ 2), ← pow_mul]
    ring
  · rw [kummerM_one_eq, ← tsum_mul_left, ← (dlmf_7_6_2 z).tsum_eq]
    refine tsum_congr fun s => ?_
    rw [← pow_mul]
    ring

/-! ### 7.11.6 -/

/-- **DLMF 7.11.6**: `C(z) + iS(z) = z M(½, 3/2, πiz²/2) = z e^{πiz²/2} M(1, 3/2, −πiz²/2)`. -/
theorem dlmf_7_11_6 (z : ℂ) :
    fresnelC z + I * fresnelS z = z * kummerM (1 / 2) (3 / 2) (π / 2 * I * z ^ 2) ∧
      fresnelC z + I * fresnelS z =
        z * cexp (π / 2 * I * z ^ 2) * kummerM 1 (3 / 2) (-(π / 2 * I * z ^ 2)) := by
  have hk2 : (fresnelκ * z) ^ 2 = -(π / 2 * I * z ^ 2) := by
    rw [mul_pow, fresnelκ_sq]; ring
  have hf := fresnelκ_factor
  obtain ⟨h1, h2⟩ := dlmf_7_11_4 (fresnelκ * z)
  constructor
  · rw [dlmf_7_5_8_plus, h1, hk2, neg_neg]
    linear_combination (z * kummerM (1 / 2) (3 / 2) (π / 2 * I * z ^ 2)) * hf
  · rw [dlmf_7_5_8_plus, h2, hk2, neg_neg]
    linear_combination (z * cexp (π / 2 * I * z ^ 2) *
      kummerM 1 (3 / 2) (-(π / 2 * I * z ^ 2))) * hf

/-! ### 7.11.7 -/

theorem hypergeomPFQ_one_two (a b₁ b₂ w : ℂ) :
    hypergeomPFQ [a] [b₁, b₂] w = ∑' k : ℕ, (ascPochhammer ℂ k).eval a /
      ((ascPochhammer ℂ k).eval b₁ * (ascPochhammer ℂ k).eval b₂) * w ^ k / k ! := by
  simp [hypergeomPFQ]

theorem neg_pi_sq_quartic_pow (z : ℂ) (n : ℕ) :
    (-(π ^ 2 * z ^ 4 / 16) : ℂ) ^ n = (-1) ^ n * (π ^ (2 * n) * z ^ (4 * n)) / (4 ^ n * 4 ^ n) := by
  rw [neg_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_pow]
  norm_num
  ring

theorem pi_div_two_pow_two_mul (n : ℕ) : (π / 2 : ℂ) ^ (2 * n) = π ^ (2 * n) / 4 ^ n := by
  rw [div_pow, pow_mul (2 : ℂ)]
  norm_num

/-- **DLMF 7.11.7**: `C(z) = z ₁F₂(¼; 5/4, ½; −π²z⁴/16)`,
`S(z) = (πz³/6) ₁F₂(¾; 7/4, 3/2; −π²z⁴/16)`. -/
theorem dlmf_7_11_7 (z : ℂ) :
    fresnelC z = z * hypergeomPFQ [1 / 4] [5 / 4, 1 / 2] (-(π ^ 2 * z ^ 4 / 16)) ∧
      fresnelS z = π * z ^ 3 / 6 * hypergeomPFQ [3 / 4] [7 / 4, 3 / 2] (-(π ^ 2 * z ^ 4 / 16)) := by
  constructor
  · rw [hypergeomPFQ_one_two, ← tsum_mul_left, ← (dlmf_7_6_4 z).tsum_eq]
    refine tsum_congr fun n => ?_
    have h4 : (1 / 4 + (n : ℂ)) ≠ 0 := add_natCast_ne_zero_of_re_pos (by norm_num) n
    have hP := ascPochhammer_eval_ne_zero_of_re_pos (a := 1 / 4 + 1) (by norm_num) n
    have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (((2 * n) ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn : (4 * (n : ℂ) + 1) ≠ 0 := by norm_cast
    have e2 : (ascPochhammer ℂ n).eval (1 / 2) = ((2 * n) ! : ℕ) / 4 ^ n / n ! := by
      rw [← ascPochhammer_half_mul_factorial]; field_simp
    rw [show (5 / 4 : ℂ) = 1 / 4 + 1 by norm_num, ascPochhammer_eval_div n h4, e2,
      neg_pi_sq_quartic_pow, pi_div_two_pow_two_mul]
    generalize (ascPochhammer ℂ n).eval (1 / 4 + 1) = P at hP ⊢
    rw [show (1 / 4 : ℂ) / (1 / 4 + n) = 1 / (4 * n + 1) by
      rw [div_eq_div_iff h4 hn]; ring]
    field_simp
    ring
  · rw [hypergeomPFQ_one_two, ← tsum_mul_left, ← (dlmf_7_6_6 z).tsum_eq]
    refine tsum_congr fun n => ?_
    have h4 : (3 / 4 + (n : ℂ)) ≠ 0 := add_natCast_ne_zero_of_re_pos (by norm_num) n
    have hP := ascPochhammer_eval_ne_zero_of_re_pos (a := 3 / 4 + 1) (by norm_num) n
    have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (((2 * n + 1) ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn : (4 * (n : ℂ) + 3) ≠ 0 := by norm_cast
    have e2 : (ascPochhammer ℂ n).eval (3 / 2) = ((2 * n + 1) ! : ℕ) / 4 ^ n / n ! := by
      rw [← ascPochhammer_three_halves_mul_factorial]; field_simp
    rw [show (7 / 4 : ℂ) = 3 / 4 + 1 by norm_num, ascPochhammer_eval_div n h4, e2,
      neg_pi_sq_quartic_pow, pow_succ (π / 2 : ℂ), pi_div_two_pow_two_mul]
    generalize (ascPochhammer ℂ n).eval (3 / 4 + 1) = P at hP ⊢
    rw [show (3 / 4 : ℂ) / (3 / 4 + n) = 3 / (4 * n + 3) by
      rw [div_eq_div_iff h4 hn]; ring]
    field_simp
    ring

end Azurite.DLMF
