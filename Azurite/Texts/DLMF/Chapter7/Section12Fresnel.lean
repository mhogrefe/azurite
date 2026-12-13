/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section9
public import Azurite.Texts.DLMF.Chapter5.Section11BoydRotate
public import Azurite.Texts.DLMF.Chapter7.Section12

@[expose] public section

/-!
# DLMF §7.12(ii) Asymptotic Expansions: Fresnel Integrals

**7.12.2–7.12.3** (`|ph z| ≤ π/2 − δ`). By 7.5.10, `g ± if = ((1 ± i)/2) e^{ζ²} erfc ζ` with
`ζ = ½√π (1 ∓ i) z`, and `ph ζ = ph z ∓ π/4` lies in the sector of 7.12.1. Combining the
expansions of 7.12.1 for `ζ` and `ζ'`, the odd (even) powers cancel in `f` (`g`).
- Uses the uniform bound of `norm_erfc_exp_sub_erfcAsymp_le`.
- After `n` terms the remainders are `O(|z|^{−4n−1})` and `O(|z|^{−4n−3})`, for every `z ≠ 0` in the
  sector.

**7.12.4–7.12.7** (`|ph z| < π/4`). These come from 7.7.10–7.7.11 in the variable `s = √t`
(`fresnelIntA`, `fresnelIntB`).
- Expand with `1/(s⁴ + 1) = ∑_{m<n} (−1)^m s^{4m} + (−1)ⁿ s^{4n}/(s⁴ + 1)`.
- Integrate termwise with the Gaussian moments of 5.9.1.

**The bounds.** DLMF's note: set `t = s²` and rotate the path to `ph s = −ph z` with
`integral_rotRay_eq`.
- On the rotated path `|s⁴ + 1| ≥ 1` for `|ph z| ≤ π/8`, and `≥ |sin(4 ph z)|` otherwise.
- The rotated integral of `e^{−π|z|²τ²/2} τ^k` is the first neglected term, at `|z|`.
-/

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-- The first `n` terms of 7.12.2: `(1/(πz)) ∑_{m<n} (−1)^m (½)_{2m}/(πz²/2)^{2m}`. -/
noncomputable def fresnelFAsymp (n : ℕ) (z : ℂ) : ℂ :=
  1 / (π * z) * ∑ m ∈ Finset.range n,
    (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m)

/-- The first `n` terms of 7.12.3: `(1/(πz)) ∑_{m<n} (−1)^m (½)_{2m+1}/(πz²/2)^{2m+1}`. -/
noncomputable def fresnelGAsymp (n : ℕ) (z : ℂ) : ℂ :=
  1 / (π * z) * ∑ m ∈ Finset.range n,
    (-1) ^ m * (ascPochhammer ℂ (2 * m + 1)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + 1)

/-! ### 7.12.2 and 7.12.3 -/

theorem fresnel_sum_pairs (h : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), h m = ∑ k ∈ Finset.range n, (h (2 * k) + h (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem sqrt_pi_div_sqrt_two_ne_zero : ((√π / √2 : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (div_pos (Real.sqrt_pos.2 Real.pi_pos) (by positivity)).ne'

theorem fresnelκ_eq_exp : fresnelκ = ((√π / √2 : ℝ) : ℂ) * cexp ((-(π / 4) : ℝ) * I) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h22 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  rw [fresnelκ, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  field_simp
  ring

theorem fresnelκ'_eq_exp : fresnelκ' = ((√π / √2 : ℝ) : ℂ) * cexp ((π / 4 : ℝ) * I) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h22 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  rw [fresnelκ', Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  field_simp

/-- `ζ = c e^{iθ} z` as `e^v` with `ℑv = ph z + θ`. -/
theorem exp_log_add_polar {z : ℂ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    cexp (Complex.log z + (Real.log c : ℝ) + (θ : ℝ) * I) = (c : ℂ) * cexp ((θ : ℝ) * I) * z ∧
      (Complex.log z + (Real.log c : ℝ) + (θ : ℝ) * I).im = arg z + θ := by
  constructor
  · rw [Complex.exp_add, Complex.exp_add, exp_log hz, ← ofReal_exp, Real.exp_log hc]; ring
  · simp [log_im]

/-- The uniform bound of 7.12.1 multiplied by `e^{ζ²}`:
`|e^{ζ²}(erfc ζ − (N terms))| ≤ C/|ζ|^{2N+1}`
for `ζ = eᵛ`, `|ℑv| ≤ 3π/4 − δ`. -/
theorem norm_exp_sq_mul_erfc_sub_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ v : ℂ, |v.im| ≤ 3 * π / 4 - δ →
      ‖cexp (cexp v ^ 2) * (erfc (cexp v) - erfcAsymp N (cexp v))‖ ≤
        C / ‖cexp v‖ ^ (2 * N + 1) := by
  obtain ⟨C, hC⟩ := norm_erfc_exp_sub_erfcAsymp_le N hδ hδ'
  refine ⟨C, fun v hv => ?_⟩
  have h1 : ‖cexp (cexp v ^ 2)‖ * ‖cexp (-cexp v ^ 2)‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, norm_one]
  rw [norm_mul]
  calc ‖cexp (cexp v ^ 2)‖ * ‖erfc (cexp v) - erfcAsymp N (cexp v)‖
      ≤ ‖cexp (cexp v ^ 2)‖ * (C * (‖cexp (-cexp v ^ 2)‖ / ‖cexp v‖ ^ (2 * N + 1))) :=
        mul_le_mul_of_nonneg_left (hC v hv) (norm_nonneg _)
    _ = C / ‖cexp v‖ ^ (2 * N + 1) * (‖cexp (cexp v ^ 2)‖ * ‖cexp (-cexp v ^ 2)‖) := by ring
    _ = _ := by rw [h1, mul_one]

/-- `((1 + i)/2) e^{ζ²}` times the first `N` terms of 7.12.1 at `ζ = κz`. -/
theorem fresnel_plus_asymp {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    (1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfcAsymp N (fresnelκ * z) =
      I / (π * z) * ∑ m ∈ Finset.range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) /
        (-I * (π * z ^ 2 / 2)) ^ m := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hss : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsq : (fresnelκ * z) ^ 2 = -I * (π * z ^ 2 / 2) := by
    rw [mul_pow, fresnelκ_sq]; ring
  have hI : -I * (π * z ^ 2 / 2) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.2 I_ne_zero) ?_
    exact div_ne_zero (mul_ne_zero hπ (pow_ne_zero 2 hz)) two_ne_zero
  have hk : fresnelκ * z ≠ 0 := mul_ne_zero fresnelκ_ne_zero hz
  have hexp : cexp ((fresnelκ * z) ^ 2) * cexp (-(fresnelκ * z) ^ 2) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [erfcAsymp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (fresnelκ * z) ^ (2 * m + 1) = (-I * (π * z ^ 2 / 2)) ^ m * (fresnelκ * z) by
    rw [pow_succ, pow_mul, hsq]]
  have hκ : fresnelκ = ((√π / 2 : ℝ) : ℂ) * (1 - I) := rfl
  have hfac : (1 + I) / 2 * (1 / ((√π : ℝ) : ℂ)) / fresnelκ = I / π := by
    rw [hκ]
    have h1I : (1 - I : ℂ) ≠ 0 := one_sub_I_ne_zero
    push_cast
    field_simp
    linear_combination (-1 - I) * hss + ((√π : ℝ) : ℂ) ^ 2 * I_sq
  calc (1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * (cexp (-(fresnelκ * z) ^ 2) / ((√π : ℝ) : ℂ) *
        ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / ((-I * (π * z ^ 2 / 2)) ^ m *
          (fresnelκ * z))))
      = ((1 + I) / 2 * (1 / ((√π : ℝ) : ℂ)) / fresnelκ) *
          (cexp ((fresnelκ * z) ^ 2) * cexp (-(fresnelκ * z) ^ 2)) *
          ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / ((-I * (π * z ^ 2 / 2)) ^ m * z)) := by
        field_simp
    _ = _ := by rw [hfac, hexp]; field_simp

/-- `((1 − i)/2) e^{ζ'²}` times the first `N` terms of 7.12.1 at `ζ' = κ'z`. -/
theorem fresnel_minus_asymp {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfcAsymp N (fresnelκ' * z) =
      -I / (π * z) * ∑ m ∈ Finset.range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) /
        (I * (π * z ^ 2 / 2)) ^ m := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hss : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsq : (fresnelκ' * z) ^ 2 = I * (π * z ^ 2 / 2) := by
    rw [mul_pow, fresnelκ'_sq]; ring
  have hI : I * (π * z ^ 2 / 2) ≠ 0 := by
    refine mul_ne_zero I_ne_zero ?_
    exact div_ne_zero (mul_ne_zero hπ (pow_ne_zero 2 hz)) two_ne_zero
  have hk : fresnelκ' * z ≠ 0 := mul_ne_zero fresnelκ'_ne_zero hz
  have hexp : cexp ((fresnelκ' * z) ^ 2) * cexp (-(fresnelκ' * z) ^ 2) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [erfcAsymp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (fresnelκ' * z) ^ (2 * m + 1) = (I * (π * z ^ 2 / 2)) ^ m * (fresnelκ' * z) by
    rw [pow_succ, pow_mul, hsq]]
  have hκ : fresnelκ' = ((√π / 2 : ℝ) : ℂ) * (1 + I) := rfl
  have hfac : (1 - I) / 2 * (1 / ((√π : ℝ) : ℂ)) / fresnelκ' = -I / π := by
    rw [hκ]
    have h1I : (1 + I : ℂ) ≠ 0 := one_add_I_ne_zero
    push_cast
    field_simp
    linear_combination (-1 + I) * hss + ((√π : ℝ) : ℂ) ^ 2 * I_sq
  calc (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * (cexp (-(fresnelκ' * z) ^ 2) /
        ((√π : ℝ) : ℂ) * ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) /
          ((I * (π * z ^ 2 / 2)) ^ m * (fresnelκ' * z))))
      = ((1 - I) / 2 * (1 / ((√π : ℝ) : ℂ)) / fresnelκ') *
          (cexp ((fresnelκ' * z) ^ 2) * cexp (-(fresnelκ' * z) ^ 2)) *
          ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / ((I * (π * z ^ 2 / 2)) ^ m * z)) := by
        field_simp
    _ = _ := by rw [hfac, hexp]; field_simp

theorem neg_I_mul_pow_two_mul (u : ℂ) (k : ℕ) : (-I * u) ^ (2 * k) = (-1) ^ k * u ^ (2 * k) := by
  rw [pow_mul, show (-I * u) ^ 2 = -1 * u ^ 2 by linear_combination u ^ 2 * I_sq, mul_pow,
    ← pow_mul]

theorem I_mul_pow_two_mul (u : ℂ) (k : ℕ) : (I * u) ^ (2 * k) = (-1) ^ k * u ^ (2 * k) := by
  rw [pow_mul, show (I * u) ^ 2 = -1 * u ^ 2 by linear_combination u ^ 2 * I_sq, mul_pow,
    ← pow_mul]

/-- The `f`-combination: `((g + if) − (g − if))/(2i)` of the `2n`-term expansions is
`fresnelFAsymp`. -/
theorem fresnel_combine_F {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ((1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfcAsymp (2 * n) (fresnelκ * z) -
      (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfcAsymp (2 * n) (fresnelκ' * z)) / (2 * I) =
      fresnelFAsymp n z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set u : ℂ := π * z ^ 2 / 2
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero hπ (pow_ne_zero 2 hz)) two_ne_zero
  rw [fresnel_plus_asymp hz, fresnel_minus_asymp hz, fresnel_sum_pairs, fresnel_sum_pairs,
    fresnelFAsymp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ (-I * u), pow_succ (I * u), neg_I_mul_pow_two_mul, I_mul_pow_two_mul,
    pow_succ (-1 : ℂ) (2 * k), pow_mul (-1 : ℂ) 2]
  have hk := neg_one_pow_mul_self k
  have hk0 : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu2 : u ^ (2 * k) ≠ 0 := pow_ne_zero _ hu
  field_simp
  linear_combination (-(I * (ascPochhammer ℂ (2 * k)).eval (1 / 2) * π * z ^ 2)) * hk

/-- The `g`-combination: `((g + if) + (g − if))/2` of the `(2n+1)`-term expansions is
`fresnelGAsymp`. -/
theorem fresnel_combine_G {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ((1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfcAsymp (2 * n + 1) (fresnelκ * z) +
      (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfcAsymp (2 * n + 1) (fresnelκ' * z)) / 2 =
      fresnelGAsymp n z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set u : ℂ := π * z ^ 2 / 2
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero hπ (pow_ne_zero 2 hz)) two_ne_zero
  rw [fresnel_plus_asymp hz, fresnel_minus_asymp hz, Finset.sum_range_succ,
    Finset.sum_range_succ, fresnel_sum_pairs, fresnel_sum_pairs, fresnelGAsymp,
    neg_I_mul_pow_two_mul, I_mul_pow_two_mul,
    show ∀ S T a b : ℂ, (I / (π * z) * (S + a) + -I / (π * z) * (T + b)) / 2 =
      (I / (π * z) * S + -I / (π * z) * T) / 2 + I / (π * z) * (a - b) / 2 from
      fun S T a b => by ring, sub_self, mul_zero, zero_div, add_zero,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ (-I * u), pow_succ (I * u), neg_I_mul_pow_two_mul, I_mul_pow_two_mul,
    pow_succ (-1 : ℂ) (2 * k), pow_mul (-1 : ℂ) 2, pow_succ u (2 * k)]
  have hk0 : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu2 : u ^ (2 * k) ≠ 0 := pow_ne_zero _ hu
  have hk := neg_one_pow_mul_self k
  field_simp
  linear_combination (-(2 * (ascPochhammer ℂ (2 * k + 1)).eval (1 / 2) * u ^ (2 * k))) * hk

/-- The remainders of the two `erfc` expansions bound those of `f` and `g`. -/
theorem fresnel_rem_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 2 - δ →
      ‖(1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfc (fresnelκ * z) -
          (1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfcAsymp N (fresnelκ * z)‖ +
        ‖(1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfc (fresnelκ' * z) -
          (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfcAsymp N (fresnelκ' * z)‖ ≤
        C / ‖z‖ ^ (2 * N + 1) := by
  obtain ⟨C, hC⟩ := norm_exp_sq_mul_erfc_sub_le N hδ hδ'
  have hc : 0 < √π / √2 := div_pos (Real.sqrt_pos.2 Real.pi_pos) (by positivity)
  set K : ℝ := ‖(1 + I) / 2‖ * (C / (√π / √2) ^ (2 * N + 1)) +
    ‖(1 - I) / 2‖ * (C / (√π / √2) ^ (2 * N + 1))
  refine ⟨K, fun z hz harg => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hpi := Real.pi_pos
  have side : ∀ (κ : ℂ) (θ : ℝ) (σ : ℂ), κ = ((√π / √2 : ℝ) : ℂ) * cexp ((θ : ℝ) * I) →
      |θ| = π / 4 →
      ‖σ * cexp ((κ * z) ^ 2) * erfc (κ * z) - σ * cexp ((κ * z) ^ 2) * erfcAsymp N (κ * z)‖ ≤
        ‖σ‖ * (C / (√π / √2) ^ (2 * N + 1)) / ‖z‖ ^ (2 * N + 1) := by
    intro κ θ σ hκ hθ
    obtain ⟨e1, e2⟩ := exp_log_add_polar hz hc θ
    have hv : |(Complex.log z + (Real.log (√π / √2) : ℝ) + (θ : ℝ) * I).im| ≤
        3 * π / 4 - δ := by
      rw [e2]
      calc |arg z + θ| ≤ |arg z| + |θ| := abs_add_le _ _
        _ ≤ _ := by rw [hθ]; linarith
    have h := hC _ hv
    rw [e1, ← hκ] at h
    have hnorm : ‖κ * z‖ = √π / √2 * ‖z‖ := by
      rw [norm_mul, hκ, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc]
    rw [hnorm, mul_pow (√π / √2) ‖z‖] at h
    rw [← mul_sub, mul_assoc, norm_mul]
    calc ‖σ‖ * ‖cexp ((κ * z) ^ 2) * (erfc (κ * z) - erfcAsymp N (κ * z))‖
        ≤ ‖σ‖ * (C / ((√π / √2) ^ (2 * N + 1) * ‖z‖ ^ (2 * N + 1))) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by field_simp
  have h1 := side fresnelκ (-(π / 4)) ((1 + I) / 2) fresnelκ_eq_exp (by
    rw [abs_neg, abs_of_pos (by positivity)])
  have h2 := side fresnelκ' (π / 4) ((1 - I) / 2) fresnelκ'_eq_exp (by
    rw [abs_of_pos (by positivity)])
  calc _ ≤ ‖(1 + I) / 2‖ * (C / (√π / √2) ^ (2 * N + 1)) / ‖z‖ ^ (2 * N + 1) +
        ‖(1 - I) / 2‖ * (C / (√π / √2) ^ (2 * N + 1)) / ‖z‖ ^ (2 * N + 1) := add_le_add h1 h2
    _ = _ := by ring

/-- **DLMF 7.12.2**: `f(z) ∼ (1/(πz)) ∑ (−1)^m (½)_{2m}/(πz²/2)^{2m}` as `z → ∞` in
`|ph z| ≤ π/2 − δ`. After `n` terms the remainder is at most `C/|z|^{4n+1}` for every `z ≠ 0` in the
sector. -/
theorem dlmf_7_12_2 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 2 - δ →
      ‖fresnelAuxF z - fresnelFAsymp n z‖ ≤ C / ‖z‖ ^ (4 * n + 1) := by
  obtain ⟨C, hC⟩ := fresnel_rem_bound hδ hδ' (2 * n)
  refine ⟨C / 2, fun z hz harg => ?_⟩
  have h := hC z hz harg
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by ring] at h
  have hf : fresnelAuxF z = ((1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfc (fresnelκ * z) -
      (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfc (fresnelκ' * z)) / (2 * I) := by
    rw [← dlmf_7_5_10_plus, ← dlmf_7_5_10_minus]
    field_simp
    ring
  rw [hf, ← fresnel_combine_F hz, ← sub_div, norm_div, norm_mul, norm_I, mul_one,
    Complex.norm_two]
  calc _ ≤ (‖(1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfc (fresnelκ * z) -
          (1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfcAsymp (2 * n) (fresnelκ * z)‖ +
        ‖(1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfc (fresnelκ' * z) -
          (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfcAsymp (2 * n) (fresnelκ' * z)‖) / 2 := by
        gcongr
        refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
        congr 1
        ring
    _ ≤ C / ‖z‖ ^ (4 * n + 1) / 2 := by gcongr
    _ = _ := by ring

/-- **DLMF 7.12.3**: `g(z) ∼ (1/(πz)) ∑ (−1)^m (½)_{2m+1}/(πz²/2)^{2m+1}` as `z → ∞` in
`|ph z| ≤ π/2 − δ`. After `n` terms the remainder is at most `C/|z|^{4n+3}` for every `z ≠ 0` in the
sector. -/
theorem dlmf_7_12_3 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 2 - δ →
      ‖fresnelAuxG z - fresnelGAsymp n z‖ ≤ C / ‖z‖ ^ (4 * n + 3) := by
  obtain ⟨C, hC⟩ := fresnel_rem_bound hδ hδ' (2 * n + 1)
  refine ⟨C / 2, fun z hz harg => ?_⟩
  have h := hC z hz harg
  rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring] at h
  have hg : fresnelAuxG z = ((1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfc (fresnelκ * z) +
      (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfc (fresnelκ' * z)) / 2 := by
    rw [← dlmf_7_5_10_plus, ← dlmf_7_5_10_minus]
    ring
  rw [hg, ← fresnel_combine_G hz, ← sub_div, norm_div, Complex.norm_two]
  calc _ ≤ (‖(1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfc (fresnelκ * z) -
          (1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfcAsymp (2 * n + 1) (fresnelκ * z)‖ +
        ‖(1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfc (fresnelκ' * z) -
          (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) *
            erfcAsymp (2 * n + 1) (fresnelκ' * z)‖) / 2 := by
        gcongr
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1
        ring
    _ ≤ C / ‖z‖ ^ (4 * n + 3) / 2 := by gcongr
    _ = _ := by ring

end Azurite.DLMF
