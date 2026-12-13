/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section5

@[expose] public section

/-!
# DLMF §7.6 Series Expansions

§7.6(i) Power series, 7.6.1–7.6.7, all convergent for every complex `z` (stated as `HasSum`).

* 7.6.1, 7.6.4, 7.6.6 integrate the Maclaurin series of `e^{−t²}`, `cos(πt²/2)`, `sin(πt²/2)`
  termwise along `[0, z]` (`hasSum_originSegInt`, dominated convergence).
* 7.6.2 integrates `e^{z²} e^{−(zs)²} = e^{z²(1−s²)}` termwise, with the Wallis-type integral
  `∫_0^1 (1 − s²)^n ds = 2^n n!/(2n + 1)!!` (`integral_one_sub_sq_pow`).
* 7.6.3 splits into even terms (`e^{−z²}`) and odd terms (7.6.2 at `iz`, with
  `Γ(k + 3/2) = √π (2k + 1)!!/2^{k+1}`, `Gamma_half_odd`).
* 7.6.5, 7.6.7 combine 7.5.8 with 7.6.2 and split even and odd terms, as DLMF indicates.

§7.6(ii) (expansions in spherical Bessel functions, 7.6.8–7.6.11) is deferred until the
spherical Bessel functions of §10.47 exist.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval Nat

namespace Azurite.DLMF

/-! ### Termwise integration along `[0, z]` -/

/-- If `f(w) = ∑ cₙ w^{pₙ}` with `∑ ‖cₙ‖ R^{pₙ}` convergent for every `R`, then
`∫_0^z f = ∑ cₙ z^{pₙ+1}/(pₙ + 1)`. -/
theorem hasSum_originSegInt {f : ℂ → ℂ} {c : ℕ → ℂ} {p : ℕ → ℕ}
    (hf : ∀ w, HasSum (fun n => c n * w ^ p n) (f w))
    (hs : ∀ R : ℝ, Summable fun n => ‖c n‖ * R ^ p n) (z : ℂ) :
    HasSum (fun n => c n * z ^ (p n + 1) / (p n + 1)) (originSegInt f z) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := fun n (s : ℝ) => c n * (z * s) ^ p n * z)
    (f := fun s : ℝ => f (z * s) * z)
    (fun n _ => ‖c n‖ * ‖z‖ ^ p n * ‖z‖)
    (fun n => (by fun_prop : Continuous fun s : ℝ => c n * (z * s) ^ p n * z).aestronglyMeasurable)
    (fun n => ae_of_all _ fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs.1, mul_pow]
      gcongr
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ hs.1.le hs.2))
    (ae_of_all _ fun _ _ => (hs ‖z‖).mul_right ‖z‖)
    intervalIntegrable_const
    (ae_of_all _ fun s _ => (hf (z * s)).mul_right z)
  have hterm : ∀ n, ∫ s in (0 : ℝ)..1, c n * (z * s) ^ p n * z =
      c n * z ^ (p n + 1) / (p n + 1) := by
    intro n
    have hc : ∀ s : ℝ, c n * (z * s) ^ p n * z = c n * z ^ (p n + 1) * ((s ^ p n : ℝ) : ℂ) := by
      intro s; push_cast; ring
    simp_rw [hc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_pow]
    push_cast
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    ring
  simp only [hterm] at h
  exact h

/-- `∑ ‖cₙ‖ R^{2pₙ}`-type summability for subsequences of `x^m/m!`. -/
theorem summable_pow_div_factorial_comp {i : ℕ → ℕ} (hi : Function.Injective i) (x : ℝ) :
    Summable fun n => x ^ i n / (i n)! :=
  (Real.summable_pow_div_factorial x).comp_injective hi

/-! ### 7.6.1 -/

theorem hasSum_cexp_neg_sq (w : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n / (n ! : ℂ) * w ^ (2 * n)) (cexp (-w ^ 2)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-w ^ 2)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1
  funext n
  rw [neg_pow, pow_mul]
  ring

theorem erfPrim_eq_originSegInt (z : ℂ) : erfPrim z = originSegInt (fun w => cexp (-w ^ 2)) z :=
  rfl

/-- **7.6.1**: `erf z = (2/√π) ∑ (−1)ⁿ z^{2n+1}/(n!(2n + 1))`. -/
theorem dlmf_7_6_1 (z : ℂ) :
    HasSum (fun n : ℕ => 2 / ((√π : ℝ) : ℂ) * ((-1) ^ n * z ^ (2 * n + 1) / (n ! * (2 * n + 1))))
      (erf z) := by
  have h := hasSum_originSegInt (p := fun n => 2 * n) hasSum_cexp_neg_sq (fun R => by
    have := Real.summable_pow_div_factorial (R ^ 2)
    refine this.congr fun n => ?_
    simp [norm_pow, pow_mul]
    ring) z
  rw [erf_eq, erfPrim_eq_originSegInt]
  convert h.mul_left (2 / ((√π : ℝ) : ℂ)) using 1
  funext n
  push_cast
  field_simp

/-! ### 7.6.4 and 7.6.6 -/

/-- **7.6.4**: `C(z) = ∑ (−1)ⁿ (π/2)^{2n} z^{4n+1}/((2n)!(4n + 1))`. -/
theorem dlmf_7_6_4 (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * (π / 2 : ℂ) ^ (2 * n) / ((2 * n)! * (4 * n + 1)) *
      z ^ (4 * n + 1)) (fresnelC z) := by
  have hf : ∀ w : ℂ, HasSum (fun n : ℕ => (-1) ^ n * (π / 2 : ℂ) ^ (2 * n) / ((2 * n)! : ℂ) *
      w ^ (4 * n)) (Complex.cos (π / 2 * w ^ 2)) := by
    intro w
    convert Complex.hasSum_cos (π / 2 * w ^ 2) using 1
    funext n
    rw [mul_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]
    ring
  have h := hasSum_originSegInt (p := fun n => 4 * n) hf (fun R => by
    have := summable_pow_div_factorial_comp (i := fun n => 2 * n)
      (fun a b h => by simpa using h) (π / 2 * R ^ 2)
    refine this.congr fun n => ?_
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_two]
    rw [mul_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]
    ring) (z := z)
  rw [fresnelC_eq]
  convert h using 1
  funext n
  push_cast
  field_simp

/-- **7.6.6**: `S(z) = ∑ (−1)ⁿ (π/2)^{2n+1} z^{4n+3}/((2n + 1)!(4n + 3))`. -/
theorem dlmf_7_6_6 (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * (π / 2 : ℂ) ^ (2 * n + 1) / ((2 * n + 1)! * (4 * n + 3)) *
      z ^ (4 * n + 3)) (fresnelS z) := by
  have hf : ∀ w : ℂ, HasSum (fun n : ℕ => (-1) ^ n * (π / 2 : ℂ) ^ (2 * n + 1) /
      ((2 * n + 1)! : ℂ) * w ^ (4 * n + 2)) (Complex.sin (π / 2 * w ^ 2)) := by
    intro w
    convert Complex.hasSum_sin (π / 2 * w ^ 2) using 1
    funext n
    rw [mul_pow, ← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by ring]
    ring
  have h := hasSum_originSegInt (p := fun n => 4 * n + 2) hf (fun R => by
    have := summable_pow_div_factorial_comp (i := fun n => 2 * n + 1)
      (fun a b h => by simpa using h) (π / 2 * R ^ 2)
    refine this.congr fun n => ?_
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_two]
    rw [mul_pow, ← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by ring]
    ring) (z := z)
  rw [fresnelS_eq]
  convert h using 1
  funext n
  push_cast
  field_simp
  ring

/-! ### 7.6.2 -/

theorem doubleFactorial_ne_zero_complex (n : ℕ) : ((n‼ : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos n).ne'

/-- The §4.24 coefficient `∫_0^1 (1 − s²)ⁿ ds = 2·4⋯(2n)/(3·5⋯(2n + 1))` is
`2ⁿ n!/(2n + 1)!!`. -/
theorem arctanEulerCoeff_eq (n : ℕ) :
    arctanEulerCoeff n = 2 ^ n * n ! / ((2 * n + 1)‼ : ℕ) := by
  induction n with
  | zero => simp [arctanEulerCoeff]
  | succ n ih =>
    rw [arctanEulerCoeff, Finset.prod_range_succ, ← arctanEulerCoeff, ih,
      show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two,
      Nat.factorial_succ]
    have hpos : (0 : ℝ) < ((2 * n + 1)‼ : ℕ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    push_cast
    field_simp
    ring

/-- `e^{z²} ∫_0^z e^{−t²} dt = ∑ 2ⁿ z^{2n+1}/(1·3⋯(2n + 1))`: integrate
`e^{z²(1 − s²)} z = ∑ (z²)ⁿ (1 − s²)ⁿ z/n!` termwise. -/
theorem hasSum_cexp_sq_mul_erfPrim (z : ℂ) :
    HasSum (fun n : ℕ => 2 ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℕ))
      (cexp (z ^ 2) * erfPrim z) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := fun n (s : ℝ) => (z ^ 2) ^ n / n ! * z * (((1 - s ^ 2) ^ n : ℝ) : ℂ))
    (f := fun s : ℝ => cexp (z ^ 2 * ((1 - s ^ 2 : ℝ) : ℂ)) * z)
    (fun n _ => (‖z‖ ^ 2) ^ n / n ! * ‖z‖)
    (fun n => (by fun_prop : Continuous fun s : ℝ =>
      (z ^ 2) ^ n / n ! * z * (((1 - s ^ 2) ^ n : ℝ) : ℂ)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h1 : (1 - s ^ 2) ^ n ≤ 1 := pow_le_one₀ h0 (by nlinarith)
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
      exact mul_le_of_le_one_right (by positivity) h1)
    (ae_of_all _ fun _ _ => (Real.summable_pow_div_factorial _).mul_right _)
    intervalIntegrable_const
    (ae_of_all _ fun s _ => by
      have := (NormedSpace.expSeries_div_hasSum_exp (z ^ 2 * ((1 - s ^ 2 : ℝ) : ℂ))).mul_right z
      rw [← Complex.exp_eq_exp_ℂ] at this
      convert this using 1
      funext n
      push_cast
      rw [mul_pow, ← pow_mul]
      ring)
  have hterm : ∀ n : ℕ, ∫ s in (0 : ℝ)..1, (z ^ 2) ^ n / n ! * z * (((1 - s ^ 2) ^ n : ℝ) : ℂ) =
      2 ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℕ) := by
    intro n
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_one_sub_sq_pow, arctanEulerCoeff_eq]
    have := doubleFactorial_ne_zero_complex (2 * n + 1)
    have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    field_simp
    ring
  have hval : ∫ s in (0 : ℝ)..1, cexp (z ^ 2 * ((1 - s ^ 2 : ℝ) : ℂ)) * z =
      cexp (z ^ 2) * erfPrim z := by
    rw [erfPrim, ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  simp only [hterm, hval] at h
  exact h

/-- **7.6.2**: `erf z = (2/√π) e^{−z²} ∑ 2ⁿ z^{2n+1}/(1·3⋯(2n + 1))`. -/
theorem dlmf_7_6_2 (z : ℂ) :
    HasSum (fun n : ℕ => 2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2) *
      (2 ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℕ))) (erf z) := by
  have h := (hasSum_cexp_sq_mul_erfPrim z).mul_left (2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2))
  convert h using 1
  have hE : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [erf_eq]
  linear_combination (-(2 / ((√π : ℝ) : ℂ) * erfPrim z)) * hE

/-! ### 7.6.3 -/

/-- `Γ(k + 3/2) = √π (2k + 1)!!/2^{k+1}`. -/
theorem Gamma_half_odd (k : ℕ) :
    Real.Gamma ((2 * k + 1) / 2 + 1) = √π * ((2 * k + 1)‼ : ℕ) / 2 ^ (k + 1) := by
  induction k with
  | zero =>
    rw [show ((2 * ((0 : ℕ) : ℝ) + 1)) / 2 + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    simp
    ring
  | succ k ih =>
    rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) / 2 + 1 = ((2 * k + 1) / 2 + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, Nat.doubleFactorial_add_two]
    push_cast
    field_simp
    ring

/-- **7.6.3**: `w(z) = ∑ (iz)ⁿ/Γ(n/2 + 1)`. -/
theorem dlmf_7_6_3 (z : ℂ) :
    HasSum (fun n : ℕ => (I * z) ^ n / Complex.Gamma (n / 2 + 1)) (faddeeva z) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have he : HasSum (fun k : ℕ => (I * z) ^ (2 * k) / Complex.Gamma (((2 * k : ℕ) : ℂ) / 2 + 1))
      (cexp (-z ^ 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-z ^ 2)
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    funext k
    rw [show (((2 * k : ℕ) : ℂ) / 2 + 1) = (k : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial, pow_mul, mul_pow, I_sq]
    ring
  have ho : HasSum (fun k : ℕ => (I * z) ^ (2 * k + 1) /
      Complex.Gamma (((2 * k + 1 : ℕ) : ℂ) / 2 + 1)) (cexp (-z ^ 2) * erf (I * z)) := by
    have h := (hasSum_cexp_sq_mul_erfPrim (I * z)).mul_left (2 / ((√π : ℝ) : ℂ))
    convert h using 1
    · funext k
      have hG : Complex.Gamma (((2 * k + 1 : ℕ) : ℂ) / 2 + 1) =
          ((√π * ((2 * k + 1)‼ : ℕ) / 2 ^ (k + 1) : ℝ) : ℂ) := by
        rw [← Gamma_half_odd, ← Complex.Gamma_ofReal]
        push_cast
        rfl
      rw [hG]
      have := doubleFactorial_ne_zero_complex (2 * k + 1)
      push_cast
      field_simp
      ring
    · rw [erf_eq, mul_pow, I_sq]
      ring_nf
  have h := HasSum.even_add_odd (f := fun n : ℕ => (I * z) ^ n / Complex.Gamma (n / 2 + 1)) he ho
  convert h using 1
  rw [dlmf_7_2_3, dlmf_7_2_2, show -I * z = -(I * z) by ring, erf_neg]
  ring

/-! ### 7.6.5 and 7.6.7 -/

/-- 7.6.2 at `kz` when `2k² = σπi`: `e^{(kz)²} erf(kz) = (2k/√π) ∑ (σπi)ⁿ z^{2n+1}/(2n + 1)!!`. -/
theorem hasSum_erf_mul_rot {k σ : ℂ} (hk : 2 * k ^ 2 = σ * π * I) (z : ℂ) :
    HasSum (fun n : ℕ => 2 / ((√π : ℝ) : ℂ) * k *
      ((σ * π * I) ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℕ)))
      (cexp ((k * z) ^ 2) * erf (k * z)) := by
  have h := (dlmf_7_6_2 (k * z)).mul_left (cexp ((k * z) ^ 2))
  convert h using 1
  funext n
  have hE : cexp ((k * z) ^ 2) * cexp (-(k * z) ^ 2) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hp : 2 ^ n * (k * z) ^ (2 * n + 1) = k * ((σ * π * I) ^ n * z ^ (2 * n + 1)) := by
    rw [← hk]
    ring
  rw [hp]
  linear_combination (-(2 / ((√π : ℝ) : ℂ) * (k * ((σ * π * I) ^ n * z ^ (2 * n + 1)) /
    ((2 * n + 1)‼ : ℕ)))) * hE

/-- The first series of 7.6.5 / second of 7.6.7: `∑ (−1)ⁿ π^{2n} z^{4n+1}/(1·3⋯(4n + 1))`. -/
noncomputable def fresnelSerA (z : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * (π : ℂ) ^ (2 * n) / ((4 * n + 1)‼ : ℕ) * z ^ (4 * n + 1)

/-- The second series of 7.6.5 / first of 7.6.7: `∑ (−1)ⁿ π^{2n+1} z^{4n+3}/(1·3⋯(4n + 3))`. -/
noncomputable def fresnelSerB (z : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * (π : ℂ) ^ (2 * n + 1) / ((4 * n + 3)‼ : ℕ) * z ^ (4 * n + 3)

/-- Splitting `∑ (σπi)ⁿ z^{2n+1}/(2n + 1)!!` (`σ² = 1`) into even and odd terms. -/
theorem fresnelSer_split {σ s : ℂ} (hσ : σ ^ 2 = 1) (z : ℂ)
    (h : HasSum (fun n : ℕ => (σ * π * I) ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℕ)) s) :
    Summable (fresnelSerA z) ∧ Summable (fresnelSerB z) ∧
      s = (∑' n, fresnelSerA z n) + σ * I * ∑' n, fresnelSerB z n := by
  have hsq : (σ * π * I) ^ 2 = -(π : ℂ) ^ 2 := by
    rw [mul_pow, mul_pow, hσ, I_sq]; ring
  have hA : (fun m => (σ * π * I) ^ (2 * m) * z ^ (2 * (2 * m) + 1) /
      ((2 * (2 * m) + 1)‼ : ℕ)) = fresnelSerA z := by
    funext m
    rw [fresnelSerA, pow_mul, hsq, show 2 * (2 * m) + 1 = 4 * m + 1 by ring, neg_pow, ← pow_mul]
    ring
  have hB : (fun m => (σ * π * I) ^ (2 * m + 1) * z ^ (2 * (2 * m + 1) + 1) /
      ((2 * (2 * m + 1) + 1)‼ : ℕ)) = fun m => σ * I * fresnelSerB z m := by
    funext m
    rw [fresnelSerB, pow_succ, pow_mul, hsq, show 2 * (2 * m + 1) + 1 = 4 * m + 3 by ring,
      neg_pow, ← pow_mul]
    ring
  have hsA : Summable (fresnelSerA z) := by
    rw [← hA]
    exact h.summable.comp_injective (i := fun m => 2 * m) (fun a b h => by simpa using h)
  have hsB' : Summable fun m => σ * I * fresnelSerB z m := by
    rw [← hB]
    exact h.summable.comp_injective (i := fun m => 2 * m + 1) (fun a b h => by simpa using h)
  have hσ0 : σ * I ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hσ) I_ne_zero
  have hsB : Summable (fresnelSerB z) := by
    refine (hsB'.mul_left (σ * I)⁻¹).congr fun m => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hσ0, one_mul]
  refine ⟨hsA, hsB, ?_⟩
  have he : HasSum (fun m => (σ * π * I) ^ (2 * m) * z ^ (2 * (2 * m) + 1) /
      ((2 * (2 * m) + 1)‼ : ℕ)) (∑' n, fresnelSerA z n) := by
    rw [hA]; exact hsA.hasSum
  have ho : HasSum (fun m => (σ * π * I) ^ (2 * m + 1) * z ^ (2 * (2 * m + 1) + 1) /
      ((2 * (2 * m + 1) + 1)‼ : ℕ)) (σ * I * ∑' n, fresnelSerB z n) := by
    rw [hB]; exact hsB.hasSum.mul_left _
  exact h.unique (HasSum.even_add_odd (f := fun n : ℕ => (σ * π * I) ^ n * z ^ (2 * n + 1) /
    ((2 * n + 1)‼ : ℕ)) he ho)

theorem fresnelκ_factor : (1 + I) / 2 * (2 / ((√π : ℝ) : ℂ) * fresnelκ) = 1 := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  rw [fresnelκ]
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * I_sq

theorem fresnelκ'_factor : (1 - I) / 2 * (2 / ((√π : ℝ) : ℂ) * fresnelκ') = 1 := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  rw [fresnelκ']
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * I_sq

/-- The two series behind 7.6.5 and 7.6.7:
`e^{−πiz²/2}(C + iS) = A − iB` and `e^{πiz²/2}(C − iS) = A + iB`. -/
theorem fresnel_series_pm (z : ℂ) :
    Summable (fresnelSerA z) ∧ Summable (fresnelSerB z) ∧
      cexp (-(π / 2 * I * z ^ 2)) * (fresnelC z + I * fresnelS z) =
        (∑' n, fresnelSerA z n) + (-1) * I * ∑' n, fresnelSerB z n ∧
      cexp (π / 2 * I * z ^ 2) * (fresnelC z - I * fresnelS z) =
        (∑' n, fresnelSerA z n) + 1 * I * ∑' n, fresnelSerB z n := by
  have hp := (hasSum_erf_mul_rot (k := fresnelκ) (σ := -1)
    (by rw [fresnelκ_sq]; ring) z).mul_left ((1 + I) / 2)
  have hm := (hasSum_erf_mul_rot (k := fresnelκ') (σ := 1)
    (by rw [fresnelκ'_sq]; ring) z).mul_left ((1 - I) / 2)
  have hp' : HasSum (fun n : ℕ => ((-1) * π * I) ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℕ))
      (cexp (-(π / 2 * I * z ^ 2)) * (fresnelC z + I * fresnelS z)) := by
    convert hp using 1
    · funext n
      rw [← mul_assoc ((1 + I) / 2), fresnelκ_factor]
      exact (one_mul _).symm
    · rw [dlmf_7_5_8_plus, mul_pow, fresnelκ_sq,
        show -(π / 2 * I) * z ^ 2 = -(π / 2 * I * z ^ 2) by ring]
      ring
  have hm' : HasSum (fun n : ℕ => (1 * π * I) ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℕ))
      (cexp (π / 2 * I * z ^ 2) * (fresnelC z - I * fresnelS z)) := by
    convert hm using 1
    · funext n
      rw [← mul_assoc ((1 - I) / 2), fresnelκ'_factor]
      exact (one_mul _).symm
    · rw [dlmf_7_5_8_minus, mul_pow, fresnelκ'_sq]
      ring
  obtain ⟨hA, hB, h1⟩ := fresnelSer_split (σ := -1) (by norm_num) z hp'
  obtain ⟨-, -, h2⟩ := fresnelSer_split (σ := 1) (by norm_num) z hm'
  exact ⟨hA, hB, h1, h2⟩

/-- **7.6.5**: `C(z) = cos(πz²/2) ∑ (−1)ⁿ π^{2n} z^{4n+1}/(1·3⋯(4n + 1))
+ sin(πz²/2) ∑ (−1)ⁿ π^{2n+1} z^{4n+3}/(1·3⋯(4n + 3))`; both series converge
(`fresnel_series_pm`). -/
theorem dlmf_7_6_5 (z : ℂ) :
    fresnelC z = Complex.cos (π / 2 * z ^ 2) * (∑' n, fresnelSerA z n) +
      Complex.sin (π / 2 * z ^ 2) * ∑' n, fresnelSerB z n := by
  obtain ⟨-, -, h1, h2⟩ := fresnel_series_pm z
  rw [(cexp_fresnel_pm z).2] at h1
  rw [(cexp_fresnel_pm z).1] at h2
  set c := Complex.cos (π / 2 * z ^ 2)
  set sn := Complex.sin (π / 2 * z ^ 2)
  have hcs : sn ^ 2 + c ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  linear_combination ((c + I * sn) / 2) * h1 + ((c - I * sn) / 2) * h2 +
    (-fresnelC z) * hcs + (fresnelC z * sn ^ 2 - sn * ∑' n, fresnelSerB z n) * I_sq

/-- **7.6.7**: `S(z) = −cos(πz²/2) ∑ (−1)ⁿ π^{2n+1} z^{4n+3}/(1·3⋯(4n + 3))
+ sin(πz²/2) ∑ (−1)ⁿ π^{2n} z^{4n+1}/(1·3⋯(4n + 1))`. -/
theorem dlmf_7_6_7 (z : ℂ) :
    fresnelS z = -Complex.cos (π / 2 * z ^ 2) * (∑' n, fresnelSerB z n) +
      Complex.sin (π / 2 * z ^ 2) * ∑' n, fresnelSerA z n := by
  obtain ⟨-, -, h1, h2⟩ := fresnel_series_pm z
  rw [(cexp_fresnel_pm z).2] at h1
  rw [(cexp_fresnel_pm z).1] at h2
  set c := Complex.cos (π / 2 * z ^ 2)
  set sn := Complex.sin (π / 2 * z ^ 2)
  have hcs : sn ^ 2 + c ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  linear_combination (-I / 2 * (c + I * sn)) * h1 - (-I / 2 * (c - I * sn)) * h2 +
    (-fresnelS z) * hcs + (fresnelS z * (c ^ 2 - (I ^ 2 - 1) * sn ^ 2) -
      (sn * (∑' n, fresnelSerA z n) - c * ∑' n, fresnelSerB z n)) * I_sq

end Azurite.DLMF
