/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Pole

@[expose] public section

/-!
# The algebraic functions of the Fermat curve on a sheet

`docs/schneider_beta_plan.md`, F7.5.  On the open strip, with `x = sin²φ`:

* `sg φ = sin^{2/N} φ`, `cg φ = cos^{2/N} φ`: the coordinates `u`, `v` of the Fermat curve
  (`sg^N + cg^N = 1`);
* `mkv k g φ = χ_k(g)·sg^r·cg^s·sg^{−N}·cg^{−N}`: the differential of the first kind divided by
  `dx`, `dU g φ k = mkv k g φ · (2 sin φ cos φ)` (`dU_eq`);
* the derivatives of all of these with respect to `φ` are algebraic expressions times
  `dx/dφ = 2 sin φ cos φ` (`hasDerivAt_sg`, …, `hasDerivAt_mkv`, `hasDerivAt_hP`).
-/

namespace Azurite.Fermat

open Complex Set
open scoped Real

variable {N : ℕ} [NeZero N]

/-! ### Logarithmic derivatives -/

theorem hasDerivAt_pow_log {f : ℂ → ℂ} {a x : ℂ} (h : HasDerivAt f (f x * a) x) (n : ℕ) :
    HasDerivAt (fun y => f y ^ n) (f x ^ n * (n * a)) x := by
  cases n with
  | zero => simpa using hasDerivAt_const x (1 : ℂ)
  | succ n =>
    have := h.pow (n + 1)
    convert this using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

theorem hasDerivAt_mul_log {f g : ℂ → ℂ} {a b x : ℂ} (hf : HasDerivAt f (f x * a) x)
    (hg : HasDerivAt g (g x * b) x) :
    HasDerivAt (fun y => f y * g y) (f x * g x * (a + b)) x := by
  convert hf.mul hg using 1
  ring

theorem hasDerivAt_inv_log {f : ℂ → ℂ} {a x : ℂ} (hf : HasDerivAt f (f x * a) x)
    (h0 : f x ≠ 0) : HasDerivAt (fun y => (f y)⁻¹) ((f x)⁻¹ * (-a)) x := by
  convert hf.inv h0 using 1
  field_simp

/-! ### The coordinates of the curve -/

/-- `u = sin^{2/N} φ`. -/
noncomputable def sg (N : ℕ) (φ : ℂ) : ℂ := Complex.sin φ ^ ((2 : ℂ) / N)

/-- `v = cos^{2/N} φ`. -/
noncomputable def cg (N : ℕ) (φ : ℂ) : ℂ := Complex.cos φ ^ ((2 : ℂ) / N)

theorem natCast_ne_zero' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

theorem cpow_two_div_pow (x : ℂ) : (x ^ ((2 : ℂ) / N)) ^ N = x ^ 2 := by
  rw [← Complex.cpow_nat_mul, mul_div_cancel₀ _ natCast_ne_zero']
  exact Complex.cpow_ofNat x 2

theorem sg_pow (φ : ℂ) : sg N φ ^ N = Complex.sin φ ^ 2 := cpow_two_div_pow _

theorem cg_pow (φ : ℂ) : cg N φ ^ N = Complex.cos φ ^ 2 := cpow_two_div_pow _

omit [NeZero N] in
theorem sg_ne_zero {φ : ℂ} (hφ : φ ∈ oS) : sg N φ ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (sin_ne_zero_of_mem_oS hφ))

omit [NeZero N] in
theorem cg_ne_zero {φ : ℂ} (hφ : φ ∈ oS) : cg N φ ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (cos_ne_zero_of_mem_oS hφ))

omit [NeZero N] in
theorem cpow_eα {x : ℂ} (hx : x ≠ 0) (k : Idx N) :
    x ^ (eα k : ℂ) = (x ^ ((2 : ℂ) / N)) ^ k.1.1.val / x := by
  have h : ((eα k : ℝ) : ℂ) = (k.1.1.val : ℂ) * ((2 : ℂ) / N) - 1 := by
    simp only [eα, ea]
    push_cast
    ring
  rw [h, Complex.cpow_sub _ _ hx, Complex.cpow_one, Complex.cpow_nat_mul]

omit [NeZero N] in
theorem cpow_eβ {x : ℂ} (hx : x ≠ 0) (k : Idx N) :
    x ^ (eβ k : ℂ) = (x ^ ((2 : ℂ) / N)) ^ k.1.2.val / x := by
  have h : ((eβ k : ℝ) : ℂ) = (k.1.2.val : ℂ) * ((2 : ℂ) / N) - 1 := by
    simp only [eβ, eb]
    push_cast
    ring
  rw [h, Complex.cpow_sub _ _ hx, Complex.cpow_one, Complex.cpow_nat_mul]

/-- `dx/dφ`. -/
noncomputable def dx (φ : ℂ) : ℂ := 2 * Complex.sin φ * Complex.cos φ

theorem dx_ne_zero {φ : ℂ} (hφ : φ ∈ oS) : dx φ ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (sin_ne_zero_of_mem_oS hφ)) (cos_ne_zero_of_mem_oS hφ)

theorem hasDerivAt_sin_sq (φ : ℂ) : HasDerivAt (fun z => Complex.sin z ^ 2) (dx φ) φ := by
  have h : HasDerivAt (fun z => Complex.sin z ^ 2)
      ((2 : ℕ) * Complex.sin φ ^ (2 - 1) * Complex.cos φ) φ := (Complex.hasDerivAt_sin φ).pow 2
  convert h using 1
  simp [dx]

theorem hasDerivAt_sg {φ : ℂ} (hφ : φ ∈ oS) :
    HasDerivAt (sg N) (sg N φ * ((1 / (N : ℂ)) * (sg N φ)⁻¹ ^ N * dx φ)) φ := by
  have hs := sin_ne_zero_of_mem_oS hφ
  have hc := cos_ne_zero_of_mem_oS hφ
  have hN := natCast_ne_zero' (N := N)
  have h := (Complex.hasDerivAt_sin φ).cpow_const (c := (2 : ℂ) / N)
    (sin_mem_slitPlane (mem_Sdom_of_mem_oS hφ))
  have h' : HasDerivAt (sg N)
      ((2 : ℂ) / N * Complex.sin φ ^ ((2 : ℂ) / N - 1) * Complex.cos φ) φ := h
  convert h' using 1
  rw [Complex.cpow_sub _ _ hs, Complex.cpow_one, inv_pow]
  show sg N φ * (1 / (N : ℂ) * (sg N φ ^ N)⁻¹ * dx φ) = _
  rw [sg_pow, dx]
  simp only [sg]
  field_simp

theorem hasDerivAt_cg {φ : ℂ} (hφ : φ ∈ oS) :
    HasDerivAt (cg N) (cg N φ * (-((1 / (N : ℂ)) * (cg N φ)⁻¹ ^ N * dx φ))) φ := by
  have hs := sin_ne_zero_of_mem_oS hφ
  have hc := cos_ne_zero_of_mem_oS hφ
  have hN := natCast_ne_zero' (N := N)
  have h := (Complex.hasDerivAt_cos φ).cpow_const (c := (2 : ℂ) / N)
    (cos_mem_slitPlane (mem_Sdom_of_mem_oS hφ))
  have h' : HasDerivAt (cg N)
      ((2 : ℂ) / N * Complex.cos φ ^ ((2 : ℂ) / N - 1) * -Complex.sin φ) φ := h
  convert h' using 1
  rw [Complex.cpow_sub _ _ hc, Complex.cpow_one, inv_pow]
  show cg N φ * (-(1 / (N : ℂ) * (cg N φ ^ N)⁻¹ * dx φ)) = _
  rw [cg_pow, dx]
  simp only [cg]
  field_simp

/-! ### The differentials divided by `dx` -/

/-- `χ_k(g)·u^r·v^s·u^{−N}·v^{−N}`. -/
noncomputable def mkv (k : Idx N) (g : Grp N) (φ : ℂ) : ℂ :=
  chi k g * sg N φ ^ k.1.1.val * cg N φ ^ k.1.2.val * (sg N φ)⁻¹ ^ N * (cg N φ)⁻¹ ^ N

/-- The logarithmic derivative of `mkv` with respect to `x`. -/
noncomputable def qv (k : Idx N) (φ : ℂ) : ℂ :=
  (1 / (N : ℂ)) * (((k.1.1.val : ℂ) - N) * (sg N φ)⁻¹ ^ N + ((N : ℂ) - k.1.2.val) * (cg N φ)⁻¹ ^ N)

theorem dU_eq (k : Idx N) (g : Grp N) {φ : ℂ} (hφ : φ ∈ oS) :
    dU g φ k = mkv k g φ * dx φ := by
  have hs := sin_ne_zero_of_mem_oS hφ
  have hc := cos_ne_zero_of_mem_oS hφ
  simp only [dU, sF, mkv, dx, inv_pow, sg_pow, cg_pow]
  rw [cpow_eα hs, cpow_eβ hc]
  simp only [sg, cg]
  field_simp

theorem hasDerivAt_mkv (k : Idx N) (g : Grp N) {φ : ℂ} (hφ : φ ∈ oS) :
    HasDerivAt (mkv k g) (mkv k g φ * (qv k φ * dx φ)) φ := by
  have h1 := hasDerivAt_pow_log (hasDerivAt_sg (N := N) hφ) k.1.1.val
  have h2 := hasDerivAt_pow_log (hasDerivAt_cg (N := N) hφ) k.1.2.val
  have h3 := hasDerivAt_pow_log
    (hasDerivAt_inv_log (hasDerivAt_sg (N := N) hφ) (sg_ne_zero hφ)) N
  have h4 := hasDerivAt_pow_log
    (hasDerivAt_inv_log (hasDerivAt_cg (N := N) hφ) (cg_ne_zero hφ)) N
  have h0 : HasDerivAt (fun _ : ℂ => chi k g) (chi k g * 0) φ := by
    simpa using hasDerivAt_const φ (chi k g)
  have h := hasDerivAt_mul_log (hasDerivAt_mul_log (hasDerivAt_mul_log
    (hasDerivAt_mul_log h0 h1) h2) h3) h4
  have h' : HasDerivAt (mkv k g) (chi k g * sg N φ ^ k.1.1.val * cg N φ ^ k.1.2.val
      * (sg N φ)⁻¹ ^ N * (cg N φ)⁻¹ ^ N * (0 + k.1.1.val * (1 / (N : ℂ) * (sg N φ)⁻¹ ^ N * dx φ)
      + k.1.2.val * -(1 / (N : ℂ) * (cg N φ)⁻¹ ^ N * dx φ)
      + N * -(1 / (N : ℂ) * (sg N φ)⁻¹ ^ N * dx φ)
      + N * - -(1 / (N : ℂ) * (cg N φ)⁻¹ ^ N * dx φ))) φ := h
  convert h' using 1
  simp only [mkv, qv]
  ring

theorem hasDerivAt_hP {φ₁ φ : ℂ} (hne : Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2 ≠ 0) :
    HasDerivAt (hP φ₁) (-(hP φ₁ φ ^ 2) * dx φ) φ := by
  have h := ((hasDerivAt_sin_sq φ).sub_const (Complex.sin φ₁ ^ 2)).inv hne
  have h' : HasDerivAt (hP φ₁) (-dx φ / (Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2) ^ 2) φ := h
  convert h' using 1
  rw [hP]
  field_simp

end Azurite.Fermat
