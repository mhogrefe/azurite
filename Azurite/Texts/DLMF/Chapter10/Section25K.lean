/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section25Def
public import Azurite.Texts.DLMF.Chapter10.Section2Y

@[expose] public section

/-!
# The modified Bessel function `K_ν`

`K_ν` is defined by 10.27.4, `K_ν = ½π(I_{−ν} − I_ν)/sin νπ`, with the limiting value at integers;
the limit is `tendsto_besselK_int`. (DLMF's own characterization 10.25.3, by the behaviour at `∞`,
belongs to §10.25.)
-/

open Complex Filter Topology
open scoped Real

namespace Azurite.DLMF

theorem besselI_eq_mul_besselE (ν z : ℂ) :
    besselI ν z = (1 / 2 * z) ^ ν * besselE ν (I * z) := by
  rw [besselI_eq_pseries, pseries, besselE]
  congr 1
  refine tsum_congr fun k => ?_
  rw [besselIC, show 1 / 4 * (I * z) ^ 2 = (-1) * (1 / 4 * z ^ 2) by rw [mul_pow, I_sq]; ring,
    mul_pow (-1 : ℂ)]
  ring

/-- `I_ν(z)` is entire in `ν` (`z ≠ 0`). -/
theorem differentiable_besselI_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun ν => besselI ν z := by
  have e : (fun ν => besselI ν z) = fun ν => (1 / 2 * z) ^ ν * besselE ν (I * z) :=
    funext fun ν => besselI_eq_mul_besselE ν z
  rw [e]
  exact (differentiable_id.const_cpow (Or.inl (mul_ne_zero (by norm_num) hz))).mul
    (differentiable_besselE_nu (I * z))

open Classical in
/-- **DLMF 10.27.4** (as definition): `K_ν(z) = ½π(I_{−ν}(z) − I_ν(z))/sin νπ` for `ν ∉ ℤ`, and its
limit for `ν ∈ ℤ`. -/
noncomputable def besselK (ν z : ℂ) : ℂ :=
  if ∃ n : ℤ, ν = n then 1 / 2 * deriv (fun μ => besselI (-μ) z - besselI μ z) ν / cos (ν * π)
  else π / 2 * (besselI (-ν) z - besselI ν z) / sin (ν * π)

/-- **DLMF 10.27.4**. -/
theorem dlmf_10_27_4 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselK ν z = π / 2 * (besselI (-ν) z - besselI ν z) / sin (ν * π) := by
  have hc : ¬ ∃ n : ℤ, ν = n := by rintro ⟨n, rfl⟩; exact hν n rfl
  simp only [besselK, hc, ↓reduceIte]

theorem besselI_int_eq (n : ℤ) (z : ℂ) : besselI n z = (I ^ n)⁻¹ * besselJ n (I * z) := by
  rw [besselI_eq_mul_besselE, besselJ_eq_mul_besselE, cpow_intCast, cpow_intCast,
    show 1 / 2 * (I * z) = I * (1 / 2 * z) by ring, mul_zpow I, mul_assoc,
    inv_mul_cancel_left₀ (zpow_ne_zero _ I_ne_zero)]

/-- **DLMF 10.27.1**: `I_{−n} = I_n`. -/
theorem dlmf_10_27_1 (n : ℤ) (z : ℂ) : besselI (-(n : ℂ)) z = besselI n z := by
  rw [show -(n : ℂ) = ((-n : ℤ) : ℂ) by push_cast; rfl, besselI_int_eq, besselI_int_eq]
  push_cast
  rw [Azurite.DLMF.besselJ_neg_int, zpow_neg, inv_inv, ← mul_assoc]
  congr 1
  rw [← mul_zpow, ← inv_zpow]
  congr 1
  rw [inv_I]; ring

/-- `K_n = lim_{ν → n} K_ν`. -/
theorem tendsto_besselK_int (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν => π / 2 * (besselI (-ν) z - besselI ν z) / sin (ν * π)) (𝓝[≠] (n : ℂ))
      (𝓝 (besselK n z)) := by
  have hI := differentiable_besselI_nu hz
  have hd : DifferentiableAt ℂ (fun μ => besselI (-μ) z - besselI μ z) n :=
    ((hI.comp differentiable_neg).sub hI) n
  have h1 := hd.hasDerivAt.tendsto_slope
  have hs : HasDerivAt (fun μ : ℂ => sin (μ * π)) (cos (n * π) * π) n := by
    simpa using ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).csin
  have h2 := hs.tendsto_slope
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hc : cos ((n : ℂ) * π) ≠ 0 := by
    intro h
    have := Complex.sin_sq_add_cos_sq ((n : ℂ) * π)
    rw [h, Complex.sin_int_mul_pi] at this; simp at this
  have h3 := (h1.div h2 (mul_ne_zero hc hπ)).const_mul (π / 2 : ℂ)
  have hv : π / 2 * (deriv (fun μ => besselI (-μ) z - besselI μ z) n / (cos (n * π) * π)) =
      besselK n z := by
    have : ∃ m : ℤ, (n : ℂ) = m := ⟨n, rfl⟩
    simp only [besselK, this, ↓reduceIte]
    field_simp
  rw [hv] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hne : ν - n ≠ 0 := sub_ne_zero.2 hν
  simp only [Pi.div_apply]
  rw [slope_def_field, slope_def_field, dlmf_10_27_1, sub_self, sub_zero, Complex.sin_int_mul_pi,
    sub_zero, div_div_div_cancel_right₀ hne, mul_div_assoc]

end Azurite.DLMF
