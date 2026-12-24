/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section2

@[expose] public section

/-!
# DLMF §10.25: the modified Bessel function `I_ν` (definition 10.25.2)

`I_ν(z) = (½z)^ν ∑_k (¼z²)^k/(k! Γ(ν + k + 1))`, defined here from DLMF's series 10.25.2 (needed
in §10.22 before §10.25 is formalized). Its coefficients are `(−1)^k c_k(ν)`.
-/

open Complex
open scoped Nat

namespace Azurite.DLMF

/-- **DLMF 10.25.2** (definition): `I_ν(z) = (½z)^ν ∑_k (¼z²)^k/(k! Γ(ν + k + 1))`. -/
noncomputable def besselI (ν z : ℂ) : ℂ :=
  (1 / 2 * z) ^ ν * ∑' k : ℕ, (1 / 4 * z ^ 2) ^ k / (k ! * Gamma (ν + k + 1))

/-- The coefficients of `I_ν`: `(−1)^k c_k(ν) = 1/(k! Γ(ν + k + 1))`. -/
noncomputable def besselIC (ν : ℂ) (k : ℕ) : ℂ := (-1) ^ k * besselC ν k

theorem besselIC_eq (ν : ℂ) (k : ℕ) : besselIC ν k = 1 / (k ! * Gamma (ν + k + 1)) := by
  unfold besselIC besselC
  rw [mul_div_assoc', ← pow_add, ← two_mul, pow_mul]; norm_num

theorem besselIC_entire (ν : ℂ) : IsEntireCoeff (besselIC ν) := fun R hR =>
  (besselC_entire ν R hR).congr fun k => by simp [besselIC]

theorem besselI_eq_pseries (ν z : ℂ) :
    besselI ν z = (1 / 2 * z) ^ ν * pseries (besselIC ν) (1 / 4 * z ^ 2) := by
  unfold besselI pseries
  congr 1
  exact tsum_congr fun k => by rw [besselIC_eq]; ring

end Azurite.DLMF
