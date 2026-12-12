/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

/-!
# Ramanujan's tau function

`Δ(z) = q ∏ (1 - q ^ n) ^ 24` (Mathlib's `ModularForm.discriminant`, `q = e ^ (2πiz)`) has
q-expansion `∑ τ(n) q ^ n`; `τ` is **Ramanujan's tau function**.

Here `τ` is defined on `ℤ` by an explicit formula in the divisor sums `σ₃`, `σ₅`, and
`ramanujanTau_eq_coeff` proves that it is the q-expansion of `Δ`.  The formula comes from
`1728 Δ = E₄ ^ 3 - E₆ ^ 2` (`discriminant_eq_eisenstein`, proved here from Mathlib's
`dim S₁₂ = 1`), with `E₄ = 1 + 240 ∑ σ₃(n) q ^ n` and `E₆ = 1 - 504 ∑ σ₅(n) q ^ n`.
Writing `S₃ = ∑ σ₃(n) q ^ n`, `S₅ = ∑ σ₅(n) q ^ n`, it reads

  `∑ τ(n) q ^ n = (5 S₃ + 7 S₅) / 12 + 100 S₃ ^ 2 + 8000 S₃ ^ 3 - 147 S₅ ^ 2`,

where `12 ∣ 5 σ₃(n) + 7 σ₅(n)` because `12 ∣ d ^ 3 (5 + 7 d ^ 2)` for every `d`.

* `sigmaSeries k`: `∑ σ_k(n) q ^ n` over `ℤ` (`σ_k(0) = 0`).
* `tauSeries`, `ramanujanTau n`: the series above and its coefficients.
* `twelve_dvd_sigma`: `12 ∣ 5 σ₃(n) + 7 σ₅(n)`.
* `tauSeries_mul`: `1728 tauSeries = (1 + 240 S₃) ^ 3 - (1 - 504 S₅) ^ 2`.
* **`ramanujanTau_eq_coeff`**: `(τ(n) : ℂ)` is the `n`-th q-expansion coefficient of `Δ`.
-/

namespace Azurite.RamanujanTau

open PowerSeries ArithmeticFunction ModularForm EisensteinSeries
open scoped MatrixGroups ArithmeticFunction.sigma

/-- `∑ σ_k(n) q ^ n` as a power series over `ℤ` (the constant term is `σ_k(0) = 0`). -/
noncomputable def sigmaSeries (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (σ k n : ℤ)

/-- `∑ τ(n) q ^ n = (5 S₃ + 7 S₅) / 12 + 100 S₃ ^ 2 + 8000 S₃ ^ 3 - 147 S₅ ^ 2`, the first
term taken coefficientwise (it is exact: `twelve_dvd_sigma`). -/
noncomputable def tauSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (5 * (σ 3 n : ℤ) + 7 * σ 5 n) / 12) + 100 * sigmaSeries 3 ^ 2 +
    8000 * sigmaSeries 3 ^ 3 - 147 * sigmaSeries 5 ^ 2

/-- **Ramanujan's tau function**: the `n`-th coefficient of `tauSeries`, which is the `n`-th
q-expansion coefficient of `Δ` (`ramanujanTau_eq_coeff`). -/
noncomputable def ramanujanTau (n : ℕ) : ℤ := coeff n tauSeries

/-- `τ(n)` coefficientwise:
`(5 σ₃(n) + 7 σ₅(n)) / 12 + 100 (S₃ ^ 2)ₙ + 8000 (S₃ ^ 3)ₙ - 147 (S₅ ^ 2)ₙ`. -/
theorem ramanujanTau_eq_sigma (n : ℕ) :
    ramanujanTau n = (5 * (σ 3 n : ℤ) + 7 * σ 5 n) / 12 + 100 * coeff n (sigmaSeries 3 ^ 2) +
      8000 * coeff n (sigmaSeries 3 ^ 3) - 147 * coeff n (sigmaSeries 5 ^ 2) := by
  have hc : ∀ (c : ℤ) (f : PowerSeries ℤ), coeff n (C c * f) = c * coeff n f :=
    fun c f => coeff_C_mul n f c
  rw [ramanujanTau, tauSeries, show (100 : PowerSeries ℤ) = C 100 by simp,
    show (8000 : PowerSeries ℤ) = C 8000 by simp, show (147 : PowerSeries ℤ) = C 147 by simp,
    map_sub, map_add, map_add, hc, hc, hc, coeff_mk]

/-- `12 ∣ d ^ 3 (5 + 7 d ^ 2)` for every `d`. -/
theorem twelve_dvd_term (d : ℕ) : (12 : ℤ) ∣ 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
  have h : (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) % 12 = 0 := by
    have hd := Int.emod_emod_of_dvd (d : ℤ) (by norm_num : (12 : ℤ) ∣ 12)
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod 7, pow_succ, pow_succ (d : ℤ) 4]
    simp only [pow_succ, pow_zero, one_mul, Int.mul_emod _ (d : ℤ)]
    have h0 : 0 ≤ (d : ℤ) % 12 := Int.emod_nonneg _ (by norm_num)
    have h1 : (d : ℤ) % 12 < 12 := Int.emod_lt_of_pos _ (by norm_num)
    generalize (d : ℤ) % 12 = r at h0 h1
    interval_cases r <;> norm_num
  exact Int.dvd_of_emod_eq_zero h

/-- `12 ∣ 5 σ₃(n) + 7 σ₅(n)`. -/
theorem twelve_dvd_sigma (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * σ 5 n := by
  simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => twelve_dvd_term d

/-- `1728 ∑ τ(n) q ^ n = (1 + 240 S₃) ^ 3 - (1 - 504 S₅) ^ 2`. -/
theorem tauSeries_mul :
    1728 * tauSeries = (1 + 240 * sigmaSeries 3) ^ 3 - (1 - 504 * sigmaSeries 5) ^ 2 := by
  have h12 : 12 * PowerSeries.mk (fun n => (5 * (σ 3 n : ℤ) + 7 * σ 5 n) / 12) =
      5 * sigmaSeries 3 + 7 * sigmaSeries 5 := by
    ext n
    have hc : ∀ (c : ℤ) (f : PowerSeries ℤ), coeff n (C c * f) = c * coeff n f :=
      fun c f => coeff_C_mul n f c
    rw [show (12 : PowerSeries ℤ) = C 12 by simp, show (5 : PowerSeries ℤ) = C 5 by simp,
      show (7 : PowerSeries ℤ) = C 7 by simp, hc, map_add, hc, hc, coeff_mk, sigmaSeries,
      coeff_mk]
    simpa only [sigmaSeries, coeff_mk] using Int.mul_ediv_cancel' (twelve_dvd_sigma n)
  unfold tauSeries
  linear_combination 144 * h12

/-- `τ(1) = 1`. -/
theorem ramanujanTau_one : ramanujanTau 1 = 1 := by
  simp [ramanujanTau, tauSeries, sigmaSeries, pow_succ, coeff_mul,
    Finset.Nat.antidiagonal_succ]

/-- `τ(0) = 0`. -/
theorem ramanujanTau_zero : ramanujanTau 0 = 0 := by
  simp [ramanujanTau, tauSeries, sigmaSeries]

/-! ### The q-expansion of `Δ` -/

section Analytic

open UpperHalfPlane

/-- The q-expansion of `E₄` is `1 + 240 S₃`. -/
theorem qExpansion_E₄ :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * sigmaSeries 3) := by
  ext m
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩ m, show bernoulli 4 = -1 / 30 by decide +kernel,
    show (240 : PowerSeries ℤ) = C 240 by simp, coeff_map, map_add, coeff_C_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sigmaSeries]
  · simp [sigmaSeries, hm.ne', coeff_one]
    norm_num

/-- The q-expansion of `E₆` is `1 - 504 S₅`. -/
theorem qExpansion_E₆ :
    qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * sigmaSeries 5) := by
  ext m
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩ m, show bernoulli 6 = 1 / 42 by decide +kernel,
    show (504 : PowerSeries ℤ) = C 504 by simp, coeff_map, map_sub, coeff_C_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sigmaSeries]
  · simp [sigmaSeries, hm.ne', coeff_one]
    norm_num

/-- `E₄ ^ 3 - E₆ ^ 2` as a modular form of weight 12. -/
noncomputable def eisensteinDiff : ModularForm 𝒮ℒ 12 :=
  (E₄.pow 3).mcast (by norm_num) - (E₆.pow 2).mcast (by norm_num)

/-- The `n`th coefficient of `1728 tauSeries` is `1728 τ(n)`. -/
theorem coeff_1728_mul (n : ℕ) : coeff n (1728 * tauSeries) = 1728 * ramanujanTau n := by
  rw [show (1728 : PowerSeries ℤ) = C 1728 by simp, coeff_C_mul, ramanujanTau]

/-- The q-expansion of `E₄ ^ 3 - E₆ ^ 2` is `1728 ∑ τ(n) q ^ n`. -/
theorem qExpansion_eisensteinDiff :
    qExpansion 1 eisensteinDiff = PowerSeries.map (Int.castRingHom ℂ) (1728 * tauSeries) := by
  rw [tauSeries_mul, map_sub, map_pow, map_pow, ← qExpansion_E₄, ← qExpansion_E₆,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ← ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  rfl

/-- **`1728 Δ = E₄ ^ 3 - E₆ ^ 2`**, on q-expansions. -/
theorem discriminant_eq_eisenstein :
    (1728 : ℂ) • qExpansion 1 ModularForm.discriminant = qExpansion 1 eisensteinDiff := by
  have h0 : (qExpansion 1 eisensteinDiff).coeff 0 = 0 := by
    rw [qExpansion_eisensteinDiff, coeff_map, coeff_1728_mul]
    simp [ramanujanTau, tauSeries, sigmaSeries]
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (toCuspForm eisensteinDiff h0)
  have hf : ⇑eisensteinDiff = ⇑(c • CuspForm.discriminant) := by
    funext z
    rw [hc, toCuspForm_apply]
  have hq : qExpansion 1 eisensteinDiff = c • qExpansion 1 ModularForm.discriminant := by
    rw [hf, FunLike.coe_smul, ← CuspForm.coe_discriminant]
    exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c _
  have hc1 : c = 1728 := by
    have h1 := congrArg (coeff 1) hq
    rw [qExpansion_eisensteinDiff, coeff_map, coeff_1728_mul, ramanujanTau_one, coeff_smul,
      discriminant_qExpansion_coeff_one] at h1
    simpa using h1.symm
  rw [hq, hc1]

/-- **`τ(n)` is the `n`-th q-expansion coefficient of `Δ`.** -/
theorem ramanujanTau_eq_coeff (n : ℕ) :
    (ramanujanTau n : ℂ) = (qExpansion 1 ModularForm.discriminant).coeff n := by
  have h := congrArg (coeff n) discriminant_eq_eisenstein
  rw [qExpansion_eisensteinDiff, coeff_map, coeff_smul, coeff_1728_mul] at h
  have h' : (1728 : ℂ) * (qExpansion 1 ModularForm.discriminant).coeff n =
      1728 * (ramanujanTau n : ℂ) := by
    simpa using h
  exact (mul_left_cancel₀ (by norm_num) h').symm

end Analytic

end Azurite.RamanujanTau
