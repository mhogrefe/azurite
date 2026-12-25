/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section10
public import Azurite.Texts.DLMF.Chapter10.Section29
public import Azurite.Texts.DLMF.Chapter10.Section31

@[expose] public section

/-!
# DLMF §10.33: Continued fractions for `I_ν(z)/I_{ν−1}(z)`

As §10.10: `I_{ν+k}(z)` is the minimal solution of the recurrence `I_{μ−1} = (2μ/z)I_μ + I_{μ+1}` (10.29.1), with
`I_{ν+n+1}(z)/I_{ν+n}(z) → 0` (`tendsto_besselI_ratio`), so both fractions follow from `cfConverges_of_minimal`. As in DLMF,
only `I_{ν−1}(z) ≠ 0` is assumed.
-/

open Complex Filter Topology

namespace Azurite.DLMF

/-- `I_{ν+n}(z) ≠ 0` for large `n`, and `I_{ν+n+1}(z)/I_{ν+n}(z) → 0` as `n → ∞` (`z ≠ 0`). -/
theorem tendsto_besselI_ratio (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∀ᶠ n : ℕ in atTop, besselI (ν + n) z ≠ 0) ∧
    Tendsto (fun n : ℕ => besselI (ν + n + 1) z / besselI (ν + n) z) atTop (𝓝 0) := by
  simp only [besselI_eq_pseries, pseries_besselIC]
  exact tendsto_scaled_ratio ν _ hz

/-- Partial numerators of 10.33.1: `aₙ = 1` (`n ≥ 1`). -/
def besselIKA (n : ℕ) : ℂ := if n = 0 then 0 else 1

/-- **DLMF 10.33.1**: `I_ν(z)/I_{ν−1}(z) = 1/(2νz⁻¹ + 1/(2(ν+1)z⁻¹ + 1/(2(ν+2)z⁻¹ + ⋯)))`, `z ≠ 0`, `I_{ν−1}(z) ≠ 0`. The
partial denominators `bₙ = 2(ν + n − 1)z⁻¹` are those of 10.10.1 (`besselKB`). -/
theorem dlmf_10_33_1 {ν z : ℂ} (hz : z ≠ 0) (hI : besselI (ν - 1) z ≠ 0) :
    CfConverges besselIKA (besselKB ν z) (besselI ν z / besselI (ν - 1) z) := by
  obtain ⟨h1, h2⟩ := tendsto_besselI_ratio (ν - 1) hz
  exact cfConverges_rec_one (g := fun μ => besselI μ z) (σ := 1) (by simp) hz
    (fun μ => by linear_combination besselI_rec μ hz) hI h1 h2 (by simp [besselIKA])
    (fun n => by simp [besselIKA]) (by simp [besselKB]) (besselKB_succ ν z)

/-- Partial numerators of 10.33.2: `a₁ = ½z/ν`, `aₙ = ¼z²/((ν + n − 2)(ν + n − 1))` (`n ≥ 2`). -/
noncomputable def besselISA (ν z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 / 2 * z / ν else 1 / 4 * z ^ 2 / ((ν + n - 2) * (ν + n - 1))

theorem besselISA_add_two (ν z : ℂ) (n : ℕ) :
    besselISA ν z (n + 2) = 1 * (1 / 4 * z ^ 2 / ((ν + n) * (ν + n + 1))) := by
  rw [besselISA, ite_eq_right (by omega), ite_eq_right (by omega), one_mul]; push_cast
  rw [show ν + ((n : ℂ) + 2) - 2 = ν + n by ring, show ν + ((n : ℂ) + 2) - 1 = ν + n + 1 by ring]

/-- **DLMF 10.33.2**: `I_ν(z)/I_{ν−1}(z) = (½z/ν)/(1 + (¼z²/(ν(ν+1)))/(1 + (¼z²/((ν+1)(ν+2)))/(1 + ⋯)))`,
`ν ≠ 0, −1, −2, …`, `I_{ν−1}(z) ≠ 0`. -/
theorem dlmf_10_33_2 {ν z : ℂ} (hν : ∀ m : ℕ, ν ≠ -m) (hI : besselI (ν - 1) z ≠ 0) :
    CfConverges (besselISA ν z) besselSB (besselI ν z / besselI (ν - 1) z) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : ν ≠ 0 := by simpa using hν 0
    rw [besselI_eq_pseries ν, mul_zero, zero_cpow h0, zero_mul, zero_div]
    refine cfConverges_zero (by simp [besselSB]) fun n => ?_
    rcases n with _ | n
    · simp [besselISA]
    · rw [besselISA_add_two]; simp
  obtain ⟨h1, h2⟩ := tendsto_besselI_ratio (ν - 1) hz
  exact cfConverges_rec_two (g := fun μ => besselI μ z) (σ := 1) (by simp) hz
    (fun μ => by linear_combination besselI_rec μ hz) hI h1 h2 hν (by simp [besselISA])
    (besselISA_add_two ν z) (by simp [besselSB]) (fun n => by simp [besselSB])

end Azurite.DLMF
