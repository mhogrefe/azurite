/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Sigma

@[expose] public section

/-!
# DLMF 10.21.14: forward differences of `ρ_ν(t)`

`Δρ_ν(t) = ρ_ν(t + 1) − ρ_ν(t)`, `Δ²ρ_ν(t) = Δρ_ν(t + 1) − Δρ_ν(t)`, … (`besselRhoDiff ν k`).
DLMF only records the definitions here (the sign properties are cited to the literature); the same
operator applies to `σ_ν` (`fwdDiffStep`).
-/

namespace Azurite.DLMF

/-- The `k`-th forward difference `Δᵏf(t)` with step `1`. -/
def fwdDiffStep (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k + 1 => fun t => fwdDiffStep f k (t + 1) - fwdDiffStep f k t

/-- `Δᵏρ_ν`. -/
noncomputable def besselRhoDiff (ν : ℝ) (k : ℕ) : ℝ → ℝ := fwdDiffStep (besselRho ν) k

/-- **DLMF 10.21.14**: `Δρ_ν(t) = ρ_ν(t + 1) − ρ_ν(t)`, `Δ²ρ_ν(t) = Δρ_ν(t + 1) − Δρ_ν(t)`, and in
general `Δ^{k+1}ρ_ν(t) = Δᵏρ_ν(t + 1) − Δᵏρ_ν(t)`. -/
theorem dlmf_10_21_14 (ν t : ℝ) (k : ℕ) :
    besselRhoDiff ν 1 t = besselRho ν (t + 1) - besselRho ν t ∧
      besselRhoDiff ν 2 t = besselRhoDiff ν 1 (t + 1) - besselRhoDiff ν 1 t ∧
      besselRhoDiff ν (k + 1) t = besselRhoDiff ν k (t + 1) - besselRhoDiff ν k t :=
  ⟨rfl, rfl, rfl⟩

/-- `Δ¹ρ_ν(m) = j_{ν,m+1} − j_{ν,m} > 0` (`ν ≥ 0`, `m ≥ 1`): consecutive zeros are increasing. -/
theorem besselRhoDiff_one_pos {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) : 0 < besselRhoDiff ν 1 t := by
  have := strictMonoOn_besselRho hν (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (by linarith)) (by linarith :
    t < t + 1)
  show 0 < besselRho ν (t + 1) - besselRho ν t
  linarith

end Azurite.DLMF
