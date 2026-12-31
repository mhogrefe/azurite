/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19Series

@[expose] public section

/-!
# DLMF §8.4: the second form of 8.4.15

It is 8.19.8 multiplied by `z^{−n}` (8.4.13).
-/

open Complex Finset
open scoped Nat

namespace Azurite.DLMF

/-- **DLMF 8.4.15**, second form: `Γ(−n, z) = ((−1)ⁿ/n!)(ψ(n + 1) − ln z) − z^{−n}∑_{k≠n}(−z)ᵏ/(k!(k − n))`, `|ph z| < π`
(`genExpTerm n z k = (−z)ᵏ/(k!(k − n))`, `0` for `k = n`). -/
theorem dlmf_8_4_15_psi (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) : Summable (genExpTerm n z) ∧
    incGammaUpper (-n) z = (-1) ^ n / n ! * (digamma (n + 1) - log z) - (z ^ n)⁻¹ * ∑' k, genExpTerm n z k := by
  have hz0 := slitPlane_ne_zero hz
  have h := dlmf_8_19_8 n hz
  refine ⟨h.summable, ?_⟩
  have h1 := dlmf_8_4_13 (n + 1) hz0
  rw [show (1 : ℂ) - ((n + 1 : ℕ) : ℂ) = -n by push_cast; ring, cpow_neg, cpow_natCast, Nat.cast_add, Nat.cast_one] at h1
  rw [h1, h.tsum_eq, neg_pow z n]
  have := pow_ne_zero n hz0
  field_simp; ring

end Azurite.DLMF
