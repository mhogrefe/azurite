/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Basic
public import Azurite.AzPolynomial.Monomial
public import Azurite.AzPolynomial.Parse

@[expose] public section

/-!
# Truncation of `AzPolynomial`

`truncate i p` returns the polynomial obtained from `p` by dropping
all coefficients of degree `> i`. Concretely, it keeps only the first
`i + 1` entries of `p.coeffs` and renormalizes — the new final entry
may be zero, so renormalization is needed to restore the trailing-nonzero
invariant.

This implements BPR's Notation 1.16: for `Q = b_q X^q + ⋯ + b_0 ∈ R[X]`,

  Tru_i(Q) = b_i X^i + ⋯ + b_0.

The definition extends to all `i : ℕ`; when `i ≥ natDegree p` the result
is simply `p`.
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R] [DecidableEq R]

/-- BPR's **truncation** `Tru_i(p)` (Notation 1.16): for
`p = b_q X^q + ⋯ + b_0`, the polynomial obtained by dropping every
term of degree `> i`, i.e. `Tru_i(p) = b_i X^i + ⋯ + b_0`.

Implemented by taking the first `i + 1` entries of `p.coeffs` and
renormalizing. When `i ≥ natDegree p` the result equals `p`. -/
def truncate (i : ℕ) (p : AzPolynomial R) : AzPolynomial R :=
  normalize (p.coeffs.extract 0 (i + 1))

@[simp] lemma truncate_zero_poly (i : ℕ) :
    truncate i (0 : AzPolynomial R) = 0 := by
  apply AzPolynomial.ext
  unfold truncate normalize
  simp

/-- The `natDegree` of a truncation is at most `i`. -/
theorem natDegree_truncate_le (i : ℕ) (p : AzPolynomial R) :
    (truncate i p).natDegree ≤ i := by
  unfold truncate natDegree
  set a := p.coeffs.extract 0 (i + 1)
  -- normalize drops trailing zeros via popWhile, which is a suffix of the
  -- reverse → prefix of the original, so size can only shrink.
  have h_norm : (normalize a).coeffs.size ≤ a.size := by
    change (a.popWhile (· = 0)).size ≤ a.size
    rw [← Array.length_toList, ← Array.length_toList,
        toList_popWhile_eq_dropTrailingZeros]
    exact (dropTrailingZeros_prefix _).length_le
  have h_ext : a.size ≤ i + 1 := by
    simp [a, Array.size_extract]
  omega

/-! ### Tests -/

end Azurite.AzPolynomial
