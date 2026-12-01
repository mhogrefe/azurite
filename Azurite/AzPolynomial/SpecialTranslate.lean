/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright (c) 2025 Azurite contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Azurite.AzPolynomial.FastMul
public import Azurite.AzPolynomial.Mul
public import Azurite.AzPolynomial.Monomial
public import Azurite.AzPolynomial.Add
public import Azurite.AzPolynomial.Parse

@[expose] public section

/-! # BPR Algorithm 8.10 — Special Translation

Given `P(X) = aₚXᵖ + ⋯ + a₀ ∈ R[X]` over a commutative ring `R` and `b, c ∈ R`,
compute the polynomial `cᵖ P(X − b/c)` **without leaving the ring `R[X]`** — the
motivating case being `R = ℤ` with `b/c ∈ ℚ`, where the result has the roots of
`P` shifted by the rational `b/c` while the coefficients stay integral.

The algorithm performs a Horner‑style accumulation with the linear polynomial
`cX − b`, keeping a running power‑of‑`c` factor `d`:

```
Initialise: result ← 0, d ← 1.
For each coefficient a (from leading to constant, i.e. `foldr` order):
  result ← C(a·d) + result · (cX − b)
  d      ← d · c
Output result.
```

## Main definitions

* `AzPolynomial.cXSubB b c` — the polynomial `cX − b`, built directly from `#[-b, c]`.
* `AzPolynomial.specialTranslate p b c` — computes `cᵖ P(X − b/c)`.

## References

* Basu, Pollack, Roy – *Algorithms in Real Algebraic Geometry*, Algorithm 8.10.
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [CommRing R] [DecidableEq R]
  [Azurite.AzPolynomial.AzPolynomialMulConfig R]

/-- The polynomial `c·X − b`, constructed from the coefficient array `#[-b, c]`. -/
def cXSubB (b c : R) : AzPolynomial R :=
  if h : c = 0 then
    if h2 : b = 0 then 0
    else ⟨#[-b], by simp [h2]⟩
  else ⟨#[-b, c], by simp [h]⟩

/-- **BPR Algorithm 8.10 (Special Translation).**

Given `P ∈ R[X]` and `b, c ∈ R`, produces the polynomial
`c^{deg P} · P(X − b/c)` using Horner's method with the
linear polynomial `cX − b`, keeping all intermediate results
in `R[X]` (no division needed).

When `c` is invertible (e.g. in `ℚ` or `ℝ`), evaluating the result at
`z` gives `c^p · P(z − b/c)`. -/
def specialTranslate (p : AzPolynomial R) (b c : R) : AzPolynomial R :=
  let cxb := cXSubB b c
  (p.coeffs.foldr (init := ((0 : AzPolynomial R), (1 : R)))
    (fun a ⟨acc, d⟩ => (AzPolynomial.C (a * d) + acc * cxb, d * c))).1

end Azurite.AzPolynomial
