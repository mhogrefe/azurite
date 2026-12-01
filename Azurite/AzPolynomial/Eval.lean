/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Basic
public import Azurite.AzPolynomial.Parse

@[expose] public section

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R]

/-- Evaluates `p` at a value `x` in the semiring `R` using Horner's method. -/
def eval (p : AzPolynomial R) (x : R) : R :=
  p.coeffs.foldr (init := 0) (fun a acc => a + acc * x)

/-- **BPR Algorithm 8.8 (Special Evaluation).**
    Computes `c ^ p * P(b / c)` entirely in the integers, where
    `p = natDegree P`. The result avoids rational arithmetic by
    tracking a running power `d = c ^ i` alongside the Horner
    accumulator.

    For `P = a_p X^p + ⋯ + a_0`, the recurrence is:
    - Initialize `(result, d) := (a_p, 1)`
    - For `i` from `1` to `p`:
      - `d := c * d`
      - `result := b * result + d * a_{p−i}`
    - Output `result = c^p * P(b/c)`.

    Uses `p` multiplications by `b`, `p` multiplications by `c`,
    and `p` additions. -/
def evalSpecial (p : AzPolynomial R) (b c : R) : R :=
  (p.coeffs.foldr (init := ((0 : R), (1 : R)))
    (fun a ⟨acc, d⟩ => (a * d + acc * b, d * c))).1

end Azurite.AzPolynomial
