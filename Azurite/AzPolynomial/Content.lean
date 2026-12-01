/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Basic
public import Azurite.AzPolynomial.Parse
public import Azurite.AzNat.Gcd
public import Azurite.AzInt.Instances
public import Azurite.AzInt.ParsableElement
public import Azurite.AzNat.ParseBase

@[expose] public section

/-!
# Content of an integer polynomial

BPR §10.1: for `P ∈ ℤ[X]`, `cont(P)` is the content of `P`, the greatest
common divisor of its coefficients. (The abstract notion exists over any GCD
domain — Mathlib's `Polynomial.content` — and the correctness statement is
against it; computably, `AzNat` has a binary gcd, so the `AzInt` content is
computed magnitude-wise.)

`content p` is a single `O(n)` fold of `AzNat.gcd` over the coefficient
magnitudes; the result is the canonical nonnegative representative, as an
`AzNat` (matching Mathlib's normalized content over `ℤ`). The content of the
zero polynomial is `0`.

Correctness (`content_toPoly`) is in `Azurite.AzPolynomial.Equiv.Content`.
-/

namespace Azurite.AzPolynomial

/-- **Content** of an integer polynomial: the (nonnegative) gcd of the
coefficients, `cont(P)` of BPR §10.1. -/
def content (p : AzPolynomial AzInt) : AzNat :=
  p.coeffs.foldl (fun acc a => AzNat.gcd acc a.abs) 0

end Azurite.AzPolynomial
