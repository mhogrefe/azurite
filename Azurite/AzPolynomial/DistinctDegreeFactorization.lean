/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Distinct-degree factorization (Gathen–Gerhard, "Modern Computer Algebra",
  Algorithm 14.3), computable.

  Given a squarefree monic `f ∈ F_q[x]`: starting from `h₀ = x` and
  `f₀ = f`, repeatedly compute `hᵢ = hᵢ₋₁^q rem fᵢ₋₁`,
  `gᵢ = gcd(hᵢ − x, fᵢ₋₁)`, and `fᵢ = fᵢ₋₁ / gᵢ`, until `fᵢ = 1`; return the
  distinct-degree decomposition `(g₁, …, g_s)` of `f` (`gᵢ` the product of
  the monic irreducible factors of `f` of degree `i`).

  Performance choices:

  * the `q`-th powers run in the quotient ring `AzPolyMod fᵢ`
    (`powModByMonic`): limb-level sliding-window exponentiation reducing
    at every multiplication — the exponent `q` (a prime power, in
    application huge) is read at the limb level, never through a unary `ℕ`;
  * **`hᵢ` is powered modulo `fᵢ₋₁`, not modulo `f`** (the book's remark
    after Theorem 14.4): `hᵢ` is only ever consumed by
    `gcd(hᵢ − x, fᵢ₋₁)`, so its class mod `fᵢ₋₁` is all that matters, and
    as factors are peeled off the modulus — hence the cost of every
    multiplication inside the powering — shrinks with `fᵢ`.  The carried
    `h` is congruent to `x^(qⁱ)` modulo the CURRENT `fᵢ` (not modulo `f`),
    which is exactly what the correctness invariant tracks;
  * the gcd is the signed-subresultant monic gcd `gcdMonic`, and the exact
    division `fᵢ₋₁ / gᵢ` is the field-free `divByMonic` (`gᵢ` is monic);
  * **early abort** (also the book's): as soon as `deg fᵢ < 2(i + 1)` the
    loop stops — all irreducible factors of `fᵢ` have degree at least
    `i + 1`, so `fᵢ` is itself irreducible, and the remaining output is
    `(1, …, 1, fᵢ)` with `fᵢ` in position `deg fᵢ`.  This caps the
    iteration count at `max(m₁/2, m₂) ≤ (deg f)/2`, where `m₁ ≥ m₂` are
    the two largest factor degrees — in particular the most expensive
    modular powers are skipped for the largest factor.

  The loop is fueled by `deg f` (factor degrees are at most `deg f`, so the
  fuel is never exhausted).  Correctness — the output represents
  `Azurite.GG.distinctDegreeDecomposition` of the represented polynomial —
  is `Azurite.GG.map_toPoly_distinctDegreeFactorization`, proved in
  `Azurite/Texts/GathenGerhard/Chapter14/Algorithm_14_3.lean` by transporting GG
  Theorem 14.4 along `toPoly`.
-/
module

public import Azurite.AzPolynomial.GcdEuclidCsimp
public import Azurite.AzPolyMod.Basic
public import Azurite.AzPolynomial.Gcd
public import Azurite.AzZMod.Field

@[expose] public section

namespace Azurite.AzPolynomial

/-- **Modular exponentiation of polynomials**: `(a rem f)^q rem f`,
computed in the quotient ring `AzPolyMod f` — limb-level sliding-window
exponentiation with reduction mod `f` at every multiplication (`ofPoly`
reduces the base on entry).  Meaningful for monic `f` (the reduction
primitive's contract). -/
def powModByMonic {R : Type _} [CommRing R] [DecidableEq R]
    [Azurite.AzPolynomial.AzPolynomialMulConfig R]
    (a : AzPolynomial R) (q : AzNat) (f : AzPolynomial R) : AzPolynomial R :=
  ((AzPolyMod.ofPoly (f := f) a) ^ q).val

variable {K : Type _} [Field K] [DecidableEq K]
  [Azurite.AzPolynomial.AzPolynomialMulConfig K]

/-- The loop of Algorithm 14.3: given `h = hᵢ` (congruent to `x^(qⁱ)` mod
`fᵢ`) and `fi = fᵢ`, run steps `i+1, i+2, …` until `fᵢ = 1` or the early
abort fires (or the fuel runs out), returning `(gᵢ₊₁, gᵢ₊₂, …)`.  The
`q`-th power runs mod the CURRENT `fᵢ`, which shrinks as factors are
removed. -/
def distinctDegreeFactorizationLoop (q : AzNat) :
    (fuel i : ℕ) → AzPolynomial K → AzPolynomial K → List (AzPolynomial K)
  | 0, _, _, _ => []
  | fuel + 1, i, h, fi =>
    if fi = 1 then []
    else if fi.natDegree < 2 * (i + 1) then
      List.replicate (fi.natDegree - i - 1) 1 ++ [fi]
    else
      let h' := powModByMonic h q fi
      let g := gcdMonic (h' - X) fi
      g :: distinctDegreeFactorizationLoop q fuel (i + 1) h' (divByMonic fi g)

/-- **Distinct-degree factorization** (GG Algorithm 14.3, with early
abort and per-iteration moduli).  For a squarefree monic `f` over a finite
field with `q` elements, returns the distinct-degree decomposition
`(g₁, …, g_s)` of `f`. -/
def distinctDegreeFactorization (q : AzNat) (f : AzPolynomial K) :
    List (AzPolynomial K) :=
  distinctDegreeFactorizationLoop q f.natDegree 0 X f

end Azurite.AzPolynomial

-- ── Tests ────────────────────────────────────────────────────────────────────

/-! ### The book's `F_3` example, and the early-abort paths

`f = x(x+1)(x²+1)(x²+x+2) = (x²+x)·(x⁴+x³+x+2)` reproduces the book's
decomposition (no abort: the degree-4 tail at `i = 1` fails
`4 < 2·2`).  `f = x·(x³+2x+1)` (the cubic irreducible, no zeros in `F_3`)
aborts at `i = 1` (`3 < 4`), emitting the gap `g₂ = 1` and the cubic in
position 3.  An irreducible quadratic aborts at `i = 1` (`2 < 4`) with a
leading gap.  `f = 1` is the empty decomposition. -/
