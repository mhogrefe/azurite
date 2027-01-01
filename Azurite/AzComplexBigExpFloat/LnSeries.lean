/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ExpSeries

@[expose] public section

/-!
# The series of `ln |1 + ζ|` at a tiny complex argument

For `ζ = x + iy` with `|ζ| ≤ 2^g`, `g ≤ −1`, and a float `t`, `lnSeriesEnclC x y g t w` encloses
`ln |1 + ζ| − t`, with an error of about `2^(−w)` relative to this difference even when the terms cancel
(for `x = y` those of degree `2` do), whatever the exponents of `x` and `y`:

  `ln |1 + ζ| = Re ln(1 + ζ) = Σ_{n ≥ 1} (−1)^(n+1) Re(ζⁿ)/n`.

As for the exponential (`ExpSeries.lean`), `N!` times the sum of the degrees up to `N` is a polynomial in
`x` and `y` with integer coefficients, whose terms are exact floats: `(n − 1)!` times those of the
exponential series, with alternating signs.  With `−t·N!` they are rounded once down and once up, divided
by `N!`, and widened by the bound `2^(g(N+1))` of the tail.
-/

namespace Azurite.AzBigExpFloat

/-- The terms `(−1)^(n+1) N!/n · C(n, j) · Re(iʲ) · x^(n−j) yʲ` for `n = 1, …, N` and `j ≤ n`. -/
def lnSeriesTermsC (N : Nat) (x y : AzBigExpFloat) : List AzBigExpFloat :=
  (List.range N).flatMap fun i =>
    let c := ofAzNat (AzNat.factorial i)
    let c := if i % 2 = 0 then c else -c
    (List.range (i + 2)).map fun j => exactMul c (expSeriesTerm false N x y (i + 1) j)

/-- The number of degrees for the working precision `w`: as for the exponential, but at least `9`.  With
`|1 + ζ|² = 1 + u`, `u = 2x + x² + y²`, the value is `u/2 − u²/4 + …`; for `2x + y² = 0` this is
`y⁴/8 − y⁸/64 + …`, and only the terms up to degree `8` separate it from `t = y⁴/8`. -/
def lnSeriesCountC (g : AzInt) (w : Nat) : Nat := expSeriesCount g w + 4

/-- The enclosure of `ln |1 + ζ| − t`, `ζ = x + iy`, `|ζ| ≤ 2^g`, `g ≤ −1`, at working precision `w`. -/
def lnSeriesEnclC (x y : AzBigExpFloat) (g : AzInt) (t : AzBigExpFloat) (w : Nat) :
    AzBigExpFloat × AzBigExpFloat :=
  let N := lnSeriesCountC g w
  let F := ofAzNat (AzNat.factorial N)
  let L := -exactMul F t :: lnSeriesTermsC N x y
  let T := powerOf2 (g * (AzNat.ofNat (N + 1)).toAzInt)
  ((subPrecRound (divPrecRound (sumPrecRound L w .Floor).1 F w .Floor).1 T w .Floor).1,
    (addPrecRound (divPrecRound (sumPrecRound L w .Ceiling).1 F w .Ceiling).1 T w .Ceiling).1)

end Azurite.AzBigExpFloat
