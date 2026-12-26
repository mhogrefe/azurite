/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzNat.Combinatorics.Binomial
public import Azurite.AzNat.Combinatorics.RisingFallingFactorial

@[expose] public section

/-!
# The exponential series at a tiny complex argument

For `z = a + ib` with `|z| ≤ 2^g`, `g ≤ −1`, and a float `t`, `expSeriesEncl im start a b g t w`
encloses `R − t`, where `R` is

  `Σ_{n ≥ start} P(zⁿ)/n!`,  `P` = the real part (`im = false`) or the imaginary part (`im = true`),

that is `P(e^z)` without the terms of degree below `start`, with an error of about `2^(−w)` **relative
to `R − t`** even when the terms cancel almost completely, whatever the exponents of `a` and `b`.
For the rounding of `R` itself `t` is an approximation of `R` with few bits: if one short term dominates
the series, as in `−b²/2 + b⁴/24 − …`, then `R` is so close to a rounding boundary `t` that an enclosure
of `R` with a small relative error could not tell them apart in practice.
Near the curve `a = b²/2` the real part of `e^z − 1` is about `−b⁴/12`, so computing `e^a` and `cos b`
first would lose `4|g|` bits, which cannot be afforded for `b = 2^(−10^9)`.

* With `N` the last degree, `N! Σ_{n ≤ N} P(zⁿ)/n!` is a polynomial in `a` and `b` with integer
  coefficients: `N!/n! · C(n, j) · P(iʲ) · a^(n−j) bʲ` (`expSeriesTerm`).  Each term is an exact float.
* `−t·N!` is one more exact term.
* The sum of the list of terms is rounded once down and once up (`sumPrecRound`, whose cost does not
  depend on the gaps between the exponents), divided by `N!`, and widened by a bound of the tail
  (`expSeriesTail`): `2^(g(N+1))` for the real part, and `|b| · 2^(gN)` for the imaginary part, all of
  whose terms have a factor `b`, so that it stays small relative to the sum when `b` is much smaller
  than `a`.  `N` is chosen so that the tail is at most `2^(−w)` (`expSeriesCount`).
-/

namespace Azurite.AzBigExpFloat

/-- `P(iʲ)`: the real part of `iʲ`, or its imaginary part when `im`. -/
def iPowPart (im : Bool) (j : Nat) : Int :=
  match im, j % 4 with
  | false, 0 => 1
  | false, 2 => -1
  | true, 1 => 1
  | true, 3 => -1
  | _, _ => 0

/-- `xⁿ`, exactly. -/
def exactPowNat (x : AzBigExpFloat) : Nat → AzBigExpFloat
  | 0 => AzBigExpFloat.one
  | n + 1 => exactMul (exactPowNat x n) x

/-- The term `N!/n! · C(n, j) · P(iʲ) · a^(n−j) bʲ`, exactly. -/
def expSeriesTerm (im : Bool) (N : Nat) (a b : AzBigExpFloat) (n j : Nat) : AzBigExpFloat :=
  if iPowPart im j = 0 then .zero
  else
    let c := ofAzNat (AzNat.factorialQuotient N n * AzNat.binomial (AzNat.ofNat n) j)
    let t := exactMul c (exactMul (exactPowNat a (n - j)) (exactPowNat b j))
    if iPowPart im j < 0 then -t else t

/-- The terms of the degrees `start, …, start + M − 1`, scaled by `(start + M − 1)!`. -/
def expSeriesTerms (im : Bool) (start M : Nat) (a b : AzBigExpFloat) : List AzBigExpFloat :=
  (List.range M).flatMap fun i =>
    (List.range (start + i + 1)).map (expSeriesTerm im (start + M - 1) a b (start + i))

/-- `min |g| 2^62` as a machine-size natural. -/
def negExpNat (g : AzInt) : Nat := (min g.abs (AzNat.ofNat 4611686018427387904)).toNat

/-- The number of degrees for the working precision `w`: the tail `2^(g · (start + M))` is at most
`2^(−w)`, and at most `2^(5g)`, below a sum in which the terms of degree up to `3` cancel. -/
def expSeriesCount (g : AzInt) (w : Nat) : Nat := w / negExpNat g + 5

/-- The exponent of a bound of the terms from degree `K` on. -/
def expSeriesTail (im : Bool) (b : AzBigExpFloat) (g : AzInt) (K : Nat) : AzInt :=
  if im then expOf b + g * (AzNat.ofNat (K - 1)).toAzInt else g * (AzNat.ofNat K).toAzInt

/-- The enclosure of `Σ_{n ≥ start} P(zⁿ)/n! − t`, `z = a + ib`, `|z| ≤ 2^g`, `g ≤ −1`, at working
precision `w`. -/
def expSeriesEncl (im : Bool) (start : Nat) (a b : AzBigExpFloat) (g : AzInt) (t : AzBigExpFloat)
    (w : Nat) : AzBigExpFloat × AzBigExpFloat :=
  let M := expSeriesCount g w
  let F := ofAzNat (AzNat.factorial (start + M - 1))
  let L := -exactMul F t :: expSeriesTerms im start M a b
  let T := powerOf2 (expSeriesTail im b g (start + M))
  ((subPrecRound (divPrecRound (sumPrecRound L w .Floor).1 F w .Floor).1 T w .Floor).1,
    (addPrecRound (divPrecRound (sumPrecRound L w .Ceiling).1 F w .Ceiling).1 T w .Ceiling).1)

/-- An exponent `g` with `|a + ib| ≤ 2^g`, for finite `a`, `b` with `b ≠ 0`. -/
def normExp (a b : AzBigExpFloat) : AzInt :=
  (if a.isZero then expOf b else max (expOf a) (expOf b)) + 1

end Azurite.AzBigExpFloat
