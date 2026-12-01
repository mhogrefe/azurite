/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.SRemS
public import Azurite.AzPolynomial.Eval
public import Azurite.AzPolynomial.Cast
public import Azurite.AzPolynomial.Derivative
public import Azurite.AzPolynomial.Mul
public import Azurite.AzPolynomial.SignedSubresultant
public import Azurite.AzPolynomial.PRem
public import Azurite.AzInt.Equiv.Compare
public import Azurite.Texts.BasuPollackRoy.Chapter2.Section2_2.Notation_2_34
public import Azurite.Texts.BasuPollackRoy.Chapter4.Section4_2.Notation_4_31

@[expose] public section

/-!
# Computable Cauchy Index and Tarski Query on `AzPolynomial`

Computable implementations of `Ind(Q/P; a, b)` and `TaQ(Q, P; a, b)`
derived from **BPR Theorems 2.58 and 2.61**:

* `Var(SRemS(P, Q); a, b) = Ind(Q/P; a, b)`,
* `Var(SRemS(P, P'·Q); a, b) = TaQ(Q, P; a, b)`.

Endpoints come from the existing `Azurite.BPR.ExtendedPoint K` (an
inductive type, fully computable). Sign-variation counting reuses the
existing `Azurite.BPR.Var` (also computable).

Allowed coefficient types: any computable ordered field. For `AzInt`
coefficients the convenience function `cauchyIndexOnIntSRem` lifts to `AzRat`
through `mapAzIntToAzRat`.
-/

namespace Azurite.AzPolynomial

open Azurite.BPR (ExtendedPoint)

/-- Evaluation of `P : AzPolynomial K` at an extended point.

    * `finite a`: ordinary evaluation `P(a)`.
    * `posInf`: leading coefficient (sign of `P(x)` for large `x`).
    * `negInf`: `(-1)^natDegree · leadingCoeff`. Encoded via parity of
      `coeffs.size`: when `coeffs.size` is odd, `natDegree = size - 1`
      is even, so `(-1)^natDegree = 1`. -/
def evalPolyExt {K : Type _} [Ring K] (P : AzPolynomial K)
    (x : ExtendedPoint K) : K :=
  match x with
  | .finite a => P.eval a
  | .posInf => P.leadingCoeff
  | .negInf =>
      if P.coeffs.size % 2 = 1 then P.leadingCoeff else -P.leadingCoeff

/-- Sign-variation count of a list of polynomials at an extended point.
    Reuses the computable `Azurite.BPR.Var`. -/
def varAt {K : Type _} [Ring K] [LinearOrder K] [DecidableEq K]
    (L : List (AzPolynomial K)) (x : ExtendedPoint K) : ℕ :=
  Azurite.BPR.Var (L.map (fun P => evalPolyExt P x))

/-- **Computable Cauchy index.** `cauchyIndexOnSRem Q P a b` computes
    `Ind(Q/P; a, b) : ℤ` via `Var(SRemS(P, Q); a, b)` (BPR Theorem 2.58).

    The truncation length `Q.coeffs.size + 2` captures every nonzero
    entry of the SRemS sequence: degrees strictly decrease starting from
    `Q`, hitting zero by index `Q.natDegree + 2 ≤ Q.coeffs.size + 2`. -/
def cauchyIndexOnSRem {K : Type _} [Field K] [LinearOrder K] [DecidableEq K]
    (Q P : AzPolynomial K) (a b : ExtendedPoint K) : ℤ :=
  let L := sRemSList P Q (Q.coeffs.size + 2)
  (varAt L a : ℤ) - (varAt L b : ℤ)

/-- Cauchy index for `AzPolynomial AzInt` with `AzRat`-endpoints, computed by
    lifting to `AzPolynomial AzRat` via `mapAzIntToAzRat`. -/
def cauchyIndexOnIntSRem (Q P : AzPolynomial AzInt) (a b : ExtendedPoint AzRat) : ℤ :=
  cauchyIndexOnSRem (mapAzIntToAzRat Q) (mapAzIntToAzRat P) a b

/-! ## Worked examples -/

/-- **Computable Tarski query.** `tarskiQueryOnSRem Q P a b` computes
    `TaQ(Q, P; a, b) := ∑_{x ∈ (a, b), P(x) = 0} sign(Q(x)) : ℤ` via
    `Var(SRemS(P, P'·Q); a, b)` (BPR Theorem 2.61).

    The truncation length `(P'·Q).coeffs.size + 2` captures every nonzero
    entry of the SRemS sequence: degrees strictly decrease starting from
    `P'·Q`, hitting zero by index `(P'·Q).natDegree + 2 ≤
    (P'·Q).coeffs.size + 2`. -/
def tarskiQueryOnSRem {K : Type _} [Field K] [LinearOrder K] [DecidableEq K]
    [Azurite.AzPolynomial.AzPolynomialMulConfig K]
    [PolynomialDerivative K]
    (Q P : AzPolynomial K) (a b : ExtendedPoint K) : ℤ :=
  let P'Q := P.derivative * Q
  let L := sRemSList P P'Q (P'Q.coeffs.size + 2)
  (varAt L a : ℤ) - (varAt L b : ℤ)

/-- Tarski query for `AzPolynomial AzInt` with `AzRat`-endpoints, computed by
    lifting to `AzPolynomial AzRat` via `mapAzIntToAzRat`. -/
def tarskiQueryOnIntSRem (Q P : AzPolynomial AzInt) (a b : ExtendedPoint AzRat) : ℤ :=
  tarskiQueryOnSRem (mapAzIntToAzRat Q) (mapAzIntToAzRat P) a b

/-! ### Worked examples (Tarski query)

`P = X² − 1` has roots `±1`. With `Q = X`:
* `TaQ(Q, P; −∞, +∞) = sign(1) + sign(−1) = 0`,
* `TaQ(Q, P; 0, +∞) = sign(1) = 1`,
* `TaQ(Q, P; −∞, 0) = sign(−1) = −1`. -/

/-! ## Signed subresultant Cauchy index (BPR Algorithm 9.4)

An alternative computation of the whole-line Cauchy index `Ind(Q/P)` that stays
inside the ordered integral domain `R` — no fraction field, no coefficient
blow-up — using the signed subresultant sequence instead of the signed remainder
sequence. This is the natural integral-domain counterpart of
`cauchyIndexOnSRem _ _ (-∞) (+∞)`, which lifts to a fraction field; the two agree on
the whole line. The provisional name `cauchyIndex` is kept distinct pending
a benchmark comparison; if it wins, it can take over the default name. -/

/-- **BPR Algorithm 9.4 (Signed Subresultant Cauchy Index).** Computes the Cauchy
    index `Ind(Q/P) : ℤ` over all of `R`, for `P ≠ 0` and `Q` in `R[X]` over an
    ordered integral domain `R`.

    When `deg Q ≥ deg P`, `Q` is first replaced by its signed pseudo-remainder
    `pRem Q P` (degree `< deg P`, same Cauchy index — the scaling factor
    `lcof(P)^d` is an even power, hence a nonnegative square). The principal signed
    subresultant coefficients `sRes(P, Q)` (Algorithm 8.21, `signedSubresultant`)
    are then formed and fed — highest index first — to the generalized
    permanences-minus-variations `PmV` (Notation 4.31,
    `Azurite.BPR.Chapter4.PmV`).

    Correctness is BPR Theorem 4.32, `PmV(sRes(P, Q)) = Ind(Q/P)`, to be bridged
    through `toPoly` later. Unlike `cauchyIndexOnSRem`, this needs only `[CommRing R]
    [LinearOrder R] [DecidableEq R] [ExactDiv R]` — no field — so it runs directly
    on `AzInt` coefficients. -/
def cauchyIndex {R : Type _} [CommRing R] [LinearOrder R] [DecidableEq R]
    [Azurite.ExactDiv R] (Q P : AzPolynomial R) : ℤ :=
  let Q' := if P.natDegree ≤ Q.natDegree then pRem Q P else Q
  Azurite.BPR.Chapter4.PmV (signedSubresultant P Q').2.toList.reverse

/-! ### Worked examples (signed subresultant Cauchy index)

All over `AzInt` directly (no fraction field), cross-checked against the signed
remainder whole-line index `cauchyIndexOnIntSRem _ _ (-∞) (+∞)`. -/

/-! ## Signed subresultant Tarski query (BPR Algorithm 9.5)

The fraction-free counterpart of `tarskiQueryOnSRem _ _ (-∞) (+∞)`: it computes the
whole-line Tarski query `TaQ(Q, P) = ∑_{P(x)=0} sign(Q(x))` inside the ordered
integral domain `R` (no fraction field), via signed subresultants + `PmV`. It
cases on `deg Q`, using the more efficient subresultant computation of BPR
Algorithm 9.5 in each range rather than the naive `Ind(P'·Q / P)`. The
provisional name `tarskiQuery` is kept distinct pending a benchmark. -/

/-- **BPR Algorithm 9.5 (Signed Subresultant Tarski Query).** Computes
    `TaQ(Q, P) : ℤ` for `P ≠ 0` and `Q` in `R[X]` over an ordered integral domain,
    fraction-free. Casing on `q = deg Q` (`p = deg P`, `P' = ` derivative):

    * `q = 0` (`Q = b₀`): `sign(b₀) · PmV(sRes(P, P'))` — `PmV(sRes(P, P'))` counts
      the distinct real roots of `P` (Sturm), scaled by the sign of the constant.
    * `q = 1` (`Q = b₁X + b₀`): `PmV(sRes(P, R))` with `R := P'·Q − (p·b₁)·P`
      (constructed to have degree `< p`).
    * `q > 1`: `PmV(sRes(−P'·Q, P))`, plus `sign(b_q)` when `q − 1` is odd.

    Matches `tarskiQueryOnSRem _ _ (-∞) (+∞)` on the whole line; needs only
    `[CommRing R] [LinearOrder R] [DecidableEq R] [ExactDiv R]
    [PolynomialDerivative R]` — no field — so it runs directly on `AzInt`.
    Correctness is BPR Lemma 4.36, to be bridged through `toPoly` later. -/
def tarskiQuery {R : Type _} [CommRing R] [LinearOrder R] [DecidableEq R]
    [Azurite.AzPolynomial.AzPolynomialMulConfig R]
    [Azurite.ExactDiv R] [PolynomialDerivative R] (Q P : AzPolynomial R) : ℤ :=
  let P' := derivative P
  let p := P.natDegree
  let q := Q.natDegree
  if q = 0 then
    (SignType.sign (Q.coeff 0) : ℤ) * Azurite.BPR.Chapter4.PmV
      (signedSubresultant P P').2.toList.reverse
  else if q = 1 then
    let Rp := P' * Q - ((p : R) * Q.coeff 1) • P
    Azurite.BPR.Chapter4.PmV (signedSubresultant P Rp).2.toList.reverse
  else
    let pmv := Azurite.BPR.Chapter4.PmV (signedSubresultant (-(P' * Q)) P).2.toList.reverse
    if (q - 1) % 2 = 1 then pmv + (SignType.sign Q.leadingCoeff : ℤ) else pmv

end Azurite.AzPolynomial
