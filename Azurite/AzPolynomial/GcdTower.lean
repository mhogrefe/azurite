/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Normalized polynomial gcd, recursively over a nested coefficient tower.

  This generalizes the SHAPE of `gcdNormalizedInt` (`AzPolynomial/Gcd.lean`,
  the `ℤ`-coefficient case) from `AzInt` coefficients to any coefficient
  ring `R` with `[Azurite.ExactDiv R]` and `[Azurite.NormalizedGcd R]`, and
  closes the loop with an instance

    `NormalizedGcd R → NormalizedGcd (AzPolynomial R)`,

  so the whole nested tower `AzPolynomial (AzPolynomial (… AzInt))` gets a
  normalized gcd by typeclass recursion. Together with the existing
  `ExactDiv (AzPolynomial R)` instance (`Equiv/ExactDiv.lean`, over a
  domain) every tower level also has exact division, which is what the
  subresultant machinery (`subresGcd`, `preStep`, `divByRingElt`,
  `exactDivQuoRem`) needs one level down.

  ## Canonical form (the Phase-2 correctness target)

  See `Azurite/Algorithm/NormalizedGcd.lean` for the convention. At the
  polynomial level: `ngcdPoly P Q` is intended to be Mathlib's normalized
  gcd of the represented polynomials, i.e.

    `ngcd(cont P, cont Q) · (primitive gcd, leading coefficient normalized)`

  where the content is the `R`-normalized gcd of the coefficients
  (`contentGen`), the primitive part is extracted by exact scalar division
  (`primNormalized`), and "leading coefficient normalized" recurses through
  the tower (positive innermost `AzInt` leading coefficient). The branch
  structure below is kept **identical** to `gcdNormalizedInt` so that the
  Phase-2 proof can generalize `Equiv/GcdInt` branch-for-branch; on
  `R = AzInt` each generalized building block agrees definitionally-in-value
  with its `ℤ`-specific counterpart:

    `contentGen        ↦ azNatToAzInt ∘ content`
    `leadNormalize     ↦ signNorm`
    `primNormalized    ↦ primPos`
    `contentGcdGen     ↦ contentGcdInt`
    `ngcdPoly          ↦ gcdNormalizedInt`

  (the last agreement is exercised by the guards at the bottom).
-/
module

public import Azurite.Algorithm.NormalizedGcd
public import Azurite.AzInt.NormalizedGcd
public import Azurite.AzPolynomial.Gcd
public import Azurite.AzPolynomial.Equiv.ExactDiv

@[expose] public section

namespace Azurite.AzPolynomial

variable {R : Type _} [CommRing R] [DecidableEq R]
  [Azurite.AzPolynomial.AzPolynomialMulConfig R] [Azurite.ExactDiv R]
  [NormalizedGcd R]

/-- **Generalized content**: the `R`-normalized gcd of the coefficients
    (fold of `NormalizedGcd.ngcd`, starting at `0`). Over `AzInt` this is
    `content` (as a nonnegative `AzInt`); the result is always normalized
    in `R`. Content of the zero polynomial is `0`. -/
def contentGen (p : AzPolynomial R) : R :=
  p.coeffs.foldl (fun acc a => NormalizedGcd.ngcd acc a) 0

/-- **Generalized sign normalization** (`signNorm` over `AzInt`): divide
    out the unit part of the leading coefficient, producing the normalized
    representative of the associate class of `p` — Mathlib's
    `normalize p`. -/
def leadNormalize (p : AzPolynomial R) : AzPolynomial R :=
  if p = 0 then 0
  else divByRingElt (NormalizedGcd.unitPart p.leadingCoeff) p

/-- **Generalized primitive-positive part** (`primPos` over `AzInt`): the
    primitive part of `g` with normalized leading coefficient, extracted by
    a single exact scalar division by `content · unitPart(leadingCoeff)`. -/
def primNormalized (g : AzPolynomial R) : AzPolynomial R :=
  if g = 0 then 0
  else divByRingElt (contentGen g * NormalizedGcd.unitPart g.leadingCoeff) g

/-- The normalized gcd of the contents (`contentGcdInt` over `AzInt`). -/
def contentGcdGen (P Q : AzPolynomial R) : R :=
  NormalizedGcd.ngcd (contentGen P) (contentGen Q)

/-- **Normalized polynomial gcd over a `NormalizedGcd` coefficient ring** —
    the tower-generic generalization of `gcdNormalizedInt`, with the same
    branch structure: `gcd(cont P, cont Q)` times the primitive gcd of the
    primitive parts (via the fraction-free subresultant chain `subresGcd`,
    with the `p = q` pre-step), leading coefficient normalized. Total in
    `P, Q` (zero, constant and swapped-degree inputs included). -/
def ngcdPoly (P Q : AzPolynomial R) : AzPolynomial R :=
  if P = 0 then leadNormalize Q
  else if Q = 0 then leadNormalize P
  else if P.natDegree = 0 ∨ Q.natDegree = 0 then
    contentGcdGen P Q • (1 : AzPolynomial R)
  else if P.natDegree = Q.natDegree then
    let p := preStep P Q
    if p = 0 then contentGcdGen P Q • primNormalized P
    else if p.natDegree = 0 then
      contentGcdGen P Q • (1 : AzPolynomial R)
    else contentGcdGen P Q • primNormalized (subresGcd P p)
  else if P.natDegree < Q.natDegree then
    contentGcdGen P Q • primNormalized (subresGcd Q P)
  else contentGcdGen P Q • primNormalized (subresGcd P Q)

/-- The tower step: a normalized gcd on `R` induces one on
    `AzPolynomial R`. Combined with `NormalizedGcd AzInt` this equips every
    level of `AzPolynomial (AzPolynomial (… AzInt))` by typeclass
    recursion. -/
instance instNormalizedGcdAzPolynomial : NormalizedGcd (AzPolynomial R) :=
  ⟨ngcdPoly⟩

end Azurite.AzPolynomial
