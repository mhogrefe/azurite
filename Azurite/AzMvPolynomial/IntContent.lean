/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvPolynomial.Gcd
public import Azurite.AzNat.Gcd
public import Azurite.AzInt.Conversion
public import Azurite.AzInt.Compare
public import Azurite.AzMvPolynomial.Parse
public import Azurite.AzMvPolynomial.ToString

@[expose] public section

/-!
# Integer content and primitive part of an `AzMvPolynomial` over `AzInt`

Multivariate analogues of the `AzPolynomial AzInt` content helpers, needed
for the factored canonical form of `AzMvRationalFunction`:

* `leadingCoeff P` — the coefficient of the `ord`-largest monomial (total,
  `0` for the zero polynomial);
* `intContent P` — the **full integer content**: the (nonnegative) `AzNat`
  gcd of the magnitudes of *all* term coefficients (`intContent 0 = 0`);
* `signedIntContent P` — the integer content carrying the sign of the
  leading coefficient;
* `primPos P` — the primitive, positive-leading representative: `P` divided
  (exactly) by `C (signedIntContent P)`, so that (for nonzero `P`)
  `P = C (signedIntContent P) * primPos P`, `primPos P` has `intContent = 1`
  and `leadingCoeff > 0`.

This file provides only the definitions and a few computational `#guard`s;
the algebraic specifications are proven in a later turn.
-/

namespace Azurite.AzMvPolynomial

variable {n : ℕ} {ord : MonomialOrder}

/-- The leading coefficient: the coefficient of the `ord`-largest monomial
(`terms[0]` by the sorted invariant), or `0` for the zero polynomial. -/
def leadingCoeff (P : AzMvPolynomial n AzInt ord) : AzInt :=
  P.leadCoeff.elim 0 Subtype.val

/-- The **full integer content**: the nonnegative gcd of the magnitudes of
all term coefficients (`intContent 0 = 0`; positive for nonzero `P`). -/
def intContent (P : AzMvPolynomial n AzInt ord) : AzNat :=
  P.terms.foldl (fun acc m => AzNat.gcd acc m.coeff.val.abs) 0

/-- The integer content carrying the sign of the leading coefficient. -/
def signedIntContent (P : AzMvPolynomial n AzInt ord) : AzInt :=
  if (0 : AzInt) < leadingCoeff P then (intContent P).toAzInt
  else -(intContent P).toAzInt

/-- The **primitive, positive-leading representative**: `P` divided
(exactly) by `C (signedIntContent P)`. For nonzero `P` this is primitive
(`intContent = 1`) with positive leading coefficient; `primPos 0 = 0`. -/
def primPos (P : AzMvPolynomial n AzInt ord) : AzMvPolynomial n AzInt ord :=
  Azurite.ExactDiv.exactDiv P (AzMvPolynomial.C (signedIntContent P))

/-- The **sign-normalized representative**: `P` if its `ord`-leading
coefficient is positive, else `-P`. For nonzero `P` this is an associate of
`P` with positive leading coefficient. Used to normalize the (tower-normalized,
not `ord`-leading-positive) multivariate `gcd` before dividing out cofactors. -/
def signNorm (P : AzMvPolynomial n AzInt ord) : AzMvPolynomial n AzInt ord :=
  if (0 : AzInt) < leadingCoeff P then P else -P

end Azurite.AzMvPolynomial
