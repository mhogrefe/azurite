/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  **Algorithm 4.3.2, computable**: finding a principal generator in
  `Z_m[x]` — the executable counterpart of the proven reference
  implementation `Azurite.CP.gcdOrFactor`
  (`Texts/CrandallPomerance/Chapter4/Algorithm_4_3_2.lean`).

  Given `f, g` over `AzZMod m`, run the Euclidean algorithm: while
  `f ≠ 0`, compute the extended GCD of `f`'s leading coefficient `c`
  with `m` (limb-level `AzInt.egcd`); if `gcd(c, m) = 1` the Bézout
  coefficient reduces to the modular inverse of `c`, so `f` can be
  made monic and `g` reduced mod `f` (`modByMonic`, which needs no
  further inverses); otherwise `gcd(c, m)` is a nontrivial factor of
  `m`, and the algorithm reports it instead.

  The recursion is fuel-based (the reference uses well-founded
  recursion on `deg f`): each Euclidean step strictly drops the dense
  coefficient size of the first argument, so `f.coeffs.size + 1`
  steps always suffice — fuel sufficiency is part of the bridge proof
  (`Azurite/AzPolynomial/Equiv/GcdOrFactor.lean`), which shows the
  result maps to `CP.gcdOrFactor m.toNat` under
  `toNat`/`toPoly`-plus-coefficient transport, so the reference
  specification (factor verdicts are nontrivial divisors of `m`; gcd
  verdicts are monic and generate the pair ideal) transfers verbatim.
-/
module

public import Azurite.AzPolynomial.DivModByMonic
public import Azurite.AzPolynomial.SMul
public import Azurite.AzZMod.Conversion
public import Azurite.AzZMod.Instances
public import Azurite.AzMvPolynomial.ParsableCoeff.AzZMod
public import Azurite.AzZMod.ToString
public import Azurite.AzInt.ExtendedGcd

@[expose] public section

namespace Azurite.AzPolynomial

/-- Fuel-driven core of Algorithm 4.3.2.  Each recursive step strictly
shrinks `f.coeffs.size`, so the fuel-out branch is never reached when
started with `f.coeffs.size + 1` fuel (proved in the bridge). -/
def gcdOrFactorAux (m : AzNat) [NeZero m.toNat] :
    ℕ → AzPolynomial (AzZMod m) → AzPolynomial (AzZMod m) →
    AzNat ⊕ AzPolynomial (AzZMod m)
  | 0, _, g => .inr g
  | fuel + 1, f, g =>
    if f = 0 then .inr g
    else if (AzInt.egcd f.leadingCoeff.val m).1 = 1 then
      gcdOrFactorAux m fuel
        (modByMonic g
          (AzZMod.ofAzInt m (AzInt.egcd f.leadingCoeff.val m).2.1 • f))
        (AzZMod.ofAzInt m (AzInt.egcd f.leadingCoeff.val m).2.1 • f)
    else .inl (AzInt.egcd f.leadingCoeff.val m).1

/-- **Algorithm 4.3.2 (finding a principal generator), computable**:
either a nontrivial factor of `m`, or (for monic `g`) a monic `h`
with `(f, g) = (h)` as ideals of `Z_m[x]` — see
`Azurite.AzPolynomial.gcdOrFactor_factor` /
`Azurite.AzPolynomial.gcdOrFactor_gcd` for the transported
specification. -/
def gcdOrFactor (m : AzNat) [NeZero m.toNat]
    (f g : AzPolynomial (AzZMod m)) : AzNat ⊕ AzPolynomial (AzZMod m) :=
  gcdOrFactorAux m (f.coeffs.size + 1) f g

end Azurite.AzPolynomial
