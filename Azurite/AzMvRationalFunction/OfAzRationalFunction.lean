/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvRationalFunction.Basic
public import Azurite.AzRationalFunction.Basic
public import Azurite.AzMvPolynomial.Equiv.OfAzPolynomial
public import Azurite.AzMvPolynomial.Equiv.Gcd
public import Azurite.AzPolynomial.Parse
public import Azurite.AzRat.ToString

@[expose] public section

/-!
# Lifting a univariate rational function into `AzMvRationalFunction`

`AzRationalFunction.toAzMvRationalFunction i ord` lifts a univariate rational
function into the `i`-th variable — the rational-function analogue of
`AzPolynomial.toAzMvPolynomial i ord`. The scalar `factor` is unchanged; the
numerator and denominator lift via `AzPolynomial.toAzMvPolynomial`, and the five
structural invariants transfer:

* **primitive** via `intContent_toAzMvPolynomial` (`= content`);
* **positive leading coefficient** via `leadingCoeff_toAzMvPolynomial`;
* **coprime** via `coprime_toAzMvPolynomial` (the full equality);
* **zero-normal** via `toAzMvPolynomial_one` (the lift of `1`).
-/

namespace Azurite

open Azurite.AzMvPolynomial

variable {n : ℕ} {ord : MonomialOrder}

/-- The lift of the constant `1` is `1`. -/
theorem AzPolynomial.toAzMvPolynomial_one (i : Fin n) :
    (1 : AzPolynomial AzInt).toAzMvPolynomial i ord = 1 := by
  apply toMvPoly_injective
  rw [toMvPoly_toAzMvPolynomial, toPoly_one, Polynomial.eval₂_one]
  exact (map_one toMvPolyHom).symm

/-- **Lift a univariate rational function into the `i`-th variable.** The
scalar factor is unchanged; the numerator/denominator lift via
`AzPolynomial.toAzMvPolynomial`. -/
def AzRationalFunction.toAzMvRationalFunction {n : ℕ} (i : Fin n)
    (ord : MonomialOrder := .Degrevlex) (r : AzRationalFunction) :
    AzMvRationalFunction n ord where
  factor := r.factor
  num := r.num.toAzMvPolynomial i ord
  den := r.den.toAzMvPolynomial i ord
  num_primitive := by
    rw [AzMvPolynomial.intContent_toAzMvPolynomial]; exact r.num_content
  den_primitive := by
    rw [AzMvPolynomial.intContent_toAzMvPolynomial]; exact r.den_content
  num_lc_pos := by
    rw [AzMvPolynomial.leadingCoeff_toAzMvPolynomial]; exact r.num_lc_pos
  den_lc_pos := by
    rw [AzMvPolynomial.leadingCoeff_toAzMvPolynomial]; exact r.den_lc_pos
  reduced := by
    rw [AzMvPolynomial.coprime_toAzMvPolynomial]; exact r.reduced
  zero_norm := fun h => by
    obtain ⟨hn, hd⟩ := r.zero_norm h
    exact ⟨by rw [hn]; exact AzPolynomial.toAzMvPolynomial_one i,
      by rw [hd]; exact AzPolynomial.toAzMvPolynomial_one i⟩

@[simp] theorem AzRationalFunction.toAzMvRationalFunction_factor (i : Fin n)
    (r : AzRationalFunction) :
    (r.toAzMvRationalFunction i ord).factor = r.factor := rfl

@[simp] theorem AzRationalFunction.toAzMvRationalFunction_num (i : Fin n)
    (r : AzRationalFunction) :
    (r.toAzMvRationalFunction i ord).num = r.num.toAzMvPolynomial i ord := rfl

@[simp] theorem AzRationalFunction.toAzMvRationalFunction_den (i : Fin n)
    (r : AzRationalFunction) :
    (r.toAzMvRationalFunction i ord).den = r.den.toAzMvPolynomial i ord := rfl

end Azurite
