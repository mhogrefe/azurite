/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvPolynomial.Join2
public import Azurite.AzMvPolynomial.Equiv.Bind2

@[expose] public section

/-!
# Equivalence: `AzMvPolynomial.join₂` ↔ `MvPolynomial.eval X`

Since `join₂ = bind₂ id`, the equivalence follows directly from `toMvPoly_bind₂ `.
The key relationship is:

  `toMvPoly (p.join₂) = eval₂Hom toMvPolyRingHom X (toMvPoly p)`

where `toMvPolyRingHom` is `toMvPoly` viewed as a ring homomorphism from
`AzMvPolynomial n R ord` to `MvPolynomial (Fin n) R`.
-/

namespace Azurite
open AzMvPolynomial

variable {R : Type _} [CommSemiring R] [NoZeroDivisors R] [DecidableEq R]
  {n : ℕ} {ord : MonomialOrder}

/-- The ring homomorphism `AzMvPolynomial n R ord →+* MvPolynomial (Fin n) R`. -/
noncomputable def toMvPolyRingHom :
    AzMvPolynomial n R ord →+* MvPolynomial (Fin n) R where
  toFun := AzMvPolynomial.toMvPoly
  map_zero' := toMvPoly_zero
  map_one' := toMvPoly_one
  map_add' := toMvPoly_add
  map_mul' := toMvPoly_mul

/-- Forward: `toMvPoly (join₂ p) = eval₂Hom toMvPolyRingHom X (toMvPoly p)`. -/
@[simp] theorem toMvPoly_join₂
    (p : AzMvPolynomial n (AzMvPolynomial n R ord) ord) :
    toMvPoly (p.join₂) =
    (MvPolynomial.eval₂Hom toMvPolyRingHom MvPolynomial.X) (toMvPoly p) := by
  unfold AzMvPolynomial.join₂
  rw [show (id : AzMvPolynomial n R ord → AzMvPolynomial n R ord) =
    (fun r => ofMvPoly (toMvPolyRingHom r)) from by
    ext r; simp [toMvPolyRingHom, ofMvPoly_toMvPoly]]
  exact toMvPoly_bind₂  (R := AzMvPolynomial n R ord) (S := R) toMvPolyRingHom p

@[simp] theorem ofMvPoly_join₂
    (p : MvPolynomial (Fin n) (AzMvPolynomial n R ord)) :
    (AzMvPolynomial.ofMvPoly p :
      AzMvPolynomial n (AzMvPolynomial n R ord) ord).join₂ =
    AzMvPolynomial.ofMvPoly ((MvPolynomial.eval₂Hom toMvPolyRingHom MvPolynomial.X) p) :=
  toMvPoly_injective (by rw [toMvPoly_join₂ ]; simp only [toMvPoly_ofMvPoly])

end Azurite
