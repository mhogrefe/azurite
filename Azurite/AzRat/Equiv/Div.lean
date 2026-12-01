/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzRat.Div
public import Azurite.AzRat.Equiv.Mul

@[expose] public section

/-!
# Correctness of `AzRat` division

The key fact is structural: although `AzRat.div` is implemented directly
(to avoid allocating an intermediate `y⁻¹`), it is *definitionally* the
composition `x * y⁻¹` — `inv` swaps the divisor's fields, so `mul`'s
cross-gcds against `y⁻¹` are syntactically `div`'s cross-gcds against `y`
(`div_eq_mul_inv`). Field-level correctness in both directions
(`toRat_div`, `ofRat_div`) then follows from the multiplication and
reciprocal theorems, with `x / 0 = 0` matching `ℚ`'s convention.
-/

namespace Azurite.AzRat

/-- `AzRat.div` is `x * y⁻¹`, structurally: the two sides compute the same
gcds on the same operands and build the same fields, so the equality holds
by unfolding — no `toRat`-level reasoning needed. The direct implementation
just avoids materializing the intermediate `y⁻¹`. -/
theorem div_eq_mul_inv (x y : AzRat) : x / y = x * y⁻¹ := by
  show AzRat.div x y = AzRat.mul x (AzRat.inv y)
  by_cases hx : x.num = 0
  · by_cases hy : y.num = 0
    · rw [AzRat.div, dite_eq_left hx, AzRat.inv, dite_eq_left hy, AzRat.mul, dite_eq_left hx]
    · rw [AzRat.div, dite_eq_left hx, AzRat.inv, dite_eq_right hy, AzRat.mul, dite_eq_left hx]
  · by_cases hy : y.num = 0
    · rw [AzRat.div, dite_eq_right hx, dite_eq_left hy, AzRat.inv, dite_eq_left hy, AzRat.mul,
          dite_eq_right hx, dite_eq_left (show (0 : AzRat).num = 0 from rfl)]
    · rw [AzRat.div, dite_eq_right hx, dite_eq_right hy, AzRat.inv, dite_eq_right hy, AzRat.mul,
          dite_eq_right hx, dite_eq_right (show ¬((⟨y.sign, y.den, y.num, hy,
            fun h => absurd h y.den_nz,
            (AzNat.coprime_iff _ _).mpr ((AzNat.coprime_iff _ _).mp y.reduced).symm⟩ :
              AzRat).num = 0) from y.den_nz)]

@[simp] theorem toRat_div (x y : AzRat) : toRat (x / y) = toRat x / toRat y := by
  rw [div_eq_mul_inv, toRat_mul, toRat_inv, _root_.div_eq_mul_inv]

@[simp] theorem ofRat_div (r s : ℚ) : ofRat (r / s) = ofRat r / ofRat s :=
  toRat_injective (by rw [toRat_ofRat, toRat_div, toRat_ofRat, toRat_ofRat])

end Azurite.AzRat
