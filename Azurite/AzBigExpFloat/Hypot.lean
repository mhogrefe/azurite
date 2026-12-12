/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Add
public import Azurite.AzBigExpFloat.Mul
public import Azurite.AzBigExpFloat.Sqrt

@[expose] public section

/-!
# Hypotenuse

`hypotPrecRound x y p mode` is `√(x² + y²)` correctly rounded to precision `p` with `mode`.

Let `a` be the operand of larger exponent `e_a`, with significand `n_a`, and `b` the other,
with exponent `e_b`; let `T = max(|n_a|, p)`.

* **near case** (`2(e_a − e_b) < T + 2`): the squares and their sum are formed exactly
  (`exactMul`, `exactAdd`), and one correctly rounded square root follows. The exponent gap is
  bounded by the precisions, so so is the size of the exact sum.
* **far case** (`2(e_a − e_b) ≥ T + 2`): `√(a² + b²)` lies strictly between `|a|` and
  `|a| + 2^(e_a − T − 2)`, since `√(a² + b²) − |a| < b² / (2|a|) < 2^(2 e_b − e_a)`. That open
  interval contains no point or midpoint of the destination grid, so the result is rounded as the
  representative `|a| + 2^(e_a − T − 3)`, exactly as in the far case of addition.

Special values: a `NaN` operand gives `NaN`; otherwise an infinite operand gives `+∞`.
Correctness: `Equiv/Hypot.lean` (`hypotPrecRound_eq_liftVal₂`).
-/

namespace Azurite.AzBigExpFloat

/-- `√(x² + y²)` from the exact sum of squares (for finite `x`, `y`). -/
def hypotExact (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  sqrtPrecRound (exactAdd (exactMul x x) (exactMul y y)) p mode

/-- `√(x² + y²)` for finite nonzero `x`, `y`, given the exponent `ea` and significand `na` of the
operand of larger exponent and the exponent `eb` of the other. -/
def hypotOrdered (ea : AzInt) (na : AzNat) (eb : AzInt) (x y : AzBigExpFloat) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let T := max na.size p
  if (AzNat.ofNat (T + 2)).toAzInt ≤ (ea - eb) + (ea - eb) then
    roundScaled true ((na.shiftLeft (T - na.size + 3)).addUInt64 1)
      (ea - (AzNat.ofNat (T + 3)).toAzInt) p mode
  else hypotExact x y p mode

/-- `√(x² + y²)` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def hypotPrecRound (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x, y with
  | nan, _ => (nan, .eq)
  | _, nan => (nan, .eq)
  | infinity _, _ => (infinity true, .eq)
  | _, infinity _ => (infinity true, .eq)
  | finite s e₁ q₁ m₁ h₁, finite t e₂ q₂ m₂ h₂ =>
    if AzInt.compare e₁ e₂ = .lt then
      hypotOrdered e₂ (coreSignificand q₂ m₂) e₁ (finite s e₁ q₁ m₁ h₁) (finite t e₂ q₂ m₂ h₂) p
        mode
    else
      hypotOrdered e₁ (coreSignificand q₁ m₁) e₂ (finite s e₁ q₁ m₁ h₁) (finite t e₂ q₂ m₂ h₂) p
        mode
  | x, y => hypotExact x y p mode

/-- `√(x² + y²)` rounded to nearest at the larger of the two precisions. -/
def hypot (x y : AzBigExpFloat) : AzBigExpFloat :=
  (hypotPrecRound x y (combinedPrecision x y) .Nearest).1

end Azurite.AzBigExpFloat
