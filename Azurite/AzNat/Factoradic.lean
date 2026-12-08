/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Add
public import Azurite.AzNat.Conversion
public import Azurite.AzNat.Div
public import Azurite.AzNat.Mul
public import Azurite.AzNat.Size

@[expose] public section

/-!
# Factoradic digits

The factorial number system (Malachite's `FactoradicDigits` for `Natural`): every `x` is
`Σ_i (i + 1)! d_i` with digits `0 ≤ d_i ≤ i + 1`, in exactly one way without trailing zero
digits.

  - `toFactoradicDigitsAsc x`: the digits in ascending order (`d_0` first), empty for `0`,
    ending with a nonzero digit.  `d_i` is the remainder of the division by `i + 2`, the
    quotient going on to the next digit: `O(n²)` for `n` bits, `x` being divided by a word
    about `n / log n` times.
  - `fromFactoradicDigitsAsc ds`: `Σ_i (i + 1)! d_i`, or `none` if a digit `d_i` exceeds
    `i + 1`; trailing zeros are allowed.  One pass with the running factorial `(i + 1)!`.
  - `toFactoradicDigitsDesc`, `fromFactoradicDigitsDesc`: the same with the digits in
    descending order.

Correctness is in `Equiv/Factoradic.lean`.
-/

namespace Azurite.AzNat

/-- The digits of `x` from index `i` on (dividing by `i + 2`, `i + 3`, …), prepended in reverse
to `acc`; `fuel` steps at most (enough when `x < 2^fuel`, the divisors being at least `2`). -/
def toFactoradicDigitsAscGo (x : AzNat) (i : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc.reverse
  | fuel + 1, acc =>
    if x = 0 then acc.reverse
    else
      let d := ofNat (i + 2)
      toFactoradicDigitsAscGo (x / d) (i + 1) fuel ((x % d).toNat :: acc)

/-- **The factoradic digits of `x`, ascending**: `d_i` is the coefficient of `(i + 1)!`. -/
def toFactoradicDigitsAsc (x : AzNat) : List Nat := toFactoradicDigitsAscGo x 0 (x.size + 1) []

/-- **The factoradic digits of `x`, descending.** -/
def toFactoradicDigitsDesc (x : AzNat) : List Nat := x.toFactoradicDigitsAsc.reverse

/-- Whether every digit from index `i` on is at most its index plus one. -/
def factoradicDigitsValid : List Nat → Nat → Bool
  | [], _ => true
  | d :: ds, i => decide (d ≤ i + 1) && factoradicDigitsValid ds (i + 1)

/-- `acc + f · (value of the digits from index i on)`, `f` running through the factorials. -/
def fromFactoradicDigitsAscGo : List Nat → Nat → AzNat → AzNat → AzNat
  | [], _, _, acc => acc
  | d :: ds, i, f, acc =>
    fromFactoradicDigitsAscGo ds (i + 1) (f * ofNat (i + 2))
      (if d = 0 then acc else acc + f * ofNat d)

/-- **From factoradic digits, ascending**: `Σ_i (i + 1)! d_i`, or `none` if some
`d_i > i + 1`. -/
def fromFactoradicDigitsAsc (ds : List Nat) : Option AzNat :=
  if factoradicDigitsValid ds 0 then some (fromFactoradicDigitsAscGo ds 0 (ofNat 1) 0) else none

/-- **From factoradic digits, descending.** -/
def fromFactoradicDigitsDesc (ds : List Nat) : Option AzNat := fromFactoradicDigitsAsc ds.reverse

end Azurite.AzNat
