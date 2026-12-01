/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Gcd.Binary
public import Azurite.AzNat.Gcd.HalfBinary
public import Azurite.AzNat.Div

@[expose] public section

/-!
## Greatest common divisor

`AzNat.gcd` first balances operands of very different sizes by remainder steps
(`gcdUnbalanced`), then dispatches on the operand size: Euclid's algorithm on `UInt64` for
single limbs and the binary GCD (`Gcd/Binary.lean`) up to `halfBinaryGcdThreshold` bits, the
subquadratic half-binary GCD (`Gcd/HalfBinary.lean`, MCA §1.6.3) above.  `coprime` is the coprimality test.
-/

namespace Azurite.AzNat

/-- The size difference (bits) above which `gcd` first takes a remainder. -/
def unbalancedGcdGap : Nat := 64

/-- The number of balancing remainder steps `gcd` may take (each needs a size gap of more than
`unbalancedGcdGap` bits, so more than a few in a row is rare; any value is correct). -/
def unbalancedGcdSteps : Nat := 8

/-- GCD of two `AzNat`s of comparable sizes: binary GCD below `halfBinaryGcdThreshold` bits,
half-binary GCD above. -/
def gcdBalanced (a b : AzNat) : AzNat :=
  if max a.size b.size ≤ halfBinaryGcdThreshold then gcdBinary a b else gcdHalfBinary a b

/-- Euclidean steps while the operands are unbalanced: when one operand is more than
`unbalancedGcdGap` bits longer than the other (nonzero) one, it is replaced by its remainder
(one division, linear in the longer operand for a short divisor); at most `fuel` such steps,
then `gcdBalanced`.  Both the binary and the half-binary GCD gain only a bounded number of bits
per step, so on operands of very different sizes they are quadratic in the *longer* one. -/
def gcdUnbalanced : Nat → AzNat → AzNat → AzNat
  | 0, a, b => gcdBalanced a b
  | fuel + 1, a, b =>
    if b.size ≠ 0 ∧ b.size + unbalancedGcdGap < a.size then gcdUnbalanced fuel b (a % b)
    else if a.size ≠ 0 ∧ a.size + unbalancedGcdGap < b.size then gcdUnbalanced fuel a (b % a)
    else gcdBalanced a b

/-- GCD of two `AzNat`s: `gcd 0 b = b`, `gcd a 0 = a`.  Up to `unbalancedGcdSteps` Euclidean
steps balance the operands (`gcdUnbalanced`); then the binary GCD below
`halfBinaryGcdThreshold` bits, the half-binary GCD above. -/
def gcd (a b : AzNat) : AzNat := gcdUnbalanced unbalancedGcdSteps a b

/-- Coprimality test.  Returns `true` iff `gcd(a, b) = 1`.
    Short-circuits: if both arguments are even, returns `false` without
    computing the GCD (two even numbers share the factor 2). -/
def coprime (a b : AzNat) : Bool :=
  if a.isEven && b.isEven then false
  else gcd a b == 1

end Azurite.AzNat
/-! ### Tests -/
