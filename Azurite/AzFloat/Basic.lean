/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Basic
public import Azurite.AzNat.Pow2
public import Azurite.AzInt.Equiv.Basic
public import Azurite.Rounding.Mode

@[expose] public section

/-!
# `AzFloat`: floats with a bounded exponent and a signed zero

The representation of Malachite's `Float`: like `AzBigExpFloat` (Malachite's
`BigExponentFloat`), but the exponent `e` of a finite nonzero value (`2^(e−1) ≤ |x| < 2^e`) lies
in `[minExponent, maxExponent] = [−(2^30 − 1), 2^30 − 1]`, and zero carries a sign. The smallest
positive value is `2^(−2^30)` and the largest finite one is `(1 − 2^(−p)) · 2^(2^30 − 1)` at
precision `p`; there are no subnormals.

An `AzFloat` is an `AzBigExpFloat` in that range together with a flag for `−0`. Every operation
computes the correctly rounded `AzBigExpFloat` result with its `Ordering` and passes it through
`fitRange`, which applies the overflow and underflow rules of Malachite's documentation: a
result too large in magnitude becomes `±∞` or the largest finite value, one too small becomes
`±0` or the smallest positive value, depending on the rounding mode.
-/

namespace Azurite

namespace AzBigExpFloat

/-- Whether the exponent of a finite nonzero value lies in `[−(2^30 − 1), 2^30 − 1]`; `true` for
`NaN`, the infinities and zero. -/
def inRange : AzBigExpFloat → Bool
  | finite _ e _ _ _ =>
    e.compareInt64 (-1073741823) != .lt && e.compareInt64 1073741823 != .gt
  | _ => true

/-- A value built by `mkFinite` from an in-range exponent is in range. -/
theorem inRange_mkFinite (s : Bool) (e : AzInt) (p : Nat) (m : AzNat)
    (h1 : e.compareInt64 (-1073741823) ≠ .lt) (h2 : e.compareInt64 1073741823 ≠ .gt) :
    (mkFinite s e p m).inRange = true := by
  unfold mkFinite
  split
  · rfl
  · simp [inRange, h1, h2]

end AzBigExpFloat

/-- A binary floating-point number with Malachite `Float`'s exponent range and a signed zero:
an in-range `AzBigExpFloat` `big`, and `negZero`, set only when `big` is zero, for `−0`. -/
structure AzFloat where
  /-- The value, as an unbounded-exponent float. -/
  big : AzBigExpFloat
  /-- Whether this is `−0`. -/
  negZero : Bool
  inRange : big.inRange = true
  negZero_zero : negZero = true → big = .zero
  deriving DecidableEq

namespace AzFloat

/-- Malachite's `Named`. -/
instance : Named AzFloat := ⟨"AzFloat"⟩

/-- The largest exponent, `2^30 − 1` (Malachite's `Float::MAX_EXPONENT`). -/
def maxExponent : Int := 1073741823

/-- The smallest exponent, `−(2^30 − 1)` (Malachite's `Float::MIN_EXPONENT`). -/
def minExponent : Int := -1073741823

/-! ### Special values -/

/-- Not a number. -/
def nan : AzFloat := ⟨.nan, false, rfl, fun h => nomatch h⟩

/-- `+∞`. -/
def posInfinity : AzFloat := ⟨.infinity true, false, rfl, fun h => nomatch h⟩

/-- `−∞`. -/
def negInfinity : AzFloat := ⟨.infinity false, false, rfl, fun h => nomatch h⟩

/-- `+∞` (`s = true`) or `−∞`. -/
def infinity (s : Bool) : AzFloat := ⟨.infinity s, false, rfl, fun h => nomatch h⟩

/-- `+0`. -/
def posZero : AzFloat := ⟨.zero, false, rfl, fun h => nomatch h⟩

/-- `−0`. -/
def negZero' : AzFloat := ⟨.zero, true, rfl, fun _ => rfl⟩

/-- `+0` (`s = true`) or `−0`. -/
def zero (s : Bool) : AzFloat := ⟨.zero, !s, rfl, fun _ => rfl⟩

instance : Inhabited AzFloat := ⟨nan⟩
instance : Zero AzFloat := ⟨posZero⟩

/-! ### Classification and accessors -/

/-- `NaN`? -/
def isNaN (x : AzFloat) : Bool := x.big.isNaN

/-- `±∞`? -/
def isInfinite (x : AzFloat) : Bool := x.big.isInfinite

/-- `±0`? -/
def isZero (x : AzFloat) : Bool := x.big.isZero

/-- Finite (zero or a finite nonzero value)? -/
def isFinite (x : AzFloat) : Bool := x.big.isFinite

/-- `−0`? -/
def isNegZero (x : AzFloat) : Bool := x.negZero

/-- The sign: `true` for `+0`, positive values and `+∞`; `false` for `−0`, negative values and
`−∞`; `none` for `NaN` (Malachite's `is_sign_positive`/`is_sign_negative`). -/
def signBit? (x : AzFloat) : Option Bool :=
  match x.big with
  | .nan => none
  | .infinity s => some s
  | .zero => some (!x.negZero)
  | .finite s _ _ _ _ => some s

/-- The exponent of a finite nonzero value. -/
def exponent? (x : AzFloat) : Option AzInt := x.big.exponent?

/-- The precision of a finite nonzero value. -/
def precision? (x : AzFloat) : Option Nat := x.big.precision?

/-! ### Range fitting -/

/-- The largest finite value of precision `p` and the given sign:
`±(1 − 2^(−p)) · 2^maxExponent`. -/
def maxFiniteBig (s : Bool) (p : Nat) : AzBigExpFloat :=
  AzBigExpFloat.mkFinite s (AzInt.ofInt 1073741823) p (AzNat.ofNat (2 ^ p - 1))

/-- The smallest positive value `2^(minExponent − 1) = 2^(−2^30)`, at precision `p`, with the
given sign. -/
def minPositiveBig (s : Bool) (p : Nat) : AzBigExpFloat :=
  AzBigExpFloat.mkFinite s (AzInt.ofInt (-1073741823)) p 1

/-- Whether the overflow of a value with sign `s` goes to infinity in `mode` (otherwise it goes
to the largest finite value): away from zero, or `Nearest`. -/
def overflowsToInfinity (s : Bool) : RoundingMode → Bool
  | .Up | .Nearest => true
  | .Down => false
  | .Ceiling => s
  | .Floor => !s

/-- Whether the underflow of a value with sign `s` goes to the smallest positive value in a
directed `mode` (otherwise to zero): away from zero. -/
def underflowsAway (s : Bool) : RoundingMode → Bool
  | .Up => true
  | .Down | .Nearest => false
  | .Ceiling => s
  | .Floor => !s

/-- The comparison tag of a result of sign `s` that lies above (`up = true`) or below the exact
value's magnitude: for a positive value, moving away from zero is `.gt`. -/
def tagAway (s up : Bool) : Ordering :=
  if s == up then .gt else .lt

/-- Fit a correctly rounded unbounded-exponent result `r` (with its `Ordering` against the exact
value) into the range of `AzFloat`, following Malachite's overflow and underflow rules for
precision `p` and `mode`; a zero result gets the sign `zeroSign` (`true` for `+0`).

* exponent above `maxExponent`: `±∞` if `mode` rounds away from zero or is `Nearest`, else
  the largest finite value of precision `p`;
* exponent below `minExponent`: in a directed mode, the smallest positive value (away from
  zero) or `±0` (toward zero); in `Nearest`, the smallest positive value if
  `|r| > 2^(minExponent − 2)`, or if `|r| = 2^(minExponent − 2)` and the tag shows `|r|` below
  the exact magnitude (so the exact value is above the halfway point), and `±0` otherwise;
* anything else is kept, with its tag. -/
def fitRange (r : AzBigExpFloat × Ordering) (p : Nat) (mode : RoundingMode) (zeroSign : Bool) :
    AzFloat × Ordering :=
  match r.1 with
  | .finite s e q m v =>
    if h1 : e.compareInt64 1073741823 = .gt then
      if overflowsToInfinity s mode then (infinity s, tagAway s true)
      else
        (⟨maxFiniteBig s p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel)
          (by decide +kernel), fun h => nomatch h⟩, tagAway s false)
    else if h2 : e.compareInt64 (-1073741823) = .lt then
      let away : Bool := match mode with
        | .Nearest =>
          -- exponent `minExponent − 1`, and `|r| > 2^(minExponent − 2)` (not a power of two)
          -- or `|r| = 2^(minExponent − 2)` below the exact magnitude
          e.compareInt64 (-1073741824) == .eq && (!m.isPowerOfTwo || r.2 == tagAway s false)
        | _ => underflowsAway s mode
      if away = true then
        (⟨minPositiveBig s p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel)
          (by decide +kernel), fun h => nomatch h⟩, tagAway s true)
      else (zero s, tagAway s false)
    else (⟨.finite s e q m v, false, by simp [AzBigExpFloat.inRange, h1, h2],
      fun h => nomatch h⟩, r.2)
  | .zero => (zero zeroSign, r.2)
  | .nan => (nan, r.2)
  | .infinity s => (infinity s, r.2)

end AzFloat

end Azurite
