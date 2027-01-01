/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Basic
public import Azurite.AzBigExpFloat.Constants
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
public import Azurite.Algorithm.Named

@[expose] public section

/-!
# `AzComplexBigExpFloat`: complex floating-point numbers with unbounded exponents

Malachite's `ComplexBigExponentFloat`: a complex number in rectangular form, a pair of
`AzBigExpFloat`s.  (`AzComplexFloat`, Malachite's `ComplexFloat`, is a pair of `AzFloat`s.)  The two components are
independent floats (each with its own precision, each possibly `NaN` or `±∞`).  As in Annex G of
the C99 standard, a number with an infinite component is an infinity, even if the other component is
`NaN`.

This file holds the type, the constants and the exact operations (negation, conjugation).
The rounded arithmetic is in `AzComplexBigExpFloat/Arith.lean`, with the convention of the real
floats: every function takes a pair of precisions and a pair of rounding modes (for the real and
the imaginary part, as in MPC and rug), and returns the result with two `Ordering`s comparing the real
and the imaginary part with the exact ones.  Each component is correctly rounded
(`AzComplexBigExpFloat/Equiv/Arith.lean`).
-/

namespace Azurite

/-- An arbitrary-precision complex floating-point number `re + im·i`. -/
structure AzComplexBigExpFloat where
  /-- The real part. -/
  re : AzBigExpFloat
  /-- The imaginary part. -/
  im : AzBigExpFloat
  deriving DecidableEq

/-- Malachite's `Named`. -/
instance : Named AzComplexBigExpFloat := ⟨"AzComplexBigExpFloat"⟩

namespace AzComplexBigExpFloat

/-- A real float as a complex one (imaginary part `0`). -/
def ofFloat (x : AzBigExpFloat) : AzComplexBigExpFloat := ⟨x, AzBigExpFloat.zero⟩

/-- `0`. -/
def zero : AzComplexBigExpFloat := ⟨AzBigExpFloat.zero, AzBigExpFloat.zero⟩

/-- `1`. -/
def one : AzComplexBigExpFloat := ⟨AzBigExpFloat.one, AzBigExpFloat.zero⟩

/-- The imaginary unit `i`. -/
def i : AzComplexBigExpFloat := ⟨AzBigExpFloat.zero, AzBigExpFloat.one⟩

/-- `NaN` in both components. -/
def nan : AzComplexBigExpFloat := ⟨AzBigExpFloat.nan, AzBigExpFloat.nan⟩

instance : Inhabited AzComplexBigExpFloat := ⟨zero⟩

/-- Are both components finite? -/
def isFinite (z : AzComplexBigExpFloat) : Bool := z.re.isFinite && z.im.isFinite

/-- Is a component infinite?  Such a number is an infinity even if its other component is `NaN`
(Annex G of the C99 standard). -/
def isInfinite (z : AzComplexBigExpFloat) : Bool := z.re.isInfinite || z.im.isInfinite

/-- Is a component `NaN`? -/
def isNaN (z : AzComplexBigExpFloat) : Bool := z.re.isNaN || z.im.isNaN

/-- Is the number `0`? -/
def isZero (z : AzComplexBigExpFloat) : Bool :=
  decide (z.re = AzBigExpFloat.zero ∧ z.im = AzBigExpFloat.zero)

/-- Negation (exact). -/
def neg (z : AzComplexBigExpFloat) : AzComplexBigExpFloat := ⟨-z.re, -z.im⟩

instance : Neg AzComplexBigExpFloat := ⟨neg⟩

/-- Complex conjugation (exact). -/
def conj (z : AzComplexBigExpFloat) : AzComplexBigExpFloat := ⟨z.re, -z.im⟩

end AzComplexBigExpFloat

end Azurite
