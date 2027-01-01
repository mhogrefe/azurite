/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Basic
public import Azurite.AzComplexBigExpFloat.ToString

@[expose] public section

/-!
# Decimal strings of `AzComplexFloat`

Malachite's format (`AzComplexBigExpFloat/ToString.lean`): a part that is a positive zero is left out,
and a negative zero is always written, so that the signs of zeros survive: `1.5`, `1.5-0.0i`.
-/

namespace Azurite.AzComplexFloat

/-- The shortest decimals of the two parts that read back to them. -/
def toDecimalString (z : AzComplexFloat) : String :=
  AzComplexBigExpFloat.joinParts z.re.toDecimalString z.im.toDecimalString
    (z.re.isZero && !z.re.negZero) (z.im.isZero && !z.im.negZero) (!z.im.isFinite)

instance : ToString AzComplexFloat := ⟨toDecimalString⟩

/-- Read a complex decimal, the parts rounded independently, with the two comparisons. -/
def ofDecimalStringRound (s : String) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Option Rounded :=
  let (a, b) := AzComplexBigExpFloat.splitParts s
  (AzFloat.ofDecimalStringRound a pRe mRe).bind fun x =>
    (AzFloat.ofDecimalStringRound b pIm mIm).map fun y => pair x y

/-- Read a complex decimal, rounding both parts to nearest at precision `p`. -/
def ofDecimalString (s : String) (p : Nat) : Option AzComplexFloat :=
  (ofDecimalStringRound s p p .Nearest .Nearest).map (·.1)

end Azurite.AzComplexFloat
