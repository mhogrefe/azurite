/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzBigExpFloat.Pow

@[expose] public section

/-!
# A bracket of `n · 10^e`

`sciBracket n e w` encloses `n · 10^e` between two floats of precision `w` without forming
`10^|e|`: the power is rounded down and up by `powIntLimPrecRound`, and so is the product.
`sciApprox` presents the bracket of `± n · 10^e` to Ziv's loop.  Used to read a decimal with a
large exponent (`ofSciBigRound`).  The enclosure, its width and the termination certificate are
in `Equiv/SciBracket.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- A bracket of `n · 10^e` at working precision `w`: `⌊n · ⌊10^e⌋⌋` and `⌈n · ⌈10^e⌉⌉`, the
inner roundings by `powIntLimPrecRound` (which never forms `10^|e|` for a huge `e`). -/
def sciBracket (n : AzNat) (e : AzInt) (w : Nat) : AzBigExpFloat × AzBigExpFloat :=
  let ten := ofAzNat (AzNat.ofNat 10)
  ((mulPrecRound (ofAzNat n) (powIntLimPrecRound ten e w .Floor).1 w .Floor).1,
    (mulPrecRound (ofAzNat n) (powIntLimPrecRound ten e w .Ceiling).1 w .Ceiling).1)

/-- The ends of the bracket of `± n · 10^e` for Ziv's loop. -/
def sciApprox (nonneg : Bool) (n : AzNat) (e : AzInt) (w : Nat) : Roundable × Roundable :=
  let b := sciBracket n e w
  if nonneg then (fun p m => setPrecRound b.1 p m, fun p m => setPrecRound b.2 p m)
  else (fun p m => setPrecRound (-b.2) p m, fun p m => setPrecRound (-b.1) p m)

end Azurite.AzBigExpFloat
