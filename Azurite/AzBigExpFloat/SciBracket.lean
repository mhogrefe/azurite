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
`10^|e|`: the power is bracketed by `pow10Bracket` (repeated squaring with every product
rounded down, or every product rounded up, and a directed reciprocal for `e < 0`: `O(log |e|)`
products at precision `w`), and the product with `n` is rounded down and up.  `sciApprox`
presents the bracket of `± n · 10^e` to Ziv's loop.  Used to read a decimal with a large exponent
(`ofSciBigRound`) and by the decimal writer (`absScaleBracket`).  The enclosures, their widths
and the termination certificate are in `Equiv/SciBracket.lean`.

(2026-12-13: the power was `powIntLimPrecRound`, a correctly rounded `10^e` through `exp ∘ ln`,
about 13 ms at 56 bits for `|e| ≈ 30000`, which made printing a float with a large exponent
take half a second.)
-/

namespace Azurite.AzBigExpFloat

/-- `10^n` by repeated squaring at precision `w`, every product rounded with `mode` (`Floor`
gives a lower bound, `Ceiling` an upper one), for `n < 2^fuel`. -/
def pow10DirAux (w : Nat) (mode : RoundingMode) : Nat → AzNat → AzBigExpFloat
  | 0, _ => one
  | fuel + 1, n =>
    if n = 0 then one
    else
      let h := pow10DirAux w mode fuel (n.shiftRight 1)
      let s := (mulPrecRound h h w mode).1
      if n.isOdd then (mulPrecRound s (ofAzNat (AzNat.ofNat 10)) w mode).1 else s

/-- `10^n` by repeated squaring at precision `w`, every product rounded with `mode`. -/
def pow10Dir (w : Nat) (mode : RoundingMode) (n : AzNat) : AzBigExpFloat :=
  pow10DirAux w mode n.size n

/-- A bracket of `10^e` at working precision `max w 2`, with `O(log |e|)` products: the directed
powers `pow10Dir` for `e ≥ 0`, their directed reciprocals for `e < 0`. -/
def pow10Bracket (e : AzInt) (w : Nat) : AzBigExpFloat × AzBigExpFloat :=
  let v := max w 2
  if e.sign then (pow10Dir v .Floor e.abs, pow10Dir v .Ceiling e.abs)
  else ((divPrecRound one (pow10Dir v .Ceiling e.abs) v .Floor).1,
    (divPrecRound one (pow10Dir v .Floor e.abs) v .Ceiling).1)

/-- A bracket of `n · 10^e` at working precision `w`: `⌊n · l⌋` and `⌈n · h⌉` for the bracket
`(l, h)` of `10^e` from `pow10Bracket` (which never forms `10^|e|`). -/
def sciBracket (n : AzNat) (e : AzInt) (w : Nat) : AzBigExpFloat × AzBigExpFloat :=
  let t := pow10Bracket e w
  ((mulPrecRound (ofAzNat n) t.1 w .Floor).1, (mulPrecRound (ofAzNat n) t.2 w .Ceiling).1)

/-- The ends of the bracket of `± n · 10^e` for Ziv's loop. -/
def sciApprox (nonneg : Bool) (n : AzNat) (e : AzInt) (w : Nat) : Roundable × Roundable :=
  let b := sciBracket n e w
  if nonneg then (fun p m => setPrecRound b.1 p m, fun p m => setPrecRound b.2 p m)
  else (fun p m => setPrecRound (-b.2) p m, fun p m => setPrecRound (-b.1) p m)

end Azurite.AzBigExpFloat
