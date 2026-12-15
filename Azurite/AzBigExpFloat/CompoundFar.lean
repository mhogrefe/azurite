/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Pow

@[expose] public section

/-!
# A bracket of `(1 + x)^n` for a huge positive `x`

`compoundPrecRound` used to form the exact `1 + x`, whose length grows with the exponent of `x`
(a float `x ≈ 2^(10^19)` exhausted memory under Malachite's oracle, 2026-12-13). For a positive
`x` far above its own precision, `compoundFarBracket x n w` brackets `(1 + x)^n` instead: `1 + x`
is rounded down and up at working precision `max(w, 2)` by `addPrecRound` (whose far case never
forms the long sum), and the end that bounds `(1 + x)^n` from below (above) is raised to the
power `n` rounded down (up). `compoundFarApprox` presents the bracket to Ziv's loop (that of
`−(1 + x)^n` for `n < 0`). The
enclosure, its width and the termination certificate (`1 + x` is then an odd integer above
`2^(p+1)`, so `(1 + x)^n` is never a rounding boundary) are in `Equiv/CompoundFar.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- A bracket of `(1 + x)^n` at working precision `max w 2`, from `1 + x` rounded down and up. -/
def compoundFarBracket (x : AzBigExpFloat) (n : AzInt) (w : Nat) :
    AzBigExpFloat × AzBigExpFloat :=
  let v := max w 2
  let zl := (addPrecRound one x v .Floor).1
  let zh := (addPrecRound one x v .Ceiling).1
  if n.sign then ((powIntLimPrecRound zl n v .Floor).1, (powIntLimPrecRound zh n v .Ceiling).1)
  else ((powIntLimPrecRound zh n v .Floor).1, (powIntLimPrecRound zl n v .Ceiling).1)

/-- The ends of `compoundFarBracket` for Ziv's loop, negated and swapped for `n < 0`: the loop
then runs on `−(1 + x)^n` (with the mode negated). For `x = 2^E` and `n < 0` the upper end
`⌈2^(nE)⌉` is exact, a rounding boundary exponentially close to the value, and `roundingPossible`
works on `(l, h]`; negated, it becomes the excluded lower end. -/
def compoundFarApprox (x : AzBigExpFloat) (n : AzInt) (w : Nat) : Roundable × Roundable :=
  let b := compoundFarBracket x n w
  if n.sign then (fun p m => setPrecRound b.1 p m, fun p m => setPrecRound b.2 p m)
  else (fun p m => setPrecRound (-b.2) p m, fun p m => setPrecRound (-b.1) p m)

end Azurite.AzBigExpFloat
