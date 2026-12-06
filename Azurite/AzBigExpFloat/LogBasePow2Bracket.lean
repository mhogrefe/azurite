/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Log2Bracket

@[expose] public section

/-!
# The brackets of `log_{2^k} x` and `log_{2^k} q`

`divBracketByInt B k w` divides a bracket `B` of some value `L` by a nonzero integer `k`: the
ends are divided by the exact float `|k|` with directed rounding, and negated (and swapped) for
`k < 0`, giving a bracket of `L / k`.  `logBasePow2Approx x e k w` applies it to the bracket of
`log₂ x` (`log2Quotients` of `lnBracket`) for a positive finite float `x` of exponent `e`, and
`logBasePow2RatApprox q k w` to the bracket of `log₂ q` for a positive rational `q`, and
`logBasePow2P1Approx x k w` to the bracket of `log₂ (1 + x)` (the `lnP1` bracket) for `x > −1`.
-/

namespace Azurite.AzBigExpFloat

/-- A bracket of `L / k` from a bracket `B` of `L`, for `k ≠ 0`. -/
def divBracketByInt (B : AzBigExpFloat × AzBigExpFloat) (k : AzInt) (w : Nat) : Roundable × Roundable :=
  let K := ofAzNat k.abs
  let lo := (divPrecRound B.1 K w .Floor).1
  let hi := (divPrecRound B.2 K w .Ceiling).1
  if k.sign then (fun p mode => setPrecRound lo p mode, fun p mode => setPrecRound hi p mode)
  else (fun p mode => setPrecRound (-hi) p mode, fun p mode => setPrecRound (-lo) p mode)

/-- The bracket of `log_{2^k} x` at working precision `w`. -/
def logBasePow2Approx (x : AzBigExpFloat) (e k : AzInt) (w : Nat) : Roundable × Roundable :=
  divBracketByInt (log2Quotients (lnBracket x e w) w) k w

/-- The bracket of `log_{2^k} q` for a positive rational `q` at working precision `w`. -/
def logBasePow2RatApprox (q : AzRat) (k : AzInt) (w : Nat) : Roundable × Roundable :=
  divBracketByInt (log2Quotients (lnFloorBracket (ofAzRatRound q w .Floor).1 w) w) k w

/-- The bracket of `log_{2^k} (1 + x)` for a float `x > −1` at working precision `w`. -/
def logBasePow2P1Approx (x : AzBigExpFloat) (k : AzInt) (w : Nat) : Roundable × Roundable :=
  divBracketByInt (log2Quotients (lnP1BracketOf lnFloorBracket x w) w) k w

/-! ### The same with precomputed constants -/

/-- `logBasePow2Approx` with the constants `c`. -/
def logBasePow2ApproxWith (c : LnConsts) (x : AzBigExpFloat) (e k : AzInt) (w : Nat) :
    Roundable × Roundable :=
  divBracketByInt (log2QuotientsWith (c.ln2At w) (lnBracketWith c x e w) w) k w

/-- `logBasePow2RatApprox` with the constants `c`. -/
def logBasePow2RatApproxWith (c : LnConsts) (q : AzRat) (k : AzInt) (w : Nat) :
    Roundable × Roundable :=
  divBracketByInt
    (log2QuotientsWith (c.ln2At w) (lnFloorBracketWith c (ofAzRatRound q w .Floor).1 w) w) k w

/-- `logBasePow2P1Approx` with the constants `c`. -/
def logBasePow2P1ApproxWith (c : LnConsts) (x : AzBigExpFloat) (k : AzInt) (w : Nat) :
    Roundable × Roundable :=
  divBracketByInt
    (log2QuotientsWith (c.ln2At w) (lnP1BracketOf (lnFloorBracketWith c) x w) w) k w

end Azurite.AzBigExpFloat
