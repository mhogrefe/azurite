/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.DigitConstantsBracket

@[expose] public section

/-!
# The constants of Liouville, Champernowne, and Copeland and Erdős

For a base `b ≥ 2`, a `UInt64`:

* `liouvilleConstantBasePrecRound b`: **Liouville's constant** `Σ_{n ≥ 1} b^(−n!)`, whose digits in base `b` are `1` at the positions `1, 2, 6, 24, …`
  and `0` elsewhere;
* `champernowneConstantBasePrecRound b`: **Champernowne's constant**, the digits of `1, 2, 3, …` in base `b` one after the other;
* `copelandErdosConstantBasePrecRound b`: **the Copeland–Erdős constant**, the same for the primes `2, 3, 5, 7, …`.

`liouvilleConstantPrecRound`, `champernowneConstantPrecRound` and `copelandErdosConstantPrecRound` are the classical constants, for `b = 10`:
`0.110001000000000000000001…`, `0.123456789101112…` and `0.235711131719…`.  For a base below `2`, and at precision `0`, the result is `NaN`.

The brackets are in `DigitConstantsBracket.lean`.  The constants are irrational (`Theory/DigitConstants.lean`), so the loops end without fuel, and the
results are never exact.  `Equiv/DigitConstants.lean` has the specifications.
-/

namespace Azurite.AzBigExpFloat

/-- **Liouville's constant** in base `b`, rounded to precision `p` with `mode`, and the comparison with the exact value (`NaN` for `b < 2` or `p = 0`). -/
def liouvilleConstantBasePrecRound (b : UInt64) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : p = 0 ∨ b.toNat < 2 then (nan, .eq)
  else
    haveI : NeZero p := ⟨fun h' => h (Or.inl h')⟩
    fracLoop (liouvilleFrac b) ⟨_, liouvilleFrac_data (not_lt.mp fun h' => h (Or.inr h'))⟩ p mode

/-- Liouville's constant in base `b`, rounded to nearest at precision `p`. -/
def liouvilleConstantBase (b : UInt64) (p : Nat) : AzBigExpFloat := (liouvilleConstantBasePrecRound b p .Nearest).1

/-- **Liouville's constant** `0.110001000000000000000001…`, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def liouvilleConstantPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering := liouvilleConstantBasePrecRound 10 p mode

/-- Liouville's constant, rounded to nearest at precision `p`. -/
def liouvilleConstant (p : Nat) : AzBigExpFloat := (liouvilleConstantPrecRound p .Nearest).1

/-- **Champernowne's constant** in base `b`, rounded to precision `p` with `mode`, and the comparison with the exact value (`NaN` for `b < 2` or `p = 0`). -/
def champernowneConstantBasePrecRound (b : UInt64) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : p = 0 ∨ b.toNat < 2 then (nan, .eq)
  else
    haveI : NeZero p := ⟨fun h' => h (Or.inl h')⟩
    fracLoop (champernowneFrac b) ⟨_, champernowneFrac_data (not_lt.mp fun h' => h (Or.inr h'))⟩ p mode

/-- Champernowne's constant in base `b`, rounded to nearest at precision `p`. -/
def champernowneConstantBase (b : UInt64) (p : Nat) : AzBigExpFloat := (champernowneConstantBasePrecRound b p .Nearest).1

/-- **Champernowne's constant** `0.123456789101112…`, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def champernowneConstantPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering := champernowneConstantBasePrecRound 10 p mode

/-- Champernowne's constant, rounded to nearest at precision `p`. -/
def champernowneConstant (p : Nat) : AzBigExpFloat := (champernowneConstantPrecRound p .Nearest).1

/-- **The Copeland–Erdős constant** in base `b`, rounded to precision `p` with `mode`, and the comparison with the exact value (`NaN` for `b < 2` or `p = 0`). -/
def copelandErdosConstantBasePrecRound (b : UInt64) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : p = 0 ∨ b.toNat < 2 then (nan, .eq)
  else
    haveI : NeZero p := ⟨fun h' => h (Or.inl h')⟩
    fracLoop (copelandErdosFrac b) ⟨_, copelandErdosFrac_data (not_lt.mp fun h' => h (Or.inr h'))⟩ p mode

/-- The Copeland–Erdős constant in base `b`, rounded to nearest at precision `p`. -/
def copelandErdosConstantBase (b : UInt64) (p : Nat) : AzBigExpFloat := (copelandErdosConstantBasePrecRound b p .Nearest).1

/-- **The Copeland–Erdős constant** `0.235711131719…`, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def copelandErdosConstantPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering := copelandErdosConstantBasePrecRound 10 p mode

/-- The Copeland–Erdős constant, rounded to nearest at precision `p`. -/
def copelandErdosConstant (p : Nat) : AzBigExpFloat := (copelandErdosConstantPrecRound p .Nearest).1

end Azurite.AzBigExpFloat
