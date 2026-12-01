/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.TrailingZeros
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.ShiftRight
public import Azurite.AzNat.Sub
public import Azurite.AzNat.Compare
public import Azurite.AzNat.Parity
public import Azurite.AzNat.ParseBase
public import Azurite.AzInt.Add
public import Azurite.AzInt.Sub
public import Azurite.AzInt.Mul
public import Azurite.AzInt.ShiftRight
public import Azurite.AzInt.Parity
public import Azurite.AzInt.Compare

@[expose] public section

namespace Azurite.AzInt

open Azurite (AzNat)

/-!
## Extended binary GCD (Bézout coefficients) — limb-level

Computes `gcd(a, b)` together with integer coefficients `s, t` such that
`s·a + t·b = gcd(a, b)` (the coefficients are signed, hence `AzInt`).  This is the quadratic
algorithm: `AzInt.egcd` (`ExtendedGcd.lean`) dispatches here for small operands and uses it as
the base case and fallback of the subquadratic extended half-binary GCD
(`ExtendedGcd/HalfBinary.lean`).

This is the **binary** extended GCD (HAC Algorithm 14.61), the extended analogue
of the subtractive binary GCD in `AzNat/Gcd.lean`: it uses only shifts (halving),
additions, subtractions and comparisons — **no `/` or `%`**.

The common power of two is factored out first (`k = min (v₂ a) (v₂ b)`), reducing
to `x = a / 2^k`, `y = b / 2^k` (not both even); the loop maintains
`A·x + B·y = u` and `C·x + D·y = v`, halving `u`/`v` to odd and subtracting the
smaller from the larger.  When `u` reaches `0`, `v` is `gcd(x, y)` and `(C, D)` are
its coefficients.  Since `x = a / 2^k`, `y = b / 2^k`, those same `(C, D)` satisfy
`C·a + D·b = 2^k · v = gcd(a, b)`.

The halving of `u` updates `(A, B)` by: if both even, halve directly; otherwise
`A ← (A + y) / 2`, `B ← (B − x) / 2` — both numerators are even (parity of `x`, `y`
and the invariant `A·x + B·y = u` with `u` even force it), and
`(A+y)/2·x + (B−x)/2·y = (A·x + B·y)/2 = u/2`, so the invariant is preserved.
-/

/-- Halve `u` until it is odd, updating Bézout coefficients `(A, B)` for the
reduced inputs `x, y` so that the invariant `A·x + B·y = u` is preserved.
`fuel` bounds the number of halvings (the bit length of `u` is safe). -/
def egcdMakeOdd (x y : AzNat) (fuel : Nat) (u : AzNat) (A B : AzInt) :
    AzNat × AzInt × AzInt :=
  match fuel with
  | 0 => (u, A, B)
  | fuel + 1 =>
    if u.isEven && !(u.limbs.size == 0) then
      let u' := u >>> 1
      let AB : AzInt × AzInt :=
        if A.isEven && B.isEven then (A >>> 1, B >>> 1)
        else ((A + AzInt.mkNorm true y) >>> 1, (B - AzInt.mkNorm true x) >>> 1)
      egcdMakeOdd x y fuel u' AB.1 AB.2
    else (u, A, B)

/-- The subtractive main loop.  Invariants: `A·x + B·y = u`, `C·x + D·y = v`.
Each iteration makes both `u` and `v` odd, then replaces the larger by the
difference (which becomes even, to be halved next iteration).  Terminates when
`u = 0`, returning `(v, C, D)` = `(gcd(x, y), coefficients of v)`. -/
def egcdLoop (x y : AzNat) (innerFuel : Nat) (fuel : Nat)
    (u v : AzNat) (A B C D : AzInt) : AzNat × AzInt × AzInt :=
  match fuel with
  | 0 => (v, C, D)
  | fuel + 1 =>
    let su := egcdMakeOdd x y innerFuel u A B
    let u := su.1; let A := su.2.1; let B := su.2.2
    let sv := egcdMakeOdd x y innerFuel v C D
    let v := sv.1; let C := sv.2.1; let D := sv.2.2
    if AzNat.compare u v = Ordering.lt then
      -- v ← v − u, C ← C − A, D ← D − B
      egcdLoop x y innerFuel fuel u (v - u) A B (C - A) (D - B)
    else
      -- u ≥ v: u ← u − v, A ← A − C, B ← B − D
      let u' := u - v
      if u'.limbs.size == 0 then (v, C, D)
      else egcdLoop x y innerFuel fuel u' v (A - C) (B - D) C D

/-- **Extended binary GCD.**  Returns `(g, s, t)` where `g = gcd(a, b)` and
`s·a + t·b = g` over `ℤ` (with `s, t : AzInt`). -/
def egcdBinary (a b : AzNat) : AzNat × AzInt × AzInt :=
  if a.limbs.size = 0 then (b, 0, 1)        -- 0·a + 1·b = b
  else if b.limbs.size = 0 then (a, 1, 0)   -- 1·a + 0·b = a
  else
    let k := min ((a.trailingZeros).getD 0) ((b.trailingZeros).getD 0)
    let x := a >>> k
    let y := b >>> k
    let fuel := 128 * (a.limbs.size + b.limbs.size) + 64
    let r := egcdLoop x y fuel fuel x y 1 0 0 1
    (r.1 <<< k, r.2.1, r.2.2)

end Azurite.AzInt

/-! ### Tests -/
