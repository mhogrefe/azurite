/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Prime.MillerRabin
public import Azurite.AzNat.JacobiSym
public import Azurite.AzNat.IsSquare
public import Azurite.AzNat.TestBit
public import Mathlib.Algebra.QuadraticAlgebra.Defs

@[expose] public section

/-!
# The Lucas probable prime test with Selfridge's parameters

Malachite's `is_lucas_probable_prime`:

* `D` is the first of `5, −7, 9, −11, …` (`selfridgeD k = (−1)^k (2k + 5)`) with Jacobi symbol
  `(D/n) = −1`; if an earlier `D` has `(D/n) = 0` while `n ∤ D`, `n` fails (`selfridgeQ`).
* `P = 1`, `Q = (1 − D)/4`, and `n` passes if `U_{n+1}(P, Q) ≡ 0 (mod n)`.
* `n ≤ 1` fails, an even `n` passes only for `n = 2`, a perfect square fails.

`U_{n+1}` is computed as the `ω`-coordinate of `ω^{n+1}` in `(ℤ/n)[ω]/(ω² − ω + Q)`
(`QuadraticAlgebra (AzZMod n) (−Q) 1`), by binary powering (`mPow`). Malachite computes the
equivalent condition `A V_m ≡ 2V_{m+1}` with `A = 1/Q − 2`, `m = (n + 1)/2`; the two agree because
`A V_m − 2V_{m+1} = −D Q^{−m−1} U_{n+1}` and `D`, `Q` are units mod `n`.

`isStrongProbablePrime n a` is Malachite's `is_strong_probable_prime` (the Miller–Rabin round
`millerRabinBase`). Correctness: `Equiv/Prime/LucasProbablePrime.lean`.
-/

namespace Azurite.AzNat

/-- Binary powering: `acc^(2^i) · z^(e mod 2^i)`, reading the bits `i − 1, …, 0` of `e`. -/
def mPowLoop {M : Type*} [Mul M] (z : M) (e : AzNat) : Nat → M → M
  | 0, acc => acc
  | i + 1, acc =>
    let acc2 := acc * acc
    mPowLoop z e i (if e.testBit i then acc2 * z else acc2)

/-- `z^e` by binary powering. -/
def mPow {M : Type*} [Monoid M] (z : M) (e : AzNat) : M := mPowLoop z e e.size 1

/-- `D_k = (−1)^k (2k + 5)`: `5, −7, 9, −11, …`. -/
def selfridgeD (k : Nat) : Int :=
  if k % 2 = 0 then ((2 * k + 5 : Nat) : Int) else -((2 * k + 5 : Nat) : Int)

/-- `d mod n` in `[0, n)` (Malachite's `d_mod_n`). -/
def intModAz (n : AzNat) (d : Int) : AzNat :=
  let r := ofNat d.natAbs % n
  if d < 0 ∧ r.limbs.size ≠ 0 then n - r else r

/-- Selfridge's search from `D_k`, with `fuel` steps: `some Q`, `Q = (1 − D)/4`, for the first `D`
with `(D/n) = −1`; `none` if an earlier `D` has `(D/n) = 0` with `n ∤ D`. -/
def selfridgeQ.go (n : AzNat) : Nat → Nat → Option Int
  | 0, _ => none
  | fuel + 1, k =>
    let d := selfridgeD k
    let r := intModAz n d
    let j := jacobi r n
    if j = -1 then some ((1 - d) / 4)
    else if j = 0 ∧ r.limbs.size ≠ 0 then none
    else selfridgeQ.go n fuel (k + 1)

/-- Selfridge's `Q` (Malachite's `selfridge_q`). The fuel `2^(size n + 2) ≥ 4n` covers every
residue class twice. -/
def selfridgeQ (n : AzNat) : Option Int := selfridgeQ.go n ((1 : Nat) <<< (n.size + 2)) 0

/-- **The Lucas probable prime test with Selfridge's parameters** (Malachite's
`is_lucas_probable_prime`). -/
def isLucasProbablePrime (n : AzNat) : Bool :=
  if h : 1 < n.toNat then
    if n.testBit 0 = false then n.toNat == 2
    else if isSquare n then false
    else
      match selfridgeQ n with
      | none => false
      | some Q =>
        haveI : NeZero n.toNat := ⟨by omega⟩
        let ω : QuadraticAlgebra (AzZMod n) (-(Q : AzZMod n)) 1 := ⟨0, 1⟩
        decide ((mPow ω (n + 1)).im = 0)
  else false

/-- **The strong probable prime test** to base `a` (Malachite's `is_strong_probable_prime`). -/
def isStrongProbablePrime (n a : AzNat) : Bool := millerRabinBase n a

end Azurite.AzNat
