/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Sqrt
public import Azurite.AzGaussianInt.Div
public import Azurite.AzGaussianInt.Pow
public import Azurite.AzNat.PerfectPower
public import Azurite.AzNat.Gcd
public import Azurite.AzNat.TrailingZeros
public import Azurite.AzInt.ShiftLeft
public import Azurite.AzInt.ShiftRight

@[expose] public section

/-!
# Roots of Gaussian integers

* `removeOnePlusI z` is `(x, e)` with `z = (1 + i)^e x` and `x` not divisible by `1 + i`; `(0, 0)` for `z = 0` (Malachite's
  `remove_one_plus_i`).
* `contentAndPrimitivePart z` is `(c, q)` with `z = c q`, where `c` is the greatest common divisor of the two parts
  (Malachite's `content_and_primitive_part`).
* `checkedRoot z n` is the principal `n`-th root of `z`, or `none` if `z` is not an `n`-th power (Malachite's `checked_root`).  A
  nonzero `z` has no `n`-th roots or `gcd(n, 4)` of them, and the principal one is the unique root for an odd `n`, the root
  with a positive real part (or the real part `0` and a positive imaginary part) for `n ≡ 2 (mod 4)`, and the root in
  canonical unit form if `4` divides `n`.  For `n = 0` the result is `none`.
* `checkedRoots z n` is the list of all `n`-th roots, in the order of `lexCompare` (Malachite's `checked_roots`).

For `n = 2^e m` with an odd `m`, the unique `m`-th root is found first (`oddRoot`): the factor `1 + i` is removed, and what remains
is split into its content `C` and its primitive part `Q`.  If `z = w^m`, then `C` is the `m`-th power of the content of the
corresponding part of `w`, and `Q = P^m` for its primitive part `P`, which is coprime to its conjugate, so that
`gcd(Q, N(P))` is `P` up to a unit.  The unit is found by comparing the `m`-th power with `z`.  Then square roots are taken
`e` times, keeping every root, since following only principal square roots can miss a root: `16 = (1 + i)^8`.

`Equiv/Root.lean` has the specifications.
-/

namespace Azurite.AzGaussianInt

/-- `1 + i`. -/
def onePlusI : AzGaussianInt := ⟨1, 1⟩

/-- The exponent of `2` in the greatest common divisor of two natural numbers that are not both `0`. -/
def commonTwos (a b : AzNat) : ℕ :=
  match a.trailingZeros, b.trailingZeros with
  | some s, some t => min s t
  | some s, none => s
  | none, some t => t
  | none, none => 0

/-- `(x, e)` with `z = (1 + i)^e x` and `x` not divisible by `1 + i`. -/
def removeOnePlusI (z : AzGaussianInt) : AzGaussianInt × ℕ :=
  if z = 0 then (0, 0)
  else
    let s := commonTwos z.re.abs z.im.abs
    -- `2^s = (1 + i)^(2s) i^(−s)`
    let y := mulIPow ⟨z.re >>> s, z.im >>> s⟩ (4 - s % 4)
    if y.re.abs.isOdd && y.im.abs.isOdd then (⟨(y.re + y.im) >>> 1, (y.im - y.re) >>> 1⟩, 2 * s + 1)
    else (y, 2 * s)

/-- The content, which is the greatest common divisor of the two parts, and the primitive part. -/
def contentAndPrimitivePart (z : AzGaussianInt) : AzNat × AzGaussianInt :=
  let g := AzNat.gcd z.re.abs z.im.abs
  if g = 0 then (0, 0) else (g, ⟨z.re.ediv g.toAzInt, z.im.ediv g.toAzInt⟩)

/-- `(1 + i)^e w`, from `(1 + i)² = 2i`. -/
def mulOnePlusIPow (w : AzGaussianInt) (e : ℕ) : AzGaussianInt :=
  let h := e / 2
  let u := mulIPow ⟨w.re <<< h, w.im <<< h⟩ h
  if e % 2 = 1 then ⟨u.re - u.im, u.re + u.im⟩ else u

/-- A `k`-th root of `z ≠ 0` up to a unit, for an odd `k`, if `z` is a `k`-th power. -/
def oddRootCandidate (z : AzGaussianInt) (k : ℕ) : Option AzGaussianInt :=
  let xe := removeOnePlusI z
  if xe.2 % k ≠ 0 then none
  else
    let cq := contentAndPrimitivePart xe.1
    match AzNat.kthRoot? cq.1 k, AzNat.kthRoot? (absSquared cq.2) k with
    | some wc, some pn =>
      let p := gcd cq.2 ⟨pn.toAzInt, 0⟩
      some (mulOnePlusIPow ⟨p.re * wc.toAzInt, p.im * wc.toAzInt⟩ (xe.2 / k))
    | _, _ => none

/-- The associate of `w` whose `k`-th power is `z`, for an odd `k`: `z = (i^j w)^k = i^(jk) w^k`, and `k` is its own inverse
modulo `4`. -/
def fixUnit (w z : AzGaussianInt) (k : ℕ) : Option AzGaussianInt :=
  ((List.range 4).find? fun j => mulIPow (w.pow k) j == z).map fun j => mulIPow w (j * k)

/-- The `k`-th root of `z ≠ 0` for an odd `k`, if there is one. -/
def oddRoot (z : AzGaussianInt) (k : ℕ) : Option AzGaussianInt :=
  (oddRootCandidate z k).bind fun w => fixUnit w z k

/-- All square roots of the numbers in a list. -/
def sqrtStep (l : List AzGaussianInt) : List AzGaussianInt :=
  (l.filterMap checkedSqrt).flatMap fun w => [-w, w]

/-- All `n`-th roots of `z ≠ 0`, for `n ≠ 0`. -/
def rootCandidates (z : AzGaussianInt) (n : ℕ) : List AzGaussianInt :=
  let e := (AzNat.ofNat n).trailingZeros.getD 0
  let m := n >>> e
  Nat.iterate sqrtStep e (if m = 1 then [z] else (oddRoot z m).toList)

/-- The principal `n`-th root of `z`, if `z` is an `n`-th power. -/
def checkedRoot (z : AzGaussianInt) (n : ℕ) : Option AzGaussianInt :=
  if n = 0 then none
  else if z = 0 then some 0
  else
    (rootCandidates z n).getLast?.map fun c =>
      if n % 2 = 1 then c
      else if n % 4 = 2 then
        (if AzInt.compare c.re 0 = .gt || (AzInt.compare c.re 0 = .eq && AzInt.compare c.im 0 = .gt) then c else -c)
      else canonicalizeUnit c

/-- Insert into a list that is strictly increasing in the order of `lexCompare`, unless the number is in the list. -/
def lexInsert (w : AzGaussianInt) : List AzGaussianInt → List AzGaussianInt
  | [] => [w]
  | x :: l => if w = x then x :: l else if lexLe w x then w :: x :: l else x :: lexInsert w l

/-- All `n`-th roots of `z`, in the order of `lexCompare`. -/
def checkedRoots (z : AzGaussianInt) (n : ℕ) : List AzGaussianInt :=
  if n = 0 then []
  else if z = 0 then [0]
  else (rootCandidates z n).foldr lexInsert []

end Azurite.AzGaussianInt
