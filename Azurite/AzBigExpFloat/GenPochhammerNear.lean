/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PochhammerNear
public import Azurite.AzBigExpFloat.PsiCell
public import Azurite.AzBigExpFloat.Digamma
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## `Γ(x + y)/Γ(x)` close to a simple value, for a `y` that is not an integer

The paths for arguments at which Ziv's loop on two values of `ln Γ` needs about as many bits as
the exponents are large, in the form of `AzBigExpFloat/PochhammerNear.lean`:

* **a huge `x > 0`** (`genPochHuge?`): `Γ(x + y)/Γ(x) = x^y F`, where `F < 1` exactly for
  `0 < y < 1`, and `|ln F| ≤ 2|y|(|y| + 1)/x`;
* **a tiny `y`** (`genPochTinyY?`): the value is `e^(yθ)` with `θ` between the values of `ψ` at the
  ends of an interval without poles that contains `x` and `x + y`;
* **tiny `x` and `y`** (`genPochTiny?`): the value is `x/(x + y) · e^(−qy)` with `1/8 ≤ q ≤ 15/16`.

* **a tiny `y` and a much smaller `x`** (`genPochTinyX?`): the value is
  `(x/y) · 1/(1 + x/y) · e^(−qy)`.  For `x > 0` the last two factors are on the same side of `1`; for
  `x < 0` they are not, and the path needs one of `|x/y|` and `|y|` to dominate the other one.  (For
  `x < 0` and `|x|` close to `y²` the loop remains.)

The specifications are in `Equiv/GenPochhammerNear.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The positive part of an exponent. -/
def posExp (e : AzInt) : Nat := if e.sign then e.abs.toNat else 0

/-- **A huge `x > 0`.** -/
def genPochHuge? (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let ex := expOf x
  let k := posExp (expOf y)
  if ex.sign && !x.isNegative && decide (2 * k + 4 + p + nearGuard ≤ ex.abs.toNat) then
    firstSome? (fun P => nearFactor? (powEncl x y P) (lt y zero || lt one y)
      (ex.abs.toNat - (2 * k + 4)) P p mode) 3 (p + nearGuard)
  else none

/-- **A tiny `y`.** -/
def genPochTinyY? (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let ey := expOf y
  if !ey.sign && decide (p + nearGuard ≤ ey.abs.toNat) then
    let P := p + nearGuard + x.precision?.getD 1
    let ny := lt y zero
    let lo := if ny then (addPrecRound x y P .Floor).1 else x
    let hi := if ny then x else (addPrecRound x y P .Ceiling).1
    if sameCell lo hi then
      let l := (digammaPrecRound lo 64 .Floor).1
      let u := (digammaPrecRound hi 64 .Ceiling).1
      let pos := lt zero l
      let D := if pos then u else l
      if le l u && (pos || lt u zero) then
        let t := ey + expOf D + 1
        if !t.sign && decide (p + nearGuard ≤ t.abs.toNat) then
          nearFactor? (Encl.exact one) (pos != ny) t.abs.toNat (p + nearGuard) p mode
        else none
      else none
    else none
  else none

/-- Is `|x| < 2^(−4)`? -/
def isTiny4 (x : AzBigExpFloat) : Bool := lt x.abs (one <<< AzInt.ofInt (-4))

/-- **Tiny `x` and `y`.** -/
def genPochTiny? (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let ey := expOf y
  if !ey.sign && decide (p + nearGuard + 1 ≤ ey.abs.toNat) && isTiny4 x then
    firstSome? (fun P =>
      let lo := (addPrecRound x y P .Floor).1
      let hi := (addPrecRound x y P .Ceiling).1
      if isTiny4 lo && isTiny4 hi && (lt zero lo || lt hi zero) then
        let neg := lt hi zero
        let a := if neg then -hi else lo
        let b := if neg then -lo else hi
        nearSigned? (neg != lt x zero)
          ((divPrecRound x.abs b P .Floor).1, (divPrecRound x.abs a P .Ceiling).1)
          (lt y zero) (ey.abs.toNat - 1) P p mode
      else none) 2 (p + nearGuard)
  else none

/-- **A tiny `y` and a much smaller `x`.** -/
def genPochTinyX? (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let ey := expOf y
  let g := ey - expOf x
  let E := ey.abs.toNat
  let G := g.abs.toNat
  if !ey.sign && decide (p + nearGuard + 3 ≤ E) && g.sign && decide (p + nearGuard + 4 ≤ G)
      && (lt zero x || decide (E + 8 ≤ G) || decide (G + 8 ≤ E)) then
    let neg := lt x zero != lt y zero
    firstSome? (fun P => nearSigned? neg
      ((divPrecRound x.abs y.abs P .Floor).1, (divPrecRound x.abs y.abs P .Ceiling).1)
      (if E + 8 ≤ G then lt y zero else neg) (min E (G - 1) - 3) P p mode) 2 (p + nearGuard)
  else none

/-- The paths of this file, for finite nonzero `x`, `y`, `y` not an integer, away from the poles. -/
def genPochNear? (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  match genPochHuge? x y p mode with
  | some r => some r
  | none =>
    match genPochTinyX? x y p mode with
    | some r => some r
    | none =>
      match genPochTinyY? x y p mode with
      | some r => some r
      | none => genPochTiny? x y p mode

end Azurite.AzBigExpFloat
