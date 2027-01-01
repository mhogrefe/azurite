/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.NearRound
public import Azurite.AzBigExpFloat.GammaRatBracket
public import Azurite.AzNat.Combinatorics.Factorial
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## `Γ`, `1/Γ` and `ψ` next to an integer

For `x = k + d`, `k` an integer and `d` tiny, the values are close to a simple one:

* `Γ(k + d) ≈ (k − 1)!` for `k ≥ 1`, and `Γ(d − n) ≈ (−1)ⁿ/(n! d)` for `n ≥ 1`; `1/Γ` likewise;
* `ψ(d − n) ≈ −1/d` for `n ≥ 1`

(`k = 0` has its own paths: `gammaTiny?`, `digammaTiny?`).  When the simple value is a short number,
Ziv's loop needs about as many bits as `d` is small to see on which side of it the value lies —
at every pole for `1/Γ` and `ψ` at `d = ±2^(−K)`, at `−1`, `−2` and the positive integers for `Γ`.
The side is known (`Equiv/GammaNearReal.lean`), and one rounding test answers (`nearSigned?`).

The functions ending in `Of` take `k`, the sign of `d`, enclosures `D P` of `|d|` and enclosures `L P` of the absolute
value of the simple one; they serve floats (`intSplit?`) and rationals (`ratSplit?`).  For a rational the simple value
is formed exactly and rounded once: with `d = 1/(3 · 2^K)`, `1/d` is a short number, which enclosures of `d` do not show.  The specifications are in `Equiv/GammaNear.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `x = k + d`, for an `x` with enough bits to be next to an integer (and below `2^64`): `k` and
`d ≠ 0`. -/
def intSplit? (x : AzBigExpFloat) (p : Nat) : Option (AzInt × AzBigExpFloat) :=
  let q := x.precision?.getD 1
  if (expOf x).sign && decide ((expOf x).abs.toNat ≤ 64) && decide (p + nearGuard ≤ q) then
    let k₀ := truncToAzInt x
    let f := (subPrecRound x (ofAzInt k₀) 64 .Nearest).1
    let h := one <<< AzInt.ofInt (-1)
    let k := if lt h f then k₀ + 1 else if lt f (-h) then k₀ - 1 else k₀
    let r := subPrecRound x (ofAzInt k) (q + 1) .Nearest
    if decide (r.2 = .eq) && !r.1.isZero && r.1.isFinite then some (k, r.1) else none
  else none

/-- The same for a rational. -/
def ratSplit? (x : AzRat) (p : Nat) : Option (AzInt × AzRat) :=
  if p + nearGuard ≤ x.den.size then
    let k := (x.round .Nearest).1
    let d := x - k.toAzRat
    if d.num ≠ 0 ∧ k.abs.size ≤ 64 then some (k, d) else none
  else none

/-- An `E` with `|d| < 2^(−E)`, or `0`. -/
def nearE (D : Nat → Encl) : Nat :=
  let e := expOf (D 64).2
  if e.sign then 0 else e.abs.toNat

/-- **`Γ` or `1/Γ` next to the integer `k ≠ 0`.** -/
def gammaNearOf (recip : Bool) (k : AzInt) (s : Bool) (D L : Nat → Encl) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  let E := nearE D
  let n := k.abs.toNat
  let b := n.log2 + 4
  if decide (1 ≤ n) && decide (n ≤ p + 64) && decide (b + p + nearGuard ≤ E) then
    if k.sign then
      let f := Encl.exact (ofAzNat (AzNat.factorial (n - 1)))
      firstSome? (fun P => nearFactor? (if recip then Encl.div P (Encl.exact one) f else f)
        (((!s) == decide (2 ≤ n)) != recip) (E - b) P p mode) 1 (p + nearGuard)
    else
      firstSome? (fun P => nearSigned? (s != (n % 2 == 1)) (L P) ((!s) != recip) (E - b) P p mode) 3
        (p + nearGuard)
  else none

/-- **`ψ` next to the pole `k < 0`.** -/
def digammaNearOf (k : AzInt) (s : Bool) (D L : Nat → Encl) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  let E := nearE D
  let n := k.abs.toNat
  let b := n.log2 + 4
  if !k.sign && decide (1 ≤ n) && decide (b + p + nearGuard ≤ E) then
    firstSome? (fun P => nearSigned? (!s) (L P) s (E - b) P p mode) 3
      (p + nearGuard)
  else none

/-- The enclosure of `1/(n! a)`, or of `n! a` (`recip`), for a float `a > 0`. -/
def gammaLead (recip : Bool) (n : Nat) (a : AzBigExpFloat) (P : Nat) : Encl :=
  let C := Encl.mul P (Encl.exact (ofAzNat (AzNat.factorial n))) (Encl.exact a)
  if recip then C else Encl.div P (Encl.exact one) C

/-- The two roundings of a rational at `P` bits, a point where it fits. -/
def ratNearEncl (q : AzRat) (P : Nat) : Encl := ((ofAzRatRound q P .Floor).1, (ofAzRatRound q P .Ceiling).1)

/-- `|d|`. -/
def ratAbsVal (d : AzRat) : AzRat := if d.sign then d else -d

/-- `gammaLead` for a rational. -/
def gammaRatLead (recip : Bool) (n : Nat) (d : AzRat) (P : Nat) : Encl :=
  let q := (AzNat.factorial n).toAzRat * ratAbsVal d
  ratNearEncl (if recip then q else q⁻¹) P

/-- `Γ(x)` or `1/Γ(x)` for a float `x` next to an integer. -/
def gammaNear? (recip : Bool) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  (intSplit? x p).bind fun kd =>
    gammaNearOf recip kd.1 kd.2.isNegative (fun _ => Encl.exact kd.2.abs)
      (gammaLead recip kd.1.abs.toNat kd.2.abs) p mode

/-- `ψ(x)` for a float `x` next to a negative integer. -/
def digammaNear? (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (intSplit? x p).bind fun kd =>
    digammaNearOf kd.1 kd.2.isNegative (fun _ => Encl.exact kd.2.abs)
      (fun P => Encl.div P (Encl.exact one) (Encl.exact kd.2.abs)) p mode

/-- The enclosures of `|d|` for a rational `d`. -/
def ratAbsEncl (d : AzRat) (P : Nat) : Encl := lnGammaRatEncl (ratAbsVal d) P

/-- `Γ(x)` or `1/Γ(x)` for a rational `x` next to an integer. -/
def gammaRatNear? (recip : Bool) (x : AzRat) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  (ratSplit? x p).bind fun kd => gammaNearOf recip kd.1 (!kd.2.sign) (ratAbsEncl kd.2)
    (gammaRatLead recip kd.1.abs.toNat kd.2) p mode

/-- `ψ(x)` for a rational `x` next to a negative integer. -/
def digammaRatNear? (x : AzRat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (ratSplit? x p).bind fun kd => digammaNearOf kd.1 (!kd.2.sign) (ratAbsEncl kd.2)
    (fun P => ratNearEncl (ratAbsVal kd.2)⁻¹ P) p mode

end Azurite.AzBigExpFloat
