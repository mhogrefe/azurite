/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaNear
public import Azurite.AzBigExpFloat.PsiCell
public import Azurite.AzBigExpFloat.SumQuot
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## `B(a, b)` next to integer arguments

Next to an integer `a`, `B(a, b)` is close to an elementary function of `a` and `b`, which is often a short
number (`B(ε, b) ≈ 1/ε`, `B(1 + ε, ½) ≈ 2`), and Ziv's loop needs about as many bits as `a` is close to the
integer.  Two paths, in the form of `AzBigExpFloat/NearRound.lean`:

* **One argument next to an integer** (`betaNearOf`): `B(k + d, b) = c e^(d(θ₁ − θ₂))`, with `c` a product of
  factors `b + i` and factorials, `θ₁` close to `ψ(k)` (to `ψ(1 − k)` for `k ≤ 0`) and `θ₂` to `ψ(b + k)`.  The
  side is known when the enclosures of the two values of `ψ` are disjoint.
* **Both** (`betaNear2Of`): the first-order terms cancel, `B(k + x, l + y) = R(x, y) e^(−xyξ)` with a rational
  `R` and `½ ≤ ξ ≤ 3`.  `R` itself can be as close to a short number as `x` is small, and is taken with up to
  `4096` times the bits.

Where the leading term is itself next to a short number, on the other side, the size of the correction decides and not only
its side (`nearExp?`), as in `B(2 + 3u, 1 − u) = ½ (1 − 2u² + …)(1 + 3ξu² + …)`.

The specifications are in `Equiv/BetaNear.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The sign (`true`: negative) and the absolute value of an enclosure that does not contain `0`. -/
def signSplit (A : Encl) : Option (Bool × Encl) :=
  if lt zero A.1 then some (false, A) else if lt A.2 zero then some (true, Encl.neg A) else none

/-- The sign and the absolute value of `∏_{i<n} (x + o + i)`, for an `x` in `X`. -/
def linProd (P : Nat) (X : Encl) (o : AzInt) : Nat → Option (Bool × Encl)
  | 0 => some (false, Encl.exact one)
  | i + 1 =>
    match linProd P X o i, signSplit (Encl.add P X (Encl.exact (ofAzInt (o + AzInt.ofInt i)))) with
    | some (s, A), some (t, C) => some (s != t, Encl.mul P A C)
    | _, _ => none

/-- The sign, the numerator and the denominator of `Γ(x + o + k)/Γ(x + o)` for an integer `k`. -/
def shiftEncl (P : Nat) (X : Encl) (o k : AzInt) : Option (Bool × Encl × Encl) :=
  if k.sign then (linProd P X o k.abs.toNat).map fun r => (r.1, r.2, Encl.exact one)
  else (linProd P X (o + k) k.abs.toNat).map fun r => (r.1, Encl.exact one, r.2)

/-- **`B(k + d, b)`** for a tiny `d` of sign `s` with the enclosures `D P` of `|d|`, the enclosures `X P` of `b`, and
the sign and the enclosures of the leading term. -/
def betaNearOf (k : AzInt) (s : Bool) (D X : Nat → Encl) (lead : Nat → Option (Bool × Encl)) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  let E := nearE D
  let n := k.abs.toNat
  let pos := k.sign && decide (1 ≤ n)
  let m := if pos then n else n + 1
  if decide (n ≤ p + 64) && decide (3 * (m.log2 + 1) + 32 ≤ E) && decide (p + nearGuard ≤ E) then
    let M := ofAzNat (AzNat.ofNat m)
    let h := one <<< AzInt.ofInt (-30)
    let δ := one <<< AzInt.ofInt (-(E : Int))
    let T := Encl.add 128 (X 128) (Encl.exact (ofAzInt k))
    match psiOn (subPrecRound M h 128 .Floor).1 (addPrecRound M h 128 .Ceiling).1,
      psiOn (subPrecRound T.1 δ 128 .Floor).1 (addPrecRound T.2 δ 128 .Ceiling).1 with
    | some (l₁, u₁), some (l₂, u₂) =>
      let less := lt u₁ l₂
      if less || lt u₂ l₁ then
        let w := expOf (subPrecRound (if less then u₂ else u₁) (if less then l₁ else l₂) 64 .Ceiling).1
        let g := if w.sign then w.abs.toNat else 0
        let e := E - (g + 1)
        if p + nearGuard ≤ e then
          let Δ : Encl := if less then ((subPrecRound l₂ u₁ 128 .Floor).1, (subPrecRound u₂ l₁ 128 .Ceiling).1)
            else ((subPrecRound l₁ u₂ 128 .Floor).1, (subPrecRound u₁ l₂ 128 .Ceiling).1)
          firstSome? (fun P =>
            match lead P with
            | none => none
            | some (t, A) => orTry (nearSigned? t A (s == less) e P p mode) fun _ =>
              if lt zero Δ.1 then nearExp? t (s == less) A (Encl.mul P (D P) Δ) P p mode else none) 6 (p + nearGuard)
        else none
      else none
    | _, _ => none
  else none

/-- The enclosure of `ξ = π²/6` up to `4(|x| + |y|)`, from enclosures of `|x|` and `|y|`. -/
def xiEncl (X Y : Encl) : Encl :=
  let r := (addPrecRound X.2 Y.2 64 .Ceiling).1 <<< AzInt.ofInt 2
  let z := Encl.div 128 (Encl.mul 128 (Encl.pi 128) (Encl.pi 128)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))
  ((subPrecRound z.1 r 128 .Floor).1, (addPrecRound z.2 r 128 .Ceiling).1)

/-- **`B(k + x, l + y)`** for tiny `x`, `y` with the enclosures `D P`, `D' P` of `|x|`, `|y|`. -/
def betaNear2Of (s : Bool) (D : Nat → Encl) (t : Bool) (D' : Nat → Encl) (lead : Nat → Option (Bool × Encl)) (p : Nat)
    (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let E := nearE D
  let E' := nearE D'
  let e := E + E' - 3
  if decide (6 ≤ E) && decide (6 ≤ E') && decide (p + nearGuard ≤ e) then
    let Ξ := xiEncl (D 64) (D' 64)
    firstSome? (fun P =>
      match lead P with
      | none => none
      | some (r, A) => orTry (nearSigned? r A (s != t) e P p mode) fun _ =>
        if lt zero Ξ.1 then nearExp? r (s != t) A (Encl.mul P (Encl.mul P (D P) (D' P)) Ξ) P p mode else none) 6
      (p + nearGuard)
  else none

/-! ### The leading terms -/

/-- The leading term of `B(k + d, b)` for floats: `(k − 1)!` or `(−1)ⁿ/(n! d)`, over `Γ(b + k)/Γ(b)`. -/
def betaLead (k : AzInt) (d b : AzBigExpFloat) (P : Nat) : Option (Bool × Encl) :=
  let n := k.abs.toNat
  let pos := k.sign && decide (1 ≤ n)
  match shiftEncl P (Encl.exact b) 0 k with
  | none => none
  | some (t, N, C) =>
    let f := Encl.exact (ofAzNat (AzNat.factorial (if pos then n - 1 else n)))
    some (t != (!pos && (d.isNegative != (n % 2 == 1))),
      if pos then Encl.div P (Encl.mul P f C) N else Encl.div P C (Encl.mul P (Encl.mul P f (Encl.exact d.abs)) N))

/-- The leading term of `B(k + x, l + y)` for floats. -/
def betaLead2 (k l : AzInt) (x y : AzBigExpFloat) (P : Nat) : Option (Bool × Encl) :=
  if k.abs.toNat ≤ 64 ∧ l.abs.toNat ≤ 64 then
    match shiftEncl P (Encl.exact x) 1 (k - 1), shiftEncl P (Encl.exact y) 1 (l - 1),
      shiftEncl P (Encl.add P (Encl.exact x) (Encl.exact y)) 1 (k + l - 1) with
    | some (s₁, N₁, C₁), some (s₂, N₂, C₂), some (s₃, N₃, C₃) =>
      some ((s₁ != s₂) != s₃, Encl.div P (Encl.mul P (Encl.mul P N₁ N₂) C₃) (Encl.mul P (Encl.mul P C₁ C₂) N₃))
    | _, _, _ => none
  else none

/-- `∏_{i<n} (x + i)`. -/
def ratRising (x : AzRat) : Nat → AzRat
  | 0 => 1
  | i + 1 => ratRising x i * (x + (i : AzRat))

/-- `Γ(x + k)/Γ(x)` for an integer `k`. -/
def shiftRat (x : AzRat) (k : AzInt) : AzRat :=
  if k.sign then ratRising x k.abs.toNat else (ratRising (x + k.toAzRat) k.abs.toNat)⁻¹

/-- The sign and the enclosure of a rational. -/
def ratSigned (q : AzRat) (P : Nat) : Option (Bool × Encl) := some (!q.sign, ratNearEncl (ratAbsVal q) P)

/-- The leading term of `B(k + d, b)` for rationals, formed exactly. -/
def betaRatLead (k : AzInt) (d b : AzRat) (P : Nat) : Option (Bool × Encl) :=
  let n := k.abs.toNat
  let q := (shiftRat b k)⁻¹
  ratSigned (if k.sign && decide (1 ≤ n) then (AzNat.factorial (n - 1)).toAzRat * q
    else (if n % 2 = 1 then -1 else 1) * ((AzNat.factorial n).toAzRat * d)⁻¹ * q) P

/-- The leading term of `B(k + x, l + y)` for rationals, formed exactly. -/
def betaRatLead2 (k l : AzInt) (x y : AzRat) (P : Nat) : Option (Bool × Encl) :=
  ratSigned (shiftRat (x + 1) (k - 1) * shiftRat (y + 1) (l - 1) * (shiftRat (x + y + 1) (k + l - 1))⁻¹) P

/-- `x = k + d` with a tiny `d`: `k = 0` for a tiny `x`, otherwise `intSplit?`. -/
def nearSplit? (x : AzBigExpFloat) (p : Nat) : Option (AzInt × AzBigExpFloat) :=
  if !(expOf x).sign && decide (p + nearGuard ≤ (expOf x).abs.toNat) then
    (if x.isZero then none else some (0, x))
  else intSplit? x p

/-- Is the exponent of `x ≠ 0` at most `−6`? -/
def isTiny6 (x : AzBigExpFloat) : Bool := !(expOf x).sign && decide (6 ≤ (expOf x).abs.toNat)

/-- The end `1/x + 1/y − c (x + y)` of the bracket of `betaPoles?`, `c = 2^j`, as one quotient of exact sums over `|xy|`. -/
def betaPolesEnd (x y : AzBigExpFloat) (j : Int) : Roundable :=
  let n := (exactMul x y).abs
  let m := -(n <<< AzInt.ofInt j)
  let neg := lt (exactMul x y) zero
  fun P M => sumQuotPrecRound [if neg then -x else x, if neg then -y else y, exactMul x m, exactMul y m] [n] P M

/-- **`B(x, y)` for two tiny arguments** of any exponents, `x + y ≠ 0`: `B(x, y) = (1/x + 1/y) e^(−xyξ)` with `ξ` next to `π²/6`, so it lies
between `1/x + 1/y − 4(x + y)` and `1/x + 1/y − (x + y)/4`.  The sum `x + y` is not formed: it can have more bits than there is memory for, and
Ziv's loop would need as many. -/
def betaPoles? (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if isTiny6 x && isTiny6 y then
    let l := betaPolesEnd x y 2
    let u := betaPolesEnd x y (-2)
    if lt x (-y) then roundingPossible u l p mode else roundingPossible l u p mode
  else none

/-- `B(a, b)` for floats, one or both of them next to an integer. -/
def betaNear? (a b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  orTry (betaPoles? a b p mode) fun _ => match nearSplit? a p, nearSplit? b p with
  | none, none => none
  | some (k, d), none => betaNearOf k d.isNegative (fun _ => Encl.exact d.abs) (fun _ => Encl.exact b) (betaLead k d b) p mode
  | none, some (l, e) => betaNearOf l e.isNegative (fun _ => Encl.exact e.abs) (fun _ => Encl.exact a) (betaLead l e a) p mode
  | some (k, d), some (l, e) =>
    -- a long argument is split even if it is not close to the integer
    orTry (betaNear2Of d.isNegative (fun _ => Encl.exact d.abs) e.isNegative (fun _ => Encl.exact e.abs) (betaLead2 k l d e) p mode)
      fun _ =>
        orTry (betaNearOf k d.isNegative (fun _ => Encl.exact d.abs) (fun _ => Encl.exact b) (betaLead k d b) p mode) fun _ =>
          betaNearOf l e.isNegative (fun _ => Encl.exact e.abs) (fun _ => Encl.exact a) (betaLead l e a) p mode

/-- Are the products of the leading terms at the integer `k` short enough? -/
def betaRatShort (k : AzInt) (a b : AzRat) : Bool :=
  decide (k.abs.toNat ≤ 4096)
    && decide ((k.abs.toNat + 2) * (a.num.size + a.den.size + b.num.size + b.den.size) ≤ 2 ^ 20)

/-- `B(a, b)` for a rational `a` next to an integer. -/
def betaRatNear1? (a b : AzRat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (ratSplit? a p).bind fun kd =>
    if betaRatShort kd.1 a b then
      betaNearOf kd.1 (!kd.2.sign) (ratAbsEncl kd.2) (lnGammaRatEncl b) (betaRatLead kd.1 kd.2 b) p mode
    else none

/-- `B(a, b)` for two rationals next to integers. -/
def betaRatNear2? (a b : AzRat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (ratSplit? a p).bind fun kd => (ratSplit? b p).bind fun le =>
    if betaRatShort kd.1 a b && betaRatShort le.1 a b then
      betaNear2Of (!kd.2.sign) (ratAbsEncl kd.2) (!le.2.sign) (ratAbsEncl le.2) (betaRatLead2 kd.1 le.1 kd.2 le.2) p mode
    else none

/-- `B(a, b)` for rationals, one or both of them next to an integer. -/
def betaRatNear? (a b : AzRat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  orTry (betaRatNear2? a b p mode) fun _ => orTry (betaRatNear1? a b p mode) fun _ => betaRatNear1? b a p mode

end Azurite.AzBigExpFloat
