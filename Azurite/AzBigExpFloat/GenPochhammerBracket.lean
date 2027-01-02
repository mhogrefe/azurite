/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Pochhammer
public import Azurite.AzBigExpFloat.BetaBracket
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The brackets of the generalized Pochhammer symbol

The pieces of `genPochhammerPrecRound` (`AzBigExpFloat/GenPochhammer.lean`) that its Ziv certificate
(`Equiv/GenPochhammerCertificate.lean`) is about: the reciprocal of the product for a negative
integer `y`, the quotient of two values of `Γ` for the other `y`, and `genPochKnown`, the test for
arguments at which the quotient is known to be irrational.
-/

namespace Azurite.AzBigExpFloat

/-! ### A negative integer `y = −n`: `1 / ((x − n)ₙ)` -/

/-- Does a factor of `(x − 1) ⋯ (x − n)` vanish: is `x` an integer with `1 ≤ x ≤ n`? -/
def genPochPole (x : AzBigExpFloat) (n : Nat) : Bool :=
  isInteger x && lt zero x && le x (ofAzNat (AzNat.ofNat n))

/-- `1 / ∏_{j<n} (N/D − n + j) = Dⁿ / ∏_{j<n} (N − n D + j D)` as one correctly rounded
division of two exact floats. -/
def recipPochIntQuot (N D : AzInt) (n p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  divPrecRound (ofAzInt (D.pow n)) (ofAzInt (risingInt (N - (n : AzInt) * D) D n)) p mode

/-- **The exact path** of the reciprocal, under the conditions of `pochExact?`. -/
def recipPochExact? (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  if (decide (n ≤ 128) && betaIntModerate x p) || pochExactCheap (pochFloatBits x) n p then
    x.toAzRat?.map fun q =>
      recipPochIntQuot (AzInt.mkNorm q.sign q.num) q.den.toAzInt n p mode
  else none

/-- The number of negative factors among `x − n, …, x − 1`, off the poles. -/
def recipPochSplit (x : AzBigExpFloat) (n : Nat) : Nat :=
  if le (ofAzNat (AzNat.ofNat n)) x then 0
  else if le x zero then n
  else n - (truncToAzInt x).abs.toNat

/-- The sign of `1 / (s)ₙ` and a positive enclosure of its absolute value, for an `s` given by
its enclosures `S V` and a split at `k ≤ n` negative factors: the reciprocal of
`pochCoreOf`. -/
def recipPochCoreOf (S : Nat → Encl) (k n bits w : Nat) : Option (Bool × Encl) :=
  (pochCoreOf S k n bits w).map fun r => (r.1, Encl.div (w + 32) (Encl.exact one) r.2)

/-- The sign of `1 / ((x − n)ₙ)` and a positive enclosure of its absolute value. -/
def recipPochCore (x : AzBigExpFloat) (n w : Nat) : Option (Bool × Encl) :=
  recipPochCoreOf (fun V => Encl.sub V (Encl.exact x) (Encl.nat n)) (recipPochSplit x n) n
    (gammaLnBits (expOf (addPrecRound x.abs (ofAzNat (AzNat.ofNat n)) 64 .Ceiling).1)) w

/-- The exact value `1 / ((x − 1) ⋯ (x − n))`, by one correctly rounded division. -/
def recipPochExactAll (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match x.toAzRat? with
  | some q => recipPochIntQuot (AzInt.mkNorm q.sign q.num) q.den.toAzInt n p mode
  | none => (nan, .eq)

/-! ### A `y` that is not an integer -/

/-- `(neg, b)`: the sign of `Γ(s)/Γ(x)` and an enclosure `b` of `ln |Γ(s)/Γ(x)|` at level `w`
(with the sines at level `ws`), for arguments given by enclosures: `X V`, `S V` enclose `x`,
`s` (below `2^ex`, `2^es`) at the working precision `V`, and `Fx W`, `Fs W` give their
distances to an integer.  `none` when a piece is missing. -/
def lnAbsGammaQuotEncl (X S : Nat → Encl) (ex es : AzInt)
    (Fx Fs : Nat → Option (Bool × AzInt × Encl)) (w ws : Nat) : Option (Bool × Encl) :=
  let L := gammaShiftExp 32768 w
  let V := w + 2 * L + 8 + 2 * w.log2
  let pe := fun (e : AzInt) => max (L + 1) (if e.sign then e.abs.toNat else 0)
  let M := max (lnGammaTerms w (pe ex)) (lnGammaTerms w (pe es))
  let T := AzNat.tangentNumbers M
  let tol := powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)
  let Pi := Encl.pi V
  match lnGammaPiece (S V) es (fun _ => Fs (ws + 16)) Pi L V M T tol ws,
    lnGammaPiece (X V) ex (fun _ => Fx (ws + 16)) Pi L V M T tol ws with
  | some (ns, ts, qs), some (nx, tx, qx) =>
    some (ns != nx, Encl.add V (Encl.sub V ts tx) (Encl.half (lnOfEncl (Encl.div V qs qx) V)))
  | _, _ => none

/-- The exponential of `lnAbsGammaQuotEncl` at Ziv level `w`: the sign of `Γ(s)/Γ(x)` and a
positive enclosure of its absolute value. -/
def gammaQuotEnclOf (X S : Nat → Encl) (ex es : AzInt)
    (Fx Fs : Nat → Option (Bool × AzInt × Encl)) (w : Nat) : Option (Bool × Encl) :=
  (lnAbsGammaQuotEncl X S ex es Fx Fs (w + max (gammaLnBits ex) (gammaLnBits es)) w).bind
    fun r => (gammaExpEncl false r.2 w).map fun g => (r.1, g)

/-- `gammaQuotEnclOf` for floats `x`, `y`: the sign of `Γ(x + y)/Γ(x)` and a positive
enclosure of its absolute value. -/
def genPochCore (x y : AzBigExpFloat) (w : Nat) : Option (Bool × Encl) :=
  gammaQuotEnclOf (fun _ => Encl.exact x) (fun V => Encl.add V (Encl.exact x) (Encl.exact y))
    (expOf x) (betaSumExp x y) (gammaFloatFrac x) (betaSumFrac x y) w

/-- Is `x + y` an integer, for `x` and `y` that are not integers?  (As in `sumIsNonposInt`.) -/
def sumIsInt (x y : AzBigExpFloat) : Bool :=
  let r := addPrecRound x y (x.precision?.getD 1 + y.precision?.getD 1 + 2) .Nearest
  decide (r.2 = .eq) && isInteger r.1

/-- Is `y` not an integer, but `x` or `x + y` one, away from the poles?  Then one of `Γ(x)`,
`Γ(x + y)` is a positive integer and the other one is irrational (`Azurite.irrational_gamma_rat`),
so `Γ(x + y)/Γ(x)` is irrational. -/
def genPochKnown (x y : AzBigExpFloat) : Bool :=
  x.isFinite && y.isFinite && !isInteger y && !(isInteger x && le x zero) && !sumIsNonposInt x y
    && (isInteger x || sumIsInt x y)

/-- The bracket of `Γ(x + y)/Γ(x)` as a pair of `Roundable`s. -/
def genPochApprox (x y : AzBigExpFloat) (w : Nat) : Roundable × Roundable :=
  gammaApproxOf (genPochCore x y w) w

end Azurite.AzBigExpFloat
