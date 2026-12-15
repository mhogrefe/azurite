/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Div
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzBigExpFloat.OfString
public import Azurite.AzNat.OfLimbDigits
public import Azurite.AzRat.FromSci
public import Azurite.AzRat.Mul
public import Azurite.AzRat.Pow
public import Azurite.AzRat.ToSci
public import Azurite.AzRat.Unary

@[expose] public section

/-!
# Decimal output of an `AzBigExpFloat`

`toDecimalString x` is the **shortest round-tripping decimal**: the smallest number `p ≥ 1` of
significant digits such that the exact value of `x`, rounded to nearest at `p` decimal digits
(`AzRat.toSci`), converts back to `x` at `x`'s own precision — then that `p`-digit rendering.
It is lossy by design (the hexadecimal format of `HexString.lean` is the exact one), and it is
not MPFR's or Malachite's rule (those print a digit count that depends on the precision alone).

The predicate "the `p`-digit rounding round-trips" is monotone in `p` (the nearest `p`-digit
decimal is also a `(p+1)`-digit decimal), so `p` is found by a search: an upper bound from
`p ≤ ⌈precision · log₁₀ 2⌉ + 2` (checked, and doubled if it ever failed), then a search below
it that gallops down from the bound and bisects the last step (`searchLeastFromTop`), since the
answer is almost always within a few digits of the bound.  Each probe is one `toSci` and one
rounding of the resulting fraction (`ofFractionRound`, on the unreduced numerator and
denominator: building a reduced `AzRat` would cost a gcd that dominates everything else).

A float with a huge binary exponent (beyond `bigDecimalExponent`) never forms its exact rational:
the `p` digits come from a bracket of `|x| · 10^(p−1−L)` at a working precision `w`
(`absScaleBracket`, directed roundings of `10^s` and of the product), accepted only when the
bracket shows `10^(p−1) ≤ |x| · 10^(p−1−L) < 10^p` (so `L = ⌊log₁₀ |x|⌋`) and that the scaled
value is within `1/2` of an integer `k` (`decideDigits`); the exponent `L` and `w` are found by an
unchecked search (`bigDecimalSearch`); the exact computation is the fallback if the search does
not decide.  The round-trip test then reads the decimal back with `ofSciRound`.

Layout follows `toSci` with its defaults (exponent notation below `10^-6` or when the digits do
not reach the point, lowercase `e`), with the float convention that the fractional part is never
empty: `1.0`, `0.5`, `1.0e-6`, `1.2676506002282294e30`; the special values are `NaN`, `Infinity`,
`-Infinity` and `0.0`.
-/

namespace Azurite

namespace SciNumber

/-- The value of a `SciNumber` as an `AzRat` (computably; `value` is the specification). -/
def toAzRat (x : SciNumber) : AzRat :=
  let m := (AzNat.ofLimbDigits x.base x.digits.reverse).toAzRat
  let v := m * x.base.toAzRat.zpow (-x.scale)
  if x.negative then -v else v

/-- The value of a `SciNumber`, `± n · base^(−scale)`, as a numerator and a denominator (natural
numbers, not reduced: the round-trip test rounds this fraction directly, with no gcd). -/
def fraction (x : SciNumber) : AzNat × AzNat :=
  let m := AzNat.ofLimbDigits x.base x.digits.reverse
  if x.scale < 0 then (m * x.base.toAzNat.pow (-x.scale).toNat, 1)
  else (m, x.base.toAzNat.pow x.scale.toNat)

end SciNumber

namespace AzBigExpFloat

/-- The least `p ∈ [lo, hi]` with `pred p = true`, by binary search, assuming `pred hi = true`
and that `pred` is monotone (`hi` if those assumptions fail). -/
def searchLeast (pred : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if pred mid then searchLeast pred lo mid else searchLeast pred (mid + 1) hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

/-- The least `p ∈ [1, hi]` with `pred p = true`, assuming `pred hi = true` and that `pred` is
monotone: gallop down from `hi`, probing `hi − 1, hi − 3, hi − 7, …` until the predicate fails,
then bisect the last step with `searchLeast`.  The answer is usually within a few units of the
top, so this takes two or three probes where a bisection of `[1, hi]` takes `log₂ hi`. -/
def searchLeastFromTop (pred : Nat → Bool) (step hi : Nat) : Nat :=
  if _h : step + 1 < hi then
    if pred (hi - (step + 1)) then searchLeastFromTop pred (2 * step + 1) (hi - (step + 1))
    else searchLeast pred (hi - step) hi
  else searchLeast pred 1 hi
termination_by hi
decreasing_by omega

/-- Double `p` until `pred p` holds (at most `fuel` times). -/
def expandUntil (pred : Nat → Bool) (p fuel : Nat) : Nat :=
  match fuel with
  | 0 => p
  | fuel + 1 => if pred p then p else expandUntil pred (2 * p) fuel

/-- The `toSci` options for `p` significant decimal digits, to nearest. -/
def decimalOptions (p : Nat) : SciOptions :=
  { base := 10, mode := .Nearest, size := .precision p, format := {} }

/-! ### Exponents of any size -/

/-- Floats of precision `P` whose binary exponent exceeds this in absolute value are printed
without forming their exact rational: `3072 + 5 P`, where one round-trip probe on the bracket
was measured to become faster than on the exact rational, for `P` from `53` to `10000` bits
(benchmark `az_float_to_string_big`, retuned 2026-12-13 after `pow10Bracket` replaced the
`exp ∘ ln` power of ten; it was `16384 + 32 P`). -/
def bigDecimalExponent (P : Nat) : Nat := 3072 + 5 * P

/-- Whether `x` is finite with a binary exponent beyond `bigDecimalExponent` in absolute value. -/
def isBigDecimal (x : AzBigExpFloat) : Bool :=
  match x with
  | finite _ e P _ _ => AzNat.ofNat (bigDecimalExponent P) < e.abs
  | _ => false

/-- A bracket of `|x| · 10^s` at working precision `w`: `⌊|x| · l⌋` and `⌈|x| · h⌉` for the
bracket `(l, h)` of `10^s` from `pow10Bracket` (`O(log |s|)` products, never `10^|s|`). -/
def absScaleBracket (x : AzBigExpFloat) (s : AzInt) (w : Nat) : AzBigExpFloat × AzBigExpFloat :=
  let t := pow10Bracket s w
  ((mulPrecRound x.abs t.1 w .Floor).1, (mulPrecRound x.abs t.2 w .Ceiling).1)

/-- For rationals `a ≤ t ≤ c`: the integer `k` nearest to `t`, when the bracket shows that
`10^(p−1) ≤ t < 10^p` and `|t − k| < 1/2`; `none` otherwise. -/
def decideDigits (a c : AzRat) (p : Nat) : Option AzInt :=
  let k := (a.round .Nearest).1
  let kq := k.toAzRat
  if ((AzNat.ofNat 10).pow (p - 1)).toAzRat ≤ a ∧ c < ((AzNat.ofNat 10).pow p).toAzRat ∧
      kq + kq - 1 < a + a ∧ c + c < kq + kq + 1 then some k
  else none

/-- An estimate of `⌊(e − 1) · log₁₀ 2⌋` (only a guess: every use is checked). -/
def log10TwoEstimate (e : Int) : Int :=
  (e - 1) * 30102999566398119521373889472449302677 / 100000000000000000000000000000000000000

/-- An unchecked search for the decimal exponent `L = ⌊log₁₀ |x|⌋` and a working precision `w` at
which the bracket of `|x| · 10^(p−1−L)` decides the `p` digits: far from the target the binary
exponent of the bracket corrects `L`, near it the exact ends do, and an undecided rounding
doubles `w`. -/
def bigDecimalSearch (x : AzBigExpFloat) (p : Nat) : Nat → Int → Nat → Option (Int × Nat)
  | 0, _, _ => none
  | fuel + 1, L, w =>
    let b := absScaleBracket x (AzInt.ofInt ((p : Int) - 1 - L)) w
    match b.1.exponent? with
    | none => none
    | some e1 =>
      let d := log10TwoEstimate e1.toInt - ((p : Int) - 1)
      if d < -1 ∨ 1 < d then bigDecimalSearch x p fuel (L + d) w
      else
        match b.1.toAzRat?, b.2.toAzRat? with
        | some a, some c =>
          if c < ((AzNat.ofNat 10).pow (p - 1)).toAzRat then bigDecimalSearch x p fuel (L - 1) w
          else if ((AzNat.ofNat 10).pow p).toAzRat ≤ a then bigDecimalSearch x p fuel (L + 1) w
          else if (decideDigits a c p).isSome then some (L, w)
          else bigDecimalSearch x p fuel L (2 * w)
        | _, _ => none

/-- The decimal exponent `L` and the `p`-digit integer `k ≈ |x| · 10^(p−1−L)` of a finite `x`,
checked on a bracket (`decideDigits`); `none` when the search does not decide. -/
def bigDecimalDigits? (x : AzBigExpFloat) (p : Nat) : Option (Int × AzInt) :=
  match x with
  | finite _ e _ _ _ =>
    match bigDecimalSearch x p 32 (log10TwoEstimate e.toInt) (4 * p + 32) with
    | some (L, w) =>
      if w = 0 then none
      else
        let b := absScaleBracket x (AzInt.ofInt ((p : Int) - 1 - L)) w
        match b.1.toAzRat?, b.2.toAzRat? with
        | some a, some c => (decideDigits a c p).map fun k => (L, k)
        | _, _ => none
    | none => none
  | _ => none

/-- The tail of `AzRat.toSciNumber`: the `SciNumber` of the rounded integer `r` at `scale`
(`neg0` is the sign recorded when `r = 0`). -/
def sciOfRounded (o : SciOptions) (neg0 : Bool) (r : AzInt) (scale : Int) : Option SciNumber :=
  let n := r.abs
  if n = 0 then
    some { negative := neg0, base := o.base, digits := #[], scale := AzRat.zeroScale o.size }
  else
    let ds := (n.limbDigits o.base).reverse
    let neg := !r.sign
    match o.size with
    | .precision p =>
      if ds.size = p + 1 then
        some { negative := neg, base := o.base, digits := ds.pop, scale := scale - 1 }
      else
        some { negative := neg, base := o.base, digits := ds, scale := scale }
    | _ => some { negative := neg, base := o.base, digits := ds, scale := scale }

/-- The `p`-digit decimal `SciNumber` of a finite nonzero `x` from `bigDecimalDigits?`. -/
def bigSciNumber? (x : AzBigExpFloat) (p : Nat) : Option SciNumber :=
  if p = 0 then none
  else
    match x.sign?, bigDecimalDigits? x p with
    | some s, some (L, k) =>
      sciOfRounded (decimalOptions p) (!s) (if s then k else -k) ((p : Int) - 1 - L)
    | _, _ => none

/-- The `p`-digit nearest decimal of `x` (`AzRat.toSciNumber` of its value): through
`bigSciNumber?` for a huge exponent, exactly otherwise or when that does not decide. -/
def decimalSciAt (x : AzBigExpFloat) (p : Nat) : Option SciNumber :=
  match (if isBigDecimal x then bigSciNumber? x p else none) with
  | some sn => some sn
  | none => x.toAzRat?.bind fun q => q.toSciNumber (decimalOptions p)

/-- Does the decimal `sn` read back as `x` at precision `P`?  For a huge exponent through
`ofSciRound`, otherwise on the exact fraction. -/
def sciRoundTrips (x : AzBigExpFloat) (sn : SciNumber) (P : Nat) : Bool :=
  if isBigDecimal x && sn.base == 10 then
    (ofSciRound (!sn.negative) (AzNat.ofLimbDigits sn.base sn.digits.reverse) (-sn.scale) P
      .Nearest).1 == x
  else
    let f := sn.fraction
    (ofFractionRound (!sn.negative) f.1 f.2 P .Nearest).1 == x

/-- Does the `p`-digit decimal of `x` round-trip at precision `P`? -/
def decimalRoundTripsAt (x : AzBigExpFloat) (P p : Nat) : Bool :=
  match decimalSciAt x p with
  | some sn => sciRoundTrips x sn P
  | none => false

/-- Does rounding `q` (the value of `x`, of precision `P`) to `p` decimal digits round-trip?
(The specification of `decimalRoundTripsAt`.) -/
def decimalRoundTrips (x : AzBigExpFloat) (q : AzRat) (P p : Nat) : Bool :=
  match q.toSciNumber (decimalOptions p) with
  | some sn =>
    let f := sn.fraction
    (ofFractionRound (!sn.negative) f.1 f.2 P .Nearest).1 == x
  | none => false

/-- The shortest round-tripping decimal precision of a finite nonzero float (`0` otherwise). -/
def shortestDecimalPrecision (x : AzBigExpFloat) : Nat :=
  match x.precision? with
  | some P =>
    let pred := decimalRoundTripsAt x P
    -- `⌈P · log₁₀ 2⌉ + 2` digits always suffice; the doubling only guards the estimate
    let hi := expandUntil pred (P * 30103 / 100000 + 2) 64
    searchLeastFromTop pred 0 hi
  | none => 0

/-- Insert `".0"` when there is no point: after the digits, before an exponent marker. -/
def ensurePoint (cs : List Char) : List Char :=
  if cs.contains '.' then cs
  else
    match AzRat.splitFirst (· == 'e') cs with
    | some (mant, rest) => mant ++ '.' :: '0' :: 'e' :: rest
    | none => cs ++ ['.', '0']

/-- The decimal rendering of `x` at `p` significant digits (to nearest), `none` for `NaN`,
`±∞` and `p = 0`. -/
def toDecimalAt (x : AzBigExpFloat) (p : Nat) : Option String :=
  (decimalSciAt x p).map fun sn => String.ofList (ensurePoint (sn.toString {}).toList)

/-- The shortest round-tripping decimal rendering. -/
def toDecimalString (x : AzBigExpFloat) : String :=
  match x with
  | nan => "NaN"
  | infinity true => "Infinity"
  | infinity false => "-Infinity"
  | zero => "0.0"
  | finite .. => (toDecimalAt x (shortestDecimalPrecision x)).getD ""

instance : ToString AzBigExpFloat := ⟨toDecimalString⟩

end AzBigExpFloat

end Azurite
