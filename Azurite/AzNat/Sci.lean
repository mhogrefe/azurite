/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzRat.FromSci
public import Azurite.AzRat.ToSci
public import Azurite.AzRat.Round
public import Azurite.AzRat.Conversion

@[expose] public section

/-!
# Scientific strings for `AzNat`

Malachite's `Natural::from_sci_string_with_options`, `to_sci_with_options` and
`fmt_sci_valid`, through the `AzRat` versions:

* `fromSciRound s b mode`: the value of `s` (`AzRat.fromSci s b`) rounded to an integer in
  `mode`; `none` if `s` does not parse or the result is negative. `fromSci s` is base 10,
  `Nearest`. `fromSciExact s b` (Malachite's `Exact`) is `none` unless the value is a natural.
* `toSci n o`, `toSciNumber n o`, `toSciExact n o`, `toSciString n`: the `AzRat` functions on
  `n / 1`.

Correctness: `Azurite/AzNat/Equiv/Sci.lean`.
-/

namespace Azurite.AzNat

/-- **The value of a scientific string, rounded to a natural** in `mode` (Malachite's
`from_sci_string_with_options` with base `b`); `none` if the string does not parse or the
rounded value is negative. -/
def fromSciRound (s : String) (b : UInt64 := 10) (mode : RoundingMode := .Nearest) :
    Option AzNat :=
  match AzRat.fromSci s b with
  | none => none
  | some q =>
    let z := (AzRat.round q mode).1
    if z.sign then some z.abs else none

/-- `fromSciRound` with Malachite's `Exact`: `none` unless the value is a natural. -/
def fromSciExact (s : String) (b : UInt64 := 10) : Option AzNat :=
  match AzRat.fromSci s b with
  | none => none
  | some q => if q.sign ∧ q.den = 1 then some q.num else none

/-- **Malachite's `Natural::from_sci_string`**: base 10, `Nearest`. -/
def fromSci (s : String) : Option AzNat := fromSciRound s 10 .Nearest

/-- `AzRat.toSciNumber` of `n`. -/
def toSciNumber (n : AzNat) (o : SciOptions) : Option SciNumber := n.toAzRat.toSciNumber o

/-- **Malachite's `to_sci_with_options`**: `n` as a scientific string, `none` when the options
cannot be met. -/
def toSci (n : AzNat) (o : SciOptions := {}) : Option String := n.toAzRat.toSci o

/-- Is `toSci n o` exact (Malachite's `fmt_sci_valid` with `Exact`)? -/
def toSciExact (n : AzNat) (o : SciOptions) : Bool := n.toAzRat.toSciExact o

/-- **Malachite's `to_sci`**: `toSci` with the default options. -/
def toSciString (n : AzNat) : String := n.toAzRat.toSciString

end Azurite.AzNat
