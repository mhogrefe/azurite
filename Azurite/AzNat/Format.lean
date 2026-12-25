/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.ToStringBase

@[expose] public section

/-!
# `printf`-style formatting of a natural number

`formatNatural x fmt` (Malachite's `gmp_format!(fmt, x)` with a `Natural`) formats `x` by a format string with
a single conversion `%[flags][width][.precision]Z[conv]` and any literal text around it (`%%`
is a literal `%`). The rules are GMP's (`gmp_snprintf`, which Malachite reproduces), not C's
(2026-12-13, Malachite's corrections):

  1. flags `-`, `+`, space, `#`, `0`, `'` may repeat and may also follow the width (`%5+Zd`);
  2. of `+` and space, the one written last applies; both apply to every conversion;
  3. `-` does not cancel `0`: a left-justified field is filled with zeros on the right;
  4. a precision does not cancel `0`;
  5. a `.` with no number is the default precision (all the digits), not precision `0`;
  6. `#` adds its prefix (`0x`, `0X`, or `0` for octal) unless the digits, before any precision
     zeros, begin with `0`.

The width is the minimum field width and the precision the minimum number of digits; a zero
value with precision `0` has no digits. The output order is: right-justifying spaces, sign,
prefix, precision zeros, internal zero padding, digits, left-justifying padding.

The result is `none` unless the string has exactly one such conversion: `*` for the width or
precision, another type character or conversion, a second conversion, or a width or precision
above `2^31 − 1` all give `none`.

Parsing and rendering are generic in the digit strings (`formatWith`), so that the ℕ reference
in `Equiv/Format.lean` shares them; only the digits differ.
-/

namespace Azurite.AzNat

/-- A parsed conversion. -/
structure FormatSpec where
  minus : Bool
  plus : Bool
  space : Bool
  alt : Bool
  zero : Bool
  width : Nat
  prec : Option Nat
  conv : Char
deriving DecidableEq, Repr

/-- Literal text up to the conversion: the text (with `%%` read as `%`) and what follows the
`%` that starts the conversion (`none` at the end of the string). -/
def formatLiteral : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '%' :: '%' :: r => let p := formatLiteral r; ('%' :: p.1, p.2)
  | '%' :: r => ([], some r)
  | c :: r => let p := formatLiteral r; (c :: p.1, p.2)

/-- The largest width or precision accepted, `2^31 − 1`. -/
def formatMax : Nat := 2147483647

/-- The flags, width and precision of a conversion, one character at a time. The state `st` is
`0` between items (`0` is the zero flag there), `1` inside the width digits and `2` after a `.`
(digits go to the precision; a `.` alone leaves the default precision). Returns the spec and what
follows the `Z`. -/
def formatSpecLoop (sp : FormatSpec) (st : Nat) : List Char → Option (FormatSpec × List Char)
  | 'Z' :: c :: rest =>
    if c ∈ ['d', 'i', 'u', 'o', 'x', 'X'] then some ({ sp with conv := c }, rest) else none
  | '-' :: r => formatSpecLoop { sp with minus := true } 0 r
  | '+' :: r => formatSpecLoop { sp with plus := true, space := false } 0 r
  | ' ' :: r => formatSpecLoop { sp with space := true, plus := false } 0 r
  | '#' :: r => formatSpecLoop { sp with alt := true } 0 r
  | '\'' :: r => formatSpecLoop sp 0 r
  | '.' :: r => formatSpecLoop { sp with prec := none } 2 r
  | c :: r =>
    if c.isDigit then
      let d := c.toNat - '0'.toNat
      if st = 2 then formatSpecLoop { sp with prec := some (10 * sp.prec.getD 0 + d) } 2 r
      else if st = 1 then formatSpecLoop { sp with width := 10 * sp.width + d } 1 r
      else if d = 0 then formatSpecLoop { sp with zero := true } 0 r
      else formatSpecLoop { sp with width := d } 1 r
    else none
  | [] => none

/-- A conversion after its `%`: the spec and the rest of the string. -/
def formatConversion (r : List Char) : Option (FormatSpec × List Char) :=
  match formatSpecLoop ⟨false, false, false, false, false, 0, none, 'd'⟩ 0 r with
  | none => none
  | some (sp, rest) => if formatMax < sp.width ∨ formatMax < sp.prec.getD 0 then none
    else some (sp, rest)

/-- The whole format string: the literal text before, the conversion, the literal text after
(which must hold no other conversion). -/
def formatParse (s : List Char) : Option (List Char × FormatSpec × List Char) :=
  match formatLiteral s with
  | (_, none) => none
  | (pre, some r) =>
    match formatConversion r with
    | none => none
    | some (sp, rest) =>
      match formatLiteral rest with
      | (post, none) => some (pre, sp, post)
      | (_, some _) => none

/-- The sign: `+`, a space, or nothing. -/
def formatSign (sp : FormatSpec) : List Char :=
  if sp.plus then ['+'] else if sp.space then [' '] else []

/-- The digits shown: none for a zero value with precision `0`. -/
def formatShown (sp : FormatSpec) (ds : List Char) (isZero : Bool) : List Char :=
  if sp.prec = some 0 ∧ isZero = true then [] else ds

/-- The prefix of the alternate form, unless the shown digits begin with `0`. -/
def formatPrefix (sp : FormatSpec) (s : List Char) : List Char :=
  if sp.alt ∧ s.head? ≠ some '0' then
    if sp.conv = 'x' then ['0', 'x'] else if sp.conv = 'X' then ['0', 'X']
    else if sp.conv = 'o' then ['0'] else []
  else []

/-- The precision zeros in front of the shown digits. -/
def formatPrecZeros (sp : FormatSpec) (s : List Char) : List Char :=
  List.replicate (sp.prec.getD 0 - s.length) '0'

/-- Sign, prefix, precision zeros and digits, padded to the width: on the right with zeros or
spaces (`-`), with zeros between the precision zeros and the digits (`0`), or with spaces in
front. -/
def formatPad (sp : FormatSpec) (sign pre zs s : List Char) : List Char :=
  let pad := sp.width - (sign ++ pre ++ zs ++ s).length
  if sp.minus then sign ++ pre ++ zs ++ s ++ List.replicate pad (if sp.zero then '0' else ' ')
  else if sp.zero then sign ++ pre ++ zs ++ List.replicate pad '0' ++ s
  else List.replicate pad ' ' ++ (sign ++ pre ++ zs ++ s)

/-- The field for the digits `ds` of a value (`isZero` when it is `0`). -/
def formatField (sp : FormatSpec) (ds : List Char) (isZero : Bool) : List Char :=
  let s := formatShown sp ds isZero
  formatPad sp (formatSign sp) (formatPrefix sp s) (formatPrecZeros sp s) s

/-- Formatting with `digits c` the digits for the conversion `c`. -/
def formatWith (digits : Char → List Char) (isZero : Bool) (s : List Char) : Option (List Char) :=
  (formatParse s).map fun (pre, sp, post) => pre ++ formatField sp (digits sp.conv) isZero ++ post

/-- The digits of `x` for the conversion `c`. -/
def formatDigits (x : AzNat) (c : Char) : List Char :=
  if c = 'o' then (x.toStringBase 8).toList
  else if c = 'x' then (x.toStringBase 16).toList
  else if c = 'X' then (x.toStringBase 16).toList.map Char.toUpper
  else (x.toStringBase 10).toList

/-- **Formatting by a `printf`-style format string** (`none` unless it is well formed). -/
def formatNatural (x : AzNat) (fmt : String) : Option String :=
  (formatWith x.formatDigits (x == 0) fmt.toList).map String.ofList

end Azurite.AzNat
