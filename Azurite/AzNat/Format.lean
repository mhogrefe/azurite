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

`formatNatural x fmt` (Malachite's `format_natural_str`) formats `x` by a format string with
a single conversion `%[flags][width][.precision]Z[conv]` and any literal text around it (`%%`
is a literal `%`):

  - flags `-` (left-justify), `+` (sign `+`), space (sign ` `), `#` (alternate form: `0x`/`0X`
    before nonzero hexadecimal, a leading `0` for octal unless the digits already start with
    one), `0` (pad the field with zeros after the sign and prefix), `'` (no effect); `-`
    overrides `0`, `+` overrides space, and as for C integer conversions `0` is ignored when a
    precision is given;
  - width: the minimum field width; precision: the minimum number of digits (zeros in front),
    `.` alone meaning `0`, and a zero value with precision `0` printing no digits;
  - `Z`, then the conversion: `d`, `i`, `u` (decimal), `o` (octal), `x`, `X` (hexadecimal).

The result is `none` unless the string has exactly one such conversion and nothing else of the
kind: `*` for the width or precision, another type character or conversion, a second
conversion, or a width or precision above `2^31 − 1` all give `none`.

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

/-- The flags at the front of a conversion, applied to `sp`. -/
def formatFlags (sp : FormatSpec) : List Char → FormatSpec × List Char
  | '-' :: r => formatFlags { sp with minus := true } r
  | '+' :: r => formatFlags { sp with plus := true } r
  | ' ' :: r => formatFlags { sp with space := true } r
  | '#' :: r => formatFlags { sp with alt := true } r
  | '0' :: r => formatFlags { sp with zero := true } r
  | '\'' :: r => formatFlags sp r
  | r => (sp, r)

/-- A run of decimal digits: its value and what follows. -/
def formatNumber (acc : Nat) : List Char → Nat × List Char
  | c :: r => if c.isDigit then formatNumber (10 * acc + (c.toNat - '0'.toNat)) r else (acc, c :: r)
  | [] => (acc, [])

/-- The largest width or precision accepted, `2^31 − 1`. -/
def formatMax : Nat := 2147483647

/-- A conversion after its `%`: the spec and the rest of the string. -/
def formatConversion (r : List Char) : Option (FormatSpec × List Char) :=
  let (sp, r) := formatFlags ⟨false, false, false, false, false, 0, none, 'd'⟩ r
  let (w, r) := formatNumber 0 r
  let (prec, r) : Option Nat × List Char :=
    match r with
    | '.' :: r' => let q := formatNumber 0 r'; (some q.1, q.2)
    | _ => (none, r)
  if formatMax < w ∨ formatMax < prec.getD 0 then none
  else
    match r with
    | 'Z' :: c :: rest =>
      if c ∈ ['d', 'i', 'u', 'o', 'x', 'X'] then
        some ({ sp with width := w, prec := prec, conv := c }, rest)
      else none
    | _ => none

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

/-- The digits `ds` of a value (`isZero` when it is `0`), padded with zeros to the precision;
no digits for a zero value with precision `0`. -/
def formatBody (sp : FormatSpec) (ds : List Char) (isZero : Bool) : List Char :=
  let s := if sp.prec = some 0 ∧ isZero = true then [] else ds
  List.replicate (sp.prec.getD 0 - s.length) '0' ++ s

/-- The prefix of the alternate form, given the padded digits `body`. -/
def formatPrefix (sp : FormatSpec) (body : List Char) (isZero : Bool) : List Char :=
  if sp.alt then
    if sp.conv = 'x' then (if isZero then [] else ['0', 'x'])
    else if sp.conv = 'X' then (if isZero then [] else ['0', 'X'])
    else if sp.conv = 'o' then (if body.head? = some '0' then [] else ['0'])
    else []
  else []

/-- Sign, prefix and digits, padded to the width: spaces after (`-`), zeros between the prefix
and the digits (`0`, without a precision), or spaces before. -/
def formatPad (sp : FormatSpec) (sign pre body : List Char) : List Char :=
  let pad := sp.width - (sign ++ pre ++ body).length
  if sp.minus then sign ++ pre ++ body ++ List.replicate pad ' '
  else if sp.zero ∧ sp.prec = none then sign ++ pre ++ List.replicate pad '0' ++ body
  else List.replicate pad ' ' ++ (sign ++ pre ++ body)

/-- The field for the digits `ds` of a value (`isZero` when it is `0`). -/
def formatField (sp : FormatSpec) (ds : List Char) (isZero : Bool) : List Char :=
  let body := formatBody sp ds isZero
  formatPad sp (formatSign sp) (formatPrefix sp body isZero) body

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
