/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.OfLimbDigits
public import Azurite.AzNat.ToStringBase

@[expose] public section

namespace Azurite

namespace AzNat

/-- Convert a single character to its digit value (0–35), case-insensitive.
    Returns `none` for characters outside `0`–`9`, `a`–`z`, `A`–`Z`. -/
def charToDigit (c : Char) : Option UInt64 :=
  if '0' ≤ c ∧ c ≤ '9' then
    some (UInt64.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c ∧ c ≤ 'z' then
    some (UInt64.ofNat (c.toNat - 'a'.toNat + 10))
  else if 'A' ≤ c ∧ c ≤ 'Z' then
    some (UInt64.ofNat (c.toNat - 'A'.toNat + 10))
  else none

/-- Convert a single character to its digit value (0–61) in the alphabet for bases 37–62,
    case-sensitively: `'A'`–`'Z'` are 10–35 and `'a'`–`'z'` are 36–61 (Malachite's
    `digit_from_display_byte_large`). -/
def charToDigitLarge (c : Char) : Option UInt64 :=
  if '0' ≤ c ∧ c ≤ '9' then
    some (UInt64.ofNat (c.toNat - '0'.toNat))
  else if 'A' ≤ c ∧ c ≤ 'Z' then
    some (UInt64.ofNat (c.toNat - 'A'.toNat + 10))
  else if 'a' ≤ c ∧ c ≤ 'z' then
    some (UInt64.ofNat (c.toNat - 'a'.toNat + 36))
  else none

/-- The digit value of `c` in base `b`: `charToDigit` (case-insensitive) up to base 36,
    `charToDigitLarge` above; `none` unless the value is below `b`. -/
def charToDigitIn (b : UInt64) (c : Char) : Option UInt64 :=
  match (if b ≤ 36 then charToDigit c else charToDigitLarge c) with
  | some d => if d < b then some d else none
  | none => none

/-- The digit values of a character list in base `b`, most significant first. -/
def digitsOfChars (b : UInt64) : List Char → Option (List UInt64)
  | [] => some []
  | c :: cs =>
    match charToDigitIn b c, digitsOfChars b cs with
    | some d, some ds => some (d :: ds)
    | _, _ => none

/-- The natural with base-`b` digit characters `cs`, most significant first. -/
def ofDigitChars (b : UInt64) (cs : List Char) : Option AzNat :=
  match digitsOfChars b cs with
  | some ds => some (AzNat.ofLimbDigits b ds.reverse.toArray)
  | none => none

/-- Strip the conventional base prefix (`"0b"`, `"0o"`, `"0x"`) if
    present; return the detected base together with the remaining
    string. Returns `none` if no prefix is recognised. The prefix is
    matched case-sensitively (lowercase only), matching the convention
    in Lean, C, Rust, and most modern languages — and matching what
    `toString` emits. -/
def stripPrefix (s : String) : Option (UInt64 × String) :=
  if s.startsWith "0b" then some (2, (s.drop 2).copy)
  else if s.startsWith "0o" then some (8, (s.drop 2).copy)
  else if s.startsWith "0x" then some (16, (s.drop 2).copy)
  else none

/-- Parse a character list in base `b` into an MSB-first digit array.
    Rejects (returns `none`) on any character that is not a valid digit
    in base `b`. -/
def parseDigitsInto (b : UInt64) (cs : List Char) : Option (Array UInt64) :=
  cs.foldl (init := some #[]) fun acc c =>
    match acc with
    | none => none
    | some arr =>
      match charToDigit c with
      | none => none
      | some d => if d < b then some (arr.push d) else none

/-- Build an `AzNat` from a digit-character list in base `b`. The list is
    parsed MSB-first; we reverse to feed `ofLimbDigits` (LSB-first). -/
def buildFromChars (b : UInt64) (cs : List Char) : Option AzNat :=
  match parseDigitsInto b cs with
  | none => none
  | some arr => some (AzNat.ofLimbDigits b arr.reverse)

/-- `parseBase b s` parses `s` in base `b ∈ [2, 62]`. Up to base 36 a
    leading `"0b"`/`"0o"`/`"0x"` prefix is **ignored** (stripped before
    parsing in the user-supplied base) and letters are case-insensitive;
    above base 36 there is no prefix and the letters follow
    `charToDigitLarge`. Returns `none` on empty input, an invalid digit
    character, a digit `≥ b`, or `b` outside `[2, 62]`. -/
def parseBase (b : UInt64) (s : String) : Option AzNat :=
  if b < 2 ∨ 36 < b then
    if 2 ≤ b ∧ b ≤ 62 then
      if s.isEmpty then none else ofDigitChars b s.toList
    else none
  else
    let rest := match stripPrefix s with
      | some (_, r) => r
      | none => s
    if rest.isEmpty then none
    else buildFromChars b rest.toList

/-- Drop one leading `'+'`. -/
def stripPlus : List Char → List Char
  | c :: rest => if c = '+' then rest else c :: rest
  | [] => []

/-- **Malachite's `from_string_base`**: parse `s` in base `b ∈ [2, 62]`, allowing one leading
    `'+'` and leading zeros, with no base prefix. Letters are case-insensitive up to base 36 and
    follow `charToDigitLarge` above. `none` on empty input (also after the `'+'`), an invalid
    character, a digit `≥ b`, or `b` outside `[2, 62]` (where Malachite panics). -/
def fromStringBase (b : UInt64) (s : String) : Option AzNat :=
  if b < 2 ∨ 62 < b then none
  else
    let cs := stripPlus s.toList
    if cs = [] then none else ofDigitChars b cs

/-- `parse s` parses `s`, using the conventional prefix to pick the base
    (default decimal):
    * `"0b"`/`"0B"` → base 2;
    * `"0o"`/`"0O"` → base 8;
    * `"0x"`/`"0X"` → base 16;
    * otherwise → base 10.
    Returns `none` on empty input, just-prefix input, or any invalid
    digit character. -/
def parse (s : String) : Option AzNat :=
  match stripPrefix s with
  | some (b, rest) =>
    if rest.isEmpty then none
    else buildFromChars b rest.toList
  | none =>
    if s.isEmpty then none
    else buildFromChars 10 s.toList

end AzNat

-- Sanity checks.

end Azurite
