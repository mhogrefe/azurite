/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.LimbDigits

@[expose] public section

namespace Azurite

namespace AzNat

/-- Map a digit `d ∈ [0, 36)` to its character. Digits `0`–`9` map to
    `'0'`–`'9'`; digits `10`–`35` map to `'a'`–`'z'` when
    `uppercase = false`, or `'A'`–`'Z'` when `uppercase = true`. -/
def digitToChar (d : UInt64) (uppercase : Bool) : Char :=
  if d.toNat < 10 then
    Char.ofNat ('0'.toNat + d.toNat)
  else if uppercase then
    Char.ofNat ('A'.toNat + d.toNat - 10)
  else
    Char.ofNat ('a'.toNat + d.toNat - 10)

/-- Map a digit `d ∈ [0, 62)` to its character in the alphabet for bases 37–62: `0`–`9` map to
    `'0'`–`'9'`, `10`–`35` to `'A'`–`'Z'`, and `36`–`61` to `'a'`–`'z'` (Malachite's
    `digit_to_display_byte_large`). -/
def digitToCharLarge (d : UInt64) : Char :=
  if d.toNat < 10 then Char.ofNat ('0'.toNat + d.toNat)
  else if d.toNat < 36 then Char.ofNat ('A'.toNat + d.toNat - 10)
  else Char.ofNat ('a'.toNat + d.toNat - 36)

/-- Prefix string for the conventional bases: `"0b"`, `"0o"`, `"0x"`.
    Returns `""` for any other base, so the prefix flag at other bases
    is a no-op. -/
def basePrefixStr (b : UInt64) : String :=
  if b = 2 then "0b"
  else if b = 8 then "0o"
  else if b = 16 then "0x"
  else ""

/-- `n.toStringBaseWith b uppercase prefix` renders `n : AzNat` in base
    `b`, with explicit control over digit case and base prefix. The base
    must lie in `[2, 62]`; outside that range, returns `""`. Above base 36
    the digits use `digitToCharLarge` (`'A'`–`'Z'` are 10–35, `'a'`–`'z'`
    are 36–61) and the `uppercase` flag is ignored, as in Malachite. The
    `uppercase` flag controls `a`–`z` vs `A`–`Z` for `b > 10` (no-op
    otherwise). The `prefix` flag prepends `"0b"`, `"0o"`, or `"0x"` for
    `b ∈ {2, 8, 16}` respectively (no-op for other bases).

    `n = 0` always renders as `"0"` (with the prefix when requested). -/
def toStringBaseWith (b : UInt64) (uppercase : Bool) (usePrefix : Bool) (n : AzNat) : String :=
  if b < 2 ∨ 36 < b then
    if 2 ≤ b ∧ b ≤ 62 then
      if n.limbs.size = 0 then "0"
      else String.ofList ((n.limbDigits b).toList.reverse.map digitToCharLarge)
    else ""
  else
    let body :=
      if n.limbs.size = 0 then "0"
      else
        String.ofList ((n.limbDigits b).toList.reverse.map fun d =>
          digitToChar d uppercase)
    if usePrefix then basePrefixStr b ++ body else body

/-- `n.toStringBase b` renders `n : AzNat` in base `b ∈ [2, 62]` with
    lowercase digit letters (up to base 36) and no base prefix. -/
def toStringBase (b : UInt64) (n : AzNat) : String :=
  toStringBaseWith b false false n

/-- `n.toString` renders `n : AzNat` in decimal. Replaces the
    `natToChars`-based path with the limb-level `limbDigits 10` pipeline:
    repeated `divMod10p19` produces base-`10^19` super-digits, each then
    expanded to its 19 decimal digits, with trailing zeros trimmed. -/
def toString (n : AzNat) : String :=
  toStringBase 10 n

end AzNat

/-- `ToString AzNat` instance using the limb-level decimal path
    (repeated `divMod10p19` + `digitsPaddedTo` 10). -/
instance : ToString AzNat where
  toString := AzNat.toString

-- Sanity checks.

end Azurite
