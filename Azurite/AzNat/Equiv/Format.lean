/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Format
public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Equiv.ToStringBase

@[expose] public section

/-!
# Equivalence: `printf`-style formatting

`formatNatural_eq`: `formatNatural x fmt` is the ℕ reference `formatNat x.toNat fmt`, which
takes its digits from `Nat.toDigits` (uppercased for `X`) and shares the parser and the field
layout.  `length_formatField`: the field is `max(width, length of the unpadded field)` long.
`formatNatural_Zd`: `"%Zd"` gives the decimal string.
-/

namespace Azurite.AzNat

/-- The digits of `x : ℕ` for the conversion `c` (`Nat.toDigits`). -/
def formatDigitsNat (x : ℕ) (c : Char) : List Char :=
  if c = 'o' then Nat.toDigits 8 x
  else if c = 'x' then Nat.toDigits 16 x
  else if c = 'X' then (Nat.toDigits 16 x).map Char.toUpper
  else Nat.toDigits 10 x

/-- **The ℕ reference**: formatting with the digits of `Nat.toDigits`. -/
def formatNat (x : ℕ) (fmt : String) : Option String :=
  (formatWith (formatDigitsNat x) (x == 0) fmt.toList).map String.ofList

theorem formatDigits_eq (x : AzNat) (c : Char) : x.formatDigits c = formatDigitsNat x.toNat c := by
  unfold formatDigits formatDigitsNat
  rw [toStringBase_eq x 8 (by decide) (by decide), toStringBase_eq x 16 (by decide) (by decide),
    toStringBase_eq x 10 (by decide) (by decide)]
  simp only [String.toList_ofList]
  rfl

theorem beq_zero_eq (x : AzNat) : (x == 0) = (x.toNat == 0) := by
  by_cases h : x = 0
  · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr ((eq_zero_iff_toNat x).mp h)]
  · rw [beq_eq_false_iff_ne.mpr h,
      beq_eq_false_iff_ne.mpr fun h' => h ((eq_zero_iff_toNat x).mpr h')]

/-- **`formatNatural` is the ℕ reference.** -/
theorem formatNatural_eq (x : AzNat) (fmt : String) :
    formatNatural x fmt = formatNat x.toNat fmt := by
  unfold formatNatural formatNat
  rw [beq_zero_eq]
  congr 2
  funext c
  exact formatDigits_eq x c

/-- **The field width**: sign, prefix, precision zeros and digits are padded to `width`, never
cut. -/
theorem length_formatPad (sp : FormatSpec) (sign pre zs ds : List Char) :
    (formatPad sp sign pre zs ds).length = max sp.width (sign ++ pre ++ zs ++ ds).length := by
  unfold formatPad
  simp only [List.length_append]
  split_ifs <;> simp only [List.length_append, List.length_replicate] <;> omega

theorem length_formatField (sp : FormatSpec) (ds : List Char) (z : Bool) :
    (formatField sp ds z).length = max sp.width
      (formatSign sp ++ formatPrefix sp (formatShown sp ds z) ++
        formatPrecZeros sp (formatShown sp ds z) ++ formatShown sp ds z).length :=
  length_formatPad _ _ _ _ _

/-- Without flags, width or precision the field is the digits. -/
theorem formatField_plain (ds : List Char) (z : Bool) :
    formatField ⟨false, false, false, false, false, 0, none, 'd'⟩ ds z = ds := by
  simp [formatField, formatPad, formatShown, formatSign, formatPrefix, formatPrecZeros]

/-- `"%Zd"` is the decimal string. -/
theorem formatNatural_Zd (x : AzNat) : formatNatural x "%Zd" = some x.toString := by
  rw [formatNatural, formatWith, show "%Zd".toList = ['%', 'Z', 'd'] by simp]
  have hp : formatParse ['%', 'Z', 'd']
      = some ([], ⟨false, false, false, false, false, 0, none, 'd'⟩, []) := rfl
  rw [hp, Option.map_some, Option.map_some]
  dsimp only
  rw [formatField_plain]
  simp [formatDigits, AzNat.toString]

end Azurite.AzNat
