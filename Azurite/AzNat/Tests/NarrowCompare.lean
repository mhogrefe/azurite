/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Basic
import Azurite.AzNat.ParseBase

/-! Tests of the `AzNat` comparisons with `UInt32`, `UInt16`, `UInt8`, `USize` and the signed
types `Int32`, `Int16`, `Int8`, `ISize` (Malachite's `PartialEq<T>` and `PartialOrd<T>`). -/

namespace Azurite

private def parse (s : String) : AzNat := (AzNat.parse s).get!

-- Unsigned: at and just past each type's maximum.
#guard (parse "255").compareUInt8 255 == .eq
#guard (parse "256").compareUInt8 255 == .gt
#guard (parse "5").compareUInt8 7 == .lt
#guard (parse "0").compareUInt8 0 == .eq
#guard (parse "65535").compareUInt16 65535 == .eq
#guard (parse "65536").compareUInt16 65535 == .gt
#guard (parse "4294967295").compareUInt32 4294967295 == .eq
#guard (parse "4294967296").compareUInt32 4294967295 == .gt
#guard (parse "18446744073709551616").compareUInt32 0 == .gt -- 2^64
#guard (parse "3").compareUSize 4 == .lt
#guard (parse "18446744073709551616").compareUSize 0 == .gt

-- Equality widens instead of wrapping: 256 is not the `UInt8` 0.
#guard (parse "255").beqUInt8 255
#guard !(parse "256").beqUInt8 0
#guard !(parse "65536").beqUInt16 0
#guard (parse "65535").beqUInt16 65535
#guard (parse "4294967295").beqUInt32 4294967295
#guard !(parse "4294967296").beqUInt32 0
#guard (parse "0").beqUSize 0
#guard !(parse "18446744073709551616").beqUSize 0

-- Signed: a negative operand is below every `AzNat` and equal to none.
#guard (parse "0").compareInt8 (-1) == .gt
#guard (parse "127").compareInt8 127 == .eq
#guard (parse "128").compareInt8 127 == .gt
#guard (parse "0").compareInt8 (-128) == .gt
#guard !(parse "128").beqInt8 (-128)
#guard (parse "127").beqInt8 127
#guard (parse "32767").compareInt16 32767 == .eq
#guard (parse "32768").compareInt16 32767 == .gt
#guard !(parse "32768").beqInt16 (-32768)
#guard (parse "2147483648").compareInt32 2147483647 == .gt
#guard (parse "2147483647").beqInt32 2147483647
#guard (parse "5").compareISize (-5) == .gt
#guard (parse "5").beqISize 5
#guard !(parse "5").beqISize (-5)

-- Against `Nat` / `Int` comparison, for every `UInt8` and `Int8` and `a ∈ [0, 300)`.
#guard (List.range 300).all fun a => (List.range 256).all fun u =>
  let x := parse (toString a)
  x.compareUInt8 u.toUInt8 == compare a u && x.beqUInt8 u.toUInt8 == (a == u)
#guard (List.range 300).all fun a => (List.range 256).all fun j =>
  let i : Int := (j : Int) - 128
  let x := parse (toString a)
  x.compareInt8 (Int8.ofInt i) == compare (a : Int) i &&
    x.beqInt8 (Int8.ofInt i) == ((a : Int) == i)

-- `eq_abs` and `partial_cmp_abs`: against `|i|`, so a negative operand counts by its magnitude.
#guard (parse "128").eqAbsInt8 (-128)
#guard (parse "128").compareAbsInt8 (-128) == .eq
#guard (parse "127").compareAbsInt8 (-128) == .lt
#guard (parse "32768").eqAbsInt16 (-32768)
#guard (parse "2147483648").eqAbsInt32 (-2147483648)
#guard (parse "2147483649").compareAbsInt32 (-2147483648) == .gt
#guard (parse "5").eqAbsISize (-5)
#guard (parse "5").compareAbsISize (-6) == .lt
#guard (parse "255").eqAbsUInt8 255
#guard !(parse "256").eqAbsUInt8 0
#guard (parse "65536").compareAbsUInt16 65535 == .gt
#guard (parse "4294967295").eqAbsUInt32 4294967295
#guard (parse "18446744073709551616").compareAbsUSize 0 == .gt
#guard (List.range 300).all fun a => (List.range 256).all fun j =>
  let i : Int := (j : Int) - 128
  let x := parse (toString a)
  x.compareAbsInt8 (Int8.ofInt i) == compare a i.natAbs &&
    x.eqAbsInt8 (Int8.ofInt i) == (a == i.natAbs) &&
    x.compareAbsUInt8 j.toUInt8 == compare a j && x.eqAbsUInt8 j.toUInt8 == (a == j)

end Azurite
