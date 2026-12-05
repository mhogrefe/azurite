/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.Basic
import Azurite.AzInt.Parse

/-! Tests of the `AzInt` comparisons with `UInt32`, `UInt16`, `UInt8`, `USize` and the signed
types `Int32`, `Int16`, `Int8`, `ISize` (Malachite's `PartialEq<T>` and `PartialOrd<T>`). -/

namespace Azurite

private def Z (s : String) : AzInt := (AzInt.parse s).get!

-- Unsigned operands.
#guard (Z "-1").compareUInt8 0 == .lt
#guard (Z "255").compareUInt8 255 == .eq
#guard (Z "256").compareUInt8 255 == .gt
#guard (Z "128").beqUInt8 128
#guard !(Z "-128").beqUInt8 128
#guard !(Z "256").beqUInt8 0
#guard (Z "65535").compareUInt16 65535 == .eq
#guard !(Z "-65536").beqUInt16 0
#guard (Z "4294967295").beqUInt32 4294967295
#guard (Z "-4294967295").compareUInt32 4294967295 == .lt
#guard (Z "18446744073709551616").compareUSize 0 == .gt -- 2^64
#guard (Z "7").beqUSize 7

-- Signed operands, including each type's minimum.
#guard (Z "-128").beqInt8 (-128)
#guard (Z "-129").compareInt8 (-128) == .lt
#guard (Z "-127").compareInt8 (-128) == .gt
#guard !(Z "128").beqInt8 (-128)
#guard (Z "-32768").beqInt16 (-32768)
#guard (Z "-32769").compareInt16 (-32768) == .lt
#guard (Z "-2147483648").compareInt32 (-2147483648) == .eq
#guard (Z "2147483648").compareInt32 2147483647 == .gt
#guard !(Z "-4294967296").beqInt32 0
#guard (Z "-5").compareISize (-5) == .eq
#guard (Z "-6").compareISize (-5) == .lt
#guard (Z "-18446744073709551616").compareISize (-1) == .lt -- -2^64

-- Against `Int` comparison, for every `UInt8` and `Int8` and `z ∈ [-300, 300]`.
#guard (List.range 601).all fun k => (List.range 256).all fun u =>
  let z : Int := (k : Int) - 300
  let x := Z (toString z)
  x.compareUInt8 u.toUInt8 == compare z (u : Int) && x.beqUInt8 u.toUInt8 == (z == (u : Int))
#guard (List.range 601).all fun k => (List.range 256).all fun j =>
  let z : Int := (k : Int) - 300
  let i : Int := (j : Int) - 128
  let x := Z (toString z)
  x.compareInt8 (Int8.ofInt i) == compare z i && x.beqInt8 (Int8.ofInt i) == (z == i)

end Azurite
