/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.PerfectPower
import Azurite.AzInt.Parse
import Azurite.AzInt.ToString

/-! Tests of `Azurite.AzInt.PerfectPower` (Malachite's `ExpressAsPower` and `IsPower` for
`Integer`). -/

section Tests

open Azurite

private def Z (s : String) : AzInt := (AzInt.parse s).get!

/-- `expressAsPower` with the root printed. -/
private def eap (s : String) : Option (String × Nat) :=
  (AzInt.expressAsPower (Z s)).map fun (x, k) => (toString x, k)

private def ipp (s : String) : Bool := AzInt.isPerfectPower (Z s)

#guard eap "0" == some ("0", 2)
#guard eap "1" == some ("1", 2)
#guard eap "-1" == some ("-1", 3)
#guard eap "-8" == some ("-2", 3)
#guard eap "-16" == none
#guard eap "-512" == some ("-2", 9)
#guard eap "-64" == some ("-4", 3)
#guard eap "-59049" == some ("-9", 5)                                    -- -(3^10)
#guard eap "6" == none
#guard eap "1267650600228229401496703205376" == some ("2", 100)          -- 2^100
#guard eap "-1267650600228229401496703205376" == some ("-16", 25)       -- -(2^100) = (-16)^25
#guard eap "-40564819207303340847894502572032" == some ("-2", 105)      -- -(2^105)
#guard eap "-2" == none
#guard eap "64" == some ("2", 6)
#guard eap "-27" == some ("-3", 3)
#guard eap "-36" == none

#guard ipp "0"
#guard ipp "1"
#guard ipp "-1"
#guard ipp "-8"
#guard !ipp "-16"
#guard ipp "-512"
#guard ipp "-64"
#guard ipp "-59049"
#guard !ipp "6"
#guard ipp "1267650600228229401496703205376"
#guard ipp "-1267650600228229401496703205376"
#guard eap "-18446744073709551616" == none                               -- -(2^64)
#guard !ipp "-18446744073709551616"
#guard ipp "-40564819207303340847894502572032"
#guard !ipp "-2"
#guard !ipp "-36"

-- against brute force on `[-300, 300]`: some `x ^ k = z` with `1 < k ≤ 9`, `|x| ≤ 20`
private def brute (z : Int) : Bool :=
  z == 0 || z == 1 || z == -1 ||
    (List.range 21).any fun a => (List.range 10).any fun k =>
      1 < k && ((a : Int) ^ k == z || (-(a : Int)) ^ k == z)

#guard (List.range 601).all fun i =>
  let z : Int := (i : Int) - 300
  AzInt.isPerfectPower (Z (toString z)) == brute z &&
    match AzInt.expressAsPower (Z (toString z)) with
    | none => !brute z
    | some (x, k) => 1 < k && (toString x |>.toInt!) ^ k == z && (z ≥ 0 || k % 2 == 1)

end Tests
