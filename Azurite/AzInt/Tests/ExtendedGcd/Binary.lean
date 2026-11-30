/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.ExtendedGcd.Binary

/-! Tests of `Azurite.AzInt.ExtendedGcd.Binary`. -/

open Azurite (AzNat)

section Tests

open Azurite Azurite.AzInt

/-- Parse a decimal string into an `AzNat` (exercises the real parse path;
works for any size). -/
private def parse (s : String) : AzNat := (AzNat.parse s).get!

/-- Bézout check: with `egcdBinary a b = (g, s, t)`, verify `g = gcd` and
`s·a + t·b = g` using the computable `AzInt` arithmetic. -/
private def bezoutOk (a b g : AzNat) : Bool :=
  let r := egcdBinary a b
  let s := r.2.1
  let t := r.2.2
  (r.1 == g) &&
    (AzInt.compare (s * AzInt.mkNorm true a + t * AzInt.mkNorm true b)
      (AzInt.mkNorm true g) == Ordering.eq)

-- gcd value + Bézout identity together
#guard bezoutOk (parse "0") (parse "0") (parse "0")
#guard bezoutOk (parse "0") (parse "7") (parse "7")
#guard bezoutOk (parse "7") (parse "0") (parse "7")
#guard bezoutOk (parse "1") (parse "1") (parse "1")
#guard bezoutOk (parse "6") (parse "4") (parse "2")
#guard bezoutOk (parse "12") (parse "8") (parse "4")
#guard bezoutOk (parse "54") (parse "24") (parse "6")
#guard bezoutOk (parse "48") (parse "18") (parse "6")
#guard bezoutOk (parse "100") (parse "75") (parse "25")
#guard bezoutOk (parse "17") (parse "13") (parse "1")
#guard bezoutOk (parse "1024") (parse "512") (parse "512")
#guard bezoutOk (parse "255") (parse "85") (parse "85")
#guard bezoutOk (parse "10000") (parse "2500") (parse "2500")
-- Coprime: coefficients give a Bézout identity for 1 (the modular-inverse case)
#guard bezoutOk (parse "7") (parse "15") (parse "1")
#guard bezoutOk (parse "9") (parse "4") (parse "1")
#guard bezoutOk (parse "35") (parse "64") (parse "1")
-- Powers of two: 2^128 vs 2^64 (gcd 2^64)
#guard bezoutOk (parse "340282366920938463463374607431768211456")
  (parse "18446744073709551616") (parse "18446744073709551616")
-- Multi-limb: 2^128−1 vs 2^64−1 (gcd 2^64−1)
#guard bezoutOk (parse "340282366920938463463374607431768211455")
  (parse "18446744073709551615") (parse "18446744073709551615")
-- 2^256·3·7 vs 2^256·5·7 (gcd 2^256·7)
#guard bezoutOk
  (parse "2431633873983640103894990685182446064918669677978451844828609264166175722438656")
  (parse "4052723123306066839824984475304076774864449463297419741381015440276959537397760")
  (parse "810544624661213367964996895060815354972889892659483948276203088055391907479552")
-- 2^128+1 vs 2^128−1 (coprime)
#guard bezoutOk (parse "340282366920938463463374607431768211457")
  (parse "340282366920938463463374607431768211455") (parse "1")

end Tests
