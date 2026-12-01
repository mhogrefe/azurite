/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Gcd
import Azurite.AzNat.ParseBase

/-!
# Tests for the GCD: the single-limb Euclidean path, the binary GCD and the half-binary rounds
-/

namespace Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!
private def G (a b : String) : String := toString (gcd (N a) (N b))

-- single limb (Euclid on `UInt64`)
#guard G "12" "18" == "6"
#guard G "18" "12" == "6"
#guard G "0" "5" == "5"
#guard G "5" "0" == "5"
#guard G "0" "0" == "0"
#guard G "1" "123456789" == "1"
#guard G "18446744073709551615" "18446744073709551615" == "18446744073709551615"
#guard G "18446744073709551615" "4294967295" == "4294967295"            -- 2^64−1 and 2^32−1
#guard G "18446744073709551614" "6" == "2"
#guard G "9223372036854775808" "6917529027641081856" == "2305843009213693952" -- 2^63, 3·2^61
#guard gcdUInt64 0 0 == 0
#guard gcdUInt64 7 0 == 7
#guard gcdUInt64 0 7 == 7
#guard gcdUInt64 1071 462 == 21
-- consecutive Fibonacci numbers F₉₃, F₉₂: the worst case for Euclid on 64 bits (91 steps)
#guard gcdUInt64 12200160415121876738 7540113804746346429 == 1
#guard G "12200160415121876738" "7540113804746346429" == "1"

-- across the one-limb boundary (binary GCD)
#guard G "18446744073709551616" "4" == "4"                              -- 2^64 and 4
#guard G "36893488147419103232" "18446744073709551616" == "18446744073709551616"
#guard G "340282366920938463463374607431768211455" "18446744073709551615"
  == "18446744073709551615"                                               -- 2^128−1, 2^64−1
#guard G "1000000000000000000000000000000000000" "1000000000000000000000" ==
  "1000000000000000000000"
#guard coprime (N "18446744073709551616") (N "3") == true
#guard coprime (N "18446744073709551616") (N "6") == false
#guard coprime (N "35") (N "64") == true
#guard coprime (N "35") (N "63") == false

-- half-binary GCD (MCA §1.6.3); the worked example of MCA Algorithm 1.22
private def ex := halfBinaryGcd 21 (N "1889826700059").toAzInt (N "421872857844").toAzInt 20
#guard ex.1 == 20
#guard ex.2.a = (N "1444544").toAzInt
#guard ex.2.b = (N "1086512").toAzInt
#guard ex.2.c = (N "349084").toAzInt
#guard ex.2.d = (N "1023711").toAzInt
-- the driver with a tiny fallback threshold, forcing the recursion (`Q`) or the quadratic word
-- rounds (`H`)
private def H (a b : String) : String := toString (gcdHalfBinaryWith 8 1000000 (N a) (N b))
private def Q (a b : String) : String := toString (gcdHalfBinaryWith 8 0 (N a) (N b))
#guard Q "1889826700059" "421872857844" == "3"
#guard Q "935" "714" == "17"
#guard Q "18446744073709551615" "4294967295" == "4294967295"
#guard Q "340282366920938463463374607431768211455" "18446744073709551615"
  == "18446744073709551615"
#guard H "1889826700059" "421872857844" == "3"
#guard H "935" "714" == "17"                                            -- MCA BinaryDivide example
#guard H "19" "2" == "1"
#guard H "0" "12" == "12"
#guard H "12" "0" == "12"
#guard H "18446744073709551615" "4294967295" == "4294967295"
#guard H "340282366920938463463374607431768211455" "18446744073709551615"
  == "18446744073709551615"
private def big : AzNat := (N "123456789012345678901234567890123456789") <<< 200
#guard gcdHalfBinaryWith 8 0 (big * N "1000003") (big * N "1000004") = big
#guard gcdHalfBinaryWith 8 0 (N "3" <<< 300) (N "9" <<< 280) = N "3" <<< 280
#guard gcdHalfBinaryWith 8 1000000 (big * N "1000003") (big * N "1000004") = big
#guard gcdHalfBinaryWith 8 1000000 (N "3" <<< 300) (N "9" <<< 280) = N "3" <<< 280
#guard gcdHalfBinaryWith 64 1000000 (big * N "6") (big * N "4") = big * N "2"
-- the dispatcher above its threshold: `gcd (n k) (n (k + 1)) = n`, powers of two, neighbours
private def huge : AzNat := big <<< 900
#guard gcd (huge * N "1000003") (huge * N "1000004") = huge
#guard gcd (huge * N "6") (huge * N "4") = huge * N "2"
#guard gcd (N "7" <<< 1500) (N "5" <<< 1500) = N "1" <<< 1500
#guard toString (gcd (N "1" <<< 1400) ((N "1" <<< 1400) + N "1")) == "1"
#guard coprime ((N "1" <<< 1300) + N "3") ((N "1" <<< 1300) + N "4") == true


-- the quadratic half-binary rounds when the even operand carries a large power of two (the word
-- base case cannot progress on a low window divisible by `2^62`; the normalization case strips it)
#guard G "265613988875874769338781322035779626829233452653394495974574961739092490901302182994384699044001"
  "16069380442589902755419620923411626025222029937827928353013760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  == "1"                                                                      -- 3^200, 5^100·2^300
#guard G "926888454802814296233914460079520723236295610087111414672676099577127360321004640144229249"
  "53542667767320137136957194733695523240675516644303910095916796806768197840059745091093073580181003650274088764643517862790904920195436992503373288226093079715854487013242786010890240000000000000000000000000000000000000000"
  == "1798465042647412146620280340569649349251249"                           -- 7^50·3^100, 7^50·5^40·2^500
#guard G "140176874555994497015117852039258435549658824320345534946795714640249853109759054432051411103425475981568496067172345899841037038352072473155585024"
  "5016456510113118655434598811035278955030765345404790744303017523831112055108147451509157692220295382716162651878526895249385292291816524375083746691371804094271873160484737966720260389217684476157468082176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  == "1024"                                                                   -- 3^300·2^10, 5^120·2^800

end Azurite.AzNat

section Tests

open Azurite Azurite.AzNat

private def n (k : Nat) : AzNat := ofLimbs (go k #[])
where go (k : Nat) (acc : Array UInt64) : Array UInt64 :=
  if k = 0 then acc
  else go (k / 2 ^ 64) (acc.push (UInt64.ofNat k))
  termination_by k

#guard AzNat.toString (gcd (n 0) (n 0)) == "0"
#guard AzNat.toString (gcd (n 0) (n 7)) == "7"
#guard AzNat.toString (gcd (n 7) (n 0)) == "7"
#guard AzNat.toString (gcd (n 1) (n 1)) == "1"
#guard AzNat.toString (gcd (n 6) (n 4)) == "2"
#guard AzNat.toString (gcd (n 12) (n 8)) == "4"
#guard AzNat.toString (gcd (n 54) (n 24)) == "6"
#guard AzNat.toString (gcd (n 48) (n 18)) == "6"
#guard AzNat.toString (gcd (n 100) (n 75)) == "25"
#guard AzNat.toString (gcd (n 17) (n 13)) == "1"
#guard AzNat.toString (gcd (n 1024) (n 512)) == "512"
#guard AzNat.toString (gcd (n 7) (n 7)) == "7"
#guard AzNat.toString (gcd (n 255) (n 85)) == "85"
#guard AzNat.toString (gcd (n 10000) (n 2500)) == "2500"
-- Powers of two
#guard AzNat.toString (gcd (n (2^128)) (n (2^64))) == "18446744073709551616"
-- Multi-limb: (2^128 - 1) = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417 * ...
-- gcd with (2^64 - 1) = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417
#guard AzNat.toString (gcd (n (2^128 - 1)) (n (2^64 - 1))) == "18446744073709551615"
-- Large with shared factor (huge 2^256-scale target: left as an algorithm-level
-- equality rather than a string literal, for readability)
#guard gcd (n (2^256 * 3 * 7)) (n (2^256 * 5 * 7)) = n (2^256 * 7)
-- Coprime multi-limb
#guard AzNat.toString (gcd (n (2^128 + 1)) (n (2^128 - 1))) == "1"

-- Unbalanced operands: balanced by remainder steps first (`gcdUnbalanced`)
#guard AzNat.toString (gcd (n (2^1000 * 3)) (n 7)) == "1"
#guard AzNat.toString (gcd (n 7) (n (2^1000 * 21))) == "7"
#guard AzNat.toString (gcd (n (2^1000 + 1)) (n 0)) == AzNat.toString (n (2^1000 + 1))
#guard AzNat.toString (gcd (n 0) (n (2^1000 + 1))) == AzNat.toString (n (2^1000 + 1))
#guard gcd (n (2^3000 * 15 * (2^200 + 1))) (n (9 * (2^200 + 1))) = n (3 * (2^200 + 1))
#guard gcd (n (3^5000)) (n (3^40 * 2^70)) = n (3^40)
#guard coprime (n 1) (n (2^100000 * 3)) = true

-- coprime tests
#guard coprime (n 1) (n 1) = true
#guard coprime (n 3) (n 5) = true
#guard coprime (n 6) (n 4) = false   -- both even, short-circuit
#guard coprime (n 9) (n 6) = false    -- gcd(9,6) = 3
#guard coprime (n 9) (n 4) = true     -- gcd(9,4) = 1
#guard coprime (n 7) (n 15) = true
#guard coprime (n 0) (n 1) = true
#guard coprime (n 0) (n 0) = false
#guard coprime (n 17) (n 13) = true
#guard coprime (n 100) (n 21) = true
#guard coprime (n (2^128 + 1)) (n (2^128 - 1)) = true

end Tests
