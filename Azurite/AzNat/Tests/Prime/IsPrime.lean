/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.IsPrime

/-! Tests of `Azurite.AzNat.Prime.IsPrime`. -/

section Tests

open Azurite Azurite.AzNat

private def parse' (s : String) : AzNat := (AzNat.parse s).get!

#guard isPrime (parse' "0") == false
#guard isPrime (parse' "1") == false
#guard isPrime (parse' "2") == true
#guard isPrime (parse' "97") == true
#guard isPrime (parse' "104729") == true
#guard isPrime (parse' "104730") == false
#guard isPrime (parse' "2147483647") == true          -- 2^31 − 1
#guard isPrime (parse' "825265") == false             -- Carmichael, 5 factors
#guard isPrime (parse' "18446744073709551617") == false
#guard isPrime (parse' "2305843009213693951") == true -- 2^61 − 1
-- strong pseudoprimes to the twelve bases: the certificate search gives up, APR-CL decides
#guard isPrime (parse' "3317044064679887385961981") == false
#guard isPrime (parse' "318665857834031151167461") == false
-- 33 to 63 bits: Lucas certificates (primes), Miller–Rabin (composites)
#guard isPrime (parse' "4294967311") == true && isPrime (parse' "4294967313") == false
#guard isPrime (parse' "9223372036854775783") == true    -- the largest prime below 2^63
#guard isPrime (parse' "9223372036854775807") == false   -- 2^63 − 1
#guard isPrime (parse' "3215031751") == false            -- strong pseudoprime to 2, 3, 5, 7
#guard isPrime (parse' "341550071728321") == false       -- strong pseudoprime to 2, …, 17
-- 64 bits: the general path
#guard isPrime (parse' "18446744073709551557") == true   -- the largest prime below 2^64
-- above 80 bits: by elliptic curve certificates
#guard isPrime (parse' "1000000000000000000000007") == true
#guard isPrime (ofNat (2 ^ 127 - 1)) == true
#guard isPrime (ofNat (10 ^ 50 + 151)) == true
#guard isPrime (ofNat (10 ^ 100 + 267)) == true
#guard isPrime (ofNat ((10 ^ 50 + 151) * (10 ^ 50 + 447))) == false
#guard isPrime (ofNat (10 ^ 100 + 269)) == false
-- the fallback of APR-CL, directly
#guard ecppOrNaive (parse' "34359738421") == true            -- 36 bits: trial division
#guard ecppOrNaive (parse' "1000000000039") == true          -- 40 bits: certificate
#guard ECPP.provePrime (parse' "1000000000039") ecppFallbackParams
#guard ECPP.provePrime (parse' "1125899906842679") ecppFallbackParams   -- 51 bits
#guard ecppOrNaive (parse' "1125899906842679") == true
#guard ecppOrNaive (parse' "1000000000000000000000007") == true
#guard ecppOrNaive (parse' "1125899906842681") == false

end Tests
