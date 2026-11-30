/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.IsPrimeAprcl

/-! Tests of `Azurite.AzNat.Prime.IsPrimeAprcl`. -/

section Tests

open Azurite Azurite.AzNat

private def parse' (s : String) : AzNat := (AzNat.parse s).get!

-- the trial-division path
#guard isPrimeAprcl (parse' "0") == false
#guard isPrimeAprcl (parse' "1") == false
#guard isPrimeAprcl (parse' "2") == true
#guard isPrimeAprcl (parse' "97") == true
#guard isPrimeAprcl (parse' "7919") == true
#guard isPrimeAprcl (parse' "104729") == true
#guard isPrimeAprcl (parse' "104730") == false
#guard isPrimeAprcl (parse' "2147483647") == true          -- 2^31 − 1
#guard isPrimeAprcl (parse' "2147483649") == false         -- 3·715827883
#guard isPrimeAprcl (parse' "825265") == false             -- Carmichael, 5 factors
-- above the cutoff: Miller–Rabin rejections (a semiprime, 2^64 + 1)
#guard isPrimeAprcl (parse' "4295360521") == false         -- 65539·65539
#guard isPrimeAprcl (parse' "18446744073709551617") == false
-- above the cutoff: APR-CL verdicts
#guard isPrimeAprcl (parse' "4294967311") == true          -- least prime above 2^32
#guard isPrimeAprcl (parse' "2305843009213693951") == true -- 2^61 − 1
#guard isPrimeAprcl (parse' "1000000000000000009") == true
-- a strong pseudoprime to the first twelve prime bases: passes Miller–Rabin, refuted by APR-CL
#guard isPrimeAprcl (parse' "3317044064679887385961981") == false

end Tests
