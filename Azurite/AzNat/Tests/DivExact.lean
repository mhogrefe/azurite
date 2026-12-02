/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.DivExact
import Azurite.AzNat.Instances

namespace Azurite.AzNat

private def chk (q y : Nat) : Bool :=
  (divExact (ofNat (q * y)) (ofNat y)).toNat == q

/-- The low-end loop forced, for an odd multi-limb `y`. -/
private def chkMulti (q y : Nat) : Bool :=
  (divExactMulti (ofNat (q * y)) (ofNat y)).toNat == q

#guard (limbInverse 3) * 3 == 1
#guard (limbInverse 12345678901) * 12345678901 == 1
#guard (limbInverse 18446744073709551615) * 18446744073709551615 == 1
#guard (limbInverse 1) == 1
#guard divExact (ofNat 56) (ofNat 8) == ofNat 7
#guard divExact (ofNat 5) 0 == 0
#guard chk 0 7
#guard chk 7 1
#guard chk 123456789 1000
#guard chk (3 ^ 300) 7
#guard chk (3 ^ 300) (2 ^ 64 - 1)
#guard chk (3 ^ 300) (5 * 2 ^ 70)
#guard chk (3 ^ 300) (2 ^ 200)
#guard chk (5 ^ 200) (3 ^ 100)
#guard chk (5 ^ 200) (3 ^ 100 * 2 ^ 37)
#guard chk (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chk 1 (7 ^ 50)
#guard chk (11 ^ 90) (2 ^ 63 + 1)

-- multi-limb odd divisors (the low-end loop: divisor fitting below the top, and reaching past it)
#guard chk (3 ^ 300) (2 ^ 64 + 1)
#guard chk (3 ^ 300) (5 ^ 100)
#guard chk (5 ^ 100) (3 ^ 300)
#guard chk 1 (3 ^ 300)
#guard chk 0 (3 ^ 300)
#guard chk (2 ^ 3000 - 1) (2 ^ 700 + 3)
#guard chk (7 ^ 500) (11 ^ 400)
#guard chk (2 ^ 128 - 1) (2 ^ 128 - 1)
#guard chk (2 ^ 192 - 1) (2 ^ 128 + 1)
#guard chk (3 ^ 1000) (5 ^ 900 * 2 ^ 70)
#guard chk (3 ^ 5000) (7 ^ 4000)
#guard chk (13 ^ 4000) (7 ^ 400)
-- two rows at a time: two-limb divisors, odd and even quotient lengths, all-ones limbs (borrows)
#guard chk (2 ^ 64 - 1) (2 ^ 128 - 3)
#guard chk (2 ^ 128 - 1) (2 ^ 128 - 3)
#guard chk (2 ^ 192 - 1) (2 ^ 128 - 3)
#guard chk (2 ^ 256 - 1) (2 ^ 128 - 3)
#guard chk (2 ^ 320 - 1) (2 ^ 128 - 1)
#guard chk (2 ^ 640 - 1) (2 ^ 192 - 1)
#guard chk (3 ^ 200) (2 ^ 127 + 1)
#guard chk (3 ^ 201) (2 ^ 127 + 1)
#guard chk (7 ^ 333) (3 ^ 81)
#guard chk (7 ^ 334) (3 ^ 82)
-- the low-end loop forced, quotient of 1–9 limbs over divisors of 2–9 limbs: whole double rows,
-- truncated double rows (with and without the divisor limb above the window) and single rows
#guard (List.range 9).all fun k => (List.range 8).all fun d =>
  chkMulti (2 ^ (64 * (k + 1)) - 1) (2 ^ (64 * (d + 2)) - 3) &&
    chkMulti (3 ^ (40 * (k + 1))) (5 ^ (27 * (d + 2)) * 7)
-- long quotients over divisors of 3 to 48 limbs (the widened dispatch)
#guard chk (3 ^ 1000) (2 ^ 130 + 1)
#guard chk (3 ^ 8000) (7 ^ 1090)
#guard chk (2 ^ 6400 - 1) (2 ^ 1600 - 1)

end Azurite.AzNat
