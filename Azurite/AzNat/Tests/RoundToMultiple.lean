/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.RoundToMultiple
import Azurite.AzNat.Instances

namespace Azurite.AzNat

private def rtm (x y : Nat) (m : RoundingMode) : Nat × Ordering :=
  let r := roundToMultiple (ofNat x) (ofNat y) m
  (r.1.toNat, r.2)

private def rtp (x k : Nat) (m : RoundingMode) : Nat × Ordering :=
  let r := roundToMultipleOfPowerOf2 (ofNat x) k m
  (r.1.toNat, r.2)

-- Malachite's `round_to_multiple`
#guard rtm 5 3 .Floor == (3, .lt)
#guard rtm 5 3 .Ceiling == (6, .gt)
#guard rtm 5 3 .Down == (3, .lt)
#guard rtm 5 3 .Up == (6, .gt)
#guard rtm 5 3 .Nearest == (6, .gt)
#guard rtm 4 3 .Nearest == (3, .lt)
#guard rtm 6 3 .Up == (6, .eq)
#guard rtm 6 4 .Nearest == (8, .gt)
#guard rtm 10 4 .Nearest == (8, .lt)
#guard rtm 14 4 .Nearest == (16, .gt)
#guard rtm 0 7 .Ceiling == (0, .eq)
#guard rtm 0 0 .Up == (0, .eq)
#guard rtm 5 0 .Floor == (0, .lt)
#guard rtm 5 0 .Ceiling == (0, .lt)
#guard rtm (10 ^ 40 + 1) (10 ^ 20) .Ceiling == (10 ^ 40 + 10 ^ 20, .gt)
#guard rtm (10 ^ 40 + 5 * 10 ^ 19) (10 ^ 20) .Nearest == (10 ^ 40, .lt)
#guard rtm (10 ^ 40 + 15 * 10 ^ 19) (10 ^ 20) .Nearest == (10 ^ 40 + 2 * 10 ^ 20, .gt)
#guard rtm (2 ^ 200 - 1) (2 ^ 100 + 7) .Floor == ((2 ^ 200 - 1) / (2 ^ 100 + 7) * (2 ^ 100 + 7), .lt)

-- Malachite's `round_to_multiple_of_power_of_2`
#guard rtp 10 2 .Floor == (8, .lt)
#guard rtp 10 2 .Ceiling == (12, .gt)
#guard rtp 10 2 .Nearest == (8, .lt)
#guard rtp 14 2 .Nearest == (16, .gt)
#guard rtp 12 2 .Nearest == (12, .eq)
#guard rtp 6 2 .Nearest == (8, .gt)
#guard rtp 7 0 .Up == (7, .eq)
#guard rtp 0 10 .Up == (0, .eq)
#guard rtp (2 ^ 200 + 1) 100 .Up == (2 ^ 200 + 2 ^ 100, .gt)
#guard rtp (2 ^ 200 + 2 ^ 99) 100 .Nearest == (2 ^ 200, .lt)
#guard rtp (2 ^ 200 + 3 * 2 ^ 99) 100 .Nearest == (2 ^ 200 + 2 ^ 101, .gt)

-- the bit-level version against the rounded shift, across limb boundaries
private def chkp (x k : Nat) : Bool :=
  [RoundingMode.Floor, .Ceiling, .Down, .Up, .Nearest].all fun m =>
    let r := roundToMultipleOfPowerOf2 (ofNat x) k m
    let s := (ofNat x).shiftRightRound m k
    r.1.toNat == s.1.toNat * 2 ^ k && r.2 == s.2

#guard chkp (2 ^ 130 - 1) 64
#guard chkp (2 ^ 130 - 1) 65
#guard chkp (2 ^ 130 - 1) 128
#guard chkp (2 ^ 130 - 1) 130
#guard chkp (2 ^ 130 - 1) 131
#guard chkp (2 ^ 130 - 1) 500
#guard chkp (2 ^ 128 + 2 ^ 63) 64
#guard chkp (3 * 2 ^ 63) 64
#guard chkp (2 ^ 64 + 2 ^ 63) 64
#guard chkp (3 ^ 200) 1
#guard chkp (3 ^ 200) 63
#guard chkp (3 ^ 200) 64
#guard chkp (3 ^ 200) 200
#guard chkp (3 ^ 200) 317
#guard chkp (3 ^ 200) 318
#guard chkp (5 * 2 ^ 191) 192
#guard chkp (7 * 2 ^ 191) 192
#guard chkp 0 70

end Azurite.AzNat
