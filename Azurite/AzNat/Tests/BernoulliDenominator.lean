/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.BernoulliDenominator
import Azurite.AzNat.ToStringBase

namespace Azurite.AzNat

/-! `#guard` tests for `bernoulliNumberDenominator`; expected values from Python (exact Bernoulli
numbers by the recurrence for `n ≤ 60`, the von Staudt–Clausen product beyond). -/

private def D (n : Nat) : String := (bernoulliNumberDenominator n).toString

-- Malachite's examples
#guard D 0 == "1"
#guard D 1 == "2"
#guard D 3 == "1"
#guard D 12 == "2730"
#guard D 1000 == "342999030"

-- denominators of B_0, …, B_60 (checked against the exact Bernoulli numbers)
#guard (List.range 61).map D == ["1", "2", "6", "1", "30", "1", "42", "1", "30", "1", "66", "1",
  "2730", "1", "6", "1", "510", "1", "798", "1", "330", "1", "138", "1", "2730", "1", "6", "1",
  "870", "1", "14322", "1", "510", "1", "6", "1", "1919190", "1", "6", "1", "13530", "1", "1806",
  "1", "690", "1", "282", "1", "46410", "1", "66", "1", "1590", "1", "798", "1", "870", "1", "354",
  "1", "56786730"]

-- larger indices: many divisors (5040, 720720) and n = 10^4, 10^6
#guard D 5040 == "1520038371910163024272084596792024938493098335890"
#guard D 10000 == "2338224387510"
#guard D 720720 ==
  "18032420981366174036276830327440868165192522539901096014624371570660866056764584" ++
  "01806269865232873095138146210634332410317591885037589708869541207369916371793985" ++
  "701096750146464842229232786571609836773779621227343176417379009783159710"
#guard D 1000000 == "936123257411127577818510"

end Azurite.AzNat
