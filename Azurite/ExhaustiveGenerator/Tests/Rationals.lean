/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Rationals

namespace Azurite

/-! ### Guards pinning the order to Malachite's doctests -/

-- `exhaustive_positive_rationals` (first 19 of the doctest prefix).
#guard ((List.range 19).map (fun i => AzRat.toString (positiveRationals i))) ==
  ["1", "1/2", "2", "1/3", "3/2", "2/3", "3", "1/4", "4/3", "3/5", "5/2", "2/5",
   "5/3", "3/4", "4", "1/5", "5/4", "4/7", "7/3"]

-- `exhaustive_non_negative_rationals` (first 10).
#guard ((List.range 10).map (fun i => AzRat.toString (nonnegativeRationals i))) ==
  ["0", "1", "1/2", "2", "1/3", "3/2", "2/3", "3", "1/4", "4/3"]

-- `exhaustive_negative_rationals` (first 10).
#guard ((List.range 10).map (fun i => AzRat.toString (negativeRationals i))) ==
  ["-1", "-1/2", "-2", "-1/3", "-3/2", "-2/3", "-3", "-1/4", "-4/3", "-3/5"]

-- `exhaustive_nonzero_rationals` (first 10).
#guard ((List.range 10).map (fun i => AzRat.toString (nonzeroRationals i))) ==
  ["1", "-1", "1/2", "-1/2", "2", "-2", "1/3", "-1/3", "3/2", "-3/2"]

-- `exhaustive_rationals` (first 10).
#guard ((List.range 10).map (fun i => AzRat.toString (rationals i))) ==
  ["0", "1", "-1", "1/2", "-1/2", "2", "-2", "1/3", "-1/3", "3/2"]

/-! ### Generator previews (Malachite doctests) -/

#guard ((ExhaustiveGenerator.firstN {q : AzRat // 0 < q} 7).map (·.val.toString)) ==
  ["1", "1/2", "2", "1/3", "3/2", "2/3", "3"]
#guard ((ExhaustiveGenerator.firstN {q : AzRat // q < 0} 7).map (·.val.toString)) ==
  ["-1", "-1/2", "-2", "-1/3", "-3/2", "-2/3", "-3"]
#guard ((ExhaustiveGenerator.firstN {q : AzRat // 0 ≤ q} 7).map (·.val.toString)) ==
  ["0", "1", "1/2", "2", "1/3", "3/2", "2/3"]
#guard ((ExhaustiveGenerator.firstN {q : AzRat // q ≠ 0} 7).map (·.val.toString)) ==
  ["1", "-1", "1/2", "-1/2", "2", "-2", "1/3"]
#guard ((ExhaustiveGenerator.firstN AzRat 7).map (·.toString)) ==
  ["0", "1", "-1", "1/2", "-1/2", "2", "-2"]

end Azurite
