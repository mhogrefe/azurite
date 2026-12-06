/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Basic

@[expose] public section

/-!
# Poles as `NaN`

Without a negative zero, an `AzBigExpFloat` cannot tell the two one-sided limits at a pole apart,
so Malachite's `BigExponentFloat` gives `NaN` there, as it does for `1/0`. The trigonometric and
hyperbolic functions with poles (`tan`, `sec`, `csc`, `cot` at rational points, `coth`, `csch`,
`acsch` at `0`) are computed by a `…Lim` function, which gives the one-sided limit `±∞` there (the
value `AzFloat` uses), and `infiniteToNaN` turns that infinity into `NaN`. The exponent is
unbounded, so these functions are infinite exactly at their poles. The specification
(`Equiv/InfiniteToNaN.lean`): rounding a value and then applying `infiniteToNaN` is rounding the
value with its infinities replaced by `NaN`.
-/

namespace Azurite.AzBigExpFloat

/-- `NaN` for an infinite result, and the result otherwise. -/
def infiniteToNaN (r : AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering :=
  match r.1 with
  | infinity _ => (nan, .eq)
  | _ => r

end Azurite.AzBigExpFloat
