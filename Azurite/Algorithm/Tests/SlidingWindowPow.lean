/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Algorithm.SlidingWindowPow

/-! Tests of `Azurite.Algorithm.SlidingWindowPow`. -/

namespace Azurite

section Tests

#guard slidingWindowPow (2 : ℕ) 0 = 1
#guard slidingWindowPow (2 : ℕ) 1 = 2
#guard slidingWindowPow (2 : ℕ) 3 = 8
#guard slidingWindowPow (2 : ℕ) 10 = 1024
#guard slidingWindowPow (3 : ℕ) 5 = 243
#guard slidingWindowPow (3 : ℕ) 3 = 27
#guard slidingWindowPow (5 : ℕ) 3 = 125
#guard slidingWindowPow (1 : ℕ) 100 = 1
#guard slidingWindowPow (7 : ℕ) 13 = 96889010407
#guard slidingWindowPow (2 : ℕ) 64 = 18446744073709551616

-- Cross-check against `fastPow` over a range of bases and exponents.
#guard (List.range 40).all (fun n => (List.range 6).all (fun a => slidingWindowPow (a : ℕ) n == fastPow (a : ℕ) n))

-- Cross-check against the reference power for a few larger exponents.
#guard [100, 255, 256, 1000, 4095].all (fun n => slidingWindowPow (3 : ℕ) n == 3 ^ n)

/-- A symbolic value recording the exact tree of binary multiplications performed (squaring goes
through the default `Square` instance, i.e. `x * x`, so it shows up as a `mul` node too). -/
inductive PowExpr where
  | base
  | mul (x y : PowExpr)
  deriving DecidableEq, Repr

instance : Mul PowExpr := ⟨PowExpr.mul⟩
instance : One PowExpr := ⟨PowExpr.base⟩

/-- Total number of binary multiplications (including squarings) in the operation tree. -/
def PowExpr.opCount : PowExpr → ℕ
  | .base => 0
  | .mul x y => x.opCount + y.opCount + 1

-- Cubing is exactly `(a · a) · a`: one squaring (`a · a`) followed by one multiplication.
#guard slidingWindowPow PowExpr.base 3 = .mul (.mul .base .base) .base
#guard (slidingWindowPow PowExpr.base 3).opCount = 2

end Tests

end Azurite
