/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.RoundToMultiple
import Azurite.AzNat.Instances
import Azurite.Benchmark.AzNatOpSites

/-!
# `roundToMultipleOfPowerOf2` and `roundToMultiple` against their shift and multiply forms

`roundToMultipleOfPowerOf2 x k mode` (low bits only) against
`((x.shiftRightRound mode k).1 <<< k, …)`, and `roundToMultiple x y mode` (one division, then
`x - r` or `x - r + y`) against `y * (x.divRound y mode).1`, for `x` of `n` limbs.
Output: `<case>,<n>,<k or limbs of y>;new,<ns>;old,<ns>`.
-/

open Azurite Azurite.Benchmark Azurite.Benchmark.AddMul Azurite.Benchmark.OpSites

namespace Azurite.Benchmark.RoundToMultiple

def run : IO Unit := do
  for n in [1, 4, 16, 64, 256, 1024, 4096] do
    let xs := #[AzNat.ofNat (limbsNat n 1), AzNat.ofNat (limbsNat n 2)]
    for k in [10, 32 * n + 5, 64 * n - 10] do
      for m in [RoundingMode.Floor, .Ceiling, .Nearest] do
        let tn ← timeCase 0 (fun i => AzNat.roundToMultipleOfPowerOf2 xs[i]! k m) (·.1.limbs.size)
        let tOld ← timeCase 0 (fun i =>
          let r := xs[i]!.shiftRightRound m k
          (r.1 <<< k, r.2)) (·.1.limbs.size)
        IO.println s!"pow2 {repr m},{n},{k};new,{tn};old,{tOld}"
        (← IO.getStdout).flush
    for d in [1, max 1 (n / 2)] do
      let y := AzNat.ofNat (limbsNat d 7)
      for m in [RoundingMode.Floor, .Nearest] do
        let tn ← timeCase 0 (fun i => AzNat.roundToMultiple xs[i]! y m) (·.1.limbs.size)
        let tOld ← timeCase 0 (fun i =>
          let r := xs[i]!.divRound y m
          (y * r.1, r.2)) (·.1.limbs.size)
        IO.println s!"mult {repr m},{n},{d};new,{tn};old,{tOld}"
        (← IO.getStdout).flush

end Azurite.Benchmark.RoundToMultiple
