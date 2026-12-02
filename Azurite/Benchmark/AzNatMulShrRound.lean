/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.MulShrRound
import Azurite.Benchmark.AzNatOpSites

/-!
# `mulShrRound` against `(a * b).shiftRightRound`

For `n`-limb operands and `k = 64n + s`: the full product rounded (`full`), `mulShrRound`
(`msr`), and the short-product path forced with recursion base `n₀` (`high<n₀>`, no safety
check), to place the cutoff.  Nearest mode.  Output: `<n>,<s>;<variant>,<ns>;…`.
-/

open Azurite Azurite.Benchmark Azurite.Benchmark.AddMul Azurite.Benchmark.OpSites

namespace Azurite.Benchmark.MulShrRound

def run : IO Unit := do
  for n in [8, 16, 24, 32, 48, 64, 96, 128, 256, 512, 1024, 2048, 4096] do
    for s in [64] do
      let k := 64 * n + s
      let as := #[AzNat.ofNat (limbsNat n 1), AzNat.ofNat (limbsNat n 2)]
      let b := AzNat.ofNat (limbsNat n 3)
      let tf ← timeCase 0 (fun i => (as[i]! * b).shiftRightRound .Nearest k) (·.1.size)
      let tm ← timeCase 0 (fun i => AzNat.mulShrRound as[i]! b k .Nearest) (·.1.size)
      let mut line := s!"{n},{s};full,{tf};msr,{tm}"
      for n0 in [8, 16, 32, 64] do
        let th ← timeCase 0
          (fun i => (AzNat.mulHigh n0 as[i]! b n).shiftRightRound .Nearest s) (·.1.size)
        line := line ++ s!";high{n0},{th}"
      IO.println line
      (← IO.getStdout).flush
  -- unbalanced operands: `a` of `m` limbs, `b` of `n` limbs
  for (m, n) in [(4, 64), (8, 128), (16, 128), (32, 128), (64, 128), (32, 512), (128, 512),
      (256, 512)] do
    let k := 64 * n + 64
    let as := #[AzNat.ofNat (limbsNat m 1), AzNat.ofNat (limbsNat m 2)]
    let b := AzNat.ofNat (limbsNat n 3)
    let tf ← timeCase 0 (fun i => (as[i]! * b).shiftRightRound .Nearest k) (·.1.size)
    let tm ← timeCase 0 (fun i => AzNat.mulShrRound as[i]! b k .Nearest) (·.1.size)
    IO.println s!"unbalanced {m}x{n};full,{tf};msr,{tm}"
    (← IO.getStdout).flush

end Azurite.Benchmark.MulShrRound
