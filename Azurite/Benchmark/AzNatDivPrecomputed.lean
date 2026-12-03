/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.DivPrecomputed
import Azurite.AzNat.Instances
import Azurite.Benchmark.AzNatOpSites

/-!
# Division with precomputed divisor data against plain division

For a divisor of `d` limbs and a dividend of `m` limbs: `DivPrecomputed.divMod` with the data
made beforehand (`pre`), `divMod` (`plain`), the data made in every call (`fresh`, the cost of a
single division through the API, including the Newton reciprocal), and the quotient-only and
remainder-only pairs.  Two divisors and two dividends alternate, so nothing is hoisted.  Output:
`pre,<d>,<m>;pre,<ns>;plain,<ns>;fresh,<ns>;divPre,<ns>;div,<ns>;modPre,<ns>;mod,<ns>`.
-/

open Azurite Azurite.Benchmark Azurite.Benchmark.AddMul Azurite.Benchmark.OpSites

namespace Azurite.Benchmark.DivPrecomputed

def run : IO Unit := do
  let cases : List (Nat × List Nat) :=
    [(1, [1, 2, 4, 16, 256]), (2, [2, 3, 4, 16, 256]), (3, [3, 4, 6, 12, 48]),
     (8, [8, 9, 16, 32, 128]), (32, [32, 33, 64, 128, 512]), (128, [128, 129, 256, 512, 2048]),
     (512, [512, 513, 1024, 2048, 8192]), (1024, [1024, 1025, 2048, 4096, 8192, 16384]),
     (2048, [2048, 2049, 4096, 8192, 16384, 32768]),
     (4096, [4096, 4097, 8192, 16384, 32768, 65536]),
     (8192, [8192, 8193, 16384, 32768, 65536])]
  for (d, ms) in cases do
    let ys := #[AzNat.ofNat (limbsNat d 9), AzNat.ofNat (limbsNat d 10)]
    let cs := ys.map AzNat.DivPrecomputed.make
    for m in ms do
      let xs := #[AzNat.ofNat (limbsNat m 1), AzNat.ofNat (limbsNat m 2)]
      let tp ← timeCase 0 (fun i => (cs[i]!.divMod xs[i]!).2) (·.limbs.size)
      let tn ← timeCase 0 (fun i => (AzNat.divMod xs[i]! ys[i]!).2) (·.limbs.size)
      let tf ← timeCase 0 (fun i => ((AzNat.DivPrecomputed.make ys[i]!).divMod xs[i]!).2)
        (·.limbs.size)
      let tdp ← timeCase 0 (fun i => cs[i]!.div xs[i]!) (·.limbs.size)
      let td ← timeCase 0 (fun i => xs[i]! / ys[i]!) (·.limbs.size)
      let tmp ← timeCase 0 (fun i => cs[i]!.mod xs[i]!) (·.limbs.size)
      let tm ← timeCase 0 (fun i => xs[i]! % ys[i]!) (·.limbs.size)
      for i in [0, 1] do
        if cs[i]!.divMod xs[i]! != AzNat.divMod xs[i]! ys[i]! then IO.eprintln s!"BUG {d} {m}"
      IO.println (s!"pre,{d},{m};pre,{tp};plain,{tn};fresh,{tf};divPre,{tdp};div,{td};" ++
        s!"modPre,{tmp};mod,{tm}")
      (← IO.getStdout).flush

/-- Newton–Barrett division with the stored data (forced). -/
def newtonOf (c : AzNat.DivPrecomputed) (U : AzNat) : AzNat × AzNat :=
  match c with
  | .multi _ n _ _ _ _ _ _ kN V' X cache => AzNat.DivPrecomputed.newtonRun n kN V' X cache U
  | _ => (0, 0)

/-- With the reciprocal made beforehand: Newton–Barrett division forced against the classical
division, for an `n`-limb divisor and a dividend of `r/8 · n` limbs.  Output:
`newtonPre,<n>,<m>;newton,<ns>;classic,<ns>`. -/
def runNewton : IO Unit := do
  for n in [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384] do
    let ys := #[AzNat.ofNat (limbsNat n 9), AzNat.ofNat (limbsNat n 10)]
    let cs := ys.map AzNat.DivPrecomputed.make
    for r in [9, 10, 11, 12, 16, 32, 64] do
      let m := r * n / 8
      let xs := #[AzNat.ofNat (limbsNat m 1), AzNat.ofNat (limbsNat m 2)]
      for i in [0, 1] do
        if newtonOf cs[i]! xs[i]! != AzNat.divMod xs[i]! ys[i]! then IO.eprintln s!"BUG {n} {m}"
      let tn ← timeCase 0 (fun i => (newtonOf cs[i]! xs[i]!).2) (·.limbs.size)
      let tc ← timeCase 0
        (fun i => (AzNat.divModClassic AzNat.divDispatchThreshold xs[i]! ys[i]!).2) (·.limbs.size)
      IO.println s!"newtonPre,{n},{m};newton,{tn};classic,{tc}"
      (← IO.getStdout).flush

end Azurite.Benchmark.DivPrecomputed
