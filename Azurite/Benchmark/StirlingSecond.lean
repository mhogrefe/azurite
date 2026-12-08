/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.StirlingSecond
import Azurite.Benchmark.StirlingFirst

open Azurite Azurite.Benchmark

/-!
# Stirling numbers of the second kind: formula against diagonal band

`benchmark stirling_second 0 "ns:100/400/1600,ds:4/8/16/32/64,ks:2/10/50"` times, for each
`n`: the explicit formula and the diagonal band at `k = n − d` for each `d` in `ds` (with
their ratio), and the formula alone at each `k` in `ks`.  Times are hoisting-proof medians
(`StirlingFirst.timeIt`).
-/

namespace Azurite.Benchmark.StirlingSecond

open Azurite.Benchmark.StirlingFirst (timeIt natList)

private def ms (ns : UInt64) : String :=
  let m := ns / 1000000
  let f := (ns / 1000) % 1000
  s!"{m}.{if f < 100 then "0" else ""}{if f < 10 then "0" else ""}{f}"

def run (cfg : Std.HashMap String String) : IO Unit := do
  for n in natList cfg "ns" #[100, 400, 1600] do
    IO.println s!"n = {n}"
    for d in natList cfg "ds" #[4, 8, 16, 32, 64] do
      if d ≤ n then
        let k := n - d
        let tF ← timeIt fun z => (AzNat.stirlingSecondFormula (n + z) (k + z)).size
        let tD ← timeIt fun z => (AzNat.stirlingSecondDiag (n + z) (k + z)).size
        IO.println s!"  n − k = {d}: formula {ms tF} ms, band {ms tD} ms, \
          band / formula = {(tD.toNat * 100) / max 1 tF.toNat}%"
    for k in natList cfg "ks" #[] do
      if k ≤ n then
        let tF ← timeIt fun z => (AzNat.stirlingSecondFormula (n + z) (k + z)).size
        IO.println s!"  k = {k}: formula {ms tF} ms"

end Azurite.Benchmark.StirlingSecond
