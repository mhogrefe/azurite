/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.DivExact
import Azurite.AzNat.Instances
import Azurite.Benchmark.AzNatOpSites

/-!
# `divExact` against `/`

Exact quotients `x = q · y` with `x` of about `n` limbs, for a one-limb odd divisor, a one-limb
odd divisor times `2^37`, a pure power of two `2^200`, and an odd divisor of `n/2` limbs (the
ordinary-division path).  Output: `<case>,<n>;exact,<ns>;div,<ns>`.
-/

open Azurite Azurite.Benchmark Azurite.Benchmark.AddMul Azurite.Benchmark.OpSites

namespace Azurite.Benchmark.DivExact

def run : IO Unit := do
  for n in [1, 2, 4, 16, 64, 256, 1024, 4096] do
    let cases : List (String × Nat) :=
      [("odd1", 0xF0E1D2C3B4A59687 ||| 1), ("odd_small", 1155), ("odd1x2^37", (0x9E3779B97F4A7C15 ||| 1) * 2 ^ 37),
       ("pow2_200", 2 ^ 200), ("half", limbsNat (max 1 (n / 2)) 9 ||| 1)]
    for (name, yv) in cases do
      let y := AzNat.ofNat yv
      let qs := #[AzNat.ofNat (limbsNat n 1), AzNat.ofNat (limbsNat n 2)]
      let xs := qs.map (· * y)
      let te ← timeCase 0 (fun i => AzNat.divExact xs[i]! y) (·.limbs.size)
      let td ← timeCase 0 (fun i => xs[i]! / y) (·.limbs.size)
      if AzNat.divExact xs[0]! y != qs[0]! then IO.eprintln s!"BUG {name} {n}"
      IO.println s!"{name},{n};exact,{te};div,{td}"
      (← IO.getStdout).flush

/-- The low-end loop one row at a time (`jebMulti`), for comparison with `divExactMulti`. -/
def divExactMulti1 (x y : AzNat) : AzNat :=
  if x.limbs.size < y.limbs.size then 0
  else
    let m := x.limbs.size - y.limbs.size + 1
    AzNat.ofLimbs (AzNat.jebMulti y.limbs (AzNat.limbInverse (y.limbs.getD 0 0))
      (x.limbs.extract 0 m) 0 (Array.emptyWithCapacity m))

/-- Multi-limb odd divisors: `y` of `d` limbs, quotient of `m` limbs; `divExact`, the low-end loop
forced (`divExactMulti`, two rows per pass), the single-row loop forced, and `/`.  Output:
`multi,<d>,<m>;exact,<ns>;forced,<ns>;single,<ns>;div,<ns>`. -/
def runMulti : IO Unit := do
  for (d, ms) in [(2, [1, 2, 4, 16, 64]), (3, [3, 5, 16, 64]), (4, [2, 4, 8, 32, 128, 1024]), (8, [2, 4, 8, 16, 32, 64, 1024]),
      (16, [4, 8, 16, 18, 32, 64, 128, 1024]), (24, [26, 48, 1024]),
      (32, [4, 8, 12, 16, 32, 34, 64, 128, 256, 1024]), (48, [50, 96, 384]),
      (64, [4, 16, 25, 32, 64, 66, 128, 256, 512]), (95, [4, 16, 38, 95, 190]),
      (128, [4, 32, 51, 64, 128, 256]), (256, [4, 64, 102, 128, 256, 512]), (512, [64, 256, 512, 1024]),
      (1024, [128, 512, 1024, 2048]), (2048, [256, 1024, 2048]), (4096, [512, 2048, 4096])] do
    for m in ms do
      let y := AzNat.ofNat (limbsNat d 9 ||| 1)
      let qs := #[AzNat.ofNat (limbsNat m 1), AzNat.ofNat (limbsNat m 2)]
      let xs := qs.map (· * y)
      let te ← timeCase 0 (fun i => AzNat.divExact xs[i]! y) (·.limbs.size)
      let tf ← timeCase 0 (fun i => AzNat.divExactMulti xs[i]! y) (·.limbs.size)
      let ts ← timeCase 0 (fun i => divExactMulti1 xs[i]! y) (·.limbs.size)
      let td ← timeCase 0 (fun i => xs[i]! / y) (·.limbs.size)
      if AzNat.divExactMulti xs[0]! y != qs[0]! then IO.eprintln s!"BUG multi {d} {m}"
      if divExactMulti1 xs[0]! y != qs[0]! then IO.eprintln s!"BUG single {d} {m}"
      IO.println s!"multi,{d},{m};exact,{te};forced,{tf};single,{ts};div,{td}"
      (← IO.getStdout).flush

end Azurite.Benchmark.DivExact
