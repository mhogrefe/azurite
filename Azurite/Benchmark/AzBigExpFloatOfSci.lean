/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.OfSci
import Azurite.Benchmark.Common

/-!
# Rounding `n · 10^e`: the exact rational against Ziv's loop

`az_float_of_sci`: for each precision `p` (bits), each size of `n` (one digit, or `p` bits) and
each sign of `e`, with `|e| = c · (p + bits of n) + 1` for the multipliers `c`, the time of the
two paths of `ofSciRound`: the rounding of the exact rational (`ofAzRatRound` of
`AzRat.ofSciParts`) and Ziv's loop on `sciApprox`.  The loop is certified from `c = 1`;
`ofSciRound` switches to it at `sciExactExponent`, which this benchmark tuned.  Milliseconds.
-/

open Azurite Azurite.AzBigExpFloat Azurite.Benchmark

namespace Azurite.Benchmark

private def padLeft (s : String) (w : Nat) : String :=
  "".pushn ' ' (w - s.length) ++ s

/-- Total ns of `f` over all `xs`, median of three passes. -/
@[noinline] private def timeOver {β α : Type} (xs : Array β) (f : β → α) (size : α → Nat) :
    IO UInt64 := do
  let pass : IO UInt64 := do
    let t0 ← monoNanos
    let mut acc : Nat := 0
    for x in xs do
      acc := acc + size (f x)
    let t1 ← monoNanos
    if acc = 0 then IO.eprintln "(zero checksum)"
    return t1 - t0
  let a ← pass
  let b ← pass
  let c ← pass
  return median3 a b c

private def ms (ns : UInt64) (count : Nat) : String :=
  let us := ns.toNat / count / 1000
  s!"{us / 1000}.{padLeft (toString (us % 1000)) 3 |>.replace " " "0"}"

private def sizeOf (r : AzBigExpFloat × Ordering) : Nat :=
  r.1.precision?.getD 0 + 1

/-- Run the `az_float_of_sci` benchmark.  Config: `bits` (`/`-separated precisions, default
`53/1000/10000`), `mults` (`/`-separated multipliers `c`, default `1/2/4/8/16/32`), `inputs`
(values of `n` per row, default `3`). -/
def runAzBigExpFloatOfSci (_limit : Nat) (cfg : Std.HashMap String String) (_seed : UInt64) :
    IO Unit := do
  let parseList (key : String) (dflt : Array Nat) : Array Nat := match cfg[key]? with
    | some s => ((s.splitOn "/").filterMap (fun t : String => t.trimAscii.toString.toNat?)).toArray
    | none => dflt
  let bitsList := parseList "bits" #[53, 1000, 10000]
  let mults := parseList "mults" #[1, 2, 4, 8, 16, 32]
  let count := configGetNat cfg "inputs" 3
  IO.println s!"[AzBigExpFloat-OfSci] ms per call (median of 3 passes over {count} values of n); \
    |e| = c (p + bits n) + 1; the loop is certified from c = 1"
  IO.println (padLeft "bits" 7 ++ padLeft "n bits" 8 ++ padLeft "sign" 6 ++ padLeft "c" 4
    ++ padLeft "|e|" 9 ++ padLeft "exact" 11 ++ padLeft "loop" 11 ++ padLeft "ratio" 8)
  for p in bitsList do
    for big in [false, true] do
      let base : Nat := if big then 3 ^ (p * 631 / 1000) else 7
      let ns : Array AzNat := (Array.range count).map fun i => AzNat.ofNat (base + 2 * i)
      let nb := ns[0]!.size
      for neg in [false, true] do
        for c in mults do
          let a : Nat := c * (p + nb) + 1
          let e : Int := if neg then -(a : Int) else a
          let nsExact ← timeOver ns
            (fun n => ofAzRatRound (AzRat.ofSciParts 10 true n e) p .Nearest) sizeOf
          let nsLoop ← timeOver ns
            (fun n => zivLoop (sciApprox true n (AzInt.ofInt e)) p .Nearest (zivDefaultFuel p)
              (p + zivGuardBits)) sizeOf
          let ratio := nsExact.toNat * 100 / (max nsLoop.toNat 1)
          IO.println (padLeft s!"{p}" 7 ++ padLeft s!"{nb}" 8
            ++ padLeft (if neg then "-" else "+") 6 ++ padLeft s!"{c}" 4 ++ padLeft s!"{a}" 9
            ++ padLeft (ms nsExact count) 11 ++ padLeft (ms nsLoop count) 11
            ++ padLeft s!"{ratio / 100}.{padLeft (toString (ratio % 100)) 2 |>.replace " " "0"}" 8)

end Azurite.Benchmark
