/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.OfLimbDigits
import Azurite.AzNat.Garner
import Azurite.AzNat.Instances
import Azurite.AzNat.Factor.QuadraticSieve.Polynomial
import Azurite.AzVector.DotSignInt
import Azurite.AzVector.DotSignRat
import Azurite.AzBigExpFloat.Catalan
import Azurite.AzBigExpFloat.Ln2
import Azurite.AzBigExpFloat.Pi
import Azurite.AzBigExpFloat.Exp
import Azurite.AzRat.Instances
import Azurite.Benchmark.Common
import Azurite.Benchmark.AzNatAddMul

/-!
# Call sites of `addMul`, `subMul`, `mulAddMul`, `addMulShl`

Times the library functions whose bodies use the fused multiply-add family (or did before):
digit conversion (`ofLimbDigits`), Garner's CRT loop, multiplication in the Toom-3 range,
binary-splitting constants (Catalan, `ln 2`, `π`, `exp`), `AzInt.sumProducts`, `Frac.sum` and
`QS.polyValue`.  Each call alternates between two inputs (index `it % 2`) and the results are
consumed, so nothing is hoisted.  Run the old and the new binary alternately and compare.

Each case calibrates its iteration count from one call (about 0.2 s a round).

Output: `<case>;<ns>` (median of three).
-/

open Azurite Azurite.Benchmark Azurite.Benchmark.AddMul

namespace Azurite.Benchmark.OpSites

@[noinline] def timeCase {α : Type} (_iters : Nat) (f : Nat → α) (size : α → Nat) : IO UInt64 := do
  -- calibrate: one call, then enough iterations for about 0.2 s a round
  let c0 ← monoNanos
  let r0 := size (f (c0.toNat % 2))
  if r0 == 12345678 then IO.eprintln ""
  let c1 ← monoNanos
  let iters := min 1000000 (max 3 (200000000 / max 1 (c1 - c0).toNat))
  let mut ts : Array UInt64 := #[]
  for _ in List.range 3 do
    let t0 ← monoNanos
    let mut acc := 0
    for it in List.range iters do
      acc := acc + size (f (it % 2))
    if acc == 0 then IO.eprintln ""
    let t1 ← monoNanos
    ts := ts.push ((t1 - t0) / iters.toUInt64)
  return median3 ts[0]! ts[1]! ts[2]!

def report {α : Type} (name : String) (iters : Nat) (f : Nat → α) (size : α → Nat) : IO Unit := do
  let t ← timeCase iters f size
  IO.println s!"{name};{t}"
  (← IO.getStdout).flush

def digits (n base seed : Nat) : Array UInt64 := Id.run do
  let mut a := #[]
  let mut s := seed
  for _ in List.range n do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    a := a.push (s % base).toUInt64
  return a.set! (n - 1) 1

def run : IO Unit := do
  -- digit conversion (Horner with a one-limb multiplier)
  for n in [100, 1000, 10000, 100000] do
    let ds := #[digits n 10 1, digits n 10 2]
    report s!"ofLimbDigits10,{n}" (max 3 (2000000000 / (n * n + 1000))) (fun i => AzNat.ofLimbDigits 10 ds[i]!) (·.size)
    let d7 := #[digits n 7 3, digits n 7 4]
    report s!"ofLimbDigits7,{n}" (max 3 (2000000000 / (n * n + 1000))) (fun i => AzNat.ofLimbDigits 7 d7[i]!) (·.size)
  -- Garner's loop over k one-limb moduli
  for k in [10, 100, 1000] do
    let ms := (List.range k).map fun i => AzNat.ofNat (2 ^ 61 - 1 - 2 * i)
    let pre := AzNat.garnerPrecomp ms.head! ms.tail
    let ns := #[(List.range (k - 1)).map fun i => AzNat.ofNat (i * 7919 + 13),
      (List.range (k - 1)).map fun i => AzNat.ofNat (i * 104729 + 3)]
    report s!"garnerLoop,{k}" (max 3 (200000000 / (k * k + 100))) (fun i => AzNat.garnerLoop (AzNat.ofNat (5 + i)) pre ns[i]!) (·.size)
  -- multiplication around the Toom-3 range
  for n in [64, 128, 256, 512] do
    let xs := #[AzNat.ofNat (limbsNat n 1), AzNat.ofNat (limbsNat n 2)]
    let y := AzNat.ofNat (limbsNat n 3)
    report s!"mul,{n}" (max 3 (400000000 / (n * n))) (fun i => xs[i]! * y) (·.size)
    report s!"mulToomCook3,{n}" (max 3 (400000000 / (n * n))) (fun i => AzNat.mulToomCook3 24 16 xs[i]! y) (·.size)
  -- binary-splitting constants
  for p in [1000, 10000, 50000] do
    let it := max 3 (100000000 / (p * 20))
    report s!"catalan,{p}" it (fun i => AzBigExpFloat.catalanConstant (p + i)) (fun x => (AzBigExpFloat.toAzRat? x).isSome.toNat)
    report s!"ln2,{p}" it (fun i => AzBigExpFloat.ln2 (p + i)) (fun x => (AzBigExpFloat.toAzRat? x).isSome.toNat)
    report s!"pi,{p}" it (fun i => AzBigExpFloat.pi (p + i)) (fun x => (AzBigExpFloat.toAzRat? x).isSome.toNat)
    let x : AzBigExpFloat := AzBigExpFloat.ofAzRat ((1 : AzRat) / (3 : AzRat)) p
    report s!"exp,{p}" it (fun i => AzBigExpFloat.exp (if i = 0 then x else -x)) (fun x => (AzBigExpFloat.toAzRat? x).isSome.toNat)
  -- sums of products, fractions, sieve polynomial
  for n in [10, 100, 1000] do
    let l := #[(List.range n).map fun i => (AzNat.ofNat (i + 3), AzNat.ofNat (limbsNat 8 (i + 1))),
      (List.range n).map fun i => (AzNat.ofNat (i + 5), AzNat.ofNat (limbsNat 8 (i + 2)))]
    report s!"sumProducts_1limb,{n}" (max 3 (20000000 / n)) (fun i => AzInt.sumProducts l[i]!) (·.size)
    let fr := #[(List.range n).map fun i => (⟨AzNat.ofNat (i + 3), AzNat.ofNat (2 * i + 7)⟩ : Frac),
      (List.range n).map fun i => (⟨AzNat.ofNat (i + 5), AzNat.ofNat (2 * i + 9)⟩ : Frac)]
    report s!"fracSum,{n}" (max 3 (20000000 / (n * 10))) (fun i => (Frac.sum fr[i]!).num) (·.size)
  let P : AzNat.QS.Poly := ⟨AzNat.ofNat (limbsNat 2 5), false, AzNat.ofNat (limbsNat 2 6), AzNat.ofNat (limbsNat 4 7)⟩
  report "polyValue" 2000000 (fun i => (AzNat.QS.polyValue P 100000 (40000 + i)).2) (·.size)

end Azurite.Benchmark.OpSites
