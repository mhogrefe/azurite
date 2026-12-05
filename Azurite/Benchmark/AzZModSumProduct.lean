/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.SumProduct
import Azurite.AzZModPow2.SumProduct
import Azurite.Benchmark.AzNatOpSites

/-!
# Sums and products of residue lists

`AzZMod.productMont` (Montgomery fold, no per-factor conversion) against the plain fold of
modular multiplications, for odd moduli of `d` limbs and lists of `n` factors; `AzZMod.sum` and
`AzZModPow2.sum` (add as naturals, reduce once) against the fold of modular additions.
Output: `<case>,<d>,<n>;new,<ns>;old,<ns>`.
-/

open Azurite Azurite.Benchmark Azurite.Benchmark.AddMul Azurite.Benchmark.OpSites

namespace Azurite.Benchmark.ZModSumProduct

/-- The plain fold. -/
def foldProd {m : AzNat} [NeZero m.toNat] : List (AzZMod m) → AzZMod m
  | [] => 1
  | x :: xs => xs.foldl (· * ·) x

/-- The cases for one odd modulus `m` of `d` limbs. -/
def runMod (d : Nat) (m : AzNat) [NeZero m.toNat] (hm : Odd m.toNat) : IO Unit := do
  for n in [2, 8, 16, 24, 32, 48, 64, 256] do
    let ls : Array (List (AzZMod m)) := #[1, 2].map fun s =>
      (List.range n).map fun j => AzZMod.ofAzNat m (AzNat.ofNat (limbsNat d (s * 1000 + j)))
    let tn ← timeCase 0 (fun i => AzZMod.productMont hm ls[i]!) (·.val.limbs.size)
    let tOld ← timeCase 0 (fun i => foldProd ls[i]!) (·.val.limbs.size)
    let tp ← timeCase 0 (fun i => AzZMod.product ls[i]!) (·.val.limbs.size)
    IO.println s!"prod,{d},{n};mont,{tn};old,{tOld};product,{tp}"
    (← IO.getStdout).flush
  for n in [2, 8, 12, 16, 24, 32, 64] do
    let ls : Array (List (AzZMod m)) := #[1, 2].map fun s =>
      (List.range n).map fun j => AzZMod.ofAzNat m (AzNat.ofNat (limbsNat d (s * 1000 + j)))
    let tn ← timeCase 0 (fun i => AzZMod.sum ls[i]!) (·.val.limbs.size)
    let tOld ← timeCase 0 (fun i => ls[i]!.foldl (· + ·) (0 : AzZMod m)) (·.val.limbs.size)
    IO.println s!"sum,{d},{n};new,{tn};old,{tOld}"
    (← IO.getStdout).flush
    let k := 64 * d - 3
    let ps : Array (List (AzZModPow2 k)) := #[1, 2].map fun s =>
      (List.range n).map fun j => AzZModPow2.ofAzNat k (AzNat.ofNat (limbsNat d (s * 1000 + j)))
    let tn ← timeCase 0 (fun i => AzZModPow2.sum ps[i]!) (·.val.limbs.size)
    let tOld ← timeCase 0 (fun i => ps[i]!.foldl (· + ·) (0 : AzZModPow2 k)) (·.val.limbs.size)
    IO.println s!"sum2,{d},{n};new,{tn};old,{tOld}"
    (← IO.getStdout).flush

def run : IO Unit := do
  for d in [1, 2, 4, 8, 16, 32, 64] do
    let m := AzNat.ofNat (limbsNat d 3 ||| 1)
    if h : m.toNat ≠ 0 ∧ Odd m.toNat then
      haveI : NeZero m.toNat := ⟨h.1⟩
      runMod d m h.2

end Azurite.Benchmark.ZModSumProduct
