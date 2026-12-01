/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.AddMul
import Azurite.AzNat.SubMul
import Azurite.AzNat.MulAddMul
import Azurite.AzNat.Equiv.Basic
import Azurite.AzNat.Instances
import Azurite.Benchmark.Common

/-!
# `addMul` / `addMulShl` against the naive `x + y * z` / `x + (y * z) <<< k`

For each size `n` (limbs of `x`), five cases: `addMul` with a one-limb `z`, `addMul` with
`y`, `z` of `n/2` limbs each, and the same two for `addMulShl` with `k = 64 · ⌊n/2⌋ + 17`, plus `addMulShl` with
`z = 12345` (still one limb after the 17-bit shift).
Each call reads one of two prepared copies of `x` (index `it % 2`, so nothing can be hoisted out
of the loop), the result size is accumulated and printed, and the fused and naive versions are
timed alternately, three rounds each, median reported.

Then `subMul` / `checkedSubMul` against `x - y * z` / `x.checkedSub (y * z)`: a one-limb `z`
with `y` of `n - 1` limbs (nonnegative result), `y`, `z` of `⌊n/2⌋ - 1` limbs, and `y`, `z` of `n`
limbs (negative, rejected by size without multiplying).

Then `mulAddMul` / `mulSubMul` against `x * y + z * w` / `x * y - z * w` (here `x` is the varied
`n`-limb operand): `y`, `w` one limb with `z` of `n` limbs, all four of `n/2` limbs, and
`mulSubMul` of one-limb `x`, `y` and `n`-limb `z`, `w` (negative, rejected by size).

Output: `<case>,<n>;fused,<ns>;naive,<ns>`.
-/

open Azurite Azurite.Benchmark

namespace Azurite.Benchmark.AddMul

/-- A deterministic `n`-limb number (top limb nonzero). -/
def limbsNat (n seed : Nat) : Nat := Id.run do
  let mut v := 0
  let mut s := seed
  for i in List.range n do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    v := v + (if i + 1 = n then s ||| 1 else s) * 2 ^ (64 * i)
  return v

/-- Time `iters` calls of `f (xs[it % 2])`; average ns per call and a checksum. -/
@[noinline] def timeOver (iters : Nat) (xs : Array AzNat) (f : AzNat → AzNat) :
    IO (UInt64 × Nat) := do
  let t0 ← monoNanos
  let mut acc := 0
  for it in List.range iters do
    let r := f (xs[it % 2]!)
    acc := acc + r.limbs.size
  if acc == 0 then IO.eprintln ""
  let t1 ← monoNanos
  return ((t1 - t0) / iters.toUInt64, acc)

@[noinline] def compare (name : String) (n iters : Nat) (xs : Array AzNat)
    (fused naive : AzNat → AzNat) : IO Unit := do
  if (fused xs[0]!) != (naive xs[0]!) then IO.eprintln s!"BUG: {name} n={n}"
  let mut a : Array UInt64 := #[]
  let mut b : Array UInt64 := #[]
  for _ in List.range 3 do
    let (t, _) ← timeOver iters xs fused
    a := a.push t
    let (u, _) ← timeOver iters xs naive
    b := b.push u
  IO.println s!"{name},{n};fused,{median3 a[0]! a[1]! a[2]!};naive,{median3 b[0]! b[1]! b[2]!}"

def run (cfg : Std.HashMap String String) : IO Unit := do
  let sizes := [1, 2, 4, 8, 16, 64, 256, 1024, 4096]
  let budget := configGetNat cfg "budget" 20000000
  for n in sizes do
    let x0 := AzNat.ofNat (limbsNat n 1)
    let xs := #[x0, AzNat.ofNat (limbsNat n 2)]
    let y := AzNat.ofNat (limbsNat n 3)
    let z1 := AzNat.ofNat (limbsNat 1 4)
    let h := max 1 (n / 2)
    let yh := AzNat.ofNat (limbsNat h 5)
    let zh := AzNat.ofNat (limbsNat h 6)
    let k := 64 * (n / 2) + 17
    let it1 := max 3 (budget / (40 * n + 40))
    let ith := max 3 (budget / (40 * n + 40 + h * h * 4))
    compare "addMul_1limb" n it1 xs (fun x => AzNat.addMul x y z1) (fun x => x + y * z1)
    compare "addMul_half" n ith xs (fun x => AzNat.addMul x yh zh) (fun x => x + yh * zh)
    compare "addMulShl_1limb" n it1 xs (fun x => AzNat.addMulShl x y z1 k)
      (fun x => x + (y * z1) <<< k)
    let zs := AzNat.ofNat 12345
    compare "addMulShl_1limb_small" n it1 xs (fun x => AzNat.addMulShl x y zs k)
      (fun x => x + (y * zs) <<< k)
    compare "addMulShl_half" n ith xs (fun x => AzNat.addMulShl x yh zh k)
      (fun x => x + (yh * zh) <<< k)
    let yl := AzNat.ofNat (limbsNat (n - 1) 7)
    let hs := n / 2 - 1
    let ys := AzNat.ofNat (limbsNat hs 8)
    let zs := AzNat.ofNat (limbsNat hs 9)
    let itn := max 3 (budget / (40 * n + 40 + n * n * 4))
    let its := max 3 (budget / (40 * n + 40 + hs * hs * 4))
    compare "subMul_1limb" n it1 xs (fun x => AzNat.subMul x yl z1) (fun x => x - yl * z1)
    compare "checkedSubMul_1limb" n it1 xs (fun x => (AzNat.checkedSubMul x yl z1).getD 1)
      (fun x => (x.checkedSub (yl * z1)).getD 1)
    compare "subMul_half" n its xs (fun x => AzNat.subMul x ys zs) (fun x => x - ys * zs)
    compare "subMul_negative" n itn xs (fun x => AzNat.subMul x y y) (fun x => x - y * y)
    let zb := AzNat.ofNat (limbsNat n 10)
    let zbs := AzNat.ofNat (limbsNat 1 11)
    compare "mulAddMul_1limb" n it1 xs (fun x => AzNat.mulAddMul x z1 zb zbs)
      (fun x => x * z1 + zb * zbs)
    compare "mulSubMul_1limb" n it1 xs (fun x => AzNat.mulSubMul x z1 yl zbs)
      (fun x => x * z1 - yl * zbs)
    compare "mulAddMul_half" n ith xs (fun x => AzNat.mulAddMul x yh yh zh)
      (fun x => x * yh + yh * zh)
    compare "mulSubMul_half" n ith xs (fun x => AzNat.mulSubMul x yh ys zs)
      (fun x => x * yh - ys * zs)
    compare "mulSubMul_negative" n itn xs (fun x => AzNat.mulSubMul z1 z1 x zb)
      (fun x => z1 * z1 - x * zb)

end Azurite.Benchmark.AddMul
