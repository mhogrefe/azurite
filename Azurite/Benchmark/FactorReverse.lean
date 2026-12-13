/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor
import Azurite.Benchmark.Common
import Azurite.Benchmark.Factor

open Azurite Azurite.Benchmark

/-!
# Integer factorization: reverse timing

`benchmark factor_reverse <seconds>`: the largest `b` for which `AzNat.factor` factors a product
of two distinct primes of exactly `b` bits each within `seconds` seconds. Rather than timing given
sizes, it searches for the size that a time budget allows.

The two primes for a given `b` are fixed: each is the first prime after a pseudorandom odd
number of `b` bits, drawn from a generator seeded by `b`, so every run with the same `b` factors
the same number. The time of a factorization depends on the number as well as its size (on how
soon the elliptic curve method or the sieve succeeds), and each size is run once, so the result
is approximate and the times need not increase with `b`.

The search grows `b`, predicting from the last two runs the size at which the time would reach the
budget under the model `t ≈ C·e^{cb}` (factoring takes time subexponential in the size, so a
straight exponential fitted to two nearby sizes slightly overestimates the next one's time, which
is the safe direction), with `c` at least `minRate` and each step at most half of `b`. Once a size exceeds the budget, it
bisects between the largest size that fit and the smallest that did not. Each run is printed.
-/

namespace Azurite.Benchmark.FactorReverse

/-- One step of the SplitMix64 generator: the next state and an output word. -/
def splitMix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (s, z ^^^ (z >>> 31))

/-- A pseudorandom natural number below `2^bits`, and the generator's next state. -/
def randomBits (s : UInt64) (bits : Nat) : UInt64 × Nat := Id.run do
  let mut s := s
  let mut x := 0
  for _ in [0:(bits + 63) / 64] do
    let (s', w) := splitMix s
    s := s'
    x := x * 2 ^ 64 + w.toNat
  return (s, x % 2 ^ bits)

/-- A prime of exactly `bits` bits (at least 2): the first prime after a pseudorandom number of
`bits` bits, retried with the next draw if that prime has more bits. Returns the generator's next
state as well. -/
partial def randomPrime (s : UInt64) (bits : Nat) : UInt64 × AzNat :=
  let (s, r) := randomBits s (bits - 1)
  let p := Azurite.Benchmark.Factor.nextPrime (AzNat.ofNat (2 ^ (bits - 1) + r))
  if p.size = bits then (s, p) else randomPrime s bits

/-- The product of two distinct primes of exactly `bits` bits each, the same one for each `bits`. -/
partial def semiprime (bits : Nat) : AzNat :=
  let (s, p) := randomPrime (bits.toUInt64 * 0x2545F4914F6CDD1D + 1) bits
  let rec other (s : UInt64) : AzNat :=
    let (s, q) := randomPrime s bits
    if q == p then other s else q
  p * other s

/-- The time, in seconds, of factoring the semiprime of `bits`-bit primes, after checking that the
factorization has two prime factors whose product is the input. -/
def timeFactor (bits : Nat) : IO Float := do
  let n := semiprime bits
  let (f, t) ← timeNsIter 1 fun _ => AzNat.factor n
  let product := f.foldl (fun acc (p, e) => acc * AzNat.pow p e) 1
  if product != n || f.length != 2 then
    throw <| IO.userError s!"bad factorization of {n}"
  let seconds := t.toFloat / 1.0e9
  IO.println s!"{bits}-bit factors ({n.size}-bit product): {seconds} s"
  (← IO.getStdout).flush
  return seconds

/-- The smallest growth rate `c` of the model `t ≈ C·e^{cb}`, per bit of each factor, that the
search assumes. Between 90 and 141 bits the time grows by about `e^{0.12}` per bit; a smaller
fitted rate is taken to be noise (a larger size that happened to factor quickly), since
underestimating the rate makes the next size too large, and a run cannot be stopped once it
starts. -/
def minRate : Float := 0.1

/-- The next size to try after `b`, which took `t` seconds, given the previous run `(b', t')`:
where the model `t ≈ C·e^{cb}` reaches the budget, with `c` fitted through the two runs but at
least `minRate`; at least `b + 1` and at most `b + b / 2`. -/
def nextSize (budget : Float) (b : Nat) (t : Float) (previous : Option (Nat × Float)) : Nat :=
  let maxStep := max 1 (b / 2)
  let fitted := match previous with
    | some (b', t') => Float.log (t / t') / (b - b').toFloat
    | none => minRate
  let c := if fitted.isNaN || fitted < minRate then minRate else fitted
  let s := Float.log (budget / max t 1.0e-9) / c
  let step := if s.isNaN || s < 1 then 1 else min maxStep s.floor.toUInt64.toNat
  b + step

/-- Bisects between `lo`, which fit the budget, and `hi`, which did not, down to adjacent sizes;
returns the largest size that fit and its time. -/
partial def bisect (budget : Float) (lo : Nat × Float) (hi : Nat) : IO (Nat × Float) := do
  if hi ≤ lo.1 + 1 then return lo
  let mid := lo.1 + (hi - lo.1) / 2
  let t ← timeFactor mid
  if t ≤ budget then bisect budget (mid, t) hi else bisect budget lo mid

/-- Grows the size from `b`, which took `t`, until a size exceeds the budget, then bisects. -/
partial def grow (budget : Float) (b : Nat) (t : Float) (previous : Option (Nat × Float)) :
    IO (Nat × Float) := do
  let next := nextSize budget b t previous
  let t' ← timeFactor next
  if t' ≤ budget then grow budget next t' (some (b, t)) else bisect budget (b, t) next

def run (seconds : Nat) : IO Unit := do
  let budget := if seconds = 0 then 10.0 else seconds.toFloat
  IO.println s!"AzNat.factor on products of two primes of equal size, budget {budget} s"
  let start := 8
  let t ← timeFactor start
  if t > budget then
    IO.println s!"even {start}-bit factors take longer than {budget} s"
    return
  let (b, tb) ← grow budget start t none
  IO.println s!"largest size within {budget} s: {b}-bit factors ({2 * b}-bit product), {tb} s"

end Azurite.Benchmark.FactorReverse
