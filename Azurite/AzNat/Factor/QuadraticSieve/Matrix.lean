/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.QuadraticSieve.Relation

@[expose] public section

/-!
# The quadratic sieve: the matrix step

Elimination over the field with two elements on bit-packed rows (`dependencies`), the
square roots of a dependency (`fromDependency`), and `solve`.
-/

namespace Azurite.AzNat.QS

/-! ### Linear algebra over the field with two elements

Rows are bit vectors, sixty bits to a small natural number (which, unlike a `UInt64` in an
array, is not a heap object, so that adding two rows allocates nothing but the result): the
parities of the exponents, and beside them the set of relations the row is a sum of. -/

/-- A bit vector of `bits` zeros. -/
def bitZeros (bits : Nat) : Array Nat := Array.replicate (bits / 60 + 1) 0

/-- Flip a bit. -/
def bitFlip (a : Array Nat) (i : Nat) : Array Nat :=
  a.modify (i / 60) (· ^^^ (1 <<< (i % 60)))

/-- Is the bit set? -/
def bitTest (a : Array Nat) (i : Nat) : Bool :=
  (a.getD (i / 60) 0 >>> (i % 60)) % 2 == 1

/-- `a` with its lowest `k` entries added to those of `b` (in place when `a` is not
shared). -/
def xorLow (b : Array Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | k + 1, a => xorLow b k (a.set! k (a[k]! ^^^ b[k]!))

/-- The highest set bit among the lowest `k` entries, if any. -/
def bitHighestBelow (a : Array Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    let x := a[k]!
    if x ≠ 0 then some (60 * k + Nat.log2 x) else bitHighestBelow a k

/-- **Reduce a row** by the pivots, from its highest column down (it is zero from entry `k`
on; at most `fuel` pivots): the column where it becomes a new pivot (`none` if it becomes
zero), the reduced row and its history, of which only the lowest `hw` entries can be set.
Only the entries that can be set are added. -/
def reduce (pivots : Array (Option (Array Nat × Array Nat))) (hw : Nat) :
    Nat → Nat → Array Nat → Array Nat → Option Nat × Array Nat × Array Nat
  | 0, _, row, hist => (none, row, hist)
  | fuel + 1, k, row, hist =>
    match bitHighestBelow row k with
    | none => (none, row, hist)
    | some c =>
      match pivots.getD c none with
      | some (prow, phist) =>
        reduce pivots hw fuel (c / 60 + 1) (xorLow prow (c / 60 + 1) row) (xorLow phist hw hist)
      | none => (some c, row, hist)

/-- **Dependencies**: for the parity rows `rows` (over `cols` columns), sets of rows (as bit
vectors) whose sum is zero.  Each row is reduced by the pivots found so far, from its
highest column down; a row that becomes zero gives a dependency.  The high columns are the
large primes, which few relations contain: most rows become a pivot at once, and the rows
stay sparse for long. -/
def dependencies (rows : Array (Array Nat)) (cols : Nat) : Array (Array Nat) := Id.run do
  let mut pivots : Array (Option (Array Nat × Array Nat)) := Array.replicate cols none
  let mut deps : Array (Array Nat) := #[]
  for r in [0:rows.size] do
    let row := rows[r]!
    let (c, row, hist) :=
      reduce pivots (r / 60 + 1) (cols + 1) row.size row (bitFlip (bitZeros rows.size) r)
    match c with
    | none => if row.all (· == 0) then deps := deps.push hist
    | some c => pivots := pivots.set! c (some (row, hist))
  return deps

/-- **A divisor from a dependency**: `X = ∏ H`, `Y = ∏ p^(e/2)` over the relations of the
set, and `gcd(X − Y, n)`. -/
def fromDependency (fb : Array (Nat × Nat × Nat)) (n : AzNat) (rels : Array Rel)
    (dep : Array Nat) : Option AzNat := Id.run do
  let mut x : AzNat := 1 % n
  let mut y : AzNat := 1 % n
  let mut exps : Array Nat := Array.replicate (fb.size + 2) 0
  for r in [0:rels.size] do
    if bitTest dep r then
      let rel := rels[r]!
      x := x * rel.h % n
      if rel.lp != 1 then y := y * rel.lp % n
      for (c, e) in rel.exps do
        exps := exps.modify c (· + e)
  for c in [1:exps.size] do
    let e := exps[c]!
    if e % 2 = 1 then return none
    if e > 0 then y := y * powModAz (ofNat (columnPrime fb c)) (e / 2) n % n
  let g := gcd ((x + n - y) % n) n
  if g = 1 || g = n then none else some g

/-- The parity row of a relation. -/
def parityRow (cols : Nat) (r : Rel) : Array Nat :=
  r.exps.foldl (fun row (c, e) => if e % 2 = 1 then bitFlip row c else row) (bitZeros cols)

/-- The columns of a relation with an odd exponent in all. -/
def oddColumns (r : Rel) : Array Nat :=
  r.exps.foldl (fun acc (c, e) =>
    if e % 2 = 1 then (if acc.contains c then acc.erase c else acc.push c) else acc) #[]

/-- **Singletons removed**: the relations (by index) that are left when those with a column
that is odd in no other relation are taken out, again and again: such a relation can be in
no dependency.  `odd` lists the odd columns of every relation. -/
def withoutSingletons (cols : Nat) (odd : Array (Array Nat)) : Array Nat := Id.run do
  let mut active : Array Nat := Array.range odd.size
  for _ in [0:odd.size + 1] do
    let mut count : Array Nat := Array.replicate cols 0
    for r in active do
      for c in odd[r]! do
        count := count.modify c (· + 1)
    let keep := active.filter fun r => odd[r]!.all fun c => count[c]! ≥ 2
    if keep.size = active.size then break
    active := keep
  return active

/-- **A divisor from the relations**, if some dependency gives one.  The relations that can
be in no dependency are removed first, the columns that are left are numbered anew, and of
the relations only a few more than there are columns are kept: the elimination is cubic in
these numbers. -/
def solve (fb : Array (Nat × Nat × Nat)) (n : AzNat) (rels : Array Rel) : Option AzNat :=
  Id.run do
    let cols := fb.size + 2
    let odd := rels.map oddColumns
    let kept := withoutSingletons cols odd
    -- the columns in use, in their order
    let mut index : Array Nat := Array.replicate cols cols
    for r in kept do
      for c in odd[r]! do
        index := index.set! c 0
    let mut used := 0
    for c in [0:cols] do
      if index[c]! = 0 then
        index := index.set! c used
        used := used + 1
    let kept := kept.extract 0 (used + 40)
    let rows := kept.map fun r =>
      odd[r]!.foldl (fun row c => bitFlip row index[c]!) (bitZeros used)
    let deps := dependencies rows used
    let sub := kept.map (rels[·]!)
    return deps.toList.findSome? fun d => fromDependency fb n sub d

end Azurite.AzNat.QS
