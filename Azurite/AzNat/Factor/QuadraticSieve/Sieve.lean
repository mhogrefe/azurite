/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.PrimeSieve
public import Azurite.AzNat.Factor.FactorWord
public import Azurite.AzNat.Gcd
public import Azurite.AzNat.InvMod
public import Azurite.AzNat.Parity
public import Azurite.AzNat.SqrtRem
public import Azurite.AzNat.TrailingZeros
public import Azurite.AzNat.RootInt
public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-!
# The quadratic sieve: the sieve kernel

The byte array of one polynomial (`sieveAdd`, `sievePoly`), the scan for the candidates
(`scan`, `scanHigh`), and the arithmetic modulo the small primes of the factor base.  The
method as a whole is described in `Azurite/AzNat/Factor/QuadraticSieve.lean`.
-/

namespace Azurite.AzNat.QS

/-- An unchecked write keeps the size. -/
theorem size_uset (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

/-- Add `v` at the positions `i, i + p, i + 2p, …` below `n`, which is at most the size of
the array (at most `steps` of them).  Indices and bound are machine words, and the bytes are
read and written unchecked. -/
def sieveAddGo (p : USize) (v : UInt8) (n : USize) :
    Nat → USize → (a : ByteArray) → n.toNat ≤ a.size → ByteArray
  | 0, _, a, _ => a
  | steps + 1, i, a, hn =>
    if h : i < n then
      have hi : i.toNat < a.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn
      sieveAddGo p v n steps (i + p) (a.uset i (a.uget i hi + v) (by simpa using hi))
        (by rw [size_uset]; exact hn)
    else a

/-- Add `v` at the positions `i, i + p, i + 2p, …` below the size of the array (at most
`steps` of them). -/
def sieveAdd (p : USize) (v : UInt8) (steps : Nat) (i : USize) (a : ByteArray) : ByteArray :=
  if h : a.size < USize.size then
    sieveAddGo p v a.size.toUSize steps i a (by simp [Nat.mod_eq_of_lt h])
  else a

/-- **One polynomial**: for the `i`-th prime `ps[i]`, `i ≥ first`, add `logs[i]` at the
positions of the residue classes `r₁[i]` and `r₂[i]` (reduced modulo `ps[i]`; once if they
coincide; not at all if `r₁[i] ≥ ps[i]`, which marks a prime without classes). -/
def sievePoly (ps r₁ r₂ : Array Nat) (logs : ByteArray) (a : ByteArray) (first : Nat := 0) :
    ByteArray :=
  go a.size ps.size first a
where
  /-- The primes from the `i`-th on (at most `fuel` of them); written as a recursion so that
  a prime costs no allocation. -/
  go (len : Nat) : Nat → Nat → ByteArray → ByteArray
    | 0, _, a => a
    | fuel + 1, i, a =>
      if i < ps.size then
        let p := ps[i]!
        let x := r₁[i]!
        if x < p then
          let v := logs.get! i
          let a := sieveAdd p.toUSize v len x.toUSize a
          let y := r₂[i]!
          go len fuel (i + 1) (if y ≠ x then sieveAdd p.toUSize v len y.toUSize a else a)
        else go len fuel (i + 1) a
      else a

/-- The positions from `i` on (at most `steps` of them) whose value is at least `t`, added to
`acc`. -/
def scanGo (a : ByteArray) (t : UInt8) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | steps + 1, i, acc =>
    if i < a.size then scanGo a t steps (i + 1) (if a.get! i ≥ t then acc.push i else acc)
    else acc

/-- **The candidates**: the positions whose value is at least `t`. -/
def scan (a : ByteArray) (t : UInt8) : Array Nat := scanGo a t a.size 0 #[]

/-- The index `i + k` is in the array when `i + 15` is. -/
theorem idx_lt (a : ByteArray) (i k : USize) (c : Nat) (hk : k.toNat = c) (hc : c ≤ 15)
    (hi : i.toNat + 15 < a.size) : (i + k).toNat < a.size := by
  have h : (i + k).toNat ≤ i.toNat + k.toNat := by
    rw [USize.toNat_add]
    exact Nat.mod_le _ _
  omega

/-- The positions from `i` on, sixteen at a time while `i < lim` (at most `steps` times) and
then the rest, whose value is at least `128`, added to `acc`: a block is looked at byte by
byte only if the high bit is set somewhere in it.  Machine-word indices and unchecked
reads. -/
def scanHighGo (a : ByteArray) (lim : USize) (hl : lim.toNat + 15 ≤ a.size) :
    Nat → USize → Array Nat → Array Nat
  | 0, _, acc => acc
  | steps + 1, i, acc =>
    if h : i < lim then
      have hi : i.toNat + 15 < a.size := by
        have := USize.lt_iff_toNat_lt.mp h
        omega
      let o := a.uget i (by omega) |||
        a.uget (i + 1) (idx_lt a i 1 1 (by simp) (by omega) hi) |||
        a.uget (i + 2) (idx_lt a i 2 2 (by simp) (by omega) hi) |||
        a.uget (i + 3) (idx_lt a i 3 3 (by simp) (by omega) hi) |||
        a.uget (i + 4) (idx_lt a i 4 4 (by simp) (by omega) hi) |||
        a.uget (i + 5) (idx_lt a i 5 5 (by simp) (by omega) hi) |||
        a.uget (i + 6) (idx_lt a i 6 6 (by simp) (by omega) hi) |||
        a.uget (i + 7) (idx_lt a i 7 7 (by simp) (by omega) hi) |||
        a.uget (i + 8) (idx_lt a i 8 8 (by simp) (by omega) hi) |||
        a.uget (i + 9) (idx_lt a i 9 9 (by simp) (by omega) hi) |||
        a.uget (i + 10) (idx_lt a i 10 10 (by simp) (by omega) hi) |||
        a.uget (i + 11) (idx_lt a i 11 11 (by simp) (by omega) hi) |||
        a.uget (i + 12) (idx_lt a i 12 12 (by simp) (by omega) hi) |||
        a.uget (i + 13) (idx_lt a i 13 13 (by simp) (by omega) hi) |||
        a.uget (i + 14) (idx_lt a i 14 14 (by simp) (by omega) hi) |||
        a.uget (i + 15) (idx_lt a i 15 15 (by simp) (by omega) hi)
      scanHighGo a lim hl steps (i + 16)
        (if o ≥ 128 then scanGo a 128 16 i.toNat acc else acc)
    else scanGo a 128 16 i.toNat acc

/-- **The candidates** of an array that started at `128 − t` for the threshold `t`: the
positions whose value is at least `128`. -/
def scanHigh (a : ByteArray) : Array Nat :=
  if h : 16 ≤ a.size ∧ a.size < USize.size then
    scanHighGo a (a.size - 15).toUSize
      (by simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.2)]; omega)
      (a.size / 16 + 1) 0 #[]
  else scanGo a 128 a.size 0 #[]

/-- A byte array of `n` bytes `v`. -/
def filled (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    a := a.push v
  return a

/-- A byte array of `n` zeros. -/
def zeros (n : Nat) : ByteArray := filled n 0

/-- `a` with every byte that of `z` (at least as long; zeros, or the starting value), by
copying. -/
def clear (z a : ByteArray) : ByteArray := z.copySlice 0 a 0 a.size

/-! ### Arithmetic modulo small primes

Everything here is below `2^31`, so that products stay below `2^62` (unboxed `Nat`). -/

/-- `a ^ e mod p`. -/
def powModSmall (a e p : Nat) : Nat := go 64 (a % p) e (1 % p)
where
  /-- `r · b ^ k mod p`, bit by bit of `k` (a recursion on small numbers: no allocation). -/
  go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, r => r
    | fuel + 1, b, k, r =>
      if k = 0 then r else go fuel (b * b % p) (k / 2) (if k % 2 = 1 then r * b % p else r)

/-- `a mod p` for a `p` below `2^32`, in machine words: half a limb at a time from the top. -/
def modSmall (a : AzNat) (p : Nat) : Nat := (go p.toUInt64 a.limbs.size 0).toNat
where
  /-- The remainder of `r · 2^(64 i)` plus the lowest `i` limbs. -/
  go (p : UInt64) : Nat → UInt64 → UInt64
    | 0, r => r
    | i + 1, r =>
      let w := a.limbs[i]!
      let r := ((r <<< 32) ||| (w >>> 32)) % p
      go p i (((r <<< 32) ||| (w &&& 0xFFFFFFFF)) % p)

/-- The Legendre symbol of `a` modulo an odd prime `p`, as `0`, `1`, or `p − 1`. -/
def legendreSmall (a p : Nat) : Nat := powModSmall a ((p - 1) / 2) p

/-- A square root of `a` modulo an odd prime `p` (Tonelli–Shanks); `a` a square. -/
def sqrtModSmall (a p : Nat) : Nat := Id.run do
  let a := a % p
  if a = 0 then return 0
  if p % 4 = 3 then return powModSmall a ((p + 1) / 4) p
  -- `p − 1 = 2^s q`
  let mut q := p - 1
  let mut s := 0
  for _ in [0:64] do
    if q % 2 = 1 then break
    q := q / 2
    s := s + 1
  -- a non-residue
  let mut z := 2
  for _ in [0:p] do
    if legendreSmall z p = p - 1 then break
    z := z + 1
  let mut m := s
  let mut c := powModSmall z q p
  let mut t := powModSmall a q p
  let mut r := powModSmall a ((q + 1) / 2) p
  for _ in [0:64] do
    if t = 1 then break
    -- the least `i` with `t^(2^i) = 1`
    let mut i := 0
    let mut u := t
    for _ in [0:m] do
      if u = 1 then break
      u := u * u % p
      i := i + 1
    let b := powModSmall c (2 ^ (m - i - 1)) p
    m := i
    c := b * b % p
    t := t * c % p
    r := r * b % p
  return r

end Azurite.AzNat.QS
