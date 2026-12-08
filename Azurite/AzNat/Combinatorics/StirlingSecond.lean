/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Combinatorics.Factorial
public import Azurite.AzNat.Div
public import Azurite.AzNat.Pow
public import Azurite.AzNat.Sub

@[expose] public section

/-!
## Stirling numbers of the second kind

`stirlingSecond n k = S(n, k)`, the number of partitions of a set of `n` elements into `k`
nonempty blocks (Mathlib's `Nat.stirlingSecond`): `S(0, 0) = 1`, `S(n, 0) = 0` for `n > 0`,
`S(n, k) = 0` for `k > n`, and `S(i + 1, j + 1) = (j + 1) S(i, j + 1) + S(i, j)`.

Two methods:

**The explicit formula** `k! S(n, k) = Σ_{j ≤ k} (−1)^{k−j} C(k, j) jⁿ`: the `k + 1` powers `jⁿ`
(numbers of at most `n log₂ k` bits; `pow` only for the primes and `1`, a composite `j = d e` as
the product of the tabulated `dⁿ` and `eⁿ`, `powCached`), the binomial coefficients updated by
`C(k, j + 1) = C(k, j) (k − j) / (j + 1)`, the positive and the negative terms summed apart,
then one subtraction and one exact division by `k!`.  Only `π(k) + 1` powers are computed (the
others are one product each), so the cost is `O(k M(n log k))` up to a log factor, and the table
holds the `k / 2` powers below `k / 2`.

**The diagonal band**, for `k` close to `n` (`d = n − k` small): the entries
`e_i[t] = S(i, i − t)` for `t ≤ d` (`0` for `t > i`) follow
`e_{i+1}[t] = e_i[t] + (i + 1 − t) e_i[t − 1]`, the recurrence read along diagonals, so `n`
steps on `d + 1` entries cost `O(n d)` multiplications by a word and additions, against the
`k ≈ n` powers of the formula.

Correctness against Mathlib's `Nat.stirlingSecond` is in
`Equiv/Combinatorics/StirlingSecond.lean`; the formula is proved there from Mathlib's forward
differences (`fwdDiff_iter_eq_sum_shift`, `fwdDiff_iter_choose_zero`).  No library code was
consulted.
-/

namespace Azurite.AzNat

/-- Smallest prime factors below `m` (`0` for `0`, `1` and the primes): a sieve used only as
a hint by `powCached`, which checks what it reads. -/
def smallestFactors (m : Nat) : Array Nat := Id.run do
  let mut a := Array.replicate m 0
  for i in [2:m] do
    if a[i]! == 0 && i * i < m then
      let mut q := i * i
      while q < m do
        if a[q]! == 0 then a := a.set! q i
        q := q + i
  return a

/-- `jⁿ`: for a composite `j = d e` with `d` its smallest prime factor (read from `spf`) and
`d`, `e` in the table, the product of the two tabulated powers; otherwise `pow`.  `cache`
holds `iⁿ` at index `i`. -/
def powCached (n : Nat) (spf : Array Nat) (cache : Array AzNat) (j : Nat) : AzNat :=
  let d := spf.getD j 0
  if 1 < d ∧ j % d = 0 ∧ d < cache.size ∧ j / d < cache.size then
    cache.getD d 0 * cache.getD (j / d) 0
  else (ofNat j).pow n

/-- The sums of the formula from `j` on: `c = C(k, j)`, `pos` and `neg` the terms with
`k − j` even and odd so far, `cache` the powers `iⁿ` for `i < j` up to `k / 2` (the factors
of a composite `j ≤ k` are at most `k / 2`). -/
def stirlingSecondSums (n k : Nat) (spf : Array Nat) :
    Nat → Nat → AzNat → Array AzNat → AzNat → AzNat → AzNat × AzNat
  | 0, _, _, _, pos, neg => (pos, neg)
  | fuel + 1, j, c, cache, pos, neg =>
    let pj := powCached n spf cache j
    let cache' := if cache.size = j ∧ 2 * j ≤ k then cache.push pj else cache
    let t := c * pj
    let c' := c * ofNat (k - j) / ofNat (j + 1)
    if (k - j) % 2 = 0 then stirlingSecondSums n k spf fuel (j + 1) c' cache' (pos + t) neg
    else stirlingSecondSums n k spf fuel (j + 1) c' cache' pos (neg + t)

/-- `S(n, k)` by the explicit formula. -/
def stirlingSecondFormula (n k : Nat) : AzNat :=
  let s := stirlingSecondSums n k (smallestFactors (k + 1)) (k + 1) 0 (ofNat 1) #[] 0 0
  (s.1 - s.2) / factorial k

/-- One diagonal step from row `i`: the entry `x` at position `t` becomes
`x + (i + 1 − t) p`, `p` the previous entry (`0` before the first). -/
def stirlingSecondDiagStep (i : Nat) : Nat → AzNat → List AzNat → List AzNat
  | _, _, [] => []
  | t, p, x :: xs => (x + ofNat (i + 1 - t) * p) :: stirlingSecondDiagStep i (t + 1) x xs

/-- `s` diagonal steps from row `i`. -/
def stirlingSecondDiagLoop : Nat → Nat → List AzNat → List AzNat
  | 0, _, r => r
  | s + 1, i, r => stirlingSecondDiagLoop s (i + 1) (stirlingSecondDiagStep i 0 0 r)

/-- `S(n, k)` by the diagonal band of `n − k + 1` entries (for `k ≤ n`). -/
def stirlingSecondDiag (n k : Nat) : AzNat :=
  ((stirlingSecondDiagLoop n 0 (1 :: List.replicate (n - k) 0))[n - k]?).getD 0

/-- The diagonal band is used while `13 (n − k) ≤ max(n, 130)`, the formula above.  Measured
2026-12-07 (`benchmark stirling_second`): the two take equal time at `n − k` about
`9, 10, 11, 16, 28, 62, 130, 270` for `n = 25, 50, 100, 200, 400, 800, 1600, 3200`. -/
def useStirlingSecondDiag (n k : Nat) : Bool := decide (13 * (n - k) ≤ max n 130)

/-- **The Stirling number of the second kind** `S(n, k)`: the number of partitions of a set
of `n` elements into `k` nonempty blocks. -/
def stirlingSecond (n k : Nat) : AzNat :=
  if n < k then 0
  else if useStirlingSecondDiag n k = true then stirlingSecondDiag n k
  else stirlingSecondFormula n k

end Azurite.AzNat
