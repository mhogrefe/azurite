/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Gcd
public import Azurite.AzNat.Montgomery
public import Azurite.AzNat.Parity
public import Azurite.AzNat.Factor.RhoTwoWord

@[expose] public section

/-!
# Pollard's rho method with Brent's cycle finding

A divisor finder for `AzNat.factor` (`Azurite/AzNat/Factor.lean`), after R. P. Brent, *An
improved Monte Carlo factorization algorithm*, BIT 20 (1980), 176–184 (algorithm `P₂″` of
§7).  It is a search: nothing is proven about it, and what it returns is checked by its
caller.

The sequence `y ← f(y)`, `f(y) = y² + c mod n`, is eventually periodic modulo every prime
factor `p` of `n`, with tail and period of about `√p` terms.  Brent's cycle finding keeps
`x = y_r` for `r = 1, 2, 4, …` and looks at `gcd(x − y_k, n)` for `3r/2 ≤ k < 2r`: a prime
`p` divides `x − y_k` as soon as the period modulo `p` divides `k − r`.  The differences are
multiplied together modulo `n` and one gcd is taken for every `batch` of them; when that gcd
is `n` itself (all the prime factors arrived in one batch) the batch is gone through again
one term at a time.  The expected cost of finding `p` is about `3.1 √p` multiplications
modulo `n`.

Everything is done in Montgomery form (`MontCtx`): `y ↦ y² R⁻¹ + c` is as good a quadratic
map as `y² + c`, and the factor `R⁻¹` that each product of differences picks up is a unit
modulo `n`, which the gcd does not see.
-/

namespace Azurite.AzNat

/-- `|a − b|`. -/
def absDiff (a b : AzNat) : AzNat := if b ≤ a then a - b else b - a

/-- One term of the sequence: `y² R⁻¹ + c mod n`, for `y, c < n`. -/
def rhoNext (ctx : MontCtx) (n c y : AzNat) : AzNat :=
  let s := ctx.sqr y + c
  if n ≤ s then s - n else s

/-- **Brent's algorithm `P₂″`** for an odd `n`, with the constant `c` and the starting value
`x₀` (both below `n`), `batch` differences per gcd, and at most about `budget` terms of the
sequence.  Returns a divisor `g` of `n` with `1 < g < n` if it finds one, and the number of
terms computed.  `none`: the budget ran out, or every prime factor showed up at the same
term (try another `c`). -/
def rhoBrent (n c x₀ : AzNat) (batch budget : Nat) : Option AzNat × Nat := Id.run do
  let ctx := MontCtx.make n
  let mut y := x₀
  let mut q : AzNat := 1
  let mut r := 1
  let mut used := 0
  for _ in [0:64] do
    if used ≥ budget then return (none, used)
    let x := y
    for _ in [0:r] do
      y := rhoNext ctx n c y
    used := used + r
    let mut k := 0
    let mut g : AzNat := 1
    let mut ys := y
    for _ in [0:r] do
      if k ≥ r || g ≠ 1 then break
      ys := y
      let lim := min batch (r - k)
      for _ in [0:lim] do
        y := rhoNext ctx n c y
        q := ctx.mul q (absDiff x y)
      g := gcd q n
      k := k + lim
      used := used + lim
    if g ≠ 1 then
      if g = n then
        -- the batch again, one term at a time
        g := 1
        for _ in [0:batch + 1] do
          if g ≠ 1 then break
          ys := rhoNext ctx n c ys
          g := gcd (absDiff x ys) n
      return (if g = n || g = 1 then none else some g, used)
    r := 2 * r
  return (none, used)

/-- The number of differences per gcd. -/
def rhoBatch : Nat := 128

/-- The number of differences per gcd in two machine words, where a term costs so little
(about 17 ns) that a gcd for every 128 of them (some 3 µs) would be more than half of the
time. -/
def rhoBatchTwoWord : Nat := 2048

/-- **Pollard's rho method**: a divisor of the odd composite `n` strictly between `1` and
`n`, if one is found with `c = c₀, c₀ + 1, …, c₀ + tries − 1` (and `x₀ = 2`) within `budget`
terms of the sequence each.  Numbers of 64 to 126 bits are done in two machine words
(`TwoWord.rhoBrent`), the others on `AzNat`. -/
def pollardRho (n : AzNat) (tries budget : Nat) (c₀ : Nat := 1) : Option AzNat :=
  if n.isEven || n.size ≤ 2 then none
  else if 63 < n.size ∧ n.size ≤ 126 then
    (List.range tries).findSome? fun i =>
      (TwoWord.rhoBrent n (i + c₀).toUInt64 rhoBatchTwoWord budget).1
  else
    (List.range tries).findSome? fun i =>
      (rhoBrent n (ofNat (i + c₀)) (ofNat 2) rhoBatch budget).1

end Azurite.AzNat
