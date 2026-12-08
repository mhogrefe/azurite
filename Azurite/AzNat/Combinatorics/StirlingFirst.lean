/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Add
public import Azurite.AzNat.Conversion
public import Azurite.AzNat.Mul
public import Azurite.AzPolynomial.FastMul

@[expose] public section

/-!
## Unsigned Stirling numbers of the first kind

`unsignedStirlingFirst n k = c(n, k)`, the number of permutations of `n` elements with exactly
`k` cycles (Mathlib's `Nat.stirlingFirst`): the coefficient of `x^k` in the rising factorial
`x (x + 1) ⋯ (x + n − 1)`, with `c(0, 0) = 1`, `c(n, 0) = 0` for `n > 0`, `c(n, k) = 0` for
`k > n`, and `c(i + 1, j + 1) = i c(i, j + 1) + c(i, j)`.

Two methods, chosen by `m = min(k, n − k)`:

**The band** (`4 m ≤ min(n, 1200)`, `useStirlingFirstBand`): the recurrence is run for `n`
steps on a band of `m + 1` entries, so the cost is `O(n m)` multiplications by a word and
additions:

  - for `k ≤ n − k`, the columns `0 … k` of row `i`, `r_i[j] = c(i, j)`, with the step
    `r_{i+1}[j] = i r_i[j] + r_i[j − 1]`;
  - otherwise the diagonals `0 … n − k`, `e_i[t] = c(i, i − t)` (`0` for `t > i`), with the
    step `e_{i+1}[t] = e_i[t] + i e_i[t − 1]`, the same recurrence read along diagonals.

Both steps combine each entry with its predecessor (`0` before the first), `stirlingStep`.

**The product tree** (otherwise): `c(n, k)` is the coefficient of `x^k` in
`x (x + 1) ⋯ (x + n − 1)`, computed by a balanced product tree of the linear factors
(`risingProduct`) whose nodes are multiplied by Kronecker substitution (one large integer
product each).  The top product is not formed: the coefficient of `x^k` of the product of
the two halves is the sum `Σ_{i ≤ k} L_i R_{k−i}` (`coeffDot`), which measured two to fifteen
times faster than the top product.  The tree costs `O(M(n² log n) log n)` bit operations,
against `O(n² m log n)` for the band.

Correctness against Mathlib's `Nat.stirlingFirst` is in
`Equiv/Combinatorics/StirlingFirst.lean`.  No library code was consulted.
-/

namespace Azurite.AzNat

/-- One step of the recurrence: replace each entry `x` by `f x p`, `p` the previous entry (`0`
before the first). -/
def stirlingStep (f : AzNat → AzNat → AzNat) : AzNat → List AzNat → List AzNat
  | _, [] => []
  | p, x :: xs => f x p :: stirlingStep f x xs

/-- `s` steps from row `i`: along columns (`diag = false`, `x ↦ i x + p`) or along diagonals
(`diag = true`, `x ↦ x + i p`). -/
def stirlingFirstLoop (diag : Bool) : Nat → Nat → List AzNat → List AzNat
  | 0, _, r => r
  | s + 1, i, r =>
    let a := ofNat i
    stirlingFirstLoop diag s (i + 1)
      (stirlingStep (if diag then fun x p => x + a * p else fun x p => a * x + p) 0 r)

/-- `c(n, k)` by the band of `min(k, n − k) + 1` columns or diagonals. -/
def unsignedStirlingFirstBand (n k : Nat) : AzNat :=
  if n < k then 0
  else if k ≤ n - k then ((stirlingFirstLoop false n 0 (1 :: List.replicate k 0))[k]?).getD 0
  else ((stirlingFirstLoop true n 0 (1 :: List.replicate (n - k) 0))[n - k]?).getD 0

/-- The linear factor `x + a`. -/
def risingLinear (a : Nat) : AzPolynomial AzNat := AzPolynomial.normalize #[ofNat a, 1]

/-- `(x + a) (x + a + 1) ⋯ (x + a + len − 1)` by a balanced product tree (`x + a` for
`len ≤ 1`).  From `16` factors on, the two halves are multiplied by Kronecker substitution
directly (`mulKroneckerNat`): the generic dispatcher declines it here, its density test being
made for coefficients of similar size, while those of a rising factorial range from `1` to
about `n!`. -/
def risingProduct (a len : Nat) : AzPolynomial AzNat :=
  if len ≤ 1 then risingLinear a
  else if len < 16 then risingProduct a (len / 2) * risingProduct (a + len / 2) (len - len / 2)
  else AzPolynomial.mulKroneckerNat (risingProduct a (len / 2))
    (risingProduct (a + len / 2) (len - len / 2))
termination_by len
decreasing_by all_goals omega

/-- The band is used while `4 min(k, n − k) ≤ min(n, 1200)`, the tree above.  Measured
2026-12-07 (`benchmark stirling_first`): the two take equal time at `min(k, n − k)` about
`16, 20, 30, 51, 122, 215, 280` for `n = 40, 80, 100, 200, 400, 800, 1600`, and below `400`
for `n = 3200`. -/
def useStirlingFirstBand (n k : Nat) : Bool := decide (4 * min k (n - k) ≤ min n 1200)

/-- The coefficient of `x^k` in `L R`, as the sum `Σ_{i ≤ k} L_i R_{k−i}` (without forming
the product). -/
def coeffDot (L R : AzPolynomial AzNat) (k : Nat) : AzNat :=
  (List.range (k + 1)).foldl (fun acc i => acc + L.coeff i * R.coeff (k - i)) 0

/-- `c(n, k)` from the product tree: the two halves of the tree, and the coefficient of `x^k`
of their product as a sum of `k + 1` products (the top product is never formed). -/
def unsignedStirlingFirstTree (n k : Nat) : AzNat :=
  coeffDot (risingProduct 0 (n / 2)) (risingProduct (n / 2) (n - n / 2)) k

/-- **The unsigned Stirling number of the first kind** `c(n, k)`: the number of permutations
of `n` elements with `k` cycles. -/
def unsignedStirlingFirst (n k : Nat) : AzNat :=
  if n < k ∨ useStirlingFirstBand n k = true then unsignedStirlingFirstBand n k
  else unsignedStirlingFirstTree n k

end Azurite.AzNat
