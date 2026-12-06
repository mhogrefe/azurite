# Module map details: Generic algorithms

The full entries behind the one-line rows of [`module_map.md`](../module_map.md).

<a id="generic-417"></a>
### `Theory/Airy/Series`

Airy functions, foundation of the planned `AzBigExpFloat` `Ai`/`Bi`/`Ai′`/`Bi′` (plan in `docs/azfloat_plan.md`, section "Airy functions"). The Maclaurin series `f = ∑ x^(3k)/d_k`, `g = ∑ x^(3k+1)/e_k` (`fDen`, `gDen`, `fTerm`, `gTerm`, term ratios, `d_k ≥ (2k)!`), growth bounds `|f| ≤ cosh(|x|^(3/2))`, `|g| ≤ |x| cosh(|x|^(3/2))`, truncation `|f − ∑_{k<K}| ≤ 2|t_K|` once `|x|³ ≤ (3K+2)(3K+3)/2` (`abs_f_sub_sum_le`, `halving_of_le`), exact rational partial sums (`sum_fTerm_div_eq`, `fPartialNum/Den`), termwise derivatives (`hasDerivAt_f`, `hasDerivAt_g`), the equation `f″ = xf`, `g″ = xg` (`f_ode`, `g_ode`), `W(f,g) = 1`, the constants `c₁ = 3^(−2/3)/Γ(2/3)`, `c₂ = 3^(−1/3)/Γ(1/3)` with `c₁c₂ = 1/(2√3π)`, and `Ai`, `Bi`, `AiD`, `BiD` with `Ai″ = x Ai`, `Bi″ = x Bi` and `W(Ai,Bi) = 1/π` (`wronskian_Ai_Bi`).

<a id="generic-418"></a>
### `Algorithm/SlidingWindowPow`

Left-to-right **sliding-window** exponentiation for any `Monoid`. Precomputes the `2^(w-1)` odd powers `a^1,…,a^(2^w-1)` with the window width `w` growing with the exponent's bit-length (`slidingWindowSize`), so it uses fewer multiplications than `FastPow` for larger exponents (cubing is one squaring + one multiplication). Proven equivalent to `HPow.hPow` (`slidingWindowPow_eq_pow`). Kept alongside `FastPow` for benchmarking.

<a id="generic-419"></a>
### `Algorithm/BalancedProduct`

`balancedProduct`: the product of a list by a balanced binary tree of pairwise products (`mulAdjacentPairs` rounds driven by a fuel of the list length, a fold as fallback), so every multiplication has operands of similar size; PROVEN `balancedProduct_eq_prod` in any `Monoid`, for every fuel; `balancedSum`/`balancedSum_eq_sum` are the `to_additive` twins.

<a id="generic-420"></a>
### `Algorithm/PrimeSieve`

The sieve of Eratosthenes with the table **bitpacked into an `AzNat`** (8× denser than `Array Bool`; `clearBit` mutates a limb in place under linear use): `primeSieve n` has bit `j` set iff `j` is prime, `primesUpTo n` extracts the sorted prime array, and `smallPrimes` caches the first 100 primes (through 541) as a literal guarded against the sieve. Correctness in `Algorithm/Equiv/PrimeSieve` via the loop invariant “bit `j` is set iff `2 ≤ j` and every prime `p < d` dividing `j` has `p² > j`”: `primeSieve_testBit_iff`, `mem_primesUpTo`, `primesUpTo_sorted`, `smallPrimes_prime` — all 3-axiom clean (bit-level only, no division).

<a id="generic-421"></a>
### `Algorithm/ExactDiv`

`ExactDiv D` typeclass: `exactDiv a b : D` returns `c` such that `b * c = a` when `b ∣ a`. Default instance for any `Field K` (uses `a / b`). Instances: `AzInt` (`AzInt/ExactDiv`), `AzPolynomial R` over any `[CommRing R] [DecidableEq R] [ExactDiv R]` (`AzPolynomial/ExactDiv`, synthetic division), and `AzMvPolynomial n R ord` over any `[CommRing R] [IsDomain R] [DecidableEq R] [ExactDiv R]` (`AzMvPolynomial/ExactDivCommRing`, sibling of the existing field-only `AzMvPolynomial.exactDiv`). Used by `AzMatrix/BareissDet` so the fraction-free Bareiss determinant runs end-to-end over `AzInt`, `AzPolynomial AzInt`, or `AzMvPolynomial n AzInt ord` via the chained instances.
