# Integer factorization: plan and ledger

Started 2026-11-26.  Goal: `AzNat.factor : AzNat → List (AzNat × Nat)` — the primes with their
(nonzero) exponents, by increasing prime — fully proven and efficient.

## Ground rules

* The high-level strategy follows the list of methods FLINT documents (trial division,
  perfect-power detection, Pollard–Brent rho, Hart's one-line method, SQUFOF, `p ± 1`, the
  elliptic curve method, the quadratic sieve).  No source code of another library is read;
  the algorithms come from the papers below.
* Theory on `ℕ` is kept apart from the code on `Az*` types; every new function on an `Az*`
  type is reported to the user (Malachite mapping).
* What is proven: the result.  A divisor is used only after three comparisons (`1 < d < n`,
  `d ∣ n`), primality is `AzNat.isPrime`, and a list of primes with product `n` is Mathlib's
  factorization.  The methods that *find* divisors are unproven searches behind
  `findDivisor`; complete trial division (`trialFactor`) is the proven last resort, which
  makes the function total.

## Sources (`~/azurite-sources`)

| Method | Source |
|---|---|
| general | Crandall, Pomerance, *Prime Numbers: A Computational Perspective*, ch. 5–7 |
| perfect powers | Bernstein, *Detecting perfect powers in essentially linear time* (1998) |
| rho | Brent, *An improved Monte Carlo factorization algorithm* (1980) |
| one-line | Hart, *A one line factoring algorithm* (2012) |
| SQUFOF | Gower, Wagstaff, *Square form factorization* (2008) |
| `p − 1` | Pollard, *Theorems on factorization and primality testing* (1974) |
| `p + 1` | Williams, *A p + 1 method of factoring* (1982) |
| ECM | Lenstra (1987); Montgomery, *Speeding the Pollard and elliptic curve methods* (1987); Zimmermann, Dodson, *20 years of ECM* (2006) |
| quadratic sieve | Pomerance (1984); Silverman, *The multiple polynomial quadratic sieve* (1987); Montgomery, *A block Lanczos algorithm…* (1995); for self-initialization the walkthrough at programmingpraxis.com/2013/03/19/quadratic-sieve/ (Contini's thesis not at hand) |

## Steps

1. **Proven skeleton — DONE 2026-11-26.**
2. **Pollard–Brent rho — DONE 2026-11-26** (untimed).
3. Hart's one-line method, SQUFOF.
4. **`p − 1`, `p + 1` — DONE 2026-11-27** (untimed; step 3 skipped: machine-word rho covers its range).
5. **ECM — DONE 2026-11-27** (first version on `AzNat`; untimed, levels untuned).
6. **Quadratic sieve — DONE 2026-11-28** (multiple polynomials, one large prime; in `findDivisor` up to 80 digits; untuned).

After each step: timings on semiprimes of growing size, to place the hand-over points.

## 2026-11-26 — perfect powers

`AzNat/PerfectPower.lean`, `AzNat/Equiv/PerfectPower.lean`, theory
`Theory/PerfectPower.lean`: `isPerfectPower`, `expressAsPower` (2-adic variant, Bernstein
§21–§22).  Proven: `isPerfectPower_eq_true_iff`, `expressAsPower_eq_some`,
`expressAsPower_eq_none_iff`.  The Newton iterations are hints; the candidate root is tested
and `odd_root_unique` makes it the only possible one.  Untimed (`benchmark perfect_power`).

## 2026-11-26 — step 1, the skeleton

`AzNat/Factor.lean`, `AzNat/Equiv/Factor.lean`.

* `factor n = groupRuns (mergeSort (primeFactorList n))`.
* `primeFactorList`: `[]` for `n ≤ 1`; `trialDivide` (the primes up to `trialBound = 4096`,
  one division of `n` per prime: `trialDivideBy`, `pullOut`), then `splitFactors` on the
  cofactor.
* `splitFactors find fuel n`: `[n]` if `isPrime n`; the factors of `x`, each `k` times, if
  `expressAsPower n = some (x, k)`; those of `d` and `n / d` if `find n = some d` passes the
  check; `trialFactor n` otherwise and when the fuel (the bit length) runs out.
* `trialFactor`: complete trial division by `2, 3, 4, …` up to the square root (well-founded
  recursion on `n + (n − d)`).
* `findDivisor _ = none` for now.
* Proven: `trialFactor_spec`, `trialDivide_spec`, `splitFactors_spec` (for every `find`),
  `primeFactorList_perm`, `sorted_primeFactorList`, `groupRuns_expand/pos/key_mem/sorted`,
  **`factor_expand`** (the factorization written out is `Nat.primeFactorsList n.toNat`),
  `factor_prime`, `factor_pos`, `factor_sorted`, **`factor_exponent`**
  (`e = n.toNat.factorization p.toNat`), `factor_prod`.
* Known to be slow until step 2: a composite cofactor with two prime factors above 4096
  goes to complete trial division.  Trial division by the small primes is one division each
  (to be replaced by a remainder tree or a product–gcd as in the ECPP generator).

### New functions on `Az*` types

`AzNat.factor`, `primeFactorList`, `splitFactors`, `findDivisor`, `trialDivide`,
`trialDivideBy`, `pullOut`, `trialFactor`, `trialFactor.go`, `groupRuns`, `trialBound`;
perfect powers: `isPerfectPower`, `expressAsPower`, `perfectPowerStep`, `primeRoot?`,
`oddRoot?`, `kthRoot?`, `powModPow2`, `subLow`, `invModPow2Hint`, `rootHint`.

## 2026-11-26 — step 2, Pollard's rho method with Brent's cycle finding

`AzNat/Factor/PollardRho.lean` (a search: nothing proven, nothing needed).

* `rhoBrent n c x₀ batch budget`: Brent's algorithm `P₂″` (BIT 20 (1980), §7) for
  `f(y) = y² + c`: `x = y_r` for `r = 1, 2, 4, …`, the differences `x − y_k` for
  `3r/2 ≤ k < 2r` multiplied together modulo `n`, one gcd per `batch` of them, and the
  batch gone through again term by term when the gcd is `n`.  Returns the divisor and the
  number of terms computed.  In Montgomery form throughout (`MontCtx`: the map becomes
  `y² R⁻¹ + c`, and the unit factors `R⁻¹` do not change the gcd).
* `pollardRho n tries budget`: `c = 1, …, tries`, `x₀ = 2`, `rhoBatch = 128`.
* `findDivisor n = pollardRho n 16 rhoBudget`, `rhoBudget = 2^36` terms per constant —
  generous on purpose: until ECM and the sieve exist there is nothing to hand over to, and
  the alternative is complete trial division.  To be bounded by size once they do.
* Expected cost about `3.1 √p` multiplications modulo `n` for the smallest prime factor `p`
  (Brent (7.1)); not yet measured here.
* Benchmark: `benchmark factor <max digits per prime>` (products of two primes of 4 to 12
  digits, and a few other shapes).
* To do when timed: a one-word path (`n < 2^64`, native `UInt64` Montgomery arithmetic) if
  the `AzNat` overhead per term shows; the hand-over to SQUFOF / ECM.
* New functions on `Az*` types: `AzNat.absDiff`, `rhoNext`, `rhoBrent`, `pollardRho`,
  constants `rhoBatch`, `rhoBudget`.

## 2026-11-27 — first timings (compiled, quiet machine)

**Perfect powers** (`benchmark perfect_power 30000`; ms; 2-adic `isPerfectPower` / one
`isPow` per prime exponent):

| bits | odd, not a power | `· 2^30`, not a power | a 7th power | a square |
|---|---|---|---|---|
| 64 | 0.092 / 0.171 | 0.015 / 0.256 | 0.022 / 0.023 | 0.007 / 0.005 |
| 256 | 0.273 / 0.746 | 0.020 / 0.840 | 0.038 / 0.056 | 0.017 / 0.015 |
| 1024 | 1.06 / 3.90 | 0.040 / 3.99 | 0.070 / 0.131 | 0.038 / 0.045 |
| 4096 | 4.71 / 36.1 | 0.084 / 36.3 | 0.218 / 0.627 | 0.133 / 0.200 |
| 10000 | 17.6 / 242 | 0.260 / 244 | 0.589 / 2.36 | 0.339 / 0.762 |
| 30000 | 185 / 3859 | 1.81 / 3890 | 3.03 / 18.5 | 1.37 / 4.75 |

2–21× faster on odd non-powers, 17–2100× when a power of two divides `n` (few exponents
to try).  But the odd case is not linear: about 5 µs per prime exponent at 64 bits and
57 µs at 30000 bits (3245 exponents).  The time is in the many large exponents, whose roots
have a few bits: each still costs some 250 `AzNat` operations on one-limb numbers (Newton
levels, each with a power).  To do: a one-word path (`UInt64`, wrapping arithmetic) for
`2⌈f/p⌉ ≤ 64`, which is all `p ≥ f/32`.

**Factorization** (`benchmark factor 9`; products of two primes of `d` digits; ms, of which
primality of the two factors):

| `d + d` digits | bits | time | primality |
|---|---|---|---|
| 4 + 4 | 24–25 | 0.05–0.24 | 0.002–0.005 |
| 5 + 5 | 31–32 | 0.93–1.68 | 0.007–0.015 |
| 6 + 6 | 38 | 0.11–0.63 | 0.02–0.04 |
| 7 + 7 | 44–45 | 0.16–1.31 | 0.07–0.14 |
| 8 + 8 | 51–52 | 0.33–3.19 | 0.23–0.50 |
| 9 + 9 | 57–58 | 1.75–27.7 | 0.9–1.6 |

(the low figure of each row is a square of a prime, found by `expressAsPower`).  Others:
`30!` 0.019; `10^40 + 1` 15.2; `2^64 + 1` 2.03; `(10^9 + 7)^5` 1.21;
`2^101 − 1 = 7432339208719 · 341117531003194129` 2455.

Reading:

* Rho costs about 290 ns per term (two Montgomery products on two-limb numbers, about
  150 ns each): `2^101 − 1` needs `≈ 3.1 √p ≈ 8.5 · 10^6` terms.  A one-word path would be
  an order of magnitude faster for `n < 2^64`, where rho does most of its work.
* At 31–32 bits the time is `isPrime n` itself on the composite input: up to 32 bits it is
  `isPrimeNaive` (trial division by the odd numbers up to `√n`, on `AzNat`), about 1 ms.
  The same shows in the primality column: a 9-digit prime costs 0.5–0.8 ms to prove.
* Trial division by the 564 primes up to 4096 is one `AzNat` remainder each (tens of µs in
  all), visible at the smallest sizes.

## 2026-11-27 — the one-word layer

Written while the machine was busy: **not timed yet** (`benchmark factor`,
`benchmark perfect_power` to be repeated).

* **`AzNat/Prime/IsPrimeWord.lean`** — `isPrimeWord n : Option Bool`, `trialOddWord`: trial
  division of `n < 2^32` by `2` and the odd numbers up to `√n` in `UInt64` arithmetic.
  Proven (`Equiv/IsPrimeWord.lean`): `isPrimeWord_eq_some`
  (`= some b → (b = true ↔ Nat.Prime n.toNat)`).  `AzNat.isPrime` uses it up to 32 bits
  (`isPrimeNaive` only if it returned `none`, which it does not below `2^32`);
  `isPrime_eq_true_iff` unchanged in statement.
* **`AzNat/Factor/FactorWord.lean`** (namespace `AzNat.Word`, nothing proven) — `mulHi`, `mulMont`
  (Montgomery product modulo an odd `n < 2^63`, `R = 2^64`), `addMod`, `montOne`, `montR2`,
  `powMont`, `millerRabinRound`, `isProbablePrime` (twelve bases), `absDiff`, `rhoBrent`
  (Brent's `P₂″`, 64 differences per gcd), `sqrtWord`, `smallPrimes` (up to 1024),
  `splitWord`, **`factorWord n : Option (List UInt64)`**: trial division to 1024, cofactors
  below `2^20` are prime, otherwise Miller–Rabin, a square test, rho with
  `c = 1, 2, 3, 5, 7, 11` and `2^22` terms each; `none` when something is not split.
* **`AzNat/Factor.lean`** — `listProd`, `checkFactors n l` (product `= n`, all `isPrime`),
  `factorHint n` (`factorWord` for `n < 2^63`), `hinted n slow` (the proposal if it passes
  the check, the slow path otherwise); used at the top of `primeFactorList` and of every
  step of `splitFactors`, so every cofactor below `2^63` goes to machine words.  Proven:
  `checkFactors_spec`, `hinted_spec`; the main theorems are unchanged.
* **Perfect powers** — `lowBitsWord`, `powWord` (`r^k mod 2^64`), `invWordHint`,
  `rootWordHint`, **`oddRootWord?`**: the test of `oddRoot?` in `UInt64` when
  `2⌈f/p⌉ ≤ 64`, chosen by `primeRoot?`.  Proven: `toNat_lowBitsWord`, `toNat_powWord`,
  `oddRootWord?_spec`.
* No `native_decide`, no `@[extern]`: `UInt64` here is Lean's own type, and the proofs use
  the core lemmas (`UInt64.toNat_mul`, `toNat_mod`, …).
* Still on `AzNat`: primality of primes between `2^32` and `2^64` (Miller–Rabin + APR-CL,
  milliseconds) — a candidate for an `n − 1` certificate found with `factorWord`; trial
  division of large `n` by small primes (one division each).

## 2026-11-27 — timings with the one-word layer (quiet machine)

**Factorization** (`benchmark factor 9`; ms; before = the table above):

| `d + d` digits | bits | before | now | primality now |
|---|---|---|---|---|
| 4 + 4 | 24–25 | 0.05–0.24 | 0.003–0.060 (the first call of the process) | ≤ 0.001 |
| 5 + 5 | 31–32 | 0.93–1.68 | 0.003–0.012 | ≤ 0.001 |
| 6 + 6 | 38 | 0.11–0.63 | 0.004–0.035 | 0.001 |
| 7 + 7 | 44–45 | 0.16–1.31 | 0.022–0.078 | 0.001–0.003 |
| 8 + 8 | 51–52 | 0.33–3.19 | 0.029–0.214 | 0.004–0.007 |
| 9 + 9 | 57–58 | 1.75–27.7 | 0.036–0.52 | 0.009–0.022 |

Two 9-digit primes: 16–28 ms → 0.46–0.52 ms.  `(10^9 + 7)^5`: 1.21 → 0.25.  Unchanged, as
expected, where the cofactor to split has more than 63 bits: `10^40 + 1` 15.4,
`2^101 − 1` 2530 (rho on `AzNat`), `2^64 + 1` 1.97 (1.2 of it the APR-CL proof of the
47-bit prime).  `30!` went from 0.019 to 0.12–0.14: not understood; it is now the first
number of the run to go through `trialDivide`, so possibly a cold start — to check.

**Perfect powers.**  The first rerun was disappointing at large sizes (30000 bits: 185 →
171 ms).  `benchmark perfect_power (10^9 + bits)` (new: the time by ranges of the exponent)
showed 167 ms in the 3087 exponents of the machine-word path: for these `b = ⌈f/p⌉` is
one or two bits, the comparison on `2b` bits let a quarter of the candidates through, and
each then cost a full power `r^p`.  `oddRootWord?` now compares on all 64 bits (the word
power is at hand).  After that (odd, not a power; ms; first version / now / one `isPow` per
exponent):

| bits | first version | now | by roots |
|---|---|---|---|
| 64 | 0.092 | 0.025 | 0.23 |
| 256 | 0.273 | 0.067 | 0.76 |
| 1024 | 1.06 | 0.24 | 3.97 |
| 4096 | 4.71 | 0.88 | 37.4 |
| 10000 | 17.6 | 2.11 | 246 |
| 30000 | 185 | 8.24 | 4011 |
| 100000 | — | 51.0 | — |

At 30000 bits by ranges of the exponent: `3`: 1.2 ms; `5, 7`: 0.9; `11 … 31`: 0.9;
`37 … 929` (147 primes, `AzNat` path): 2.8; `937 …` (3087 primes, machine words): 2.0;
the inverse hint 0.35.  No wrong candidate anywhere (the `rootInt` fallback is not taken).

## 2026-11-27 — rho in two machine words

`AzNat/Factor/RhoTwoWord.lean` (namespace `AzNat.TwoWord`, nothing proven): for an odd `n` of 65
to 126 bits, residues in two `UInt64` words, Montgomery product with `R = 2^128`
(`mulMont`: the four-word product, two clearing rounds, `reduce`), `addMod`, `absDiff`,
`next`, and the loops as recursions on words (`advance`, `batch`) so that a term allocates
nothing; `rhoBrent n c batchSize budget` drives them, with one `AzNat` gcd per batch.
`pollardRho` uses it for 65–126 bits and the `AzNat` version elsewhere.  Guards check
`mulMont` against its definition (`r · 2^128 ≡ a b`, `r < n`) on 400 moduli.
**Not timed** (the machine was busy): compare `2^101 − 1` (2.53 s before) and `10^40 + 1`
with `benchmark factor 9`.
New functions: `TwoWord.reduce`, `mulMont`, `addMod`, `absDiff`, `next`, `advance`, `batch`,
`toAzNat`, `rhoBrent`.

### Timed 2026-11-27 (quiet machine, `benchmark factor 13`)

* `2^101 − 1 = 7432339208719 · 341117531003194129`: 2530 → **152 ms** (about 17 ns per
  term against 290).  `2^64 + 1`: 1.97 → 1.36 ms (1.14 of it primality).  `10^40 + 1`
  (133 bits, still on `AzNat`): 13.8 ms.
* Products of two primes of `d` digits (ms, of which primality):

  | `d + d` | bits | time | primality |
  |---|---|---|---|
  | 10 + 10 | 64–65 | 2.3–3.8 | 1.1–1.2 |
  | 11 + 11 | 71–72 | 11.6–13.0 | 1.8–2.0 |
  | 12 + 12 | 77–78 | 33–39 | 1.8–8.3 |
  | 13 + 13 | 84–85 | 65–82 | 1.8–9.4 |

  (squares of primes: 0.9–5.1 ms, nearly all of it primality.)
* Found on the way: a number of exactly 64 bits fell between the paths (`factorWord` takes
  `n < 2^63`, the two-word rho took 65 bits and more) and cost 38 ms on `AzNat`; the
  two-word rho now starts at 64 bits (3.8 ms).
* Primality is now a visible share: the proof of a prime of 33 to 44 bits by Miller–Rabin
  and APR-CL costs 1–9 ms, more than finding it up to about 11 digits.  A certificate from
  the factorization of `n − 1` (which `factorWord` gives at once) is the natural remedy.

## 2026-11-27 — primality of one-word primes by the factorization of `n − 1`

`AzNat/Prime/IsPrimeLucas.lean`, `AzNat/Equiv/Prime/IsPrimeLucas.lean`.  **Not timed yet.**

* `lucasHint n` (machine words, not verified): `2 ::` the factors of `(n − 1)/2` from
  `Word.factorWord`, and the first of twenty small primes `a` with `a^((n−1)/q) ≠ 1` for
  every prime `q ∣ n − 1` (`Word.powMont`).
* `lucasCheck n a l` (on `AzZMod n`): `listProd l = n − 1`, `a^(n−1) = 1`,
  `a^((n−1)/q) ≠ 1` for the distinct `q` of `l`.
* `lucasCertified fuel n`: up to 32 bits `isPrimeWord`; up to 63 bits the hint, the check,
  and the certification of every `q` (fuel 40 from `isPrime`: each level at least halves).
* Proven: `lucasCheck_prime` (with Mathlib's `lucas_primality`), **`lucasCertified_prime`**
  (`= true → Nat.Prime n.toNat`), `toNat_listProd`, `isPrimeWord_toUInt64`.
* `isPrime`, 33–80 bits: `(size ≤ 63 ∧ Word.isProbablePrime ∧ lucasCertified 40) ∨
  (millerRabin ∧ aprclOrEcpp)` — the machine-word probable-prime test only decides whether
  the certificate is attempted, so that composites do not pay for a factorization of
  `n − 1`; `isPrime_eq_true_iff` unchanged in statement.
* Not covered: numbers of exactly 64 bits (the machine-word arithmetic needs `n < 2^63`),
  and 65–80 bits (two words): still Miller–Rabin and APR-CL.
* `listProd` moved here from `Factor.lean`.
* New functions: `AzNat.lucasHint`, `lucasCheck`, `lucasCertified`, `listProd`.

### Timed 2026-11-27 (quiet machine, `benchmark factor 13`)

Primality of the two factors, before → with the certificates (ms): 10 + 10 digits
1.1–1.2 → 0.08–0.13; 11 + 11: 1.8–2.0 → 0.13–0.15; 12 + 12: 1.8–8.3 → 0.16–0.18;
13 + 13: 1.8–9.4 → 0.18–0.20; the two factors of `2^101 − 1` (43 and 59 bits):
5.7 → 0.20.  Totals: 10 + 10 digits 1.4–2.8 (were 2.3–3.8); 11 + 11: 10.7–11.9;
12 + 12: 32; 13 + 13: 64–77 (rho is now nearly all of it); squares of primes of 10 to 13
digits 0.20–0.22 (were 0.9–5.1); `2^64 + 1` 0.32 (was 1.36); `2^101 − 1` 151;
`10^40 + 1` 13.0, of which 3.7 the proof of its 26-digit prime (above the range of the
certificates).  `30!` is back at 0.017: the 0.12 of the earlier runs was the first use of
`trialDivide` in the process, which in this run falls on an earlier line.

## 2026-11-27 — step 4, the `p − 1` and `p + 1` methods

`AzNat/Factor/PPlusMinusOne.lean` (namespace `AzNat.PM1`; searches, nothing proven).  **Not timed.**

* `pMinusOne n a B₁ B₂` (Pollard 1974): `a^M`, `M = ∏_{q ≤ B₁} q^⌊log_q B₁⌋`, one prime
  power at a time (`powSmall`, `primePower`), `gcd(a^M − 1, n)`.
* `pPlusOne n P B₁ B₂` (Williams 1982): `V_M(P)` by the binary ladder `lucasPair`
  (`V_{2k} = V_k² − 2`, `V_{2k+1} = V_k V_{k+1} − P`), `gcd(V_M − 2, n)`; a `p + 1` method
  when `P² − 4` is a non-residue modulo `p`, a `p − 1` method otherwise.
* `stage2` (shared; Montgomery 1987, §4): from `V₁ = α + α⁻¹` (`α = a^M` for `p − 1`, by
  one modular inverse), the product of `V_{kw} − V_j`, `w = 210`, `0 < j < 105` prime to
  `w`, over the pairs with `kw − j` or `kw + j` a prime in `(B₁, B₂]`;
  `V_{(k+1)w} = V_w V_{kw} − V_{(k−1)w}`.  About one multiplication per prime; the primes
  as a byte array.
* On `AzNat` in Montgomery form (`MontCtx`) for every size.
* `findDivisor` is now a schedule: rho `2^21` terms; `p − 1` and `p + 1` (`P = 3`) with
  `B₁ = 10^5`, `B₂ = 3 · 10^6` (`pm1B₁`, `pm1B₂`; together about a quarter of the
  multiplications of the first rho round); rho `2^26` terms × 4 constants; `p + 1` with
  `P = 5, 7`; rho without limit.  **Untuned** — the bounds are guesses to be revised with
  measurements and again when ECM exists.
* Guards: 12- and 16-digit primes with smooth `p − 1` or `p + 1` (one prime of the order
  above `B₁` for the second stage) times a 51-digit prime; `lucasPair` against the
  recurrence.  A test prime had `P² − 4` a square for every `P ≤ 13`: the starting values
  matter.
* New functions: `PM1.subMod`, `powSmall`, `lucasPair`, `primePower`, `proper`, `stage2`,
  `pMinusOne`, `pPlusOne`; constants `pm1B₁`, `pm1B₂`.

### Timed 2026-11-27 (quiet machine) — the schedule of `findDivisor`

Cost of the methods when they find nothing, default bounds `B₁ = 10^5`, `B₂ = 3 · 10^6`
(ms; `benchmark factor 3`, last lines):

| `n` | `p − 1` (first stage) | `p + 1` (first stage) | rho, `2^17` terms |
|---|---|---|---|
| 101 bits (two words) | ≈ 165 (38) | 199–205 (74–76) | 4.5 (was 6.2 with a gcd per 128 terms) |
| 217 bits | 257–264 (92–93) | 310–339 (143–147) | 186–187 |
| 333 bits | 367–369 (145–147) | 450–454 (231–232) | 292 |

So on `AzNat` (above 126 bits) `p − 1` costs as much as `1.8 · 10^5` terms of rho and
`p + 1` as much as `2.2 · 10^5`; on two words, where a term of rho costs about 20 ns but
`p ± 1` still run on `AzNat`, the two together cost as much as `2^24` terms.

What the first schedule (rho `2^21` → `p − 1` → `p + 1` → rho `2^26` × 4 → …, the same for
all sizes) did: `2^101 − 1` 151 → 334 ms (0.18 s of `p ± 1` in the way, and the second rho
round began again with the same constant); the 16-digit primes with smooth `p ∓ 1` times a
51-digit prime 3.1–3.4 s, of which 3 s the first rho round on `AzNat` (1.4 µs per term at
217 bits) before `p − 1`, which alone takes 0.09 s.

Now:

* two words (64–126 bits): rho `2^26` terms (about 1.3 s; prime factors up to some
  `5 · 10^14`) → `p − 1` → `p + 1` (`P = 3`) → rho with the constants `2, 3, …`;
* above: rho `2^17` terms → `p − 1` → `p + 1` (`P = 3, 5, 7`) → rho with the constants
  `2, 3, …`.

Two more things the timings showed:

* `p − 1` with the base `2` found nothing in `2^101 − 1` although
  `7432339208719 − 1 = 2 · 3 · 101 · 44029 · 278557` is within the bounds: `2` has order
  `101` modulo all of `2^101 − 1`, so the first stage ended with `a^M ≡ 1 (mod n)`.
  `pMinusOne` now goes on to the bases `a + 1`, `a + 2` when that happens.
* In two words the gcd of each batch (about 3 µs) was more than half of the time of 128
  terms: `rhoBatchTwoWord = 2048`.

After that (`benchmark factor 13`, ms; before = the previous table): 10 + 10 digits
1.2–2.9; 11 + 11: 8.3–9.3 (were 10.7–11.9); 12 + 12: 25.6 (32); 13 + 13: 52–57 (64–77);
`2^101 − 1` 115 (151); 16-digit prime with smooth `p − 1` × 51 digits 324; with smooth
`p + 1` 638 (`P = 3` is the right starting value for this one).

Still guesses: `B₁`, `B₂` themselves (to be set together with ECM, for which `p − 1` is
the usual cheap first step), and the number of starting values of `p + 1`.

## 2026-11-27 — step 5, the elliptic curve method

`AzNat/Factor/ECM.lean` (namespace `AzNat.ECM`; a search, nothing proven).  **Not timed.**

* Montgomery curves in `(X : Z)` coordinates (`Pt`), `dbl`, `add` (with the difference),
  `ladder` (`(k P, (k + 1) P)`); Suyama's parametrization (`suyama`: `u = σ² − 5`,
  `v = 4σ`, point `(u³ : v³)`, `a₂₄ = (v − u)³(3u + v)/(16 u³ v)`, one inversion modulo
  `n`, which may itself show a divisor).
* First stage: the prime powers up to `B₁` (`stage1Powers`), one ladder each; `gcd(Z, n)`.
* Second stage (`stage2`): `w = 210`, the points `j Q` and `T_k = k w Q` by differential
  additions, and the product of `(X_T − X_j)(Z_T + Z_j) + X_j Z_j − X_T Z_T` over the
  pairs with a prime `k w ± j ∈ (B₁, B₂]` (`primeFlags`): two multiplications per pair.
* `curveWith`, `curve`, `ecm n curves B₁ B₂ σ₀` (the tables shared by the curves),
  `levels` (`B₁` and number of curves for factors of 15, 20, …, 40 digits: 2000 / 25,
  11000 / 90, 50000 / 300, 250000 / 700, 10^6 / 1800, 3 · 10^6 / 5100 — the customary
  values, which assume a better second stage than this one), `ecmLevels n first count`
  (`B₂ = 100 B₁`, at most `5 · 10^7`).
* `findDivisor`: two words: rho `2^24` → `p − 1` → ECM levels → rho; larger: rho `2^17`
  → `p − 1` → `p + 1` (`P = 3`) → ECM levels → rho.
* Guards: the arithmetic (two ladders against one, doubling against the ladder,
  `3P = 2P + P`) on four moduli; splitting products with a 7-, 10- or two 10-digit primes;
  a curve that needs the second stage; a prime gives nothing.  In the interpreter, 8 of 40
  curves find a 10-digit prime with `B₁ = 500`, `B₂ = 30000`, 2 of 40 with the first
  stage alone.
* On `AzNat` in Montgomery form for every size, about 11 multiplications per bit of the
  first stage.  To do after timing: two-word arithmetic for two-word `n`; the levels and
  `B₂/B₁`; a windowed or PRAC first stage.
* New functions: `ECM.addM`, `subM`, `Pt`, `dbl`, `add`, `ladder`, `primePower`, `proper`,
  `suyama`, `primeFlags`, `stage2`, `curveWith`, `stage1Powers`, `curve`, `ecm`, `levels`,
  `ecmLevels`.

### Timed 2026-11-27 (quiet machine, `benchmark factor 20`, 85 s in all)

One curve, both stages (`B₂ = 100 B₁`), no success, with its own tables (ms):

| `B₁` | 333 bits (first stage) | 101 bits |
|---|---|---|
| 2000 | 58–62 (24–25) | 24–25 |
| 11000 | 313–327 (138–142) | 125–133 |
| 50000 | 1400–1418 (623–633) | 570–582 |
| 250000 | 6850–6885 (3141–3168) | 2811–2857 |

About 11 multiplications per bit of the first stage give some 0.75 µs per Montgomery
product at 333 bits (six limbs) and 0.3 µs at 101 bits (two limbs): the `AzNat` product
with its allocations is what limits ECM here.

Products of two primes of `d` digits (ms; three per size, the middle one a square, and one
more of another shape):

| `d + d` | bits | times |
|---|---|---|
| 14 + 14 | 91 | 27, 193 |
| 15 + 15 | 97–98 | 419, 1506, 1494 |
| 16 + 16 | 104–105 | 62, 2183, 2090 |
| 17 + 17 | 111 | 649, 631, 770 |
| 18 + 18 | 117–118 | 4722, 1062, 3425 |
| 19 + 19 | 124–125 | 3867, 6412, 3938 |
| 20 + 20 | 131 | 21906, 1154, 3371 |
| 20 + 40 | 198 | 3867 |

(squares of primes of 14 to 20 digits: 0.27–0.42 ms, 3 ms at 20 digits where the
certificates by `n − 1` no longer apply.)  Rho alone would need some 200 s for a 19-digit
factor in two words; with ECM a 20-digit factor comes in 1 to 22 s.

To do, in this order: (1) ECM in two machine words (the level for 15 digits costs 0.6 s
on `AzNat` against about 2 s of rho for a 15-digit factor: with word arithmetic it would
win from some 13 digits); (2) a Montgomery product for small `AzNat` moduli that does not
allocate per operation (also for rho above 126 bits, `p ± 1`, ECPP); (3) the levels and
`B₂/B₁` once (1) and (2) are in.

## 2026-11-27 — ECM in two machine words

`AzNat/Factor/EcmTwoWord.lean` (namespace `AzNat.TwoWord`; nothing proven).

* The method of `ECM.lean` for an `n` of 64 to 126 bits on `TwoWord.mulMont`: `Curve`
  (`n`, `−n⁻¹`, `a₂₄` in words), `subMod`, `dbl`, `add` (inline, on words), `Pt`,
  `ladderGo` / `ladder` (a recursion on the eight words of the pair), `dblPt`, `addPt`,
  `stage2Row` (the inner loop of the second stage, a recursion on the words of the
  product), `stage2`, `words`, `curveWith`, `curve`.  The curve and the starting point come
  from `ECM.suyama` (the `R` of `MontCtx` for such an `n` is the same `2^128`).
* `ECM.ecmFast`, `ECM.ecmLevelsFast`: two words for 64–126 bits, `AzNat` otherwise.
* Guards: for 26 pairs `(n, σ)` the result of `TwoWord.curve` equals that of `ECM.curve`
  (the same divisor, or nothing).

### Timed 2026-11-27 (quiet machine)

One curve at 101 bits, `B₂ = 100 B₁`, with its own tables (ms; `AzNat` / two words / two
words, first stage alone): `B₁ = 2000`: 25 / 6.2 / 0.48; 11000: 131 / 35–37 / 2.5–2.7;
50000: 572–586 / 164–170 / 12.1; 250000: 2860–3050 / 870–950 / 58–61.  The first stage is
20 times faster; the rest of the single-curve figure is mostly the tables, which the
method shares: ten curves at 124 bits take 17 ms (`B₁ = 2000`, 4.3 the first stages) and
93 ms (`B₁ = 11000`, 22).

With the old order (rho `2^24`, `p − 1`, then the levels) the rows of 15 to 19 digits all
took 0.4–1.1 s: rho (0.33 s) and `p − 1` on `AzNat` (0.2 s) before any curve.  New order
for two words: rho `2^18` → the first two levels → `p − 1` → the other levels.

`benchmark factor 1000` (products of two primes of 16 and of 19 digits; total ms of 12
runs with different `σ`, at most 400 curves each; all found unless noted):

| `B₁` | `B₂/B₁` = 10 | 25 | 50 | 100 | 200 |
|---|---|---|---|---|---|
| 16 + 16: 1000 | 463 (11 found) | 338 | 409 | 452 | 638 |
| 2000 | 424 | 319 | 400 | 498 | 353 |
| 5000 | 299 | 340 | 379 | 406 | 674 |
| 11000 | 402 | 471 | 426 | 794 | 1365 |
| 25000 | 707 | 638 | 988 | 1622 | 2901 |
| 19 + 19: 5000 | 1628 (11) | 1625 (11) | 2070 (11) | 1729 | 2394 |
| 11000 | 1562 | 1591 | 1543 | 2180 | 2513 |
| 25000 | 2344 | 1291 | 1792 | 2355 | 3865 |

(19 + 19 with `B₁ ≤ 2000`: 2 to 11 of 12 found within 400 curves.)  Twelve runs are few and
the figures scatter, but `B₂ = 25 B₁` is the best or close to it nearly everywhere and
`100` or `200` cost up to twice as much: in two words `ecmLevelsFast` now takes
`B₂ = 25 B₁` and half as many curves again.  On `AzNat` the first stage is relatively more
expensive, so `100` stays there until measured.

After both changes (`benchmark factor 20`, ms; `AzNat` ECM with the old order → two words):

| `d + d` | before | now |
|---|---|---|
| 12 + 12 | 25.6 | 11.9–12.8 |
| 13 + 13 | 50–56 | 24.6–31.5 |
| 14 + 14 | 27–193 | 12.5–19.8 |
| 15 + 15 | 419–1506 | 35–47 |
| 16 + 16 | 62–2183 | 15–106 |
| 17 + 17 | 631–770 | 93–267 |
| 18 + 18 | 1062–4722 | 21–150 |
| 19 + 19 | 3867–6412 | 124–227 |

`2^101 − 1`: 110 → 18.5.  Unchanged above two words: 20 + 20 digits 1.2–22.6 s,
20 + 40 digits 3.9 s.

## 2026-11-28 — ECM in four machine words

`AzNat/Factor/EcmFourWord.lean` (namespace `AzNat.FourWord`; nothing proven).  **Not timed.**

* Why not a faster product on `AzNat` itself: an `AzNat` is an array of `UInt64`, and every
  limb written to such an array is a heap object; a Montgomery product of six limbs writes
  some seventy.  Here a residue is a record of four words (`W4`, scalar fields: one object)
  and the product is written out on words: `round` (one of the four rounds
  `(t + x b + m n)/2^64`, inline), `mulMont` (`R = 2^256`, the `R` of `MontCtx` for three
  and four limbs), `addMod`, `subMod`, `ge`, `addWords`, `subWords`.
* For an odd `n` of 127 to 252 bits: `Pt`, `Curve`, `dbl`, `add`, `ladderGo`, `ladder`,
  `stage2`, `curveWith`, `curve` — the method of `ECM.lean` on these.
* `ECM.ecmFast` and `ecmLevelsFast` (moved here from `EcmTwoWord.lean`) choose two words,
  four words or `AzNat` by the size; `ECM.stage2Ratio` (25 in two words, 100 otherwise,
  the latter not yet measured in four words).
* `findDivisor`, 127–252 bits: rho `2^14` terms → the first two levels → `p − 1` →
  `p + 1` → the other levels (rho and `p ± 1` still on `AzNat` there).
* Guards: `mulMont` against its definition on 500 moduli of 127 to 252 bits, `addMod` and
  `subMod` on 200; `FourWord.curve` equal to `ECM.curve` for 18 pairs `(n, σ)`.
* Benchmark: `benchmark factor 20` prints four curves at 217 bits on `AzNat` and in four
  words; `benchmark factor 1000` now also tunes 20 + 20 and 20 + 40 digits.
* New functions: `FourWord.W4`, `ofAzNat`, `toAzNat`, `ge`, `subWords`, `addWords`,
  `addMod`, `subMod`, `round`, `mulMont`, `Pt`, `Curve`, `dbl`, `add`, `ladderGo`, `ladder`,
  `stage2`, `curveWith`, `curve`; `ECM.stage2Ratio`.

### Timed 2026-11-28 (quiet machine)

Four curves at 217 bits, both stages, `B₂ = 100 B₁` (ms; `AzNat` / four words / four
words, first stages alone): `B₁ = 2000`: 151 / 18.5 / 5.9; 11000: 777 / 96 / 32 — eight
times faster.

`benchmark factor 20`: 20 + 20 digits 22.6 s, 1.2 s, 3.4 s → 3.05 s, 0.09 s, 0.34 s;
20 + 40 digits 3.9 → 0.35 s; the 16-digit prime with smooth `p + 1` times 51 digits
0.63 → 0.21 s.

`benchmark factor 1000` for four words (total ms of 12 runs, at most 400 curves each):

| `B₁` | `B₂/B₁` = 10 | 25 | 50 | 100 | 200 |
|---|---|---|---|---|---|
| 20 + 20: 5000 | 9721 (10 found) | 9094 (10) | 10273 (11) | 9613 | 14701 |
| 11000 | 14013 | 7875 | 9212 | 11624 | 16669 |
| 25000 | 13533 | 14924 | 13982 | 19959 | 30747 |
| 20 + 40: 5000 | 13810 (7) | 13758 (8) | 14274 (11) | 15930 (11) | 24390 (11) |
| 11000 | 20332 (11) | 14337 | 15678 | 21614 | 28279 |
| 25000 | 22808 | 22039 | 19105 | 23738 | 32072 |

`B₁ = 11000` with `B₂ = 25 B₁` is the best cell for both (a third less than with `100 B₁`):
`stage2Ratio` is 25 for four words as well.  A 20-digit factor then costs 0.66 s on
average out of a 40-digit number and 1.2 s out of a 60-digit one.
With that ratio: 20 + 20 digits 1.50 s, 0.067 s, 0.23 s; 20 + 40 digits 0.25 s.

## 2026-11-28 — step 6, the quadratic sieve (first version)

`AzNat/Factor/QuadraticSieve.lean` (namespace `AzNat.QS`; a search, nothing proven).  Not yet
called by `findDivisor`.

Design (Silverman 1987, read in full; Pomerance's survey and Montgomery's block Lanczos not
needed for this version):

* **Sieve kernel**: `sieveAdd`, `sievePoly`, `scanGo` / `scan`, `zeros`, `clear` on a
  `ByteArray`.  **Timed 2026-11-28** (`benchmark qs_sieve 200`): 1.57–1.63 ns per byte
  update for every size from 10^4 positions / 238 primes to 10^6 / 9591; clearing and
  scanning 1.37 ns per position (with a low threshold, so many candidates).  One polynomial
  of Silverman's 60-digit row (`M = 350000`, primes to 60000) costs about 6 ms.
* **Small primes** (`Nat` below `2^31`): `powModSmall`, `legendreSmall`, `sqrtModSmall`
  (Tonelli–Shanks).
* **Parameters**: `Params`, `paramsFor` (factor base size, `M`, large prime bound as
  `pmax^(q/4)`, after Silverman's Table 1, with the large prime kept below `pmax²`),
  `multiplier` (modified Knuth–Schroeppel function over the primes to 300), `factorBase`
  (prime, root of `kn`, `2^64 mod p`).
* **Polynomials**: `Q(x) = A x² + 2Bx − C'`, `A = D²`, `D ≡ 3 (mod 4)` prime with `kn` a
  square modulo `D`, `B² ≡ kn (mod A)` by one lifting step, `C' = (kn − B²)/A`;
  `(Ax + B)² = A Q(x) + kn`, so `H = (Ax + B) D⁻¹`, `H² ≡ Q(x) (mod n)` (no condition on
  `kn mod 4`).  `Poly`, `makePoly`, `nextD`, `polyValue`, `polyH`, `startPositions`
  (`(±t − B) A⁻¹ + M mod p`, with `B` from its two words), `powModAz`.
* **Relations**: `Rel` (`H`, exponents by column: sign, 2, the factor base),
  `columnPrime`, `Rel.check` (`H² ≡ ± ∏ p^e · L`, kept in the code: a relation that fails
  is dropped), `tryCandidate` (division only by the primes whose class contains the
  position).  One large prime: partial relations in a hash map by `L`; two with the same
  `L` are multiplied and divided by `L`.
* **Linear algebra**: bit rows in `UInt64` words (`bitZeros`, `bitFlip`, `bitTest`,
  `bitLowest`, `bitXor`), `dependencies` (each row reduced by the pivots so far, with the
  set of relations it is a sum of), `fromDependency` (`gcd(∏H − ∏p^(e/2), n)`),
  `parityRow`, `solve`.
* **Driver**: `State`, `step` (one polynomial), `qsWith n P maxPolys` (returns the divisor
  and the numbers of polynomials, candidates, relations), `qs`, `logRound`.
* Guards: the kernel against the definition; square roots modulo eleven primes; a
  polynomial (`B² ≡ kn`, `A C' + B² = kn`, both starting positions are roots for every
  prime of the factor base); a small dependency; end to end on 19-, 23- and 26-digit
  numbers (in the interpreter: 1, 6, 2 and 30 polynomials, 116–181 relations out of
  760–930 candidates).
* Benchmark: `benchmark qs_sieve <polys>` (kernel), `benchmark qs_sieve (1000 + d)` (the
  whole method on products of two primes of equal length up to `d` digits).
* To do: timing of the whole method and the hand-over from ECM; the threshold (about eight
  candidates per relation now); skipping the smallest primes in the sieve; the matrix
  (every word written is a heap object; fine for a few thousand columns); several
  polynomials per `A` (self-initialization) if the setup shows in the timings.

### Timed 2026-11-28 (quiet machine) — the sieve as a whole, and in `findDivisor`

`benchmark qs_sieve 1064` (products of two primes of equal length; all factored):

| digits | bits | factor base | `M` | time | polynomials | candidates | relations |
|---|---|---|---|---|---|---|---|
| 24 | 78 | 100 | 5000 | 7.8 ms | 9 | 879 | 132 |
| 30 | 98 | 200 | 25000 | 19.9 ms | 15 | 1635 | 219 |
| 36 | 118 | 400 | 25000 | 77 ms | 59 | 5412 | 420 |
| 40 | 131 | 900 | 50000 | 369 ms | 64 | 21428 | 918 |
| 44 | 144 | 900 | 50000 | 505 ms | 177 | 26050 | 917 |
| 48 | 158 | 1200 | 100000 | 1.67 s | 659 | 42526 | 1214 |
| 52 | 171 | 2000 | 250000 | 3.86 s | 523 | 69914 | 2021 |
| 56 | 184 | 2000 | 250000 | 12.5 s | 3281 | 98504 | 2014 |
| 60 | 198 | 3000 | 350000 | 19.8 s | 2798 | 158410 | 3015 |
| 64 | 211 | 4500 | 500000 | 51.9 s | 6310 | 191774 | 4514 |

`findDivisor` is now: rho briefly (`2^18` terms in two words, `2^14` on `AzNat`) → some
curves (`curvesBeforeSieve d`: a quarter to a third of the sieve's time for `d` digits:
5 curves of the first level up to 30 digits, 20 up to 38, 37 up to 46, then the second
level with 25 or 135 curves, and 100 or 450 of the third above 58 and 66 digits) → `p − 1`
above 50 digits, `p + 1` above 54 → the sieve up to `sieveDigits = 80` → all the levels of
ECM → rho.  `ECM.ecmAt n level curves`.

`benchmark factor 30` with that (products of two primes of `d` digits each, ms; before =
ECM only):

| `d + d` | before | now |
|---|---|---|
| 15 + 15 | 35–47 | 33–35 |
| 17 + 17 | 93–267 | 83–114 |
| 19 + 19 | 124–227 | 133–143 |
| 20 + 20 | 67–1500 | 70–533 |
| 22 + 22 | — | 644–842 |
| 24 + 24 | — | 1845–2107 |
| 26 + 26 | — | 5380–6146 |
| 28 + 28 | — | 10590–14592 |
| 30 + 30 | — | 27057–28004 |

20 + 40 digits 241; the 16-digit primes with smooth `p ∓ 1` times 51 digits 96–99 (ECM
finds them before `p ± 1` are tried).

Limits of this version: the prime `D` of the polynomials has to fit in a machine word and
the table of parameters stops at 66 digits, hence `sieveDigits = 80`; nothing between 64
and 80 digits has been run.  To do: tighten the threshold (23–40 candidates per relation
above 40 digits), skip the smallest primes in the sieve, parameters by measurement,
several polynomials per `A`, a matrix step that scales (structured elimination or block
Lanczos) before going beyond some 70 digits.

## 2026-11-28 — the sieve tuned, 64 to 80 digits, the matrix step

**Tuning** (`benchmark qs_sieve (2000 + d)`: each setting varied alone; whole run, ms).
First a profile per polynomial at 40 / 52 / 60 digits (ms): setup 0.20 / 0.62 / 0.95,
sieve 0.44 / 2.26 / 2.88, scan 0.13 / 0.63 / 0.91, candidates 3.07 / 2.41 / 1.42 — the
candidates dominated at 40 digits: with the large prime allowed up to `pmax²` there were
235 partial relations per polynomial, nearly all never matched.

| setting | 40 digits | 52 digits |
|---|---|---|
| large prime below `1 / 10 / 30 / 100 / 300 pmax / pmax²` | 185 / 185 / 186 / 207 / 231 / 370 | 5526 / 3687 / 3429 / 3519 / 3305 / 3948 |
| primes below `0 / 20 / 40 / 80 / 160` left out of the sieve | 206 / 177 / 179 / 212 / 174 | 3237 / 2653 / 2709 / 2714 / 2869 |
| slack `2 / 4 / 6 / 8 / 10` | 185 / 189 / 206 / 229 / 265 | 3751 / 3430 / 3271 / 3205 / 3276 |

`Params` now has `lpMult` (large prime below `lpMult · pmax`), `slack`, `skip` (primes below
it are left out of the sieve; their average contribution `∑ 2 log₂ p / p` comes off the
threshold): `30`, `4`, `30` up to 45 digits and `200`, `7`, `30` above.  `H` is computed
only for the candidates that are kept.  Factor base and interval at 48 digits
(`benchmark qs_sieve 3048`, 20 combinations): Silverman's `1200`, `M = 100000` gives
1146 ms, the best cell (`1200`, `200000`) 1050; kept.

**Matrix**: `dependencies` reduces every row from its highest column down (`bitHighest`):
the high columns are the large primes, few relations contain them, so most rows become a
pivot at once.  `collect` (the relations) and `solve` are now separate, and
`benchmark qs_sieve (4000 + d)` times them apart.

**The sieve alone**, first version → now (products of two primes of equal length):

| digits | first version | now | of which matrix |
|---|---|---|---|
| 24 | 7.8 ms | 5.6 ms | |
| 30 | 19.9 ms | 14.0 ms | |
| 36 | 77 ms | 52 ms | |
| 40 | 369 ms | 156 ms | |
| 44 | 505 ms | 278 ms | |
| 48 | 1.67 s | 1.05–1.14 s | 27 ms |
| 52 | 3.86 s | 2.52 s | |
| 56 | 12.5 s | 9.2–9.7 s | 110 ms |
| 60 | 19.8 s | 12.4 s | 270 ms |
| 64 | 51.9 s | 41.4 s | 0.83 s |
| 68 | — | 96 s | 2.2 s |
| 72 | — | 238 s | 6.3 s |
| 76 | — | 707 s (11.8 min) | 16.4 s |
| 80 | — | 1594 s (26.6 min) | 19.2 s |

Parameters above 66 digits (extrapolated, not tuned): factor base 6500 / `M` 700000 up to
71 digits, 9000 / 10^6 up to 75, 13000 / 1.5 · 10^6 up to 80.  Every size was factored at
the first attempt.  The matrix stays at 1–3 % of the time: no need for block Lanczos up to
80 digits.

**`findDivisor`**: `curvesBeforeSieve` rescaled to the new sieve times (third level: 20
curves up to 62 digits, 60 up to 66, 200 up to 72, then the full third level and 100 curves
of the fourth).  `benchmark factor 30` (ms): 20 + 20 digits 217; 22 + 22: 393–478;
24 + 24: 1227–1493; 25 + 25: 1482–1698; 26 + 26: 3240–3992; 28 + 28: 7017–11447;
30 + 30: 15771–18768 (27–28 s before the tuning).

`lake exe examples` now factors `2^128 + 1` (0.30 s), `10^40 + 1` (9 ms), `30!` and a
product of two 25-digit primes (1.7 s); `Examples.lean` has a section on `factor`.

Still open: several polynomials per `A` (self-initialization); parameters above 66 digits
by measurement; `D` beyond a machine word (above 80 digits); rho and `p ± 1` in machine
words above 126 bits; ECM above 252 bits.

## 2026-11-28 — self-initializing polynomials, no limit at 80 digits

`AzNat/Factor/QuadraticSieve.lean`: the polynomials are now those of the self-initializing
quadratic sieve.  `A = q₁ ⋯ q_s` with primes of the factor base, `B_l = γ_l A/q_l`,
`b = ± B₁ ± ⋯ ± B_s` (`2^(s−1)` polynomials per `A`), `Q(x) = A x² + 2bx − C'`,
`H = A x + b`, `H² ≡ A Q(x)`: the primes of `A` get one more in their exponents.  The
polynomials of an `A` are gone through in Gray-code order (`grayStep`); the starting
positions change by `∓ 2 B_l A⁻¹ mod p`, computed once per `A` (`AData.deltas`).

* New: `AData`, `makeA`, `addSigned`, `polyOf`, `firstPositions`, `grayStep`, `AChoice`,
  `planA` (`s` primes of about `target^(1/s)`, about `2^11.5` when the factor base allows),
  `chooseA` (`s − 1` primes from a window by a linear congruential sequence, the last one
  to bring the product closest to `√(2kn)/M`; used sets are remembered).  `Poly` has a
  signed `b`; `State` has `seed`, `used`.  Gone: `makePoly`, `nextD`, `startPositions`, and
  with them the bound on `D` (the 80-digit limit).  The primes of `A` are not sieved
  (`sievePoly` skips a prime whose position is `≥ p`) and always tried in `tryCandidate`.
* Guards: for the eight polynomials of an `A`, `b² ≡ kn (mod A)`, `A C' + b² = kn`, the
  `b` are distinct, and the starting positions kept up to date by the Gray-code steps are
  roots modulo every prime of the factor base outside `A`.

**Timed (quiet machine).**  With the old table, so only the polynomials differ (ms):
40 digits 156 → 102; 44: 278 → 186; 48: 1138 → 786; 52: 2522 → 1779; 56: 9664 → 6746.

Factor base × interval with self-initialization (`benchmark qs_sieve 3040 / 3048 / 3056`):
40 digits flat at 94–102 ms for factor bases 450–900 and `M` 12500–50000; 48 digits best
`1200`, `M = 50000`: 724 ms (`100000`: 791; factor base 600: 1140–1635; 2400: 1083–1164);
56 digits best `3000`, `M = 62500–125000`: 5.14 s (`2000`, `250000`: 6.98; `1000`:
12.4–23.1; `4000`: 5.3–6.0).  A shorter interval and a larger factor base, as expected when
changing polynomial is cheap.  New `paramsFor`: 100 / 5000, 200 / 12000, 400 / 15000,
700 / 25000 (to 45 digits), 1200 / 50000 (49), 2000 / 60000 (53), 3000 / 65000 (57), then
extrapolated: 4000 / 80000 (61), 5500 / 10^5 (65), 8000 / 130000 (69), 11000 / 160000
(73), 15000 / 2 · 10^5 (77), 20000 / 250000 (81), 26000 / 3 · 10^5 (85), 34000 / 350000
(90), 45000 / 4 · 10^5.

Large prime bound, primes left out, slack again (`2048`, `2060`): flat around the defaults
(48 digits: 742–766 ms for `30–300 pmax`; 746–760 for primes below 20–80 left out, 971
with none; 745–780 for slack 2–8).  Unchanged.

**The sieve alone**, one polynomial per `A` (tuned) → self-initializing with the new table:

| digits | before | now | of which matrix |
|---|---|---|---|
| 24 | 5.6 ms | 5.0 ms | |
| 30 | 14.0 ms | 13.6 ms | |
| 36 | 52 ms | 41 ms | |
| 40 | 156 ms | 98 ms | |
| 44 | 278 ms | 193 ms | |
| 48 | 1.14 s | 0.74 s | |
| 52 | 2.52 s | 1.53 s | |
| 56 | 9.66 s | 5.01 s | |
| 60 | 12.4 s | 7.69 s | |
| 64 | 41.4 s | 24.5 s | |
| 68 | 96 s | 53.7 s | |
| 72 | 238 s | 139 s | 9.2 s |
| 76 | 707 s | 390 s (6.5 min) | 24 s |
| 80 | 1594 s | 708 s (11.8 min) | 55 s |
| 84 | — | 2294 s (38 min) | 125 s |

All factored at the first attempt.  The matrix is 5–8 % of the time from 72 digits on and
grows faster than the sieving (cubic in the factor base): the part to watch beyond 90
digits.

**`findDivisor`**: `sieveDigits = 90`; `curvesBeforeSieve` rescaled.  `benchmark factor 30`
(ms): 19 + 19 digits 81–92; 20 + 20: 149–174; 22 + 22: 309–389; 24 + 24: 928–1029;
25 + 25: 1115–1401; 26 + 26: 1816–2205; 28 + 28: 5101–6759; 30 + 30: 9771–11114 (15771–18768
before, 27–28 s with the first version).  `lake exe examples`: `2^128 + 1` 183 ms, two
25-digit primes 1.4 s.

Also: `Examples.lean` §1 and the labels of `Examples/Main.lean` now describe `isPrime` as it
is (certificates, APR-CL when none is found).

Still open: parameters above 56 digits are extrapolated; the matrix beyond 90 digits; rho
and `p ± 1` in machine words above 126 bits; ECM above 252 bits; a double large prime
variation.

## 2026-11-28 — the remaining open points, looked at

No new measurements; from the figures above.

* **ECM before the sieve above 252 bits — a defect, fixed.**  `curvesBeforeSieve` was
  scaled with the cost of a curve in machine words, but from 77 digits (253 bits) on ECM
  runs on `AzNat`: 0.32 s a curve at the second level, 1.4 s at the third, 6.9 s at the
  fourth (333 bits).  The entries for 77–90 digits asked for 450 curves of the third level
  and 100–300 of the fourth: 22 to 45 minutes of ECM before a sieve of 7 to 40 minutes.
  Now 70 curves of the third level up to 81 digits (about 2.5 min before a 12 min sieve),
  300 up to 85, and the full third level with 100 curves of the fourth above.  The README
  no longer quotes a time for two 40-digit primes: the 12 minutes were the sieve alone.
  Proper remedy: ECM on a record of six or eight words.
* **The matrix beyond 90 digits — not a question of time.**  Elimination alone: 9.05 s /
  24.0 / 54.5 / 124.9 for factor bases 11000 / 15000 / 20000 / 26000, i.e.
  `7.0 · 10⁻¹² F³` seconds within 3 %: 4.5 min at 34000 (90 digits), 10.5 min at 45000.
  The sieve grows faster with the digits (708 → 2294 s from 80 to 84) than the matrix
  (55 → 125 s): its share was 6.6 % / 6.2 % / 7.7 % / 5.4 % at 72 / 76 / 80 / 84 digits.
  (The earlier remark that it grows faster than the sieving was wrong.)  The question is
  memory: `F` rows of `2F` bits are 0.17 GB at 84 digits, 0.29 GB at 90, 0.5 GB at 95 —
  and three times that as arrays of boxed `UInt64` (0.5 / 0.9 / 1.5 GB), not measured.
  Remedies in order of effort: drop the columns that occur once (and their rows) before
  eliminating; rows in `ByteArray`s.
* **Rho and `p ± 1` in machine words above 126 bits — little to gain.**  In `findDivisor`
  they cost 25–35 ms (rho, `2^14` terms) and 0.26–0.45 s each (`p − 1` from 51 digits,
  `p + 1` from 55) before a sieve of 1.5 s and more: at most a sixth at 52 digits, a few
  percent from 60.
* **A second large prime** — the remaining gain in the sieve itself (usually quoted as a
  factor of about two from 70–80 digits on).  Needs: cofactors up to `(lpMult · pmax)²`
  split by `Word.factorWord`; the relations with two large primes as edges of a graph on
  the primes, a cycle giving a full relation (union–find, then the cycles).

## 2026-11-28 — ECM in six machine words

`AzNat/Factor/EcmSixWord.lean` (namespace `AzNat.SixWord`; nothing proven): the method of
`ECM.lean` for an odd `n` of 253 to 380 bits (77 to 114 digits), as `EcmFourWord.lean` does
it for up to four words.  `W6` (a record of six `UInt64`), `ofAzNat`, `toAzNat`, `ge`,
`subWords`, `addWords`, `addMod`, `subMod`, `round`, `mulMont` (`R = 2^384`, the `R` of
`MontCtx` for five and six limbs), then `Pt`, `Curve`, `dbl`, `add`, `ladderGo`, `ladder`,
`stage2`, `curveWith`, `curve`.

* The arithmetic was written by a script from the pattern of the four-word file (word count
  as a parameter), the curve part is that of the four-word file with `W4` replaced; the
  result is an ordinary source file.  The script is not in the repository; an eight-word
  file (to 508 bits, 152 digits) can be made the same way.
* `ECM.ecmFast`, `stage2Ratio`, `ecmLevelsFast`, `ecmAt` moved here (the last of the three
  files): two words to 126 bits, four to 252, six to 380, `AzNat` above; `stage2Ratio` is
  25 in machine words (not re-measured for six words).
* Guards: `mulMont` against its definition on 500 moduli of 253 to 380 bits, `addMod` and
  `subMod` on 200; `SixWord.curve` equal to `ECM.curve` for 14 pairs `(n, σ)`; the choice
  by size at two, four and six words.

**Timed (quiet machine).**  Four curves at 333 bits, `B₂ = 25 B₁` (ms; `AzNat` / six words /
six words, first stages alone): `B₁ = 2000`: 136 / 15.6 / 10.8; 11000: 739 / 82 / 58;
50000: 3213 / 383 / 264 — 8.4 to 9 times faster.  A curve costs 3.9 ms, 20.5 ms, 96 ms at
the first three levels.

`curvesBeforeSieve` from 77 digits: the full third level and 60 (to 78 digits), 150 (to 82)
or 400 curves of the fourth.

**The whole of `factor`** on products of two primes of `d` digits each (`benchmark factor
40`, which took two hours: its first loop runs three numbers at every size up to the limit).
**NOT RELIABLE: the machine was not quiet throughout this run** (the user had been told 25
minutes and took it to be over).  The times below are not to be quoted.  Three of the
sizes were measured again on a quiet machine on 2026-11-29 (next section): for the two
numbers that occur in both runs the times here were 4 to 5 % too high.

| `d + d` | bits | time | the sieve alone (same size) |
|---|---|---|---|
| 31 + 31 | 204 | 17.7–20.9 s | |
| 32 + 32 | 210–211 | 26.3–29.5 s | 24.5 s |
| 33 + 33 | 217–218 | 45.1–45.6 s | |
| 34 + 34 | 224 | 61–85 s | 53.7 s |
| 35 + 35 | 230–231 | 92–101 s | |
| 36 + 36 | 237–238 | 184–224 s | 139 s |
| 37 + 37 | 243–244 | 267–294 s | |
| 38 + 38 | 250–251 | 431–444 s | 390 s |
| 39 + 39 | 257–258 | 555–693 s | |
| 40 + 40 | 263–264 | 804, 844, 1234 s (13.4, 14.1, 20.6 min) | 708 s |

(From these figures the curves before the sieve would add 10 to 60 % at 64 to 76 digits and
about two minutes at 80 digits; this, too, waits for the new measurement.  The three values
at 40 + 40 are three different numbers, not three runs of one.)  The timings of the curves
themselves, above, are from a separate short run made before this one.

Note on reading a benchmark in progress: its output goes through a 4096-byte buffer, so
the log lags behind the program by up to that much.

### Timed 2026-11-29 (quiet machine) — the whole of `factor` at 72, 76, 80 digits

`benchmark factor 2000` (a mode that runs exactly these three numbers, under a time limit;
23 min 11 s in all, 99 % of one core), on the same numbers as the sieve-alone timings:

| number | bits | `factor` | the sieve alone | before the sieve |
|---|---|---|---|---|
| `(3·10^35 + 199)(7·10^35 + 9)` | 237 | 156.0 s | 138.6 s | 17 s, 12 % |
| `(3·10^37 + 13)(7·10^37 + 13)` | 251 | 422.5 s (7.0 min) | 389.8 s | 33 s, 8 % |
| `(3·10^39 + 37)(7·10^39 + 3)` | 264 | 809.7 s (13.5 min) | 708.1 s | 102 s, 14 % |

(primality of the two factors: 17–32 ms.)  What runs before the sieve — rho, the curves of
`curvesBeforeSieve`, `p ± 1` — is what the costs of a curve predict: 450 curves of the third
level in four words at 72 digits; 60 more of the fourth at 76; at 80 digits, in six words,
450 of the third level (43 s at 96 ms) and 150 of the fourth.  It is a tenth of the sieve's
time here, against a third at 60 digits (9.8–11.1 s for 7.7 s of sieve) and a half at 40
(0.15–0.17 s for 0.1 s): there is room for more curves before the sieve at these sizes,
should small factors of large numbers matter more than the worst case.

The disturbed run of the day before gave 444 s and 844 s for the second and third number:
5.1 % and 4.3 % more.  Its other sizes (31 to 35, 37 and 39 digits per prime, and the other
numbers at 36 to 40) have not been measured again.

## 2026-11-29 — the sieve made three times faster

All of it in the unproven search; nothing proven changed.  A profile per polynomial
(`benchmark qs_sieve (5000 + d)`, 3000 polynomials, µs per polynomial; quiet machine):

| part | 40 digits | 60 digits | 80 digits |
|---|---|---|---|
| data of an `A` | 53 → 7 | 74 → 8 | 113 → 12 |
| positions of the next polynomial | 10 → 4 | 59 → 22 | 297 → 110 |
| clear and sieve | 80 → 35 | 388 → 186 | 1336 → 735 |
| scan | 66 → 2.4 | 216 → 6.5 | 668 → 19 |
| candidates and relations | 218 → 82 | 250 → 115 | 146 → 79 |
| in all | 427 → 130 | 986 → 337 | 2560 → 955 |

What was changed, in the order of the gain:

* **Scan.**  The array starts at `128 − threshold`, so a candidate is a byte with the high
  bit set; sixteen bytes are read unchecked with machine-word indices and combined before
  one test (`scanHighGo`): 1.3 ns → 0.04 ns per position.
* **Sieve loop.**  Machine-word index and bound, the bound proven once, unchecked read and
  write (`sieveAddGo`): 1002 → 735 µs at 80 digits; before that the word index alone,
  1336 → 1020.
* **Loops per prime** as recursions (`sievePoly.go`, `nextPositions.go`, `hitsGo`,
  `powModSmall.go`): a `for` loop with several variables allocates its state on every
  iteration.
* **Data of an `A`**: remainders of `A`, `B_l`, `b` modulo the primes in machine words
  (`modSmall`) instead of an `AzNat` division each.
* **Candidates**: the primes that can divide are found first (`hitsGo`), then one
  `divModUInt64` gives quotient and remainder; `Rel.check` gathers the primes in a word
  before multiplying; two partial relations are combined without a modular inverse (the
  large prime is kept in the new field `Rel.lp` and goes into `Y`).
* **Matrix**: rows as arrays of small naturals, 60 bits each (a `UInt64` in an array is a
  heap object), only the entries that can be set are added (`xorLow`: up to the pivot
  column for the row, up to the row's own index for the history) and the highest bit is
  looked for from where it last was (`bitHighestBelow`): 3771 → 664 ms at 68 digits,
  512 → 93 ms at 60.  Relations with a column that occurs nowhere else are removed first
  (`withoutSingletons`): only 7 % of them, kept because it is cheap.

Tried without gain: moving the positions and sieving in one pass over the primes (858 against
845 µs; removed) — the cost per prime is in the sieve's access pattern (20 000 primes that
hit once or twice each), not in loop overhead; subtraction instead of `%` in the positions
(slower).  Parameters checked again: the length of the interval over a fixed total length at
60 / 72 / 80 digits, a grid of factor base × `M` on whole runs at 64 digits (the table's
5500 / 100000 is the best of 16: 9.06 s; 4125: 9.3–9.9; 2750: 11.3–16.3; 8250: 11.3–12.1),
the bound of the primes left out (30 / 60 / 120 / 250) × the slack (3 / 5 / 7 / 9) at 44, 60
and 80 digits: all flat within a few percent around the values in use, which stay.

**The sieve alone** (`benchmark qs_sieve 1080`, 7 min 51 s in all; same numbers and same
counts of polynomials and relations as before):

| digits | before | now |
|---|---|---|
| 24 | 5.0 ms | 2.6 ms |
| 30 | 13.6 ms | 5.9 ms |
| 36 | 41 ms | 14.6 ms |
| 40 | 98 ms | 34 ms |
| 44 | 193 ms | 58 ms |
| 48 | 0.74 s | 0.23 s |
| 52 | 1.53 s | 0.49 s |
| 56 | 5.0 s | 1.53 s |
| 60 | 7.7 s | 2.54 s |
| 64 | 24.5 s | 7.9 s |
| 68 | 53.7 s | 18.1 s |
| 72 | 139 s | 46.6 s |
| 76 | 390 s | 137 s |
| 80 | 708 s | 254 s |

(84 digits has not been run again.)

**The steps before the sieve** (`benchmark factor 3000`, on products of two equal primes):
rho `2^18` terms in two words 9.8 ms, `2^14` on `AzNat` 20–34 ms; a curve of levels 0 / 1 /
2 / 3: two words (≤ 126 bits) 0.79 / 3.4–4.9 ms; four words 2.2 / 12 / 63 / 400 ms; six
words 3.7 / 21 / 101 / 590 ms; `p − 1` 250–350 ms, `p + 1` 300–430 ms.  With the sieve three
times faster the old schedule was too much, so: `rhoBefore` (`2^15` terms up to 30 digits,
`2^16` in two words, `2^11` on `AzNat`), `curvesBeforeSieve` reduced to about a third of the
sieve's time, `p − 1` above 58 digits and `p + 1` above 62 (were 50 and 54).

**The whole of `factor`** (`benchmark factor 30`, 64 s in all; `factor 2000`, 8 min 52 s):

| primes | before | now |
|---|---|---|
| 12 + 12 | — | 4.8–6.3 ms |
| 13 + 13 | ≈ 20 ms | 6.6–7.0 ms |
| 15 + 15 | 27–35 ms | 9.6–10.0 ms |
| 17 + 17 | — | 19–24 ms |
| 19 + 19 | 81–92 ms | 29–31 ms |
| 20 + 20 | 149–174 ms | 53–81 ms |
| 22 + 22 | 309–389 ms | 125–160 ms |
| 24 + 24 | 0.93–1.03 s | 0.34–0.43 s |
| 25 + 25 | 1.1–1.4 s | 0.42–0.52 s |
| 26 + 26 | 1.8–2.2 s | 0.61–0.69 s |
| 28 + 28 | 5.1–6.8 s | 1.6–2.0 s |
| 30 + 30 | 9.8–11.1 s | 3.7–3.9 s |
| 36 + 36 | 156 s | 59.5 s |
| 38 + 38 | 422.5 s | 159 s |
| 40 + 40 | 810 s | 313 s (5.2 min) |

`2^101 − 1`: 152 → 6 ms; 20 + 40 digits 221 ms.  Before the sieve at 72 / 76 / 80 digits:
13 / 22 / 59 s (28 / 16 / 23 % of the sieve).

Open after this: (1) the primality proofs of the factors are now 10–35 % of the whole at 20
to 24 digits per prime (5–45 ms for two primes of 66–80 bits, which go to APR-CL);
(2) the sieve's cost per prime (about 37 % of a polynomial at 80 digits: 20 000 primes that
hit once or twice); (3) a second large prime; (4) the matrix is 3 % of the whole at 68
digits and cubic, so it comes back above 85 digits.

## 2026-11-29 — Lucas certificates for 64 to 80 bits

`AzNat/Prime/IsPrimeLucas.lean`, `AzNat/Equiv/Prime/IsPrimeLucas.lean`, `AzNat/Prime/IsPrime.lean`.
Timed below.

* `lucasFactors m` (not verified): the prime factors of `m = n − 1` with multiplicity:
  the primes below 1000 by `divModUInt64` (`lucasStrip`), then `lucasSplit` on the
  cofactor: up to 63 bits `Word.factorWord`; above, a base-2 Miller–Rabin pass means
  "prime", else a divisor from `pollardRho` (2^13 steps) or `QS.qs`, checked, and both parts
  split in turn.
* `lucasWitnesses`: the first twenty primes; the certificate is the first `a` among them
  with `lucasCheck n a l` (no separate search for the witness).
* `lucasCertified` is now `lucasStep (lucasCertified fuel) n`, with the body in the
  non-recursive `lucasStep cert n`, which has a third branch for `64 ≤ size ≤ 80`: the
  factors, a witness, and the certification of every distinct factor.
  **Why the split:** with the body inside the recursion, generating the unfolding lemma of
  `lucasCertified` (for `rw [lucasCertified]`) took 90 minutes of elaboration.
* `isPrime`, 33–80 bits: `(size ≤ 63 ∧ Word.isProbablePrime ∧ lucasCertified 40) ∨
  (millerRabin ∧ ((63 < size ∧ lucasCertified 40) ∨ aprclOrEcpp))`; APR-CL only when no
  certificate is found (a factor of `n − 1` that the searches miss).
  `isPrime_eq_true_iff` unchanged in statement.
* New functions: `AzNat.lucasStrip`, `lucasSplit`, `lucasFactors`, `lucasWitnesses`,
  `lucasStep`.

### Timed 2026-11-29 (quiet machine, `benchmark factor 30`, 81 s in all)

Primality of the two factors, before → now: 20 + 20 digits (two primes of 65–67 bits)
1.1–3.4 ms; 21 + 21: 1.2–2.9 ms; 22 + 22: 1.4–2.3 ms; 23 + 23: 1.3–1.4 ms; 24 + 24
(77–80 bits): 3.0–4.0 ms.  These were 5–46 ms with APR-CL.  From 25 + 25 (81 bits and
more: elliptic curve certificates) unchanged, 11–44 ms.

The whole of `factor`: 20 + 20 digits 53–59 ms (was 53–81); 22 + 22: 92–110 ms (was
125–160); 24 + 24: 305–332 ms (was 340–430); 25 + 25: 0.44–0.54 s; 26 + 26: 0.63–0.72 s;
28 + 28: 1.7–2.1 s; 30 + 30: 3.9–4.1 s (all unchanged).

## 2026-11-29 — Lucas certificates up to 116 bits

* `lucasStep` accepts up to 128 bits; `isPrime` above 80 bits is now `millerRabin ∧
  ((size ≤ lucasBits ∧ lucasCertified 40) ∨ ECPP.provePrime ∨ aprclOrNaive)` with
  `lucasBits = 116`.  `isPrime_eq_true_iff` unchanged in statement.
* `lucasSplit` takes a cofactor to be prime when it passes the bases 2, 3, 5, 7
  (`lucasBases`), no longer base 2 alone: for the prime `221060721300960763374843611`
  (88 bits) the cofactor `2089 · 4177 · 9857737155463` of `n − 1` is a strong pseudoprime
  to the base 2, and no certificate was produced (found by the benchmark; now a guard).
* New: `AzNat.lucasBits`, `lucasBases`; `benchmark factor 4000` (Lucas against elliptic
  curves on five primes of each size, 11 s).

Timed (quiet machine).  `benchmark factor 4000`, mean ms per prime, Lucas / elliptic
curves, second run (with four bases):

| bits | Lucas | curves | | bits | Lucas | curves |
|---|---|---|---|---|---|---|
| 66 | 0.41 | 7.8 | | 104 | 2.2 | 10.9 |
| 72 | 0.63 | 9.7 | | 108 | 5.3 | 6.4 |
| 80 | 0.50 | 5.3 | | 112 | 3.5 | 15.0 |
| 84 | 1.0 | 5.6 | | 116 | 2.1 | 9.3 |
| 88 | 0.87 | 6.1 | | 120 | 11.6 | 14.6 |
| 92 | 1.5 | 7.9 | | 124 | 11.1 | 10.3 |
| 96 | 1.3 | 7.9 | | 128 | 11.7 | 13.2 |
| 100 | 1.8 | 12.2 | | | | |

Single primes vary a lot (at 120 bits Lucas 3.2–21 ms): the cost is that of splitting the
cofactor of `n − 1`, and from 120 bits on the sieve's time for it reaches the curves' time.

`benchmark factor 30` (63 s), primality of the two factors: 25 + 25 digits 1.5–1.9 ms (was
11–20); 26 + 26: 1.3–2.7 (was 19–27); 27 + 27: 2.1–6.1 (was 13); 28 + 28: 2.3–7.0 (was
27–44); 29 + 29: 3.4–6.3 (was 17–25); 30 + 30: 2.7–5.4 (was 17–28).  The whole of `factor`:
25 + 25: 0.41–0.52 s; 26 + 26: 0.59–0.69 s; 28 + 28: 1.6–2.0 s; 30 + 30: 3.7–3.9 s (a few
per cent less).  `10^40 + 1`: 10.6 → 8.2 ms.

## 2026-11-29 — the sieve with several `A` at a time (tasks)

`AzNat/Factor/QuadraticSieve.lean`.  Timed below; `parDigits = 36`, `parBatch = 12`.

* `Found` (relations, partial relations with their large prime, counters), `polyFound`
  (one polynomial's candidates into a `Found`), `absorb` (join a `Found` to the `State`:
  partials with the same large prime combine); `harvest = absorb ∘ polyFound`, so the
  one-at-a-time `collect` does what it did.
* `sieveA n S z D`: all `2^(s−1)` polynomials of one `A`, with its own array; a function
  of its arguments alone.
* `collectPar … batch`: takes `batch` new `A`, `Task.spawn`s `sieveA` for each, and absorbs
  the results in the order of the `A` — the outcome does not depend on scheduling (guard:
  two runs agree).  A round is always finished: up to `batch` values of `A` too many.
* `qsWith … (batch := 0)`; `qs` uses `parBatch` from `parDigits` digits on.
* First use of tasks in the library.  The number of threads is the runtime's (the number
  of cores unless `LEAN_NUM_THREADS` is set).
* `benchmark qs_sieve (8000 + d)`: batch 0 / 4 / 8 / 16 at 36, …, `d` digits.

### Timed 2026-11-29 (quiet machine; twelve cores, six of them fast)

`benchmark qs_sieve 8068` (35 s), ms, one `A` at a time / 8 / 12 / 16 at a time:

| digits | 1 | 8 | 12 | 16 |
|---|---|---|---|---|
| 24 | 2.4 | 5.1 | 8.3 | 11.2 |
| 30 | 5.5 | 4.2 | 6.2 | 7.8 |
| 36 | 14.9 | 9.6 | 7.5 | 9.4 |
| 40 | 34.8 | 13.3 | 18.0 | 12.4 |
| 44 | 59.8 | 27.1 | 24.4 | 27.6 |
| 48 | 243 | 85 | 73 | 72 |
| 52 | 492 | 153 | 122 | 161 |
| 56 | 1610 | 418 | 353 | 372 |
| 60 | 2623 | 641 | 548 | 652 |
| 64 | 8226 | 1767 | 1672 | 1767 |
| 68 | (18100) | 3787 | 3335 | 3783 |

Hence `parBatch = 12`, `parDigits = 36`.  The gain levels off near 5× (six fast cores; the
matrix step is not parallel).

The sieve as `qs` runs it (`qs_sieve 1080`, 88 s; before → now): 36 digits 14.6 → 7.9 ms;
40: 34 → 18 ms; 44: 58 → 23 ms; 48: 0.23 → 0.070 s; 52: 0.49 → 0.12 s; 56: 1.53 → 0.34 s;
60: 2.54 → 0.52 s; 64: 7.9 → 1.54 s; 68: 18.1 → 3.27 s; 72: 46.6 → 8.6 s; 76: 137 → 23.4 s;
80: 254 → 45.7 s.

The whole of `factor` (`factor 30`, 50 s; `factor 2000`, 3 min 8 s; before → now):
18 + 18 digits 21–25 → 17–21 ms; 19 + 19: 30–32 → 18–20 ms; 20 + 20: 53–63 → 34–38 ms;
22 + 22: 106–108 → 53–70 ms; 24 + 24: 290–320 → 150–230 ms; 25 + 25: 0.41–0.52 → 0.18–0.22 s;
26 + 26: 0.59–0.69 → 0.30–0.44 s; 28 + 28: 1.6–2.0 → 0.81–0.89 s; 30 + 30: 3.7–3.9 →
1.9–2.0 s; 36 + 36: 59.5 → 20.8 s; 38 + 38: 159 → 46.8 s; 40 + 40: 313 → 118 s.

**What is left before the sieve now dominates**: at 40 + 40 digits the sieve is 46 s of
118 s, so rho, `p ± 1` and the curves are about 72 s (they were 59 s of 313 s);
at 30 + 30, 0.5 s of 1.9 s is the sieve.  `curvesBeforeSieve` was sized against the
one-thread sieve: next, either run the curves in tasks as well or cut the schedule to the
new sieve times.

## 2026-11-29 — the steps before the sieve in tasks

`AzNat/Factor/ECM.lean`, `AzNat/Factor/EcmSixWord.lean`, `AzNat/Factor.lean`.  Timed below.

* `ECM.findSomePar batch count f`: `(List.range count).findSome? f` with `f` evaluated at
  `batch` indices at a time in tasks; the first `some` in index order, so the value is the
  sequential one (guard).  `ECM.parCurves = 12` (untimed, as `QS.parBatch`).
* `ecm` and `ecmFast` run their curves through it; so `curvesBeforeSieve` and the levels
  after the sieve are in tasks.  The schedule itself is unchanged: sieve and curves are
  both shortened about alike, so the proportion should hold (to be checked).
* `findDivisor`: `p − 1` and `p + 1` are spawned as tasks before the curves and read after
  them, both from 63 digits (were 59 and 63, in sequence).  Estimate behind 63: one thread,
  the curves take 0.9 s at 60 digits and 2.4 s at 66, so in twelve tasks about 0.2 and
  0.5 s, against 0.25–0.43 s for `p ± 1` — below 63 digits `p − 1` would be what one
  waits for.
* To check when timing: that `p ± 1` really run during the curves (the compiler must not
  move the spawn to the point of use), and the whole of `factor` at 30 + 30 to 40 + 40.

### Timed 2026-11-29 (quiet machine, twelve cores; `factor 30` and `factor 2000`)

The whole of `factor`, sieve in tasks → curves and `p ± 1` in tasks as well:

| primes | before | now |
|---|---|---|
| 18 + 18 | 17–21 ms | 12–17 ms |
| 20 + 20 | 34–38 ms | 24–30 ms |
| 22 + 22 | 53–70 ms | 32–38 ms |
| 24 + 24 | 150–231 ms | 84–93 ms |
| 25 + 25 | 0.18–0.22 s | 0.11–0.16 s |
| 26 + 26 | 0.30–0.44 s | 0.16–0.18 s |
| 28 + 28 | 0.81–0.89 s | 0.40–0.48 s |
| 30 + 30 | 1.9–2.0 s | 0.71–0.77 s |
| 36 + 36 | 20.8 s | 10.5 s |
| 38 + 38 | 46.8 s | 27.0 s |
| 40 + 40 | 118 s | 53.4 s |

20 + 40 digits: 247 → 60 ms; `p − 1` smooth 16 digits × 51: 89 → 48 ms; `p + 1` smooth:
75 → 31 ms.  At 40 + 40 the sieve is 45.7 s of the 53.4 s: what comes before it is down
from about 72 s to about 8 s.  Whether `p ± 1` run during the curves was not measured
apart; the totals at 36 + 36 (sieve 8.6 s + about 1.9 s) leave no room for them in
sequence after 14 s of curves on one thread, which is consistent with it.

Unexplained: the lines for 16 + 16 and 17 + 17 digits vary between 12–16 ms and 28–31 ms
from one group of the same run to the other (in the run before, it was the other group
that was slow).  Same code path; probably where the threads are scheduled.
(Looked into on 2026-11-30, see the end of this file: other load on the machine.)

## 2026-11-29 — two large primes

`AzNat/Factor/QuadraticSieve.lean`.  **Timed (below): no gain up to 76 digits; off by default**
(`Params.lp2Bits = 0`).

* `Params.lp2Bits`: a cofactor up to `lpBound · 2^lp2Bits` (at most `lpBound²`) is accepted
  when it is a product of two primes below `lpBound`; the threshold goes down by as much.
* `splitCofactor pmax lpBound lp2Bound c`: `(1, 1)`, `(1, L)`, `(L₁, L₂)` or `none`; a
  cofactor above `pmax²` that is not a probable prime is split by `Word.rhoBrent`.  Runs in
  the sieving task.
* The partial relations are edges of a graph on the large primes and `1`
  (`State.parent`, a forest; replaces `partials`).  `absorb`: an edge between two trees
  joins them (the tree without `1` is re-rooted at its end of the edge); an edge within a
  tree closes a cycle, and `cycleRel` multiplies the relations around it (shared end of the
  two paths to the root left out), half of the large primes going to `Rel.lp`; the result
  is checked (`Rel.check`) before it is kept.  One large prime is the special case of an
  edge from `1`, and gives what the hash map gave.
* Functional check (interpreter, 37 digits, one `A` at a time): polynomials 272 → 175
  (`lp2Bits = 8`: the lower threshold alone, almost no pairs yet) → 118 (`lp2Bits = 14`:
  800 edges between primes), candidates 1581 → 5970 → 13833.  Whether the time follows
  is the question for the timing: `benchmark qs_sieve (9000 + d)`.
* New: `QS.splitCofactor`, `pathToRoot`, `cycleRel`; `Found.part` carries two primes.

### Timings (2026-11-29, quiet machine, `benchmark qs_sieve (9000 + d)`, twelve `A` at a time)

Relation collection only, one number per size; seconds, with the polynomials sieved and the
candidates tried in thousands.

| `lp2Bits` | 48 digits | 60 digits | 68 digits | 76 digits |
|---|---|---|---|---|
| 0 | 0.072 (1.5 / 17) | 0.55 (7.7 / 50) | 3.89 (36.9 / 106) | 23.1 (190 / 197) |
| 6 | 0.080 (1.2 / 39) | 0.79 (7.7 / 139) | 3.74 (33.8 / 260) | 23.2 (166 / 460) |
| 9 | 0.126 (1.2 / 69) | 0.93 (7.7 / 228) | 4.29 (33.8 / 423) | 24.5 (166 / 742) |
| 12 | 0.202 (1.2 / 120) | 1.31 (6.1 / 301) | 5.28 (30.7 / 626) | 26.0 (154 / 1112) |
| 15 | 0.243 (0.8 / 138) | 1.45 (4.6 / 372) | 6.00 (24.6 / 817) | 26.4 (123 / 1446) |
| 18 | 0.520 (0.8 / 239) | 2.55 (4.6 / 609) | 7.74 (21.5 / 1162) | 31.9 (104 / 1994) |
| 21 | 0.792 (0.8 / 400) | 3.61 (4.6 / 986) | 9.99 (18.4 / 1608) | 39.4 (92 / 2837) |

* The polynomials go down by up to a half, but the candidates go up five to fifteen times,
  and a candidate costs far more than its share of a polynomial: no setting is clearly
  faster at any size (−4 % at 68 digits and +1 % at 76 for `lp2Bits = 6` are within the
  quantization of a round, twelve `A` at a time).
* The loss shrinks with the size (`lp2Bits = 15`: 3.3× at 48 digits, 2.6× at 60, 1.5× at 68,
  1.14× at 76), so a gain is likely somewhere above 84 digits, beyond what is run.
* `lp2Bits` stays `0` in `paramsFor`.  What would change this: a cheaper candidate (the
  cost is `tryCandidate`, mostly the division of the multi-word value by the primes that
  hit), or sizes above 90 digits.

### Profile of a candidate (2026-11-29, quiet machine, `benchmark qs_sieve (10000 + d)`)

`Benchmark/QuadraticSieve.lean`, `profileCandidates`: one thread, the parts of `polyFound`
timed apart over the candidates of 5000 (60 digits) and 20000 (76 digits) polynomials.

| µs per candidate | 60 d, `lp2Bits` 0 | 60 d, 15 | 76 d, 0 | 76 d, 15 |
|---|---|---|---|---|
| `polyValue` | 0.35 | 0.31 | 0.46 | 0.38 |
| `hitsGo` | 13.05 | 13.19 | 49.99 | 50.25 |
| divisions | 2.46 | 2.34 | 2.26 | 3.18 |
| `splitCofactor` | 0.15 | 3.37 | 0.26 | 2.62 |
| `polyH` | 0.16 | 0.03 | 0.24 | 0.05 |
| `Rel.check` | 0.90 | 0.19 | 1.63 | 0.29 |
| candidates per polynomial | 6.6 | 81 | 1.04 | 11.8 |
| µs per polynomial: sieve / candidates | 185 / 112 | 189 / 1574 | 530 / 57 | 548 / 669 |

* `hitsGo` is 75 to 90 % of a candidate: one `i % p` for every prime of the factor base,
  3.3 ns a prime, to find the 16 to 20 that divide.  The divisions of the multi-word value,
  the rho method and the check are small beside it.
* With one large prime the candidates are 37 % of a polynomial at 60 digits and 9 % at 76.
* Not yet acted on.  A test of `p | i − root` without a division (multiplication by a
  stored inverse), or a record of the large primes that hit kept while sieving, would
  remove most of it; with `hitsGo` at a fifth, two large primes at 76 digits and
  `lp2Bits = 15` would come to about 0.8 of the present time (an estimate from the table).

### Finding the primes that hit a candidate (2026-11-29, quiet machine)

Two ways were tried against the one division a prime of `hitsGo`.

* **A test without a division** (`c = ⌈2^64 / p⌉`, `p | x` exactly when `c x mod 2^64 < c`,
  two multiplications of machine words a prime): **no gain** — 42.9 against 42.9 µs a
  polynomial at 48 digits, 87.2 against 86.2 at 60, 50.8 against 51.4 at 76.  The division
  is not what the 3.3 ns a prime are spent on (the reads of the arrays and the loop are).
  Taken out again.
* **Sieving again** (kept: `resieve`, `resieveGo`, `candHits`, `countBelow`,
  `Params.reQ = 4`).  After the scan, the larger primes are walked over the sieved array
  once more and the positions that are candidates are recorded with the prime; only the
  smaller primes are tested for every candidate.  A prime `p` is sieved again when
  `4 p c ≥ reQ · (2 M + 1)` for the `c` candidates of the polynomial (its about
  `2 (2 M + 1) / p` steps against `c` tests), so with one candidate nothing changes.  The
  primes come out in the same order as from `hitsGo`: the relations are the same
  (`tryWith` takes them; `tryCandidate` is `tryWith` with `hitsGo`).

Finding the hits, µs a polynomial, one thread (`benchmark qs_sieve (10000 + d)`):

| | all by division | `reQ` 1 | 2 | 3 | 4 | 6 | 8 |
|---|---|---|---|---|---|---|---|
| 48 digits, `lp2Bits` 0 | 42.9 | 36.9 | 31.1 | 30.8 | 31.5 | 34.7 | 38.0 |
| 48 digits, 15 | 717 | 337 | 322 | 317 | 313 | 314 | 321 |
| 60 digits, 0 | 86.6 | 67.1 | 60.8 | 58.8 | 58.8 | 61.8 | 66.4 |
| 60 digits, 15 | 1071 | 260 | 246 | 173 | 160 | 163 | 172 |
| 76 digits, 0 | 52.1 | 101.6 | 77.9 | 61.6 | 54.3 | 51.2 | 50.2 |
| 76 digits, 15 | 593 | 265 | 250 | 246 | 249 | 257 | 269 |

The relations as `qs` collects them, seconds, before → after (`benchmark qs_sieve
(9000 + d)`; the runs before are those of the table above, 80 digits has no run before):

| `lp2Bits` | 48 digits | 60 digits | 68 digits | 76 digits | 80 digits |
|---|---|---|---|---|---|
| 0 | 0.072 → 0.069 | 0.55 → 0.53 | 3.89 → 3.21 | 23.1 → 23.3 | 45.2 |
| 6 | 0.080 → 0.067 | 0.79 → 0.60 | 3.74 → 3.46 | 23.2 → 23.1 | 43.9 |
| 9 | 0.126 → 0.110 | 0.93 → 0.63 | 4.29 → 3.67 | 24.5 → 24.3 | 44.5 |
| 12 | 0.202 → 0.187 | 1.31 → 0.70 | 5.28 → 3.92 | 26.0 → 23.6 | 47.9 |
| 15 | 0.243 → 0.237 | 1.45 → 0.87 | 6.00 → 3.91 | 26.4 → 22.4 | 45.0 |
| 18 | 0.520 → 0.419 | 2.55 → 1.48 | 7.74 → 4.59 | 31.9 → 22.8 | 45.8 |
| 21 | 0.792 → 0.758 | 3.61 → 2.34 | 9.99 → 5.36 | 39.4 → 24.4 | 48.8 |

* One large prime (the default): 3 to 4 % faster at 48 and 60 digits, nothing at 76.  The
  3.89 → 3.21 s at 68 digits is more than the profile allows for (the earlier run of the
  same sieve gave 3.27 s): the 3.89 was a slow run.
* Two large primes: the loss is much smaller (60 digits, `lp2Bits = 15`: 2.6× → 1.6×), and
  from 76 digits on every setting is within a few percent of one large prime (−4 % at best,
  one run each).  **Still no gain to speak of; `lp2Bits` stays `0`.**
* What a candidate costs now besides the hits: the divisions of the value (2.3 to 3.2 µs)
  and, with two large primes, the rho method (2.6 to 3.4 µs on average).

## 2026-11-30 — the matrix step and the parameters, measured again

Quiet machine, twelve `A` at a time (the benchmark modes `4000 + d` and `3000 + d` now
collect as `qs` does).  Nothing in the library was changed by these runs.

**The matrix** (`benchmark qs_sieve (4000 + d)`), seconds:

| digits | relations | matrix and square roots | share of the run |
|---|---|---|---|
| 64 | 1.35 | 0.22 | 14 % |
| 72 | 7.62 | 1.28 | 14 % |
| 76 | 20.2 | 3.76 | 16 % |
| 80 | 38.3 | 7.64 | 17 % |

(The 55 s at 80 digits of 2026-11-28 were before the singletons were removed and the matrix
cut to the columns in use.)  A sixth of the run, growing slowly: not the next thing to speed
up at these sizes.

**The factor base and the interval** (`benchmark qs_sieve (3000 + d)`: half, three quarters,
one and one and a half times the factor base of `paramsFor`, half to four times its `M`;
whole run, seconds; the entry of `paramsFor` in bold):

| 52 digits | M 30000 | 60000 | 120000 | 240000 |
|---|---|---|---|---|
| 1000 | 0.125 | 0.143 | 0.137 | 0.192 |
| 1500 | 0.129 | 0.119 | 0.143 | 0.161 |
| 2000 | 0.134 | **0.125** | 0.126 | 0.225 |
| 3000 | 0.191 | 0.144 | 0.220 | 0.178 |

| 60 digits | M 40000 | 80000 | 160000 | 320000 |
|---|---|---|---|---|
| 2000 | 0.586 | 0.635 | 0.896 | 0.915 |
| 3000 | 0.769 | 0.582 | 0.602 | 0.777 |
| 4000 | 0.757 | **0.534** | 0.504 | 0.587 |
| 6000 | 0.687 | 0.685 | 0.556 | 0.899 |

| 68 digits | M 65000 | 130000 | 260000 | 520000 |
|---|---|---|---|---|
| 4000 | 4.30 | 4.40 | 5.22 | 7.88 |
| 6000 | 3.55 | 3.80 | 4.00 | 5.49 |
| 8000 | 3.70 | **3.38** | 3.76 | 4.63 |
| 12000 | 4.66 | 4.18 | 4.61 | 4.61 |

| 76 digits | M 100000 | 200000 | 400000 | 800000 |
|---|---|---|---|---|
| 7500 | 34.8 | 34.9 | 42.5 | 57.6 |
| 11250 | 27.8 | 28.0 | 29.9 | 38.9 |
| 15000 | 25.5 | **22.8** | 25.2 | 28.4 |
| 22500 | 30.3 | 26.5 | 25.8 | 30.2 |

The parameters of `paramsFor` are the best of the grid at 68 and 76 digits and within 6 % of
it at 52 and 60 (one run each, and a run ends on a whole round of twelve `A`): left as they
are.

## 2026-11-30 — the spread of the 16 + 16 and 17 + 17 digit lines

The lines of `benchmark factor` for these sizes had been seen at 12–16 ms in one group and
at 28–31 ms in the other.  Nothing in `factor` is behind it:

* **Repeated in one process** (`benchmark factor 5000`, thirty runs of the whole and of
  each step): steady.  16 + 16: `factor` 11.6–13.6 ms; rho 2.2–2.5; the six curves in tasks
  1.8–2.4 (one after the other 4.6–5.1); the sieve 7.1–7.8.  17 + 17: 14.3–15.5 ms.
* **The number matters**, through the sieve: the three products of 17 + 17 digits of the
  benchmark take 15.3–16.7, 16.3–21.2 and 20.6 ms and more (sieve 10.3, 11.4 and 15.7 ms).
* **The lines of the benchmark itself, 18 runs in a row** (default threads, one thread, six
  threads): each line within ±10 % every time (16 + 16: 13.3–14.4 and 12.3–14.8 ms;
  17 + 17: 17.6–20.1 and 21.9–23.4 ms; the later group 13.9–15.4 and 16.5–17.5 ms).  With
  one worker thread 10 % slower, with six the same as with twelve.
* **With other processes keeping the cores busy** the slow values come back: with six busy
  loops up to 17.6 and 24.1 ms, with twelve 15–21 ms for 16 + 16 and 24–31 ms for 17 + 17.
  The first two runs after a build also showed 26 and 37 ms, and the third did not.

So the 28–31 ms were measured while something else had the fast cores (the runs then came
right after a build); the "group" was whichever lines ran at that moment.  No change to
the code.

## 2026-11-30 — Euler's totient function

`AzNat/Factor/Totient.lean`: `totient n`, the product of `p^(e−1) (p − 1)` over `factor n`, and `0`
for `n = 0`.  `AzNat/Equiv/Factor/Totient.lean`: **`toNat_totient`**,
`(totient n).toNat = Nat.totient n.toNat`, from `factor_sorted`, `factor_expand`,
`factor_exponent` and Mathlib's `Nat.totient_eq_prod_factorization`.  The cost is that of
`factor`; not timed apart.

## 2026-11-30 — the inverse of the totient function

`AzNat/Factor/InverseTotient.lean`, after Contini, Croot and Shparlinski, *Complexity of inverting
the Euler function* (2004), Theorem 1 (`~/azurite-sources`).  A solution of `φ(m) = n` is
`m = ∏ ℓⱼ^(γⱼ+1)` with `n = ∏ ℓⱼ^γⱼ (ℓⱼ − 1)`, so every `ℓⱼ − 1` divides `n`.

* `divisorsOfFactors` (since 2026-12-10 in `AzNat/Factor/Divisors.lean`, with
  `mem_divisorsOfFactors`): the divisors of `n` from `factor n`.  `sortDedup` (sorting, then the
  runs of `groupRuns`).  `totientPrimes n`: the primes among the `d + 1`, largest first.
* `invTotientGo`, `invTotientPowers`: every prime of the list is left out or used (`ℓ − 1`
  and any power of `ℓ` taken out of what is left of `n`); `1` left is a solution.
* `inverseTotient n`: the solutions in increasing order; `[0]` for `n = 0`.

The paper scans the divisors of what is left at every step.  Here the list of primes is
filtered instead: after a prime is used, the `q` with `q − 1` not a divisor of the rest are
dropped, and the largest primes come first.  Counted for `n = 12!` (792 divisors, 248
primes, 52844 solutions): 140 million divisibility tests without the filter, 10 million with
it and the primes increasing, 1.2 million with the primes decreasing (22 a solution).

**Proven** (`AzNat/Equiv/Factor/InverseTotient.lean`): `mem_inverseTotient`
(`m ∈ inverseTotient n ↔ totient m = n`), `mem_inverseTotient_iff` (the same with
`Nat.totient`), `inverseTotient_sorted` (strictly increasing).  Theory on natural numbers
(`InverseTotient.Sol`, `sol_cons`, `sol_filter`), a model of the search on natural numbers
(`goN_spec`), and the `AzNat` search as its image (`toNat_invTotientGo`); the divisors by
`mem_divisorsOfFactors`.

Not timed (the machine was busy).  In the interpreter the guards, `12!` included, take
13 s together.
