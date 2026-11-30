# Integer factorization: current state

A short reference.  The history (decisions, measurements, what did not work) is in
[`factor_plan.md`](factor_plan.md).

## What exists

| Function | Meaning | Theorem |
|---|---|---|
| `AzNat.factor n` | the primes of `n` with exponents, increasing | `factor_expand`, `factor_exponent`, `factor_sorted`, `factor_prod` |
| `AzNat.isPrime n` | primality | `isPrime_eq_true_iff` |
| `AzNat.totient n` | Euler's `φ(n)` | `toNat_totient` |
| `AzNat.inverseTotient n` | all `m` with `φ(m) = n`, increasing | `mem_inverseTotient`, `inverseTotient_sorted` |

## How it is proven

Divisors are found by searches that are not verified, and used only after a check:
`checkFactors` (the product, and `isPrime` of every factor) and the divisibility test in
`splitFactors`.  `isPrime` is Miller–Rabin rejection followed by a certificate checked by
proven code (Lucas `n − 1` up to 116 bits, elliptic curves above), with APR-CL below 80
bits and as the fallback.

## Where the code is

| Directory | Contents |
|---|---|
| `AzNat/Factor.lean`, `AzNat/Equiv/Factor.lean` | `factor`, `findDivisor`, the proofs |
| `AzNat/Factor/` | `FactorWord` (machine words), `PollardRho`, `RhoTwoWord`, `PPlusMinusOne`, `ECM` and `EcmTwoWord`/`EcmFourWord`/`EcmSixWord`, `QuadraticSieve` (+ `QuadraticSieve/`: `Sieve`, `Polynomial`, `Relation`, `Matrix`), `Totient`, `InverseTotient`, `Divisors`, `LenstraDivisors` |
| `AzNat/Prime/` | `IsPrime`, `IsPrimeWord`, `IsPrimeLucas`, `IsPrimeAprcl`, `MillerRabin`, `Pratt`, `NMinusOneTest`, `LucasLehmerTest`, `Primality` |
| `Primality/APRCL/`, `Primality/ECPP/` | the APR-CL test; elliptic curve certificates |
| `Benchmark/Factor.lean`, `Benchmark/QuadraticSieve.lean` | `benchmark factor …`, `benchmark qs_sieve …` |

## The order of the methods (`findDivisor`)

Trial division to 4096; machine-word factorization below `2^63`; Pollard rho briefly; a few
elliptic curves (twelve at a time in tasks); `p ± 1` above 62 digits (in tasks beside the
curves); the quadratic sieve up to 90 digits (twelve `A` at a time from 36 digits); then
all the levels of the elliptic curve method.

## Timings (2026-11-29/30, twelve cores, six of them fast)

| Input | Time |
|---|---|
| 64-bit number | well under 1 ms |
| two 16-digit primes | 12–14 ms |
| two 20-digit primes | 24–30 ms |
| two 25-digit primes | 0.11–0.16 s |
| two 30-digit primes | 0.7–0.8 s |
| two 36-digit primes | 10.5 s |
| two 40-digit primes | 53 s |

The sieve alone: 0.07 s at 48 digits, 0.53 s at 60, 3.2 s at 68, 23 s at 76, 45 s at 80; the
matrix step is about a sixth of it.  `totient` and `inverseTotient` are not timed.

## Tried and left out

Two large primes in the sieve (implemented, `Params.lp2Bits`, off: a tie from 76 digits, a
loss below); a divisibility test by multiplication for the candidates (no gain).
