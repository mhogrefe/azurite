# Module map details: Algorithms implemented

The full entries behind the one-line rows of [`module_map.md`](../module_map.md).

<a id="algorithms-635"></a>
### Unbalanced Toom-Cook multiplication (multi-limb Nat): Toom-(3,2), Toom-(4,2), and the chunk loop for extreme ratios

**Algorithm.** Unbalanced Toom-Cook multiplication (multi-limb Nat): Toom-(3,2), Toom-(4,2), and the chunk loop for extreme ratios

**Source.** Bodrato–Zanoni unbalanced splitting: common block size, points `0, ±1, ∞` and `0, ±1, 2, ∞`; products handed to the balanced ladder

**Module.** `AzNat/Mul/ToomUnbalanced`, dispatcher in `AzNat/Mul` (`MulThresholds`; ratio bands 5/4, 15/8, 21/8 from the milestone 5 sweeps)

**Complexity.** 4 resp. 5 balanced products of ⌈lenA/r⌉ limbs


<a id="algorithms-636"></a>
### Schönhage–Strassen multiplication & squaring (multi-limb Nat)

**Algorithm.** Schönhage–Strassen multiplication & squaring (multi-limb Nat)

**Source.** Brent–Zimmermann MCA §2.3.3, Algorithm 2.4 (FFT over `ℤ/(2^N+1)` with Algorithms 2.2/2.3, pointwise products by the Toom ladder)

**Module.** `AzNat/Mul/SchonhageStrassen`, `AzFermat/`, dispatcher in `AzNat/Mul` and `AzNat/Square` from `MulThresholds.fft = 6144` / `squareDispatchFFTCutoff = 4096` limbs (measured)

**Complexity.** O(n log n log log n)


<a id="algorithms-637"></a>
### Toom–Cook evaluation framework (signed `k`-limb blocks as `AzInt`, Horner evaluation at `±1`, `±2`, `±1/2`, signed pointwise products, exact division by an odd limb, coefficient assembly)

**Algorithm.** Toom–Cook evaluation framework (signed `k`-limb blocks as `AzInt`, Horner evaluation at `±1`, `±2`, `±1/2`, signed pointwise products, exact division by an odd limb, coefficient assembly)

**Source.** Bodrato–Zanoni point sets; Jebelean / MCA Alg. 1.10 for the exact division

**Module.** `AzNat/Mul/ToomEval`, `AzNat/ExactDivOdd`

**Complexity.** O(n) per evaluation or interpolation pass


<a id="algorithms-638"></a>
### Newton–Barrett division: approximate reciprocal by Newton's iteration (wrap-around trick), Barrett quotient steps block by block with cached FFT transforms, or with Mulders' short products below the FFT range

**Algorithm.** Newton–Barrett division: approximate reciprocal by Newton's iteration (wrap-around trick), Barrett quotient steps block by block with cached FFT transforms, or with Mulders' short products below the FFT range

**Source.** MCA Alg. 3.5 + Lemma 3.8, §3.4.1 (reciprocal), Alg. 2.5 + Thm. 2.4, §2.4.1 (Barrett), Alg. 3.4 + Thm. 3.5 (short products)

**Module.** `AzNat/Div/Newton`, `AzNat/Mul/SSCached`, `AzNat/Mul/ShortProduct` (dispatch in `AzNat/Div`, proofs `AzNat/Equiv/Div/Newton`, `AzNat/Equiv/Mul/SSCached`, `AzNat/Equiv/Mul/ShortProduct`)

**Complexity.** O(M(n))


<a id="algorithms-639"></a>
### Perfect-power detection and decomposition (`isPerfectPower`, `expressAsPower`: `x ^ k = n` with `x` not a perfect power; PROVEN `isPerfectPower_eq_true_iff`, `expressAsPower_eq_some`, `expressAsPower_eq_none_iff`)

**Algorithm.** Perfect-power detection and decomposition (`isPerfectPower`, `expressAsPower`: `x ^ k = n` with `x` not a perfect power; PROVEN `isPerfectPower_eq_true_iff`, `expressAsPower_eq_some`, `expressAsPower_eq_none_iff`)

**Source.** Bernstein, *Detecting perfect powers in essentially linear time* (1998), §21–§22 (2-adic variant)

**Module.** `AzNat/PerfectPower`, `AzInt/PerfectPower`, `Theory/PerfectPower`

**Integers** (2026-12-05). `AzInt.expressAsPower`/`AzInt.isPerfectPower` reuse the natural decomposition `|z| = b ^ K`: a negative `z` needs an odd exponent, and since every exponent of `b ^ K` divides `K` (`dvd_of_pow_eq_pow`, `AzNat.expressAsPower_exponent_dvd`), the largest odd one is the odd part `o` of `K`; `none` when `K` is a power of 2. PROVEN `AzInt.expressAsPower_eq_some` (incl. maximality), `expressAsPower_eq_none_iff`, `isPerfectPower_eq_true_iff`.

**Complexity.** `n = 2^e m`: exponents are the primes dividing `e`, or below the bit length for odd `n`; per odd prime `p` a root modulo `2^⌈f/p⌉` by Newton and one power modulo `2^(2⌈f/p⌉)`; squares by `isSquare`; UNTIMED


<a id="algorithms-640"></a>
### Integer factorization `factor n : List (AzNat × Nat)` (primes with exponents, increasing; PROVEN `factor_expand`, `factor_exponent`, `factor_sorted`, `factor_prod`)

**Algorithm.** Integer factorization `factor n : List (AzNat × Nat)` (primes with exponents, increasing; PROVEN `factor_expand`, `factor_exponent`, `factor_sorted`, `factor_prod`)

**Source.**

- 2026-11-26: trial division to 4096, `isPrime`, `expressAsPower`, a pluggable unverified `findDivisor` = Pollard's rho method with Brent's cycle finding (`AzNat/Factor/PollardRho`: `rhoBrent`, `pollardRho`, in Montgomery form; for 64–126 bits in two machine words, `AzNat/Factor/RhoTwoWord`), interleaved with the `p − 1` and `p + 1` methods (`AzNat/Factor/PPlusMinusOne`: `PM1.pMinusOne`, `pPlusOne`, shared second stage `stage2` on Lucas sequences) and then the elliptic curve method (`AzNat/Factor/ECM`: Montgomery curves, Suyama's parametrization, two stages, `ECM.ecm`, `ecmLevels`; in two machine words for 64–126 bits (`AzNat/Factor/EcmTwoWord`) in four for 127–252 bits (`AzNat/Factor/EcmFourWord`, a record of four words and an unrolled Montgomery product) and in six for 253–380 bits (`AzNat/Factor/EcmSixWord`, 8–9 times faster than on `AzNat`), chosen by `ECM.ecmFast`, `ecmLevelsFast`; and for numbers of up to 80 digits whose factors are all large the quadratic sieve (`AzNat/Factor/QuadraticSieve`, `QS.qs`: many polynomials per `A` with Gray-code updates of the roots, twelve `A` at a time in tasks from 36 digits, one large prime (two are implemented, `Params.lp2Bits`, and off: no gain up to 80 digits), the larger primes of a candidate found by sieving again (`resieve`), bit-packed elimination from the highest column; TIMED 2026-11-29 on twelve cores: the sieve alone 0.07 s at 48 digits, 0.53 s at 60, 3.2 s at 68, 23 s at 76, 46 s at 80, of which the matrix is about a sixth; `factor` on two 25-digit primes 0.11–0.16 s, two 30-digit primes 0.7–0.8 s, two 40-digit primes 53 s; used up to 90 digits)), complete trial division as proven fallback; numbers and cofactors below `2^63` go first to the unverified machine-word factorization `Word.factorWord` (`AzNat/Factor/FactorWord`: `UInt64` Montgomery arithmetic, Miller–Rabin, rho), accepted after `checkFactors` (product and `isPrime` of every factor; `checkFactors_spec`, `hinted_spec`); plan `docs/factor_plan.md`

**Module.** `AzNat/Factor`, `AzNat/Factor/PollardRho`, `AzNat/Factor/FactorWord`

**Complexity.** about `3 √p` modular multiplications for the second largest prime factor `p`; UNTIMED


<a id="algorithms-641"></a>
### Inverse of the totient function `AzNat.inverseTotient n : List AzNat`, all `m` with `φ(m) = n` in increasing order (PROVEN `mem_inverseTotient`: `m ∈ inverseTotient n ↔ totient m = n`; `inverseTotient_sorted`)

**Algorithm.** Inverse of the totient function `AzNat.inverseTotient n : List AzNat`, all `m` with `φ(m) = n` in increasing order (PROVEN `mem_inverseTotient`: `m ∈ inverseTotient n ↔ totient m = n`; `inverseTotient_sorted`)

**Source.** Contini–Croot–Shparlinski, *Complexity of inverting the Euler function* (2004), Theorem 1: the primes `ℓ` with `ℓ − 1 ∣ n` from the divisors of `n`, then a search over them (largest first; after a prime is used the primes `q` with `q − 1 ∤` the rest are dropped)

**Module.** `AzNat/Factor/InverseTotient`

**Complexity.** factoring `n`, a primality test per divisor, and the search; UNTIMED


<a id="algorithms-642"></a>
### Extended half-binary GCD (`AzInt.egcdHalfBinary`: the plain driver's rounds with the Bézout row pulled back through each round's matrix on return, then the accumulated `2^e` stripped by one inverse modulo `2^e`; `AzInt.egcd` …

**Algorithm.** Extended half-binary GCD (`AzInt.egcdHalfBinary`: the plain driver's rounds with the Bézout row pulled back through each round's matrix on return, then the accumulated `2^e` stripped by one inverse modulo `2^e`; `AzInt.egcd` dispatches at `egcdHalfBinaryThreshold` bits)

**Source.** MCA Algs. 1.21, 1.22 + first principles

**Module.** `AzInt/ExtendedGcd/HalfBinary`

**Complexity.** O(M(n) log n)


<a id="algorithms-643"></a>
### Equal-degree splitting (`equalDegreeSplitting`, odd `q`; output proven a proper monic factor; hybrid PRNG-then-exhaustive candidate stream `hybridPolyCandidate`, provably surjective)

**Algorithm.** Equal-degree splitting (`equalDegreeSplitting`, odd `q`; output proven a proper monic factor; hybrid PRNG-then-exhaustive candidate stream `hybridPolyCandidate`, provably surjective)

**Source.** GG Alg. 14.8 (Cantor–Zassenhaus)

**Module.** `AzPolynomial/EqualDegreeSplitting`

**Complexity.** per attempt: 1 gcd + `powModByMonic` at exponent `(q^d−1)/2` + 1 gcd; ≈ 2 attempts expected


<a id="algorithms-644"></a>
### Layered primality test.  Since 2026-11-26 `isPrime` = trial division up to 32 bits (since 2026-11-27 in machine words: `isPrimeWord`, PROVEN `isPrimeWord_eq_some`, `AzNat/Prime/IsPrimeWord`) …

**Algorithm.**

- Layered primality test.  Since 2026-11-26 `isPrime` = trial division up to 32 bits (since 2026-11-27 in machine words: `isPrimeWord`, PROVEN `isPrimeWord_eq_some`, `AzNat/Prime/IsPrimeWord`), up to 63 bits a certificate by Lucas's test from the machine-word factorization of `n − 1` when the number is a probable prime (`lucasCertified`, PROVEN `lucasCertified_prime`, `AzNat/Prime/IsPrimeLucas`), Miller–Rabin up to 80 bits, followed from 64 bits by Lucas's test again with `n − 1` factored by the unproven searches (`lucasFactors`, since 2026-11-29) and by APR-CL for what is left (if APR-CL gives up: `ecppOrNaive`, an elliptic curve certificate above 36 bits — measured crossover with trial division — else trial division; `aprclOrEcpp_eq_true_iff`); above, Miller–Rabin rejection, then up to `lucasBits` = 116 bits Lucas's test in the same way (measured 2026-11-29: 1–5 ms against 5–15 ms per prime), then elliptic curve primality proving (`ECPP.provePrime`: unproven certificate search + proven checker), then `aprclOrNaive` only if no certificate is found; PROVEN `isPrime n = true ↔ Nat.Prime n.toNat` (`provePrime_sound` + the APR-CL iff).
- `isPrimeAprcl` (the `isPrime` of before) = Miller–Rabin rejection, then the APR-CL verdict `aprclTestSel`, then trial division only if APR-CL gives up — total, no `none`; PROVEN `isPrimeAprcl n = true ↔ Nat.Prime n.toNat` from the MR/APR-CL soundness theorems + the naive iff; naive trial division relegated to `isPrimeNaive`.
- The certificate search gives up at a sign of compositeness (`GenParams.maxFailures`, `SqrtCache.composite`), so strong pseudoprimes to the fixed bases cost little.
- Guards: `10^100 + 267` by `isPrime` (≈ 27 s in the interpreter), `2^521 − 1` by `provePrime` (≈ 2.4 min, `Primality/ECPP/Tests/Gen`)

**Source.** —

**Module.** `AzNat/Prime/IsPrime`, `AzNat/Prime/IsPrimeAprcl`, `AzNat/Prime/Primality`, `Primality/APRCL/Select`, `Primality/ECPP/Gen/Search`

**Complexity.** composites (incl. semiprimes): `O(log³ n)` typical; primes: APR-CL (`(log n)^{O(log log log n)}`, 247 digits ≈ 27 s)


<a id="algorithms-645"></a>
### Lucas–Pratt primality certificates (`checkPrattChain`; PROVEN sound via Mathlib `lucas_primality`) + proof-carrying Proth-prime generator …

**Algorithm.** Lucas–Pratt primality certificates (`checkPrattChain`; PROVEN sound via Mathlib `lucas_primality`) + proof-carrying Proth-prime generator (`findProvenPrime : … → Option {n // Nat.Prime n.toNat}` — `n−1 = 2^m·k` factors by construction)

**Source.** Pratt 1975 / Lucas

**Module.** `AzNat/Prime/Pratt`

**Complexity.** per link: `O(#factors)` modular `powAzNat`s; generation: MR-filtered Proth search


<a id="algorithms-646"></a>
### Miller–Rabin compositeness filter (`millerRabin`; PROVEN: primes pass every base — `false` verdicts certify compositeness; 12 fixed prime bases + seeded pseudorandom rounds; `true` needs deterministic confirmation)

**Algorithm.** Miller–Rabin compositeness filter (`millerRabin`; PROVEN: primes pass every base — `false` verdicts certify compositeness; 12 fixed prime bases + seeded pseudorandom rounds; `true` needs deterministic confirmation)

**Source.** Miller 1976 / Rabin 1980

**Module.** `AzNat/Prime/MillerRabin`

**Complexity.** per base: 1 `powAzNat` (limb-level sliding window mod `n`) + ≤ `s` squarings


<a id="algorithms-647"></a>
### Complete factorization over `F_q` (`factorization`/`canonicalFactorization`; PROVEN canonical output: sorted (monic irreducible, multiplicity) pairs, `f = C(lc)·∏uᵢ^eᵢ`; char-`p`-safe — no Yun stage, multiplicity by division)

**Algorithm.** Complete factorization over `F_q` (`factorization`/`canonicalFactorization`; PROVEN canonical output: sorted (monic irreducible, multiplicity) pairs, `f = C(lc)·∏uᵢ^eᵢ`; char-`p`-safe — no Yun stage, multiplicity by division)

**Source.** GG Alg. 14.13-style

**Module.** `AzPolynomial/Factorization`

**Complexity.** DDF sweep + per-degree extraction passes + EDS splits (64 PRNG attempts then provable `q^d` sweep) + sort/run-length encode


<a id="algorithms-648"></a>
### The `n − 1` test (`nMinusOneTest`, C&P Algorithm 4.1.7: Pocklington witness loop with hybrid PRNG-then-exhaustive stream + magnitude dispatch to Cor 4.1.4 / BLS / KP; PROVEN sound both ways — `some true` ⟹ prime, `some false` ⟹ …

**Algorithm.** The `n − 1` test (`nMinusOneTest`, C&P Algorithm 4.1.7: Pocklington witness loop with hybrid PRNG-then-exhaustive stream + magnitude dispatch to Cor 4.1.4 / BLS / KP; PROVEN sound both ways — `some true` ⟹ prime, `some false` ⟹ composite)

**Source.** C&P Alg. 4.1.7

**Module.** `AzNat/Prime/NMinusOneTest`

**Complexity.** per witness: 1 + #factors modular `powAzNat`s + gcds; KP band adds a `~n^(1/10)` divisor scan


<a id="algorithms-649"></a>
### CRT reconstruction with preconditioning (`AzNat.garner`, Garner's algorithm, C&P Alg. 2.1.7: `garnerPrecomp` computes `μ_i = m_0⋯m_(i−1)` and `c_i = μ_i⁻¹ mod m_i` once per modulus set — **`AzNat.invMod`, the new limb-level** …

**Algorithm.** CRT reconstruction with preconditioning (`AzNat.garner`, Garner's algorithm, C&P Alg. 2.1.7: `garnerPrecomp` computes `μ_i = m_0⋯m_(i−1)` and `c_i = μ_i⁻¹ mod m_i` once per modulus set — **`AzNat.invMod`, the new limb-level modular inverse** read off the extended binary GCD `AzInt.egcd` (residue bound + `mul_invMod` proven from the Bézout identity); the reentrant `garnerLoop` accumulates `n += ((n_i − n)c_i mod m_i)·μ_i`, the signed subtraction realized underflow-free; PROVEN via the reference rail `CP.garner` (`Texts/CrandallPomerance/Chapter2/Algorithm_2_1_7`, whose `invMod` uses `Nat.gcdA` — different Bézout pair, same reduced inverse by uniqueness `invMod_unique`) and the bridge `toNat_garner`: result in `[0, M−1]` with the given residues (`garner_lt`, `garner_modEq`, via the loop invariant `garnerLoop_spec`), and UNIQUELY so (`eq_garner_of_modEq`) — the computable side of Theorem 2.1.6, whose explicit interpolation formula `Σ n_i v_i M_i` is also formalized (`theorem_2_1_6_explicit`))

**Source.** C&P Alg. 2.1.7

**Module.** `AzNat/Garner`, `AzNat/InvMod`

**Complexity.** precompute: r−1 egcds; per reentry: r−1 mul-mod-mul steps (no inversions)


<a id="algorithms-650"></a>
### The Lucas–Lehmer test (`lucasLehmerTest`, C&P Algorithm 4.2.7: `v := (v² − 2) mod M_p` iterated `p − 2` times from `v = 4`, step computed underflow-free as `v² + (M_p − 2)`; PROVEN `lucasLehmerTest_eq_true_iff` — for odd prime …

**Algorithm.** The Lucas–Lehmer test (`lucasLehmerTest`, C&P Algorithm 4.2.7: `v := (v² − 2) mod M_p` iterated `p − 2` times from `v = 4`, step computed underflow-free as `v² + (M_p − 2)`; PROVEN `lucasLehmerTest_eq_true_iff` — for odd prime `p`, `true` ⟺ `M_p = 2^p − 1` prime, both verdicts proofs via Theorem 4.2.6)

**Source.** C&P Alg. 4.2.7

**Module.** `AzNat/Prime/LucasLehmerTest`

**Complexity.** `p − 2` iterations of one `square` + one `divMod` on `p`-bit numbers; shift-and-fold Mersenne reduction is a future optimization


<a id="algorithms-651"></a>
### Divisors in residue classes (`lenstraDivisors`, C&P Algorithm 4.2.11 corrected: Euclidean chains on `AzNat`/`AzInt`, window enumeration, quadratic solving via `sqrtRem` discriminant test, direct verification of every candidate; …

**Algorithm.** Divisors in residue classes (`lenstraDivisors`, C&P Algorithm 4.2.11 corrected: Euclidean chains on `AzNat`/`AzInt`, window enumeration, quadratic solving via `sqrtRem` discriminant test, direct verification of every candidate; PROVEN `mem_lenstraDivisors` — the list is exactly the divisors of `n` congruent to `r (mod s)`, via `map toNat` equality with the reference implementation of Theorem 4.2.12)

**Source.** C&P Alg. 4.2.11

**Module.** `AzNat/Factor/LenstraDivisors`

**Complexity.** per index: `O(1)` window candidates for `s ≳ n^(1/3)`, each solved with one `sqrtRem` + exact divisions


<a id="algorithms-652"></a>
### Principal generator in `Z_m[x]` (`AzPolynomial.gcdOrFactor`, C&P Algorithm 4.3.2: fuel-based Euclidean loop on `AzPolynomial (AzZMod m)` — leading coefficient inverted via limb-level `AzInt.egcd`, reduction by fuel-driven …

**Algorithm.** Principal generator in `Z_m[x]` (`AzPolynomial.gcdOrFactor`, C&P Algorithm 4.3.2: fuel-based Euclidean loop on `AzPolynomial (AzZMod m)` — leading coefficient inverted via limb-level `AzInt.egcd`, reduction by fuel-driven `modByMonic` with no further inverses; a non-invertible leading coefficient reports the factor `gcd(c, m)`; PROVEN `map_gcdOrFactor` transport onto the reference implementation, so the full spec transfers: `gcdOrFactor_factor`/`gcdOrFactor_gcd`/`isCoprime_iff_of_gcdOrFactor`/`gcdOrFactor_ne_inl_of_prime`)

**Source.** C&P Alg. 4.3.2

**Module.** `AzPolynomial/GcdOrFactor`

**Complexity.** per Euclid step: one `egcd` on coefficient-sized integers + one monic division; ≤ `deg f + 1` steps


<a id="algorithms-653"></a>
### Optimistic irreducibility test over `Z_m[x]` (`AzPolynomial.irreducibleOrFactor`, C&P Alg. 2.2.9-style Ben-Or sweep for Alg. 4.3.4 step 1: `gcd(x^(m^i) − x, f)` for `i ≤ ⌊deg f/2⌋`, powers via `powModByMonic` in `AzPolyMod` …

**Algorithm.** Optimistic irreducibility test over `Z_m[x]` (`AzPolynomial.irreducibleOrFactor`, C&P Alg. 2.2.9-style Ben-Or sweep for Alg. 4.3.4 step 1: `gcd(x^(m^i) − x, f)` for `i ≤ ⌊deg f/2⌋`, powers via `powModByMonic` in `AzPolyMod` (inversion-free), gcds via `gcdOrFactor` so failures EXHIBIT factors of `m`; PROVEN: factor verdicts unconditionally sound, and for prime `m` the verdict is exactly irreducibility over `ZMod m` — `irreducibleOrFactor_eq_inr_true_iff` via the Ben-Or criterion `GG.irreducible_iff_isCoprime_X_pow_card_pow_sub_X`)

**Source.** C&P Alg. 2.2.9 / 4.3.4

**Module.** `AzPolynomial/IrreducibleOrFactor`

**Complexity.** `⌊deg f/2⌋` iterations of one `deg f`-degree modular `m`-power (`O(log m)` mults) + one `gcdOrFactor`


<a id="algorithms-654"></a>
### Finite field primality certificate checker (`AzPolynomial.lenstraTest`, C&P Alg. 4.3.4 steps 1–4 for given witnesses `f, g`: validation + irreducibility sweep + Fermat/primitivity checks via `powModByMonic`+`gcdOrFactor` + the …

**Algorithm.** Finite field primality certificate checker (`AzPolynomial.lenstraTest`, C&P Alg. 4.3.4 steps 1–4 for given witnesses `f, g`: validation + irreducibility sweep + Fermat/primitivity checks via `powModByMonic`+`gcdOrFactor` + the `(T−g)(T−g^n)⋯` coefficient fold with per-coefficient constancy check + `n^j mod F` divisor search; PROVEN `lenstraTest_eq_some_true` — `some true` ⟹ `n` PRIME — and `lenstraTest_eq_some_false` — `some false` ⟹ composite; `none` = resample. Class-level transports in `AdjoinRoot`, no primality assumed: `mk_toZModPoly_powModByMonic'`, `symCoeffs_class`)

**Source.** C&P Alg. 4.3.4

**Module.** `AzPolynomial/LenstraTest`

**Complexity.** dominated by `I + #qs + 1` modular `n^I`-scale powers, each `O(I log n)` degree-`I` multiplications mod `f`


<a id="algorithms-655"></a>
### The finite field primality test, complete (`AzPolynomial.finiteFieldTest`, C&P Alg. 4.3.4: `lenstraTest` wrapped in the random-head/exhaustive-tail witness search — pairs `(x^I + hybridPolyCandidate, hybridPolyCandidate)` with …

**Algorithm.**

- The finite field primality test, complete (`AzPolynomial.finiteFieldTest`, C&P Alg. 4.3.4: `lenstraTest` wrapped in the random-head/exhaustive-tail witness search — pairs `(x^I + hybridPolyCandidate, hybridPolyCandidate)` with `Nat.unpair`-split indices so the pair stream is surjective; PROVEN `finiteFieldTest_eq_some_true` ⟹ prime, `_eq_some_false` ⟹ composite (verdict pass-through), AND **COMPLETENESS `finiteFieldTest_complete`**: for prime `n` with valid certificate data, some attempt count returns `some true` — witness = minimal polynomial of a primitive element of `GF(n^I)` (`exists_monic_irreducible_of_degree`) + the cyclic-generator `g`; the checker accepts it (`lenstraTest_eq_some_true_of`, positive direction of every check), the hybrid stream's surjectivity reaches the transported pair, and no earlier attempt can return `some false` by soundness — the FIRST fully two-sided (sound + complete) primality test in the library).
- `GaussSums.lean` opens **§4.4 (Gauss sums)**, SYMBOLICALLY per the book's own advice — over any commutative ring carrying the roots of unity, like the Lucas sequences: the book's character construction `χ(g^k) = ζ^k` is Mathlib's `MulChar.ofRootOfUnity` and `τ(χ)` is `gaussSum` with `AddChar.zmodChar`; added: `orderOf_ofRootOfUnity` (the character's order is `ζ`'s order — generic; hence `∣ q−1`, and `= p` for the book's `χ_{p,q}`) and `gaussSum_eq_sum_range` (the displayed reindexing `τ(χ) = Σ_k χ(g)^k ζ_q^(g^k)` over primitive-root powers).
- **Lemma 4.4.1** (`lemma_4_4_1`): `G(p,q)·conj(G(p,q)) = q` — symbolically `τ(χ)·τ(χ⁻¹ at ψ⁻¹) = q` over any domain carrying the roots; the content is Mathlib's `gaussSum_mul_gaussSum_eq_card` (whose proof IS the book's: substitute `a = m₁m₂⁻¹`, inner geometric sum, kill the character sum by (1.28) = `MulChar.sum_eq_zero_of_ne_one`); our instantiation supplies nontriviality of `χ_{p,q}` (`ofRootOfUnity_ne_one`), primitivity of the additive character, and `#(ZMod q) = q`.
- **Lemma 4.4.2** (`lemma_4_4_2`): `G(p,q)^(n^(p−1)−1) ≡ χ_{p,q}(n) (mod n)` for primes `p, q, n` with `gcd(pq, n) = 1` — as ring divisibility `n ∣ G^(n^(p−1)−1) − χ(n)` in any domain (= the book's coefficientwise congruence in `ℤ[ζ_p,ζ_q]` by freeness); proof runs in `R⧸(n)` where char = `n` (or the quotient collapses, trivializing the claim): Frobenius `sum_pow_char_pow` is the multinomial step, Fermat gives `χ(m)^(n^(p−1)) = χ(m)`, `gaussSum_mulShift` is the `m ↦ m·n^(p−1)` substitution costing `χ(n)` (since `χ(n^p) = 1`), then multiply by `conj G`, apply 4.4.1, and cancel the Bézout-invertible `q`.
- **Lemma 4.4.3** (`lemma_4_4_3`): distinct powers of `ζ_m` stay distinct mod `n` when `n ∤ m` (ring form `¬(n:R) ∣ (m:R)` over a domain — the book's `n ∤ m` via freeness of `ℤ[ζ_m]`); reduces to `ζ^e ≡ 1` by multiplying with `ζ^((m−1)k)`, then the offending factor `1 − ζ^(e mod m)` would divide `∏_{l=1}^{m−1}(1 − ζ^l) = m` (Mathlib's `IsPrimitiveRoot.prod_one_sub_pow_eq_order`) forcing `n ∣ m` — the pigeonhole letting the test read off character values from residues.
- `Definition_4_4_4.lean` builds the **concrete model of `ℤ[ζ_p, ζ_q]`** as the symbolic tower the book prescribes — `CycPQ p q = ℤ[x]/(Φ_p)[y]/(Φ_q)` via double `AdjoinRoot` — where the unique-representation claim is a free theorem: `cycBasis` (product of the two monic power bases, `AdjoinRoot.powerBasis'` + `Basis.smulTower`) with `cycBasis_apply` identifying the basis vectors as the monomials `ζ_p^i ζ_q^k`.
- **Definition 4.4.4**: `content α` = gcd of the coordinate grid (`c(0) = 0` free), with `natCast_dvd_iff_dvd_content` — ring-divisibility by `n` ⟺ `n ∣ c(α)`, bridging the lemmas' ring congruences to the book's coefficientwise ones.
- `CycPQDomain.lean` proves the model FAITHFUL for distinct primes: `isDomain_cycPQ` + `isPrimitiveRoot_zetaP`/`zetaQ` — the facts instantiating the abstract Lemmas 4.4.1–4.4.3 at the model — via an embedding `cycEmb : CycPQ p q →+* ℚ(ζ_pq)` (double `AdjoinRoot.lift`, `ζ_p ↦ η^q`, `ζ_q ↦ η^p`); injectivity (`cycEmb_injective`) reduces to ℚ-independence of the monomials `(η^q)^i (η^p)^k`, which form the product of the power basis of `ℚ(ζ_p)/ℚ` with a power basis of `ℚ(ζ_pq)/ℚ(ζ_p)` generated by `η^p` — existing by `ℚ(ζ_p)(ζ_q) = ℚ(ζ_pq)` (inverse-free Bézout `η = (η^q)^a(η^p)^b` from `aq + bp = 1 + t·pq`) plus the degree count `φ(pq) = (p−1)(q−1)`; also `natCast_dvd_natCast_iff` (integers are faithful in the model, converting Lemma 4.4.3's ring-form hypothesis into the book's `n ∤ m`; no distinctness needed).
- The `ℤ[ζ_p, ζ_q]` unique representation + mod-`n` congruence are planned as the `AzPolyMod` tower mod `x^(p−1)+…+1`, `y^(q−1)+…+1` over `AzZMod n` when the test arrives.
- `Exercise_4_24.lean` opens the **Algorithm 4.4.5 (Gauss sums primality test) / Theorem 4.4.6 correctness arc** with the q-side engine: **Exercise 4.24** (`exercise_4_24`) — a character mod `q` of maximal order `q−1` is one-to-one on `Z_q` (cyclic units + `orderOf_mulChar_eq`, the order of a character = the order of its value at a generator; nonunits go to 0) — and the **product-character engine** `eq_of_forall_primeFactor_char_eq`: for `q−1` squarefree, characters of order `p` for each prime `p | q−1` multiply into a character of order `∏p = q−1` (`orderOf_prod_primes`, commuting factors of coprime prime orders; unit-evaluation via `prod_mulChar_apply_isUnit`), so units agreeing under every `χ_p` are EQUAL — the final step of Theorem 4.4.6, concluding `r ≡ l^a (mod q)` per prime `q | F` (then mod `F` by CRT, and the divisor search finds `r`).
- The book special-cases `l(2) = 0`; our `q = 2` needs none (empty product = trivial character, injective on the trivial unit group).
- `Equation_4_21.lean` adds the **p-side order-climbing engines** of (4.21) `p^w(p) | r^(p−1)−1`, as pure commutative-monoid statements ready for instantiation at `ℤ[ζ_p,ζ_q]/(r)`: `eq_4_21_of_ne_one` (a `G`-power equal to a nontrivial `ζ`-power pins `v_p(ord G) = w+1`; `G^(pN) = 1` then gives `p^w | N`) and `eq_4_21_of_forall_ne` (with `G^(p^w u) = 1` and the step-5 coprime check — `G^(p^(w−1)u)` is NO `ζ`-power — any `G`-power equal to a `ζ`-power must be 1: a nontrivial order-`p` value would land in the unique order-`p` subgroup of `⟨G⟩` and make `G^(p^(w−1)u)` a `ζ`-power via the solvable congruence `Nk ≡ p^(w−1)u (mod ord G)`; so `ζ^(j₀) = 1`, `p^w | N`), plus the reusable Bézout linear-congruence solver `exists_mul_modEq`.
- `Equation_4_22.lean`: the fraction step (4.22) — `M b = p^w u a` with `b ≡ 1 (mod p)` — converting the Lemma-4.4.2 exponent into the step-3/4 exponent for the character chain `χ(r) = χ(r)^b ≡ G^(Mb) = G^(p^w u a) ≡ χ(l)^a`.
- `Equation_4_23.lean`: the **quotient-descent toolkit** (`quotientMk_eq_iff_dvd` — images agree in `R/(r)` iff `r` divides the difference; `orderOf_quotientMk_zeta` — a primitive `p`-th root keeps order exactly `p` in `R/(r)` when `r ∤ p`, via Lemma 4.4.3), the **assembled `eq_4_21`** (both engines instantiated at `R/(r)` behind a case split on `p | l`, with the `l ≡ 0` conclusion `ζ^(j₀) = 1` lifted back to `R`), and the **per-pair (4.23) chain** `eq_4_23_pair` (from the Lemma-4.4.2 and step-3/4 congruences plus the (4.22) exponent identity, the two root-of-unity values are EQUAL: `ζ^(j₀) = ζ^(la)` — power both congruences to a common exponent via `x − y | x^k − y^k`, absorb `b ≡ 1`, subtract, apply Lemma 4.4.3).
- The **Gauss-sum feeding layer** closes the p-side: `ofRootOfUnity_apply_pow`/`exists_ofRootOfUnity_apply_eq` (character values at units are `ζ`-powers), `lemma_4_4_2_zeta_pow` (Lemma 4.4.2 in the `h42` shape `G^(n^(p−1)−1) ≡ ζ_p^(j₀) (mod n)`), `exists_eq_4_22_data` (for a surviving composite, the per-p (4.22) data exists — step-3/4 + conditional step-5 checks feed 4.4.2 and the engines), and `eq_4_23_char` (the per-pair conclusion `χ_(p,q)(r) = ζ_p^(la)` — the input to the Exercise-4.24 product-character engine).
- The **cross-pair assembly of (4.23)** is done too: `eq_4_23_mod_q` (per prime `q | F`: with `q−1` squarefree, all `p`-characters in one domain sharing the generator `g_q`, character values `ζ_p^(e_p)` at `r`, CRT-matched exponents `e_p ≡ l(q)·a (mod p)`, and step-6's `l ≡ g_q^(l(q)) (mod q)`, the Exercise-4.24 engine forces `r ≡ l^a (mod q)`) and `modEq_of_forall_primeFactor` (per-q congruences combine over squarefree `F` via the reusable `modEq_prod_primes`) — giving (4.23) `r ≡ l^a (mod F)`, which pins the least prime factor `r < F` as the residue of `l^a mod F` for the step-6 divisor search.
- **The entire mathematical core of Theorem 4.4.6 is now formalized**, including the step-6 arithmetic finish (`Theorem_4_4_6.lean`): `exists_forall_modEq_primes` (the combined exponent `a ≡ a_p (mod p)` exists by CRT across the primes of `I` — the constructive algorithm behind it being Garner's), `l_pow_I_modEq_one` (the step-6 residue satisfies `l^I ≡ 1 (mod F)` — mod each `q | F` it is a unit of order dividing `q−1 | I`), and **`step6_finds_factor`** (the catch: for composite `n < F²` with `minFac n ≡ l^a (mod F)`, the exponent reduces to `j = a mod I ∈ [1, I)` — `j = 0` would force the prime factor to be 1 — and `l^j mod F` IS the least prime factor, a nontrivial divisor the scan reports). **The composite direction is fully assembled** (`theorem_4_4_6_composite`): a composite `n` surviving steps 1–5 is factored by the step-6 divisor search — certificate data enters per prime `q | F` through a ring `R q` (in practice `ℤ[ζ_(q−1), ζ_q]`) with primitive roots, the generator `g_q`, ℤ-faithfulness, the step-3/4 congruences, the step-5 check at `q₀(p)` (quantified over nontrivial divisors, as the content-gcd delivers), and the step-6 tables; the proof composes the entire machinery against `minFac n`. The prime side of step 3 is `step3_succeeds_of_prime` (`w = s_p` always works for prime `n`, by Lemma 4.4.2 — its contrapositive makes the step-3 composite verdict sound). The **common-ring model is in place** (`CycM.lean`): `CycM m = ℤ[x]/(Φ_m)`, used at `m = (q−1)q` — all the roots the per-`q` hypotheses need are powers of one `ζ_m`; unlike the pair tower, no embedding argument is needed (`Φ_m` is irreducible over ℤ, hence prime, so the quotient is a domain outright, `isDomain_cycM`), and the power basis gives content (`natCast_dvd_iff_dvd_contentM`), integer faithfulness (`natCast_dvd_natCast_iff_cycM`), and genuine primitivity (`isPrimitiveRoot_zetaM`). **The instantiation is done** (`Theorem_4_4_6_CycM.lean`): `theorem_4_4_6_composite_cycM` states the composite direction with every ring-side hypothesis discharged at `ℤ[ζ_((q−1)q)]` — the `q`-th root is `ζ^(q−1)` (`zetaQFam`), the `p`-th roots are `ζ^((q−1)q/p)` (`zetaPFam`, junk indices sent to 1), membership/primitivity/faithfulness all proven — leaving only the algorithm's own data: the generator `g_q`, the step-3/4 congruences, the step-5 coprime check, and the step-6 tables, all in `ℤ[ζ_((q−1)q)]`. And the **tower-hypothesis form is done** (`Theorem_4_4_6_Tower.lean`): `theorem_4_4_6_composite_tower` restates the composite direction with every congruence in the pair towers `ℤ[ζ_p, ζ_q]` — the checker's native land. Architectural point: divisibility transfers only covariantly along `towerToCycM` (`ζ_p ↦ ζ^((q−1)q/p)`, `ζ_q ↦ ζ^(q−1)`, double `AdjoinRoot.lift`), so the step-5 NON-divisibility can't be pushed forward; instead the per-`p` order climbing and per-pair character pinning run entirely in the towers (faithful domains by the CycPQ machinery) and only the character-value EQUALITIES cross the hom, under which the character construction and Gauss sum commute (`towerToCycM_char`, `towerToCycM_gaussSum`). The **checker-semantics layer is open** (`Algorithm_4_4_5.lean`): `step2_composite_of_gcd` (the step-2 verdict — `gcd(n, IF) > 1` with `n` not a prime factor of `IF` forces `n` composite), `forall_mem_zpowers_of_pow_div_prime` (primitive-root verification: `g^((q−1)/r) ≠ 1` per prime `r | q−1` forces `ord g = q−1`, giving the generator hypothesis from finitely many power checks), and `h5_of_forall_coprime_content` (the step-5 bridge: the `p` gcd checks `gcd(n, c(H − ζ_p^j)) = 1`, `j < p`, yield the divisor-quantified non-divisibility for ALL `j` via `ζ_p`-periodicity + the content machinery); step-3/4 checks bridge through `natCast_dvd_iff_dvd_content` directly. And the **computable rail is open** (`AzPolyMod/GaussTower.lean`): `GaussTowerPQ n p q` = `(ℤ/n)[x]/(Φ_p)[y]/(Φ_q)` as an `AzPolyMod` tower over `AzZMod n` — with `cyclotomicPrime` (the all-ones `Φ_p`, proven monic) gating the proven machinery at both levels, and **the `AzPolyMod` `CommRing` instance made COMPUTABLE** en route (the laws re-proven by the `AzZMod` transport pattern instead of `Function.Injective.commRing`, whose `toAdjoin` argument blocked codegen) — unlocking tower stacking. `gaussSumT` accumulates `G(p,q)` by walking the primitive root's powers; `findZetaExponent` is the step-3/4 search (limb-level exponents via `powAzNat`); `towerContentGcd`/`step5Check` compute the step-5 content gcds (coefficient-lift choice irrelevant under `gcd(n,·)`). Kernel-checked: the classical quadratic Gauss sum `G(2,3) = ζ₃ − ζ₃²`, `G(2,3)² = −3` in the tower mod 7, with the exponent search and content gcds behaving as the theory demands. The **mathematical half of the semantic bridge is done** (`CycPQModN.lean`): the mod-`n` pair tower `(ℤ/n)[ζ_p, ζ_q]` with its `ℤ/n`-basis of monomials, the reduction hom `reduceModN : ℤ[ζ_p,ζ_q] →+* (ℤ/n)[ζ_p,ζ_q]` (double `AdjoinRoot.lift`; no primitivity needed — the tower root IS a root of the mapped cyclotomic), and the **kernel theorem** `natCast_dvd_iff_reduceModN`: `n | x` in `ℤ[ζ_p,ζ_q]` ⟺ `reduceModN x = 0` — by coordinates, since the reduction carries the `ℤ`-basis to the `ℤ/n`-basis and a vanishing reduction forces `n | content`. And **the identification itself is done** (`AzPolyMod/Equiv/GaussTower.lean`): `gaussTowerEquiv : CycPQModN n.toNat p q ≃+* GaussTowerPQ n p q`, composed from the reusable **`adjoinRootCongr`** (the `AdjoinRoot` congruence along a base ring equivalence — two lifts with inverse laws by `AdjoinRoot.ringHom_ext`), `toPoly_cyclotomicPrime` (the all-ones polynomial IS `Φ_p` for prime `p`), the now-computable `ringEquivAdjoinRoot` at both levels, and `ringEquivZMod` at the base. The composite `reduceT : ℤ[ζ_p,ζ_q] →+* GaussTowerPQ n p q` carries the kernel theorem (`natCast_dvd_iff_reduceT` — **an equality test in the computable tower IS a congruence in `ℤ[ζ_p, ζ_q]`**) with generators corresponding (`reduceT_zetaP/Q`). The **G-element correspondence** closes the value side (`AzPolyMod/Equiv/GaussSumT.lean`): `reduceT_gaussSum` — the reduction of the symbolic Gauss sum IS the rail's accumulated `gaussSumT`, proven by walking both sides into `Σ_j ζ_p^j ζ_q^(g^j mod q)` (the symbolic side via the generator reindexing `gaussSum_eq_sum_range`, the computable side via the loop invariant `gaussSumTAux_spec` with the running residue kept below `q`; en route `ofCoeff_mul`/`ofCoeff_pow` and `ofPoly_monomial_eq`, generic `AzPolyMod` facts). **A step-3/4 equality test in the rail is now EXACTLY a tower congruence hypothesis of the correctness theorem.** And the **step-5 content correspondence** closes the last semantic gap (`AzPolyMod/Equiv/TowerContent.lean`): `not_dvd_of_towerContentGcd_eq_one` — a passing content-gcd check in the rail kills every common divisor of `n` and the symbolic element, exactly the divisor-quantified hypothesis of the tower-form theorem. The route avoids induction through the division algorithm: constant multiplication never grows the degree, so no `modByMonic` fires — `ofPoly_of_isReduced` (canonicity by `toAdjoin`-injectivity), `val_ofCoeff_mul` (the representative of `ofCoeff d * S` is literally `C d * S.val`), and scaled-coefficient semantics give a `d`-divisible grid for any `d`-multiple (`grid_dvd_of_natCast_mul`), whence `d` divides the seeded gcd fold. (En route, a config-instance gotcha: raw `AzPolynomial` products in new files must elaborate with the same `AzPolynomialMulConfig` as the `AzPolyMod` layer — the Karatsuba import was dropped from the rail pending config-generic `toPoly_mul`.) And the **rail-verdict core is assembled** (`AzPolyMod/GaussSumsTest.lean`): `prime_of_rail_checks` — if every check of Algorithm 4.4.5 passes at the level of the computable tower (the step-3/4 `powAzNat` equalities against `zetaPPowT`, `step5Check`, the generator/table checks, a clean step-6 scan), then **`n` is prime**. Proof by contradiction through the tower-form correctness theorem, each rail check crossing via the bridge stack (kernel theorem + G-element correspondence for steps 3/4; content correspondence with the `∀ j`-extension by `ζ_p`-periodicity for step 5). **And the checker itself is DONE** (`gaussSumsTest` + `gaussSumsTest_eq_true`): a computable Boolean verdict over a `GaussSumsCert` (factor lists of `I`/`F`, the `w`/`u`/`l(p,q)`/`l(q)`/`l` tables, the `q₀` choices, the primitive roots `g`) — verifying the arithmetic side (distinct-prime lists → squarefree via `squarefree_prod_of_nodup_primes`; gcd and `F² > n` at the limb level), the generator power checks, the step-3/4 tower equalities, the step-5 content gcds, the step-6 tables, and the divisor scan — **with a `true` verdict PROVING `n` prime**. Guards: `n = 7` certified prime end-to-end through the Gauss sums machinery (`I = 2`, `F = 6`, the quadratic Gauss sum, `l = 1`); the same certificate rejects 9. **The verdict form and completeness are DONE, making this the SECOND fully two-sided test in the library** (after Alg. 4.3.4): `gaussSumsTestO : Option Bool` answers `some true` (PROVEN ⟹ prime: membership in the certified-prime lists, or the full test), `some false` (PROVEN ⟹ composite: the step-2 gcd via `step2_composite_of_gcd`, or a factor detector — `step5FactorFound`, a content gcd strictly between 1 and `n`, or `scanFactorFound`, a scanned residue properly dividing `n`; both exhibit a proper factor since the content gcd divides `n` AND every grid entry, `towerContentGcd_dvd`), or `none` (no claim). Completeness (`gaussSumsTest_complete` + `gaussSumsTestO_complete`): for PRIME `n` and genuinely valid certificate data (true generator family, step-3/4 congruences in `ℤ[ζ_p,ζ_q]`, step-5 minimality, step-6 tables) every check passes — the one nontrivial branch is step 5, by the prime-`n` shortcut `towerContentGcd_eq_one_of_ne_zero`: the content gcd divides the prime `n`, and the value `n` would zero out the whole sub-`n` coefficient grid, hence the element (`gaussTower_eq_zero_of_grid`, via the no-trailing-zero invariants), contradicting the step-5 non-congruence through the kernel theorem and the shared check-element reduction `reduceT_sub_pow`. O-guards: `some true` on 7, `some false` on 9, `none` on 25. Remaining for practicality: the limb-level port of the large certificate scalars and a certificate generator. **The Jacobi-sums groundwork for APR-CL is laid** (`JacobiSums.lean`, the book's closing §4.4 passage): `bValue p` = the book's `b(p)` (least positive `b` with `(b+1)^p ≢ b^p+1 mod p²`; existence proven by telescoping to `p^p ≡ p mod p²`, computable via `Nat.find`, `= 1` iff `p` is not Wieferich — the book's "may take b=2" describes valid choices, not the least); `chi_neg_one_eq_one` (odd-order characters kill −1); `jacobiSum_pow_eq_sum` (the book's `J(p,q) = Σ χ(m^b(m−1))` IS Mathlib's `jacobiSum (χ^b) χ`); `gaussSum_mul_eq_jacobiSum_mul` (the fundamental relation `G(χ)G(χ^k) = J(χ,χ^k)G(χ^(k+1))` at `χ_{p,q}`); and the payoff `gaussSum_pow_eq_card_mul_prod`: **`G(χ_{p,q})^p = q·J(χ,χ)⋯J(χ,χ^(p−2)) ∈ ℤ[ζ_p]`** (`jacobiSum_mem_adjoin_zetaP`) — since step-3/4 exponents `p^w·u` have `w ≥ 1`, the tested powers are entirely Jacobi-sum expressions in the `(p−1)`-coordinate ring instead of `(p−1)(q−1)`, the structural upgrade that made APR-CL practical. The book's ideal-splitting connection (`(n) = N_1⋯N_((p−1)/f)`, norms `n^f`) is deferred to the APR-CL-paper phase.)

**Source.** C&P Alg. 4.3.4

**Module.** `AzPolynomial/FiniteFieldTest`

**Complexity.** per attempt: one `lenstraTest`


<a id="algorithms-656"></a>
### Cyclotomic ring `(ℤ/n)[x]/(Φ_{p^k})` for APR-CL (`AzPolyMod.CycT`; `sigmaT`/`sigmaInvT` = σ_x and its (6.1) inverse, `findHT` = (6.2) exponent search, `lambdaT` = Horner λ; PROVEN via `reduceCycT` from ℤ[ζ_{p^k}])

**Algorithm.** Cyclotomic ring `(ℤ/n)[x]/(Φ_{p^k})` for APR-CL (`AzPolyMod.CycT`; `sigmaT`/`sigmaInvT` = σ_x and its (6.1) inverse, `findHT` = (6.2) exponent search, `lambdaT` = Horner λ; PROVEN via `reduceCycT` from ℤ[ζ_{p^k}])

**Source.** Cohen–A.K. Lenstra §6, (6.1), (6.2)

**Module.** `AzPolyMod/Cyclotomic`, `AzPolyMod/Equiv/Cyclotomic`

**Complexity.** mul: generic `modByMonic` per product (dedicated Φ-reduction = Phase D)


<a id="algorithms-657"></a>
### Dedicated cyclotomic arithmetic for APR-CL (`AzPolyMod.reduceCyc`: additive reduction mod `Φ_{p^k}` via `x^{p^k} = 1` and the `−1` pattern; `cycMul` with lazy coefficient reduction — product over `AzNat` residues, one `mod n` per …

**Algorithm.** Dedicated cyclotomic arithmetic for APR-CL (`AzPolyMod.reduceCyc`: additive reduction mod `Φ_{p^k}` via `x^{p^k} = 1` and the `−1` pattern; `cycMul` with lazy coefficient reduction — product over `AzNat` residues, one `mod n` per product coefficient; wrapper `CycF`; symmetric squaring `cycSquare` (`squareNat_eq_mul` via the antidiagonal identity); `cycPow` = fixed 5-bit-window `windowPowAzNat` (`Algorithm/WindowPowAzNat.lean`, proven `windowPowAzNat_eq_pow`); PROVEN `cycMul_eq`, `cycPow_eq`; 1110 → 466 µs per degree-12 multiplication at 820 bits, paper's 247-digit prime 94 s → 27 s; 2026-12-02 the per-coefficient `mod n` of `reduceCoeffs` uses `AzNat.DivPrecomputed.make n` once per product (`reduceCoeffsWith`, `reduceCoeffs_eq`), TIMED 2026-12-02 with `benchmark aprcl 0 "reduce:1"` (old/new per `cycMul`/`cycSquare`, two runs): 1.03–1.10 at 64 bits, 1.00–1.02 from 84 to 1329 bits, 0.95–0.98 for `p^k = 3` (three coefficients) at 190–333 bits; end to end (`benchmark aprcl 3 "digits:D"`, Jacobi stage) 5 % faster at 18 digits, 2–5 % at 24, within noise at 40 — the reductions are a small part of a product: at 64 bits a degree-8 `cycMul` takes about 38 µs against an estimated 2 µs of coefficient products (64 one-limb products), the rest being `reduceCyc` and polynomial bookkeeping; profile 2026-12-02, `benchmark aprcl 0 "cycprof:1"`, share of a `cycMul` taken by the `Finset` sums of `reduceCyc`: 55–85 % at 64 and 84 bits for `p^k` = 2^4, 7, 13, 3^3 (27.6 of 36.9 µs at 2^4, 132 of 155 µs at 3^3, 64 bits), 37–44 % at 333 bits, 19–23 % at 821 bits; the coefficient product dominates from 333 bits on, `Φ_{p^k}` and `ofPoly` are negligible; 2026-12-02 `cycMul` and `cycSquare` use `reduceCycNat`: one pass of additions over the unreduced `AzNat` product coefficients into `m` positive and `P` negative sums (`foldAdd`), then `m + P` reductions modulo `n` by `AzNat.DivPrecomputed` instead of `2m − 1`; PROVEN `reduceCycNat_eq` (= `reduceCyc` of `reduceCoeffs`); guards in `AzPolyMod/Tests/CycArith.lean`; TIMED 2026-12-02 (`benchmark aprcl 0 "reduce:1"`, first version / current, two runs agree): `p^k` = 2^4, 5, 7, 13, 3^3: `cycMul` 2.4–6.4 at 64 bits, 2.1–3.9 at 84–127 bits, 1.65–1.9 at 333 bits, 1.3–1.5 at 665 bits, 1.1–1.3 at 1329 bits; `cycSquare` 2.5–3.7 at 64 bits, 2.1–3.1 at 84–127 bits, 1.7–2.2 at 333 bits, 1.2–1.7 above; `p^k = 3` (two coefficients) 1.1–1.6; `reduceCycNat` 2.9 µs against 31.6 µs for the reduction and the sums at 64 bits, `p^k = 2^4` (`"cycprof:1"`); Jacobi stage end to end (`benchmark aprcl 3 "digits:D"`, old binary against new, alternated) 2.56 → 1.52 ms at 18 digits, 35.7 → 19.1 ms at 24, 1.7–1.9× at 40 and 60 digits, paper's 180-digit prime 8.53–8.62 → 6.15–6.19 s; then one reduction per output coefficient: each negative sum becomes the offset `n·2^t − neg` (`negOffset`, `t` from the bit lengths, so only one or two bits longer than `neg`; PROVEN `ofAzNat_negOffset`) and `pos + offset` is reduced once, `m` instead of `m + P` reductions (8 instead of 16 at `2^4`), TIMED 2026-12-02 (`benchmark aprcl 0 "offset:1"`, `m + P` version / current, two runs agree): `p^k = 2^4` 0.90–0.94 at 64 bits, 1.02–1.05 at 84–190, 1.08–1.11 at 333, 1.10–1.14 at 665, 1.12–1.18 at 1329 bits; `3^3` 0.95–0.97 at 64 bits, 1.00–1.08 above; 5, 7, 13 0.97–1.07; `p^k = 3` (`m = 2`, `P = 1`: one reduction saved against a shift, a subtraction and two additions) 0.86–0.95 at every size; Jacobi stage end to end (`benchmark aprcl 3 "digits:D"`) 1.51–1.61 ms at 18 digits (no change), 17.3 ms at 24 (was 19.1), 75–93 ms and 17 ms at 40 digits, 138–216 ms at 60, 1.7–1.9× the first version as before; paper's 180-digit prime 6.03–6.08 s (was 6.15–6.19 s, check 6.15–6.48 s): within noise; then `squareNat` without `Finset` sums: `coeffSqFast` adds the products `c_i c_{d−i}` for `d + 1 − N ≤ i < (d + 1)/2` in a loop (`sqLoop`); PROVEN `coeffSqFast_eq` (= `coeffSq` for coefficients vanishing from `N` on), TIMED 2026-12-02 (`benchmark aprcl 0 "sq:1"`, `Finset` squaring / loop, `cycSquare`, two runs agree): `p^k` = 2^4, 5, 7, 13, 3^3 1.40–2.17 at 64 bits, 1.23–1.85 at 84–127, 1.21–1.53 at 190, 1.15–1.31 at 333, 1.08–1.11 at 665, 1.02–1.04 at 1329 bits (largest for `3^3` and 13); `p^k = 3` 1.00–1.04; Jacobi stage end to end unchanged within noise at 18–60 digits (1.53 ms, 18.0 ms, 76–94 ms, 134–204 ms), paper's 180-digit prime 5.60–5.79 s (was 6.03–6.08 s)

**Source.** Cohen–Lenstra 1984; Cohen–A. K. Lenstra 1987

**Module.** `Azurite/AzPolyMod/CycArith.lean`, `Azurite/AzPolyMod/Equiv/CycArith.lean`, `Azurite/Algorithm/WindowPowAzNat.lean`

**Complexity.** —


<a id="algorithms-658"></a>
### Quadratic ring `(ℤ/n)[T]/(T²−uT−a)` for the Lucas–Lehmer stage (`AzZMod.QuadT`: (4.9) three-multiplication product, norm, conjugate; `NormOne` subtype with the two-multiplication squaring as a lawful `Square` so …

**Algorithm.** Quadratic ring `(ℤ/n)[T]/(T²−uT−a)` for the Lucas–Lehmer stage (`AzZMod.QuadT`: (4.9) three-multiplication product, norm, conjugate; `NormOne` subtype with the two-multiplication squaring as a lawful `Square` so `slidingWindowPow` applies; `normOneCandidate` = (4.10); `tryInv`; PROVEN via the injective coordinate map `toQuad`, incl. transported Test (4.3)/(4.4)(c2) verdicts)

**Source.** Cohen–A.K. Lenstra (4.3), (4.4), (4.9), (4.10)

**Module.** `AzZMod/Quad`, `AzZMod/Equiv/Quad`

**Complexity.** 3 big mults per product, 2 per norm-one squaring


<a id="algorithms-659"></a>
### Square roots modulo a prime (`AzZMod.sqrt?`: `a^((p+1)/4)` for `p ≡ 3 (mod 4)`, Atkin's `a v (i − 1)` with `v = (2a)^((p−5)/8)`, `i = 2 a v²` for `p ≡ 5 (mod 8)`, Tonelli–Shanks otherwise with the non-residue found by …

**Algorithm.** Square roots modulo a prime (`AzZMod.sqrt?`: `a^((p+1)/4)` for `p ≡ 3 (mod 4)`, Atkin's `a v (i − 1)` with `v = (2a)^((p−5)/8)`, `i = 2 a v²` for `p ≡ 5 (mod 8)`, Tonelli–Shanks otherwise with the non-residue found by `AzNat.jacobi`; the candidate is verified by one squaring, so `sqrt?_some` holds for every modulus and `sqrt?_isSome_iff`/`sqrt?_eq_none_iff` (found iff square) for prime moduli; result normalized to the smaller residue)

**Source.** Tonelli 1891 / Shanks 1972 / Atkin 1992 (via Rotaru–Iftene 2013), from the published descriptions; full references with links in the module docstring

**Module.** `AzZMod/Sqrt`

**Complexity.** one or two exponentiations + `O(s²)` multiplications, `s = v₂(p − 1)`


<a id="algorithms-660"></a>
### Least square root in `ℤ/2^k` (`AzZModPow2.sqrt?`: write `a = 2^v u`, `u` odd; a root exists iff `v` is even and `u ≡ 1 (mod 8)`; one root of `u` by a 2-adic Newton iteration for the inverse square root, `y ↦ y (1 + (1 − u` …

**Algorithm.** Least square root in `ℤ/2^k` (`AzZModPow2.sqrt?`: write `a = 2^v u`, `u` odd; a root exists iff `v` is even and `u ≡ 1 (mod 8)`; one root of `u` by a 2-adic Newton iteration for the inverse square root, `y ↦ y (1 + (1 − u y²)/2)`, whose error precision `j − 2` doubles per step, `s = u y`; the least root is `2^(v/2)` times the least of `±s`, `±s + 2^(n−1)` modulo `2^n`, `n = k − v`, that squares to `u`; verified by one squaring. PROVEN: `sqrt?_some` (soundness), `sqrt?_isSome_iff` (found iff square), `sqrt?_le` (least root), via `sq_mod_pow2_structure` and `int_roots_of_odd_sq`)

**Source.** first principles (2-adic Newton / Hensel)

**Module.** `AzZModPow2/Sqrt`

**Complexity.** `O(M(k) log k)`


<a id="algorithms-661"></a>
### List sum and product (`AzNat.sum`/`AzInt.sum`, a left fold; `AzNat.product`/`AzInt.product`, the balanced tree `Algorithm/BalancedProduct` so that subquadratic multiplication applies at every level; `AzRat.sum`/`AzRat.product` …

**Algorithm.** List sum and product (`AzNat.sum`/`AzInt.sum`, a left fold; `AzNat.product`/`AzInt.product`, the balanced tree `Algorithm/BalancedProduct` so that subquadratic multiplication applies at every level; `AzRat.sum`/`AzRat.product` both balanced (`balancedSum` by `to_additive`), since rational addition costs a gcd and two products; every `product` returns zero at once when a factor is zero; `sumArray`/`productArray`)

**Source.** —

**Module.** `AzNat/SumProduct`, `AzInt/SumProduct`, `AzRat/SumProduct`

**Complexity.** sum `O(n)` additions; product `O(M(total bits) log n)`


<a id="algorithms-662"></a>
### Factorial (`AzNat.factorial`: `n! = 2^{e₂} · ∏_{odd p ≤ n} p^{e_p}` from the proven sieve and Legendre's exponents `e_p = Σ ⌊n/p^i⌋`; the odd primes are grouped by the binary digits of their exponents, each group multiplied by a …

**Algorithm.** Factorial (`AzNat.factorial`: `n! = 2^{e₂} · ∏_{odd p ≤ n} p^{e_p}` from the proven sieve and Legendre's exponents `e_p = Σ ⌊n/p^i⌋`; the odd primes are grouped by the binary digits of their exponents, each group multiplied by a balanced pairing tree (`product`), and the groups combined by Horner's rule `acc ↦ acc² · P_j` (`hornerPow`); the power of two is a shift. PROVEN `toNat_factorial = Nat.factorial` via `padicValNat_factorial` and `Nat.prod_pow_prime_padicValNat`)

**Source.** Borwein 1985 / Schönhage–Grotefeld–Vetter 1994, from the published descriptions; references in the module docstring

**Module.** `AzNat/Combinatorics/Factorial`

**Complexity.** `O(M(n log n))` plus the product trees, vs `O(M(n log n) log n)` for binary splitting


<a id="algorithms-663"></a>
### Double factorial (`AzNat.doubleFactorial`: even `n = 2k` as `k! <<< k`; odd `n = 2k + 1` as `∏_{odd p ≤ n} p^{v_p(n!) − v_p(k!)}` through the factorial's `prodPrimePowers`, no division. PROVEN `toNat_doubleFactorial =` …

**Algorithm.** Double factorial (`AzNat.doubleFactorial`: even `n = 2k` as `k! <<< k`; odd `n = 2k + 1` as `∏_{odd p ≤ n} p^{v_p(n!) − v_p(k!)}` through the factorial's `prodPrimePowers`, no division. PROVEN `toNat_doubleFactorial = Nat.doubleFactorial` via `Nat.factorial_eq_mul_doubleFactorial` and `Nat.doubleFactorial_two_mul`)

**Source.** first principles on top of the factorial method

**Module.** `AzNat/Combinatorics/DoubleFactorial`

**Complexity.** one factorial-sized prime-power assembly


<a id="algorithms-664"></a>
### Multifactorial (`AzNat.multiFactorial n m = n (n − m)(n − 2m) ⋯`: the factorial for `m = 1`, the double factorial for `m = 2`, `m^q · q!` when `m ∣ n`, and a balanced product tree over the arithmetic progression otherwise; …

**Algorithm.** Multifactorial (`AzNat.multiFactorial n m = n (n − m)(n − 2m) ⋯`: the factorial for `m = 1`, the double factorial for `m = 2`, `m^q · q!` when `m ∣ n`, and a balanced product tree over the arithmetic progression otherwise; reference `Nat.multiFactorial` defined here as `∏_{i < ⌈n/m⌉} (n − i m)` since Mathlib has none. PROVEN `toNat_multiFactorial` through the recurrence `(n + m)!⁽ᵐ⁾ = (n + m) · n!⁽ᵐ⁾`)

**Source.** first principles

**Module.** `AzNat/Combinatorics/MultiFactorial`

**Complexity.** one factorial or one product tree


<a id="algorithms-665"></a>
### Subfactorial (`AzNat.subfactorial n = !n`, the number of derangements: binary splitting of `!n = Σ_{k ≤ n} (−1)^k (k+1)⋯n` with the interval invariants `P(a,b) = (a+1)⋯b`, `T(a,b) = Σ_{k ∈ (a,b]} (−1)^k (k+1)⋯b` and the merge `T` …

**Algorithm.** Subfactorial (`AzNat.subfactorial n = !n`, the number of derangements: binary splitting of `!n = Σ_{k ≤ n} (−1)^k (k+1)⋯n` with the interval invariants `P(a,b) = (a+1)⋯b`, `T(a,b) = Σ_{k ∈ (a,b]} (−1)^k (k+1)⋯b` and the merge `T = T_l P_r + T_r`, the alternating sum carried as an `AzInt`. PROVEN `toNat_subfactorial = numDerangements` (Mathlib's recursive definition) and `toNat_subfactorial_card = Fintype.card (derangements (Fin n))`)

**Source.** binary splitting (first principles)

**Module.** `AzNat/Combinatorics/Subfactorial`

**Complexity.** `O(M(n log n) log n)`


<a id="algorithms-666"></a>
### Rising and falling factorials (`AzNat.risingFactorial x k = x (x+1) ⋯ (x+k−1)`, `AzNat.fallingFactorial x k = x (x−1) ⋯ (x−k+1)`, zero when `k > x`; for a small base `x ≤ k` the quotient of factorials `(x+k−1)! / (x−1)!` is …

**Algorithm.** Rising and falling factorials (`AzNat.risingFactorial x k = x (x+1) ⋯ (x+k−1)`, `AzNat.fallingFactorial x k = x (x−1) ⋯ (x−k+1)`, zero when `k > x`; for a small base `x ≤ k` the quotient of factorials `(x+k−1)! / (x−1)!` is assembled from its prime factorization — `factorialQuotient`, exponents `v_p(a!) − v_p(b!)` from Legendre's formula, no division — and otherwise the `k` factors go through the balanced product tree; the falling factorial is the rising factorial of `x + 1 − k`. PROVEN `= Nat.ascFactorial` / `Nat.descFactorial`)

**Source.** prime factorization (Borwein) for a dense range, product tree otherwise

**Module.** `AzNat/Combinatorics/RisingFallingFactorial`

**Complexity.** `O(M(k log(x+k)) log k)`, plus the sieve to `x + k` in the dense regime


<a id="algorithms-667"></a>
### Binomial coefficient (`AzNat.binomial n k = C(n, k)`, zero when `k > n`; after the symmetry `k ↦ min k (n − k)`, the dense regime `n ≤ 64 k` assembles `C(n, k)` from its prime factorization — `v_p = v_p(n!) − v_p(k!) −` …

**Algorithm.** Binomial coefficient (`AzNat.binomial n k = C(n, k)`, zero when `k > n`; after the symmetry `k ↦ min k (n − k)`, the dense regime `n ≤ 64 k` assembles `C(n, k)` from its prime factorization — `v_p = v_p(n!) − v_p(k!) − v_p((n−k)!)` by Legendre's formula, equivalently Kummer's carries, Horner on the exponent bits, no division (Goetgheluck 1987) — and the thin regime, or a base beyond one limb, computes `n_(k) / k!` with the falling factorial's product tree and one division. PROVEN `= Nat.choose`; the ratio `64` is untuned)

**Source.** prime factorization (Goetgheluck) / falling factorial and one division

**Module.** `AzNat/Combinatorics/Binomial`

**Complexity.** dense: sieve to `n` plus `O(M(R) log R)` for the `R`-bit result; thin: `O(M(k log n) log k)` plus one division


<a id="algorithms-668"></a>
### Fibonacci numbers (`AzNat.fibonacci n = F_n`, `AzNat.fibonacciPair n = (F_n, F_{n−1})` with `fibonacciPair 0 = (0, 1)`: fast doubling on the binary digits of `n` — from `(F_m, F_{m−1})`, `F_{2m} = F_m (F_m + 2 F_{m−1})` and …

**Algorithm.** Fibonacci numbers (`AzNat.fibonacci n = F_n`, `AzNat.fibonacciPair n = (F_n, F_{n−1})` with `fibonacciPair 0 = (0, 1)`: fast doubling on the binary digits of `n` — from `(F_m, F_{m−1})`, `F_{2m} = F_m (F_m + 2 F_{m−1})` and `F_{2m−1} = F_m² + F_{m−1}²`, one multiplication and two squarings per bit, one addition more for an odd digit. PROVEN `= Nat.fib`)

**Source.** fast doubling (first principles)

**Module.** `AzNat/Combinatorics/Fibonacci`

**Complexity.** `O(M(F_n))`


<a id="algorithms-669"></a>
### Lucas numbers (`AzNat.lucasNumber n = L_n`, `AzNat.lucasNumberPair n = (L_n, L_{n−1})`, with `lucasNumberPair 0 = (2, 0)` since `L_{−1} = −1` is truncated: from the Fibonacci pair `(a, b) = (F_n, F_{n−1})`, `L_n = a + 2b` and …

**Algorithm.** Lucas numbers (`AzNat.lucasNumber n = L_n`, `AzNat.lucasNumberPair n = (L_n, L_{n−1})`, with `lucasNumberPair 0 = (2, 0)` since `L_{−1} = −1` is truncated: from the Fibonacci pair `(a, b) = (F_n, F_{n−1})`, `L_n = a + 2b` and `L_{n−1} = 2a − b`, two shifts after one fast-doubling call. Mathlib has no Lucas numbers; the reference `Nat.lucas` is defined by the recurrence. PROVEN)

**Source.** via the Fibonacci pair

**Module.** `AzNat/Combinatorics/Lucas`

**Complexity.** `O(M(F_n))`


<a id="algorithms-670"></a>
### Landau's function (`AzNat.landauFunctionPrefix n = [g(0), …, g(n−1)]`, `g(m)` the maximal order of an element of `S_m`, i.e. the largest `M ≥ 1` with `Σ p^{v_p(M)} ≤ m`: the basic algorithm of Deléglise–Nicolas–Zimmermann §2.1 — …

**Algorithm.** Landau's function (`AzNat.landauFunctionPrefix n = [g(0), …, g(n−1)]`, `g(m)` the maximal order of an element of `S_m`, i.e. the largest `M ≥ 1` with `Σ p^{v_p(M)} ≤ m`: the basic algorithm of Deléglise–Nicolas–Zimmermann §2.1 — a table of size `n` updated once per prime `p ≤ n` by `g'[m] = max(g[m], p g[m−p], p² g[m−p²], …)`, each update reading the previous table; Grantham's cut of the prime list at `1.328 √(n log n)` is not formalized, hence not used. PROVEN against the reference `Nat.landau`, defined in `Equiv/Landau` since Mathlib has none)

**Source.** dynamic programming over primes (Deléglise–Nicolas–Zimmermann)

**Module.** `AzNat/Combinatorics/Landau`

**Complexity.** `O(n² / log n)` multiplications of `O(√(n log n))`-bit numbers


<a id="algorithms-671"></a>
### Primorial and the first primes (`AzNat.primorial n = n# = ∏_{p ≤ n} p` as the balanced product of the sieve's primes; `AzNat.firstPrimes n = #[2, 3, 5, …]` sieves up to `n (⌊log₂ n⌋ + 2)` and doubles the bound while fewer than …

**Algorithm.** Primorial and the first primes (`AzNat.primorial n = n# = ∏_{p ≤ n} p` as the balanced product of the sieve's primes; `AzNat.firstPrimes n = #[2, 3, 5, …]` sieves up to `n (⌊log₂ n⌋ + 2)` and doubles the bound while fewer than `n` primes appear, which Bertrand's postulate proves sufficient within `n + 1` doublings; `AzNat.productOfFirstNPrimes n = p₁ ⋯ pₙ`. PROVEN against `primorial` and `Nat.nth Nat.Prime`)

**Source.** sieve + balanced product tree

**Module.** `AzNat/Combinatorics/Primorial`

**Complexity.** sieve `O(B log log B)` plus `O(M(total bits) log n)`


<a id="algorithms-672"></a>
### Bell numbers (`AzNat.bellNumbersPrefix n = [B₀, …, B_{n−1}]`: the Bell triangle — row `n + 1` is the `scanl` of row `n` from its last entry, `a(n+1, 0) = a(n, n)`, `a(n+1, k+1) = a(n+1, k) + a(n, k)`, and `Bₙ` is the first entry …

**Algorithm.** Bell numbers (`AzNat.bellNumbersPrefix n = [B₀, …, B_{n−1}]`: the Bell triangle — row `n + 1` is the `scanl` of row `n` from its last entry, `a(n+1, 0) = a(n, n)`, `a(n+1, k+1) = a(n+1, k) + a(n, k)`, and `Bₙ` is the first entry of row `n`; `n(n−1)/2` additions, no multiplication. PROVEN `= Nat.bell`, through the invariant `a(n, k) = Σ_{i ≤ k} C(k, i) B_{n−i}`. `AzNat.bellNumber n`: a single `Bₙ` by Dobinski's formula in exact arithmetic, `Bₙ = (P + Q − 1) / Q` with `P = Σ_{k ≤ N} kⁿ N!/k!`, `Q = Σ_{k ≤ N} N!/k!` and `N = n + M − 1`, `M` the least integer with `M! > n^{n+1}`; the truncation is justified algebraically through `Bₙ = Σ_k S(n,k)` and `Bₙ ≤ nⁿ`, no analysis. PROVEN. `exhaustiveBellNumbers : BellNumbers` (Malachite's `exhaustive_bell_numbers`): the same triangle as a stream, the state being the current row, `BellNumbers.next`, a `Std.Stream` instance and `BellNumbers.take`; PROVEN `take_exhaustiveBellNumbers_eq` (`= bellNumbersPrefix`), `next_iterate_exhaustiveBellNumbers` (the `n`th output is `Bₙ`))

**Source.** Bell triangle (Aitken/Peirce); Dobinski's formula, exact

**Module.** `AzNat/Combinatorics/Bell`

**Complexity.** prefix `O(n² · n log n)` bit operations; single value `O(N log n · M(n log n))` with `O(1)` large numbers in memory


<a id="algorithms-673"></a>
### Lucas–Lehmer stage of APR-CL as a certified test (`APRCL.llCheck`/`llTest : AzNat → Option Bool`: certificate `LLCert` = (c1)/(c2) parameter, `2^e₂ ∣ n²−1`, per odd prime `p ∣ n∓1` the exponent and Test (4.2)/(4.3) witness; …

**Algorithm.** Lucas–Lehmer stage of APR-CL as a certified test (`APRCL.llCheck`/`llTest : AzNat → Option Bool`: certificate `LLCert` = (c1)/(c2) parameter, `2^e₂ ∣ n²−1`, per odd prime `p ∣ n∓1` the exponent and Test (4.2)/(4.3) witness; checks `structOK`, `ringParams`, `test42`, `test43`, `n < F²`, final trial division at `t' = 2`; generator `llGenerate` searches witnesses; PROVEN both ways: `llCheck_true` (some true ⟹ prime, via `theorem_6_3_LL` at `s₁ = F, s₂ = 1, t' = 2` + `step5_prime`, Pocklington per prime power, `test_4_3_confinement`, full-2-part `two_adic_c1`/`two_adic_c2`) and `llCheck_false` (some false ⟹ composite); guards: 2^61−1, 2^127−1, 65537, 1000003 certified, 2047/341/561 refuted)

**Source.** Cohen–Lenstra 1984; Cohen–A. K. Lenstra 1987

**Module.** `Azurite/Primality/APRCL/LucasLehmer.lean`, `Azurite/Primality/APRCL/Equiv/LucasLehmer.lean`

**Complexity.** —


<a id="algorithms-674"></a>
### **APR-CL primality test, proven sound both ways** (`APRCL.aprclCheck`/`aprclTest : AzNat → Option Bool`): certificate = LL data + `t'` + `q`-primes of `s₂` with exponents and primitive roots …

**Algorithm.**

- **APR-CL primality test, proven sound both ways** (`APRCL.aprclCheck`/`aprclTest : AzNat → Option Bool`): certificate = LL data + `t'` + `q`-primes of `s₂` with exponents and primitive roots; per-`(p,q)` Jacobi tests `jOdd`/`j2k1`/`j2k2`/`j2k3` in `CycT n p k` with `AzNat` exponent `u = n / p^k` and (6.2) exponent search; checks `qCheck` (q prime, `q−1 ∣ t'`, `n^t' ≡ 1 mod q^e`, `q ∤ nF`, certified generator/index table, `p ∤ n` and the Jacobi test for all `p ∣ q−1` — a test finding no `h` is a PROVEN composite verdict: `jTest_isSome`/`jTest_isSome_of_checks` in `Equiv/Complete.lean`, prime `n` always finds `h`, via descent of the common-ring congruence to `ℤ[ζ_{p^k}]`, unit Gauss sums mod `n` + Corollary 7.5 on the exact identities of Theorems 8.5/9.3/9.5/9.10/9.19, Euler's criterion at `p^k = 2`, and completeness of the (6.2) search `findHT_complete`), `pCheck` (odd `p ∣ t'`: `p ∤ n`, non-Wieferich, a (6.4) source: LL side / `n^(p−1) ≢ 1 mod p²` / `p ∤ h` at a `q` or at the (j)/(k) auxiliary prime `q'` (`auxOK`); else `n` a `p`-th power ⟹ composite), `n < (s₁ s₂)²` with the (5.2)-lifted `s₁ = liftedS1` (`2^(e₂+v₂(t')−1)·∏ p^(e+v_p(t'))`), trial division `finalDiv` over `i ≤ t'`; PROVEN `aprclCheck_true` (`theorem_6_3_LL` at `s₁ = F, s₂ = ∏q^e` with ℂ-characters `Yfam` from the common ring `ℤ[ζ_{q p^k}]`, chains through Theorems 8.5/9.1/9.3/9.5/9.10/9.19 → 7.8, alignment `clause_odd`/`clause_two`, then `step5_prime`) and `aprclCheck_false`; guards: 10^6+3, 10^18+3, 10^18+9 certified, 10^6+1/561 refuted; generator side: the (5.5) selection ported to `AzNat` (`APRCL.selectionAz`/`generateSel`/`aprclTestSel`, greedy pruning of the `q`-primes under the guard `n < (F s₂)²`, `e_q` = largest `e` with `n^t' ≡ 1 mod q^e`; 2^127−1 certified)

**Source.** Cohen–Lenstra 1984; Cohen–A. K. Lenstra 1987

**Module.** `Azurite/Primality/APRCL/{JacobiStage,Test,Select}.lean`, `Azurite/Primality/APRCL/Equiv/{JacobiStage,JacobiChain,JacobiAlign,Complete,Test}.lean`

**Complexity.** —


<a id="algorithms-675"></a>
### APR-CL tables (`CL.qPrimes`, certified generator/index table `checkGenerator`/`checkIndexTable` + generator-side `findGenerator`/`indexTable`, and the Jacobi-sum vector `jacobiSumT` in `CycT`; PROVEN `jacobiSumT_eq_reduce`: the …

**Algorithm.** APR-CL tables (`CL.qPrimes`, certified generator/index table `checkGenerator`/`checkIndexTable` + generator-side `findGenerator`/`indexTable`, and the Jacobi-sum vector `jacobiSumT` in `CycT`; PROVEN `jacobiSumT_eq_reduce`: the table IS the reduction mod n of the abstract `jacobiSum`)

**Source.** Cohen–A.K. Lenstra (1.1), (6.2)

**Module.** `Texts/CohenLenstra/Tables`

**Complexity.** O(q·m) per table
