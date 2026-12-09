# Module map details: Equivalence proofs

The full entries behind the one-line rows of [`module_map.md`](../module_map.md).

## AzNat ↔ Nat

<a id="equiv-342"></a>
### `Equiv/CompareDouble`

`cmpDouble_eq_compare_toNat`: `cmpDouble x y = Ord.compare x.toNat (2 * y.toNat)` for the allocation-free comparison against a doubled operand (the Malachite `cmp_double` oracle): the limbs of `2 y` formed on the fly telescope to twice the value plus a carry that vanishes past `y` (`seqVal_doubleLimb`), and the top-down sweep compares values because the lower limbs are below one unit of the position compared (`cmpDouble.go_eq`).

<a id="equiv-343"></a>
### Comparing products (`AzNat.compareProducts a b c d`, the ordering of `a · b` against `c · d` without multiplying unless necessary: zero factors; the bit lengths, a surplus of two bits deciding (constant-time bit counts, so …

staged screens, multiplication last | `AzNat/CompareProducts` | screens `O(size)`, fallback `O(M(size))`

<a id="equiv-344"></a>
### Comparing a product with a number (`AzNat.compareProduct a b c`, the ordering of `a · b` against `c`: zero factors or `c = 0`; a unit factor; the bit lengths, `size a + size b ≥ size c + 2` or `≤ size c − 1` deciding; and only …

staged screens, multiplication last | `AzNat/CompareProduct` | screens `O(size)`, fallback `O(M(size))`

<a id="equiv-345"></a>
### Signed comparison of a product (`AzInt.compareProduct a b c`, the ordering of `a · b` against `c`: the signs decide every case except equal nonzero signs, which defer to `AzNat.compareProduct` on the magnitudes, so multiplication …

sign dispatch over the `AzNat` screens | `AzInt/CompareProduct` | as `AzNat.compareProduct`

<a id="equiv-346"></a>
### Signed comparison of two products (`AzInt.compareProducts a b c d`, the ordering of `a · b` against `c · d`: the signs decide every case except two nonzero products of the same sign, which defer to `AzNat.compareProducts` on the …

sign dispatch over the `AzNat` screens | `AzInt/CompareProducts` | as `AzNat.compareProducts`

<a id="equiv-347"></a>
### Comparing a product of rationals with a rational (`AzRat.compareProduct x y z`, the ordering of `x · y` against `z` without forming or reducing `x · y`: signs first; the magnitudes `nx·ny·dz` against `nz·dx·dy` through the bit …

staged screens, multiplication last, no gcd | `AzRat/CompareProduct` | screens `O(size)`, fallback two to four multiplications

<a id="equiv-348"></a>
### Comparing two products of rationals (`AzRat.compareProducts w x y z`, the ordering of `w · x` against `y · z` without forming or reducing either product: signs first; the magnitudes `nw·nx·dy·dz` against `ny·nz·dw·dx` through the …

staged screens, multiplication last, no gcd | `AzRat/CompareProducts` | screens `O(size)`, fallback four to six multiplications

<a id="equiv-349"></a>
### Sign of a dot product of integer vectors (`AzInt.dotSign v w`, the ordering of `v ⬝ w` against `0`: the nonzero terms are split by sign into magnitude pairs; one side empty decides without multiplying; one term each side is …

sign split, largest term last via `compareProduct` | `AzVector/DotSignInt` | `n − 1` multiplications plus the screened last one

<a id="equiv-350"></a>
### Sign of a dot product of rational vectors (`AzRat.dotSign v w`, the ordering of `v ⬝ w` against `0`: nonzero terms split by sign into four-factor magnitude terms; one side empty decides without multiplying; one term each side is …

sign split, interval screen, balanced unreduced sums, cross products last | `AzVector/DotSignRat` | `O(M(S) log n)` for total size `S`, no gcd

<a id="equiv-351"></a>
### `Equiv/CompareProducts`

`compareProducts_eq` (`compareProducts a b c d = compare (a.toNat * b.toNat) (c.toNat * d.toNat)`): each screen is a monotonicity fact about products (`Nat.mul_lt_mul_of_lt_of_le`, cancellation of a common positive factor), and the bit-length screen rests on `2^(size x − 1) ≤ x < 2^(size x)` (`Nat.lt_size`, `Nat.lt_size_self`).

<a id="equiv-352"></a>
### `Equiv/Montgomery`

`montNegInv_mul` (`n₀ * montNegInv n₀ + 1 = 0` in `UInt64` for odd `n₀`); **`redcLimbs_spec`** (the limbs `[ne, 2 ne)` of the result hold `r < N` with `r·2^(64 ne) ≡ T (mod N)`, for `T < N·2^(64 ne)`); for the context `MontCtx.make m k` of an odd `m`: `MontCtx.redc_spec`, `redc_cast` (`redc t = t R⁻¹` in `ZMod m`), `mul_spec`, `sqr_spec`, `toMont_spec`, `fromMont_spec`, `one_spec`, `pow_mul_inv`

<a id="equiv-353"></a>
### `Equiv/Kronecker`

`kroneckerPack_toNat`: `(kroneckerPack w a).toNat = Nat.ofDigits (2^(64 w)) (a.map toNat)` for coefficients below `2^(64 w)`; `kroneckerCoeff_toNat`: `(kroneckerCoeff w x k).toNat = x / 2^(64 w k) % 2^(64 w)`; `kroneckerCoeff_mul_toNat`: the blocks of a product of packed numbers are the coefficients of the product (through `natPoly`, polynomials over `ℕ`, and `eval_div_pow_mod`); `Nat.ofDigits_div_pow_mod`; `toNat_lt_pow_maxLimbs`

<a id="equiv-354"></a>
### `Equiv/Mul/ToomEval`

`polyEvalInt`/`polyEvalNat` specs; `toInt_hornerInt64`, the triangle bound `natAbs_polyEvalInt_le`, `toInt_signedMulWith` (given the multiplier's spec and `n`-limb bounds), `AzInt.toInt_exactDivOdd`, `toNat_assemble`, and the block decomposition `sliceVal_eq_polyEval_blocks` (`len ≤ r·k`). A variant's algebra reduces to a `ring` identity between `polyEvalInt` values.

<a id="equiv-355"></a>
### `Equiv/Mul/ToomCook4`, `Equiv/Square/ToomCook4`

`toomCook4MulLimbs_toNat` / `toNat_mulToomCook4` and `toomCook4SquareLimbs_toNat` / `toNat_squareToomCook4`: Toom-4 agrees with `Nat` multiplication and squaring. Three layers: `toomCook4Interpolate_toInt` (the interpolation is exact — each step a `ring` identity plus one exact division), the array-free `toomCook4_core_toNat` (eight block values below `β^k` and any multiplier correct on `(k+1)`-limb buffers), and the strong induction on `len` supplying the recursive call as that multiplier.

<a id="equiv-356"></a>
### `Equiv/Mul/ToomUnbalanced`

`toom32MulLimbs_toNat`, `toom42MulLimbs_toNat`, `mulChunksLimbs_toNat`: the unbalanced Toom-(3,2) and Toom-(4,2) variants and the chunk loop agree with `Nat` multiplication, given any balanced multiplier correct on every size (`hbal`). Interpolations `toomInterp4_toInt`/`toomInterp5_toInt`; the length-generic Horner bound `hornerInt64_abs_lt` (any `|c| ≤ 2`, up to 64 blocks).

<a id="equiv-357"></a>
### `Equiv/Mul/SchonhageStrassen`

MCA Theorem 2.3 for the implementation: `fftMulModWith_toNat` / `fftSquareModWith_toNat` (`= A·B mod (2^n+1)` for `A, B < 2^n`, via `ssFinish_toNat`: digit decomposition `toNat_eq_sum_blocks`, weighted digits `toZModFun_ssWeighted`, transforms and products `toZMod_backwardFFT_of_products` (`= K θ^j c_j`), unit division and window recovery `toZMod_ssCoefficients_getElem`, Horner assembly `toZMod_ssAssemble`, and `BZ.sum_weight_mul_sum_weight` at `θ = 2^M`), then `toNat_fftMul` / `toNat_fftSquare` (exact products for the parameters of `ssParams`) and the slice forms `fftMulLimbs_toNat` / `fftSquareLimbs_toNat`.

<a id="equiv-358"></a>
### `Equiv/Mul/Dispatch`

`toomLadderLimbs_toNat`, `toomLadderMul_toNat`, `balancedMulLimbs_toNat` (FFT from `th.fft` limbs, the Toom ladder below), `mulLimbsOrdered_toNat`, `mulLimbsWith_toNat`, `mulLimbs_toNat` and the top-level `toNat_mul` / `ofNat_mul`: the thresholds-driven dispatcher (`MulThresholds`) agrees with `Nat` multiplication on every branch (schoolbook, padded balanced ladder, Toom-(3,2), Toom-(4,2), chunk loop, FFT).

<a id="equiv-359"></a>
### `Equiv/Div/*`

Staged correctness of schoolbook division: per-phase lemmas (`subMulLimbs_toNat`, `bodyStep_toNat`, `addback_toNat`), single-/double-limb divisor fast paths (`divModLimb_toNat`, `divModLimb2_toNat`), the full algorithm (`schoolbookDivModLimbs_toNat`), and the top-level `divMod_toNat` / `ofNat_div` / `ofNat_mod`.

<a id="equiv-360"></a>
### `Equiv/Mul/ShortProduct`

`mulLow_toNat` (the low short product is `A B mod β^n`; `mulLow_step_mod`, an identity modulo `β^n`), `mulHigh_spec` (**MCA Theorem 3.5**: `C' β^n ≤ A B < (C' + 3(n−1) + 1) β^n` for `A, B < β^n`; the step `mulHigh_step_bounds` for any base counts the four dropped pieces, each below `β^n`), `toNat_shl_pow`/`toNat_shr_pow`.

<a id="equiv-361"></a>
### `Equiv/Div/Schoolbook2`

- **Schoolbook division with two quotient limbs per pass** (2026-11-24; definitions in `Div/Schoolbook2.lean`): the algorithm of `schoolbookDivModLimbs` in base `2^128`.
- `subBorrowLimb_spec`; `subMul2Limbs_toNat` (the double subtract-multiply row: `X + borrow·2^(64(n+2)) = L' + 2^(64n)·τ + (q₀ + q₁2^64)·B`, the top two limbs `τ` not written); `trialQuot2_spec` (the trial digit from two `div3By2` is `min(2^128 − 1, ⌊T/D⌋)` for the top four limbs `T` and the top two divisor limbs `D`); `trial_bounds` (pure arithmetic, any base `γ` and place value `W`: such a digit is at least the true one and `q̂·B < X + γW` — so, with a normalized divisor, at most two additions of the divisor correct it; no appeal to Knuth's Theorem B); `schoolbookDivModLimbs.step2_spec`, `goFast_spec`, `goFast_eq_go`; **`schoolbookDivModLimbs_eq_fast`** (`@[csimp]`): `@schoolbookDivModLimbs = @schoolbookDivModLimbsFast`, so the compiled division runs the new loop (`Div/Recursive.lean` imports the theorem) while the definition and every theorem about it are unchanged.
- One-limb divisors and the last quotient limb of an odd count use the old step.
- Timed 2026-11-24 (`benchmark az_nat_div_parts`, dividend of `2n` limbs, ns before → after): `%` 690 → 700 at 3 limbs, 815 → 770 at 4, 1600 → 1300 at 8, 4200 → 2870 at 16, 12 200 → 8400 at 32 (with `divDispatchThreshold` raised from 32 to 96: at 32 the recursive division had become 12–14 % slower than the new schoolbook loop at 32 and 64 limbs); a multiplication in `AzZMod` at 1024 / 2048 bits 5.4 → 4.06 / 16.3 → 12.3 µs; APR-CL at 300 digits 48.5–53 s → 41.5 s (one run); the ECPP generator is unchanged (its hot loops are in Montgomery form).
- Before the change the row was about 90 % of a division at 16 limbs, add-backs 10 %, the fixed cost per call (copy, shifts) 10 % (25–30 % at 4 limbs).
- **One quotient limb fewer** (2026-11-24, `quotLimbCount` in `Div/Classic.lean`): the dividend buffer has a spare top limb for the normalizing shift; when it is still zero after the shift (always, for a product of two residues) the top quotient limb is the overflow digit of the initial compare-and-subtract, so the loop runs over `nU − n` limbs instead of `nU + 1 − n` (which also makes the count even for even `n`, avoiding the one-limb step).
- `%` after it (ns): 512–535 at 3 limbs, 571–581 at 4, 1074–1083 at 8, 2562–2588 at 16, 7808–7902 at 32; `AzZMod` multiplication 720 ns at 256 bits, 3.75 µs at 1024.
- Remaining fixed cost at 4 limbs: remainder extraction ≈ 80 ns, `reciprocal3By2` 47 ns, buffer copy 30 ns (`reciprocal` 24 ns).
- **Remainder in place** (2026-11-24, `remInPlace` in `Div/Classic.lean`, `remInPlace_eq`): the remainder is no longer extracted into a new array, trimmed, and copied again by `>>>`; the buffer is shrunk to its low `n` limbs, shifted right in place and trimmed; `%` after it (ns, two runs): 454–493 at 3 limbs, 519–543 at 4, 1020–1060 at 8, 2413–2540 at 16, 7461–7833 at 32; `AzZMod` multiplication 625 ns at 256 bits, 3.57 µs at 1024.
- Kernel pitfall met in the proof: `simp only [Nat.add_zero]` on `Y + 0` with a large `Y` containing the well-founded `subMul2Limbs.go` leaves the kernel a definitional check that does not terminate in reasonable time.

<a id="equiv-362"></a>
### `Equiv/Div/Newton`

Correctness of Newton–Barrett division: `newton_step_bounds` (MCA Lemma 3.8 in integer form, for any base `β ≥ 10`: `β^(2h) A X ≤ β^(2n+2h) − D²`, and the two truncations lose less than `A β^(2h) ≥ 5 β^(2n) > D² + A x β^ℓ`), `reciprocalBase_spec`, `reciprocalCorrect_spec`, `approxReciprocal_spec : A X < β^(2n) < A (X + 2)`, `barrett_bounds` (MCA Theorem 2.4 with the approximate reciprocal: `Q V ≤ A < V (Q + 5)`, so at most four corrections), `barrettCorrect_spec`, `barrettStep_toNat`, `newtonDivBlocks_spec` (block invariant `Q V + R = ⌊U/β^(nj)⌋`), `divModNewton_toNat`.

<a id="equiv-363"></a>
### `Equiv/Gcd/HalfBinary`

`toNat_gcdHalfBinary`: the half-binary GCD computes `Nat.gcd`, proved from the **determinant invariant alone** — every matrix returned by `halfBinaryGcd` has determinant `±2^{2j}` (`natAbs_detInt_halfBinaryGcd`), and such a matrix applied with exact division by `2^{2j}`, a binary division with any quotient, or an exact division by a power of two all preserve the odd part of the GCD (`OddEquiv`, `oddEquiv_gcd_of_mat`, `oddEquiv_gcd_binaryStep`); MCA Theorem 1.9's remainder-sequence theory governs progress only.  The `Int64` base case is exact by its runtime entry check `|m| ≤ 2^{61−j₀}` (`abs_toInt_le_of_check`, `wordStep_exact`); the fused pass by `linCombLimbs.go_spec_sub`/`_add`, the folded shift by refinement to the pure `emitShift` (`linCombShift.goLow_eq`/`goHigh_eq`, `emitShift_val`), the negation by `toNatLimbsList_negLimbs`, and the whole by `toInt_fusedCombine?`. The quadratic round's normalization case (powers of two stripped, pair re-formed as `(a₁, a₁ + b₁)` when the word base case cannot progress) is covered by `oddEquiv_gcd_div_pow` and `oddEquiv_gcd_binaryStep` with `q = 1`.

<a id="equiv-364"></a>
### `Equiv/Factorial`

`toNat_factorial`: the prime-factorization factorial computes `Nat.factorial` — `legendreExp_eq_padicValNat` (Legendre's exponent loop is `padicValNat p n!`, via Mathlib's `padicValNat_factorial`), `toNat_product` (the balanced product is the list product), `toNat_hornerPow` (`acc^(2^B) · ∏ P_i^(2^i)`), `sum_testBit` (binary expansion), and the assembly through `Nat.prod_pow_prime_padicValNat` restricted to the primes up to `n` with `2` split off.

<a id="equiv-365"></a>
### `Equiv/Subfactorial`

`subfactorialSplit_spec` (the interval product and alternating sum, by induction on the fuel with `Finset.prod_Ico_consecutive`/`sum_Ico_consecutive`), `toNat_subfactorial` (assembled against Mathlib's `numDerangements_sum`, `ascFactorial` as an interval product), and `toNat_subfactorial_card` (the combinatorial meaning via `card_derangements_fin_eq_numDerangements`).

<a id="equiv-366"></a>
### `Equiv/RisingFallingFactorial`

`toNat_factorialQuotient` (`a!/b!` for `b ≤ a` from the differences of Legendre exponents, the `padicValNat` of the quotient by `padicValNat.mul`, assembled like `toNat_factorial`), `prod_map_range_add` (the list product `x (x+1) ⋯` is `Nat.ascFactorial`), `toNat_risingFactorial` (`= x.toNat.ascFactorial k`, through `Nat.ascFactorial_eq_div'` in the quotient regime) and `toNat_fallingFactorial` (`= x.toNat.descFactorial k`, through `Nat.add_descFactorial_eq_ascFactorial'`, with `Nat.descFactorial_eq_zero_iff_lt` when `k > x`).

<a id="equiv-367"></a>
### `Equiv/Binomial`

`toNat_primePowers_of_dvd_factorial` (a nonzero divisor of `n!` is the product of its prime powers over the primes up to `n`, assembled by `prodPrimePowers` with the power of two shifted — the common core of the factorial-quotient proofs), `toNat_binomialPrime` (`= Nat.choose` for `k ≤ n`, exponents from `Nat.choose_mul_factorial_mul_factorial` and `padicValNat.mul`), `toNat_binomialProduct` (`Nat.choose_eq_descFactorial_div_factorial`) and `toNat_binomial` (`(binomial n k).toNat = n.toNat.choose k`, the symmetry by `Nat.choose_symm`).

<a id="equiv-368"></a>
### `Equiv/Fibonacci`

`FibPair n p` (the invariant `p.1 = F_n ∧ p.2 + F_n = F_{n+1}`), `fibPair_double` (one doubling step preserves it, by `Nat.fib_two_mul` and `Nat.fib_two_mul_add_one`), `fibPair_go` (induction on the fuel), `toNat_fibonacciPair`, `toNat_fibonacciPair_snd` (`= Nat.fib (n − 1)` for `n ≥ 1`), `fibonacciPair_zero`, `toNat_fibonacci` (`= Nat.fib n`).

<a id="equiv-369"></a>
### `Equiv/Landau`

The reference: `Nat.ell M = Σ p^{v_p(M)}` over the prime factors (`ell_prime_pow_mul` splits off a prime power, `le_ell_of_mem_primeFactors`, `le_two_pow_ell`) and `Nat.landau n`, the greatest `M ≥ 1` with `ℓ(M) ≤ n` (`isGreatest_landau`, a `Nat.findGreatest` below `2^n`). The table invariant `LandauInv ps g` (`g[m]` is the greatest `M ≥ 1` with `ℓ(M) ≤ m` whose prime factors lie in `ps`), `landauInv_init`, `landauInv_step` (the paper's induction relation: the optimum either avoids the new prime or is `p^k` times an optimum for `m − p^k`, via `Nat.ordProj_mul_ordCompl_eq_self`), `landauInv_foldl`, `landauFunctionPrefix_spec` (entry `i` is the greatest `M ≥ 1` with `ℓ(M) ≤ i`; every prime factor of such an `M` is at most `i`), `toNat_landauFunctionPrefix` (`= Nat.landau i`), `length_landauFunctionPrefix`.

<a id="equiv-370"></a>
### `Equiv/Primorial`

`toNat_primorial` (`= primorial n`, Mathlib's `n#`, via `List.prod_toFinset` on the sieve's nodup list and `toFinset_primesUpTo`), `getElem_primesUpTo_eq_nth` (the sorted sieve enumerates `Nat.nth Nat.Prime`: the primes below entry `i` are the `i` earlier entries, a `Finset.card_bij`, then `Nat.nth_count`), `le_card_primes_two_pow` (Bertrand: at least `k + 1` primes up to `2^(k+1)`), `firstPrimes.go_spec` (the doubling loop ends with at least `n` primes), `firstPrimes_spec` (`size = n` and `(firstPrimes n)[i] = Nat.nth Nat.Prime i`), `toNat_productOfFirstNPrimes` (`= ∏ i < n, Nat.nth Nat.Prime i`).

<a id="equiv-371"></a>
### `Equiv/Bell`

`bellTri n k = Σ_{i ≤ k} C(k, i) B_{n−i}` (the triangle entry), `bellTri_self` (`= Nat.bell (n+1)` from `Nat.bell_succ`), `bellTri_succ` (Pascal's rule gives the triangle recurrence), the row invariant `BellRow` with `bellRow_init`/`bellRow_next` (via `List.getElem_scanl_zero`/`getElem_succ_scanl`), `bellNumbersPrefix.go_spec`, `bellNumbersPrefix_spec` (`n` entries, entry `i` is Mathlib's `Nat.bell i`). For the single value: `Nat.stirlingSecond_succ_succ_eq_sum` (`S(n+1,k+1) = Σ_i C(n,i) S(i,k)`), `Nat.bell_eq_sum_stirlingSecond` (`Bₙ = Σ_k S(n,k)`, absent from Mathlib), `Nat.bell_le_pow` (`Bₙ ≤ nⁿ`, binomial theorem), the exact Dobinski identity `dobinskiQ_mul_bell` (`Q Bₙ = P + R`, from `pow_eq_sum_stirlingSecond_mul_descFactorial` and `k^{(j)} N!/k! = N!/(k−j)!`), the bound `dobinskiR_lt` (`R < Q` when `(N−n+1)! > n^{n+1}`), `bell_eq_dobinski_div`, and `bellNumber_spec` (`= Nat.bell n`).

<a id="equiv-372"></a>
### `Equiv/RootInt`

`rootInt_spec` (via `toNat_rootInt` to the ℕ reference `rootIntNat` and MCA Thm 1.7 `rootIntNat_spec`): the integer k-th root satisfies `s^k ≤ m < (s+1)^k`; `isPow_eq_true_iff` (perfect-power test); `toNat_ceilingRoot`, `ceilingRoot_spec` (`ceilingRoot m k` is the least `c` with `m ≤ c^k`); `rootRem_fst` (= `rootInt`, also through `sqrtRem` at `k = 2`), `toNat_rootRem_snd`, `rootRem_spec` (`m = s^k + r`, `m < (s+1)^k`); `rootInt_two` (= `sqrt`); reusable `tangent_ineq` (integer Bernoulli) and `eq_of_pow_le_of_lt_pow`.  `refine_bound`, `start_bound`: the starting point `rootInt.start` (the guess `2^⌈b/k⌉` refined by `size k` bisection steps for `k ≥ 8`, `k ∤ b`, since Newton alone needs about `k ln 2` steps from there) still bounds the root; index `k ≥ size m` answered at once.

<a id="equiv-373"></a>
### `Equiv/PerfectPower`

**Perfect powers** (2026-11-26; theory in `Azurite/Theory/PerfectPower`: `IsPerfectPower`, `odd_root_unique`, `pow_eq_two_pow_mul_iff`, `root_lt_two_pow`, `exponent_lt_size`, **`dvd_of_pow_eq_pow`** (2026-12-05: `b` not a perfect power and `c ^ j = b ^ K`, `j > 0` ⇒ `j ∣ K`), `IsPerfectPowerInt`, `isPerfectPowerInt_natCast_iff`, `isPerfectPowerInt_neg_iff`, `isPerfectPowerInt_neg_one`): `toNat_powModPow2`, `RootSpec`, `kthRoot?_spec`, `oddRoot?_spec`, `primeRoot?_spec`, `perfectPowerStep_eq_some`, `perfectPowerStep_eq_none`, **`expressAsPower_eq_some`** (`1 < k`, `x^k = n`, `x` not a perfect power for `n ≥ 2`), **`expressAsPower_eq_none_iff`**, **`isPerfectPower_eq_true_iff`**, **`expressAsPower_exponent_dvd`** (2026-12-05: for `n ≥ 2` every exponent `j > 1` of `n` divides the returned `k`, i.e. `k` is the largest exponent).  The Newton iterations that propose the root (`invModPow2Hint`, `rootHint`) are outside the proof: `oddRoot?` tests the candidate and falls back on `rootInt`.

<a id="equiv-374"></a>
### `Equiv/Factor`

**Integer factorization** (2026-11-26, ledger `docs/factor_plan.md`): `FactorsOf`, `SplitOf`, `trialFactor_spec`, `trialDivide_spec`, `splitFactors_spec` (for every divisor finder), `primeFactorList_perm`, `sorted_primeFactorList`, `groupRuns_expand`, `groupRuns_sorted`, **`factor_expand`** (`factor n` written out with multiplicities is `Nat.primeFactorsList n.toNat`), `factor_prime`, `factor_pos`, `factor_sorted`, **`factor_exponent`** (`e = n.toNat.factorization p.toNat`), `factor_prod`.

<a id="equiv-375"></a>
### `Equiv/LogBase2`

`floorLogBase2_eq` (`n.floorLogBase2 = some (Nat.log 2 n.toNat)` for `n ≠ 0`, `none` for `0`: one less than the bit length), `ceilingLogBase2_eq` (`= some (Nat.clog 2 n.toNat)`: the bit length, or one less for a power of two), `checkedLogBase2_eq_some_iff` (`n.checkedLogBase2 = some k ↔ n.toNat = 2 ^ k`) and `checkedLogBase2_eq_none_iff`; `toNat_nextPowerOf2` (`= 2 ^ Nat.clog 2 n.toNat`, `1` for `0`) and `nextPowerOf2_spec` (the least power of 2 at least `n`); `size_bounds` (`2^(size−1) ≤ n < 2^size`).  Power-of-two bases `2^k` (`0 < k`): `floorLogBasePowerOf2_eq` (`= some (Nat.log (2 ^ k) n.toNat)`, the base-2 exponent divided by `k`), `ceilingLogBasePowerOf2_eq` (`Nat.clog`, ceiling division) and `checkedLogBasePowerOf2_eq_some_iff` (`= some e ↔ n.toNat = (2 ^ k) ^ e`, base-2 exponent divisible by `k`); `none` for base `1`.

<a id="equiv-376"></a>
### `Equiv/LogBase`

General base `b ≥ 2`, `n ≠ 0`: `floorLogBase_eq` (`floorLogBase b n = some (Nat.log b.toNat n.toNat)`), `ceilingLogBase_eq` (`Nat.clog`), `checkedLogBase_eq_some_iff` (`= some e ↔ n.toNat = b.toNat ^ e`) and `_none_iff`.  The floor is a binary search on the exponent (`floorLogSearch_eq`: correct from any valid bracket `b^lo ≤ n < b^hi`), seeded by a `Float` estimate of `log₂ n / log₂ b` from the bit lengths and top 64 bits (`approxLog2`, `estimateLogBase`); the estimate's bracket is verified by two power comparisons and the proof never looks at it.

<a id="equiv-377"></a>
### `ExactDivOdd`

Exact division by an odd limb `d` given its inverse `dinv = d⁻¹ mod 2^64` (Jebelean's algorithm, Brent–Zimmermann Alg. 1.10): quotient limbs low to high, one `wideMul` and one borrow subtraction per limb; inverse constants `inv3`/`inv5`/`inv9`/`inv45` checked by `decide`. For the Toom–Cook interpolation divisions.

<a id="equiv-378"></a>
### `Mul/SchonhageStrassen`

MCA Algorithm 2.4 on `AzFermat`: `fftMulModWith`/`fftMulMod` (`A·B mod (2^n+1)`, `n = 64 w · 2^(k+1)`, digits = limb blocks weighted by `θ^j`, two `forwardFFT`s, pointwise products by a caller-supplied multiplier, `backwardFFT`, division by `K θ^j`, window recovery `ssRecover`, Horner assembly in `AzFermat n`), the squaring variants, the parameter choice `ssParams`/`ssFermatExponent` (`K ≈ 2√L`, `N` the least multiple of `max K 64` above `2M + k + 1`), and `fftMul`/`fftSquare`/`fftMulLimbs`/`fftSquareLimbs` for exact integer products.

## AzFermat ↔ ZMod (2^N + 1)

<a id="equiv-379"></a>
### `Equiv/Basic`

`toZMod` (injective on canonical residues), `toZMod_add`, `toZMod_sub`, `toZMod_neg`, `toZMod_reduceSplit`, `toZMod_reduceAny`, `toZMod_mulWith` (for any multiplier with `toNat (mulFn x y) = x·y`), `toZMod_mulPow2` (`= toZMod a · 2^t`), `toZMod_divPow2_mul_two_pow`; `two_pow_eq_neg_one` and `two_pow_two_mul_eq_one` for the modulus.

## AzInt ↔ Int

<a id="equiv-380"></a>
### `Equiv/ExtendedGcd/HalfBinary`

`egcdHalfBinary_bezout`/`egcdHalfBinary_gcd` for the subquadratic extended half-binary GCD.  Every intermediate `ScaledBezout` row `r` satisfies `Spec` (`r.s x + r.t y = 2^r.e r.g`) and `GcdSpec` (`r.g` = odd part of `gcd(x, y)`): the base case from `egcdBinary_*`, each pull-back through a round's matrix by a ring identity (`pullBack_spec`, `pullBackWord_spec`, `pullBackStep_spec`) and the odd-part lemmas of the plain driver (`egcdDriver_spec`); `fixUp_spec` strips `2^e` — the correction `k ≡ −t x⁻¹ (mod 2^e)` (via `AzZModPow2.mul_invOdd` through `toZMod`) makes `t + k x` divisible by `2^e` and `s − k y` too because `x` is odd (`IsCoprime`), so the two exact shifts give a Bézout row for `g`; `egcdHalfBinaryWith_spec` undoes the preparation as `toNat_gcdHalfBinaryWith` does.

## AzRat ↔ ℚ

<a id="equiv-381"></a>
### `Equiv/Construct`

`toRat_ofAzNats` / `toRat_ofAzInts` (via `toRat_ofSignAzNats`): the pair constructors compute exactly `n / d` as field division in `ℚ` — no nonzero hypotheses, since `den = 0 ↦ 0` matches `x / 0 = 0`. Also `toRat_zero` and `ofSignAzNats_self` (rebuilding an `AzRat` from its own fields is the identity).

<a id="equiv-382"></a>
### `Equiv/Shift`

`toRat_shiftLeft`/`toRat_shiftRight` and `ofRat_shiftLeft`/`ofRat_shiftRight` (`@[simp]`): the gcd-free shifts compute `· * 2^n` and `· / 2^n` exactly, via the reassembly identity `2^(n-k) · 2^k = 2^n` after undoing the exact division. `roundVal_mul_two_zpow`: rounding commutes with an exact shift (`roundVal` of `r · 2^k` is `roundVal` of `r` shifted, same tag), via `val_round_mul_two_zpow` and `log_abs_mul_two_zpow`.

<a id="equiv-383"></a>
### `Equiv/CompareProduct`

`compareProduct_eq` (`compareProduct x y z = compare (toRat x * toRat y) (toRat z)`): `screen3_spec` (three factorwise comparisons pointing one way decide the comparison of the three-factor products, by `mul3_lt_of_le`), `mul3_lt_of_size` (a surplus of three bits), `compareProductMag_eq` (`nx·ny·dz` against `nz·dx·dy`, the last resort through `AzNat.compareProducts_eq`), `compare_div` (two fractions with positive denominators compare like their cross products) and the sign dispatch through `AzInt.compare_signed`.

<a id="equiv-384"></a>
### `Equiv/CompareProducts`

`compareProducts_eq` (`compareProducts w x y z = compare (toRat w * toRat x) (toRat y * toRat z)`): the four-factor screens `screen4_spec` (via `mul4_lt_of_le`) and `mul4_lt_of_size`, `compareProductsMag_eq` (`nw·nx·dy·dz` against `ny·nz·dw·dx`), and the cross-product and sign reductions shared with `compareProduct`.

<a id="equiv-385"></a>
### `Equiv/RingEquiv`

Bundled forms of `toRat`: `ringEquivRat : AzRat ≃+* ℚ`, `toRatRingHom : AzRat →+* ℚ`, and `orderRingIsoRat : AzRat ≃+*o ℚ` (the `OrderRingIso` merging `ringEquivRat` with `orderIsoRat` from `Equiv/Order` — the strongest bundled form for a linearly ordered field: a field's `⁻¹`/`/` are ring-determined, so there is no separate "field equivalence" beyond `≃+*`, whose `map_inv₀`/`map_div₀` apply since both sides are fields).

<a id="equiv-386"></a>
### `Equiv/LogBase2`

`floorLogBase2Abs_eq` / `ceilingLogBase2Abs_eq`: the limb-level base-2 logarithms equal `⌊logb 2 \|toRat q\|⌋` / `⌈logb 2 \|toRat q\|⌉`.  `checkedLogBase2_eq_some_iff` (`q.checkedLogBase2 = some k ↔ toRat q = 2^k`, `k : AzInt`) and `checkedLogBase2_eq_none_iff`, via `toRat_of_isPowerOfTwo` (moved here from the `AzBigExpFloat` layer) and its converse `isPowerOfTwo_of_toRat_eq_zpow` (a reduced fraction equal to `2^j` has numerator or denominator `1`, by coprimality).

<a id="equiv-387"></a>
### `Equiv/LogBase`, `Equiv/LengthAfterPoint`

- `floorLogBaseAbs_eq` (`= Int.log b |toRat q|`, by bracketing and binary search on `b^e` versus `|q|`, no floating-point estimate), `ceilingLogBaseAbs_eq` (`= Int.clog b |toRat q|`: the floor plus one unless `|q| = b^floor`, decided by `cmpPowAbs`), `checkedLogBaseAbs_eq_some_iff` (`= some e ↔ |toRat q| = b^e`, `e : ℤ`) and `_none_iff`; **rational bases** `floorLogBaseRatAbs`/`ceilingLogBaseRatAbs`/`checkedLogBaseRatAbs b q : Option ℤ` (`none` unless `0 < b`, `b ≠ 1`, `q ≠ 0`): `floorLogBaseRatAbs_eq` (`= some ⌊logb (toRat b) |toRat q|⌋`), `ceilingLogBaseRatAbs_eq` (`⌈…⌉`), `checkedLogBaseRatAbs_eq_some_iff` (`= some e ↔ |toRat q| = (toRat b)^e`).
- For `b > 1` a binary search on the exponent with the cross-multiplied comparison `cmpPowRatAbs` (`cmpPowRatAbs_eq`), seeded by a `Float` estimate whose bracket is verified (`floorLogSearchRat_eq` from any valid bracket) with a doubling fallback whose fuel is justified by Bernoulli's inequality (`lt_pow_two_pow`: `b^(2^F) > m` for `F ≥ size (den b) + size m`); a base in `(0, 1)` goes through its reciprocal (`Real.logb_inv_base`, `Int.floor_neg`/`ceil_neg`); **power-of-two bases** `floorLogBasePowerOf2Abs`/`ceilingLogBasePowerOf2Abs`/`checkedLogBasePowerOf2Abs q k : Option ℤ` (base `2^k`, `0 < k`): the base-2 exponents floor-/ceiling-divided by `k` (`floorLogBasePowerOf2Abs_eq : = some (Int.log (2 ^ k) |toRat q|)`, `ceilingLogBasePowerOf2Abs_eq` with `Int.clog`, via `int_log_two_pow`/`int_clog_two_pow`) and `checkedLogBasePowerOf2Abs_eq_some_iff` (`= some e ↔ |toRat q| = (2^k)^e`, via `abs_toRat_eq_zpow_iff`: `|q| = 2^j` iff numerator and denominator are powers of two with exponent difference `j`) and `lengthAfterPoint_some_iff` / `lengthAfterPoint_none_iff` (`some L` iff `L` is the least exponent with `den ∣ b^L`, via `Nat.factorization` and the prime-power table of the base).

<a id="equiv-388"></a>
### `Equiv/ToSci`

Stage 1 of `toSci`: `toNat_mulBasePow` (the scaling `n · b^s`, a shift for a power-of-two base), `toInt_scaledRound` (the scaled rounding is `round intSet mode (toRat q · b^scale)`), `toSciNumber_value_scale` (`scale s` yields `round (scaleSet b s) mode (toRat q)`), `toSciNumber_value_precision` (`precision p` yields `round (precisionSet b p) mode (toRat q)`, including the carry into a power of the base), `toSciNumber_complete` (`complete` is exact and succeeds iff the expansion terminates), `toSciExact_iff` (the exactness predicate holds iff the printed value is `toRat q` itself), and `toSciNumber_wellFormed` (requested base, digits below the base, nonzero leading digit).

<a id="equiv-389"></a>
### `Equiv/FromSci`

Round trips: `fromSci_toString` (parsing the rendering of a well-formed `SciNumber` — digits below the base, nonzero leading digit — recovers its value, for every `SciFormat` with a negative exponent threshold; scale and exponent within `i64`), `fromSci_toSci` (`fromSci` undoes `toSci` up to the rounding `toSci` performed: the parsed value is the intermediate `SciNumber`'s value) and `fromSci_toSci_of_exact` (`fromSci` recovers `q` itself when `toSciExact` holds).

## AzBigExpFloat ↔ Option EReal

<a id="equiv-390"></a>
### `Equiv/Conversion`

`toVal_ofAzNat`/`toVal_ofAzInt` (exact), `toVal_of_toAzRat?` (`toAzRat?` returns the value), and `toVal_ofAzRatRound` (`= round (precisionSet 2 p) mode (toRat q)`: rounding a rational to `p` bits is rounding to the numbers with at most `p` significant bits, the same target as `toSci` in base 2), with `precision?_ofAzRatRound` (the precision is `p`) and `snd_ofAzRatRound` (the `Ordering` compares the result with `q`).

<a id="equiv-391"></a>
### `Equiv/Rounding`

- The floats of a fixed precision as a rounding target: `floatSet p` (values of the non-`NaN` floats of precision `p`, zero and `±∞` included) equals `precisionSet 2 p ∪ {⊤, ⊥}` (`floatSet_eq`), giving a `RoundingTarget` instance whose rounding of a real agrees with `precisionSet 2 p`'s (`val_round_floatSet`).
- The noncomputable conversions `ofEReal p mode : EReal → AzBigExpFloat` (`±∞` stay, a real is rounded to precision `p`) and `ofVal p mode : Option EReal → AzBigExpFloat` (`none ↦ nan`), with `toVal_ofEReal_coe`, `ofEReal_top`/`ofEReal_bot`.
- Uniqueness of the representation: `toVal_injective` (two floats of precision `p`, or special, with the same value are equal), hence `ofAzRatRound_eq_ofEReal` (the computable rounding of a rational *is* `ofEReal` of its value) and `ofVal_toVal` (rounding a float's own value at its precision gives it back).
- `floatSymmetricRoundingTarget`: the target is symmetric (its neighboring pairs are those of `precisionSet`, `neighborPairs_floatSet`, and its tiebreak is `precisionSet`'s, `floatTiebreak_eq`), so `round_neg` applies.
- **Lifting**: `roundVal p mode : Option EReal → AzBigExpFloat × Ordering` (round a specification value and compare the result with it), `liftVal f x p mode` / `lift (f : ℝ → ℝ) top bot x p mode`, the binary `liftVal₂`/`lift₂` and the nullary `liftVal₀ v p mode` (a constant is its correctly rounded value): every `AzBigExpFloat` operation is specified as a computable implementation of a lift; `roundVal_coe`, `roundVal_of_toVal`, `lift_coe`, `liftE` for total `EReal → EReal` functions, and the first instance `neg_eq_lift` (negation is the exact lift of `EReal` negation, whose `-(±∞) = ∓∞` needs no special-value table).

<a id="equiv-392"></a>
### `Equiv/Precision`

`setPrecRound_eq_liftE` (`setPrecRound x p mode = liftE id x p mode`: re-rounding is the lift of the identity), via `normalize_spec` (an integer `r` with `2^(p−1) ≤ \|r\| ≤ 2^p` placed at exponent `e`, carry halved, is a precision-`p` float of value `r · 2^(e − p)`), `log_abs_finiteVal` (`⌊log₂ \|v\|⌋ = e − 1`), `precScale_finiteVal`, `finiteVal_eq_core`; `ulp?_spec`.

<a id="equiv-393"></a>
### `Equiv/Compare`

`partialCompare_eq` (the comparison of the `toVal`s, `none` iff a `NaN` is involved), `toVal_maxOf`/`toVal_minOf` (`maxOf`/`minOf`, the larger/smaller of two floats by value, moved here from `LogBaseFloatBracket`), `compareMagnitude_eq` (exponents decide by `2^(e−1) ≤ \|v\| < 2^e`; at equal exponents the limb-padded significands compare as the values), `partialCompare_eq_none_iff`, `eqIEEE_iff`.

<a id="equiv-394"></a>
### `Equiv/HexString`

`ofHexChars_toHexChars` / `ofHexString_toHexString`: reading back the hexadecimal debug rendering gives the float itself, for every float (structural equality, no side conditions). The writer's digits `N` satisfy `value = N · 16^(E − D + 1)`; the reader recovers `N`, the fractional digit count and the exponent, and the rebuilt binary exponent equals the original in each of the three layouts.

<a id="equiv-395"></a>
### `Equiv/ToString`

`SciNumber.toRat_toAzRat` (the computable rational of a well-formed `SciNumber` is its `value`) and `SciNumber.value_eq_fraction` (so is the unreduced `fraction`); `searchLeast_pred`/`le_searchLeast`/`searchLeast_min` and `searchLeastFromTop_pred`/`le_searchLeastFromTop`/`searchLeastFromTop_min` (the binary search returns a value satisfying the predicate, within bounds, and the least one for a monotone predicate); `toDecimalString_spec` (the output is the `toSci` rendering of a `SciNumber` at the found precision, whose value converts back to the float whenever the round-trip predicate holds there, which `decimalRoundTrips_shortest` reduces to the search's upper bound). Since 2026-12-06 for every exponent: a float with a binary exponent beyond `bigDecimalExponent` (16384) is printed without its exact rational — `bigSciNumber_eq` (digits from the bracket `absScaleBracket_spec` of `\|x\| · 10^(p−1−L)`, checked by `decideDigits_spec`, are `toSciNumber`'s: `int_log_ten_eq` gives `L = ⌊log₁₀\|x\|⌋`, `toInt_round_nearest_eq_of_abs_lt` the rounded integer), `decimalSciAt_eq`, `sciRoundTrips_eq` (the round-trip test through `ofSciRound` agrees with the exact one), `decimalRoundTripsAt_eq`.

<a id="equiv-396"></a>
### `Equiv/OfString`

`ofDecimalStringRound_eq` (a decimal `± n · 10^e`, as `parseSciBig` reads it with an exponent of any size, is read as its correct rounding with the comparison tag; no fuel), `toVal_ofDecimalStringRound` (the same for the value `AzRat.fromSci` gives; `parseSciBig_of_fromSci`: the two parsers agree within the bounds of `fromSci`) and `ofDecimalString_toDecimalString` (reading `toDecimalString x` back at the precision of `x` gives `x`, under the run-time round-trip predicate, for an exponent of any size): parsing undoes the writer's `.0` convention. The branch analysis is generic over a reader of the rendered shapes (`ReadsShapes`, `reads_ensurePoint_toString`) and is instantiated for `parseSciBig` (`parseSciBig_shape`, `parseSciBig_ensurePoint_toString`) and for `fromSci` (`fromSci_ensurePoint_toString`).

<a id="equiv-397"></a>
### `Equiv/Float64`

`toVal_ofFloat64` (exact), `unpack_pack`/`model_unpack_pack` (the model's `pack` and `unpack` are inverse on binary64-representable unpacked floats, `UnpackedFloat.Binary64`), `toUnpacked_binary64` (every result of `toUnpacked` is representable), hence `ofFloat64_toFloat64 : ofFloat64 (toFloat64 x mode) = ofUnpacked (toUnpacked x mode)` with no side condition, and the value theorems `toVal_ofFloat64_toFloat64_normal` (`round (precisionSet 2 53) mode (toVal x)` for exponents in `[-1021, 1023]`) and `toVal_ofFloat64_toFloat64_subnormal` (rounding to a multiple of `2^-1074` below `2^-1022`). Helpers: `roundFromFloor`-style sign and bound lemmas for `round intSet`, `size_eq_54_iff`, `smallToNat_eq`.

<a id="equiv-398"></a>
### `Equiv/RoundScaled`

`roundScaled_eq_roundVal` (rounding an exact `±S · 2^w` is `roundVal`), `roundVal_congr_cell` (two reals in the same open cell `(k·2^j, (k+1)·2^j)` with `j ≤ ⌊log₂\|v\|⌋ − p` round identically in every mode, with the same comparison tag — the lemma behind the far case of addition and behind Ziv's strategy), `normalizeCarry_spec`, `roundFromFloor_spec` (integer rounding of a real in `[s, s+1)` from its floor, exactness and midpoint position, all modes with the even tiebreak), the special values `roundVal_top/bot/zero/inf`, and value lemmas for finite floats with an arbitrary significand.

<a id="equiv-399"></a>
### `Equiv/Div`

`divPrecRound_eq_liftVal₂` (`Spec.div`: `EReal` division with `∞ / ∞`, `0 / 0` undefined and `a / 0 = ±∞`), via `quotient_scale_bounds` (the shifted quotient lies in `[2^(p−1), 2^p)`) and `divCores_eq` (the rounded integer quotient is the `precisionSet` rounding of the exact quotient, by `AzInt.toInt_divRound`); `divCores_eq_gen` (the quotient lemma for any two nonzero integers), `ofFractionRound_eq` and `fst_ofFractionRound` (rounding the unreduced fraction is rounding the rational it represents).

<a id="equiv-400"></a>
### `Equiv/SqrtRat`

`sqrtRatPrecRound_eq` (`sqrtRatPrecRound q p mode = roundVal p mode (Spec.sqrt q)`) via `floorLog2_bounds` (the exponent from the sizes and `normalizedCompare_eq_cross`), `sqrtRatCore_eq` (floor of the integer quotient, exactness and midpoint by `compareProduct_eq`) and the reusable tail `roundFromFloor_normalizeCarry_eq` (a `roundFromFloor` result normalized with exponent `E` is `roundVal` of `y · 2^(E − p)`); `rsqrtRatPrecRound_eq` (`= roundVal p mode (Spec.rsqrt q)`) from the same core via `Real.sqrt_inv`.

<a id="equiv-401"></a>
### `Equiv/Ziv`

- 2026-12-03: `zivLoopOpt_eq_none_or`, **`zivLoopCertified_eq_wf`** (the certified loop, which now starts with a structural stage for kernel evaluation, is the well-founded loop `zivLoopWF`); the `…_go_eq` lemmas are about `zivLoopWF.go`.
- Correctness of Ziv's loop (the primed `roundingPossible_eq'`, `zivLoopCertified_go_eq'`, `zivLoopCertified_eq_threshold'` need no strictness side condition on the brackets when the value is outside `floatSet (p+1)`; `exists_isSome_of_not_mem_threshold` is the certificate for any nonzero value that is not a rounding boundary, of which the irrational one is a corollary): `roundVal_congr_of_no_boundary` (two reals with no float of precision `p + 1` between them, inclusive, have the same `roundVal` — the cell lemma applied to the cells cut out by the boundaries), `Rounds` (a `Roundable` is the rounding procedure of a given real), `roundingPossible_eq`, `zivLoop_eq` (if every approximation brackets the exact value, rounding is possible from a working precision `W` on, and the fuel reaches `W`, the loop returns `roundVal` of the exact value), `le_mul_two_pow_zivFuel`; the truncation errors `lt_add_ulp_of_floor` (a float whose value is the floor of `x` at its precision lies less than one of its ulps below `x`), `sub_roundFloor_lt_precScale`, `eq_zero_of_roundFloor_eq_zero` (only `0` truncates to `0`), `truncError_spec` (including that the truncation plus its error is again a float of the working precision); `ofAzRatRound_eq_roundVal` (the pair form of `ofAzRatRound_eq_ofEReal`); and the arithmetic of boundaries shared by the termination proofs: `mem_floatSet_mul_zpow`, `boundary_repr` (a nonzero boundary is `M · 2^k` with `k ≥ ⌊log₂|b|⌋ − p`), `exists_int_mul_sub_dyadic`, `one_div_le_abs_of_mul_eq_int`; and the geometry shared by the termination proofs: `adjacent_boundaries` (the boundaries adjacent to a non-boundary `v` have at least its binade), `no_boundary_of_dist` (a bracket of `v` narrower than the distance to them contains no boundary), `roundingPossible_isSome_of_no_boundary`, `two_zpow_lt_one_div`, `neg_le_log_of_one_div_le`.

<a id="equiv-402"></a>
### `Equiv/AddSubRat`

`addRatPrecRound_eq_liftVal` (`addRatPrecRound x q p mode = liftVal (fun a => Spec.add a q) x p mode` with `q` the rational's value), `subRatPrecRound_eq_liftVal`, `ratSubPrecRound_eq_liftVal`, via `addRatApprox_spec` (the two ends of the bracket round `x + lo` and `x + lo + ε` with `lo ≤ q ≤ lo + ε`, `ε = 0` exactly when the truncation was exact) and the termination theorem `addRatApprox_possible`: from the working precision `p + |num| + 2|den| + |m| + |e| + 2` on rounding is possible, because the exact sum is either a boundary — then `q` is dyadic (`toRat_mem_precisionSet_of_dyadic`) and the bracket is a point — or at distance at least `1/(den · 2^a)` from the adjacent boundaries (`dist_sum_boundary`), while the bracket's width is at most `2^(|num|+1−w)`; `addRatBound_le` (the fuel reaches that precision).

<a id="equiv-403"></a>
### `Equiv/MulRat`

`mulRatPrecRound_eq_liftVal` (`mulRatPrecRound x q p mode = liftVal (fun a => Spec.mul a q) x p mode`), via `shift_ofFractionRound_eq` (rounding an unreduced fraction and shifting the result exactly is `roundVal` of the fraction times the power of two, from `ofFractionRound_eq` and `roundVal_mul_two_zpow`), `finiteVal_mul_toRat` (the value as a shifted fraction) and `sign_eq_decide_pos` (the sign of a nonzero rational is the sign of its value).

<a id="equiv-404"></a>
### `Equiv/Constants`

Each constant is the nullary lift of its value: `sqrt2PrecRound_eq_liftVal₀`, `sqrt3PrecRound_eq_liftVal₀`, `sqrt5PrecRound_eq_liftVal₀` (from the square-root lift at the exact floats, `toVal_two`, `toVal_ofAzNat_ofNat`), `sqrt2Over2PrecRound_eq_liftVal₀`, `sqrt3Over3PrecRound_eq_liftVal₀`, `sqrt5Over5PrecRound_eq_liftVal₀` (from the reciprocal-square-root lift, `inv_sqrt_eq`). For `φ`: `phiApprox_spec`/`phiApprox_encloses` (width `≤ 2^(1 − w)`), `irrational_phi`, `phiApprox_isSome_exists` (the Ziv certificate; the loop is in `Phi`).; `cbrt2PrecRound_eq_liftVal₀` (`= liftVal₀ (some (realCbrt 2))`, from the cube-root lift).

<a id="equiv-405"></a>
### `Phi`

**The golden ratio** `φ = (1 + √5)/2`: `phiPrecRound p mode`, `phi p` — the certified Ziv loop (`zivLoopCertified`, no fuel) over `phiApprox` of `Constants`, certified by `irrational_phi`; `(nan, .eq)` at precision `0`. (Previously fuel-based with an ad hoc boundary-distance bound `phiApprox_possible`, replaced 2026-10-25.)

<a id="equiv-406"></a>
### `Equiv/ProuhetThueMorse`

The real number `prouhetThueMorseConstant := ∑' n, tₙ / 2^(n+1)` and `prouhetThueMorsePrecRound_eq_liftVal₀`. The sequence: `prouhetThueMorseSeq_pow_mul_add` (`t (2^k a + b) = t a xor t b` for `b < 2^k`), `t (2^k) = 1`, `t (3·2^k) = 0`. The words: `ptmWord k` (`T₀ = 0`, `T_(k+1) = T_k ∥ ¬T_k`) is the integer of the first `2^k` terms (`ptmWord_eq_sum`) and `ptmWord 6` is the literal word by `decide`; `toNat_prouhetThueMorseLimb`, `toNat_prouhetThueMorseLimbs` (the integer of the first `64N` bits, via `toNatLimbsList_ofFn` and the regrouping `sum_limbs_eq`). The real: `sum_ptmTerm` (the partial sum is that integer over `2^K`), `tail_bounds` (the tail lies strictly between `0` and `2^-K`), hence `1/4 < τ < 1/2`; the rounding assembles as for the square root from `roundFromFloor_spec` and `normalizeCarry_spec`.

<a id="equiv-407"></a>
### `Equiv/PrimeConstant`

The real number `primeConstantReal := ∑' n, [n prime] / 2^n` and `primeConstantPrecRound_eq_liftVal₀`. `toNat_wordOfBits` (a word assembled bit by bit is `Σ [f l] 2^l`, with the no-overflow invariant), `sum_mul_pow_regroup` (the limbs regroup into one sum over bit positions), `toNat_primeConstantLimbs` (the integer of the first `64 N` bits is `Σ_{n ≤ 64N} [n prime] 2^(64N − n)`, by `primeSieve_testBit_iff` and `Finset.sum_range_reflect`); `sum_pcTerm`, `tail_bounds'` (the tail lies strictly between `0` and `2^-E` by `Nat.exists_infinite_primes` and the composite `4(E+1)`), `1/4 < ρ < 1/2`, and the rounding assembly shared with the Prouhet–Thue–Morse constant.

<a id="equiv-408"></a>
### `Equiv/Sum`

`sumPrecRound_eq` (`sumPrecRound xs p mode = roundVal p mode (Spec.sum xs)`, where `Spec.sum` folds `Spec.add` over the values from `0`, so a `NaN` or an `∞ + (−∞)` anywhere gives `NaN`), through `Spec.sum_eq` (the four-way case form), the exactness of `exactAdd`/`exactSum` (`exactSumPrec` holds the sum: integers at the common scale, bounded by the span), `splitWindow_spec` (the window and the rest, whose exponents lie more than `W` below the maximum), `tailBound_spec` (`|ΣR| < T`), `signSum_eq` and `sumFinite_eq` (induction on the fuel, which exceeds the length; in the main branch `floor_err_le` bounds the outward rounding of the ends by `2^(E+3−W)`, `boundary_dist` separates two `(p+1)`-bit floats of magnitude at least `2^(E−2)` by `2^(E−2−p)`, so the bracket holds at most one boundary, `setPrecRound_floor_spec` identifies it as the truncation of the upper end, and `roundVal_congr_of_no_boundary_Ioo` rounds the midpoints like the sum). `toVal_sumFloat64`: the correctly rounded `Float` sum `sumFloat64` (defined in `Sum`) is the binary64 rounding (`roundBinary64Val`) of the fold of `Spec.add` over the `Float`s' values.

<a id="equiv-409"></a>
### `Equiv/Product`

`productPrecRound_eq` (`productPrecRound xs p mode = roundVal p mode (Spec.product xs)`, where `Spec.product` folds `Spec.mul` over the values from `1`), through `Spec.product_eq` (the five-way case form: a `NaN`; a zero with an infinity; an infinity with the sign of the product; a zero; the real product), `realProd_spec` (the real product of finite nonzero floats is nonzero and its sign is `productSign`) and `realProd_eq` (it is the signed product of the cores on the summed scale that `roundScaled` rounds, by `AzNat.toNat_product` and `AzInt.toInt_sum`). Also the constructor forms of `isNaN`/`isInfinite`/`isZero`/`isNegative` as simp lemmas. `toVal_productFloat64`: the correctly rounded `Float` product `productFloat64` (defined in `Product`) is the binary64 rounding (`roundBinary64Val`) of the fold of `Spec.mul` over the `Float`s' values.

## AzPolynomial ↔ Polynomial R

<a id="equiv-410"></a>
### `Equiv/Kronecker`, `Equiv/KroneckerInt`

`mulKronecker_eq_mulBasecase`, `mulKroneckerNat_eq_mulBasecase`, `mulKroneckerInt_eq_mulBasecase` and the `toPoly_…` forms: Kronecker-substitution multiplication over `AzZMod m`, `AzNat`, `AzInt` agrees with basecase, hence with Mathlib (`kroneckerWidth_spec`, `kronecker_width_bound`; for `AzInt`: `signedPoly`, `kroneckerPackInt_toInt`, `sum_div_pow_mod`)

<a id="equiv-411"></a>
### `Equiv/GcdTower`

`map_toPoly_ngcdPoly`: UFD-generic one-level correctness of the tower gcd — under a bridge package (`ρ : D →+* M` injective, divisibility-reflecting, with `ρ ∘ ngcd = gcd`), `(toPoly (ngcdPoly P Q)).map ρ` is Mathlib's normalized `M[X]` gcd. Bundled as `NormalizedGcdBridge` with the induction step `NormalizedGcdBridge.step` (surjective bridge `D → M` ⟹ bridge `AzPolynomial D → M[X]`). Generalizes `Equiv/GcdInt`'s ℤ/ℚ argument to `M`/`Frac(M)`. Also `contentGen_mul` (bundled `NormalizedGcdBridge.contentGen_mul'`): the concrete content fold is **multiplicative** (`contentGen (p·q) = contentGen p · contentGen q`), the multivariate Gauss core, via `map_contentGen` + Mathlib `Polynomial.content_mul` over the `NormalizedGCDMonoid` model.

## AzMvPolynomial ↔ MvPolynomial σ R

<a id="equiv-412"></a>
### `Equiv/Gcd`

- Correctness of `AzMvPolynomial.gcd`: divisibility characterization in the computable ring (`gcd_dvd_left`/`gcd_dvd_right`/`dvd_gcd`) and in `MvPolynomial (Fin n) ℤ` (`toMvPoly_gcd_dvd_left`/`toMvPoly_gcd_dvd_right`/`dvd_toMvPoly_gcd`, instance-free), plus the normalized equality in the nested model `Polynomial^n ℤ` (`towerBridge_toNested_gcd`).
- Assembled from the bridge tower (`towerBridge` = iterated `NormalizedGcdBridge.step` from the `AzInt → ℤ` base) and the boundary identification `toNested`/`ofNested` = `nestedRingEquiv` (with round trips and `toNested_dvd_iff`).
- Also: gcd laws (`gcd_comm`/`gcd_assoc`/`gcd_zero_right`/`gcd_zero_left`/`gcd_self`, the latter three = `normalized`), `content`/`primitivePart` correctness (`towerBridge_toNested_content` = `Polynomial.content`, `towerBridge_toNested_primitivePart` = `Polynomial.primPart`, exact decomposition `toNested_content_mul_primitivePart`), predicate specs (`isPrimitive_iff` = `Polynomial.IsPrimitive`; `coprime_iff` = `gcd P Q` is a **unit over `ℚ[x⃗]`** — the content-cleared / fraction-field coprimality, with `coprime_of_isRelPrime` the easy `IsRelPrime → coprime` direction; `coprime_toAzMvPolynomial` — lifting a univariate polynomial via a variable does not affect coprimality, the full Bool equality, forward via `IsCoprime.map` and reverse via the Gauss-free structural `AzPolynomial.coprime_iff_gcd_isConstant` (`coprime ⟺ gcd is a nonzero constant`) + `lift(gcd) ∣ gcd(lifts)` + total-degree monotonicity), the canonical pair `gcdGcdFreePart_spec` (`(g, P/g)` with `g·(P/g) = P` unconditionally), and squarefreeness (`isSquarefree_iff` = the gradient gcd is a unit over `ℚ[x⃗]`; the Gauss-free intrinsic half `isSquarefree_of_squarefree`: `Squarefree` of the `ℚ[x⃗]`-image ⟹ `isSquarefree`, via the char-0 gradient lemmas `MvPolynomial.totalDegree_pderiv_lt`/`totalDegree_eq_zero_of_forall_pderiv_eq_zero`/`sq_dvd_of_prime_dvd_pderiv`; the reverse intrinsic direction deferred like `coprime`'s full `IsRelPrime`).

## AzVector ↔ (Fin n → R)

<a id="equiv-413"></a>
### `Equiv/DotSignInt`

`AzInt.dotSign_eq` (`dotSign v w = compare (∑ i, vᵢ wᵢ) 0` over the integer values) and `AzInt.dotSign_eq_compare_dot` (`= compare (v.dot w).toInt 0`): `splitTerms_spec` (the dot product is `P − N` for the sums of the positive and negative magnitudes, all pairs positive), `sum_mag_lt`/`two_pow_le_sum_mag` (the interval screen's two bounds, via `List.sum_le_length_nsmul` and the largest term), `sum_extractMax` (removing the largest pair only reorders), `compareSumsGeneral_eq` (the set-aside term decided through `AzNat.compareProduct_eq`, with `compare a (c − b) = compare (a + b) c`) and `compareSums_eq`.

<a id="equiv-414"></a>
### `Equiv/DotSignRat`

`AzRat.dotSign_eq` (`dotSign v w = compare (∑ i, vᵢ wᵢ) 0` over the rational values) and `AzRat.dotSign_eq_compare_dot` (`= compare (toRat (v.dot w)) 0`): the `AddMonoid` of unreduced fractions `Frac` with `Frac.val_sum` (the value map is additive when denominators are nonzero, so the balanced sum of a side is its sum of values), the interval bounds `Term.val_lt`/`Term.two_zpow_le_val` (`2^(e−2) ≤ value < 2^(e+2)` with `zpow`), `sum_val_lt`/`two_zpow_le_sum_val`, `compare_div_nat`, `compareSumsGeneral_eq`, `compareSums_eq` (the one-each case through `compareProductsMag_eq`) and `splitTerms_spec`.

## AzMatrix ↔ Matrix (Fin m) (Fin n) R

<a id="equiv-415"></a>
### `Equiv/Bareiss`

**BPR equation (8.5)** `b_{i,j}^{(k)} = (∏ pivots) · g_{i,j}^{(k)}` — `bareissMinor_eq_prod_pivots_times_gaussSteps`. Proven under strict-nonzero-pivot hypothesis via the Gauss-block correspondence `gaussSteps_bareissBlock_toFn` + `det_gaussSteps` + `gaussSteps_blockTriangular` + `Matrix.det_of_upperTriangular`. **BPR Proposition 8.20** (Sylvester-Bareiss recurrence) `b_{i,j}^{(k+2)} · b_{k+1,k+1}^{(k)} = b_{k+2,k+2}^{(k+1)} · b_{i,j}^{(k+1)} − b_{i,k+2}^{(k+1)} · b_{k+2,j}^{(k+1)}` — `bareissMinor_recurrence`.

## AzFormula (AzFieldAtom) ↔ Formula (FieldAtom)

<a id="equiv-416"></a>
### `Equiv/Prenex`

Generic `AtomRealization` typeclass and `gRealization` semantics. `eliminateImplies`, `toNNF`, rename-by-equiv, and `toPrenexNNF` all preserve `gRealization`. `AtomRealization` instance for `AzFieldAtom` (interpret, neg, rename, invariance). Bridge `gRealization = azRealization`. Variable freshness (`freshIndexedVars_fresh/nodup`, `allVarsOf_rename_embed_bound`). Commutation of `azFormulaToFieldFormula` with rename. **Syntactic correctness: `IsPrenex (toPrenex Φ)`** — the pipeline always produces a formula in prenex normal form (`toPrenexNNF_properties` combines quantifier depth preservation, fresh variable consumption, and prenex output in one induction). **Semantic correctness: `azRealization (toPrenex Φ) = (· ∘ embed) ⁻¹' azRealization Φ`** — the full pipeline (NNF → embed → prenex) is semantics-preserving. Auxiliary: `rename_isNNF`, `rename_freshVarsNeeded`, `mergePrenex_fst_quantifierDepth`. Zero `sorry`.
