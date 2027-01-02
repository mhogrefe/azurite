# Note for Malachite: the series and the rising product of the gamma functions

Azurite's functions for Γ, ln Γ, ψ, and B are faster now, through three changes, and all of it is proven correct. The first change is your own idea, used in more places. The second is related to something you tried in November, but it isn't the same. The timings are Azurite's, on a busy machine, so they are rough; nothing was measured in Malachite.

**1. Fewer bits for the smaller terms of the series.** Your loops for `glaisher_kinkelin_constant` and `barnes_g` do this. `stirling_mu_approx`, `stirling_mu_encl`, and `digamma_stirling_encl` don't yet. Azurite now does it in all of its asymptotic series (`altSumLoop` in `AzBigExpFloat/LnGammaBracket.lean`, proofs in `Equiv/AltSeries.lean`). The rule is simple, and no estimate of the next term is needed:

- If the computed term k is less than 2^-e, then term k + 1, and the power of 1/y in it, are found at precision V + 8 - e, where V is the working precision. Azurite never goes below floor(log2(V)) + 32 bits.
- The factor 1/y^2 is rounded to the same precision before it is multiplied.

This is valid because the terms decrease: with your a_k, (2π)^2 * a_(k+1) <= 2k(2k - 1) * a_k, since ζ(2k + 2) <= ζ(2k). So the terms of Stirling's series decrease while k <= πy. For ψ, 2k(2k - 1) becomes 2k(2k + 1). For ψ^(n), it is enough that 2k + n + 1 <= 6y.

The power of 1/y loses relative precision from step to step. But its relative error matters only after it is multiplied by a term, and that product stays as small as if every step had precision V. In `stirling_mu_approx`, this means that a count `k` in a `Rel` refers to the precision of that step, so it has to be converted when the precision goes down. In an enclosure nothing has to be converted.

The series alone went from 1.9 to 1.2 ms at 1024 bits, and from 45 to 18 ms at 4096. Below about 250 bits there was no gain.

**2. The rising product in pairs, and then in groups.** The comment on `rising_rel` says that blocks, as polynomials in x, were slower up to 2000 bits. It helps to take the factors in pairs first. Let P = x(x + 1)...(x + n - 1) and z = x(x + n - 1). Then

(x + j)(x + n - 1 - j) = z + c_j, where c_j = j(n - 1 - j).

Every pair has the same z, and c_j is an integer less than n^2/4. So:

- This alone halves the number of long multiplications.
- The product of m of the factors z + c_j is a polynomial of degree m in z, with leading coefficient 1 and short integer coefficients. So a block of degree m covers 2m factors of P, not m.
- After z, z^2, ..., z^m have been found once, a block takes one multiplication of two long numbers, and m - 1 of a long number by a short one.
- There are about m + n/(2m) long multiplications, in place of n.
- If n is odd, the middle factor x + (n - 1)/2 is left over, and is multiplied separately.

All the terms are positive, so the relative errors don't accumulate in the sums: if two positive terms have counts k_1 and k_2, their sum has the count max(k_1, k_2), and one more for the rounding.

Milliseconds for the product alone, with enclosures in both versions. The row for m = 1 uses the pairs without blocks:

| | 94 bits, n = 32 | 294 bits, n = 128 | 1070 bits, n = 512 | 4150 bits, n = 2048 |
|---|---|---|---|---|
| one factor at a time | 0.10 | 0.51 | 4.3 | 100 |
| m = 1 | 0.07 | 0.34 | 2.6 | 54 |
| m = 2 | 0.06 | 0.30 | 2.1 | 37 |
| m = 4 | 0.06 | 0.29 | 1.9 | 28 |
| m = 8 | 0.08 | 0.30 | 1.8 | 22 |
| m = 16 | 0.08 | 0.34 | 2.0 | 21 |

Azurite uses m = 4 below 600 bits, 8 below 3000, and 16 from there on, but at most 2^floor(log2(n)/2). Your additions and short multiplications have less overhead than Azurite's, so the best values may differ. The argument here had full precision. We didn't try this for an argument much shorter than the working precision, which was a bad case for your blocks. The code is `risingEncl` in `AzBigExpFloat/LnGammaBracket.lean`, and the proof is in `Equiv/RisingEncl.lean`.

**3. The threshold.** With a cheaper product, a larger shift pays. You already let c grow with w in `ln_gamma_shift_threshold`; Azurite's threshold stayed a fixed fraction of w until now. If you take the second change, it is worth measuring c again. In Azurite, where the threshold T is a power of 2, ln Γ(1/3) took:

| w | T = w/4 | T = w/2 | T = w |
|---|---|---|---|
| 1000 | 7.0 | 5.5 | 6.4 |
| 2040 | 34 | 21 | 22 |
| 4090 | 210 | 110 | 95 |

Three things to keep in mind:

- Azurite computes the tangent numbers anew in every call. You keep them for each thread, so for you a larger shift saves less after the first call.
- ψ gains less from a larger shift, because its shift takes divisions. For ψ(1/3), T = w/2 in place of w/4 made no difference at w = 1000, and was 1.2 times as fast at 2040 and 1.5 times at 4090; for ln Γ the factors are 1.3, 1.6, and 1.9. You use the same threshold for both, so it may be worth a separate c.
- For ψ'' a larger shift was never clearly better, up to 7000 bits.

**4. All together.** Milliseconds before and after the three changes:

| | 1000 bits | 4000 bits |
|---|---|---|
| ln Γ(1/3) | 8.5 → 5.6 | 242 → 102 |
| B(1/3, 5/2) | 21 → 13 | 454 → 183 |
| ψ(1/3) | 8.1 → 7.2 | 227 → 148 |

**5. Comments to update.** The comment on `ln_gamma_shift_threshold` says that Azurite's threshold is the power of 2 in (w/4, w/2]. For ln Γ, Γ, ψ, B, and Pochhammer's symbol it is now given by `gammaShiftExp`, and can be as large as w; only the polygamma functions and the complex functions still use `lnGammaShiftExp`. The comment on `shift_product_encl` says that Azurite treats an x with few bits differently. It now uses the product by pairs there too (`barnesProdNum`), following your note about the Barnes G-function. All four suggestions in that note are in Azurite now. Thank you!
