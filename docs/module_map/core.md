# Module map details: Core data structures

The full entries behind the one-line rows of [`module_map.md`](../module_map.md).

<a id="core-1"></a>
### `AzBigExpFloat/Agm`

**The arithmetic–geometric mean** `agmPrecRound x y p mode`, `agm x y p` (MCA §4.8): an interval iteration at working precision `w` (`AgmBounds`, `agmStep` rounds lower bounds down and upper bounds up, so `aLo ≤ a_n ≤ aHi`, `bLo ≤ b_n ≤ bHi`; also the rounded-down point iteration `agmStepLo`/`agmIterLoN` on a single pair, used by `AzBigExpFloat/LnBracket`), the bracket `bLo ≤ AGM ≤ aHi` after `≥ 1` steps (`agmApprox`, stopping test `agmConverged` for speed only), the backed Ziv loop (`agmFuel p` = four doublings from `p + 64`, then the certified loop), special values (`NaN` for negatives and `AGM(∞, 0)`, `0` for a zero argument, `∞` for an infinite one, `AGM(x, x) = x` exactly). Two more variants share the engine (`agmApproxFrom` from any initial enclosure, rationals seeded by `ratBounds q w = (⌊q⌋_w, ⌈q⌉_w)`): `agmRatPrecRound q₁ q₂` (two `AzRat`s; `q₁ = q₂` is exact `ofAzRatRound`) and `agmFloatRatPrecRound x q` (`AzBigExpFloat` and `AzRat`; the exact case `x = q` is detected by the correctly rounded `x − q` at one bit, no materialization of `x` as a rational). Tests: `AzBigExpFloat/Tests/Agm`. **2026-12-02, fuel-free**: the bracket is in `AzBigExpFloat/AgmBracket` (enclosure proofs in `AzBigExpFloat/Equiv/AgmBracket`, the former `Equiv/Agm`); `AzBigExpFloat/Agm` has `agmPrecRound`, `agmRatPrecRound`, `agmFloatRatPrecRound` (and `agm`, `agmRat`, `agmFloatRat`) with `zivLoopBacked` in the last branch: the AGM of two distinct positive rationals is irrational (`Azurite.Schneider.irrational_AGM`, `Theory/Schneider`), so the loop has a termination certificate from the negated branch conditions (`AzBigExpFloat/Equiv/AgmCertificate`: `agm_vals`, `agmApprox_cert`, `agmRatApprox_cert`, `agmFloatRatApprox_cert`) and the functions are correctly rounded unconditionally (`AzBigExpFloat/Equiv/Agm`: **`agmPrecRound_eq_liftVal₂`**, **`agmRatPrecRound_eq_liftVal₀`**, **`agmFloatRatPrecRound_eq_roundVal`**). The variants with explicit fuel (`…PrecRoundFuel`), their `ZivSpec`s (`Equiv/AgmSpec`) and the `…_eq_or` statements are removed. The run time is that of the fuel loop (the certified loop only runs if the fuel is exhausted), UNTIMED.

<a id="core-2"></a>
### `AzBigExpFloat/Equiv/Agm`

`Spec.agm` (extended-real specification) with its special-value lemmas; directed-rounding facts `roundVal_floor_spec`/`roundVal_ceiling_spec` and the operation versions (`addFloor_spec`, `mulCeiling_spec`, `sqrtFloor_spec`, …); the enclosure invariant `Encloses` preserved by `agmStep` (monotonicity of the AGM step) and `agmIter`; `agmApprox_spec` (strict lower end via `agmB_lt_AGM`); the main theorem `agmPrecRound_eq_or`: `agmPrecRound x y p mode = liftVal₂ Spec.agm x y p mode ∨ = (nan, .eq)`; for the variants `agmRatPrecRound_eq_or` (against `liftVal₀ (Spec.agm q₁ q₂)`) and `agmFloatRatPrecRound_eq_or` (against `roundVal p mode (x.toVal.bind fun a => Spec.agm a q)`), via `ratBounds_spec`, `agmApproxFrom_spec`, `azRat_lt_zero_iff`/`azRat_eq_zero_iff` (from `AzRat.cmp_eq_compare`, `toRat_injective`), `isZero_iff_toVal` and `subRat_isZero_iff` (`subRatPrecRound x q 1 .Floor` is zero iff `x = q`, by `eq_zero_of_roundFloor_eq_zero`). `AzBigExpFloat/Equiv/Ziv` gains `zivLoop_eq_of_ne_nan` (the fuel loop is correct whenever it does not give up).

<a id="core-3"></a>
### `AzBigExpFloat/GaussConstant`

**Gauss's constant** `G = 1/AGM(1, √2) = Γ(1/4)²/(2π)^(3/2)`: `gaussConstantPrecRound p mode`, `gaussConstant p`. The AGM engine of `AzBigExpFloat/Agm` seeded with `one` and the floor/ceiling of `√2` at the working precision (`sqrt2PrecRound`); the bracket is `⌊1/aHi⌋_w ≤ G ≤ ⌈1/bLo⌉_w` (`gaussApprox`); Ziv's loop with fuel `agmFuel p` (`G` is transcendental by Chudnovsky's algebraic independence of `π` and `Γ(1/4)`, the CM case of the general AGM theorem — at first not formalized, so the original spec was "correctly rounded or `NaN`"; superseded, see the end of this paragraph). Tests: `AzBigExpFloat/Tests/GaussConstant`. **Since 2026-11-19 free of fuel** (`zivLoopBacked`, `gaussApprox_cert`): `gaussConstantPrecRound_eq_liftVal₀`.

<a id="core-4"></a>
### `AzBigExpFloat/Equiv/GaussConstant`

`gaussConstantPrecRound_eq_liftVal₀` (`= liftVal₀ (1/AGM(1, √2))`, never `NaN`), via `gaussApprox_spec` (enclosure + the lower end strictly below `G`, from the new `AGM_lt_agmA`) and the invariant `LowerGeOne` (lower bounds stay `≥ 1`, so `1/bLo` is finite); directed-rounding helpers `roundVal_floor_ge`, `addFloor_ge`, `mulFloor_ge`, `sqrtFloor_ge`, `divFloor_spec`, `divCeiling_spec`; `gaussConstant_eq_ellipticK : 1/AGM(1, √2) = √2 K(1/√2)/π`.

<a id="core-5"></a>
### `AzBigExpFloat/Gelfond`

**Gelfond's constant `e^π`**: `gelfondPrecRound p mode`, `gelfond p`. `gelfondBracket w = expOfBracket (piBracket w) w` (`AzBigExpFloat/ExpApprox`); Ziv's loop with fuel `gelfondFuel p = zivFuel (16 (p + 64))` — the termination certificate would need the irrationality of `e^π` (Gelfond's theorem, not in Mathlib; see the pending-irrationality ledger in `docs/azfloat_plan.md`). `(nan, .eq)` at precision `0`. Tests: `AzBigExpFloat/Tests/Gelfond`. **Since 2026-11-19 free of fuel** (`irrational_exp_pi`, `zivLoopBacked`): `gelfondPrecRound_eq_liftVal₀`.

<a id="core-6"></a>
### `AzBigExpFloat/GelfondSchneider`

**The Gelfond–Schneider constant `2^√2`**: `gelfondSchneiderPrecRound p mode`, `gelfondSchneider p`. `sqrt2Ln2Bracket w` = the floats below and above `√2` times the ends of `ln2Bracket w` (directed products), `gelfondSchneiderBracket = expOfBracket` of it; Ziv's loop with fuel `gelfondSchneiderFuel p = zivFuel (16 (p + 64))` — the termination certificate would need the irrationality of `2^√2` (the Gelfond–Schneider theorem, not in Mathlib; pending-irrationality ledger). `(nan, .eq)` at precision `0`. Tests: `AzBigExpFloat/Tests/GelfondSchneider`. **Since 2026-11-19 free of fuel** (`irrational_two_rpow_sqrt_two`): `gelfondSchneiderPrecRound_eq_liftVal₀`.

<a id="core-7"></a>
### `AzBigExpFloat/Equiv/GelfondSchneider`

`sqrt2Ln2Bracket_spec` (strict enclosure of width `≤ 1`: the float below `√2` is rational, `irrational_sqrt_two`), `gelfondSchneiderBracket_spec` (`expOfBracket_spec`, `two_rpow_eq_exp`), `gelfondSchneiderApprox_spec`, **`gelfondSchneiderPrecRound_eq_or`** (`= liftVal₀ (some (2^√2))` or `(nan, .eq)`).

<a id="core-8"></a>
### `AzBigExpFloat/Ramanujan`

**Ramanujan's constant `e^(π √163)`**: `ramanujanPrecRound p mode`, `ramanujan p`. `piSqrt163Bracket w` = the `π` bracket times `sqrtBracket` at the exact float `163` (directed products), `ramanujanBracket = expOfBracket` of it; Ziv's loop with fuel `ramanujanFuel p` (irrationality pending: Gelfond–Schneider). The constant is within `7.5 · 10^(−13)` of `640320³ + 744`, so the first Ziv level succeeds only from precision about `100` on. `(nan, .eq)` at precision `0`. Tests: `AzBigExpFloat/Tests/Ramanujan`. **Since 2026-11-19 free of fuel** (`irrational_exp_pi_sqrt`): `ramanujanPrecRound_eq_liftVal₀`.

<a id="core-9"></a>
### `AzBigExpFloat/DottieBracket`

**The bracket of the Dottie number**: `dottieMvt n W` (`[n − δ, n + δ]`, `δ ≥ \|n − cos n\|` from `cosBracket`), the unverified Newton candidate (`dottieNewtonStep`, `dottieRefine`, `dottieCandidate`), the contracting fallback `x ← cos x` (`dottieIterStep`, `dottieIter`), `dottieClamp`, `dottieBracket`, `dottieApprox`.

<a id="core-10"></a>
### `AzBigExpFloat/EulerGamma`

- **Euler's constant `γ`**: `eulerGammaPrecRound p mode`, `eulerGamma p`. **Sweeney's method**: `γ = ∑_{k≥0} (−1)^k n^(k+1)/((k+1)(k+1)!) − ln n − E₁(n)` with `0 ≤ E₁(n) ≤ e^(−n)/n` (`Theory/Transcendental/EulerGamma`); at working precision `w`, `n = eulerGammaArg w = nextSmooth (eulerGammaN w)`, the least integer with no prime factor above `7` from `eulerGammaN w = ⌊7(w+5)/10⌋ + 1` on (so `E₁(n) ≤ 2^(−w−5)`), `N = eulerGammaTermsOf n = 37⌈n/10⌉ − 1` terms (tail `≤ 2^(−w−8)`); the partial sum enclosed by the **truncated backward recurrence** `AzInt.sweeneyHornerEncl` (`AzInt/SweeneyHorner`) at `V = eulerGammaWork w n = w + 16 + ⌊13n/9⌋ + 2⌊lg n⌋` bits with long blocks of `eulerGammaBlockBits V` bits, its two fractions turned into floats by `fracFloor`/`fracCeil` at `k = eulerGammaBits w n` bits; `ln n` by `lnNatBracket` (`lnSmoothBracket` of `AzBigExpFloat/LnSmooth` for such `n`, else `lnBracketOf` = `lnBracket` with the float's own exponent); `eulerGammaBracket w = eulerGammaBracketAt w (eulerGammaArg w) = [⌊⌊S_lo − L_hi⌋ − 2^(−w−4)⌋, ⌈⌈S_hi + 2^(−w−4)⌉ − L_lo⌉]`.
- Ziv's loop from `max (p + 16) 64` bits with fuel `eulerGammaFuel p = zivFuel (16 (p + 64))` — the termination certificate would need the irrationality of `γ`, an open problem.
- `(nan, .eq)` at precision `0`. 2026-11-17: 2.7–5× faster than the exact binary splitting it replaced (0.10 ms at 53 bits, 1.48 ms at 1000, 212 ms at 20000).
- The alternative of Brent–McMillan waits for the theory of `I₀`, `K₀` (DLMF Chapter 10).
- Tests: `AzBigExpFloat/Tests/EulerGamma`. Benchmark: `az_float_euler_gamma`.

<a id="core-11"></a>
### `AzBigExpFloat/LnSmooth`

**`ln` of an integer with no prime factor above `7`**: `lnSmoothBracket a b c d k` encloses `ln (2^a 3^b 5^c 7^d)` as an integer combination of four `atanh` series, `ln 2 = 2(72 A₂₅₁ + 27 A₄₄₉ − 19 A₄₈₀₁ + 31 A₈₇₄₉)`, `ln 3 = 2(114, 43, −30, 49)`, `ln 5 = 2(167, 63, −44, 72)`, `ln 7 = 2(202, 76, −53, 87)` with `A_x = atanh(1/x)` (`(x+1)/(x−1)` is `252/250`, `450/448`, `4802/4800`, `8750/8748`; exponent matrix of determinant `±1`); `atanhInvBracket q k` (one series: `AzNat.atanhNumDen`, `seriesBracket`, tail `2^(−k−5)`, `atanhInvTerms`), working at `k + ⌊lg ∑K⌋ + 8` bits; `divOut`, `smoothExps`, `isSmooth`, `nextSmooth` (least such integer `≥ n`). About the cost of `ln2Bracket`; `0.19` ms at 1000 bits and `10.6` ms at 20000 against `0.56` and `48.6` for the general `lnBracket`. Proofs (`AzBigExpFloat/Equiv/LnSmooth`): `atanhInvBracket_spec`, `two_mul_atanhInv_251/449/4801/8749`, `smooth_log_eq`, **`lnSmoothBracket_spec`** (validity; no width bound), `le_nextSmooth`. Tests: `AzBigExpFloat/Tests/LnSmooth`. Used by Euler's constant.

<a id="core-12"></a>
### `AzBigExpFloat/LnGamma`

- **`ln Γ(x)` for `x > 0`** (DLMF §5.2, §5.11): `lnGammaPrecRound x p mode`, `lnGamma x`.
- Bracket `lnGammaBracket x e w` (`AzBigExpFloat/LnGammaBracket`): shift `δ = lnGammaShift x e L` to `y = x + δ ≥ 2^L` (`w/4 < 2^L ≤ w`, `gammaShiftExp 8192`, 2027-01-02), `ln Γ(x) = ln Γ(y) − ln P`, `P = x(x+1)⋯(x+δ−1)` (`risingEncl`: pairs of factors `z + c` with one `z`, in groups, 2027-01-01; `½ ln 2π − ln P = ½ ln (2π/P²)` shares one `lnOfEncl`), and Stirling `ln Γ(y) = (y − ½) ln y − y + ½ ln 2π + ∑ (−1)^(k+1) a_k/y^(2k−1) + r` with `a_k = T_k/((2k−1)(4^(2k) − 2^(2k)))` from `AzNat.tangentNumbers` (`stirlingTermEncl`); `stirlingSumLoop` adds terms until one is below `2^(−w−16)` or the table (`lnGammaTerms`) ends, and that term bounds the remainder on its side — valid at any stopping index. All on `Encl` at `V = w + 2L + 8 + 2⌊lg w⌋` bits. Special values: `0` at `x = 1, 2`; `+∞` at `0` and `+∞`; `NaN` for `x < 0`. Ziv loop with fuel (`lnGammaFuel = 10` doublings) from `max 64 (p + 32 + lnGammaCancelBits)` (the bits lost near the zeros `1`, `2`). Proofs: `Theory/Transcendental/LogGammaStirling` (`stirlingCoeffT`, `bernoulli_div_eq_stirlingCoeffT`, **`stirlingMu_eq_sum_add`**: remainder between `0` and the first omitted term, from `DLMF.dlmf_5_11_ii_real`), `AzBigExpFloat/Equiv/LnGammaBracket` (`risingEncl_spec`, `stirlingTermEncl_spec`, `stirlingSumLoop_spec`, `lnGammaStirlingEncl_spec`, **`lnGammaBracket_spec`** — for every `e`, `w ≥ 64`; no width bound), `AzBigExpFloat/Equiv/LnGamma` (`Spec.lnGamma`, `lnGammaApprox_spec`, **`lnGammaPrecRound_eq_or`**: correctly rounded or `(nan, .eq)`). Tests: `AzBigExpFloat/Tests/LnGamma`. Benchmark: `az_float_ln_gamma` — 0.37 ms at 53 bits, 0.8–1.0 ms at 200, 9 ms at 1000, 60 ms at 2000 for `x` of order 1 (the tangent table is 60 % of it at 2000 bits); 0.22–0.26 ms at 53 bits for large `x`. **2026-11-19**: `lnGammaPrecRoundFuel` (explicit fuel; a certified loop at the integers `n ≥ 3`, `lnGammaPrecRound_eq_of_isInteger`), `lnGammaPrecRoundFuel_zivSpec`; `lnGammaApproxOf`, `lnGammaApprox` are now in `AzBigExpFloat/LnGammaBracket`.

<a id="core-13"></a>
### `AzBigExpFloat/LnGammaRat`

**`ln Γ(q)` for an `AzRat` `q > 0`**: `lnGammaRatPrecRound q p mode`, `lnGammaRat q p`. `lnGammaRatBracket q w` = `lnGammaBracketEncl` (the float bracket, generalised to an enclosure of the argument with a positive lower end; `lnGammaBracket x e w` is its instance at `Encl.exact x`) on `lnGammaRatEncl q w`, the directed roundings of `q` at `w + 32` bits — exact for a dyadic `q`, so the results then equal the float function's. Special values: `0` at `q = 1, 2` (tested as `(q − 1).num = 0`, `(q − 1 − 1).num = 0`); `+∞` at `0`; `NaN` for `q < 0`. Ziv loop with fuel (`lnGammaFuel`) from `max 64 (p + 32 + lnGammaRatCancelBits q)` (bits lost near `1` and `2`, from the exact `q − 1`, `q − 2`). Proofs: `AzBigExpFloat/Equiv/LnGammaBracket` (**`lnGammaBracketEncl_spec`**), `AzBigExpFloat/Equiv/LnGamma` (`lnGammaApproxOf_spec`), `AzBigExpFloat/Equiv/LnGammaRat` (`lnGammaRatEncl_spec`, `lnGammaRatBracket_spec`, **`lnGammaRatPrecRound_eq_or`**: correctly rounded `Spec.lnGamma q` or `(nan, .eq)`). Tests: `AzBigExpFloat/Tests/LnGammaRat`. UNTIMED. **2026-11-19**: `lnGammaRatPrecRoundFuel` (certified at the integers `n ≥ 3`, `lnGammaRatPrecRound_eq_of_den_one`), `lnGammaRatPrecRoundFuel_zivSpec`; `lnGammaRatBracket`, `lnGammaRatApprox` are now in `AzBigExpFloat/LnGammaBracket`.

<a id="core-14"></a>
### `AzBigExpFloat/Gamma`

- **`Γ(x)` and `1/Γ(x)`** (DLMF §5.2, §5.5): `gammaPrecRound x p mode`, `gamma x`, `reciprocalGammaPrecRound x p mode`, `reciprocalGamma x`.
- Special values: `Γ(0) = Γ(+∞) = +∞`, `NaN` at the poles `−1, −2, …` and at `−∞`; `1/Γ = 0` at `0, −1, −2, …` and `+∞`, `NaN` at `−∞`.
- Positive integers `n ≤ gammaIntBound p = 8p + 2048` exactly: `Γ(n)` = the rounded `AzNat.factorial (n − 1)` (`.eq` when it fits), `1/Γ(n)` by one division (`gammaSmallInt`).
- Tiny arguments (`gammaTiny?`, `reciprocalGammaTiny?`): one `roundingPossible` test from `1/x − 2 < Γ(x) < 1/x` and `x < 1/Γ(x) < x + x²`, cost independent of the exponent.
- Otherwise a Ziv loop with fuel (`gammaFuel = 10`) on `gammaApprox` (`AzBigExpFloat/GammaBracket`): `x > 0`: `exp (± ln Γ(x))` with `lnGammaBracket` at `gammaLnBits e` extra bits (`gammaExpEncl`, `expOfBracket`); `x < 0`: reflection `Γ(x) Γ(1 − x) = π / sin (π x)` with `Γ(1 − x)` from `lnGammaBracketEncl` and `sin (π x) = (−1)^k sin (π (x − k))` for an integer `k` next to `x` (`gammaNearInt`, `gammaFracEncl`, `sinOfEncl`, `gammaSinEncl`: relative accuracy next to the poles); `gammaCore` returns the sign and a positive enclosure or `none`, `gammaStrict` makes it strict, and `none` becomes the dummy bracket `[−1, 1]`.
- No overflow (unbounded exponent). Proofs: `Theory/Transcendental/GammaNearZero` (`Gamma_lt_one_of_mem_Ioo`, **`gamma_near_zero`**, **`inv_gamma_near_zero`**), `AzBigExpFloat/Equiv/GammaBracket` (`zivLoop_eq_of_ne_nan_or_none`, `gammaExpEncl_spec`, `sinOfEncl_spec`, `gammaSinEncl_spec`, **`gammaCore_spec`**, `gammaApprox_valid_or_none`, `gammaTiny?_eq`, `reciprocalGammaTiny?_eq`), `AzBigExpFloat/Equiv/Gamma` (`Spec.gamma`, `Spec.reciprocalGamma`, **`gammaPrecRound_eq_or`**, **`reciprocalGammaPrecRound_eq_or`**: correctly rounded or `(nan, .eq)`).
- Tests: `AzBigExpFloat/Tests/Gamma`. Benchmark: `az_float_gamma` — `Γ ≈ ln Γ + exp`: 0.4–0.55 ms at 53 bits, 0.7–1.1 ms at 200, 6–9.5 ms at 1000, 59 ms at 2000; `x < 0` 10–25 % more, also next to a pole (`sinLostBits`); exact integers 0.01 ms.
- **No fuel at the quarter-integers** (2026-11-19): for `x = n/4` not an integer (`gammaSpecial`, `AzBigExpFloat/GammaBracket`) `Γ(x)` is irrational by Chudnovsky's theorem, the loop is `zivLoopCertified` with the certificate `gammaApprox_cert` (`AzBigExpFloat/Equiv/GammaCertificate`), and `Γ(1/4)` falls back to it if the AGM constant ever returns `NaN` (`nanOrElse`).
- **`gammaPrecRound_eq_of_special`**, **`reciprocalGammaPrecRound_eq_of_special`**: the correctly rounded value, unconditionally; `gammaSpecial_iff`.
- **2026-11-19 (second round)**: `reciprocalGammaPrecRoundFuel` (certified at the integers beyond the factorial bound, `1/(n − 1)!` not dyadic: `gammaApprox_cert_int_recip`, `not_isDyadic_inv_factorial`), `reciprocalGammaPrecRoundFuel_zivSpec`, `reciprocalGammaPrecRound_eq_of_isInteger`.

<a id="core-15"></a>
### `AzBigExpFloat/GammaRat`

- **`Γ(q)` and `1/Γ(q)` for an `AzRat` `q`**: `gammaRatPrecRound q p mode`, `gammaRat q p`, `reciprocalGammaRatPrecRound q p mode`, `reciprocalGammaRat q p`.
- Special values as for the float functions (`Γ(0) = +∞`, `NaN` at the poles `den = 1`, `q < 0`; `1/Γ = 0` there); positive integers `n ≤ gammaIntBound p = 8p + 2048` by the exact factorial.
- General path: the pieces of `AzBigExpFloat/GammaBracket` (`gammaReflect`, `gammaSinOfFrac`, `gammaExpEncl`, `gammaApproxOf`) on enclosures of rationals — `lnGammaRatEncl q` or `lnGammaRatEncl (1 − q)` for the bracket of `ln Γ`, and `|q − k|` (exact rational, `k = q.round .Nearest`) for the sine (`gammaRatSinEncl`, `gammaRatCore`).
- Tiny arguments (`gammaRatIsTiny`): `gammaRatTiny?` rounds `−Γ(q) ∈ (−1/q, −1/q + 2)` and `reciprocalGammaRatTiny?` rounds `1/Γ(q) ∈ (q, q + q²)` from outward roundings of the rational ends; when that test fails (a rounding boundary within `2` of `1/q`) the loop starts `|e|` bits higher (`gammaRatStart`).
- Fuel `gammaFuel`. Proofs: `AzBigExpFloat/Equiv/GammaRat` (`gammaRatSinEncl_spec`, `gammaRatCore_spec`, `gammaRatTiny?_eq`, `reciprocalGammaRatTiny?_eq`, **`gammaRatPrecRound_eq_or`**, **`reciprocalGammaRatPrecRound_eq_or`**: the correctly rounded `Spec.gamma q` / `Spec.reciprocalGamma q`, or `(nan, .eq)`).
- Tests: `AzBigExpFloat/Tests/GammaRat`. Benchmark: column `GammaRat` of `az_float_gamma` — the same as the float functions (0.36–0.69 ms at 53 bits, 9.3–11 ms at 1000); `q = 1/(2^200 + 1)` at 53 bits 1.4 ms.
- **No fuel for the denominators `2, 3, 4, 6`** (2026-11-19): `gammaRatSpecial` (`AzBigExpFloat/GammaRatBracket`, which now holds `gammaRatExp`, `gammaRatSinEncl`, `gammaRatCore`, `gammaRatApprox`; proofs `AzBigExpFloat/Equiv/GammaRatBracket`), `gammaRatCertified` (`zivLoopCertified` with `gammaRatApprox_cert`), the constants `Γ(1/4)`, `Γ(1/3)` falling back to it.
- **`gammaRatPrecRound_eq_of_special`**, **`reciprocalGammaRatPrecRound_eq_of_special`**: the correctly rounded value, unconditionally; `gammaRatSpecial_iff`.
- **2026-11-19**: `gammaRatPrecRoundFuel`, `reciprocalGammaRatPrecRoundFuel` (certified loops at the integers beyond the factorial bound: `gammaRatPrecRound_eq_of_den_one`, `reciprocalGammaRatPrecRound_eq_of_den_one`), `gammaRatPrecRoundFuel_zivSpec`, `reciprocalGammaRatPrecRoundFuel_zivSpec`; `gammaRatSmallInt` is now in `AzBigExpFloat/GammaRatBracket`.
- **No fuel anywhere (2026-12-30)**: `Γ(q)` is irrational at every rational that is not an integer (`Azurite.irrational_gamma_rat`, `Theory/Transcendental/GammaRational`, vendored proof in `Theory/GammaValues/`), so the last branch of `gammaPrecRoundFuel`, `reciprocalGammaPrecRoundFuel`, `gammaRatPrecRoundFuel`, `reciprocalGammaRatPrecRoundFuel` is `zivLoopBacked` with the certificates `gammaApprox_cert_nonint`, `gammaRatApprox_cert_nonint` (`AzBigExpFloat/Equiv/GammaCertificate`; `irrational_gammaVal_rat`, `irrational_gammaVal_float`, `exists_rat_den_ne_one`, `toRat_den_ne_one`).  **`gammaPrecRoundFuel_eq`, `reciprocalGammaPrecRoundFuel_eq`, `gammaRatPrecRoundFuel_eq`, `reciprocalGammaRatPrecRoundFuel_eq`** (the correctly rounded value at every fuel; they replace the `…_eq_or_loop` theorems) and **`gammaPrecRound_eq`, `reciprocalGammaPrecRound_eq`, `gammaRatPrecRound_eq`, `reciprocalGammaRatPrecRound_eq`**; `gammaBacked_eq`, `gammaRatBacked_eq`, `gammaRatStart_pos`.  The `…_eq_or`, `…_eq_of_special`, `…_zivSpec` statements are kept (now consequences).  The closed forms for the denominators `2, 3, 4, 6` remain the fast path.

<a id="core-16"></a>
### `Theory/Transcendental/GelfondSchneider`

**The Gelfond–Schneider theorem for a quadratic exponent and rational values** (2026-11-19): `GelfondSchneider.Data` (a hypothetical pair `e^ℓ = a/d`, `e^{βℓ} = r/d`, `β² = uβ + v` irrational), `Data.false`, `not_rational_exp_pair`; **`irrational_exp_pi`**, **`irrational_two_rpow_sqrt_two`**, **`irrational_exp_pi_sqrt`**. Gelfond's method: `ℤ[β]` in coordinates (`zb`, `mul`, `pw`, `sz`, `nrm`, `one_le_norm_zb_mul`), the auxiliary function `F` (`iteratedDeriv_F`, `deriv_node`), Siegel's lemma (`exists_coeffs`), Schwarz's lemma for a derivative (`norm_iteratedDeriv_mul_le_of_zeros`, on `Theory/Feldman/Hermite`), `final_ineq`, `step_false`, Vandermonde (`coeffs_eq_zero`).

<a id="core-17"></a>
### `AzBigExpFloat/GelfondBracket`, `AzBigExpFloat/Equiv/GelfondBracket`

The brackets of `e^π`, `2^√2`, `e^(π √163)` (moved out of the three files) and their convergence: `expOfBracket_bracketConv`, `piBracket_A`, `sqrt2Ln2Bracket_A`, `piSqrt163Bracket_A`, `gelfondApprox_bracketConv`, `gelfondSchneiderApprox_bracketConv`, `ramanujanApprox_bracketConv`, and the Ziv certificates `gelfondApprox_cert`, `gelfondSchneiderApprox_cert`, `ramanujanApprox_cert`.

<a id="core-18"></a>
### `AzBigExpFloat/Equiv/AgmWidth`

**The width of the interval AGM** (2026-11-19): `LEncl.add'`, `lencl_sqrt`, `lencl_half`, `RelEnc`, `relEnc_agmStep`, `relEnc_agmIter`, `agmConverged_spec`, `agmEps`, **`agm_bracket_width`**, `tendsto_agmEps`, `agmApproxFrom_bracketConv`, `ratBounds_L`, `agmApprox_bracketConv`, `agmRatApprox_bracketConv`, `agmFloatRatApprox_bracketConv`.

<a id="core-19"></a>
### `AzBigExpFloat/Equiv/EnclConv`

**Convergent enclosures** (2026-11-19): `LConv b x` (relative widths → 0), closed under `const`, `nat`, `pi`, `mul`, `div`, `add`, `half`, `sqrt`, `cbrt` (`lencl_cbrt`), `agm`, `agmRaw` at precision `w + c`; `LConv.toA`, `LConv.ofA`; `LConv.lnGammaApproxOf_bracketConv`, `LConv.bracketConv`, `bracketConv_of_AEncl`.

<a id="core-20"></a>
### `AzBigExpFloat/AgmConstants`, `AzBigExpFloat/Equiv/AgmConstants`

The enclosures of `Γ(1/4)`, `Γ(1/3)`, Gauss's constant and the lemniscate constant (`Encl.sqrt`, `Encl.cbrt`, `Encl.agm`, `gammaOneQuarterEncl`, `gammaOneThirdEncl`, `gaussBracket`, `lemniscateBracket` and the `…Approx`), moved here from the files of the constants; their convergence (`gammaOneQuarterEncl_conv`, `gammaOneThirdEncl_conv`, `gaussBracket_conv`, `lemniscateBracket_conv`), **`irrational_gauss`**, **`irrational_lemniscate`** (`not_algOver_gauss`, from Chudnovsky's theorem) and the four Ziv certificates. `AzBigExpFloat/Equiv/GammaConstantsEncl`: the correctness of the `Γ` enclosures (the former first half of `Equiv/GammaConstants`). `AzBigExpFloat/Equiv/FloorGe`: `roundVal_floor_ge` and the directed quotients, out of `Equiv/GaussConstant`.

<a id="core-21"></a>
### `AzBigExpFloat/Equiv/LnGammaCertificate`

**Convergence of the brackets of `ln Γ`** (2026-11-19): `tendsto_lnW_add`, `lnGammaApproxOf_width`, `lnGammaApproxOf_bracketConv`, `lnGammaApprox_bracketConv`, `lnGammaRatApprox_bracketConv`; `irrational_log_gamma_nat` (`ln (n − 1)!`, `n ≥ 3`), `lnGammaInt_spec`, `lnGammaApprox_cert_int`, `lnGammaRatInt_spec`, `lnGammaRatApprox_cert_int`. The negative arguments are in `AzBigExpFloat/Equiv/LnGamma` (`lnAbsGammaReflect_width`, `lnAbsGammaReflect_conv`, `lnAbsGammaApprox_bracketConv`) and `AzBigExpFloat/Equiv/LnGammaRat`.

<a id="core-22"></a>
### `AzInt/Equiv/SweeneyHornerWidth`, `AzBigExpFloat/Equiv/LnSmoothWidth`, `AzBigExpFloat/Equiv/EulerGammaWidth`

**The bracket of Euler's constant converges** (2026-11-19). The radius of the truncated recurrence: `sweeneyRatio_zero_le_exp`, `sweeneyRatio_zero_mul_abs_partial_le`, `sweeneyU`, `SweeneyState.Rad` (`.apply`, `.mono`), `sweeneyTrim_rad`, `sweeneyFlush_rad`, `sweeneyApply_rad`, the two loops, **`sweeneyHorner_radius`**, `sweeneyHornerEncl_width`. The logarithm: `atanhInvBracket_width`, `AEncl.natMul`, **`lnSmoothBracket_width`**, `isSmooth_nextSmooth` (`divOut_spec`, `smoothExps_spec`, `isSmooth_spec`). Assembly: `lnNatBracket_width`, `exp_nat_le_two_pow`, `sweeneyU_eulerGamma_le`, **`eulerGammaBracket_width`** (`≤ 1000 · 2^(−w)`), `eulerGammaApprox_bracketConv`, `eulerGammaPrecRoundFuel_zivSpec` (`eulerGammaPrecRoundFuel` in `AzBigExpFloat/EulerGamma`).

<a id="core-23"></a>
### `AzBigExpFloat/Equiv/ZivSpec`

- **The specification of a fuel-bound Ziv loop** (2026-11-19): `BracketConv approx v` (the brackets enclose `v` from some level on, widths → 0), `BracketConv.exists_isSome`, `zivLoop_some_of_isSome`, `zivLoop_eventually_eq` (the fuel loop on a convergent bracket of a non-boundary value is correct for every large enough fuel), `IsDyadic`, `not_isDyadic_of_irrational`, `not_mem_floatSet_of_not_isDyadic`, and the structure **`ZivSpec val f D N`** (`sound`, `complete`, `dyadic`, `nondyadic`, `correct`; `ZivSpec.eq_of_univ`).
- Fuel convention: `zivDefaultFuel` (`AzBigExpFloat/Ziv`). First instance: **`gammaPrecRoundFuel_zivSpec`** (`AzBigExpFloat/Equiv/Gamma`; `gammaPrecRoundFuel` in `AzBigExpFloat/Gamma`, `gammaPrecRoundFuel_eq_or_loop`, `gammaPrecRoundFuel_eq_or`, `gammaPrecRound_eq_of_isInteger`; `factorial_not_boundary`, `gammaBigInt_spec`, `gammaApprox_cert_int` in `AzBigExpFloat/Equiv/GammaCertificate`; `gammaApprox_bracketConv` in `AzBigExpFloat/Equiv/GammaWidth`).
- **Second round (2026-11-19)**: `BracketConv.congr`, `zero_mem_floatSet`, `ne_zero_of_not_mem_floatSet`, `isDyadic_of_toVal`, `nanOrElse_eq`, `zivLoop_eq_nan_or_some`, `zivLoop_eq_or_nan_of_not_boundary`, **`zivLoopBacked_eq`** (`zivLoopBacked`, `nanOrElse` in `AzBigExpFloat/Ziv`).
- Instances: `reciprocalGammaPrecRoundFuel_zivSpec`, `gammaRatPrecRoundFuel_zivSpec`, `reciprocalGammaRatPrecRoundFuel_zivSpec`, `lnGammaPrecRoundFuel_zivSpec`, `lnAbsGammaPrecRoundFuel_zivSpec`, `lnGammaRatPrecRoundFuel_zivSpec`, `lnAbsGammaRatPrecRoundFuel_zivSpec`, the three of `AzBigExpFloat/Equiv/AgmSpec`.

<a id="core-24"></a>
### `AzBigExpFloat/GammaSpecial`

**`Γ` at the denominators `2, 3, 4, 6` through the constants** (2026-11-19): `gammaBaseEncl r d w` (enclosure of `Γ(r/d)` from `√π`, `gammaOneQuarterEncl`, `gammaOneThirdEncl` by reflection and duplication), `gammaAP r d m = ∏_{j<m}(r + jd)` (`AzNat.product`), `gammaSpecialEncl`, `gammaSpecialApprox`, **`gammaSpecialFast? recip pos n d p mode`** (`Γ(±n/d)` or its reciprocal by a fuel loop; `none` when the integer part exceeds `gammaIntBound p`). Called by `gammaPrecRound`, `reciprocalGammaPrecRound` (floats `n/4`), `gammaRatPrecRound`, `reciprocalGammaRatPrecRound`, with the certified Stirling loop as the fallback. Proofs: `AzBigExpFloat/Equiv/GammaSpecial` (`gamma_three_quarters`, `gamma_two_thirds`, `gamma_one_sixth`, `gamma_five_sixths`, `gamma_add_nat_prod`, `gamma_shift_pos`, `gamma_shift_neg`, `toNat_gammaAP`, `gammaOneQuarterEncl_pos`, `gammaOneThirdEncl_pos`, `gammaBaseEncl_spec`, `gammaSpecialEncl_spec`, `gammaSpecial_zivLoop`, **`gammaSpecialFast?_eq_or`**); `gammaSpecial_num` (`Equiv/Gamma`), `gammaRatSpecialFast_eq_or` (`Equiv/GammaRat`).

<a id="core-25"></a>
### `AzBigExpFloat/Equiv/GammaWidth` and its sources

- **The brackets of `Γ` converge** (2026-11-19; what the fuel-free loops at the denominators `2, 3, 4, 6` rest on besides `Chudnovsky.irrational_gamma_of_den`).
- `AzBigExpFloat/Equiv/EnclWidth`: enclosures with widths — `AEncl a x ε` (absolute), `AEncl0`, `LEncl a x lam` (positive lower end `l`, upper end `≤ l e^lam`) and their calculus (`LEncl.mul/div/add_exact/pi/toA/lnOfEncl`, `AEncl.add/sub/subNonneg/half/clamp0`, `AEncl0.mul`, `lnW`).
- `Theory/Transcendental/StirlingTermBound`: `stirlingCoeffT_le`, `stirlingTerm_le` (`c_k / y^(2k−1) ≤ (9/10)^(2k−1)` for `k ≤ 2.7 y`).
- `AzBigExpFloat/Equiv/LnGammaWidth`: the width of every piece of the Stirling bracket and **`lnGammaBracketEncl_width`** (width `lnGammaWidthBound` under explicit smallness hypotheses).
- `AzBigExpFloat/Equiv/LnGammaEventually`: the shift and the number of terms (`lnGammaShift_le/ge`, `two_pow_shiftExp`, `lnGammaTerms_bounds`, `lnGammaTerms_tendsto`), polynomially bounded sequences (`PB`, `PB.tendsto`), `lgEps`, `tendsto_lgEps` and **`lnGammaBracketEncl_eventually`** (for fixed `x > 0` the width is at most `lgEps x e w → 0` for all large `w`, uniformly in enclosures of `x` of relative width `≤ 8 · 2^(−w)`).
- `AzBigExpFloat/Equiv/GammaWidth`: `expEnclPos?_width`, `gammaStrict_width`, `gammaApproxOf_width`, `CoreConv` and **`gammaApproxOf_isSome_exists`** (a convergent core at an irrational value is accepted at some level), `coreConv_pos`, the sine (`roundVal_nearest_nonneg`, `gammaNearInt_spec`, `gammaFracEncl_some`, `sinEnv`, `sinOfEncl_width`, `gammaSinOfFrac_some`, `SinConv`, `gammaSinEncl_conv`), the reflection (`gammaReflect_width`, `coreConv_reflect`), `gammaCore_conv`, **`gammaApprox_isSome_exists`**.
- `AzBigExpFloat/Equiv/GammaRatBracket`: `gammaRatCore_conv`, `gammaRatApprox_isSome_exists`.
- `AzBigExpFloat/Equiv/GammaCertificate`: `irrational_gammaVal`, `gammaSpecial_spec`, **`gammaApprox_cert`**, `gammaRatSpecial_spec`, **`gammaRatApprox_cert`**.

<a id="core-26"></a>
### `AzBigExpFloat/LnGamma` (second part)

**`ln \|Γ(x)\|` and the sign of `Γ(x)`** (the specification of MPFR's `mpfr_lgamma`): `lnAbsGammaPrecRound x p mode : (AzBigExpFloat × Ordering) × Bool`, `lnAbsGamma x`, `gammaSign x`. `lnGammaPrecRound` for `x > 0`; for `x < 0` the reflection formula `ln (π/\|sin πx\|) − ln Γ(1 − x)` on enclosures, fuel Ziv loop; the sine by `gammaSinEnclFast` (2026-12-06): for `\|x\| < 2^(−(w/2 + 4))`, `y − y³/4 < sin y ≤ y` (`sinOfEnclSmall`, `gammaSinEnclTiny`), so a tiny `x` costs no `\|e\|`-bit sine (`−2^(−1024000)`: 9 s → 30 ms). `+∞` at `±∞` and the poles, `0` at `1`, `2`. | `Equiv/LnGamma`: `lnAbsGammaPrecRound_eq_or` (correctly rounded or `NaN`), `lnAbsGammaPrecRound_sign` (`true ↔ 0 < Γ(x)`) **2026-11-19**: `lnAbsGammaPrecRoundFuel`, `lnAbsGammaPrecRoundFuel_zivSpec`; `gammaSinEnclFast_conv`. `Equiv/GammaBracket`: `sinOfEnclSmall_spec`, `gammaSinEnclTiny_spec`, `gammaSinEnclFast_spec`, `gammaSinEnclFast_eq` (it is `gammaSinEncl` beyond `w = 2 \|e\|`).

<a id="core-27"></a>
### `AzBigExpFloat/LnGammaRat` (second part)

**`ln \|Γ(q)\|` and the sign of `Γ(q)` for an `AzRat` `q`**: `lnAbsGammaRatPrecRound q p mode : (AzBigExpFloat × Ordering) × Bool`, `lnAbsGammaRat q p`, `gammaRatSign q`. The sine of the reflection formula is `gammaRatSinEnclFast` (2026-12-06): for a tiny `q` (`e ≤ −(w/2 + 4)`), `y − y³/4 < sin y ≤ y` at the enclosure of `π \|q\|` (`gammaRatSinEnclTiny`, `sinOfEnclSmall`), so no sine is evaluated at `\|e\|` bits (`−2^(−64000)`: 59 ms); proofs `gammaRatSinEnclTiny_spec`, `gammaRatSinEnclFast_spec`, `gammaRatSinEnclFast_eq`, `gammaRatSinEnclFast_conv` (`Equiv/GammaRatBracket`). `lnGammaRatPrecRound` for `q > 0`; `+∞` at the poles; for `q < 0` the reflection step `lnAbsGammaReflect` with the exact rationals `q − k` and `1 − q`. | `Equiv/LnGammaRat`: `lnAbsGammaRatPrecRound_eq_or` (correctly rounded or `NaN`), `lnAbsGammaRatPrecRound_sign` (`true ↔ 0 < Γ(q)`) **2026-11-19**: `lnAbsGammaRatPrecRoundFuel`, `lnAbsGammaRatPrecRoundFuel_zivSpec`.

<a id="core-28"></a>
### `AzBigExpFloat/Digamma`

**The digamma function `ψ(x)`** (DLMF §5.2(i), 5.11.2, 5.5.4): `digammaPrecRound x p mode`, `digamma x` (nearest at the precision of `x`). `ψ(+∞) = +∞`, `NaN` at `0` (the one-sided limits differ; `digammaLimPrecRound` gives `−∞`, the limit from the right, for `AzFloat`), at the negative integers, `−∞` and `NaN`. A tiny argument through `digammaTiny?` (one test at `p + q + 72` bits, `q` the precision of `x`, as in `gammaTiny?`, since 2026-12-29: an argument with many bits can have `1/x` next to a rounding boundary); otherwise Ziv's loop with fuel (`lnGammaFuel`) on `digammaApprox` = `lnAbsGammaApproxOf (digammaEncl …)`, started at `digammaStart`. Proofs (`AzBigExpFloat/Equiv/Digamma`): `Spec.digamma` and its evaluation lemmas, `digammaApprox_valid_or_none`, **`digammaPrecRound_eq_or`** (correctly rounded, or `(nan, .eq)` when the fuel runs out). Tests: `AzBigExpFloat/Tests/Digamma`. Timed 2026-11-18: 0.28 / 0.87 / 9.5 ms at 53 / 200 / 1000 bits (`az_float_families family:misc`).

<a id="core-29"></a>
### `AzBigExpFloat/DigammaBracket`

**The brackets of `ψ`**: signed enclosure operations `Encl.mulPos`, `Encl.divPos` (any sign times/over a nonnegative/positive enclosure); `psiTermEncl` (`c_k / y^(2k)`, `c_k = T_k / (4^(2k) − 2^(2k))` from the tangent numbers), `psiSumLoop` (the series of `−ν(y) = ln y − 1/(2y) − ψ(y)`, closed by the term it stops at), `digammaStirlingEncl`, `harmonicLoop`, `harmonicEncl` (`∑_{j<i} 1/(x + j)`: one division, rounded down, for two terms; the upper end is the sum of the quotients times `⌈b/a⌉(1 + 2^(6−V))`), `digammaPosEncl X e w` (shift, table size and working precision of `lnGammaBracketEncl`); `digammaCot` (`π cot (π a)` from one `sinCosBracket`), `digammaReflect`, `digammaNegEncl` (`ψ(x) = ψ(1 − x) − π cot (π x)`), `digammaEncl`; `digammaTiny?` (`−ψ(x) ∈ (1/x, 1/x + 2)`). Proofs (`AzBigExpFloat/Equiv/DigammaBracket`): `mul_lower_of_nonneg`, `mul_upper_of_nonneg`, `IsEncl.mulPos`, `IsEncl.divPos`, `psiTermEncl_spec`, `psiSumLoop_spec`, `digammaStirlingEncl_spec`, `one_div_add_le_mul`, `gamma_cube_le`, `harmonic_single`, `harmonic_pair`, `harmonicLoop_spec`, `harmonicEncl_spec`, **`digammaPosEncl_spec`**, `cot_pi_mul_sub_int`, `digammaCot_spec`, `digammaReflect_spec`, `digammaNegEncl_spec`, **`digammaEncl_spec`**, `digammaTiny?_eq`.

<a id="core-30"></a>
### `AzBigExpFloat/DigammaRat`

**`ψ(q)` for an `AzRat`**: `digammaRatPrecRound q p mode`, `digammaRat q p`; `digammaRatFrac` (sign and enclosure of `\|q − k\|`, `k` the nearest integer), `digammaRatEncl` (the float pieces at enclosures of `q`, or of the exact rational `1 − q`), `digammaRatIsTiny`, `digammaRatTiny?` (the exact rational ends `1/q`, `1/q + 2`), `digammaRatStart`. `NaN` at `0` (`digammaRatLimPrecRound`: `−∞`) and at the negative integers. Proofs (`AzBigExpFloat/Equiv/DigammaRat`): `digammaRatFrac_spec`, `digammaRatEncl_spec`, `abs_le_quarter_of_digammaRatIsTiny`, `digammaRatTiny?_eq`, **`digammaRatPrecRound_eq_or`**. Tests: `AzBigExpFloat/Tests/DigammaRat`.

<a id="core-31"></a>
### `AzBigExpFloat/PsiZero`

- **The real zeros of `ψ`** (DLMF §5.4(iii), Table 5.4.1): `psiZeroPrecRound n p mode`, `psiZero n p` — `x₀ = 1.4616…` and, for `n ≥ 1`, the zero in `(−n, −n + 1)`.
- Unverified candidate `psiZeroCandidate` (`psiZeroFloatSeed`: Newton in `Float` on `psiFloat`, `psi1Float`, giving a 48-bit seed and the slope; one step with that slope to about 90 bits (`psiZeroFirst`); fallback `psiZeroSeed` from 5.4.20, `psiZeroSecant`, `psiZeroLow`, `psiZeroPlan`, `psiZeroHigh`: the secant method on the midpoints `psiZeroEval` of `digammaEncl`); fast enclosure `psiZeroFast` = `psiZeroAround` (`c ± max \|D\|`, `D` the enclosure of `ψ(c)`; `4 max \|D\|` for `n = 0`) at a candidate placed in the interval by `psiZeroInside`; **verified fallback** (2026-11-19) `psiZeroFallback`: `w + 8` steps of bisection `psiZeroBisect` on the unit interval (`psiZeroLo`) by the sign of `ψ` at the exact middles `psiZeroMid`, used by `psiZeroEncl` when the fast enclosure is missing or not `psiZeroNarrow`; Ziv's loop with fuel on `psiZeroApprox` (`psiZeroPrecRoundFuel`).
- Proofs (`AzBigExpFloat/Equiv/PsiZero`): `psiZeroInside_zero`, `psiZeroInside_pos`, `psiZeroAround_spec`, `psiZeroFast_spec`, `psiZeroBisect_sound`, `psiZeroFallback_spec`, `psiZeroEncl_spec`, `psiZeroBisect_complete`, `psiZeroMid_digamma_unif`, `psiZeroAround_width`, `psiZeroFallback_conv`, `psiZeroEncl_conv`, `psiZeroApprox_bracketConv`, `psiZeroPrecRound_eq_or`, **`psiZeroPrecRoundFuel_zivSpec`** (sound at every fuel, complete in the limit of the fuel).
- Tests: `AzBigExpFloat/Tests/PsiZero`. Timed 2026-11-18: `x₀` 0.72 / 3.6 / 33 ms at 53 / 200 / 1000 bits.
- Timed 2026-11-19: unchanged (`x₀` 0.73 / 3.6 / 33 ms); the fallback alone 33 / 244 / 10300 ms for `x₀`, 33 / 154 / 4950 ms for `x₁₀₀₀` at 53 / 200 / 1000 bits.

<a id="core-32"></a>
### `AzBigExpFloat/GammaExtremum`

**The local extrema of `Γ`** (2026-11-19): `gammaExtremumPrecRound n p mode`, `gammaExtremum n p` — `Γ(xₙ)` at the `n`-th zero of `ψ` (`Γ(x₀) = 0.8856…`, the minimum on `(0, ∞)`; for `n ≥ 1` the extremum between the poles `−n`, `−n + 1`; DLMF Table 5.4.1). **Method since 2026-12-30** (the idea is Malachite's `gamma_extremum`): the derivative of `ln |Γ|` is `ψ`, increasing and `0` at `xₙ`, so `0 ≤ ln |Γ(c)| − ln |Γ(xₙ)| ≤ |ψ(c)| |c − xₙ|` and the zero is needed to half the working precision only (`gamma_near_extremum`, **`gamma_near_psiZeroAt`**, `Theory/Transcendental/PsiZero`). `psiZeroPoint n V`: a float `c` with `|ψ(c)|`, `|c − xₙ| ≤ 2^(−V)` by a certified search over the Ziv levels (`searchCertified`, `psiZeroSmall`, `psiZeroPointAt`, `AzBigExpFloat/GammaExtremumBracket`; `psiZeroPointAt_spec`, `psiZeroPointAt_exists`, `searchCertified_eq`, `AzBigExpFloat/Equiv/GammaExtremumCertificate`; the points come from `psiZeroFastPoint`, `psiZeroBisectPoint`, `AzBigExpFloat/PsiZero`); `gammaExtremumCore`: `Γ(c)` by `gammaPrecRound` (correctly rounded at every float) with a relative margin `2^(−w)`; Ziv's loop with fuel (`gammaExtremumPrecRoundFuel`). Proofs (`AzBigExpFloat/Equiv/GammaExtremum`): `psiZeroPoint_spec`, `gammaExtremum_margins`, `gammaExtremum_ends`, `gammaExtremumCore_bounds`, `gammaExtremumCore_spec`, `gammaExtremumCore_coreConv`, **`gammaExtremumPrecRoundFuel_zivSpec`** (sound, complete in the limit of the fuel), `gammaExtremumPrecRound_eq_or`, `gamma_psiZeroAt_ne_zero`. Tests: `AzBigExpFloat/Tests/GammaExtremum`. Timed 2026-11-20: `Γ(x₀)` 1.87 / 5.27 / 45.2 ms, `Γ(x₁₀₀₀)` 2.20 / 3.99 / 23.6 ms at 53 / 200 / 1000 bits, with the previous method (the zero to full precision plus one `Γ`); the new one is untimed.

<a id="core-33"></a>
### `AzBigExpFloat/OmegaConstant`

**The omega constant** `Ω = W₀(1) = 0.5671432904…` (`Ω e^Ω = 1`): `omegaConstantPrecRound p mode`, `omegaConstant p`. Computed as the Wright function at `0` (`Ω = ω(0)`: a Newton candidate for `y + ln y = 0` at half the bits, one enclosure of the residual at full precision), not by the general `W₀`. Fuel-free. `Equiv/OmegaConstant`: `wrightOmegaReal_zero`, `lambertW0_one_mul_exp`, `exp_neg_lambertW0_one`, `lambertW0_one_add_log`, `lambertW0_one_pos`, `irrational_lambertW0_one`, **`omegaConstantPrecRound_eq`** (`= roundVal p mode (W₀ 1)`). Tests `Tests/OmegaConstant` (agreement with `lambertW0PrecRound` at `1`). Timed 2026-11-20: 0.39 / 0.54 / 1.51 / 7.03 / 25.2 ms at 53 / 200 / 1000 / 4000 / 10000 bits, against 0.63 / 1.19 / 3.05 / 11.9 / 43.0 for `lambertW0PrecRound` at `1` (rows `omegaConstant`, `omegaConstant: lambertW0 1` in `az_float_families family:misc`).

<a id="core-34"></a>
### `AzBigExpFloat/BarnesG`

**The Barnes `G`-function** (DLMF §5.17): `barnesGPrecRound x p mode`, `barnesG x`, `barnesGPrecRoundFuel`. `NaN`, `G(+∞) = +∞`, `G(−∞) = NaN`; zeros at `0, −1, −2, …` exactly; positive integers up to `max 64 ⌊√(4p+64)⌋` exactly (`barnesGNat n = ∏_{k≤n−2} k!`, `barnesGExactBound`); else Ziv's loop on `barnesGApprox` with fuel `barnesGFuel` (`64` more doublings for a negative argument: no spurious `NaN`). A tiny `x` by the test of `1/Γ` (`reciprocalGammaTiny?`), a large negative one by reflection (both since 2027-01-01). Timed 2027-01-01 (busy machine): `G(1/2)` 0.94 / 1.64 / 8.2 / 79 ms at 53 / 200 / 1000 / 4000 bits (2026-11-20: 1.60 / 3.05 / 19.8 / 387; row `barnesG` in `az_float_families family:misc`).

<a id="core-35"></a>
### `AzBigExpFloat/QGamma`

**The `q`-gamma function `Γ_q(x)`** (DLMF §5.18; 2026-11-23) for a base `q > 0` (`Γ` at `q = 1`, `Γ_{1/q}(x) q^((x−1)(x−2)/2)` for `q > 1`), the base and the argument each a float or a rational: `qGammaPrecRound q x p mode`, `qGamma`; `qGammaFloatRatPrecRound`, `qGammaFloatRat`; `qGammaRatFloatPrecRound`, `qGammaRatFloat`; `qGammaRatPrecRound`, `qGammaRat`; `…Fuel` variants.  `QBase`, `QArg`, `QArgKind`, `qGammaOf` (the one function behind the four), `qGammaExact?` and `qFactorialRat` (the exact `q`-factorials at a positive integer), `qBaseFloat`, `qBaseRat`, `qArgFloat`, `qArgRat`, `qGammaFuel`.  `Equiv/QGamma`: `Spec.qGamma`, `QBaseSpec`, `QArgSpec`, `QExact`, `qGammaOf_eq_or_loop`, `qGammaOf_main`, `qGammaOf_complete`, **`qGammaOf_exact`**, `qGamma_zivSpec_of`, `qGamma_zivSpec_sides`, **`qGammaPrecRoundFuel_zivSpec`**, **`qGammaFloatRatPrecRoundFuel_zivSpec`**, **`qGammaRatFloatPrecRoundFuel_zivSpec`**, **`qGammaRatPrecRoundFuel_zivSpec`**, `…_eq_or`; `IsDyadic.add`, `IsDyadic.mul`, `IsDyadic.pow`, `isDyadic_qFactorial`. Tests `Tests/QGamma`. TIMED 2026-11-23 (ms at 53 / 200 / 1000 / 4000 bits, `x = 1/3`): base `1/2` 1.92 / 3.88 / 24.9 / 428, base `2` 2.07 / 4.12 / 31.7 / 731, base `15/16` 14.2 / 31.1 / 233 / 4326, base `1/1024` 0.77 / 1.27 / 5.32 / 60.6, rational base `1/3` 1.54 / 3.09 / 21.5 / 453; exact `q`-factorials ≈ 0.03 ms.

<a id="core-36"></a>
### `AzBigExpFloat/QGammaBracket`

**The bracket of `Γ_q(x)`**: `QGammaIn`, `qProdLoop` (the `K` factors as enclosures, with the parity of the negative ones), `qGammaTerms`, `qGammaTailLo`, `qGammaFinL`, `qGammaLnEnclOf` (the sign and an enclosure of `ln \|Γ_q(x)\|`), `qGammaCoreOf`, `qGammaApproxOf`.  `Equiv/QGammaBracket`: `qGammaVal`, `QGammaArg`, `qProdLoop_spec`, **`qGammaLnEnclOf_spec`**, **`qGammaCoreOf_spec`**.  `Equiv/QGammaWidth`: additions to the width calculus (`PB.of_eventually_le`, `AW.neg`, `AW.toLW_of_pos`, `LW.congr'`, `AW.of_level`, `GS.congr`), `exists_pos_le_abs_one_sub_rpow`, `qFactor_lencl`, `qProdLoop_lencl`, the level functions `qgV`, `qgK`, `qgLoop`, `qgL`, `qgK_bounds`, `gs_pow_qgK`, `qgLoop_spec`, `qTail_lw`, **`qGammaLnEnclOf_conv`**, **`qGammaCoreOf_coreConv`**.

<a id="core-37"></a>
### `AzBigExpFloat/LnQGamma`

- **`ln \|Γ_q(x)\|` with the sign of `Γ_q(x)`, and `ln Γ_q(x)`** (2026-11-23), the base and the argument each a float or a rational: `lnAbsQGammaPrecRound`, `lnAbsQGamma`, `lnQGammaPrecRound`, `lnQGamma`; `…FloatRat…`, `…RatFloat…`, `…Rat…`; `…Fuel` variants.
- One driver `lnAbsQGammaOf` on a `QBase` and a `QArg`: `+∞` at `0` and the poles, `lnRatPrecRound` of the exact `q`-factorial where `qGammaExact?` forms it, else `lnAbsLoop` on `qGammaLnEnclOf` (the enclosure behind the bracket of `Γ_q`).
- Conventions of `ln Γ`, which the functions are at the base `1`: `ln Γ_q` is `NaN` for every `x < 0` (`ratIsNeg` for a rational).
- `Equiv/LnQGamma`: `Spec.qBaseLift`, `Spec.lnAbsQGammaAt`, `Spec.lnAbsQGamma`, `Spec.lnQGammaAt`, `Spec.lnQGamma`, `Spec.lnQGamma_eq` (`ln Γ_q = ln \|Γ_q\|` off the negative arguments), **`qBaseLift_zivSpec`** (generic: a function of a base and an argument that is `NaN` on a bad base, a given function at the base `1` and on the real class), **`ZivSpec.restrict`**, `lnAbsQGammaOf_eq_or_loop/_main/_complete/_exact/_sign`, `QLnZero`, `QLnIrr`, `isDyadic_of_qLnZero`, `not_isDyadic_of_qLnIrr`, `lnAbsQGamma_zivSpec_sides`, `bind_restrict_float`, `ratIsNeg_iff`, the eight specifications **`lnAbsQGammaPrecRoundFuel_zivSpec`**, **`lnAbsQGammaFloatRatPrecRoundFuel_zivSpec`**, **`lnAbsQGammaRatFloatPrecRoundFuel_zivSpec`**, **`lnAbsQGammaRatPrecRoundFuel_zivSpec`**, **`lnQGammaPrecRoundFuel_zivSpec`**, **`lnQGammaFloatRatPrecRoundFuel_zivSpec`**, **`lnQGammaRatFloatPrecRoundFuel_zivSpec`**, **`lnQGammaRatPrecRoundFuel_zivSpec`** (non-dyadic set: the integers `n ≥ 3` whose `q`-factorial is formed), `…_sign`, `…_eq_or`.
- Tests `Tests/LnQGamma`. TIMED 2026-11-23 (ms at 53 / 200 / 1000 / 4000 bits, `x = 1/3`): `lnAbsQGamma` base `1/2` 1.68 / 3.57 / 24.0 / 428, base `2` 1.83 / 3.89 / 30.3 / 701, `lnAbsQGammaRat` base `1/3` 1.44 / 2.89 / 20.8 / 454 — the cost of `Γ_q`, 0–13 % below; exact integers (one `ln` of a rational) 0.12 / 0.17 / 0.58 / 3.7.

<a id="core-38"></a>
### `AzBigExpFloat/QBeta`

- **The `q`-beta function `B_q(a, b) = Γ_q(a) Γ_q(b) / Γ_q(a + b)`** (DLMF 5.18.11; 2026-11-23), six functions by the kinds of `(q; a, b)`: `qBetaPrecRound`, `qBeta` (floats); `qBetaFloatFloatRat…`, `qBetaFloatRatRat…`, `qBetaRatFloatFloat…`, `qBetaRatFloatRat…`; `qBetaRatPrecRound`, `qBetaRat` (rationals); `…Fuel` variants.
- `qBetaOf` (the one driver, on a `QBase` and three `QArg`s), `qBetaLnEnclOf` (the three enclosures of `ln \|Γ_q\|` added, with the signs), `lnCoreExp` (the exponential of a log enclosure with a sign, generic), `qBetaApproxOf`, `qBetaExact?`, `qArgSumFloat` (the sum of two floats as an argument), `qBetaInfinite`, `qBetaFloatArgs`, `qBetaRatArgs`, `qBetaMixedArgs` (a float argument as the rational it is), `QArgKind.isPole`, `QArgKind.isZero`.
- Special values of `B`; `0` where `a + b` is a non-positive integer; at `+∞`: `0` for `q > 1`, `NaN` for `q < 1` (the limit is `Γ_q(b) (1 − q)^b`).
- `Equiv/QBeta`: `qBetaReal`, `Spec.qBetaAt`, `Spec.qBeta`, `lnCoreExp_spec`, `lnCoreExp_coreConv`, `qBetaLnEnclOf_spec`, `qBetaLnEnclOf_conv`, `QArgSpec.isPole_iff/isZero_iff/neg_nat_iff`, `QSumSpec`, `qGammaReal_ne_zero_of`, `qBetaExact?_spec`, `qBetaOf_eq_or_loop/_main/_complete/_special/_exact`, `QBetaD`, **`qBeta_zivSpec_sides`**, `qArgSumFloat_spec`, `qBetaFloatArgs_nonreal`, `qBetaMixedArgs_nonreal`, `floatBaseSel_*`, `ratBaseSel_*`, the six specifications **`qBetaPrecRoundFuel_zivSpec`**, **`qBetaFloatFloatRatPrecRoundFuel_zivSpec`**, **`qBetaFloatRatRatPrecRoundFuel_zivSpec`**, **`qBetaRatFloatFloatPrecRoundFuel_zivSpec`**, **`qBetaRatFloatRatPrecRoundFuel_zivSpec`**, **`qBetaRatPrecRoundFuel_zivSpec`**, `…_eq_or`.
- Tests `Tests/QBeta`. TIMED 2026-11-23 (ms at 53 / 200 / 1000 / 4000 bits): `qBeta 1/2 1/3 1/2` 5.41 / 11.4 / 72.9 / 1283, base `2` 5.88 / 12.9 / 94.3 / 2209, `qBetaRat 1/3 1/3 1/2` 4.38 / 8.91 / 63.5 / 1360 — three `Γ_q`; exact integers 0.06 ms.

<a id="core-39"></a>
### `AzBigExpFloat/LnQBeta`

- **`ln \|B_q(a, b)\|` with the sign of `B_q(a, b)`, and `ln B_q(a, b)`** (2026-11-23), twelve functions for the six kinds of `(q; a, b)`: `lnAbsQBeta…PrecRound`, `lnQBeta…PrecRound` with the suffixes ``, `FloatFloatRat`, `FloatRatRat`, `RatFloatFloat`, `RatFloatRat`, `Rat`; `…Fuel` variants.
- `lnAbsQBetaOf` (the driver: `+∞` at `a = 0` or `b = 0`, `−∞` at the zeros, `lnRatPrecRound` of the exact rational at positive integers, else `lnAbsLoop` on `qBetaLnEnclOf`), `lnOfSigned`, `lnOfZeroOrNan`, `lnAbsQBetaFloatArgs`, `lnAbsQBetaRatArgs`, `lnAbsQBetaMixedArgs`.
- Conventions of `ln \|B\|`, `ln B` (the functions at the base `1`).  `Equiv/LnQBeta`: `Spec.lnAbsQBetaAt`, `Spec.lnAbsQBeta`, `Spec.lnQBetaAt`, `Spec.lnQBeta`, `Spec.lnAbsQBeta_eq`, `Spec.lnQBeta_eq` (the logarithms of `Spec.qBeta`), `Spec.bind_log_eq_map_lnAbsE`, `Spec.qBetaAt_nonreal_cases`, `QBase2D`, `QBase2N`, **`qBase2_zivSpec`** (generic: a function of a base and two arguments), `qBetaLnEnclOf_real_spec`, `qBetaLnEnclOf_real_conv`, `qBetaReal_ne_zero_of`, `lnAbsQBetaOf_eq_or_loop/_main/_complete/_exact`, `QLnBetaPD`, `QLnBetaPN`, `lnAbsQBetaAt_dyadic`, `lnAbsQBetaAt_not_dyadic`, `lnQBetaOf_main/_complete/_exact`, `lnAbsQBeta_zivSpec_sides`, `lnQBeta_zivSpec_sides`, `lnOfZeroOrNan_nonreal`, the twelve specifications **`lnAbsQBeta…PrecRoundFuel_zivSpec`**, **`lnQBeta…PrecRoundFuel_zivSpec`** (non-dyadic set: positive integers whose value is formed and is not `1`), `…_eq_of`, `…_sign`, `…_eq_or`.
- Tests `Tests/LnQBeta`. TIMED 2026-11-23 (ms at 53 / 200 / 1000 / 4000 bits): `lnAbsQBeta 1/2 1/3 1/2` 5.30 / 11.0 / 71.8 / 1300, `lnAbsQBetaRat 1/3 1/3 1/2` 4.28 / 8.69 / 62.6 / 1363 — the cost of `B_q`; exact integers (one `ln` of a rational) 0.16 / 0.21 / 0.64 / 3.8.

<a id="core-40"></a>
### `AzBigExpFloat/LnBarnesG`

**`ln \|G(x)\|` with the sign of `G`, and `ln G(x)`** for the Barnes `G`-function (2026-11-23): `lnAbsBarnesGPrecRound`, `lnAbsBarnesG`, `lnBarnesGPrecRound`, `lnBarnesG` (floats), `lnAbsBarnesGRatPrecRound`, `lnAbsBarnesGRat`, `lnBarnesGRatPrecRound`, `lnBarnesGRat` (rationals), `…Fuel` variants; one driver `lnAbsBarnesGKind` on the class of the argument (`barnesKind`, `barnesRatKind`): `−∞` at the zeros, `lnPrecRound` of the exact integer at `n ≤ 64`, else `lnAbsLoop` on `barnesGLnEnclOf`. `Equiv/LnBarnesG`: `Spec.lnAbsBarnesG`, `Spec.lnBarnesG`, `BarnesKindSpec`, `lnAbsBarnesGKind_exact/_main/_complete`, `lnBarnesGKind_main/_complete`, `barnesGR_ne_zero`, `irrational_log_barnesGR_int`, `lnAbsBarnesG_zivSpec_of`, `lnBarnesG_zivSpec_of`, the four **`…_zivSpec`** (correct at every fuel at the integers up to `64`), `…_sign`. Tests `Tests/LnBarnesG`. TIMED 2026-11-23 (rows `lnAbsBarnesG`, `lnAbsBarnesGRat`): 2–9 % below `barnesG`.

<a id="core-41"></a>
### `AzBigExpFloat/BarnesGRat`

**The Barnes `G`-function of a rational** (2026-11-22): `barnesGRatPrecRound q p mode`, `barnesGRat q p`, `barnesGRatPrecRoundFuel`, `barnesGRatFuel`; the argument as a `BarnesIn` (`barnesRatIn`, `barnesRatPt`, `barnesRatReflect`: `barnesRatShift`, `barnesRatNum`, `barnesRatFrac` — `\|N + kD\|` exact times a lower bound of `1/D` —, `barnesRatExp`). Zeros and integers exact as for floats. `Equiv/BarnesGRat`: `barnesPtArg_rat`, `barnesArg_rat`, `abs_coe_toRat_lt_gammaRatExp`, `abs_coe_toRat_lt_two_pow`, `coe_toRat_add_nat`, `barnesGRatPrecRoundFuel_eq_or_loop`, **`barnesGRatPrecRoundFuel_zivSpec`**, `barnesGRatPrecRound_eq_or`. Tests `Tests/BarnesGRat`. Timed 2027-01-01 (busy machine): `G(1/3)` 0.92 / 1.70 / 8.4 / 90 ms at 53 / 200 / 1000 / 4000 bits (2026-11-23: 1.54 / 3.20 / 20.9 / 388; row `barnesGRat`).

<a id="core-42"></a>
### `AzBigExpFloat/BarnesGBracket`

**The bracket of `G`** (rewritten 2027-01-01): `ln \|G(x)\| = (y²/2 − 1/12 − N(y + 1/2)) ln y + (x − 1)(½ ln 2π + μ(y)) + Ny − 3y²/4 − y ν(y) − ln A + ln P`, `y = x + N − 1`. The argument is a `BarnesIn`: a `BarnesPt` (enclosures, `shift`, `frac`, `eb`, and `num`, the numerator and denominator of a short argument) with its reflection `refl : Nat → Option BarnesRefl`; `barnesPt`, `barnesReflect`, `barnesIn` for a float. Product: `barnesProd` — `barnesProdNum` (integers by pairs, `barnesNumList`, and a power of `D`) for a short argument, `barnesProdLo` (suffix products, rounded down) otherwise. Series: `barnesQList` (the terms of Stirling's series), `barnesMuSum`, `barnesNuSum` on that list. Levels: `bgTerms`, `bgArg`, `bgN`, `bgE`, `bgV`. Assembly: `barnesPtLn`, `barnesPtEncl`, `barnesDirEncl` (shift), `barnesReflEncl` (reflection, for `m > w + 200`), `barnesGLnEnclOf`, `barnesGCoreOf`, `barnesGApproxOf`; `barnesGLnEncl`, `barnesGCore`, `barnesGApprox`; `Encl.mulC`, `azIntPos`, `barnesShift`, `barnesFrac`.

<a id="core-43"></a>
### `AzBigExpFloat/Equiv/BarnesGBracket`

Soundness at every level: `barnesMu_alt`, `barnesNu_alt`, `stirlingMu_alt`, `barnesShift_spec`, `barnesFrac_spec`, `barnesProdLo_lencl`, `barnesProdNum_lencl`, `barnesNumNeg_spec`, **`barnesProd_spec`**, `barnesSums_isEncl`, **`barnesPtLn_isEncl`**, `barnesDirEncl_spec`, **`barnesReflEncl_spec`**, **`barnesGLnEnclOf_spec`**, **`barnesGCoreOf_spec`**; what is asked of an argument: `BarnesPtArg`, `BarnesReflArg`, `BarnesArg` (`barnesPtArg_float`, `barnesArg_float`); `AEncl.toPos`, `one_le_gamma_of_two_le`.

<a id="core-44"></a>
### `AzBigExpFloat/Equiv/EnclGeom`

**Enclosures of level-dependent numbers with geometrically small widths** (2026-11-20): `GS f` (`\|f w\| ≤ P(w) ρ^w`, `P` polynomially bounded, `ρ < 1`; `GS.add`, `GS.mul_pb`, `GS.tendsto`, `GS.geom`, `GS.half_pow`, `PB.tendsto_mul_pow`), `AW a v` / `LW a v` / `TW a v` (absolute `GS` widths of polynomially bounded values, relative `GS` widths, widths tending to `0`) and the operations at a precision `V w ≥ w + 64`: `AW.exact/nat/add/sub/half/mulPosClamp`, `LW.exact/nat/pi/mul/div/ln`, `LW.toAW`, `AW.toLW`, `AW.toTW`, `TW.add/sub`. Makes a width proof with growing intermediate values compositional.

<a id="core-45"></a>
### `AzBigExpFloat/Equiv/BarnesGWidth`

Convergence: `exists_pos_le_abs_add`, `abs_log_barnesProd_le`, `pb_bgN`, `pb_bgV`, `GS.max`, **`altTable_aw`** (an alternating sum on a table of terms, generic), `barnesQList_lencl`, `bgQ_lw`, `barnesMuSum_aw`, `barnesNuSum_aw`, `AW.mulC`, `bgL_tw`, `barnesGLnEnclOf_eq` (at a fixed argument the reflection is not used at the large levels), **`barnesGCoreOf_coreConv`**, `barnesGLnEnclOf_conv`.

<a id="core-46"></a>
### `AzBigExpFloat/GlaisherKinkelin`

**The Glaisher–Kinkelin constant** `A = 1.28242…` (2026-11-20; Glaisher's constant of DLMF 5.17.6–5.17.7, `ln A = 1/12 − ζ′(−1)`): `glaisherKinkelinPrecRound p mode`, `glaisherKinkelin p`. Euler–Maclaurin at `n = 2^m` (`hyperLog`, `hyperTerms`, `hyperPrec`; since 2027-01-01): `A = (H/2^e) exp v`, `H = ∏_{k<n} k^k`, `|v| < 1/2` (`glaisherKinkelinParts`), one exponential and no logarithm. The product by pairs (`hyperLow`: `mulLow`, `pairProds`, `oddEntries`, `prodTreeLow`, `hyperTreeLow`, `prodTreeNat`, `hyperTreeNat`), rounded down, with the upper bound from the count of the roundings (`glaisherUpper`); the alternating terms on enclosures from the tangent numbers (`glaisherTermEncl`, `hyperSum`, `altSumLoop`); `gammaExpEncl`; Ziv's loop with fuel (`glaisherKinkelinPrecRoundFuel`). `glaisherKinkelinLnEnclWith` encloses `ln A` for the Barnes `G`-function, whose parameters are `glaisherTerms`, `glaisherArg`. Proofs (`AzBigExpFloat/Equiv/GlaisherKinkelin`): `LLow`, `mulLow_llow`, `LLow.toEncl`, `hyperLow_llow`, `glaisherTermEncl_lencl`, `glaisher_alt`, **`hyperSum_aencl`**, `hyper_scaling`, **`hyper_mul_exp`**, `hyperFst_lw`, `hyperSnd_tw`, `glaisherKinkelinLnEnclWith_isEncl`, `glaisherKinkelinLnEnclWith_tw`, `glaisherKinkelinCore_coreConv`, **`glaisherKinkelinPrecRoundFuel_zivSpec`**, `glaisherKinkelinPrecRound_eq_or`. Tests: `AzBigExpFloat/Tests/GlaisherKinkelin`. Timed 2027-01-01 (busy machine): 0.31 / 0.62 / 4.0 / 59 / 582 ms at 53 / 200 / 1000 / 4000 / 10000 bits (before: 0.57 / 1.19 / 8.0 / 157 / 1670). Used by `Texts/DLMF/Chapter5/Section17Numerics`.

<a id="core-47"></a>
### `AzBigExpFloat/Beta`

- **The Beta function `B(a, b) = Γ(a)Γ(b)/Γ(a + b)`** (DLMF §5.12) for floats: `betaPrecRound a b p mode`, `beta a b` (nearest at the larger precision).
- `NaN` at `NaN`, `−∞` and the negative integers; `B(+∞, b) = 0` for `b > 0`; `B(0, b) = NaN` (`betaLimPrecRound`: `+∞`, the limit from the right); **`0` exactly when `a + b` is a non-positive integer** (`sumIsNonposInt`, decided without forming the exact sum); `B(a, 1) = 1/a` exactly; `B(a, n)` for a positive integer `n ≤ 64` and a short `a` as the rational `(n−1)! Dⁿ / ∏ (N + jD)` by one correctly rounded division (`betaSmallInt?`, `betaIntQuot`, `risingInt`, `betaIntModerate`).
- Helpers `isZeroVal`, `isOneVal`, `isNegInt`, `betaApprox`, `betaReal`, `betaInfinite`.
- Ziv's loop with fuel (`gammaFuel`). Proofs (`AzBigExpFloat/Equiv/Beta`): `Spec.beta` and its evaluation lemmas, `isInteger_iff_of_toVal`, `abs_lt_of_not_isInteger`, `sumIsNonposInt_iff`, `gamma_mul_gamma_one_div`, `gamma_add_nat_of_ne`, `beta_nat_eq`, `toInt_risingInt`, `factorial_mul_pow_div_prod`, `ne_neg_nat_of_not_pole`, `gamma_eq_zero_of_nonpos_int`, `betaIntQuot_eq`, `betaSmallInt?_eq`, `betaReal_eq_or`, **`betaPrecRound_eq_or`** (`= liftVal₂ Spec.beta a b p mode`, or `(nan, .eq)` when the fuel runs out).
- Tests: `AzBigExpFloat/Tests/Beta`. Timed 2026-11-18: `B(1/3, 5/2)` 1.04 / 2.46 / 22.7 ms at 53 / 200 / 1000 bits; `B(1/3, 50)` 0.037 / 0.12 / 1.65.
- **2026-11-19**: `betaPrecRoundFuel` (explicit fuel), the backed certified loop at `betaSpecial` arguments, and the specification `betaPrecRoundFuel_zivSpec` (`Equiv/Beta`); `betaSumFrac` rounds the sum at `betaSumPrec` bits (a negative sum beyond `2^64` gave `NaN` before).
- **2026-12-03**: `betaSpecial a b` is now "`a`, `b` finite and not integers" — no fuel at any such pair, by Schneider's theorem (`Azurite.Fermat.irrational_beta_of_den_ne_one`) when `a + b` is not an integer; `sumIsPosInt` removed. The same for `betaRatSpecial a b` (two arguments now: `a`, `b` not integers), hence for `betaRat` and `betaFloatRat`.
- **2026-12-30**: **no fuel anywhere**: `betaPrecRound_eq`, `betaRatPrecRound_eq`, `betaFloatRatPrecRound_eq` (and `…Fuel_eq`, `…LimPrecRound_eq`) are correct rounding at every argument; the `…_eq_or_loop` theorems are gone. `betaIsNegFour` (`B(−1/2, 2) = −4` whatever the precision of `−1/2`; it was `NaN` for a long one). `betaSumExp`: the shift of Stirling's series for `a + b` follows the exponent of the rounded sum, not that of the larger argument, so large arguments that nearly cancel are fast (`B(−2^100 − 1/2, 2^100 + 1)` ran out of fuel); also in `lnBeta`, `lnAbsBeta` and `genPochhammer`.

<a id="core-48"></a>
### `AzBigExpFloat/BetaBracket`

**The bracket of `B(a, b)`, in the logarithm**: `fracOfEncl`, `gammaFloatFrac`, `betaSumFrac` (`(a − k) + b` on enclosures: the distance of the sum to an integer); `stirlingEnclWith` (`lnGammaStirlingEncl` on a given table of tangent numbers), `stirlingShifted` (Stirling value at the shifted argument and the rising product); `lnGammaPiece` (`(neg, t, q)` with `ln \|Γ(v)\| = t + ½ ln q` and `neg` the sign of `Γ(v)`: `q = 2π/P²` for `v > 0`, `π P²/(2 sin² πv)` by reflection for `v < 0`); `betaBits`; **`lnAbsBetaEncl`** for arguments given by enclosure functions `A B S` and distance functions `Fa Fb Fs`, `betaEnclOf` (its exponential), and the float instance **`lnAbsBetaCore a b w ws`** (the sign of `B` and an enclosure of `ln \|B(a, b)\| = t_a + t_b − t_s + ½ ln (q_a q_b / q_s)`: one table, one `π`, one logarithm); `betaCore` (its exponential). Proofs (`AzBigExpFloat/Equiv/BetaBracket`): `fracOfEncl_spec`, `gammaFloatFrac_spec`, `betaSumFrac_spec`, `stirlingEnclWith_eq`, `stirlingShifted_spec`, `lnGammaPiece_spec`, **`lnAbsBetaEncl_spec`**, `betaEnclOf_spec`, `lnAbsBetaCore_spec`, **`betaCore_spec`** (every answer is the sign and a positive enclosure of `\|Γ(a)Γ(b)/Γ(a + b)\|`, whatever `a`, `b`).

<a id="core-49"></a>
### `AzBigExpFloat/BetaRat`

**`B(a, b)` for two `AzRat`s**: `betaRatPrecRound a b p mode`, `betaRat a b p`; `gammaRatFrac` (nearest integer, sign and enclosure of the distance), `betaRatPole`, `betaRatIsSmallInt`, `betaRatIntQuot` (a positive integer `b ≤ 64` and a short `a`, or `b = 1`: `betaIntQuot`), `betaRatApprox` (`betaEnclOf` at the roundings of `a`, `b` and of the exact rational `a + b`). `NaN` at the negative integers and at `0` (`betaRatLimPrecRound`: `+∞`), **`0` exactly when `a + b` is a non-positive integer**. Proofs (`AzBigExpFloat/Equiv/BetaRat`): `lnGammaRatEncl_isEncl`, `gammaRatFrac_spec`, `betaRatPole_iff`, `nonpos_int_iff`, `betaRatIsSmallInt_eq`, **`betaRatPrecRound_eq_or`**. Tests: `AzBigExpFloat/Tests/BetaRat`. Timed 2026-11-18: as the float function; exact integer cases 0.02 ms. **2026-11-19**: `betaRatPrecRoundFuel`, the backed certified loop at `betaRatSpecial` arguments, `betaRatPrecRoundFuel_zivSpec` (`Equiv/BetaRat`).

<a id="core-50"></a>
### `AzBigExpFloat/BetaFloatRat`

**`B(a, b)`, `ln \|B(a, b)\|` (with the sign of `B`) and `ln B(a, b)` for an `AzBigExpFloat` `a` and an `AzRat` `b`**: `betaFloatRatPrecRound a b p mode`, `betaFloatRat a b p`, `lnAbsBetaFloatRatPrecRound`, `lnAbsBetaFloatRat`, `lnBetaFloatRatPrecRound`, `lnBetaFloatRat`, and the `…Fuel` variants. A finite float is a rational exactly (`toAzRat?`), so these are the functions of two rationals there (exact zeros, exact small-integer values, no fuel where `betaRatSpecial` holds), plus `NaN`/`±∞` (`betaFloatRatInfinite`, `lnAbsBetaFloatRatInfinite`, `ratIsPos`). An `a` below `2^(−10⁸)` is a rational of that many bits (slow). `Equiv/BetaFloatRat`: `ZivSpec.floatRat` (transfer of a specification from two rationals to a float and a rational), `ZivSpec.mono`, `toRat_of_toAzRat?`, `exists_toAzRat?`, `ratIsPos_iff`, **`betaFloatRatPrecRoundFuel_zivSpec`**, **`lnAbsBetaFloatRatPrecRoundFuel_zivSpec`**, `lnAbsBetaFloatRatPrecRoundFuel_sign`, **`lnBetaFloatRatPrecRoundFuel_zivSpec`**, `…_eq_or`. Tests `Tests/BetaFloatRat`. TIMED 2026-11-23 (rows `betaFloatRat …` in `az_float_families`): the cost of `betaRat`, within 6 % of `beta`.

<a id="core-51"></a>
### `AzBigExpFloat/BetaRatBracket`

**The bracket of `B(a, b)` for two `AzRat`s** (2026-11-19, split from `AzBigExpFloat/BetaRat` so that the Ziv certificate can sit below the function): `gammaRatFrac`, `betaRatApprox`, and `betaRatIsSmallInt`, `betaRatPole`, and `betaRatSpecial a b` — `a`, `b` not integers: the arguments where `B(a, b)` is known to be irrational.

<a id="core-52"></a>
### `AzBigExpFloat/Equiv/BetaWidth`, `AzBigExpFloat/Equiv/BetaCertificate`, `AzBigExpFloat/Equiv/BetaRatCertificate`, `AzBigExpFloat/Equiv/BetaIntCertificate`, `Theory/Transcendental/BetaIntDyadic`

**Integer arguments** (2026-12-30). `BetaIntDyadic`: **`beta_int_dyadic_cases`**, the `N/D` in lowest terms and `n ≥ 2` with a dyadic `B(N/D, n)` (`stepProd`, `exists_low_le`, `exists_erase_prod_dvd_factorial`, `not_mul_choose_dvd_two_pow`). `BetaIntCertificate`: `beta_int_cases`, `not_isDyadic_beta_int` (floats), `beta_int_not_mem_floatSet` (rationals). `beta_not_isDyadic`, `betaRat_not_mem_floatSet`: off the exact values `B` is no rounding boundary, so `betaApprox_cert`, `betaRatApprox_cert` cover every argument that reaches the loop.

**The bracket of `B` converges; Ziv certificates at irrational values** (2026-11-19). `BetaWidth`: `pcEps`, `stirlingShifted_width` (Stirling's series on a shared number of terms), `lnGammaPiece_pos_width`, `lnGammaPiece_neg_width`, `betaCombine_width`; `ArgConv` (a convergent argument: enclosures of width `O(2^(−V))` and a convergent sine when negative), `pieceAt_conv`, **`lnAbsBetaEncl_conv`**, `betaEnclOf_coreConv`; the integer next to a sum (`gammaNearInt_spec_nonpos`, `betaSumNear_spec`), `fracOfEncl_some`, `gammaSinOfFrac_some'`, `betaSumSin_conv`; `argConv_float`, `argConv_sum`, `betaCore_coreConv`, **`betaApprox_bracketConv`**. `BetaCertificate`: `sumIsNonposInt_iff`, `betaSpecial_spec`, **`irrational_beta_of_special`**, **`betaApprox_cert`**. `BetaRatCertificate`: `gammaRatFrac_spec`, `nonpos_int_iff`, `argConv_rat`, **`betaRatApprox_bracketConv`**, `betaRatSpecial_spec`, **`irrational_beta_of_ratSpecial`**, **`betaRatApprox_cert`**.

<a id="core-53"></a>
### `AzBigExpFloat/Equiv/PolygammaWidth`, `AzBigExpFloat/Equiv/PolygammaCertificate`, `AzBigExpFloat/Equiv/PolygammaRatCertificate`, `AzBigExpFloat/PolygammaRatBracket`, `Theory/Transcendental/PolygammaValues`

**The bracket of `ψ⁽ⁿ⁾` converges; Ziv certificates at irrational values** (2026-11-19; 2026-12-03: `polygammaSpecial` and `polygammaRatSpecial` also accept `n = 2` — `ψ″(1) = −2ζ(3)` is irrational by Apéry's theorem, `Theory/Apery`, `irrational_polygammaR_div_two'` — so `polygamma 2` and `polygammaRat 2` need no fuel at the positive integers and the half-integers; 2026-12-29: they accept every `n ≥ 1` there, and for an even `n` also the odd multiples of `1/4`, resp. the rationals of denominator `3`, `4`, `6` — by the independence of `π` and the odd zeta values, `Theory/Transcendental/OddZeta`, `irrational_polygammaR_div_two_all`, `irrational_polygammaR_rat`). `PolygammaWidth`: `LEncl.powBin`, `AEncl.mulPos`, `psiTermEncl_width`, `polyTermEncl_width`, `polyT`, `polyT_succ_le`, `polyStirlingEncl_width`, `polyShiftLoop_ratio`, **`polyShiftSum_width`**, `polyT_le`, `tendsto_polyTail`, `polyShift_le`, `polyShift_ge`, the sizes `pgM`, `pgT`, `pgB`, `pgEpsS`, `pgWS`, `pgE` (`tendsto_pgE`), **`polygammaPosEncl_conv`**, `polyNegCore_conv`, `polygammaNegEncl_conv`, `polygammaEncl_conv`, `exists_tail_bound`, `enclRefine_conv`, **`polygammaApprox_bracketConv`**. `PolygammaCertificate`: `polygammaSpecial_spec`, `irrational_polygamma_of_special`, **`polygammaApprox_cert`**. `PolygammaRatBracket`: `polygammaRatNegEncl`, `polygammaRatEncl`, `polygammaRatApprox`, `polygammaRatSpecial`. `PolygammaRatCertificate`: the enclosure specs, `polygammaRatNegEncl_conv`, **`polygammaRatApprox_bracketConv`**, `irrational_polygamma_of_ratSpecial`, **`polygammaRatApprox_cert`**. `PolygammaValues`: `irrational_pi_pow`, `polygammaR_one_eq`, `irrational_polygammaR_one`, `polygammaR_half` (`ψ⁽ⁿ⁾(1/2) = (2^(n+1) − 1) ψ⁽ⁿ⁾(1)`), **`irrational_polygammaR_nat`**, **`irrational_polygammaR_half`**, **`irrational_polygammaR_div_two`** (odd `n`).

<a id="core-54"></a>
### `AzBigExpFloat/Equiv/DigammaWidth`

**The bracket of `ψ` converges** (2026-11-19): `digammaStirlingEncl_width`, `harmonicLoop_ratio`, **`harmonicEncl_width`**, the sizes `dgEpsS`, `dgWS`, `dgE` (`tendsto_dgE`), **`digammaPosEncl_conv`**, `div_sub_div_le`, `AEncl.divPos`, `cotW`, **`digammaCot_width`**, **`digammaReflect_conv`**, `digammaNegEncl_conv`, `digammaEncl_conv`, **`digammaApprox_bracketConv`**. Uniform versions for the zeros of `ψ`: `dgEU`, **`digammaPosEncl_conv_unif`** (on `[α, β]`), `cotW_anti`, **`digammaReflect_unif`**. The specifications `digammaPrecRoundFuel_zivSpec` and `digammaRatPrecRoundFuel_zivSpec` are in `Equiv/Digamma`, `Equiv/DigammaRat`.

<a id="core-55"></a>
### `AzBigExpFloat/Equiv/PochhammerWidth`

**The bracket of Pochhammer's symbol converges** (2026-11-19): `expOf_abs_le_of_lencl` (the exponent handed to `stirlingShifted` stays bounded), `LEncl.toA_of_isEnclPos`, `AEncl.add_level`/`sub_level`, **`lnGammaDiff_conv`** (`t` in an absolute, `q` in a relative width), `risingPiece_conv`, **`pochCoreOf_coreConv`**; `pochSplit_facts`, `pochCore_coreConv`, **`pochhammerPrecRoundFuel_zivSpec`**. Exact-or-loop infrastructure for functions with several loops: **`ZivCases`** (`.congr`, `.sound`, `.complete`, `.of_core`), **`ZivSpec.of_zivCases`**, `CoreConv.ne_zero`, **`CoreConv.recip`**, `pochRealFuel_zivCases`.

<a id="core-56"></a>
### `AzBigExpFloat/Equiv/PochhammerDyadic`

**Rising factorials of rationals that are not dyadic** (2026-11-19), for `q = a/d` with `d` not a power of two: `not_isDyadic_of_padicValRat_neg`, `rat_add_nat_eq`, `not_dvd_num_add`, **`not_isDyadic_prod_rat`** (`(q)ₙ`, `n ≥ 1`), `exists_odd_prime_dvd_num_add`, **`not_isDyadic_inv_prod_rat`** (`1/(q)ₙ`, `n ≥ 4`).

<a id="core-57"></a>
### `AzBigExpFloat/LnBeta`

**`ln \|B(a, b)\|` and the sign of `B(a, b)`** for floats: `lnAbsBetaPrecRound a b p mode : (AzBigExpFloat × Ordering) × Bool`, `lnAbsBeta a b`; and **`ln B(a, b)`** itself, `lnBetaPrecRound a b p mode`, `lnBeta a b` (`NaN` where `B < 0`). `NaN` where `B` is, `+∞` at a zero argument, `−∞` where `B = 0` (`B(+∞, b)`, `a + b` a non-positive integer); `ln \|B(a, 1)\| = −ln \|a\|` by `lnPrecRound` (`negLnAbs`). The generic loop `lnAbsStep`, `lnAbsLoop` (Ziv with fuel on a core giving the sign and an enclosure of the logarithm; the sign returned is that of the level that rounded) on `lnAbsBetaCore`. Proofs (`AzBigExpFloat/Equiv/LnBeta`): `Spec.lnAbsE`, `Spec.lnAbsBeta`, `lnAbsStep_spec`, `lnAbsLoop_spec`, `negLnAbs_eq`, `log_abs_one_div`, `beta_ne_zero`, `lnAbsBetaReal_main`, `lnAbsBetaReal_eq_or`, **`lnAbsBetaPrecRound_eq_or`**, **`lnAbsBetaPrecRound_sign`** (the sign whenever the value is not `NaN`); `Spec.lnBeta`, `Spec.beta_ne_bot`, `Spec.lnAbsBeta_eq_lnBeta`, `Spec.beta_neg_cases`, **`lnBetaPrecRound_eq_or`**. Tests: `AzBigExpFloat/Tests/LnBeta`. Timed 2026-11-18: 0.93 / 2.30 / 22.6 ms at 53 / 200 / 1000 bits. **2026-11-19**: explicit-fuel variants (`…PrecRoundFuel`) and `ZivSpec` instances (`lnAbsBetaPrecRoundFuel_zivSpec`, `lnBetaPrecRoundFuel_zivSpec`, and the `Rat` ones; sound + complete) through `lnAbsLoop_fst`, `lnAbsLoop_eventually` (`Equiv/LnBeta`).

<a id="core-58"></a>
### `AzBigExpFloat/LnBetaRat`

**`ln \|B(a, b)\|` and the sign of `B(a, b)`** for two `AzRat`s: `lnAbsBetaRatPrecRound`, `lnAbsBetaRat`, `negLnAbsRat`, and `lnBetaRatPrecRound`, `lnBetaRat` (`NaN` where `B < 0`); `lnAbsLoop` on `lnAbsBetaEncl` at the enclosures of the rationals. Proofs (`AzBigExpFloat/Equiv/LnBetaRat`): `negLnAbsRat_eq`, `lnAbsBetaRatPrecRound_main`, **`lnAbsBetaRatPrecRound_eq_or`**, **`lnAbsBetaRatPrecRound_sign`**, **`lnBetaRatPrecRound_eq_or`**. Tests: `AzBigExpFloat/Tests/LnBetaRat`. **2026-11-19**: explicit-fuel variants (`…PrecRoundFuel`) and `ZivSpec` instances (`lnAbsBetaPrecRoundFuel_zivSpec`, `lnBetaPrecRoundFuel_zivSpec`, and the `Rat` ones; sound + complete) through `lnAbsLoop_fst`, `lnAbsLoop_eventually` (`Equiv/LnBeta`).

<a id="core-59"></a>
### `AzBigExpFloat/Pochhammer`

- **Pochhammer's symbol `(x)ₙ = x (x+1) ⋯ (x+n−1)`** (DLMF 5.2.4–5.2.5) for a float `x` and `n : Nat`: `pochhammerPrecRound x n p mode`, `pochhammer x n`.
- `(x)₀ = 1`; `(±∞)ₙ`; `0` exactly when a factor vanishes (`pochHasZero`); `pochExact?` (`n ≤ 128`, short `x = N/D`: `∏ (N + jD)/Dⁿ` by one division, on `risingInt`); otherwise Ziv's loop on `pochCore`: `(x)ₙ = (−1)^k (1 − x − k)_k (x + k)_{n−k}` with `k = pochSplit x n`, each rising factorial as `Γ(y+m)/Γ(y) = exp (ΔSt) · P/P′` (`lnGammaDiff`) — cost independent of `n`, no reflection formula.
- Generic core `pochCoreOf X k n bits w` (argument as enclosures, any split `k ≤ n`), shared exact quotient `pochIntQuot`; `pochCore`, `pochApprox`, `pochRealFuel`.
- Proofs (`AzBigExpFloat/Equiv/Pochhammer`): `ascPochhammer_eval_eq_prod`, `prod_add_eq_neg_one_pow`, `prod_add_eq_split`, `lnGammaDiff_spec`, `risingPiece_spec`, `pochSplit_le`, `pochCoreOf_spec`, `pochCore_spec`, `pochHasZero_spec`, `prod_div_pow_eq`, `pochIntQuot_eq`, `mkNorm_div_den_eq`, `pochExact?_eq`, `Spec.pochhammer` (`(ascPochhammer ℝ n).eval`), `pochRealFuel_eq`, **`pochhammerPrecRound_eq`**.
- Tests: `AzBigExpFloat/Tests/Pochhammer`. Timed 2026-11-18: `(1/3)₂₀₀` 0.59 / 1.45 / 15.3 ms at 53 / 200 / 1000 bits; exact path `(1/3)₁₀` 0.009 ms.
- **Specification (2026-11-19)**: `pochhammerPrecRoundFuel` (explicit fuel) and `pochhammerPrecRoundFuel_zivSpec` (`AzBigExpFloat/Equiv/PochhammerWidth`): correct at every fuel.
- **No fuel (2026-12-31)**: the exact product `pochExactAll` stands behind the loop and takes over once it is the cheaper one (`pochLoopFuel`); huge and tiny `x` by `pochNear?`.

<a id="core-60"></a>
### `AzBigExpFloat/PochhammerRat`

**Pochhammer's symbol of a rational**: `pochhammerRatPrecRound q n p mode`, `pochhammerRat q n p` for an `AzRat` `q`. `(q)₀ = 1`; `0` exactly when a factor vanishes (`pochRatHasZero`); `pochRatExact?` (`n ≤ 128`, short `q`: `pochIntQuot`); otherwise Ziv's loop on `pochRatCore` = `pochCoreOf` at `lnGammaRatEncl q`, split `pochRatSplit`. `pochRatApprox`. No fuel (2026-12-31): the exact product stands behind the loop; a `q` whose denominator is a power of two goes to the float function (`dyadicFloat`). Proofs (`AzBigExpFloat/Equiv/PochhammerRat`): `pochRatHasZero_spec`, `pochRatSplit_le`, `pochRatCore_spec`, **`pochhammerRatPrecRound_eq`** (against `Spec.pochhammer`). Tests: `AzBigExpFloat/Tests/PochhammerRat` (against exact `AzRat` products). Untimed. **Specification (2026-11-19)**: `pochhammerRatPrecRoundFuel`, `pochRatSplit_facts`, `pochRatCore_coreConv`, `not_isDyadic_pochRat` (`AzBigExpFloat/Equiv/PochhammerRatCertificate`), `toVal_dyadicFloat`, **`pochhammerRatPrecRoundFuel_zivSpec`** (correct at every fuel; the non-dyadic set is `n ≠ 0 ∧ pochRatSpecial q`).

<a id="core-61"></a>
### `AzBigExpFloat/Factorial`

**The factorial as a float**: `factorialPrecRound (n : AzNat) p mode`, `factorial n p`. The exact `AzNat.factorial` rounded once for `n ≤ gammaIntBound p = 8p + 2048`; `gammaPrecRound` at the exact float `n + 1` beyond. Proof (`AzBigExpFloat/Equiv/Factorial`): **`factorialPrecRound_eq_or`** (correct rounding of `n.toNat !`, or `(nan, .eq)`). Tests: `AzBigExpFloat/Tests/Factorial`. Timed 2026-11-18: `150!` 0.011 ms, `2000!` 0.18 ms, `(10¹⁸)!` 0.49 / 0.74 / 2.8 ms at 53 / 200 / 1000 bits.

<a id="core-62"></a>
### `AzBigExpFloat/FallingFactorial`

**The falling factorial `x (x−1) ⋯ (x−n+1)`** for a float (`fallingFactorialPrecRound x n p mode`, `fallingFactorial x n`) and an `AzRat` (`fallingFactorialRatPrecRound q n p mode`, `fallingFactorialRat q n p`): `(−1)ⁿ (−x)ₙ` — Pochhammer's symbol at `−x`, negated in the opposite rounding mode for odd `n` (`negResult`, `fallingRealFuel`). Proofs (`AzBigExpFloat/Equiv/FallingFactorial`): `prod_sub_eq`, `negResult_roundVal`, `ZivSpec.reflect`, `Spec.fallingFactorial` (`(descPochhammer ℝ n).eval`), `fallingFactorialPrecRoundFuel_eq`, **`fallingFactorialPrecRound_eq`**, **`fallingFactorialRatPrecRound_eq`**. Tests: `AzBigExpFloat/Tests/FallingFactorial`. **Specification (2026-11-19)**: `fallingFactorialPrecRoundFuel`, `fallingFactorialRatPrecRoundFuel`; `negResult_roundVal_opt`, the generic `ZivSpec.reflect` (negated value, opposite mode) and `ZivSpec.comap`, `Spec.fallingFactorial_eq`, `fallingFactorialPrecRoundFuel_eq`, **`fallingFactorialPrecRoundFuel_zivSpec`**, **`fallingFactorialRatPrecRoundFuel_zivSpec`** — Pochhammer's specifications at `−x`, reflected for odd `n`. No fuel since 2026-12-31 (inherited from Pochhammer's symbol).

<a id="core-63"></a>
### `AzBigExpFloat/GenPochhammer`

- **The generalized Pochhammer symbol `Γ(x + y)/Γ(x)`** for floats: `genPochhammerPrecRound x y p mode`, `genPochhammer x y`.
- Integer `y ≥ 0`: `pochRealFuel`; integer `y < 0`: `genPochNegIntFuel` (`genPochPole`, `recipPochIntQuot`, `recipPochExact?`, `recipPochSplit`, generic `recipPochCoreOf`, `recipPochCore`); otherwise `0` at the poles of `Γ(x)`, `NaN` at those of `Γ(x + y)`, and Ziv's loop on `genPochCore` (`lnAbsGammaQuotEncl`, `gammaQuotEnclOf`: two `lnGammaPiece`s, one logarithm, one exponential; generic over enclosures).
- `genPochRealFuel`. Infinite arguments: `NaN`. Proofs (`AzBigExpFloat/Equiv/GenPochhammer`): `Spec.genPochhammerReal`, `Spec.genPochhammer`, `Spec.genPochhammerReal_nat`, `Spec.genPochhammerReal_neg_nat`, `Spec.genPochhammerReal_eq_of_not_pole`, `truncToAzInt_abs_of_int`, `genPochPole_iff`, `recipPochIntQuot_eq`, `recipPochExact?_eq`, `recipPochCoreOf_spec`, `recipPochCore_spec`, **`genPochNegIntFuel_eq`**, `lnAbsGammaQuotEncl_spec`, `gammaQuotEnclOf_spec`, `genPochCore_spec`, `genPochRealFuel_zivCases`, **`genPochhammerPrecRound_eq_or`**.
- Tests: `AzBigExpFloat/Tests/GenPochhammer`. Timed 2026-11-18: `(1/3)_{5/2}` 0.79 / 1.83 / 16.7 ms at 53 / 200 / 1000 bits.
- **Specification (2026-11-19)**: `genPochhammerPrecRoundFuel`; `recipPochSplit_facts`, `recipPochCore_coreConv`; `quotCombine_width`, `quotTerms`, `lnAbsGammaQuotEncl_conv`, **`gammaQuotEnclOf_coreConv`**, `genPochCore_coreConv`; `genPochRealFuel_zivCases`, **`genPochhammerPrecRoundFuel_zivSpec`** (correct at every fuel where the value is undefined or `0`, and where `x`, `y` or `x + y` is an integer).
- **No fuel where `x`, `y` or `x + y` is an integer (2026-12-31)**: **`genPochhammerPrecRound_eq_of_int`**. An integer `y`: the exact quotient `recipPochExactAll` stands behind the loop. A positive integer `x` or `x + y` (`genPochKnown`): the value is irrational (`irrational_gamma_quot`, from `irrational_gamma_rat`), the loop is backed by the certified one (`genPochApprox_cert`).

<a id="core-63a"></a>
### `AzBigExpFloat/PochhammerNear`, `AzBigExpFloat/GenPochhammerNear`

- **Values extremely close to a simple one** (2026-12-31): `value = c · F` with `F` within `2^(−e)` of `1` on a known side. `nearFactor?` and `nearSigned?` round an enclosure of `c` once, with `c` at the open end; `firstSome?` tries a few precisions; the cost does not depend on the exponents.
- `pochNear?` (`pochHuge?`, `pochTiny?`): `(x)ₙ` next to `xⁿ` and `(n − 1)! x`, and the reciprocals.
- `genPochNear?`: `genPochHuge?` (`x^y F`, `F < 1` exactly for `0 < y < 1`), `genPochTinyY?` (`e^(yθ)`, `θ` between two values of `ψ`), `genPochTiny?` (`x/(x + y) · e^(−qy)`, `1/8 ≤ q ≤ 15/16`), `genPochTinyX?` (`|x| ≪ |y| ≪ 1`).
- Estimates (`Equiv/GammaQuotNear`): `log_gamma_mvt`, `psiR_log_bounds` (`ln t − 1/t ≤ ψ(t) ≤ ln t`), `gamma_quot_huge`, `gamma_quot_tiny_y`, `psiR_near_one`, `gamma_quot_tiny`.
- Proofs (`Equiv/PochhammerNear`, `Equiv/GenPochhammerNear`): `nearFactor?_eq`, `nearSigned?_eq`, **`pochNear?_eq`**, `sameCell_spec`, `tinyX_factor`, **`genPochNear?_eq`**.
- Brackets and certificate: `GenPochhammerBracket`, `Equiv/GenPochhammerBracket`, `Equiv/GenPochhammerCertificate` (split off so that the function can import its certificate).

<a id="core-63b"></a>
### `AzBigExpFloat/NearRound`, `AzBigExpFloat/GammaNear`, `AzBigExpFloat/PolygammaNear`

- `NearRound`: `nearFactor?`, `nearSigned?`, `firstSome?`, `nearExp?` (`c e^(±t)` from the size of `t`), `orTry` (an answer, or that of the next path); proofs `Equiv/NearRound`: `nearFactor?_eq`, `nearSigned?_eq`, `near_sides`.
- `GammaNear`: `x = k + d` with an exact `d` (`intSplit?`, `ratSplit?`); generic `gammaNearOf`, `digammaNearOf` on enclosures of `|d|` and of the leading term (`gammaLead`; exact for rationals: `gammaRatLead`, `ratNearEncl`); `gammaNear?`, `digammaNear?`, `gammaRatNear?`, `digammaRatNear?`. `PolygammaNear`: `polygammaNearOf`, `polygammaNear?`, `polygammaRatNear?`. They follow the tiny-argument paths (`k = 0`) in `Gamma`, `GammaRat`, `Digamma`, `DigammaRat`, `Polygamma`, `PolygammaRat`.
- Estimates (`Equiv/GammaNearReal`): `gamma_near_nat`, `gamma_sub_nat`, **`gamma_near_pole`**, `psi_sub_nat`, **`psi_near_pole`**, **`polygamma_near_pole`** (by the recurrences; no reflection formula).
- Proofs (`Equiv/GammaNear`, `Equiv/PolygammaNear`): **`gammaNear?_eq`**, **`digammaNear?_eq`**, **`gammaRatNear?_eq`**, **`digammaRatNear?_eq`**, **`polygammaNear?_eq`**, **`polygammaRatNear?_eq`**.

<a id="core-63c"></a>
### `AzBigExpFloat/BetaNear`, `AzBigExpFloat/PsiCell`

- `BetaNear`: `linProd`, `shiftEncl` (enclosures of `Γ(x + k)/Γ(x)`); `betaNearOf` (`B(k + d, b) = c e^(d(θ₁ − θ₂))`, the side from two enclosures of `ψ`), `betaNear2Of` (`B(k + x, l + y) = R e^(−xyξ)`); leading terms `betaLead`, `betaLead2`, and exactly for rationals `betaRatLead`, `betaRatLead2`; `betaPoles?` (two tiny arguments of any exponents, by quotients of exact sums); `nearSplit?`, `betaNear?`, `betaRatNear?`. They precede the certified loops of `betaPrecRound`, `betaRatPrecRound`. `betaLongInt?`, `betaRatLongInt?`: the exact quotient for an integer `b ≤ 64` and a long `a` next to an integer.
- `PsiCell`: `sameCell`, `psiOn` (moved out of `GenPochhammerNear`).
- Estimates (`Equiv/BetaNearReal`): `shiftProd`, `gamma_shift`, `psiR_sub_le`, `psiR_slope`, **`gamma_triple`** (`Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) = e^(−xyξ)`, `ξ = π²/6` up to `4(|x| + |y|)`), **`gamma_near_log`**.
- Proofs (`Equiv/BetaNear`): `shiftEncl_spec`, `betaNearOf_eq`, `betaNear2Of_eq`, **`betaNear?_eq`**, **`betaRatNear?_eq`**.

<a id="core-64"></a>
### `AzBigExpFloat/GenPochhammerRat`

**`Γ(x + y)/Γ(x)` for `AzRat`s `x`, `y`**: `genPochhammerRatPrecRound x y p mode`, `genPochhammerRat x y p`; the cases of the float function on the reduced fractions: `pochhammerRatPrecRound` (integer `y ≥ 0`), `genPochRatNegIntFuel` (`genPochRatPole`, `recipPochIntQuot`, `recipPochRatApprox` on `recipPochCoreOf`), `genPochRatApprox` on `gammaQuotEnclOf`. Proofs (`AzBigExpFloat/Equiv/GenPochhammerRat`): `genPochRatPole_iff`, **`genPochRatNegIntFuel_eq`**, **`genPochhammerRatPrecRound_eq_or`** (against `Spec.genPochhammerReal`). Tests: `AzBigExpFloat/Tests/GenPochhammerRat`. Timed 2026-11-18: `(1/3)_{5/2}` 0.84 / 1.89 / 17.1 ms at 53 / 200 / 1000 bits; integer `y = −200` 0.04 ms. **Specification (2026-11-19)**: `genPochhammerRatPrecRoundFuel`, `recipPochRat_coreConv`, `genPochhammerRatPrecRoundFuel_cases`, **`genPochhammerRatPrecRoundFuel_zivSpec`**. **No fuel where `x`, `y` or `x + y` is an integer (2026-12-31)**: `genPochRatKnown`, `genPochRatApprox_cert` (`AzBigExpFloat/Equiv/GenPochhammerRatCertificate`), **`genPochhammerRatPrecRound_eq_of_int`**; two denominators that are powers of two go to the float function.

<a id="core-65"></a>
### `AzBigExpFloat/Polygamma`

- **The polygamma functions `ψ⁽ⁿ⁾(x)`** (DLMF §5.15): `polygammaPrecRound n x p mode`, `polygamma n x`, `trigammaPrecRound`, `trigamma` (`n = 1`; one algorithm for all `n ≥ 1`; `n = 0` is `digammaPrecRound`).
- `ψ⁽ⁿ⁾(+∞) = 0`; at `0` `(−1)ⁿ⁺¹∞`; at the negative integers `+∞` (odd `n`) or `NaN` (even `n`).
- `polygammaTiny?` (one test next to the pole at `0`, cost independent of the exponent); Ziv's loop with fuel on `polygammaEncl` from `polygammaStart` bits.
- Bracket (`AzBigExpFloat/PolygammaBracket`): `Encl.powBin` (powers by repeated squaring), `polyTermEncl`, `polySumLoop`, `polyStirlingEncl` (asymptotic series 5.15.8–9 in tangent numbers), `powUp`, `polyShiftLoop`, `polyShiftSum` (shift sum taken once, rounded down, upper end by a factor), `polyShift`, `polyWork`, `polygammaPosEncl` (`x > 0`), `polygammaNegEncl` (`x < 0`: the recurrence in positive terms for a short shift, else three positive arguments; no reflection formula), `polygammaEncl`, `enclAccuracy`, `polygammaEnclFor` (a second evaluation with the missing bits where digits cancel).
- Theory (`Theory/Transcendental/PolygammaStirling`): `polygammaR`, `polygamma_ofReal`, `hasSum_polygammaR`, `polygammaR_add_one`, `polygammaR_add_nat`, `polygammaR_reflect`, `polygammaR_neg_sum`, `polyStirRem`, `polyStirRem_eq` (remainder as an integral of `B̃_{2N} − B_{2N}`), `polyTermT`, `polygammaR_eq_sum_add` (series with remainder bound), `polyNu`, `polyVTerm`, `polyNu_eq_sum_add`, `polygammaR_near_zero`.
- Proofs (`AzBigExpFloat/Equiv/PolygammaBracket`, `AzBigExpFloat/Equiv/Polygamma`): `polyTermEncl_spec`, `polySumLoop_spec`, `polyStirlingEncl_spec`, `powUpAux_spec`, `powUp_spec`, `poly_single`, `shift_factor_le`, `polyShiftLoop_spec`, `polyShiftSum_spec`, `polyWork_bounds`, `polygammaEnclFor_spec`, `polygammaPosEncl_spec`, `polygammaNegEncl_spec`, `IsEnclPos.powBin`, `polygammaEncl_spec`, `Spec.polygamma`, `polygammaTiny?_eq`, **`polygammaPrecRound_eq_or`**.
- Tests: `AzBigExpFloat/Tests/Polygamma`. Timed 2026-11-18: `ψ′(1/3)` 0.34 / 1.04 / 12.5 ms at 53 / 200 / 1000 bits; tiny path 0.008 ms.
- **2026-11-19**: `…PrecRoundFuel` (explicit fuel), the backed certified loop for an odd `n` at positive integers and half-integers, and the `ZivSpec` instances `polygammaPrecRoundFuel_zivSpec`, `polygammaRatPrecRoundFuel_zivSpec` (`n ≠ 0`).

<a id="core-66"></a>
### `AzBigExpFloat/PolygammaRat`

**`ψ⁽ⁿ⁾(q)` for an `AzRat` `q`**: `polygammaRatPrecRound n q p mode`, `polygammaRat n q p`, `trigammaRatPrecRound`, `trigammaRat` (`n = 0` is `digammaRatPrecRound`). The pieces of the float function on roundings of exact rationals: `q` for `q > 0`; for `q < 0` the rationals `q + m`, `1 − q − m` in `(0, 1)` and `1 − q` (`polygammaRatNegEncl`: recurrence in positive terms for small `m`, three positive arguments beyond). Special values as for a float (at `0` and the negative integers `+∞` for odd `n`, `NaN` for even; `polygammaRatLimPrecRound` gives `−∞` at `0` for even `n`). Tiny path `polygammaRatTiny?` = `polygammaTinyOf` on the roundings of `|q|`; second evaluation `enclRefine`. Fuel-based: `polygammaRatPrecRound_eq_or` (`Equiv/PolygammaRat`). **2026-11-19**: `…PrecRoundFuel` (explicit fuel), the backed certified loop for an odd `n` at positive integers and half-integers, and the `ZivSpec` instances `polygammaPrecRoundFuel_zivSpec`, `polygammaRatPrecRoundFuel_zivSpec` (`n ≠ 0`).

<a id="core-67"></a>
### `AzBigExpFloat/GammaConstants`

**The constants `Γ(1/4)` and `Γ(1/3)`** by the AGM: `gammaOneQuarterPrecRound p mode`, `gammaOneQuarter p`, `gammaOneThirdPrecRound p mode`, `gammaOneThird p`. `Γ(1/4)² = 2π√(2π)/AGM(1, √2)`, `Γ(1/3)³ = 2∛2 π²/AGM(√((√3 + 3/2)/2), √√3)` (`Theory/Transcendental/GammaAGM`: one substitution `t = (1 + s²)ⁿ − 1` in the Beta integral DLMF 5.12.3, and a Landen step with complex-conjugate parameters, `integral_quarticKernel`). Enclosure operations `Encl.sqrt`, `Encl.cbrt`, `Encl.agm`. Fast paths of `gammaPrecRound` (float `1/4`, `isQuarter`) and `gammaRatPrecRound` (`1/4`, `1/3`, `isUnitFraction`). Fuel-based (`agmFuel`; irrationality needs Chudnovsky's theorem): `gammaOneQuarterPrecRound_eq_or`, `gammaOneThirdPrecRound_eq_or` (`Equiv/GammaConstants`, which also holds `lnGammaApproxOf_spec`). **Since 2026-11-19 free of fuel** (`zivLoopBacked`, the certificates of `Equiv/AgmConstants`): `gammaOneQuarterPrecRound_eq`, `gammaOneThirdPrecRound_eq`; the enclosures are in `AzBigExpFloat/AgmConstants`.

<a id="core-68"></a>
### `Theory/Feldman/Dirichlet`, `Theory/Feldman/Liouville`

**Fel'dman 1951, §1, Lemmas 1–5** (towards the transcendence measure of `π` and Chudnovsky's theorem; ledger `docs/chudnovsky_plan.md`). `dirichlet_box`, `dirichlet_box_rpow` (Lemma 1: small values of real linear forms at a nonzero integer point); `mahlerMeasure_le_of_coeff_le`, `norm_leadingCoeff_mul_prod_le`, `norm_leadingCoeff_mul_prod_one_add_le` (Lemmas 2, 3: products of roots, via the Mahler measure); `liouville_int`, `liouville_gaussian` (Lemma 4: Liouville's inequality for `R(ξ)` and `Q₁(ξ) + iQ₂(ξ)`, `ξ` a root of an irreducible integer polynomial, via the resultant); `norm_aeval_ge_dist_root` (Lemma 5: `|p(ζ)|` from the distance to the nearest root).

<a id="core-69"></a>
### `Theory/Feldman/Interpolation`

**Fel'dman 1951, Lemma 6** with the bounds (26)–(28): `l1_le_of_iteratedDeriv_le` — for `f(z) = ∑_{l<q} P_l(z) e^{lz}`, `deg P_l < q₀`, `|f⁽ˢ⁾(2πix)| ≤ ε` (`s < q`, `x < q₀`) gives `‖P_l‖₁ ≤ 2^q (1 + q₀)^q q₀ 2^{q₀} ε`. The `ℓ¹` norm `l1` of a complex polynomial (sub-multiplicative, derivative, rescaling); Lagrange basis at `0..m−1`: `l1_lagrange_basis_le` (`≤ C(m, x+1)`), `l1_le_of_eval_le`; operators `shiftD l = D + l`, `moment_eq` (binomial inversion), `iteratedDeriv_expPoly`.

<a id="core-70"></a>
### `Theory/Feldman/Hermite`

**Fel'dman 1951, Lemma 7** (Hermite interpolation with small data), without contour integrals over a domain with holes. `exists_eq_prod_mul` (an entire function with zeros `s` is `∏(z − b)·G`, by `dslope` and `analyticOrderAt`), `norm_le_of_zeros` (Schwarz's lemma with zeros); `taylorAt`, `exists_taylor_remainder`, `VanishTo`; the Hermite interpolant `hermH = ∑ Q_x V_x` (`hermQ`, `hermV`), `vanishTo_sub_hermH`, `norm_hermH_le`; **`norm_le_of_small_jets`**: `|φ⁽ⁱ⁾(a_x)| ≤ δ` (`i < T`, `x ∈ I`) ⟹ `|φ(z)| ≤ E + (L_z/d)^(T|I|)(M + E)`, `E = |I| L^(T(|I|−1)) T (δe^ρ/D)(L/ρ)^T`.

<a id="core-71"></a>
### `Theory/Feldman/ExpPoly`, `Theory/Feldman/Auxiliary`, `Theory/Feldman/Extrapolation`, `Theory/Feldman/Theorem3`

**Fel'dman 1951, Theorem 3**: `π` is not well approximated by algebraic numbers. **`feldman_theorem3`**: for `ξ` a root of an irreducible `p ∈ ℤ[X]` of degree `n ≥ 1`, height `≤ H`, and naturals `N ≥ n`, `b ≥ 1` with `(n+1)H ≤ 2^(Nb)`, `2^23 N b ≤ 2^b`: `|ξ − π| ≥ 2^(−Φ)`, `Φ = 4b(84000Nb)(29568nb)` (constants not optimized; `exp(−O(nN log³N))` against Fel'dman's `nN ln²N`). `ExpPoly`: more `l1`, integrality `shiftDZ`, `reI`/`imI`. `Auxiliary`: the auxiliary function `auxF`, `auxV` (`= f⁽ˢ⁾(πix)` at `π`, a Gaussian-integer polynomial in `ξ` at `ξ`: `auxV_eq_aeval`, `auxQ`), bounds. `Extrapolation`: Lemma 7 at the nodes `πix` (`extrapolate`, `extrapolate_deriv`). `Theorem3`: `Thm3Data` (a counterexample with parameters and exponent inequalities), `auxV_ξ_eq_zero` (Liouville), `exists_y` (Dirichlet), `zero_step` (Lemma B), `false_of_zero` (Lemma 6 + Liouville), `Thm3Data.false`.

<a id="core-72"></a>
### `Theory/Feldman/Theorem4`

**Fel'dman 1951, Theorem 4: a transcendence measure of `π`**, and **`π` is transcendental**. `one_le_norm_aeval_pi_irreducible` (nearest root by Lemma 5, then Theorem 3; size by the Mahler measure), `feldman_theorem4_mahler` (induction on the factorization: the exponent `κ·deg` is additive, the Mahler measure multiplicative), **`pi_measure`**: `P ≠ 0`, `deg P ≤ t`, height `≤ 2^t`, `b = 2 size t + 30` ⟹ `1 ≤ |P(π)|·2^(κ(t,b)·t)`, `κ = 1 + b + 2tb + 9934848000·t·b³` (`kappa`) — `|P(π)| ≥ exp(−O(t² log³ t))`, transcendence type `≤ 2 + ε` of `ℚ(π)`; **`transcendental_pi`**, `transcendental_pi_real` (`Transcendental ℤ π`, not in Mathlib).

<a id="core-73"></a>
### `Theory/Chudnovsky/Zeta`, `Theory/Chudnovsky/QuasiPeriod`, `Theory/Chudnovsky/Values`

**The Weierstrass zeta function** on Mathlib's `PeriodPair` (towards Chudnovsky's theorem; ledger `docs/chudnovsky_plan.md`). `weierstrassZeta L` (`ζ = ∑ (1/(z−l) + 1/l + z/l²)`, `zetaExcept`), `differentiableOn_weierstrassZeta`, **`deriv_weierstrassZeta`** (`ζ′ = −℘`), `weierstrassZeta_neg`; quasi-periods `quasiPeriod L l`, **`weierstrassZeta_add_coe`** (`ζ(z + l) = ζ(z) + η(l)`), `quasiPeriod_add`, `quasiPeriod_int_combo`, `quasiPeriod_eq_two_mul_zeta_half`, `weierstrassZeta_half_add`; `halfValue L = e₁ = ℘(ω₁/2)`, `four_mul_halfValue_cube`, `derivWeierstrassP_half`, values at `ω₁/2 + l`; **`deriv_derivWeierstrassP`** (`℘″ = 6℘² − g₂/2`).

<a id="core-74"></a>
### `Theory/Chudnovsky/EtaG2`, `Theory/Chudnovsky/CM`

**Quasi-periods of the CM lattices, without contour integrals.** `pairOf τ` (the period pair `(1, τ)`), **`quasiPeriod_one_eq_G2`**: `η(1) = G₂(τ)` (Mathlib's conditionally convergent `EisensteinSeries.G2`; the difference of the series of `ζ(τ/2 + 1)` and `ζ(τ/2)`, telescoped in `n`). Homogeneity for `cΛ = Λ`: `weierstrassZeta_mul`, `weierstrassP_mul`, `quasiPeriod_mul`, `G_mul`. `G2_I` (`G₂(i) = π`), `G2_rho` (`G₂(ρ) = 2π/√3`) from `G2_S_transform`. `latI`, `latRho`: `quasiPeriod_latI_one = π`, `quasiPeriod_latI_I = −iπ`, `g₃_latI = 0`; `quasiPeriod_latRho_one = 2π/√3`, `quasiPeriod_latRho_rho`, `g₂_latRho = 0`.

<a id="core-75"></a>
### `Theory/Chudnovsky/RealStructure`, `Theory/Chudnovsky/Transfer`

`RealStructure`: conjugation symmetry (`weierstrassP_conj`, `℘` real on `ℝ` and on `Re z = 1/2` for a conjugation-stable lattice; `latI_conj_mem`, `latRho_conj_mem`) and mean values (`integral_weierstrassP_segment`: `∫₀¹ ℘(z₀ + tv) v dt = ζ(z₀) − ζ(z₀ + v)`). `Transfer`: **transfer of a transcendence measure to an algebraic extension** — for `R(ϖ, e) = 0` of minimal `Y`-degree `d` and `M ∈ ℤ[X][Y]` with `M(ϖ, e) ≠ 0`, the determinant `𝒟 = det transM ∈ ℤ[X]` (`compMat`, `transM`, eigenvector `powVec`) is nonzero with `𝒟(ϖ) = δ^D M(ϖ, e)·(adj b)₀` (`det_transM_ne_zero`, `evX_det_transM`), and sizes linear in those of `M` (`Sz`, `MSz`, `Sz_det`); packaged as **`transfer`**.

<a id="core-76"></a>
### `Theory/Chudnovsky/Derivation`, `Theory/Chudnovsky/PairMeasure`

`Derivation`: `ℓ¹`-norm `ml1` of multivariate integer polynomials (`ml1_mul_le`), size of a derivation (`totalDegree_mkDerivation_le`, `ml1_mkDerivation_le`, iterates), the derivation `dD c` on `ℤ[Z, P, P′, T, Y, W]` with `iteratedDeriv_aeval`: the `n`-th derivative of `Q(2z, ℘, ℘′, 2ζ, e, ϖ)` is `(dD c)ⁿ Q` at the same point when `g₂ = 2ce²`. `PairMeasure`: `HasMeasure ϖ c` (`|P(ϖ)| ≥ 2^(−c t² (size t)³)`), `hasMeasure_pi`, **`transfer_measure`** (measure for polynomials in `(ϖ, e)` when `e` is algebraic over `ℚ(ϖ)`), `exists_hasMeasure_two_pi_div_sqrt_three`, `PairMeasure ϖ e τ c` (values `A(ϖ,e) + τB(ϖ,e)`, `τ` imaginary quadratic; norm trick `pairMeasure_of`) and **`exists_pairMeasure`**: a measure for `ϖ` plus any algebraic relation between `ϖ` and `e` gives a pair measure.

<a id="core-77"></a>
### `Theory/Chudnovsky/Schwarz`, `Theory/Chudnovsky/Bounds`, `Theory/Chudnovsky/AuxFunction`

The analytic side of the core. `Schwarz`: Schwarz's lemma with zeros on a bounded open set (`norm_le_of_zeros_on`, `norm_le_of_zeros_finset`) and removable singularities with local representatives (`exists_extension`). `Bounds`: for `|τ| = 1`, `|Re τ| ≤ 1/2`, coordinates `coA`, `coB`, the parallelograms `Upar K` (frontier at distance `≥ 1/4` from the lattice, `far_of_frontier`), their lattice points `latS K`, and `exists_weierstrassP_bound`, `exists_weierstrassZeta_bound` (`℘` bounded, `ζ` of linear growth away from the lattice, by periodicity and compactness). `AuxFunction`: `PhiC = ∑ c i j k (2z)^i ℘^j (2ζ)^k`, the pole-cancelling product `poleE`, holomorphic extensions `exists_pExt`, `exists_qExt`, `exists_psi`, and the two estimates **`schwarz_PhiC`**, **`cauchy_PhiC`** (zeros of order `N` at the points of `Z` make all derivatives at the points `1/2 + m + nτ` small).

<a id="core-78"></a>
### `Theory/Chudnovsky/Rep`, `Theory/Chudnovsky/Start`, `Theory/Chudnovsky/Independence`

The arithmetic side. `Rep`: numbers `A(ϖ,e) + τA′(ϖ,e)` with sizes (`Rep`, multiplicative bound `Rep.mul`, `Rep_aeval`, conversion `exists_bivariate`, **`Rep.dichotomy`**: zero or `≥ 2^(−cT²(size T)³)` under a pair measure). `Start`: the structure **`CMData`** (CM lattice `ℤ + ℤτ`, `τ² = pτ − q`, `η(τ) = (u + vτ)η(1)`, `g₂ = 2ce²`), the values at `1/2 + m + nτ` (`pt_wpt`, `rep_ptH`), the polynomial `polyQ` of the auxiliary function (`aeval_polyQ`, `iteratedDeriv_PhiC_wpt`, `rep_value`) and the Dirichlet start **`exists_start`**. `Independence`: `z`, `℘`, `ζ` are algebraically independent functions (**`CMData.coef_eq_zero`**; `infinite_image_weierstrassP` by the open mapping theorem).

<a id="core-79"></a>
### `Theory/Chudnovsky/Core`, `Theory/Chudnovsky/Parameters`, `Theory/Chudnovsky/Theorem`

`Core`: stages `Nst s = 2^(16s)`, `Hst s = 2^(10s)`, the parameter structure `Params`, and **`CMData.core_false`**: a pair measure for `(ϖ, e)` is contradictory (`dich`, `step_false`; all derivatives of the auxiliary function vanish at `1/2`). `Parameters`: **`exists_params`** (pure arithmetic of exponents; `s₀ = 100 + cst + γ`). `Theorem`: **`CMData.ev2_ne_zero`** — Chudnovsky's theorem for a CM lattice whose quasi-period has a Fel'dman-type measure: `ϖ` and `℘(1/2)` are algebraically independent — and **`chudnovsky_rho`**: `2π/√3` and `℘(1/2)` of `ℤ[ρ]` are algebraically independent.

<a id="core-80"></a>
### `Theory/Chudnovsky/AlgOver`, `Theory/Chudnovsky/HalfPeriod`, `Theory/Chudnovsky/AxisODE`, `Theory/Chudnovsky/PeriodRho`, `Theory/Chudnovsky/GammaThird`

Periods as Gamma values. `AlgOver ϖ x` (algebraic over `ℤ[ϖ]`; closure under `mul`, `pow`, `inv`, `of_pow`, `of_mul` from Mathlib; `CMData.not_algOver`, `irrational_of_not_algOver`). `HalfPeriod`: for a real solution of `f′² = 4f³ − af − b` on `(0, ℓ]` with a pole at `0`: `gt_or_const` and **`half_period_integral`** (`∫_{t > f(ℓ)} dt/√(4t³ − at − b) = ℓ`). `AxisODE`: `℘` along the real and the imaginary axis of a conjugation-stable lattice (`axF`, `axQ`, `hasDerivAt_axF`, `axQ_sq`, `axF_pole`, `axF_not_const`). `PeriodRho`: for `ℤ[ρ]`, `integral_rho_real`, `integral_rho_imag`, `Iplus = ∫₁^∞ du/√(u³−1) = Γ(1/3)³/(2·2^(1/3)·π)` and **`rhoE_cube`** (`℘(1/2)³ = Γ(1/3)¹⁸/(256π⁶)` or `−Γ(1/3)¹⁸/(6912π⁶)`). `GammaThird`: **`not_algOver_gamma_one_third`** (`Γ(1/3)` is not algebraic over `ℤ[2π/√3]`) and **`irrational_gamma_one_third`**.

<a id="core-81"></a>
### `Theory/Chudnovsky/PeriodI`, `Theory/Chudnovsky/GammaValues`

`PeriodI`: the lattice `ℤ[i]` — mean value `π` of `℘` on `Re z = 1/2` (`integral_gyI`), `exists_g₂_latI`, **`g₂_latI`** (`g₂ = 4℘(1/2)²`, `latI_real_axis`), `integral_i_real` and **`iE_eq`** (`8π℘(1/2) = Γ(1/4)⁴`). `GammaValues`: the CM data `cmI`, **`not_algOver_gamma_one_quarter`** (`Γ(1/4)` is not algebraic over `ℤ[π]`), the same for `Γ(3/4)` and for `Γ(2/3)`, `Γ(1/6)`, `Γ(5/6)` over `ℤ[2π/√3]` (reflection and duplication), `irrational_gamma_frac`, `irrational_gamma_add_int` and **`irrational_gamma_of_den`**: `Γ(q)` is irrational for every rational `q` with denominator 2, 3, 4 or 6.

<a id="core-82"></a>
### `Theory/Chudnovsky/BetaValues`

**Irrational values of the Beta function** (2026-11-19): `gamma_add_int_eq` (`Γ(x + n) = ρ Γ(x)`, `ρ ∈ ℚ^×`); `irrational_beta_of_add_eq_nat` (`a + b` a positive integer: `π / sin (π a)`); the degree `GDeg ϖ g x d` (`x = g^d ·` a nonzero number algebraic over `ℤ[ϖ]`) with `GDeg.mul`, `.div`, `.rat_mul`, **`GDeg.irrational`**; `gdeg_gamma_three_quarters`, `gdeg_gamma_two_thirds`, `gamma_third_sq`, `gdeg_gamma_one_sixth`, `gdeg_gamma_five_sixths`, `gdeg_gamma_div_four`, `gdeg_gamma_div_six` (`deg4`, `deg6`); **`irrational_beta_div_four`**, **`irrational_beta_div_six`**, **`irrational_beta_of_den`** (rational `a`, `b` not integers; `a + b` a positive integer, or not an integer with denominators both dividing `4` or both dividing `6`).

<a id="core-83"></a>
### `AzBigExpFloat/Catalan`

**Catalan's constant `G`**: `catalanConstantPrecRound p mode`, `catalanConstant p`. `G = √3·π·(A/4) + 3S/8` with `A = ∑ 1/((2k+1)3^{k+1})`, `S = ∑ 1/((2k+1)²C(2k,k))` (`Theory/Transcendental/Catalan`); `catalanBracket w` (`AzBigExpFloat/CatalanBracket`): `⌊(w+10)/2⌋+1` terms of `S` and `2(⌊(w+10)/3⌋+1)` terms of `A` summed exactly by binary splitting (`AzNat/HypSplit`), bracketed at `w+16` bits (`seriesBracket`), `√3` by floor/ceiling, `π` by `piBracket`, upper end `+2^(−w−10)` for the tails. **Fuel-free**: certified Ziv loop from the irrationality of `G` (`Theory/Transcendental/CatalanIrrational`). UNTIMED. Benchmark: `az_float_catalan`.

<a id="core-84"></a>
### `AzBigExpFloat/LambertW`

**The real Lambert `W` function** (DLMF §4.13): `lambertW0PrecRound x p mode` (`W₀`, `x ≥ −e⁻¹`), `lambertWm1PrecRound x p mode` (`W₋₁`, `−e⁻¹ ≤ x < 0`), `lambertW0Float x`, `lambertWm1Float x` (nearest at the precision of `x`; the unsuffixed names are the real functions of `Texts/DLMF/Chapter4/Section13Real`); **for an `AzRat`** `lambertW0RatPrecRound q p mode`, `lambertWm1RatPrecRound q p mode`, `lambertW0Rat q p`, `lambertWm1Rat q p`. The float and rational drivers share the three Ziv loops `lambertW0Pos xAt h`, `lambertW0Neg xAt h`, `lambertWm1Neg xAt h` over an enclosure function `xAt` of the target (`floatAt x`, `ratAt q`) and a bundled proposition `h : PosTarget xAt`/`NegTarget xAt` (the target is real, rational, enclosed, of the right sign). Special values: `W₀ (+∞) = +∞`, `W₀ 0 = 0`, `W₋₁ (0⁻) = −∞`, `NaN` below `−e⁻¹` (decided by the certified search `qEncl` on the sign of `1 + e x`; a float is never `−e⁻¹`) and outside the domains. Ziv's loop without fuel on `lambertApprox`, certified by the irrationality of the roots for rational `x ≠ 0`. Tests: `AzBigExpFloat/Tests/LambertW`, `AzBigExpFloat/Tests/LambertWRat`. Benchmark: `az_float_lambert`.

<a id="core-85"></a>
### `AzBigExpFloat/Equiv/LambertW`

`Spec.lambertW0`, `Spec.lambertWm1 : EReal → Option EReal` and their evaluation lemmas; `lambertW0Pos_eq`, `lambertW0Neg_eq`, `lambertWm1Neg_eq` (the shared loops for any enclosed rational target); **`lambertW0PrecRound_eq`**, **`lambertWm1PrecRound_eq`** (`= liftVal Spec.… x p mode`), **`lambertW0RatPrecRound_eq`**, **`lambertWm1RatPrecRound_eq`** (`= roundVal p mode (Spec.… q)`), every mode, no fuel.

<a id="core-86"></a>
### `AzBigExpFloat/TreeT`

**The tree function** `T(x) = −W(−x)` (DLMF §4.13, `T e^(−T) = x`), both real branches, named after those of `W`: `T₀(x) = −W₀(−x)` (`x ≤ e⁻¹`, values `≤ 1`): `treeT0PrecRound x p mode`, `treeT0Float x`, `treeT0RatPrecRound q p mode`, `treeT0Rat q p`; `T₋₁(x) = −W₋₁(−x)` (`0 < x ≤ e⁻¹`, values `≥ 1`): `treeTm1PrecRound`, `treeTm1Float`, `treeTm1RatPrecRound`, `treeTm1Rat` — `W` of the negated argument in the negated mode, negated, the comparison swapped. `T₀`: `NaN` above `e⁻¹` and at `+∞`, `T₀(−∞) = −∞`, `T₀(0) = 0`; `T₋₁`: `NaN` outside `[0, e⁻¹]`, `T₋₁(0) = +∞`. Fuel-free like `W`. Proofs (`AzBigExpFloat/Equiv/TreeT`): `Spec.treeT0`, `Spec.treeTm1` (`= (Spec.lambertW… (−a)).map (−·)`; `Spec.treeT0_coe_of_le` ties `T₀` to `Azurite.DLMF.treeT`, `Spec.treeTm1_coe_of_mem`, and the `NaN`/`±∞` cases), `roundVal_map_neg` (`roundVal_neg` for every value, `NaN` and `±∞` included), **`treeT0PrecRound_eq`**, **`treeTm1PrecRound_eq`**, **`treeT0RatPrecRound_eq`**, **`treeTm1RatPrecRound_eq`**. Tests: `AzBigExpFloat/Tests/TreeT`.

<a id="core-87"></a>
### `AzBigExpFloat/WrightOmega`

**The Wright `ω` function on the real line** (DLMF 4.13.1_2): `ω(x) = W₀(eˣ)`, the positive root of `y + ln y = x`: `wrightOmegaPrecRound x p mode`, `wrightOmegaFloat x` (nearest at the precision of `x`; the unsuffixed `wrightOmega` is the complex function of `Texts/DLMF/Chapter4/Section13Omega`), `wrightOmegaRatPrecRound q p mode`, `wrightOmegaRat q p`. One Ziv loop `wrightOmegaLoop xAt eAt h` (`zivLoopCertified`, no fuel) over the enclosure functions of `x` and of `eˣ` and a bundled `h : OmegaTarget xAt eAt`. `ω(+∞) = +∞`, `ω(−∞) = 0`, `ω(1) = 1` exactly (the only rational argument with a rational value); large arguments through `wrightOmegaHuge?`. `eˣ` is never formed on the main path: the cost is about two logarithms. Proofs (`AzBigExpFloat/Equiv/WrightOmega`): `Spec.wrightOmega`, `wrightOmegaLoop_eq`, **`wrightOmegaPrecRound_eq`** (`= liftVal Spec.wrightOmega x p mode`), **`wrightOmegaRatPrecRound_eq`**. Tests: `AzBigExpFloat/Tests/WrightOmega`, `AzBigExpFloat/Tests/WrightOmegaRat`. Timed 2026-11-18: 0.32 / 0.53 / 1.52 ms at 53 / 200 / 1000 bits (`az_float_families family:misc`).

<a id="core-88"></a>
### `AzBigExpFloat/WrightOmegaBracket`

**The brackets of `ω`**: `enclOfFloor`, `expAt x`, `expRatAt q` (enclosures of `eˣ` from one rounding down at `P + 2` bits), `isOne`; the *unverified* candidate `omegaCandidate` (`omegaSeed`: `Float` Newton steps or `eˣ`/`x − ln x` at 64 bits; `omegaRefine`: `logSeedStep` on a schedule planned backwards, to half the bits wanted); `omegaEncl X n P` = `n − [D]·[c₁, c₂]` with `D` the enclosure of the residual `n + ln n − x` (one `lnOfEncl`) and `[c₁, c₂]` enclosing `t/(1 + t)` between `n` and `ω` — width of order `d²`; `omegaWork`; `wrightBracketMain` (the enclosure when narrower than `2^(−w)` relative, else `lambertBracket` at `eˣ`, for the termination proof only); `omegaNegTest`, `omegaNegEncl` (a very negative `x`: `[eˣ − e^(2x), eˣ − e^(2x) + 2e^(3x)]` directly); `wrightBracket` (the latter when the test holds), `wrightApprox`; `wrightOmegaHuge?` (`x − ln x < ω(x) < x`, the exact end at the open side). Proofs (`AzBigExpFloat/Equiv/WrightOmegaBracket`): `enclOfFloor_spec`, `expAt_encl`, `expRatAt_encl`, `isOne_iff`, `omegaMul_upper/lower`, **`omegaEncl_spec`** (any positive candidate), `omegaEps`, `tendsto_omegaEps`, `wrightBracketMain_spec`, `nonpos_of_omegaNegTest`, `exists_omegaNegTest_false`, `omegaNegEncl_spec`, `omegaNegWidth`, `wrightEps`, `tendsto_wrightEps`, `wrightBracket_spec`, `wrightApprox_spec`, `OmegaTarget`, `omegaSideCert`, `omegaZivCert`, `wrightOmegaHuge?_eq`.

<a id="core-89"></a>
### `AzBigExpFloat/LambertWBracket`

- **The brackets of `W₀`, `W₋₁`** for a target given by an enclosure function `xAt : Nat → AzBigExpFloat × AzBigExpFloat` (precision ↦ floats below and above `x`: `floatAt x = fun _ => (x, x)`, `ratAt q` = the `Floor`/`Ceiling` roundings): an *unverified* Halley candidate (`halleyCandidate`: `Float` seed or the branch-point series `−1 ± p − p²/3 + 11p³/72 − 43p⁴/540`, `p = √(2q)`, refined by `lambertHalleyStep` at precisions `64 + ℓ, 128 + ℓ, …, W + ℓ`, the loss margin `ℓ = 2 compBits + 16`) verified by the mean value theorem — `mulExpBracket n P` encloses `n eⁿ`, `mvtDelta ≥ \|x − n eⁿ\|`, and `mvtRound` intersects the interval with `[n ± δ/D]` for a lower bound `D = dist(−1, I) · derivLowerExp` of the derivative `\|(1 + t) eᵗ\|` on it (`derivLowerExp a n elo0 = elo0 (1 + a − n) ≤ eⁿ e^(a−n) = eᵃ` from the candidate's own exponential, or `eᵃ` at 64 bits when that factor is not positive; three rounds, `mvtRounds`); if the result misses the target width `max(\|a₀\|, \|b₀\|) 2^(−w−1)` the fallback is `bisectGrid`, a bisection on the dyadic grid `2^e ℤ` (`gridBisectStep`, `gridOf`, `gridFloats`) whose sides are decided by the certified search `sideOf`/`sideAt`.
- **Certified searches** `findSome f h` (the first `f k = some _`, the certificate `h` erased).
- **Domain**: `qBounds`, `qAt`, `qEncl`, `qTight` (the sign and an enclosure of `q = 1 + e x` from the bracket of `e`; `qTight` re-encloses at `128 + 2 compBits` bits only near the branch point), `compBits` (`≈ −lg(q)/2 + 2` extra bits near the branch point), `lambertWork w = max (w + 10 + compBits) 64`.
- **A priori enclosures**: `aprioriW0Pos` (`[x/(1+x), x]` for `x < 3`, `[ln x − ln ln x, ln x]` above), `aprioriW0Neg` (`[−1 + √(2q/e), min(0, −1 + √(2q))]`), `aprioriWm1` (`[−1 − √(2eq), −1 − √(2q)]` for `q ≤ 1/4`, else `[ln y − ln(−ln y) − 1, −1 − √(2q)]`, `y = −x`).
- Extreme arguments: `lambertW0Tiny?` (tiny arguments of `W₀`: one negated `roundingPossible` test on `(−x, −x + 4x²]`, for a float or a rational through a `Roundable` of `−x`; `lambertW0Tiny?_eq` in `Equiv/LambertW`, bounds `lambertW0_tiny_bounds` in `Theory/Transcendental/LambertW`) and `logSeed`/`logSeedStep` (the candidate's seed outside the `Float` range: the root of `w + ln \|w\| = ln \|x\|`).

<a id="core-90"></a>
### `AzBigExpFloat/Equiv/LambertWBracket`

`XEncl xAt x` (enclosed within `4\|x\| 2^(−P)` at every `P ≥ 64`; `floatAt_encl`, `ratAt_encl`), `PosTarget`/`NegTarget`; `findSome_spec`; `mulExpBracket_spec` (width `mulExpEps`), `sideAt_eq_some_true/false`, `exists_sideAt_isSome` (a test point with `m eᵐ ≠ x` is decided at some precision), `sideOf_true/false`; `qBounds_spec` (error `(177\|x\| + 2)(expEps 1 P + 2^(−P))`, the enclosure of `x` included), `qAt_eq_some_none/some`, `exists_qAt_isSome`, `qEncl_eq_none/some`, `qTight_spec`, `neg_exp_neg_one_lt_iff`; `aprioriW0Pos_spec`, `aprioriW0Neg_spec`, `aprioriWm1_spec`; `mvtDelta_spec`, `derivLowerExp_spec` (`Real.add_one_le_exp`), `mvtRound_spec` (both branches, from `Theory/Transcendental/LambertW`'s inverse Lipschitz bounds), `mvtRounds_spec`; `GridInv`, `gridBisectStep_spec` (invariant kept, width `× 3/4`), `bisectGrid_spec`, `gridOf_spec` (width `≤ b − a + 4`), `clampInto_spec`, `halleyCandidate_spec` (the candidate is never trusted: only its membership in `[a₀, b₀]` is used); **`lambertBracket_spec`** (width `≤ lambertEps`), `lambertApprox_spec`, `lambertApprox_isSome_exists`; the drivers' certificates `sideCert_pos/neg`, `qCert`, `zivCert_W0_pos/neg`, `zivCert_Wm1` for any enclosed rational target (`exists_sideAt_isSome_grid`), and their primed forms over `PosTarget`/`NegTarget`.

<a id="core-91"></a>
### `AzBigExpFloat/Cos`

**The cosine**: `cosPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `cos x` (nearest at the precision of `x`) — the certified Ziv loop (`zivLoopCertified`, no fuel) on `cosApprox`, total because `cos x` is irrational for every nonzero float `x` (`Theory/Transcendental/Cos`). `cos NaN = cos (±∞) = NaN`, `cos 0 = 1` exactly. Tests: `AzBigExpFloat/Tests/Cos`.

<a id="core-92"></a>
### `AzBigExpFloat/ExpM1Tiny`

**The tiny-exponent path of `b^x − 1`**: `expM1TinyCore`, `expM1Tiny? pos xlo xhi L E p mode` (`exp (xλ) − 1 ∈ (⌊xλ⌋, ⌈⌈xλ⌉ + 2^(2E)⌉]` from outward products with a bracket `L` of `λ = ln b` at `p + 72` bits, one `roundingPossible` test), `expM1TinyRat?` for a rational `x`. Used by `pow2M1`, `pow2M1Rat`, `powBaseM1`, `powBaseM1Rat`, whose ordinary brackets need a precision growing with the exponent.

<a id="core-93"></a>
### `AzBigExpFloat/CosBracket`

**Shared tools of the brackets of `cos x` and `sin x`**: the reduction precision `cosWork ex w = w + 12 + max(ex, 0)`, `enclClamp0`, `enclAbs`, the double-angle step `cosDouble`, and the tiny-argument path `cosTiny?`. (The interval Taylor series bracket that lived here was deleted on 2026-11-13; `cosBracket` is in `AzBigExpFloat/SinCosBracket`.)

<a id="core-94"></a>
### `AzBigExpFloat/Equiv/CosBracket`

Width-tracking enclosures `IsEnclW`/`IsEncl0W` with `IsEncl0W.mul`, `IsEncl0W.div_nat`, `IsEnclW.sub0`, `IsEnclW.add0`, `IsEnclW.widen0`, `enclClamp0_spec`, `enclAbs_spec`, `cosDouble_spec`; the series terms `cosTerm` (nonnegative, antitone for `\|m\| ≤ 1`); `two_zpow_mul_half_pow_cosWork`; `irrational_cos_of_toVal`; `cosTiny?_eq`.

<a id="core-95"></a>
### `AzBigExpFloat/Sin`

**The sine**: `sinPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `sin x` — tiny arguments by `sinTiny?`, otherwise the certified Ziv loop (no fuel) on `sinApprox`, total because `sin x` is irrational for every nonzero float (`irrational_sin_rat`). `sin NaN = sin (±∞) = NaN`, `sin 0 = 0`. Tests: `AzBigExpFloat/Tests/Sin`.

<a id="core-96"></a>
### `AzBigExpFloat/SinCos`

**The sine and the cosine together**: `sinCosPrecRound x p mode : (AzBigExpFloat × Ordering) × (AzBigExpFloat × Ordering)` = `(sinPrecRound x p mode, cosPrecRound x p mode)` from **one** computation, `sinCos x : AzBigExpFloat × AzBigExpFloat` — the certified joint Ziv loop (`zivLoopCertified₂`, no fuel) on `sinCosApprox`, total because `sin x` and `cos x` are both irrational for every nonzero float; tiny arguments, zero, `NaN`, `±∞` delegated to `sinPrecRound`/`cosPrecRound`. Tests: `AzBigExpFloat/Tests/SinCos`. Benchmark: `az_float_sin_cos`.

<a id="core-97"></a>
### `AzBigExpFloat/SinCosBracket`

**The joint bracket of `sin \|x\|` and `cos x`** by MCA Algorithm 4.4 (SinCos, §4.9.1): the reduction of `cosBracket`, the fixed-point number `θ = ⌊r' 2^(T−3)⌋ / 2^T ≤ r'/8` (`T = V + 4`), its bit blocks of `g, 2g, 4g, …` bits (`sinCosCut`, `sinCosDigit`, `g = sinCosBlockBase = 4`), `sinCosBlock` (`sin y`, `cos y` of a block `y = d/2^c` from the exact partial sums of `AzInt.altSplit` by `enclFraction`: one division at `V + 8` bits each, the tail bounded by the last term), `sinCosTerms` (the number of terms, by counting certified bits), `sinCosRotate` (the addition formulae in interval arithmetic), `sinCosFixLoop`/`sinCosFix` (from the lowest block up, zero blocks skipped), `sinCosTail` (three double-angle steps — `enclDouble`, `enclMulNonnegSigned`, `cosDouble` — and the Lipschitz widening), `sinCosBracket`, `sinCosApprox`. Also the components alone: `sinCosReduce`, `sinCosTailSin`, `sinCosTailCos`, **`sinBracket`**, **`cosBracket`** (`sinBracket_eq`, `cosBracket_eq`), `sinApprox`, `cosApprox` — the brackets behind `sin`, `cos` and the rational, with-period, `π x` and Dottie families.

<a id="core-98"></a>
### `AzBigExpFloat/Equiv/SinCosBracket`

`cos_partial_bounds`, `sin_partial_bounds`, `abs_sub_partial_le`, `alternating_partial_nonneg` (alternating series), `cosTerm_sinCosTerms_le`, `enclFraction_spec`, **`sinCosBlock_spec`**, `sinCosY`/`sum_Ico_sinCosY`/`sum_range_sinCosY` (the blocks telescope to `M/2^T`), `sinCosRotate_spec`, `sinCosFixLoop_spec`, **`sinCosFix_spec`** (width `296 T 2^(−V)`), `enclMulNonnegSigned_spec`, `sinCosTail_spec`, **`sinCosBracket_spec`** (width `sinCosEps`), `tendsto_sinCosEps`, `sinCosApprox_spec_sin`/`_cos`, `sinCosApprox_isSome_exists` (the joint certificate). `sinBracket_spec`, `cosBracket_spec` (widths `sinEps`, `cosEps` = `sinCosEps`), `tendsto_sinEps`, `tendsto_cosEps`, `sinEps_le_one`, `cosEps_le_one`, `sinApprox_spec`, `cosApprox_spec`, `sinApprox_isSome_exists`, `cosApprox_isSome_exists`.

<a id="core-99"></a>
### `AzBigExpFloat/Equiv/ZivPair`

`roundingPossible₂_eq`, **`zivLoopCertified₂_eq`**, `eventually_isSome_of_not_mem_threshold` (rounding possible at every sufficiently large level), `exists_isSome₂_of_irrational_threshold` (the joint certificate for two irrational values). Also `zivLoopCertified_eq_or_none`: the single-value certified loop is correct when every bracket either encloses the value or is rejected by `roundingPossible` (placeholders, e.g. next to a pole).

<a id="core-100"></a>
### `AzBigExpFloat/Tan`

**The tangent**: `tanPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `tan x` — tiny arguments by `tanTiny?`, otherwise the certified Ziv loop (no fuel) on `tanApprox`, total because `tan x` is irrational for every nonzero float (`irrational_tan_rat`). `tan NaN = tan (±∞) = NaN`, `tan 0 = 0`. Tests: `AzBigExpFloat/Tests/Tan`. Benchmark: `az_float_tan`.

<a id="core-101"></a>
### `AzBigExpFloat/TanBracket`

**The bracket of `tan \|x\|`**: `tanOfSinCos b V` (the quotient step from enclosures of a sine and a cosine: `enclDivSignedPos` — sine of any sign over `\|cos\|`, two directed divisions with the divisor chosen by the sign of each end, negated for `cos < 0` — or the placeholder `[−1, 1]`, never accepted by `roundingPossible`, while the cosine bracket contains `0`), `negSwapApprox neg` (a bracket as `Roundable`s, negated and swapped), `tanBracket x ex w = tanOfSinCos (sinCosBracket x ex w) (w + 12)`, `tanApprox neg`; `tanTiny?` (`\|x\| < tan \|x\| ≤ \|x\| + \|x\|³`, one test).

<a id="core-102"></a>
### `AzBigExpFloat/Equiv/TanBracket`

`irrational_tan_rat`, `irrational_tan_of_toVal`, `tan_eq_of_neg_iff`, `roundingPossible_none_of_neg_one_one`, `enclDivSignedPos_spec`, **`tanOfSinCos_spec`** (placeholder or enclosure of `s / c`, width for every lower bound of the `\|c\|` bracket), `tanOfSinCos_width`, `tanOfSinCos_valid_or_none`, `negSwapApprox_of_isEnclW`, `tanEps`, `tendsto_tanEps`, `tanBracket_width`, `tanApprox_valid_or_none`, `tanApprox_isSome_exists`, `tan_bounds_of_small`, `tanTiny?_eq_of` (generic in an odd `f` with `a < f a ≤ a + a³` for `0 < a ≤ 1`), `tanTiny?_eq`.

<a id="core-103"></a>
### `AzBigExpFloat/Equiv/TanRatBracket`

`sinRatEps_le_one`, `irrational_tan_toRat`, `tan_toRat_eq`, `tanRatEps`, `tendsto_tanRatEps`, `tanRatBracket_width`, `tanRatApprox_valid_or_none`, `tanRatApprox_isSome_exists`, `tanTinyCore?_eq_of`/`tanTinyRat?_eq_of` (generic in an odd `f` with `a < f a ≤ a + a³` on `(0, 1]`), `tanTinyCore?_eq`, `tanTinyRat?_eq`.

<a id="core-104"></a>
### `AzBigExpFloat/TanWithPeriod`

**The tangent with a period**: `tanWithPeriodPrecRound x u p mode` = `tan (2π x / u)` for a float `x` and a `UInt64` period `u` (correctly rounded, with the exact comparison), `tanWithPeriod x u` — exact reduction `periodFrac`, then `tanPeriodCore` (shared with the rational variant): `0` for the reduced denominators `1, 2`, `±1` for `8`, **the signed infinity of IEEE 754 `tanPi` at the poles** (denominator `4`: `+∞` at `x/u ≡ 1/4`, `−∞` at `3/4`), otherwise the certified Ziv loop on `tanPeriodApprox` (Niven for the tangent); tiny arguments by `tanPeriodTiny?`. Tests: `AzBigExpFloat/Tests/TanWithPeriod`.

<a id="core-105"></a>
### `AzBigExpFloat/Equiv/TanWithPeriodBracket`

**`Spec.tanPole`** (the tangent with IEEE 754 poles: `±∞` with the sign of the sine where the cosine vanishes), `tanPole_pi_mul_int_add_half` (IEEE: `tanPi (n + 1/2) = +∞` for even `n`, `−∞` for odd `n`), `tanPole_neg`, `tanPole_add_nat_mul_two_pi`, `tanPole_two_pi_div`; `tanPeriodBracket_width`, `tanPeriodApprox_valid_or_none`, `irrational_tan_two_pi_mul_toRat`, `tanPeriodApprox_isSome_exists`, `tan_two_pi_mul_toRat_of_den_eq_eight`, `tanPole_two_pi_mul_toRat_of_den_eq_four`, `tanPeriodTinyBracket_spec`, `tanPeriodTiny?_eq`.

<a id="core-106"></a>
### `AzBigExpFloat/TanPi`

**`tan (π x)`**: `tanPiPrecRound x p mode`, `tanPi x` for a float, `tanPiRatPrecRound q p mode`, `tanPiRat q p` for an `AzRat` — the period-`2` cases; IEEE 754 `tanPi` without signed zeros: `0` at the integers, `+∞`/`−∞` at `n + 1/2` for even/odd `n`, `±1` at the odd quarters. Tests: `AzBigExpFloat/Tests/TanPi`.

<a id="core-107"></a>
### `AzBigExpFloat/Sec`

**The secant**: `secPrecRound x p mode` (`1 / cos x` correctly rounded in every mode, with the exact comparison), `sec x` — tiny arguments by `secTiny?`, otherwise the certified Ziv loop on `secApprox`, total because `sec x` is irrational for every nonzero float. `sec NaN = sec (±∞) = NaN`, `sec 0 = 1`. Tests: `AzBigExpFloat/Tests/Sec`.

<a id="core-108"></a>
### `AzBigExpFloat/SecWithPeriod`

**The secant with a period, of a rational, and `sec (π x)`**: `secWithPeriodPrecRound x u p mode`/`secWithPeriod x u` (`sec (2π x / u)`), `secRatWithPeriodPrecRound q u p mode`/`secRatWithPeriod q u p`, `secRatPrecRound q p mode`/`secRat q p` (`sec q`), `secPiPrecRound`/`secPi`, `secPiRatPrecRound`/`secPiRat` (period `2`). After the exact reduction, `secPeriodCore` decides by the reduced denominator: `1` → `1`, `2` → `−1`, `4` → **the pole, exactly `+∞`** (the cosine is the unsigned zero there; Malachite's convention), `3` → `−2`, `6` → `2`, otherwise the certified Ziv loop on `secPeriodApprox` (e.g. `±√2` at the odd eighths). `u = 0` or `p = 0` → `NaN`, `x = 0` → `1`. Tests: `AzBigExpFloat/Tests/SecWithPeriod`.

<a id="core-109"></a>
### `AzBigExpFloat/Equiv/SecWithPeriodBracket`

**`Spec.secPole`** (`1 / cos θ`, `+∞` where the cosine vanishes), `secPole_congr`, `secPole_two_pi_div`; the generic `reciprocal_valid_or_none`, `reciprocal_isSome_exists` (reciprocal of any cosine bracket family with width `→ 0`), `secPeriodApprox_valid_or_none`, `secPeriodApprox_isSome_exists`, `secRatApprox_valid_or_none`, `secRatApprox_isSome_exists`.

<a id="core-110"></a>
### `AzBigExpFloat/Cot`

**The cotangent family**: `cotPrecRound x p mode`/`cot x`, `cotRatPrecRound q p mode`/`cotRat q p`, `cotWithPeriodPrecRound x u p mode`/`cotWithPeriod x u` (`cot (2π x / u)`), `cotRatWithPeriodPrecRound`/`cotRatWithPeriod`, `cotPiPrecRound`/`cotPi`, `cotPiRatPrecRound`/`cotPiRat` — each a certified Ziv loop on the quotient `cos / sin` of one `sinCos` bracket, preceded by a tiny-argument test. **Poles**: `cot 0 = +∞`; with a period, a multiple of `1/2` gives exactly `±∞` with the sign of `x` times the sign of the cosine (the reciprocal of IEEE 754 `tanPi`'s signed zeros; `cotPeriodCore`: reduced denominator `1` → `±∞` with the sign of `x`, `2` → the opposite one, `4` → `0`, `8` → `±1`, otherwise the loop). `u = 0` → `NaN`. Tests: `AzBigExpFloat/Tests/Cot`.

<a id="core-111"></a>
### `AzBigExpFloat/CotBracket`

`cotBracket`, `cotRatBracket`, `cotPeriodBracket` (`tanOfSinCos` on the swapped `sinCosBracket` / `sinCosRatBracket` / `sinCosPeriodBracket`) and their `…Approx`; the tiny-argument test `cotTinyCore?` (`1/a − a < cot a < 1/a` for `alo ≤ a ≤ ahi`; tested on `−cot a` so that an exact `−1/\|x\|` sits at the open side) with `cotTiny?`, `cotTinyRat?`, `cotPeriodTiny?`.

<a id="core-112"></a>
### `AzBigExpFloat/Equiv/CotBracket`

**`Spec.cotSigned`** (`cos θ / sin θ`, at a pole the infinity with the sign of the argument times the sign of the cosine, `+∞` at `0`), `Spec.cotCore`, `cotSigned_two_pi_div`, `cotSigned_self`; `quotient_isSome_exists` (`quotEps`); the instances `cotApprox_*`, `cotRatApprox_*`, `cotPeriodApprox_*`; `cot_bounds_of_small`, `cotTinyCore?_eq`, `cotTiny?_eq`, `cotTinyRat?_eq`, `cotPeriodTiny?_eq`.

<a id="core-113"></a>
### `AzBigExpFloat/AcosBracket`

**The bracket of `arccos x`** by the half-angle identity `arccos a = 2 arctan √((1 − a)/(1 + a))` (`0 < a < 1`) and `arccos (−a) = π − arccos a`: `diffQuot`, `diffQuotSqrt` (`(x − y)/(x + y)` and its square root for floats `0 < y < x`, with relative accuracy; shared with the arcsecant), `acosQuot`, `acosArg` (the instances `x = 1`, `y = a`), `acosWork` (the arctangent level: relative accuracy for the small result next to `1`), `acosBracket` (width `≤ 2^(−w)`), `acosApprox`.

<a id="core-114"></a>
### `AzBigExpFloat/Equiv/AcosBracket`

`arccos_eq_two_arctan`, `irrational_arccos_rat` (from `irrational_cos_rat`: `arccos q` is irrational for every rational `q ∈ [−1, 1)`), `diffQuot_spec`, `diffQuotSqrt_spec` (width `≤ 40·2^(−P)`), `acosArg_spec`, `atanDouble_spec` (the doubled `atanWiden`), **`acosBracket_spec`**, `acosApprox_spec`, `irrational_arccos_of_toVal`, `acosApprox_isSome_exists`.

<a id="core-115"></a>
### `AzBigExpFloat/Acos`

**The arccosine**: `acosPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `acos x` — the certified Ziv loop (no fuel) on `acosApprox`. `acos NaN = NaN`, `acos x = NaN` for `\|x\| > 1` (in particular `±∞`), `acos 1 = 0` (the only exact case), `acos 0 = π/2` and `acos (−1) = π` correctly rounded. Tests: `AzBigExpFloat/Tests/Acos`.

<a id="core-116"></a>
### `AzBigExpFloat/AcosWithPeriodBracket`

**The bracket of `arccos (x) u / (2π)`**: `acosPeriodOf` (the generic combination over lazy enclosures of `arcsin a` and `arccos a`: `u/4 ∓ S_s` for `a ≤ 1/2`, `S_c` or `u/2 − S_c` above, with exact quarter and half turns), `acosPeriodOrientOf` (the orientation of the Ziv loop), the float instance `acosPeriodBracket`/`acosPeriodApprox` and the rational instance `ratAbsLeHalf`, `acosRatPeriodBracket`/`acosRatPeriodApprox`.

<a id="core-117"></a>
### `AzBigExpFloat/Equiv/AcosWithPeriodBracket`

**`irrational_arccos_rat_mul_div_two_pi`** (`arccos (q) U / (2π)` is irrational for a rational `q ∈ [−1, 1]` other than `0`, `±1/2`, `±1`, by Niven's theorem for the cosine), `irrational_acosPeriod_of_toVal`, `irrational_acosPeriod_toRat`, `atanPeriodScale_level8_spec`, `acosAbsEncl_spec`, **`acosPeriodOf_spec`** (width `≤ 4U 2^(−w)`), `acosPeriodBracket_spec`, `acosPeriodApprox_spec`, `acosPeriodApprox_isSome_exists`, `acosRatPeriodBracket_spec`, `acosRatPeriodApprox_spec`, `acosRatPeriodApprox_isSome_exists`.

<a id="core-118"></a>
### `AzBigExpFloat/AcosWithPeriod`

**The arccosine with a period**: `acosWithPeriodPrecRound x u p mode` = `arccos (x) u / (2π)` for a `UInt64` `u`, in `[0, u/2]`, correctly rounded in every mode with the exact comparison, `acosWithPeriod x u`; `turnRatio` (`n u / d` as the correctly rounded rational). `NaN` for `NaN`, `±∞`, `\|x\| > 1` (also for `u = 0`); `0 ↦ u/4`; `u = 0 ↦ 0`; `1 ↦ 0`; `−1 ↦ u/2`; `1/2 ↦ u/6`; `−1/2 ↦ u/3`; otherwise the certified Ziv loop (no fuel) on `acosPeriodApprox`, oriented. Tests: `AzBigExpFloat/Tests/AcosWithPeriod`.

<a id="core-119"></a>
### `AzBigExpFloat/AcosPi`

**`arccos (x) / π`** (IEEE 754 `acosPi`): `acosPiPrecRound x p mode`, `acosPi x` for a float, `acosPiRatPrecRound q p mode`, `acosPiRat q p` for an `AzRat` — the period-`2` cases. `1 ↦ 0`, `0 ↦ 1/2`, `−1 ↦ 1`, `1/2 ↦ 1/3`, `−1/2 ↦ 2/3` (correctly rounded), `NaN` outside `[−1, 1]`. Tests: `AzBigExpFloat/Tests/AcosPi`.

<a id="core-120"></a>
### `AzBigExpFloat/AcotBracket`

**The bracket of the odd `arccot x = arctan (1/x)`**: `acotBracket x e w` encloses `arctan (1/\|x\|)` with width `≤ 2^(−w)` — `π/2 − arctan \|x\|` for `\|x\| < 1` (level `w + 8`), `atanWiden` of the directed quotients at level `w + 8 + e` for `\|x\| ≥ 1`, and `acotTinyEncl` (`[(1/a)(1 − 2^(−w−14)), 1/a]`, the upper end exact for a power of two) when `2e ≥ w + 16`; `acotApprox` (the negated enclosure).

<a id="core-121"></a>
### `AzBigExpFloat/Acot`

**The arccotangent** (odd branch, range `(−π/2, π/2]`): `acotPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `acot x` — the certified Ziv loop (no fuel) on `acotApprox`, always on `−arccot \|x\|` (negated mode and result for `x > 0`). `acot NaN = NaN`, `acot (±∞) = 0`, `acot 0 = π/2` correctly rounded (one zero only). Tests: `AzBigExpFloat/Tests/Acot`.

<a id="core-122"></a>
### `AzBigExpFloat/AcotWithPeriod`

**The arccotangent with a period** (odd branch): `acotWithPeriodPrecRound x u p mode` = `arctan (1/x) u / (2π)` for a `UInt64` `u`, in `[−u/4, u/4]`, correctly rounded in every mode with the exact comparison, `acotWithPeriod x u`. `NaN ↦ NaN`; `±∞ ↦ 0`; `0 ↦ u/4` (one zero only); a finite `x ≠ 0` is `atan2WithPeriodPrecRound (±1) \|x\|` (`u = 0 ↦ 0`, `±1 ↦ ±u/8`, exact quarter turn next to a tiny `x`, relative accuracy for a huge one). Tests: `AzBigExpFloat/Tests/AcotWithPeriod`.

<a id="core-123"></a>
### `AzBigExpFloat/AcotRat`

**The arccotangent of a rational, plain and with a period**: `acotRatPrecRound q p mode`, `acotRat q p` = `atanRatPrecRound q⁻¹` for `q ≠ 0`, the rounded `π/2` at `0`; `acotRatWithPeriodPrecRound q u p mode`, `acotRatWithPeriod q u p` = `atanRatWithPeriodPrecRound q⁻¹ u`, the rounded `u/4` at `0`. Tests: `AzBigExpFloat/Tests/AcotRat`.

<a id="core-124"></a>
### `AzBigExpFloat/SinhBracket`

**The bracket of `sinh x`**: `sinhOfExpM1 u W` = `(u + u/(1 + u))/2` on an enclosure of `u = exp \|x\| − 1`, rounded outwards (no cancellation); `sinhBracket a e w` applies it to `expM1Bracket`; `sinhApprox` (negated and swapped for `x < 0`). Tiny arguments use `tanTiny?` (`\|x\| < sinh \|x\| ≤ \|x\| + \|x\|³`).

<a id="core-125"></a>
### `AzBigExpFloat/CoshBracket`

**The brackets of `cosh x` and `cosh q`**: `coshOfExp b W` = `(E + 1/E)/2` on an enclosure of `E = exp \|x\| ≥ 1`, rounded outwards; `coshBracket`, `coshApprox` (on `expBracket`), `coshRatBracket`, `coshRatApprox` (on `expRatBracket`); the tiny-test exponents `coshTinyExp e = 2e − 1`, `coshRatTinyExp`.

<a id="core-126"></a>
### `AzBigExpFloat/Equiv/CoshBracket`

`coshStep_bounds`, `coshOfExp_spec`, `coshWidth`, `tendsto_coshWidth`, `coshOfExp_width`, **`coshBracket_spec`**, `coshApprox_spec`, `irrational_cosh_of_toVal`, `coshApprox_isSome_exists`, **`coshRatBracket_spec`**, `coshRatApprox_spec`, `irrational_cosh_toRat`, `coshRatApprox_isSome_exists`, `coshNearOne?_eq` (`cosh x = exp v`, `0 < v ≤ x²/2`), `coshTiny_eq`, `coshRatTiny_eq`.

<a id="core-127"></a>
### `AzBigExpFloat/Cosh`

**The hyperbolic cosine**: `coshPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `cosh x` — `expNearOne?` at exponent `2e − 1` for tiny arguments, then the certified Ziv loop (no fuel) on `coshApprox`. `cosh NaN = NaN`, `cosh (±∞) = +∞`, `cosh 0 = 1`; even. Tests: `AzBigExpFloat/Tests/Cosh`.

<a id="core-128"></a>
### `AzBigExpFloat/TanhBracket`

**The brackets of `tanh x` and `tanh q`**: `tanhOfExpM1 v W` = `v/(2 + v)` on an enclosure of `v = exp (2\|x\|) − 1`, rounded outwards; `tanhBracket`, `tanhApprox` (on `expM1Bracket (2\|x\|)`), `tanhRatBracket`, `tanhRatApprox` (on `expM1RatBracket (2\|q\|)`); **`tanhNearOne?`**, the large-argument path (`expNearOne? false` at exponent `2 − min N 2^62` for a natural `N ≤ 2\|x\|`: `tanhFloatN`, `tanhRatN`).

<a id="core-129"></a>
### `AzBigExpFloat/Equiv/TanhBracket`

`tanh_eq_expm1`, `tanhStep_bounds`, `tanhOfExpM1_spec`, `tanhWidth`, `tanhOfExpM1_width`, **`tanhBracket_spec`**, `tanhApprox_spec`, `irrational_tanh_of_toVal`, `tanhApprox_isSome_exists`, **`tanhRatBracket_spec`**, `toRat_neg_iff`, `tanhRatApprox_spec`, `irrational_tanh_toRat`, `tanhRatApprox_isSome_exists`, `tanh_lt_self`, `sub_cube_le_tanh`, `log_tanh_bound` (`\|ln tanh a\| < 2^(2 − M)` for `1 ≤ M ≤ 2a`), **`tanhNearOne?_eq`**, `tanhFloatN_le`, `tanhRatN_le`.

<a id="core-130"></a>
### `AzBigExpFloat/Tanh`

**The hyperbolic tangent**: `tanhPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `tanh x` — `sinTiny?` for tiny arguments, `tanhNearOne?` for large ones, then the certified Ziv loop (no fuel) on `tanhApprox`. `tanh NaN = NaN`, `tanh (±∞) = ±1`, `tanh 0 = 0`; odd. Tests: `AzBigExpFloat/Tests/Tanh`.

<a id="core-131"></a>
### `AzBigExpFloat/SechBracket`

**The brackets of `sech x` and `sech q`**: `sechOfCosh c W` = the reciprocal of an enclosure of `cosh x ≥ 1`, rounded outwards; `sechBracket`, `sechApprox` (on `coshBracket`), `sechRatBracket`, `sechRatApprox` (on `coshRatBracket`). Tiny arguments use `expNearOne? false` at `coshTinyExp e` / `coshRatTinyExp q`.

<a id="core-132"></a>
### `AzBigExpFloat/Equiv/SechBracket`

`sechOfCosh_spec`, `sechEps`, `tendsto_sechEps`, **`sechBracket_spec`**, `sechApprox_spec`, `irrational_sech_of_toVal`, `sechApprox_isSome_exists`, `sechNearOne?_eq` (`sech x = exp v`, `−x²/2 ≤ v < 0`), `sechTiny_eq`, `sechRatTiny_eq`, `sechRatEps`, **`sechRatBracket_spec`**, `sechRatApprox_spec`, `irrational_sech_toRat`, `sechRatApprox_isSome_exists`.

<a id="core-133"></a>
### `AzBigExpFloat/CschBracket`

**The brackets of `csch x` and `csch q`**: `cschOfSinh s lb W` = the reciprocal of an enclosure of `sinh a ≥ lb > 0`, rounded outwards (`lb = a` for a float, `⌊\|q\|⌋` for a rational); `cschBracket`, `cschApprox` (on `sinhBracket`), `cschRatBracket`, `cschRatApprox` (on `sinhRatBracket`); the tiny-argument test **`cschTinyCore?`** on `−csch a ∈ (−1/a, −1/a + a]`, `cschTiny?`, `cschTinyRat?`.

<a id="core-134"></a>
### `AzBigExpFloat/Equiv/CschBracket`

`cschWidth`, `tendsto_cschWidth`, `cschOfSinh_spec`, `csch_abs_eq`, `csch_sign_eq`, **`cschBracket_spec`**, `cschApprox_spec`, `irrational_csch_of_toVal`, `cschApprox_isSome_exists`, **`cschRatBracket_spec`**, `cschRatApprox_spec`, `irrational_csch_toRat`, `cschRatApprox_isSome_exists`, `csch_bounds_of_small` (`1/a − a ≤ csch a < 1/a`), **`cschTinyCore?_eq`**, `cschTiny?_eq`, `cschTinyRat?_eq`.

<a id="core-135"></a>
### `AzBigExpFloat/Csch`

**The hyperbolic cosecant**: `cschPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `csch x` — `cschTiny?` for tiny arguments, then the certified Ziv loop (no fuel) on `cschApprox`. `csch NaN = NaN`, `csch (±∞) = 0`, `csch 0 = +∞` (one zero only); odd. Tests: `AzBigExpFloat/Tests/Csch`.

<a id="core-136"></a>
### `AzBigExpFloat/CothBracket`

**The brackets of `coth x` and `coth q`**: `cothOfExpM1 v lb W` = `1 + 2/v` on an enclosure of `v = exp (2\|x\|) − 1 ≥ lb > 0`, rounded outwards (`lb = 2a` for a float, `⌊2\|q\|⌋` for a rational); `cothBracket`, `cothApprox`, `cothRatBracket`, `cothRatApprox`; **`cothNearOne?`**, the large-argument path (`expNearOne? true` at exponent `2 − min N 2^62`). Tiny arguments use `cscTiny?` / `cscTinyRat?`.

<a id="core-137"></a>
### `AzBigExpFloat/Equiv/CothBracket`

`coth_eq_expm1`, `cothWidth`, `tendsto_cothWidth`, `cothStep_bounds`, `cothOfExpM1_spec`, `cothOfExpM1_width`, `coth_abs_eq`, `coth_sign_eq`, **`cothBracket_spec`**, `cothApprox_spec`, `irrational_coth_of_toVal`, `cothApprox_isSome_exists`, **`cothRatBracket_spec`**, `cothRatApprox_spec`, `irrational_coth_toRat`, `cothRatApprox_isSome_exists`, `coth_bounds_of_small` (`1/a < coth a ≤ 1/a + a`), `cothTiny?_eq`, `cothTinyRat?_eq`, **`cothNearOne?_eq`**.

<a id="core-138"></a>
### `AzBigExpFloat/Coth`

**The hyperbolic cotangent**: `cothPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `coth x` — `cscTiny?` for tiny arguments, `cothNearOne?` for large ones, then the certified Ziv loop (no fuel) on `cothApprox`. `coth NaN = NaN`, `coth (±∞) = ±1`, `coth 0 = +∞` (one zero only); odd. Tests: `AzBigExpFloat/Tests/Coth`.

<a id="core-139"></a>
### `AzBigExpFloat/Equiv/SinhCoshBracket`

`jointExpWidth`, `jointCoshWidth`, `tendsto_jointCoshWidth`, `expOfExpM1_spec`, `coshOfExpM1_width`, `sinhCoshApprox_fst` (`rfl`: the `sinh` part is `sinhApprox`), `sinhCoshApprox_spec_cosh`, **`sinhCoshApprox_isSome_exists`**, `sinhCoshRatApprox_fst`, `sinhCoshRatApprox_spec_cosh`, **`sinhCoshRatApprox_isSome_exists`**.

<a id="core-140"></a>
### `AzBigExpFloat/AsinhBracket`

**The brackets of `asinh x` and `asinh q`**: `asinhArg alo W` = a float just below `a + √(a² + 1)` (product, sum, square root, sum, all rounded down); `asinhBracket a w` = `lnFloorBracket` of it; `asinhApprox`, `asinhRatBracket`, `asinhRatApprox`. Tiny arguments use `sinTiny?` / `sinTinyRat?`.

<a id="core-141"></a>
### `AzBigExpFloat/Equiv/AsinhBracket`

`asinhArg_lower`, `asinhArg_bounds` (within a relative `8·2^(−W)`), `asinhArg_spec`, `asinhEps`, `asinhLn_spec`, `asinh_abs_eq`, **`asinhBracket_spec`**, `asinhApprox_spec`, `irrational_asinh_of_toVal`, `asinhApprox_isSome_exists`, **`asinhRatBracket_spec`**, `asinhRatApprox_spec`, `irrational_asinh_toRat`, `asinhRatApprox_isSome_exists`, `arsinh_lt_self`, `sub_cube_le_arsinh`.

<a id="core-142"></a>
### `AzBigExpFloat/Asinh`

**The inverse hyperbolic sine**: `asinhPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `asinh x` — `sinTiny?` for tiny arguments, then the certified Ziv loop (no fuel) on `asinhApprox`, started with the leading zero bits of a small `x`. `asinh NaN = NaN`, `asinh (±∞) = ±∞`, `asinh 0 = 0`; odd. Tests: `AzBigExpFloat/Tests/Asinh`.

<a id="core-143"></a>
### `AzBigExpFloat/AcoshBracket`

**The brackets of `acosh x` and `acosh q`**: `acoshArg xl dl sl W` = a float just below `x + √((x − 1)(x + 1))` from floats just below `x`, `x − 1`, `x + 1` (all rounded down); `acoshBracket x w` = `lnFloorBracket` of it; `acoshApprox`, `acoshRatBracket` (exact rationals `q ∓ 1`), `acoshRatApprox`; `acoshExtra` (half the leading zero bits of `x − 1`).

<a id="core-144"></a>
### `AzBigExpFloat/Equiv/AcoshBracket`

`acoshArg_lower`, `acoshArg_bounds`, `acoshEps`, `acoshLn_spec`, **`acoshBracket_spec`**, `acoshApprox_spec`, `irrational_acosh_of_toVal`, `acoshApprox_isSome_exists`, `one_lt_of_acosh_cond`, `one_lt_toRat_of_acosh_cond`, `toRat_lt_one_of_not_acosh_cond`, **`acoshRatBracket_spec`**, `acoshRatApprox_spec`, `irrational_acosh_toRat`, `acoshRatApprox_isSome_exists`.

<a id="core-145"></a>
### `AzBigExpFloat/Acosh`

**The inverse hyperbolic cosine**: `acoshPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `acosh x` — the certified Ziv loop (no fuel) on `acoshApprox`, started with `acoshExtra` more bits. `NaN` for `NaN` and `x < 1` (incl. `0`, `−∞`); `acosh (+∞) = +∞`; `acosh 1 = 0`. Tests: `AzBigExpFloat/Tests/Acosh`.

<a id="core-146"></a>
### `AzBigExpFloat/AtanhBracket`

**The brackets of `atanh x` and `atanh q`**: `atanhArg su df W` = a float just below `(1 + a)/(1 − a)` from floats just below `1 + a` and just above `1 − a`; `atanhOfArg` = half of `lnFloorBracket`; `atanhBracket`, `atanhApprox`, `atanhRatBracket` (exact rationals `1 ± \|q\|`), `atanhRatApprox`. Tiny arguments use `tanTiny?` / `tanTinyRat?`.

<a id="core-147"></a>
### `AzBigExpFloat/Equiv/AtanhBracket`

`atanhArg_bounds`, `atanhEps`, `atanhOfArg_spec`, `artanh_neg'` (oddness), `atanh_abs_eq`, **`atanhBracket_spec`**, `atanhApprox_spec`, `irrational_atanh_of_toVal`, `atanhApprox_isSome_exists`, `abs_toRat_lt_one_of`, **`atanhRatBracket_spec`**, `atanhRatApprox_spec`, `irrational_atanh_toRat`, `atanhRatApprox_isSome_exists`, `artanh_tiny_bounds` (`a < atanh a ≤ a + a³` on `(0, 1/4]`), `atanhTinyFn`, `two_zpow_le_quarter`, `atanhTiny?_eq`, `atanhTinyRat?_eq`.

<a id="core-148"></a>
### `AzBigExpFloat/Atanh`

**The inverse hyperbolic tangent**: `atanhPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `atanh x` — `tanTiny?` for tiny arguments, then the certified Ziv loop (no fuel) on `atanhApprox`, started with the leading zero bits of a small `x`. `NaN` for `NaN`, `±∞`, `\|x\| > 1`; `atanh (±1) = ±∞`; `atanh 0 = 0`; odd. Tests: `AzBigExpFloat/Tests/Atanh`.

<a id="core-149"></a>
### `AzBigExpFloat/Asech`

**The inverse hyperbolic secant**: `asechPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `asech x` — the certified Ziv loop (no fuel) on `asechApprox`, started with `acoshExtra` more bits. `NaN` for `NaN`, `±∞`, `x < 0`, `x > 1`; `asech 0 = +∞`; `asech 1 = 0`. Tests: `AzBigExpFloat/Tests/Asech`.

<a id="core-150"></a>
### `AzBigExpFloat/AcschBracket`

**The bracket of `acsch x`**: `acschArg a W` = a float just below `(1 + √(1 + a²))/a` (five operations rounded down); `acschBracket a e w` = `lnFloorBracket` of it, or `acotTinyEncl a w` (`[(1/a)(1 − 2^(−w−14)), 1/a]`) for a huge `a` (`2e ≥ w + 16`); `acschApprox` = `enclApprox true` (the loop runs on `−acsch \|x\|`); `acschExtra`.

<a id="core-151"></a>
### `AzBigExpFloat/Acsch`

**The inverse hyperbolic cosecant**: `acschPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `acsch x` — the certified Ziv loop (no fuel) on `acschApprox`, always on `−acsch \|x\|` (negated mode and result for `x > 0`). `acsch NaN = NaN`, `acsch (±∞) = 0`, `acsch 0 = +∞` (one zero only); odd. Tests: `AzBigExpFloat/Tests/Acsch`.

<a id="core-152"></a>
### `AzBigExpFloat/Acoth`

**The inverse hyperbolic cotangent**: `acothPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `acoth x` — the certified Ziv loop (no fuel) on `acothApprox`, always on `acoth \|x\|` (negated mode and result for `x < 0`). `NaN` for `NaN` and `\|x\| < 1` (incl. `0`); `acoth (±∞) = 0`; `acoth (±1) = ±∞`; odd. Tests: `AzBigExpFloat/Tests/Acoth`.

<a id="core-153"></a>
### `AzBigExpFloat/GdBracket`

**The bracket of the Gudermannian** `gd a = 2 arctan (tanh (a/2)) = π/2 − 2 arctan (e^(−a))`: `atanAltLoop`/`atanAlt` (the alternating series of the arctangent on enclosures, valid for every fuel), `enclNarrow?` (accept an enclosure by its measured width), `gdSmallSeries?` (`z = tanh (a/2)`), `gdLargeSeries?` (`z = e^(−a)` at reduced precision, with `π`), `gdHuge` (`[π/2 − 2^(1−N), π/2]` for `a ≥ N ≥ w + 8`), `gdCore` (`tanhBracket` + `atanWiden`), `gdBracket`, `gdApprox`. The shared steps `gdSmallOf`, `gdLargeOf`, `gdCoreOf` take the enclosure of `tanh (a/2)` or `e^(−a)`; **`gdRatBracket q w`** runs them on `tanhRatBracket`/`expRatBracket`, `gdRatApprox`.

<a id="core-154"></a>
### `AzBigExpFloat/Equiv/GdBracket`

`gd_eq_two_arctan_tanh`, `gd_eq_pi_div_two_sub`, `gd_neg`, `gd_lt_self`, `sub_cube_le_gd`; `arctan_eq_altSum_add`, `arctan_altSum_bounds` (partial sums enclose `arctan`), `atanAltLoop_spec`, `atanAlt_spec`; `enclNarrow?_spec`, `gdSmallSeries?_spec`, `gdLargeSeries?_spec`, `gdHuge_spec`, `atanWiden_spec_of_le_one`, `gdCore_spec`, **`gdBracket_spec`** (width `gdEps → 0`), `gdApprox_spec`, `irrational_gd_of_toVal`, `gdApprox_isSome_exists`. `gdSmallOf_spec`, `gdLargeOf_spec`, `gdCoreOf_spec`; **`gdRatBracket_spec`** (width `gdRatEps`), `gdRatApprox_spec`, `irrational_gd_toRat`, `gdRatApprox_isSome_exists`.

<a id="core-155"></a>
### `AzBigExpFloat/GdInvBracket`

**The bracket of the inverse Gudermannian** `gd⁻¹ a = ln ((1 + sin a)/cos a)`: `gdInvNum` (`(1 + s)/2`), `lnOfEncl` (the logarithm of an enclosure with a positive lower end, dummy `[−1, 1]` otherwise), `gdInvBracket` (on `sinCosBracket` and `tanOfSinCos`), `gdInvApprox`, `gdInvInDomain` (`|x| < π/2` by `⌊π/2⌋` at the precision of `x`). The shared step `gdInvOfSinCos b w`; **`gdInvRatBracket q w`** (on `sinCosRatBracket`), `gdInvRatApprox`, `gdInvRatInDomain` (`|q| ≤ 1`, `|q| ≥ 2`, else the sign of `cos q` at one bit).

<a id="core-156"></a>
### `AzBigExpFloat/Equiv/GdInvBracket`

`gdInv_neg_of`, **`irrational_gdInv_rat`**, `gdInv_tiny_bounds`, `gdInvPatch`; `gdInvNum_spec`, `lnOfEncl_core`, `lnOfEncl_valid`, `lnOfEncl_width`; `gdInvBracket_valid_or_dummy`, `gdInvApprox_valid_or_none`, `gdInvBracket_width` (width `gdInvEps → 0`), `gdInvApprox_isSome_exists`; **`gdInvInDomain_iff`**. `gdInvOfSinCos_valid_or_dummy`, `gdInvOfSinCos_width` (`gdInvQEpsOf`, `gdInvEpsOf`); `gdInvRatApprox_valid_or_none`, `irrational_gdInv_toRat`, `gdInvRatApprox_isSome_exists`, **`gdInvRatInDomain_iff`**.

<a id="core-157"></a>
### `AzBigExpFloat/AcscBracket`

**The bracket of `arccsc x = arcsin (1/x)`** (`\|x\| > 1`): `arccsc a = 2 arctan (1/(a + √(a² − 1)))` for `a > 1`; `acscArg` (the argument, from `diffQuotSqrt a 1`, width `≤ 40·2^(−P)`), `acscTinyEncl` (huge `a`: `[1/a, (1/a)(1 + 2^(−w−14))]`, the lower end exact for a power of two), `acscBracket` (tiny enclosure when `2 en ≥ w + 16`, else the arctangent at level `w + 8 + en`; width `≤ 2^(−w)`), `acscApprox`.

<a id="core-158"></a>
### `AzBigExpFloat/Equiv/AcscBracket`

`arcsin_inv_eq_two_arctan`, `acscArg_sum`, `acscArg_quot`, `acscArg_spec`, `acscTinyEncl_spec_of` (any `v` with `y ≤ v ≤ y + y³`, `y = 1/a`), `acscTinyEncl_spec`, **`acscBracket_spec`**, `acscApprox_spec`, `irrational_acsc_of_toVal`, `acscApprox_isSome_exists`, `two_pow_le_of_exponent`, `acsc_abs_eq`.

<a id="core-159"></a>
### `AzBigExpFloat/Acsc`

**The arccosecant**: `acscPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `acsc x` — the certified Ziv loop (no fuel) on `acscApprox`, always on `\|x\|` (negated mode and result for `x < 0`). `acsc NaN = NaN`, `acsc x = NaN` for `\|x\| < 1` (including `0`), `acsc (±∞) = 0`, `acsc (±1) = ±π/2` correctly rounded. Tests: `AzBigExpFloat/Tests/Acsc`.

<a id="core-160"></a>
### `AzBigExpFloat/AcscRat`

**The arccosecant of a rational, plain and with a period**: `acscRatPrecRound q p mode`, `acscRat q p` = `asinRatPrecRound q⁻¹` for `\|q\| ≥ 1` (`den ≤ num`), `NaN` otherwise; `acscRatWithPeriodPrecRound q u p mode`, `acscRatWithPeriod q u p` = `asinRatWithPeriodPrecRound q⁻¹ u` likewise. Tests: `AzBigExpFloat/Tests/AcscRat`.

<a id="core-161"></a>
### `AzBigExpFloat/AcscWithPeriod`

**The arccosecant with a period**: `acscWithPeriodPrecRound x u p mode` = `arccsc (x) u / (2π)` for a `UInt64` `u`, in `[−u/4, u/4]`, odd in `x`, correctly rounded in every mode with the exact comparison, `acscWithPeriod x u`. `NaN` for `NaN` and `\|x\| < 1` (also for `u = 0`); `±∞ ↦ 0`; `u = 0 ↦ 0`; `±1 ↦ ±u/4`; `±2 ↦ ±u/12` (correctly rounded rational); otherwise the certified Ziv loop (no fuel) on `acscPeriodApprox`. Tests: `AzBigExpFloat/Tests/AcscWithPeriod`.

<a id="core-162"></a>
### `AzBigExpFloat/AsecBracket`

**The bracket of `arcsec x = arccos (1/x)`** (`\|x\| > 1`): `arcsec a = 2 arctan √((a − 1)/(a + 1))` for `a > 1` — no reciprocal — and `arcsec (−a) = π − arcsec a`; `asecWork` (the arctangent level: relative accuracy for the small result next to `1`), `asecBracket` (width `≤ 2^(−w)`), `asecApprox`.

<a id="core-163"></a>
### `AzBigExpFloat/Asec`

**The arcsecant**: `asecPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `asec x` — the certified Ziv loop (no fuel) on `asecApprox`. `asec NaN = NaN`, `asec x = NaN` for `\|x\| < 1` (including `0`), `asec (±∞) = π/2` correctly rounded, `asec 1 = 0` (the only exact case), `asec (−1) = π` correctly rounded. Tests: `AzBigExpFloat/Tests/Asec`.

<a id="core-164"></a>
### `AzBigExpFloat/AsecRat`

**The arcsecant of a rational, plain and with a period**: `asecRatPrecRound q p mode`, `asecRat q p` = `acosRatPrecRound q⁻¹` for `\|q\| ≥ 1` (`den ≤ num`), `NaN` otherwise; `asecRatWithPeriodPrecRound q u p mode`, `asecRatWithPeriod q u p` = `acosRatWithPeriodPrecRound q⁻¹ u` likewise (the reciprocal of a rational is exact). Tests: `AzBigExpFloat/Tests/AsecRat`.

<a id="core-165"></a>
### `AzBigExpFloat/AsecWithPeriodBracket`

**The bracket of `arcsec (x) u / (2π)`** for a float `\|x\| > 1`: `acosPeriodOf` at `a = 1/\|x\|` without forming the reciprocal — `asecBracket false x` for `arccos (1/\|x\|)` and `asecComplement` (its complement in `π/2`, clamped at `0`) for `arcsin (1/\|x\|)`; `asecPeriodBracket`, `asecPeriodApprox`.

<a id="core-166"></a>
### `AzBigExpFloat/AsecWithPeriod`

**The arcsecant with a period**: `asecWithPeriodPrecRound x u p mode` = `arcsec (x) u / (2π)` for a `UInt64` `u`, in `[0, u/2]`, correctly rounded in every mode with the exact comparison, `asecWithPeriod x u`. `NaN` for `NaN` and `\|x\| < 1` (also for `u = 0`); `±∞ ↦ u/4`; `u = 0 ↦ 0`; `1 ↦ 0`; `−1 ↦ u/2`; `2 ↦ u/6`; `−2 ↦ u/3` (correctly rounded rationals); otherwise the certified Ziv loop (no fuel) on `asecPeriodApprox`, oriented. Tests: `AzBigExpFloat/Tests/AsecWithPeriod`.

<a id="core-167"></a>
### `AzBigExpFloat/AsinBracket`

**The bracket of `arcsin \|x\|`** by the half-angle identity `arcsin a = 2 arctan (a/(1 + √(1 − a²)))` (an arctangent argument in `(0, 1)` for every `a`, no case distinction, no `π`): `asinSqrt` (`√(1 − a²)` with relative accuracy from the correctly rounded `1 − a`, `1 + a`), `asinArgOf` (the quotient `a/(1 + s)` from enclosures of `a` and `s`), `asinArg` (the enclosure of the argument), `asinBracket` (the doubled `atanWiden`, relative accuracy, width `≤ 2^(−w)`), `asinApprox`, `asinTiny?` (the test of `tanTiny?`).

<a id="core-168"></a>
### `AzBigExpFloat/Equiv/AsinBracket`

`arcsin_eq_two_arctan`, `arcsin_bounds_of_small` (`a < arcsin a ≤ a + a³` for `0 < a ≤ 1/2`), `irrational_arcsin_rat` (from `irrational_sin_rat`), `asinSqrt_spec`, `asinArgOf_spec`, `asinArg_spec` (width `≤ 40·2^(−P)`), `asinDouble_spec`, **`asinBracket_spec`**, `arcsin_eq_of_neg_iff`, `asinApprox_spec`, `irrational_arcsin_of_toVal`, `abs_lt_one_of_exponent`, `asinApprox_isSome_exists`, `asinPatch` (+ `_neg`, `_bounds`, `_eq`: the arcsine patched above `1/2` for the generic tiny lemmas), `two_zpow_le_half`, `asinTiny?_eq`, `eq_signed_of_abs_eq`.

<a id="core-169"></a>
### `AzBigExpFloat/Asin`

**The arcsine**: `asinPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `asin x` — tiny arguments by `asinTiny?`, otherwise the certified Ziv loop (no fuel) on `asinApprox`, total because `arcsin x` is irrational for every nonzero float in `[−1, 1]`. `asin NaN = NaN`, `asin x = NaN` for `\|x\| > 1` (in particular `±∞`), `asin (±1) = ±π/2`, `asin 0 = 0`. Tests: `AzBigExpFloat/Tests/Asin`.

<a id="core-170"></a>
### `AzBigExpFloat/AsinRat`

**The arcsine of a rational**: `asinRatPrecRound q p mode` (correctly rounded in every mode, with the exact comparison), `asinRat q p` — `0` at `0`, `±π/2` at `±1`, `NaN` for `\|q\| > 1`, tiny arguments by `asinTinyRat?`, otherwise the certified Ziv loop (no fuel) on `asinRatApprox`. Tests: `AzBigExpFloat/Tests/AsinRat`.

<a id="core-171"></a>
### `AzBigExpFloat/Equiv/AsinWithPeriodBracket`

`arcsin_one_half`, **`irrational_arcsin_rat_mul_div_two_pi`** (`arcsin (q) U / (2π)` is irrational for a rational `q ∈ [−1, 1]` other than `0`, `±1/2`, `±1`, by Niven's theorem for the sine), `irrational_asinPeriod_of_toVal`, `asinAbsEncl_spec`, `asinPeriodScale_spec` (width `≤ 3U 2^(−w)`), `asinPeriodApprox_spec`, `asinPeriod_eq_of_neg_iff`, `asinPeriodApprox_isSome_exists`.

<a id="core-172"></a>
### `AzBigExpFloat/AsinWithPeriod`

**The arcsine with a period**: `asinWithPeriodPrecRound x u p mode` = `arcsin (x) u / (2π)` for a `UInt64` `u`, correctly rounded in every mode with the exact comparison, `asinWithPeriod x u`; `turnTwelfth` (`±u/12` as the correctly rounded rational). `NaN` for `NaN`, `±∞`, `\|x\| > 1` (also for `u = 0`); `0 ↦ 0`; `u = 0 ↦ 0`; `±1 ↦ ±u/4`; `±1/2 ↦ ±u/12`; otherwise the certified Ziv loop (no fuel) on `asinPeriodApprox`. Tests: `AzBigExpFloat/Tests/AsinWithPeriod`.

<a id="core-173"></a>
### `AzBigExpFloat/AsinPi`

**`arcsin (x) / π`** (IEEE 754 `asinPi`, without signed zeros): `asinPiPrecRound x p mode`, `asinPi x` for a float, `asinPiRatPrecRound q p mode`, `asinPiRat q p` for an `AzRat` — the period-`2` cases. `0 ↦ 0`, `±1 ↦ ±1/2`, `±1/2 ↦ ±1/6` (correctly rounded), `NaN` outside `[−1, 1]`. Tests: `AzBigExpFloat/Tests/AsinPi`.

<a id="core-174"></a>
### `AzBigExpFloat/Atan`

**The arctangent**: `atanPrecRound x p mode` (correctly rounded in every mode, with the exact comparison), `atan x` — tiny arguments by `atanTiny?`, otherwise the certified Ziv loop (no fuel) on `atanApprox`, total because `arctan x` is irrational for every nonzero float (`irrational_arctan_rat`). `arctan NaN = NaN`, `arctan (±∞) = ±π/2` (rounded), `arctan 0 = 0`. Tests: `AzBigExpFloat/Tests/Atan`. Benchmark: `az_float_atan`.

<a id="core-175"></a>
### `AzBigExpFloat/AtanBracket`

**The bracket of `arctan \|x\|`** from the sine and the cosine, by a certified order-five iteration: `atanBase` (`[t − t³/3, t]`), `atanStepAt`/`atanStep` (`arctan t = y + arctan δ`, `δ = (t cos y − sin y)/(cos y + t sin y)` with `sin y`, `cos y` from `sinCosFix`, result `[y + δ_lo − (δ³/3)_hi, y + δ_hi − (δ³/3)_lo + (δ⁵/5)_hi]`, plus a flag certifying `y ≤ arctan t`), the **unverified machine-word seed** `atanSeedFix`/`atanSeed` (62-bit fixed point, Euler's series) and `atanSeeded?` (one step from the seed for levels `K ≤ 256`, accepted only when the flag holds and the measured width is `≤ (3/4) 2^(−K)`), `atanLoop` (level `K ≤ 256` from the seed, otherwise and as the proven fallback from level `⌈K/5⌉`; width `≤ (3/4) 2^(−K)`), `atanWork`, `atanBracket` (`\|x\| < 1`: relative accuracy; `\|x\| ≥ 1`: `π/2 − arctan (1/\|x\|)` with the Lipschitz widening), `atanApprox`, `atanTiny?` (the test of `sinTiny?`).

<a id="core-176"></a>
### `AzBigExpFloat/Equiv/AtanBracket`

`sub_cube_div_three_le_arctan`, `arctan_le_sub_cube_add_fifth`, `arctan_sub_arctan_le` (`1`-Lipschitz), `tan_le_five_fourths_mul`, `arctan_sub_eq_arctan_div` (the addition formula), `irrational_arctan_rat`, `irrational_arctan_of_toVal`, `arctan_eq_of_neg_iff`; `IsEncl0W.div_pos` (quotient of enclosures with a width bound); `atanBase_spec`, `atanStep_prec`, `atanStep_num`, `atanStep_encl`, `atanStep_cube`, `atanStep_assemble`, `atanStepAt_spec`, `atanStep_spec`, `atanSeeded?_spec`, `atanLoop_spec`, **`atanBracket_spec`** (width `≤ 2^(−w)`), `atanApprox_spec`, `atanApprox_isSome_exists`, `atanTiny?_eq`.

<a id="core-177"></a>
### `AzBigExpFloat/Atan2Bracket`

**The bracket of `atan2 (y, x)`** for finite nonzero floats: `enclApprox` (the ends of an enclosure as `Roundable`s, negated and swapped on demand), `piShiftEncl` (`π ± A`, `π/2 ± A`), `atanQuot` (`arctan (n/d)` for `0 < n ≤ d` by two divisions and `atanWiden`), `atanQuotRel` (the same with relative accuracy; a tiny quotient `q` gives `[q − q 2^(2e), q']`), `atan2Bracket` (the arctangent of the smaller of `\|y\|`, `\|x\|` over the larger, shifted by `π/2` or `π` according to the octant; width `≤ 2^(−w)`), `atan2Approx`, `piThreeQuartersApprox`.

<a id="core-178"></a>
### `AzBigExpFloat/Equiv/Atan2Bracket`

`arg_of_re_pos`, `atan2Abs`, **`arg_eq_atan2Abs`** (`Complex.arg (x + iy) = ± atan2Abs \|y\| \|x\|`), `irrational_arg_of_rat` (the angle of a rational point off the real axis is irrational), `enclApprox_spec`, `piShiftEncl_spec`, `divPrecRound_unit`, `atanQuot_spec`, `atanQuotRel_spec`, **`atan2Bracket_spec`**, `atan2Approx_spec`, `irrational_arg_of_toVal`, `irrational_atan2Abs_of_toVal`, `atan2Approx_isSome_exists`, `irrational_three_pi_div_four`, `piThreeQuartersApprox_spec`, `piThreeQuartersApprox_isSome_exists`.

<a id="core-179"></a>
### `AzBigExpFloat/Atan2Rat`

**`atan2 (y, x)` for `AzRat` arguments**: `atan2RatPrecRound y x p mode` (correctly rounded in every mode, with the exact comparison), `atan2Rat y x p`. `y = 0` gives `0` for `x ≥ 0` and `π` for `x < 0`; `x = 0` gives `±π/2`; otherwise the certified Ziv loop (no fuel) on `atan2RatApprox`. Tests: `AzBigExpFloat/Tests/Atan2Rat`.

<a id="core-180"></a>
### `AzBigExpFloat/Atan2WithPeriodBracket`

**The bracket of `atan2 (y, x) u / (2π)`** for finite nonzero floats: `turnShift` (`c ± S` for an exact float `c`), `atan2PeriodBracket` (`S`, `u/4 ∓ S`, `u/2 − S` by octant with `S = arctan (r) u/(2π)` from `atanPeriodScale`; the quarter and half turns are exact floats), `atan2PeriodOrient` (the orientation of the Ziv loop: an exact end of the enclosure must be the lower one), `atan2PeriodApprox`.

<a id="core-181"></a>
### `AzBigExpFloat/Equiv/Atan2WithPeriodBracket`

**`irrational_arg_mul_div_two_pi`** (the angle of a rational point off the axes and the diagonals is an irrational fraction of a turn), `irrational_atan2Period_of_toVal`, `turnShift_spec`, `atanPeriodScale_atanQuot_spec`, **`atan2PeriodBracket_spec`** (width `≤ 4U 2^(−w)`), `atan2PeriodApprox_spec`, `arg_period_eq`, `irrational_atan2AbsPeriod_of_toVal`, `atan2PeriodApprox_isSome_exists`.

<a id="core-182"></a>
### `AzBigExpFloat/Atan2WithPeriod`

**`atan2 (y, x) u / (2π)`**: `atan2WithPeriodPrecRound y x u p mode` (the angle of `(x, y)` in `u`ths of a turn, in `(−u/2, u/2]`, correctly rounded in every mode with the exact comparison), `atan2WithPeriod y x u`; `turnFracN` (`± n u 2^(−k)`). Rational values, returned as roundings of the exact value: `±u/8`, `±3u/8`, `±u/4` for `y = ±∞`; `0`, `±u/2` for `x = ±∞`; `0`, `u/2` for `y = 0`; `±u/4` for `x = 0`; `±u/8`, `±3u/8` on the diagonals `\|y\| = \|x\|`; `0` for `u = 0`. Otherwise the certified Ziv loop (no fuel) on `atan2PeriodApprox`. No negative zero. Tests: `AzBigExpFloat/Tests/Atan2WithPeriod`.

<a id="core-183"></a>
### `AzBigExpFloat/Atan2RatWithPeriodBracket`

**The bracket of `atan2 (y, x) u / (2π)` for rationals**: `atan2RatPeriodBracket t xpos u w` for the rational quotient `t = \|y\|/\|x\|` (`S`, `u/4 ∓ S`, `u/2 − S` with `S` = `atanPeriodScale` of `atanRatAbsEncl` of `t` or `1/t`; exact quarter and half turns), `atan2RatPeriodOrient`, `atan2RatPeriodApprox`.

<a id="core-184"></a>
### `AzBigExpFloat/Atan2RatWithPeriod`

**`atan2 (y, x) u / (2π)` for `AzRat` arguments**: `atan2RatWithPeriodPrecRound y x u p mode`, `atan2RatWithPeriod y x u p`. Rational values (`0`, `u/2` for `y = 0`; `±u/4` for `x = 0`; `±u/8`, `±3u/8` for `\|y\| = \|x\|`; `0` for `u = 0`) as roundings of the exact value; otherwise the certified Ziv loop (no fuel) on `atan2RatPeriodApprox`. Tests: `AzBigExpFloat/Tests/Atan2RatWithPeriod`.

<a id="core-185"></a>
### `AzBigExpFloat/Atan2Pi`

**`atan2 (y, x) / π`** (IEEE 754 `atan2Pi`, without signed zeros): `atan2PiPrecRound y x p mode`, `atan2Pi y x` for floats, `atan2PiRatPrecRound y x p mode`, `atan2PiRat y x p` for `AzRat` arguments — the period-`2` cases of `atan2WithPeriodPrecRound` and `atan2RatWithPeriodPrecRound`. Tests: `AzBigExpFloat/Tests/Atan2Pi`.

<a id="core-186"></a>
### `AzBigExpFloat/Atan2`

**`atan2 (y, x)`**: `atan2PrecRound y x p mode` (the angle of `(x, y)` in `(−π, π]`, correctly rounded in every mode with the exact comparison), `atan2 y x`; `piThreeQuartersPrecRound` (`3π/4`), `signedRound`. The IEEE 754 table without negative zero: `NaN`; `y = 0` gives `0` for `x ≥ 0`, `+∞` and `π` for `x < 0`, `−∞`; `x = 0` gives `±π/2`; `y = ±∞` gives `±π/2`, `±π/4` (`x = +∞`), `±3π/4` (`x = −∞`); finite `y ≠ 0` gives `0` at `x = +∞` and `±π` at `x = −∞`. Otherwise the certified Ziv loop (no fuel) on `atan2Approx`, run on the negative angle (an exact end of the enclosure must be the lower one). Tests: `AzBigExpFloat/Tests/Atan2`.

<a id="core-187"></a>
### `AzBigExpFloat/AtanRatBracket`

**The bracket of `arctan \|q\|` for an `AzRat` `q`**: `atanWiden` (the levels of `atanLoop` at a float `r_lo` with `r_lo ≤ t ≤ r_hi`, upper end widened by `r_hi − r_lo`), `atanRatBracket` (`\|q\| ≤ 1`: the widening at `⌊\|q\|⌋_V`, `⌈\|q\|⌉_V` with relative accuracy; `\|q\| > 1`: `π/2 − arctan (1/\|q\|)` through the rational reciprocal), `atanRatApprox`, `atanTinyRat?` (the test of `sinTinyRat?`).

<a id="core-188"></a>
### `AzBigExpFloat/AtanRat`

**The arctangent of a rational**: `atanRatPrecRound q p mode` (correctly rounded in every mode, with the exact comparison), `atanRat q p` — `arctan 0 = 0`, tiny arguments by `atanTinyRat?`, otherwise the certified Ziv loop (no fuel) on `atanRatApprox`, total because `arctan q` is irrational for every rational `q ≠ 0`. Tests: `AzBigExpFloat/Tests/AtanRat`.

<a id="core-189"></a>
### `AzBigExpFloat/AtanWithPeriod`

**The arctangent with a period**: `atanWithPeriodPrecRound x u p mode` = `arctan (x) u / (2π)` for a `UInt64` `u` (degrees for `u = 360`), correctly rounded in every mode with the exact comparison, `atanWithPeriod x u`; `turnFraction`. `NaN ↦ NaN`, `±∞ ↦ ±u/4`, `0 ↦ 0`, `u = 0 ↦ 0`, `±1 ↦ ±u/8` (the only rational values, rounded when the precision does not hold them); otherwise `atan2WithPeriodPrecRound x 1 u` (which keeps the quarter turn exact, so a huge `x` costs nothing extra). No negative zero. Tests: `AzBigExpFloat/Tests/AtanWithPeriod`.

<a id="core-190"></a>
### `AzBigExpFloat/AtanRatWithPeriod`

**The arctangent of a rational with a period**: `atanRatWithPeriodPrecRound q u p mode` = `arctan (q) u / (2π)` for an `AzRat` `q` and a `UInt64` `u`, correctly rounded in every mode with the exact comparison, `atanRatWithPeriod q u p`. `q = 0 ↦ 0`, `u = 0 ↦ 0`, `q = ±1 ↦ ±u/8` (rounded); otherwise `atan2RatWithPeriodPrecRound q 1 u` (which keeps the quarter turn exact, so a huge `q` costs nothing extra). Tests: `AzBigExpFloat/Tests/AtanRatWithPeriod`.

<a id="core-191"></a>
### `AzBigExpFloat/AtanPi`

**`arctan (x) / π`** (IEEE 754 `atanPi`, without signed zeros): `atanPiPrecRound x p mode`, `atanPi x` for a float, `atanPiRatPrecRound q p mode`, `atanPiRat q p` for an `AzRat` — the period-`2` cases of `atanWithPeriodPrecRound` and `atanRatWithPeriodPrecRound`. Exact values `0`, `±1/4` at `±1`, `±1/2` at `±∞`. Tests: `AzBigExpFloat/Tests/AtanPi`.

<a id="core-192"></a>
### `AzBigExpFloat/Csc`

**The cosecant family**: `cscPrecRound x p mode`/`csc x`, `cscRatPrecRound q p mode`/`cscRat q p`, `cscWithPeriodPrecRound x u p mode`/`cscWithPeriod x u` (`csc (2π x / u)`), `cscRatWithPeriodPrecRound`/`cscRatWithPeriod`, `cscPiPrecRound`/`cscPi`, `cscPiRatPrecRound`/`cscPiRat` — each a certified Ziv loop on the reciprocal of a sine bracket, preceded by a tiny-argument test. **Poles** (Malachite's convention): `csc 0 = +∞`; with a period, a multiple of `1/2` gives exactly `±∞` with the sign of `x` (`cscPeriodCore`: reduced denominators `1, 2` → pole, `4` → `±1`, `12` → `±2`, otherwise the loop). `u = 0` → `NaN`. Tests: `AzBigExpFloat/Tests/Csc`.

<a id="core-193"></a>
### `AzBigExpFloat/CscBracket`

`cscBracket`, `cscRatBracket`, `cscPeriodBracket` (`tanOfSinCos` with the exact numerator `1` over `sinBracket` / `sinRatBracket` / `sinPeriodBracket`) and their `…Approx`; the tiny-argument test `cscTinyCore?` (`1/a < csc a ≤ 1/a + a` for `alo ≤ a ≤ ahi`; always tested on the positive value so that an exact `1/\|x\|` sits at the open side) with `cscTiny?`, `cscTinyRat?`, `cscPeriodTiny?`, `periodTinyArg`.

<a id="core-194"></a>
### `AzBigExpFloat/Equiv/CscBracket`

**`Spec.cscSigned`** (`1 / sin θ`, at a pole the infinity with the sign of the argument, `+∞` at `0`), `Spec.cscCore`, `cscSigned_two_pi_div`, `cscSigned_self`; `reciprocalNeg_valid_or_none`, `reciprocalNeg_isSome_exists`; the instances `cscApprox_*`, `cscRatApprox_*`, `cscPeriodApprox_*`; `csc_bounds_of_small`, `cscTinyCore?_eq`, `periodTinyArg_spec`, `cscTiny?_eq`, `cscTinyRat?_eq`, `cscPeriodTiny?_eq`.

<a id="core-195"></a>
### `AzBigExpFloat/SinCosRat`

**The sine and the cosine of a rational together**: `sinCosRatPrecRound q p mode : (AzBigExpFloat × Ordering) × (AzBigExpFloat × Ordering)` = `(sinRatPrecRound q p mode, cosRatPrecRound q p mode)` from **one** computation, `sinCosRat q p : AzBigExpFloat × AzBigExpFloat` — the certified joint Ziv loop (`zivLoopCertified₂`) on `sinCosRatApprox`; `q = 0`, `p = 0` and tiny arguments delegated to `sinRatPrecRound`/`cosRatPrecRound`. Tests: `AzBigExpFloat/Tests/SinCosRat`.

<a id="core-196"></a>
### `AzBigExpFloat/SinCosRatBracket`

`sinCosRatBracket q w` (`sinCosBracket` at the float next to `q` on the side of zero, both components widened by the Lipschitz bound), `sinCosRatApprox`; components equal to `sinRatBracket`/`cosRatBracket` and `sinRatApprox`/`cosRatApprox` by `rfl` (`sinCosRatBracket_fst`/`_snd`, `sinCosRatApprox_fst`/`_snd`) — `cosRatBracket` uses the same centre as `sinRatBracket` since 2026-11-13.

<a id="core-197"></a>
### `AzBigExpFloat/SinCosWithPeriod`

**The sine and the cosine with a period together**: `sinCosWithPeriodPrecRound x u p mode : (AzBigExpFloat × Ordering) × (AzBigExpFloat × Ordering)` = `(sinWithPeriodPrecRound x u p mode, cosWithPeriodPrecRound x u p mode)` from **one** computation, `sinCosWithPeriod x u : AzBigExpFloat × AzBigExpFloat` — after the exact reduction `periodFrac`, the certified joint Ziv loop (`zivLoopCertified₂`) on `sinCosPeriodApprox` when the reduced denominator is none of `1, 2, 3, 4, 6, 12` (both values irrational); `u = 0`, special values, `p = 0`, tiny arguments and those denominators delegated to the separate functions. Tests: `AzBigExpFloat/Tests/SinCosWithPeriod`.

<a id="core-198"></a>
### `AzBigExpFloat/SinCosWithPeriodBracket`

`sinCosPeriodBracket r w` (`sinCosBracket` at the float `t` of `sinPeriodBracket`/`cosPeriodBracket`, both components widened by `2^(6−W)`), `sinCosPeriodApprox neg`; components equal to the separate brackets and approximations by `rfl` (`sinCosPeriodBracket_fst`/`_snd`, `sinCosPeriodApprox_fst`/`_snd`).

<a id="core-199"></a>
### `AzBigExpFloat/SinCosRatWithPeriod`

**The sine and the cosine with a period of a rational together**: `sinCosRatWithPeriodPrecRound q u p mode : (AzBigExpFloat × Ordering) × (AzBigExpFloat × Ordering)` = `(sinRatWithPeriodPrecRound q u p mode, cosRatWithPeriodPrecRound q u p mode)` from **one** computation, `sinCosRatWithPeriod q u p : AzBigExpFloat × AzBigExpFloat` — the reduction `periodFracRat` and the joint loop on `sinCosPeriodApprox` of `sinCosWithPeriodPrecRound`; `u = 0`, `q = 0`, `p = 0`, tiny arguments and the denominators `1, 2, 3, 4, 6, 12` delegated. Tests: `AzBigExpFloat/Tests/SinCosRatWithPeriod`.

<a id="core-200"></a>
### `AzBigExpFloat/SinWithPeriod`

**The sine with a period**: `sinWithPeriodPrecRound x u p mode` = `sin (2π x / u)` for a float `x` and a `UInt64` period `u` (correctly rounded, with the exact comparison), `sinWithPeriod x u` — exact reduction `periodFrac`, the rational values (`0`, `±1`, `±1/2` at the reduced denominators `1, 2`, `4`, `12`) returned exactly, tiny arguments by `sinPeriodTiny?` before any reduction, otherwise the certified Ziv loop on `sinPeriodApprox`, total by Niven's theorem for the sine. Tests: `AzBigExpFloat/Tests/SinWithPeriod`.

<a id="core-201"></a>
### `AzBigExpFloat/SinWithPeriodBracket`

**The brackets of `sin (2π x / u)`**: `sinPeriodBracket r w` (`sinBracket` at `t = ⌊2⌊r⌋_W·lo⌋_W`, widened by `2^(6−W)`), `sinPeriodApprox neg`, the tiny bracket `sinPeriodTinyBracket m u E e' W` (`m/u` and `π` in floats, the exponent by exact shifts, `y − y·2^(2e') < sin y < y`), `sinPeriodTiny?`, `signedPow2`.

<a id="core-202"></a>
### `AzBigExpFloat/Equiv/SinWithPeriodBracket`

**`sinPeriodBracket_spec`** (width `sinPeriodEps`), `tendsto_sinPeriodEps`, `sinPeriodApprox_spec`, `irrational_sign_mul`, `irrational_sin_two_pi_mul_toRat`, `sinPeriodApprox_isSome_exists`, `num_eq_ofNat_iff`, `sin_two_pi_mul_toRat_of_den_eq_four`/`_twelve`, `toVal_signedPow2`, `sinPeriodTinyBracket_spec`, `sinPeriodTiny?_cond`, `sinPeriodTiny?_eq`.

<a id="core-203"></a>
### `AzBigExpFloat/SinRatWithPeriod`

**The sine with a period of a rational**: `sinRatWithPeriodPrecRound q u p mode` = `sin (2π q / u)` for an `AzRat` `q` and a `UInt64` period `u` (correctly rounded, with the exact comparison), `sinRatWithPeriod q u p` — `periodFracRat`, the exact values at the reduced denominators `1, 2`, `4`, `12`, `sinPeriodTiny?` (numerator `num q`, denominator `den q · u`, no shift) before the reduction, otherwise the certified Ziv loop on `sinPeriodApprox`. Tests: `AzBigExpFloat/Tests/SinRatWithPeriod`.

<a id="core-204"></a>
### `AzBigExpFloat/SinPi`

**`sin (π x)`**: `sinPiPrecRound x p mode`, `sinPi x` for a float, `sinPiRatPrecRound q p mode`, `sinPiRat q p` for an `AzRat` — the period-`2` cases of `sinWithPeriodPrecRound` and `sinRatWithPeriodPrecRound` (exact reduction; exact values at integers, half-integers and rational odd sixths). Tests: `AzBigExpFloat/Tests/SinPi`.

<a id="core-205"></a>
### `AzBigExpFloat/SinRatBracket`

**The bracket of `sin \|q\|` for a rational `q`**: `sinRatBracket q w` = `sinBracket` at the float of `⌊q⌋_W`, `⌈q⌉_W` nearer zero, widened by `⌈⌈q⌉_W − ⌊q⌋_W⌉₆₄` (Lipschitz); `sinRatApprox` (ends negated and swapped for `q < 0`); `sinTinyCore?`, `negAbsRat`, `sinTinyRat?` (one `roundingPossible` test next to `−\|q\|`).

<a id="core-206"></a>
### `AzBigExpFloat/Equiv/SinRatBracket`

`sinEps_le_one`, **`sinRatBracket_spec`** (width `sinRatEps`), `tendsto_sinRatEps`, `sin_toRat_eq`, `sinRatApprox_spec`, `irrational_sin_toRat`, `sinRatApprox_isSome_exists`, `sinTinyCore?_eq_of`/`sinTinyRat?_eq_of` (generic in an odd `f` with `a − a³ ≤ f a < a`), `sinTinyCore?_eq`, `toRat_negAbsRat`, `sinTinyRat?_eq`.

<a id="core-207"></a>
### `AzBigExpFloat/CosWithPeriod`

**`cos (2π x / u)` for an integer period `u : UInt64`** (degrees for `u = 360`): `cosWithPeriodPrecRound x u p mode` (correctly rounded, with the exact comparison), `cosWithPeriod x u`. Exact reduction `periodFrac` of `x/u = m 2^E / u` to `r ∈ [0, 1)`; the reduced denominator decides rationality (Niven, `Theory/Transcendental/Niven`): `1, 2, 4, 3, 6` give `1, −1, 0, −1/2, 1/2` exactly, otherwise the certified Ziv loop on `cosPeriodApprox r`. `u = 0`, `NaN`, `±∞` give `NaN`. Tests: `AzBigExpFloat/Tests/CosWithPeriod`.

<a id="core-208"></a>
### `AzBigExpFloat/CosWithPeriodBracket`

`periodFrac m E u` (the fractional part of `m 2^E / u` as a reduced `AzRat`; for `E ≥ 0` via `powTwoMod u E = 2^E mod u` by square-and-multiply, never forming `m 2^E`); **`cosPeriodBracket r w`**: `cosBracket t 3 w` at `t = ⌊2 ⌊r⌋_W lo⌋_W` (`lo` from `piBracket W`, `W = cosWork 3 w`) widened by `2^(6−W)`; `cosPeriodApprox`.

<a id="core-209"></a>
### `AzBigExpFloat/Equiv/CosWithPeriodBracket`

`powTwoMod_toNat`, `periodFrac_spec`, `den_toRat_eq`/`den_toRat_ne`; **`cosPeriodBracket_spec`** (width `cosPeriodEps w`, `0 ≤ r < 1`, `w ≥ 64`), `tendsto_cosPeriodEps`, `cosPeriodApprox_spec`, `irrational_cos_two_pi_mul_toRat`, `cosPeriodApprox_isSome_exists`. Also `periodFracRat q u` (the fractional part of `\|q\|/u` for a rational `q`, in `AzBigExpFloat/CosWithPeriodBracket`) with `periodFracRat_spec`.

<a id="core-210"></a>
### `AzBigExpFloat/CosRatWithPeriod`

**`cos (2π q / u)` for an `AzRat` `q` and a period `u : UInt64`**: `cosRatWithPeriodPrecRound q u p mode` (correctly rounded, with the exact comparison), `cosRatWithPeriod q u p`. Exact reduction `periodFracRat`, the Niven denominators for the exact values `1, −1, 0, ∓1/2`, otherwise the certified Ziv loop on `cosPeriodApprox`; tiny arguments by `cosTiny?`. `u = 0`, `p = 0` give `NaN`. Tests: `AzBigExpFloat/Tests/CosRatWithPeriod`.

<a id="core-211"></a>
### `AzBigExpFloat/CosPi`

**`cos (π x)`**: `cosPiPrecRound x p mode`, `cosPi x` for a float, `cosPiRatPrecRound q p mode`, `cosPiRat q p` for an `AzRat` — the period-`2` cases of `cosWithPeriodPrecRound` and `cosRatWithPeriodPrecRound` (exact reduction; exact values at integers, half-integers and rational thirds). Tests: `AzBigExpFloat/Tests/CosPi`.

<a id="core-212"></a>
### `AzBigExpFloat/Equiv/EulerGamma`

`lnBracketOf_spec`, `lnNatBracket_spec`, `toVal_eulerGamma_tail`, `eulerGammaN_le_arg`, `exp_neg_div_le_of_eulerGammaN_le` (`e^(−n)/n ≤ 2^(−w−5)` for `n ≥ eulerGammaN w`, from `Real.log_two_lt_d9`), `abs_tail_eulerGamma_le`, `eulerGammaBracketAt_spec`, `eulerGammaBracket_spec` (strict enclosure of `γ`: `AzInt.sweeneyHornerEncl_spec`, `seriesBracket_spec_of`, `lnNatBracket_spec`, `expIntegralE1_le`, `abs_tsum_sweeneyTerm_sub_sum_le_of_le`, and `one_half_lt_eulerMascheroniConstant` for the signs), `eulerGammaApprox_spec`, **`eulerGammaPrecRound_eq_or`** (`= liftVal₀ (some γ)` or `(nan, .eq)`).

<a id="core-213"></a>
### `AzBigExpFloat/PiBracket`

**The bracket of `π`**: `piBracket w = piMachinBracket w`, **Machin's formula** `π = 16 arctan(1/5) − 4 arctan(1/239)` (`PiBinarySplitting.lean`) with the two series summed exactly by binary splitting in pairs (`AzNat.atanNumDen`, `piMachinN₁ w = ⌊(w+5)/8⌋ + 1` and `piMachinN₂ w = ⌊(w+5)/28⌋ + 1` pairs), each a `seriesBracket` at `w + 8` bits, the tails `2^(−w−5)` added on the appropriate side and the combination with exact shifts and directed rounding; `4.6×` faster than Brent–Salamin at 53 bits, `1.3×` at 20000. The former method is kept as `piAgmBracket` (MCA §4.8.2, `BrentSalamin.lean`): the Gauss–Legendre iteration `a' = (a+b)/2`, `b' = √(ab)`, `s' = s − 2^(n+1)((a−b)/2)²` from `a₀ = 1`, `b₀ = 1/√2`, `s₀ = 1/2`, run `piSteps w = ⌊lg w⌋ + 1` times on a single triple `PiPt = ⟨a, b, s⟩` with every operation rounded down (`piStep`, `piIter`, `piInit`), then the point quotient `q = ⌊2⌊a_{N+1}²⌋/s_N⌋` widened on both sides by the a priori slack `piErr w = 2^(3N + 13 − w)` (`piBracketAt`); `piAgmBracket w = piBracketAt (piWork w)` runs this at `piWork w = w + 3 piSteps w + 16` bits so that the bracket is at most `2^(3−w)` wide; `piApprox` is `piBracket` as `Roundable`s; `clampNonneg` (lower end of a difference clamped at `0`) is kept for `AzBigExpFloat/Interval`.

<a id="core-214"></a>
### `AzBigExpFloat/Interval`

**Interval evaluation with directed rounding**: `Encl = AzBigExpFloat × AzBigExpFloat` with `add`, `sub`, `subNonneg` (lower end clamped at `0`), `mul`, `div`, `pow`, `widen`, `neg`, `nat`, `pi` (`piBracket`) and `exp` (`expBracketAt`); `valData` (sign, numerator, denominator of a float) and `toDecimalPlaces` (fixed-point decimal rendering), for kernel-checked numerics (`decide +kernel`).

<a id="core-215"></a>
### `AzBigExpFloat/Equiv/DirectedRounding`

Quantitative directed rounding: `FloorOf w x r` / `CeilOf w x r` (`r` within `2x·2^(−w)` of `x ≥ 0` on the right side, from `truncError_spec`), with the operation-level versions `addFloor_err`, `subFloor_le/err`, `mulFloor_err`, `sqrFloor_err`, `sqrtFloor_err`, `divFloor_err` and the `Ceiling` counterparts, the signed `addFloor_abs`, `divFloor_abs`/`divCeiling_abs` (error `≤ 2|x|·2^(−w)`, any sign), the precision changes `setPrecFloor_err`/`setPrecCeiling_err`; `toVal_shiftLeft_of_toVal`, `toVal_sign_of_isNegative`. The raw material for width analyses of interval iterations.

<a id="core-216"></a>
### `AzBigExpFloat/Equiv/PiBracket`

Brent–Salamin: the point invariant `PiPoint w n p` (`|a − a_n|, |b − b_n| ≤ 2^(2n+4) 2^(−w)`, `|s − s_n| ≤ 2^(3n+7) 2^(−w)`), established by `piPoint_init` and preserved by `piStep` (`piPoint_step` from the absolute-error steps `mean_step` (`+3u`), `geo_step` (`×4`, via `|√m − √(ab)| ≤ 3/2 |m − ab|`), `diffsq_step`) for `w ≥ 64`; `piPoint_iter`, `toVal_piErr`, `piBracketAt_spec` (`|q − π_N| ≤ 27·2^(3N+7) u`, width `≤ 2^(3N+16) u`); `three_mul_add_lt_two_pow`, `piWork_le_two_mul`, `piSteps_piWork_le`, `piAgmBracket_spec` (width `≤ 8 · 2^(−w)`); **`piMachinBracket_spec`** (from `seriesBracket_spec_of`, `arctan_inv_bounds`, `atanTerm_le_half_pow`, `pi_eq_machin`: `0 ≤ lo < π ≤ hi`, width `≤ 8 · 2^(−w)`), hence `piBracket_spec_width` and `piBracket_spec` (width `≤ piEps w`), `piEps_succ_le`/`piEps_antitone` (`piEps` decreasing from `w = 4`); `piApprox_spec` (bracket of `π`, strict below, width `≤ piEps w = 2^19 w³ 2^(−w)`), `tendsto_piEps`, and the Ziv certificate `piApprox_isSome_exists` from `irrational_pi`.

<a id="core-217"></a>
### `AzBigExpFloat/Equiv/Interval`

Soundness of `Encl`: `IsEncl`/`IsEncl0`/`IsEnclPos` (ends with real values `l ≤ x ≤ h`, with `0 ≤ l`/`0 < l`) preserved by every operation (from `DirectedRounding`; `FloorOf.pos`, generic `addFloor_le`, `addCeiling_ge`, `subCeiling_ge`), `enclosesPos_pi`, `encloses0_exp`, and `IsEncl.bounds` (real bounds from kernel-computed `valData`).

<a id="core-218"></a>
### `AzBigExpFloat/SqrtPiBracket`

`sqrtBracket B w` (square roots of the ends, outward) and `rsqrtBracket B w` (reciprocal square roots, swapped, outward — one `rsqrtPrecRound` per end, no division); `piBracket2` (the `π` bracket with lower end `≥ 2`), `sqrtPiBracket`/`sqrtPiApprox`, `oneDivSqrtPiBracket`/`oneDivSqrtPiApprox`, `oneDivSqrtTauBracket`/`oneDivSqrtTauApprox` (`rsqrtBracket` of the bracket shifted by one bit).

<a id="core-219"></a>
### `AzBigExpFloat/Equiv/SqrtPiBracket`

`irrational_sqrt_of_irrational` (a rational square root would make the radicand rational), `irrational_sqrt_pi`, `irrational_sqrt_two_mul_pi`; `rsqrtFloor_err`/`rsqrtCeiling_err` (directed `rsqrtPrecRound`); `sqrt_facts`, `sqrtBracket_spec` (width `≤ (hi − lo)/2 + 4 hi 2^(−w)`, lower end `≥ 1`), `rsqrtBracket_spec` (width `≤ (hi − lo)/4 + 4 · 2^(−w)`); `sqrtPiEps`, `oneDivSqrtPiEps`, `oneDivSqrtTauEps` with limits; the three `…Approx_spec` and `…Approx_isSome_exists`.

<a id="core-220"></a>
### `AzBigExpFloat/PiConstants`

**The constants `τ = 2π`, `π/2`, `π/3`, `π/4`, `π/6`, `π/8`, `1/π`, `2/π`, `√π`, `1/√π`, `2/√π`, `1/√τ`**: `tauPrecRound`/`tau`, `piDiv2PrecRound`/`piDiv2`, `piDiv4…`, `piDiv8…` are exact shifts of `piPrecRound` (rounding and comparison carry over); `piDiv3PrecRound`/`piDiv3` is a certified Ziv loop (no fuel) over `piDiv3Approx`; `piDiv6…` is its exact shift; `oneDivPiPrecRound`/`oneDivPi` is the Ziv loop over `oneDivPiApprox` and `twoDivPi…` its exact shift; `sqrtPiPrecRound`/`sqrtPi`, `oneDivSqrtPiPrecRound`/`oneDivSqrtPi`, `oneDivSqrtTauPrecRound`/`oneDivSqrtTau` are Ziv loops over the brackets of `AzBigExpFloat/SqrtPiBracket`, and `twoDivSqrtPi…` the exact shift of `1/√π`. `(nan, .eq)` at precision `0` like every `…PrecRound`. Tests: `AzBigExpFloat/Tests/PiConstants`.

<a id="core-221"></a>
### `AzBigExpFloat/Equiv/PiConstants`

`shift_liftVal₀` (a correctly rounded constant shifted by `2^k` is the correctly rounded `v · 2^k`, from `roundVal_mul_two_zpow`), `tauPrecRound_eq_liftVal₀` (`2π`), `piDiv2PrecRound_eq_liftVal₀`, `piDiv3PrecRound_eq_liftVal₀`, `piDiv4PrecRound_eq_liftVal₀`, `piDiv6PrecRound_eq_liftVal₀`, `piDiv8PrecRound_eq_liftVal₀`, `oneDivPiPrecRound_eq_liftVal₀` (`π⁻¹`), `twoDivPiPrecRound_eq_liftVal₀` (`2/π`), `sqrtPiPrecRound_eq_liftVal₀`, `oneDivSqrtPiPrecRound_eq_liftVal₀`, `twoDivSqrtPiPrecRound_eq_liftVal₀`, `oneDivSqrtTauPrecRound_eq_liftVal₀`.

<a id="core-222"></a>
### `AzBigExpFloat/Lemniscate`

**The lemniscate constant** `ϖ = 2∫₀¹ dt/√(1 − t⁴) = π·G = π/AGM(1, √2)`: `lemniscateConstantPrecRound p mode`, `lemniscateConstant p`. The bracket is the outward-rounded product of the brackets of `π` (`piBracket`) and of Gauss's constant (`gaussBracket`) at the working precision (`lemniscateBracket`); Ziv's loop with fuel `agmFuel p` (`ϖ` is transcendental by Schneider's theorem on elliptic periods, not in Mathlib — spec "correctly rounded or `NaN`"). Tests: `AzBigExpFloat/Tests/Lemniscate`. **Since 2026-11-19 free of fuel** (`irrational_lemniscate`): `lemniscateConstantPrecRound_eq_liftVal₀`.

<a id="core-223"></a>
### `AzBigExpFloat/Ln2Bracket`

**The bracket of `ln 2`** as a pair of floats: `ln 2 = 18 atanh(1/26) − 2 atanh(1/4801) + 8 atanh(1/8749)`, the three series by binary splitting (`AzNat.atanhNumDen`) with term counts `ln2N₁/₂/₃ w` (`(2N+1)⌊lg q⌋ ≥ w + 6`); each exact series fraction becomes a float pair by `seriesBracket` (numerator and denominator rounded to `k = w + 8` bits, down/up for the lower end and up/down for the upper, then one directed division each — `O(M(w))` whatever the fraction's size; no GCD, no large products), the tail bounds `(4/3) t_N` are replaced by the power of two `2^(−w−5)`, and the Machin combination is evaluated on floats with directed rounding at `k` bits: `ln2Bracket w = (lo, hi)`; `ln2Approx w` (the ends as `Roundable`s); `log2EBracket w = (⌊1/hi⌋_w, ⌈1/lo⌉_w)`, `log2EApprox w`.

<a id="core-224"></a>
### `AzBigExpFloat/Ln2`

**The constant `ln 2`**: `ln2PrecRound p mode`, `ln2 p` — the certified Ziv loop `zivLoopCertified` (in `AzBigExpFloat/Ziv`: doubles the working precision until `roundingPossible` answers, termination by a certificate `∃ f, …` instead of fuel, measure `Nat.find h − f`) over `ln2Approx`, started at `p + 64`; the certificate is `ln2Approx_isSome_exists` (irrationality of `ln 2`). Also `log2EPrecRound`/`log2E`: `log₂ e = 1/ln 2` from the reciprocal bracket `log2EBracket w` (two directed divisions, no new series), certified by `irrational_log_two.inv`. Tests: `AzBigExpFloat/Tests/Ln2`.

<a id="core-225"></a>
### `AzBigExpFloat/Equiv/Ln2Bracket`

The exact ends `ln2Lo w ≤ ln 2 ≤ ln2Hi w` (`log_two_mem_Icc`) of width `≤ 2^(−w)` (`ln2Hi_sub_ln2Lo`); `sum_atanhTerm_le` (a partial sum of `atanh(1/q)` is `≤ 1/(q−1)`, from `log x ≤ x − 1`), `seriesBracket_spec_of` (any exact fraction `n/d = S ≥ 0`) and its instance `seriesBracket_spec` (`S (1 − 6·2^(−k)) ≤ lv ≤ S ≤ hv ≤ S (1 + 8·2^(−k))` for `k ≥ 4`, from `setPrecFloor/Ceiling_err` and `divFloor/Ceiling_err`; `(1 − 4x)(1 + 2x) ≤ 1 − 2x` and `(1 + 5x)(1 − 2x) ≥ 1 + 2x` for `x ≤ 1/10`), `toVal_tail`, `ln2Bracket_spec` (floats `lv ≤ ln 2 ≤ hv`, `hv − lv ≤ 8·2^(−w)` — in fact `≤ 2·2^(−w)` —, `lv ≥ 1/5` for `w ≥ 2`; every rounding of the combination within `4·2^(−k)` since all magnitudes are `≤ 2`), `exists_rat_of_toVal` (float values are rational), `ln2Approx_spec` (`Rounds`, strict by `irrational_log_two`), the certificate `ln2Approx_isSome_exists` (`exists_isSome_of_irrational`, `C = 8`); the reciprocal `log2EBracket_spec` (width `≤ 80·2^(−w)` for `w ≥ 2`), `log2EApprox_spec`, `log2EApprox_isSome_exists` (threshold form, `W₀ = 2`).

<a id="core-226"></a>
### `AzBigExpFloat/Equiv/Ln2`

`ln2PrecRound_eq_liftVal₀ : ln2PrecRound p mode = liftVal₀ (ln 2) p mode` for `p ≠ 0`; `AzBigExpFloat/Equiv/Ziv` gains `zivLoopCertified_eq` (the certified loop is the correctly rounded value), `not_mem_floatSet_of_irrational` and the generic certificate `exists_isSome_of_irrational` (irrational value + brackets of width `≤ C (1/2)^w` ⇒ rounding possible at some `w₀·2^f`). `Equiv/Ln2` adds `log2EPrecRound_eq_liftVal₀` (and the `Real.logb 2 (exp 1)` form).

<a id="core-227"></a>
### `AzBigExpFloat/Ln10Bracket`

**Brackets of `ln 10`, `log₁₀ e`, `log₂ 10`, `log₁₀ 2`**: `ln10Bracket w` = `lnFloorBracket` at the float `tenF = 10` (one AGM run; the floor is exact), the lower end raised to `2 < ln 10` by `maxOf` so that the proven width bound never pushes it below `0`; `log10EBracket = divBracketByPosBracket (one, one) ln10Bracket`, `log2TenBracket = ln10Bracket / ln2Bracket`, `log10TwoBracket = ln2Bracket / ln10Bracket`; each with its `…Approx` pair of `Roundable`s.

<a id="core-228"></a>
### `AzBigExpFloat/Equiv/Ln10Bracket`

`two_lt_log_ten` (from `exp_one_lt_d9`), `irrational_log_ten`, `irrational_log_ten_div_log_two` (`irrational_log_div_log_of_rat` with base `2`: `maxRootBase 2 = 2`, `10 ≠ 2^r`), `irrational_log_two_div_log_ten`; `ln10Bracket_spec` (width `ln10Eps w = lnRatEps …`), the quotient specs through `divBracketByPosBracket_spec` + `divEps_mono` (`K ≤ 1/2` or `5`), `…Approx_spec` and `…Approx_isSome_exists` for the four constants.

<a id="core-229"></a>
### `AzBigExpFloat/ExpConstants`

**The constants `e`, `ln 10`, `log₁₀ e`, `log₂ 10`, `log₁₀ 2`**: `ePrecRound p mode` (= `expPrecRound one`), `e p`; `ln10PrecRound`/`ln10`, `log10EPrecRound`/`log10E`, `log2TenPrecRound`/`log2Ten`, `log10TwoPrecRound`/`log10Two` — certified Ziv loops (no fuel) over the brackets of `AzBigExpFloat/Ln10Bracket`, started at `p + 64`; `(nan, .eq)` at precision `0` like every `…PrecRound`. Tests: `AzBigExpFloat/Tests/ExpConstants`.

<a id="core-230"></a>
### `AzBigExpFloat/Equiv/ConstantKernel`

Kernel certification of correctly rounded constants: `const_eq_zivLoop` (a `…PrecRound` constant equals Ziv's loop with fuel, which `decide +kernel` evaluates, once the loop does not give up), `le_of_floor_data`/`ge_of_ceiling_data` (real bounds from `valData` of the values rounded down/up), bracket hypotheses `eApprox_ok`, `ln10Approx_ok`, `log10EApprox_ok`.

<a id="core-231"></a>
### `AzBigExpFloat/LnBracket`

- **The bracket of `ln x`** (MCA §4.8.2, `Chapter4/AGMLog.lean`, `AGMLogBound.lean`): with `h = lnH w = ⌊w/4⌋ + 2`, the argument `x = m·2^e` is scaled to `y = x·2^ℓ ∈ [2^(2h+1), 2^(2h+2))`, `k = 4/y` by directed division, the rounded-down point AGM of `AzBigExpFloat/Agm` (`agmIterLoN`) run for `lnSteps w = 2⌈lg 2h⌉ + 3` steps from `(1, ⌊k⌋_w)`, the upper end raised by the exact a priori relative slack `lnAgmDelta w S = (8S + 2) 2^(−w)`, `π/(2·AGM)` from a bracket of `π` with outward division, the AGM–logarithm error `2^(size(2h+2) − 4h)` added on both sides, and `ℓ·ln 2` as `|ℓ|` times the ends of the float `ln2Bracket`, rounded outward, the signs restored by negation; this is the **AGM path** `lnAgmBracket pb lb x e w = (lo, hi)`, with the brackets `pb` of `π` and `lb` of `ln 2` as parameters. The **series path** `lnSeriesBracket lb x e w` (DLMF 4.45.1–4.45.2 + 4.6.4): `x = m₀ 2^ℓ`, `m₀ ∈ [1, 2)`, `ℓ = e − 1`; `k = lnSeriesK w = ⌊lg w⌋ − 1` rounded-down square roots clamped at `1` (`lnSqrtIter`; `lnSeriesBracketK k` takes `k` as a parameter), `t = ⌊⌊y − 1⌋/⌈y + 1⌉⌋ ≤ 2^(−k−1)`, at most `J = lnSeriesTerms (kr + c₀) w` terms of `Σ t^(2j+1)/(2j+1)` all rounded down (`lnSeriesLoop`: one product, one small division, one addition per term, stopping early once the power is below `2^(−w−3)`), where `c₀ = lnSeriesLead (m₀ − 1)` counts the leading zero bits of `m₀ − 1` from its exponent and only `kr = k − min k c₀` of the `k` roots are taken, `A = 2^(k+1) s ≤ ln m₀ ≤ A + E` with the exact float `E = (20J + 18) 2^(k−w)`, then `± ℓ ln 2` as in the AGM path. `lnBracketCore pb lb x e w` dispatches on `w ≤ lnSeriesThreshold` (= 2048, tuned 2026-11-08) and `lnBracket x e w` is the same with the constants computed at `w` (`lnBracket_eq_core`; `piBracket w` only on the AGM path); the structure `LnConsts` (`W`, `pi`, `ln2`, with the proof fields `lnSeriesThreshold < W → pi = piBracket W`, `ln2 = ln2Bracket W`; `LnConsts.make W` computes `pi` only above the threshold) stores them for reuse, and `lnBracketWith c x e w` uses them when `w ≤ c.W` (falling back to `lnBracket` at the later Ziv levels); `lnApprox`, `lnApproxWith` (the ends as `Roundable`s); `LnConsts.ln2At c w` (the bracket of `ln 2` from `c` when `w ≤ c.W`, computed otherwise); `lnFloorBracketBy L` (the floor bracket over any `ln` bracket function `L`; `lnFloorBracket = lnFloorBracketBy lnBracket`, `lnFloorBracketWith c = lnFloorBracketBy (lnBracketWith c)`), `lnFloorApproxWith`, `lnRatApproxWith`, `lnP1ApproxWith`. Also `lnFloorBracket y w` (`ln` of a float `y = ⌊q⌋_w` below the argument, the upper end widened by `2^(2−w)`), `lnFloorApprox`, `lnRatApprox`, `lnP1Approx`.

<a id="core-232"></a>
### `AzBigExpFloat/Ln`

**The natural logarithm**: `lnPrecRound x p mode`, `ln x` — the certified Ziv loop (`zivLoopCertified`, no fuel) on `lnApprox`, total because `ln x` is irrational for every float `x ≠ 1` and the bracket shrinks; IEEE/MPFR special values (`ln NaN = NaN`, `ln ∞ = ∞`, `ln 0 = −∞`, negatives `NaN`, `ln 1 = 0` exactly). **Precomputed constants**: `LnConsts.forPrecision p` (= `LnConsts.make (p + 64)`, the brackets of `π` and `ln 2` at the first Ziv level), `lnPrecRoundWith c x p mode`, `lnWith c x` — the same results, about half the cost when many logarithms share one `c`; the same constants serve `lnRatWith`, `lnP1With`, `log2With`, `log2RatWith`, `log2P1With` (their modules). Tests: `AzBigExpFloat/Tests/Ln`.

<a id="core-233"></a>
### `AzBigExpFloat/Equiv/LnBracket`

- The fitness predicates `PiBracketFor w pb` (`0 ≤ pl < π ≤ ph`, width `≤ piEps w`) and `Ln2BracketFor w lb` (`1/5 ≤ ll ≤ ln 2 ≤ lh`, width `≤ 8·2^(−w)`), satisfied by `piBracket w`/`ln2Bracket w` and inherited from any finer `W ≥ w` (`PiBracketFor.of_le` via `piEps_antitone`, `Ln2BracketFor.of_le`); the relative lower-bound invariant `RelLower a b n δ s` of the rounded-down AGM (`A_n(1 − δ) ≤ a ≤ A_n`, `B_n(1 − δ) ≤ b ≤ B_n`; `relLower_agmStepLo`: one step adds `8·2^(−w)` to `δ`, by homogeneity; `relLower_agmIterLoN`, `lnAgm_spec`, `ln_agm_widen`), the step count (`agm_log_gap`: gap `≤ 8·2^(−5h)` after `lnSteps`, from `agm_log_iterations` and two quadratic steps), the scaling (`ln_scale`), the AGM–logarithm bounds (`agmLog_bounds`), the pure-real width budget `ln_final_bounds`, `lnAgmBracket_spec` (enclosure of `ln x` for any fit `pb`, `lb`, width `≤ lnEps e w = 2^40 (w + |e| + 8)^5 2^(−w)` for `w ≥ 64`); the series path: `lnSeriesTerms_spec` (`(k+1)(2J+1) ≥ w+1`), `lnSeriesPartial` and `log_atanh_series_bounds` (DLMF 4.6.4 from `Real.hasSum_log_sub_log_of_abs_lt_one`: `2 S_J ≤ ln((1+t)/(1−t)) ≤ 2 S_J + (8/3) t^(2J+1)` for `t ≤ 1/2`), `lnSqrtIter_spec` (`1 ≤ y`, `L/2^i − 6u ≤ ln y ≤ L/2^i` through `k` rounded-down roots, via `−ln(1 − 2u) ≤ 3u`), `lnSeriesLoop_spec` (`S_j(1 − (10 + 20j)u) ≤ s ≤ S_j`, `t^(2j+1)(1 − (8 + 20j)u) ≤ p ≤ t^(2j+1)` at the stopping index `jf ≤ J`, with `jf = J` or `p < τ`), `lnSeriesLead_spec` (`m₀ − 1 ≤ 2^(−c₀−1)` unless `c₀ = 0`), `lnSeries_final_bounds` (all slacks `O(W²)u`), `lnSeriesBracketK_spec` (any `k` with `2^k ≤ w`) and `lnSeriesBracket_spec` (same conclusion as the AGM path, so `lnEps` is shared); `lnBracketCore_spec` (dispatch; `pb` only needed above the threshold), `lnBracket_eq_core`, and the instances `lnBracket_spec` and `lnBracketWith_spec`, `tendsto_lnEps`, `exists_rat_of_toVal`, `lnApprox_spec`/`lnApproxWith_spec` (strict, via `irrational_log_rat`) and the Ziv certificates `lnApprox_isSome_exists`/`lnApproxWith_isSome_exists`.
- Also the brackets from a float below the argument: `eq_finite_true_of_toVal_pos`, `lnEps_mono`, `lnRatEps`/`tendsto_lnRatEps`, `LnBracketFn L` (the conclusion of `lnBracket_spec` for a bracket function `L`, held by `lnBracket` and `lnBracketWith c`), the generic `lnFloorBracketBy_spec` with its instances `lnFloorBracket_spec`/`lnFloorBracketWith_spec` (float ends, for `y ≤ q ≤ y (1 + 2·2^(−w))`; the exponent of `y` is bounded by `⌊2 |ln q|⌋ + 2` via `(e − 1) ln 2 ≤ ln ⌊q⌋_w ≤ ln q < (e + 1) ln 2`; `ln (q/y) ≤ q/y − 1 ≤ 4·2^(−w)`), `lnFloorApprox_spec` (strict, `Rounds`), its instances `lnRatApprox_spec` (`y = ⌊q⌋_w`) and `lnP1Approx_spec` (`y = ⌊1 + x⌋_w`, `irrational_log_one_add_of_toVal`) with the certificates `lnRatApprox_isSome_exists`, `lnP1Approx_isSome_exists`; `lnEps_succ_le`/`lnEps_antitone` (`lnEps e` decreasing in `w`); `rounds_pair_of_bracket` (ends as `Roundable`s + strictness from irrationality), the `With` versions `lnFloorApproxWith_spec`, `lnRatApproxWith_spec`/`_isSome_exists`, `lnP1ApproxWith_spec`/`_isSome_exists`, `LnConsts.ln2At_fit`; `toRat_pos_of_sign`, `toRat_neg_of_sign`, `toRat_eq_one_of_num_eq_den`, `toRat_ne_one_of_num_ne_den` on `AzRat`.

<a id="core-234"></a>
### `AzBigExpFloat/Equiv/Ln`

`Spec.log` (extended-real logarithm: `NaN` on negatives and `−∞`, `log 0 = −∞`, `log ∞ = ∞`) and `lnPrecRound_eq_liftVal : lnPrecRound x p mode = liftVal Spec.log x p mode` — `ln` is correctly rounded in every mode, without fuel; `lnPrecRoundWith_eq_liftVal`, `lnPrecRoundWith_eq_lnPrecRound`, `lnWith_eq_ln` for the versions with precomputed constants.

<a id="core-235"></a>
### `AzBigExpFloat/LnRat`

**The natural logarithm of a rational**: `lnRatPrecRound q p mode`, `lnRat q p` — the certified Ziv loop on `lnRatApprox` (in `AzBigExpFloat/LnBracket`: `lnFloorApprox` of the float `⌊q⌋_w` — `ln` by one AGM run of `lnBracket`, the upper end widened by `2^(2−w) ≥ ln (q/⌊q⌋_w)`), total because `ln q` is irrational for every rational `q ≠ 1`; `ln 0 = −∞`, negatives `NaN`, `ln 1 = 0` exactly. Tests: `AzBigExpFloat/Tests/LnRat`. `lnRatPrecRoundCore`, `lnRatPrecRoundWith c`/`lnRatWith c`.

<a id="core-236"></a>
### `AzBigExpFloat/LnP1`

**`ln (1 + x)`** (MCA's `log1p`): `lnP1PrecRound x p mode`, `lnP1 x` — the certified Ziv loop on `lnP1Approx` (`lnFloorApprox` of `⌊1 + x⌋_w`: one rounded addition, one AGM run of `lnBracket`, the upper end widened by `2^(2−w)`), started at `p + 64 + leadingZeroBits e` so that small `|x|` keeps its leading bits in `1 + x`; total since `ln (1 + x)` is irrational for every float `x ≠ 0`. `lnP1 0 = 0` exactly, `lnP1 (−1) = −∞`, `NaN` below `−1`, `lnP1 (+∞) = +∞`. Tests: `AzBigExpFloat/Tests/LnP1`. `lnP1PrecRoundCore`, `lnP1PrecRoundWith c`/`lnP1With c`. **Tiny arguments** (`e ≤ −(max p q + 72)`): `lnP1Tiny?` rounds directly from `x − 2x² ≤ ln (1 + x) < x` (negated `roundingPossible` test), cost independent of `e`; `lnP1Start e p` is the start precision of the `log_b (1 + x)` loops (`p + 64` for tiny arguments, which use the cheap bracket `lnP1BracketOf` of `AzBigExpFloat/LnBracket`).

<a id="core-237"></a>
### `AzBigExpFloat/Equiv/LnP1`

`lnP1PrecRound_eq_liftVal : lnP1PrecRound x p mode = liftVal (fun a => Spec.log (a + 1)) x p mode` for `p ≠ 0` — `ln (1 + x)` is correctly rounded in every mode, without fuel (the sign and exponent tests of the driver are justified by `finiteVal_false_gt_neg_one`, `finiteVal_false_le_neg_one`, `toVal_neg_one`). `lnP1PrecRoundCore_eq_liftVal`, `lnP1PrecRoundWith_eq_liftVal`, `lnP1PrecRoundWith_eq_lnP1PrecRound`, `lnP1With_eq_lnP1`.

<a id="core-238"></a>
### `AzBigExpFloat/Log2Bracket`

The brackets of `log₂ = ln / ln 2`: `log2Quotients b w` divides the ends of a bracket `b` of `ln x` by those of `ln2Bracket` with directed rounding, the sign of each end choosing the outer end of the `ln 2` bracket (`⌊a/d⌋` for `a ≥ 0`, `⌊a/c⌋` for `a < 0`, symmetrically above); `log2Approx x e w` applies it to `lnBracket`, `log2RatApprox q w` to `lnFloorBracket ⌊q⌋_w`. Also `log2P1Approx x w` (the quotient of `lnFloorBracket ⌊1 + x⌋_w`) and the exactness test `onePlusPow2Exponent? x w`. `log2QuotientsWith c b w` takes the bracket of `ln 2` as a parameter (`log2Quotients` computes it at `w`); `log2ApproxWith`, `log2RatApproxWith`, `log2P1ApproxWith` with an `LnConsts`.

<a id="core-239"></a>
### `AzBigExpFloat/Log2`

**The base-2 logarithm**: `log2PrecRound x p mode`, `log2 x`. A significand that is a power of two means `x = 2^(e−1)` and the result is the integer `e − 1`, exact (`setPrecRound (ofAzInt (e − 1))`); otherwise `log₂ x` is irrational and the certified Ziv loop runs on `log2Approx`. `log₂ 0 = −∞`, negatives `NaN`, `log₂ (+∞) = +∞`. Tests: `AzBigExpFloat/Tests/Log2`. `log2PrecRoundCore A hA` (the loop over any bracket function with its certificate), `log2PrecRound = log2PrecRoundCore log2Approx _`, `log2PrecRoundWith c`/`log2With c` with precomputed constants.

<a id="core-240"></a>
### `AzBigExpFloat/Equiv/Log2Bracket`

- `irrational_logb_two_of_odd` (`log₂ n` irrational for odd `n ≠ 1`: `log₂ n = p/q` gives `n^q = 2^p`, impossible by parity), `irrational_logb_two_finiteVal` (via `Nat.exists_eq_two_pow_mul_odd`), `finiteVal_true_of_isPowerOfTwo` (`= 2^(e−1)`), `logb_two_zpow`, the sign-split quotient bounds `log2Lower_spec`/`log2Upper_spec` (loss `≤ |a| (1/c − 1/d) + 2 (|a|/c) 2^(−w)` against `a/c`), `log2Quotients_spec` (any bracket `[a, b] ∋ L` of width `ε`: the quotient ends enclose `L / ln 2` within `5ε + 140 (|L| + ε) 2^(−w)`, using `1/c − 1/d ≤ 60·2^(−w)`), `log2Approx_spec` (width `≤ log2Eps e |ln x| w`), `tendsto_log2Eps`, the certificate `log2Approx_isSome_exists`; for rationals `irrational_logb_two_of_odd_div` (odd coprime `n, d` not both `1`: `n^q = 2^p d^q` is impossible by parity, `p = 0` forcing `n = d = 1`), `irrational_logb_two_div`, `irrational_logb_two_toRat`, `toRat_of_isPowerOfTwo` (`q = 2^(powerOfTwoExponent q)`), `toRat_ne_one_of_not_isPowerOfTwo`, `log2RatEps`/`tendsto_log2RatEps`, `log2RatApprox_spec`, `log2RatApprox_isSome_exists`.
- For `log₂ (1 + x)`: `irrational_logb_two_of_rat` (a positive rational that is no power of two), `isPowerOfTwo_of_finiteVal_eq_zpow`, `toVal_onePlus_floor/ceiling`, `onePlusPow2Exponent?_some` (`1 + x = 2^k`), `onePlusPow2Exponent?_none` (`1 + x` is no power of two: one is representable at every precision, `mem_floatSet_mul_zpow`, `val_round_of_mem`), `irrational_logb_two_one_add_of_none`, `log2P1Approx_spec`, `log2P1Approx_isSome_exists`.
- `log2QuotientsWith_spec` (any bracket of `ln 2` fit for `w`, `Ln2BracketFor`) with the instance `log2Quotients_spec`; `log2ApproxWith_spec`, `log2RatApproxWith_spec`, `log2P1ApproxWith_spec` and their Ziv certificates.

<a id="core-241"></a>
### `AzBigExpFloat/Equiv/Log2`

`Spec.log2` (extended-real `log₂`) and `log2PrecRound_eq_liftVal : log2PrecRound x p mode = liftVal Spec.log2 x p mode` — `log₂` is correctly rounded in every mode, without fuel; the exact branch by `setPrecRound_eq_roundVal` and `logb_two_zpow`, the other by `Real.log_div_log`. `log2PrecRoundCore_eq_liftVal` (for any `A` with the conclusion of `log2Approx_spec`), hence `log2PrecRound_eq_liftVal`, `log2PrecRoundWith_eq_liftVal`, `log2PrecRoundWith_eq_log2PrecRound`, `log2With_eq_log2`.

<a id="core-242"></a>
### `AzBigExpFloat/LogBase`, `AzBigExpFloat/LogBaseBracket`, `AzBigExpFloat/LogBaseExact`

- **`log_b x` for a float `x` and a 64-bit natural base `b ≥ 2`**: `logBasePrecRound x b p mode = ln x / ln b` correctly rounded.
- A power-of-two base `b = 2^k` (`AzNat.checkedLogBase2`) delegates to `logBasePow2PrecRound x k`; otherwise `logBaseExact? x b` finds the primitive root `c` of `b = c^s` (`maxRootBase`, perfect-power tests downward from `s = min 63 (size b − 1)` — larger exponents cannot work since `2^s ≤ c^s = b < 2^(size b)`) and returns `r/s` when `x` is the positive integer `c^r` (`AzNat.checkedLogBase`), rounded once (`ofAzRatRound`); every other positive float has an irrational `log_b x`, computed by the certified Ziv loop on `logBaseApprox` (the `ln x` bracket divided by the `ln b` bracket with directed rounding, `quotientBracket`; the divisor's lower end is clamped at `1/2`).
- `NaN` for `b < 2`; `log_b (+∞) = +∞`, `log_b 0 = −∞`.  `logBase x b` at the precision of `x`.
- Rational pieces for `LogBaseRat`: `logBaseExactRat? q b` (`r/s` when `q = c^r` for an integer `r`, possibly negative, via `AzRat.checkedLogBaseAbs` with base `c`) and `logBaseRatApprox` (`lnFloorBracket` of the floor-rounded `q` divided by the `ln b` bracket); for `LogBaseP1`: `logBaseP1Exact? x b` (`r/s` when `x` is a positive integer with `1 + x = c^r`, behind an `isInteger` test) and `logBaseP1Approx` (the `ln (1 + x)` bracket of `lnP1` divided by the `ln b` bracket).
- **Precomputed constants**: `LogBaseConsts` (`base`, an `LnConsts`, the bracket `lnB` of `ln base` at its precision with the proof field `lnB_eq`; `LogBaseConsts.make b W`, `LogBaseConsts.forPrecision b p`, `lnBAt`), `logBaseApproxWith`, and the driver refactored into `logBasePrecRoundCore b P2 A hA` (over a power-of-two driver `P2` and a bracket function `A` with its certificate) with `logBasePrecRound` and `logBasePrecRoundWith cb`/`logBaseWith cb` (base `cb.base`) as instances.

<a id="core-243"></a>
### `AzBigExpFloat/Equiv/LogBase`, `AzBigExpFloat/Equiv/LogBaseBracket`, `AzBigExpFloat/Equiv/LogBaseExact`

- `Spec.logBase b a = (Spec.log2 a).map (· * ↑((logb 2 b)⁻¹))`, `Spec.logBase_two_pow` (`= Spec.logBasePow2 k` for `b = 2^k`); **`logBasePrecRound_eq_liftVal`** (`= liftVal (Spec.logBase b.toNat) x p mode` for `2 ≤ b`).
- Bracket: `quotientBracket_spec` (a bracket of `L` divided by a bracket `(c, d)` of `M` with `0 < c` gives a bracket of `L / M`, strict for irrational `L / M`, of width `2ε + 8 (|L| + ε) (δ + 2^-w)`), `lnBaseBracket_spec` (`1/2 ≤ c ≤ ln b ≤ d` for `b ≥ 2`), `logBaseApprox_spec` (width `logBaseEps`), certificate `logBaseApprox_isSome_exists`.
- Exactness: `logBaseExact?_some` (the returned rational is `ln x / ln b`) and `irrational_of_logBaseExact?_none` (for `b` not a power of two): a rational `n/d` gives `x^d = b^n` (`pow_eq_zpow_of_log_div_log`); a non-integer `x = o · 2^j` with `o` odd is impossible by parity (`odd_pow_eq_two_pow`), and an integer `x = N` forces `N` to be a power of the primitive root (`exists_eq_pow_maxRoot_of_pow_eq_pow`, from `Nat.exists_eq_pow_of_pow_eq_pow` and `maxRootBase_not_pow`; the `maxRootBaseBounded` versions take any exponent bound `t` with `b < 2^(t+1)`; `not_exists_pow_eq_of_size_le` and `lt_two_pow_maxRootBase_bound` justify the bound `min 63 (size b − 1)`).
- Rational: `irrational_log_div_log_of_rat` (a positive rational `q` with `q^d = b^n` has coprime numerator and denominator one of which is `1`, the other a power of the primitive root), `logBaseExactRat?_some`, `irrational_of_logBaseExactRat?_none` (no power-of-two restriction on `b`), `logBaseRatApprox_spec` (width `logBaseRatEps`), `logBaseRatApprox_isSome_exists`.
- `log_b (1 + x)`: `logBaseP1Exact?_some`, `irrational_of_logBaseP1Exact?_none` (an integer `x > −1` is positive and reduces to `irrational_log_div_log_of_int` on `x + 1`; a non-integer has `1 + x = u / 2^t` with `u` odd, `one_add_finiteVal_eq_odd_div_two_pow`, so `1 + x = c^r` is impossible by parity or forces `c` to be a power of two), `irrational_log_div_log_one_add_of_pow2` (power-of-two bases, from `onePlusPow2Exponent? = none` and `log_div_log_two_pow`), `logBaseP1Approx_spec` (width `logBaseRatEps`), `logBaseP1Approx_isSome_exists`; `toAzRat?_of_nat` (a positive integer float converts to `N / 1`).
- `LnBaseBracketFor b w cd` (the conclusion of `lnBaseBracket_spec`; `lnBaseBracketFor_lnBaseBracket`, `LnBaseBracketFor.of_le` via `lnEps_antitone`, `LogBaseConsts.lnBAt_fit`), `logBaseApproxWith_spec`/`_isSome_exists`, `logBaseRatApproxWith_spec`/`_isSome_exists`, `logBaseP1ApproxWith_spec`/`_isSome_exists`; `logBasePrecRoundCore_eq_liftVal` (for any correctly rounded `P2` and any `A` with the conclusion of `logBaseApprox_spec`), hence `logBasePrecRound_eq_liftVal`, `logBasePrecRoundWith_eq_liftVal`, `logBasePrecRoundWith_eq_logBasePrecRound`, `logBaseWith_eq_logBase`.
- The exactness tests never materialise a huge integer: `logBaseExactSkip`, `logBaseP1ExactSkip` (exponent and significand only), `finiteVal_big_int`, `logBaseExactSkip_spec`, `logBaseP1ExactSkip_spec`; `logBaseExactCore?`, `logBaseP1ExactCore?` are the converting versions.

<a id="core-244"></a>
### `AzBigExpFloat/LogBaseRat`

**`log_b q` for a rational `q` and a 64-bit natural base `b ≥ 2`**, returning an `AzBigExpFloat`: `logBaseRatPrecRound q b p mode = ln q / ln b` correctly rounded.  A power-of-two base delegates to `logBasePow2RatPrecRound`; otherwise `logBaseExactRat? q b` detects `q = c^r` (`r ∈ ℤ`) for the primitive root `c` of `b = c^s` and rounds `r/s` once, and every other positive rational has an irrational `log_b q`, computed by the certified Ziv loop on `logBaseRatApprox`.  `NaN` for `q < 0` and `b < 2`; `log_b 0 = −∞`.  `logBaseRat q b p` to nearest. `logBaseRatPrecRoundCore`, `logBaseRatPrecRoundWith cb`/`logBaseRatWith cb`. `logBaseRatPrecRoundCore b P2 A hA`, `logBaseRatPrecRoundWith cb`/`logBaseRatWith cb`; `logBaseRatApproxWith` lives in `LogBaseBracket`.

<a id="core-245"></a>
### `AzBigExpFloat/Equiv/LogBaseRat`

**`logBaseRatPrecRound_eq`** (`= roundVal p mode (Spec.logBase b.toNat (toRat q))` for `2 ≤ b`), from `logBaseExactRat?_some` for the exact branch and `logBaseRatApprox_spec` with `irrational_of_logBaseExactRat?_none` for the Ziv branch. `logBaseRatPrecRoundCore_eq`, `logBaseRatPrecRoundWith_eq`, `logBaseRatPrecRoundWith_eq_logBaseRatPrecRound`, `logBaseRatWith_eq_logBaseRat`. `logBaseRatPrecRoundCore_eq`, `logBaseRatPrecRoundWith_eq`, `logBaseRatPrecRoundWith_eq_logBaseRatPrecRound`, `logBaseRatWith_eq_logBaseRat`.

<a id="core-246"></a>
### `AzBigExpFloat/LogBaseFloat`, `AzBigExpFloat/LogBaseFloatBracket`

**`log_b x` for floats `x` and `b`** (Malachite's `log_base_float_base`): `logBaseFloatPrecRound x b p mode = ln x / ln b` correctly rounded, with the special-case table (`NaN` for negatives, for `x ∈ {∞, 0}` with `b ∈ {∞, 0}`, and for `x = b = 1`; `0` for finite `x > 0` with `b ∈ {∞, 0}` or `x = 1`; `log_1 x = ±∞` by the side of `x`; `log_b ∞` and `log_b 0` are `±∞` by the side of `b`).  Exact branch `logBaseFloatExact?` on the odd parts and dyadic exponents (`oddPart`, `dyadicExp`, `twoAdic`): `log_b x` is rational iff `x` and `b` are integer powers of a common rational; for an odd integer base the primitive root (`maxRootBaseBounded`), otherwise the value can only be `i/j` and `x^e = b^a` is checked by perfect-power tests on the reduced fraction `a/e`.  Ziv branch `logBaseFloatApprox` (`logBaseFloatQuot` of the `ln x` bracket): the `ln x` bracket divided (`divBracketByPosBracket`, shifting the divisor to `[1/2, ∞)` by `normShift`) by `lnBaseFloatBracket`, the `ln b` bracket clamped by the exact-sign bounds `(b − 1)/b ≤ ln b` and `ln b ≤ b − 1`, so it is valid at every working precision; negated and swapped for `b < 1`.  `logBaseFloat x b` at the precision of `x`.

<a id="core-247"></a>
### `AzBigExpFloat/Equiv/LogBaseFloat`, `AzBigExpFloat/Equiv/LogBaseFloatBracket`

`Spec.logBaseFloat a b` (the extended-real table); **`logBaseFloatPrecRound_eq_liftVal₂`** (`= liftVal₂ Spec.logBaseFloat x b p mode`) through `logBaseFloatFinite_eq`.  Bracket: `lnBaseFloatBracket_spec` (width `lnEps`, end on the side of `ln b` at least `lnKappa b` = `(b − 1)/(4b)` or `(1 − b)/2`), `normShift_spec`, `divBracketByPosBracket_spec` (width `divEps (1/c) |L| ε δ w`), `logBaseFloatQuot_spec` (any bracket of `L` divided by the clamped `ln b` bracket), its instances `logBaseFloatApprox_spec` (width `logBaseFloatEps`) and `logBaseFloatP1Approx_spec` (width `logBaseFloatP1Eps`), certificates `logBaseFloatApprox_isSome_exists`/`logBaseFloatP1Approx_isSome_exists`.  Exactness (in `Equiv/LogBaseExact`): `oddPart_spec`, `finiteVal_eq_oddPart`, `odd_mul_two_zpow_inj`, `pow_eq_zpow_sep` (`x^d = b^n` separates into `o^d = s^n` and `i d = j n`), `logBaseFloatExact?_some`, `irrational_of_logBaseFloatExact?_none` (a rational `n/d` is the reduced form of `i/j`, so the perfect-power check would have passed, or the base is an odd integer and `exists_eq_pow_maxRootBounded_of_pow_eq_pow` applies).

<a id="core-248"></a>
### `AzBigExpFloat/LogBaseFloatP1`

**`log_b (1 + x)` for floats `x` and `b`**: `logBaseFloatP1PrecRound x b p mode = ln (1 + x) / ln b` correctly rounded, working precision from `p + 64 + leadingZeroBits e` as `lnP1`.  The odd part and dyadic exponent of `1 + x` come directly from those of `x` (`onePlusDyadic`: `o · 2^i + 1` for `i ≥ 0`, `(2^t ± o) / 2^t` otherwise), then `logBaseFloatExact?` decides exactness and the Ziv loop runs on `logBaseFloatP1Approx` (the `lnP1` bracket divided by the clamped `ln b` bracket, `logBaseFloatQuot`).  Special values are those of `log_b` at `1 + x` (`x ∈ {∞, 0, −1}` delegate to `logBaseFloatPrecRound` at `∞`, `1`, `0`; `NaN` below `−1`; `log_1 (1 + x) = ±∞` by the sign of `x`).  `logBaseFloatP1 x b` at the precision of `x`.  The exactness test is `logBaseFloatP1Exact?` (`AzBigExpFloat/LogBaseExact`): the cheap `onePlusSkip` (parity, lifting the exponent, `c^a mod 2^64` by `upow64`) first, so `1 + x` is never built in full for a huge or tiny `x`; proven equal to the test on `onePlusDyadic` (`logBaseFloatP1Exact?_eq`, `logBaseRatBaseP1Exact?_eq`, `onePlusSkip_spec`).  For an odd integer base the common-power test is `mulDepExps` (Euclid on the exponents of a multiplicative relation, no root extraction; `mulDepExps_some`, `mulDepExps_isSome`, `dep_step`).

<a id="core-249"></a>
### `AzBigExpFloat/Equiv/LogBaseFloatP1`

**`logBaseFloatP1PrecRound_eq_liftVal₂`** (`= liftVal₂ (fun a bv => Spec.logBaseFloat (a + 1) bv) x b p mode`) through `logBaseFloatP1Pos_eq` and `logBaseFloatP1Finite_eq`; `onePlusDyadic_spec`, `logBaseFloatP1_exact_value` and `irrational_logBaseFloatP1_of_none` are in `Equiv/LogBaseExact`, the bracket `logBaseFloatP1Approx_spec` (width `logBaseFloatP1Eps`) in `Equiv/LogBaseFloatBracket`.

<a id="core-250"></a>
### `AzBigExpFloat/LogBaseP1`

**`log_b (1 + x)` for a float `x` and a 64-bit natural base `b ≥ 2`** (the natural-base `log2P1`): `logBaseP1PrecRound x b p mode = ln (1 + x) / ln b` correctly rounded, working precision from `p + 64 + leadingZeroBits e` as `lnP1`.  Exact cases rounded once: `1 + x = 2^j` for `b = 2^k` (`onePlusPow2Exponent?`, value `j/k`) and `1 + x = c^r` for a positive integer `x` and the primitive root `c` of `b = c^s` (`logBaseP1Exact?`, value `r/s`); otherwise the certified Ziv loop on `logBaseP1Approx`.  Specials as `lnP1`: `0 ↦ 0`, `−1 ↦ −∞`, `NaN` below `−1`, `NaN` for `b < 2`.  `logBaseP1 x b` at the precision of `x`. `logBaseP1Finite b A hA`/`logBaseP1PrecRoundCore b A hA`, `logBaseP1PrecRoundWith cb`/`logBaseP1With cb`. `logBaseP1Finite b A hA`/`logBaseP1PrecRoundCore b A hA`, `logBaseP1PrecRoundWith cb`/`logBaseP1With cb`. Huge integer arguments: the exactness test goes through `AzNat.checkedLogBase`, which rejects `m 2^t + 1` for large `t` by the 2-adic guard `AzNat.notPowGuard` (`v₂(n − 1) + 3 > 2 size b + size (size n)`; `notPowGuard_spec`, `checkedLogBaseCore` in `AzNat/LogBase`) without computing a power.

<a id="core-251"></a>
### `AzBigExpFloat/Equiv/LogBaseP1`

**`logBaseP1PrecRound_eq_liftVal`** (`= liftVal (fun a => Spec.logBase b.toNat (a + 1)) x p mode` for `2 ≤ b`), through `logBaseP1Finite_eq` for the finite case (`x > −1`). `LogBaseP1ApproxFn`, `logBaseP1PrecRoundCore_eq_liftVal`, `logBaseP1PrecRoundWith_eq_liftVal`, `logBaseP1PrecRoundWith_eq_logBaseP1PrecRound`, `logBaseP1With_eq_logBaseP1`. `LogBaseP1ApproxFn`, `logBaseP1PrecRoundCore_eq_liftVal`, `logBaseP1PrecRoundWith_eq_liftVal`, `logBaseP1PrecRoundWith_eq_logBaseP1PrecRound`, `logBaseP1With_eq_logBaseP1`.

<a id="core-252"></a>
### `AzBigExpFloat/LogBaseRatBase`

**`log_b x` for a float `x` and a rational base `b`** (Malachite's `log_base_rational_base`): `logBaseRatBasePrecRound x b p mode = ln x / ln b` correctly rounded.  With `b = (n/d) · 2^j` (odd coprime `n`, `d`), `log_b x` is rational only in the float cases `d = 1` (base `n · 2^j`) and `n = 1` (base `d · 2^(−j)`, negated) (`logBaseRatBaseExact?`); otherwise the certified Ziv loop on `logBaseRatBaseApprox` (the `ln x` bracket divided by `lnRatBaseBracket`, the rational `ln b` bracket clamped by `⌊⌊b − 1⌋ / ⌈b⌉⌋ ≤ (b − 1)/b ≤ ln b` and `ln b ≤ b − 1 ≤ −⌊1 − b⌋`).  `b = 0` and `b = 1` delegate to `logBaseFloatPrecRound` with the bases `zero` and `one`; `NaN` for `b < 0`; `log_b ∞ = ±∞` and `log_b 0 = ∓∞` by `b.den < b.num`.  `logBaseRatBase x b` at the precision of `x`.

<a id="core-253"></a>
### `AzBigExpFloat/Equiv/LogBaseRatBase`

**`logBaseRatBasePrecRound_eq`** (`= roundVal p mode (x.toVal.bind fun a => Spec.logBaseFloat a (toRat b))`) through `logBaseRatBasePos_eq`/`logBaseRatBaseFinite_eq`.  In `Equiv/LogBaseExact`: `logBaseRatBaseExact?_some`, `irrational_of_logBaseRatBaseExact?_none` (for `n, d > 1`, `x^e = b^a` separates into `o^e d^a = n^a` or `o^e n^(−a) = d^(−a)`, impossible for coprime `n, d > 1` unless `a = 0`, which forces `x = 1`); in `Equiv/LogBaseFloatBracket`: `logBaseQuotCore_spec`/`logBaseQuotWith_spec` (the generic sign-dispatched quotient, shared with the float base), `lnRatKappa` (`(b − 1)/(6b)` or `(1 − b)/2`), `lnRatBaseBracket_spec`, `logBaseRatBaseApprox_spec` (width `logBaseRatBaseEps`).

<a id="core-254"></a>
### `AzBigExpFloat/LogBaseRatBaseP1`

**`log_b (1 + x)` for a float `x` and a rational base `b`**: `logBaseRatBaseP1PrecRound x b p mode = ln (1 + x) / ln b` correctly rounded, working precision from `p + 64 + leadingZeroBits e` as `lnP1`; `onePlusDyadic` feeds `logBaseRatBaseExact?`, and the Ziv loop runs on `logBaseRatBaseP1Approx` (the `lnP1` bracket divided by `lnRatBaseBracket`).  `b = 0` and `b = 1` delegate to `logBaseFloatP1PrecRound`; `NaN` for `b < 0` and below `−1`; `x ∈ {∞, −1}` give `±∞` by `b.den < b.num`, `x = 0` gives `0`.  `logBaseRatBaseP1 x b` at the precision of `x`.

<a id="core-255"></a>
### `AzBigExpFloat/Equiv/LogBaseRatBaseP1`

**`logBaseRatBaseP1PrecRound_eq`** (`= roundVal p mode (x.toVal.bind fun a => Spec.logBaseFloat (a + 1) (toRat b))`) through `logBaseRatBaseP1Dispatch_eq`/`logBaseRatBaseP1Pos_eq`/`logBaseRatBaseP1Finite_eq`; `logBaseRatBaseP1_exact_value` and `irrational_logBaseRatBaseP1_of_none` in `Equiv/LogBaseExact`, `logBaseRatBaseP1Approx_spec` (width `logBaseRatBaseP1Eps`) in `Equiv/LogBaseFloatBracket`.

<a id="core-256"></a>
### `AzBigExpFloat/LogBaseRatFloat`

**`log_b q` for a rational `q` and a float base `b`** (Malachite's `log_base_rational_float_base`), returning an `AzBigExpFloat`: `logBaseRatFloatPrecRound q b p mode = ln q / ln b` correctly rounded.  With `q = (n/d) · 2^i` (`ratDyadicExp`, odd parts of numerator and denominator), `log_b q` is rational only in the float cases `d = 1` (on `n · 2^i`) and `n = 1` (on `d · 2^(−i)`, negated) (`logBaseRatFloatExact?`); otherwise the certified Ziv loop on `logBaseRatFloatApprox` (the rational `ln` bracket divided by the clamped `ln b` bracket).  `q = 0` and `q = 1` delegate to `logBaseFloatPrecRound`; `NaN` for `q < 0` and bad bases; `log_1 q = ±∞` by the side of `q` (`q.den < q.num`).  `logBaseRatFloat q b p` to nearest.

<a id="core-257"></a>
### `AzBigExpFloat/Equiv/LogBaseRatFloat`

**`logBaseRatFloatPrecRound_eq`** (`= roundVal p mode (b.toVal.bind fun bv => Spec.logBaseFloat (toRat q) bv)`) through `logBaseRatFloatPos_eq`/`logBaseRatFloatFinite_eq`, `one_lt_toRat_iff`.  In `Equiv/LogBaseExact`: `toRat_eq_oddParts`, `logBaseRatFloatExact?_some`, `irrational_of_logBaseRatFloatExact?_none` (for `n, d > 1` a rational `n'/d'` gives `q^d' = b^n'`, whose odd parts force `d^d' ∣ n^d'` or the reverse, impossible for coprime `n, d > 1`), `toRat_eq_one_iff`, `sign_eq_true_of_toRat_pos`; in `Equiv/LogBaseFloatBracket`: `logBaseRatFloatApprox_spec` (width `logBaseFloatP1Eps`).

<a id="core-258"></a>
### `AzBigExpFloat/LogBaseRatRat`

**`log_b q` for rationals `q` and `b`**, returning an `AzBigExpFloat`: `logBaseRatRatPrecRound q b p mode = ln q / ln b` correctly rounded.  With `q = (n₁/d₁) · 2^i` and `b = (n₂/d₂) · 2^j` (odd coprime pairs), `logBaseRatRatExact?` reduces to the float cases when one odd part is `1`, and otherwise to `logOddPairExact?`: `log_{n₂} n₁ = log_{d₂} d₁` (`logOddExact?`, the odd-integer-base case of `logBaseFloatExact?`) or crosswise `log_{d₂} n₁ = log_{n₂} d₁` with the value negated, together with the 2-adic condition `dyadicOK i j v` (`i = 0` for `j = 0`, `v = i/j` otherwise).  The Ziv loop runs on `logBaseRatRatApprox` (the rational `ln` bracket divided by `lnRatBaseBracket`).  `b = 0` and `b = 1` delegate to `logBaseRatFloatPrecRound`; `NaN` for `q < 0` or `b < 0`; `log_b 0 = ∓∞` by `b.den < b.num`; `log_b 1 = 0`.  `logBaseRatRat q b p` to nearest.

<a id="core-259"></a>
### `AzBigExpFloat/Equiv/LogBaseRatRat`

**`logBaseRatRatPrecRound_eq`** (`= roundVal p mode (Spec.logBaseFloat (toRat q) (toRat b))`) through `logBaseRatRatPos_eq`/`logBaseRatRatFinite_eq`.  In `Equiv/LogBaseExact`: `pow_eq_zpow_sep_rat` (`q^e = b^a` separates into `n₁^e = n₂^a ∧ d₁^e = d₂^a`, crosswise for `a < 0`, and `i e = j a`, by `Nat.Coprime.dvd_of_dvd_mul_left/right` and `Nat.dvd_antisymm`), `log_div_log_of_pair`, `dyadicOK_eq_true_iff`, `logOddExact?_eq_some_of_rat` (a rational `log_{n₂} n₁` is found), `logBaseRatRatExact?_some`, `irrational_of_logBaseRatRatExact?_none`, `coprime_oddParts`; in `Equiv/LogBaseFloatBracket`: `logBaseRatRatApprox_spec` (width `logBaseRatBaseP1Eps`).

<a id="core-260"></a>
### `AzBigExpFloat/ExpBracket`

**Brackets of `exp` at dyadic rationals by bit-burst binary splitting** (MCA §4.9): `expChunkBracket p s e w` encloses `exp (p/2^s)` for `p/2^s ≤ 2^(−e)` — `expTermCount e w` series terms (`n e + ⌊n/2⌋ ⌊lg ⌊n/2⌋⌋ ≥ w + 2`, from `n! ≥ (n/2)^(n/2)`, tail `≤ 2^(−w−1)`), the sum as an exact fraction by `AzNat.expNumDen`, `natQuotBracket` (= `seriesBracket`) at `w + 8` bits, an exact shift and the tail added outward; `expChunks M K` splits `M/2^(2^K)` into chunks of `2^i` bits at scale `2^(−2^(i+1))` (coarse to fine), `expChunksBracket` multiplies the chunk brackets with directed rounding, `expDyadicBracket M K w`.

<a id="core-261"></a>
### `AzBigExpFloat/Equiv/ExpBracket`

`expTermCount_spec`, `exp_tail_le` (`Real.exp_bound` with `n! ≥ (n/2)^(n/2)`: `half_pow_half_le_factorial`, `two_pow_le_pow_mul_factorial`), `natQuotBracket_spec`, `expChunkBracket_spec` (width `≤ 2·2^(−w)`, lower end `≥ 1/2`), `expChunks_spec` (the chunk values sum to `M/2^(2^K)`, each `≤ 2^(−e)`), `expChunksBracket_spec` (relative errors `(1 ± 8·2^(−w))^length`), `pow_width_le`, `expDyadicBracket_spec`.

<a id="core-262"></a>
### `AzBigExpFloat/ExpApprox`

- **The bracket of `exp x`** (MCA §4.3.1): `floorScaled x N = ⌊|x| 2^N⌋` and `truncToAzInt` by shifts of the significand; `expReduce x W` — `k = ⌊⌊x/ln 2⌋⌋` against the lower end of `ln2Bracket W`, the bracket of `r = x − k ln 2` from `|k|` times the ends of `ln 2` (sign of `k` by subtraction or addition), at `W = expWork e w = w + 16 + max(e, 0)`; `expK w = size (w + 8)`; `expSmallBracket rl rh w` for `0 ≤ rl ≤ rh ≤ 3/4` — `expDyadicBracket` at the truncation `t = M/2^(2^K)` of `rl`, the upper end times `⌈1 + 2⌈rh − t⌉⌉` (`exp d ≤ 1 + 2d`); `expSignedBracket` (negative `r` through `exp (−r)` and a reciprocal, a bracket straddling `0` through `1 + r ≤ exp r ≤ 1 + 2r`); `expBracket x e w` (the exact shift by `k`), `expApprox` (the ends as `Roundable`s); `expBracketAt` (at the float's own exponent), `expRatBracket`/`expRatApprox` for a rational argument; `expM1Comp e = max(−e, 0)`, `expM1Bracket`/`expM1Approx` for `exp x − 1`; `expM1RatBracket`/`expM1RatApprox` for `exp q − 1`, `q` rational; `expOfBracket X w` (the exponential of a bracket of width `≤ 1`: `expBracketAt` at the lower end, the upper end widened by `⌈b · 2⌈hi − lo⌉⌉`; moved here from `Gelfond`).
- **Tiny exponents**: `expNearOne? pos E p mode` (the rounding of `exp v` for `v ≠ 0` of known sign with `\|v\| < 2^E`, `E ≤ −(p + 72)`: one `roundingPossible` test next to `±1`, nothing computed from `v`), `nearOneExp`, `ratTinyExp`, `ratNearOne?`; used by `exp`, `expRat`, `pow2*`, `powBase*`, `pow`, `ratPow`, `powRat`, `ratPowRat` (`expNearOne?_eq`, `expNearOne?_rpow_eq`, `expNearOne?_natBase_eq`, `abs_toRat_lt_ratTinyExp`, `toRat_sign_iff`, `finiteVal_sign_iff` in the Equiv).
- **Shared `ln 2`** (2026-11-16): `expReduceBy L`, `expBracketBy L`, `expBracketAtBy F`, `expOfBracketBy F`, `expM1BracketBy F` take the bracket of `ln 2` or a supplier of brackets by precision; the unsuffixed names are the instances at `ln2Bracket`; `ln2Reuse W₀ L` reuses a bracket computed at `W₀` bits.
- **Large-negative path of `exp v − 1`** (2026-11-16): `expM1NearNegOne? neg N p mode` rounds `exp v − 1 ∈ (−1, −1 + 2^(−N)]` by one `expNearOne?` test (negated mode, result negated), `floatAbsFloorN`, `ratAbsFloorN` supply `N ≤ |v|`; used by the six `− 1` functions (`expM1`, `pow2M1`, `powBaseM1` and their rational forms).

<a id="core-263"></a>
### `AzBigExpFloat/Equiv/ExpApprox`

`floorScaled_spec`, `truncToAzInt_spec`, `expK_spec`; `expReduce_spec` (`|k − x/ln 2| < 1.01` from the `ln 2` bracket at `W` bits, `|r| ≤ 0.71`, the bracket of `r` of width `≤ 2^(−w−10)` inside `[−3/4, 3/4]`, via `reduce_bounds`); `expSmallBracket_spec` (relative errors `9(K+1)u` below and `18(K+1)u` above, `u = 2^(−w)`), `expSignedBracket_spec` (`40(K+1)u` either side; `one_div_ge_of_le`/`one_div_le_of_ge` for the reciprocal), `expBracket_spec` (width `≤ expEps x w = exp x · 80(w + 9) · 2^(−w)`, `tendsto_expEps`), `irrational_exp_finiteVal` (`irrational_exp_rat`), `expApprox_spec` (strict enclosure), `expApprox_isSome_exists` (the Ziv certificate). `expOfBracket_spec` (strict lower end) and `expOfBracket_spec_width` (width `expOfBracketEps v (hi − lo) w = expEps v w + exp v (24 (hi − lo) + 2^(−w)/4)`). The specs are proven for a fit bracket or supplier of `ln 2` (`Ln2BracketFor`, `Ln2Supplier` in `Equiv/Ln2Bracket`): `expReduceBy_spec`, `expBracketBy_spec`, `expBracketAtBy_spec`, `expOfBracketBy_spec(_width)`, `expM1BracketBy_spec`, `ln2Supplier_ln2Reuse`; the unsuffixed ones are corollaries. `log_one_sub_bound`, `expM1NearNegOne?_eq`, `floatAbsFloorN_le`, `ratAbsFloorN_le`, `half_le_abs_mul`.

<a id="core-264"></a>
### `AzBigExpFloat/Exp`

**The exponential function**: `expPrecRound x p mode`, `exp x` — the certified Ziv loop (`zivLoopCertified`, no fuel) on `expApprox`, total because `exp x` is irrational for every finite float `x` and the bracket shrinks; IEEE/MPFR special values (`exp NaN = NaN`, `exp ∞ = ∞`, `exp (−∞) = 0`, `exp 0 = 1` exactly). Tests: `AzBigExpFloat/Tests/Exp`.

<a id="core-265"></a>
### `AzBigExpFloat/ExpRat`

**The exponential of a rational**: `expRatPrecRound q p mode`, `expRat q p` — the certified Ziv loop on `expRatApprox` (in `AzBigExpFloat/ExpApprox`: `expBracketAt` of the float `⌊q⌋_W` below `q` at `W = w + 16 + size (num q)`, one run of `expBracket`, the upper end widened by the factor `1 + 2^(−w−14) ≥ exp (q − ⌊q⌋_W)` as `⌈hi + hi >>> (w + 14)⌉`), total because `exp q` is irrational for every rational `q ≠ 0`; `exp 0 = 1` exactly. Tests: `AzBigExpFloat/Tests/ExpRat`.

<a id="core-266"></a>
### `AzBigExpFloat/Equiv/ExpRat`

**`expRatPrecRound_eq`** (`= roundVal p mode (Spec.exp (toRat q))`). In `Equiv/ExpApprox`: `expBracketAt_spec`, `expRatBracket_spec` (`q − ⌊q⌋_W ≤ 2^(−w−15)` from `abs_toRat_lt`, width `≤ expRatEps q w = 2 expEps q w`, `tendsto_expRatEps`), `irrational_exp_toRat`, `expRatApprox_spec`, `expRatApprox_isSome_exists`.

<a id="core-267"></a>
### `AzBigExpFloat/ExpM1`

**`exp x − 1`** (MPFR's `expm1`): `expM1PrecRound x p mode`, `expM1 x` — the certified Ziv loop on `expM1Approx` (in `AzBigExpFloat/ExpApprox`: `expM1Bracket x e w` — for `w ≤ max(−e, 0)`, so `|x| < 2^(−w)`, the bracket `[x, ⌈x + |x| 2^e⌉]` from `x ≤ exp x − 1 ≤ x + x²`, no series; otherwise `expBracket` at the compensated working precision `w + max(−e, 0)` with `1` subtracted outward, against the cancellation), total because `exp x − 1` is irrational for every finite float `x`; specials `expM1 (+∞) = +∞`, `expM1 (−∞) = −1`, `expM1 0 = 0` exactly. Tests: `AzBigExpFloat/Tests/ExpM1`.

<a id="core-268"></a>
### `AzBigExpFloat/Equiv/ExpM1`

`Spec.expM1` (`∞ ↦ ∞`, `−∞ ↦ −1`, `expM1_coe/top/bot`); **`expM1PrecRound_eq_liftVal`**. In `Equiv/ExpApprox`: `expM1Bracket_spec` (width `≤ expM1Eps x c w = (2 exp x · 80 (w + c + 9) + |exp x − 1| + 2|x|) 2^(−w)`, `tendsto_expM1Eps`), `irrational_exp_sub_one_finiteVal`, `expM1Approx_spec`, `expM1Approx_isSome_exists`.

<a id="core-269"></a>
### `AzBigExpFloat/ExpM1Rat`

**`exp q − 1` for a rational `q`**: `expM1RatPrecRound q p mode`, `expM1Rat q p` — the certified Ziv loop on `expM1RatApprox` (in `AzBigExpFloat/ExpApprox`: `expM1Bracket` at the float `⌊q⌋_W` below `q`, `W = w + 16 + size (num q)`, with the exponent `⌊log₂ |q|⌋ + 2` of `q` itself for the cancellation compensation, the upper end widened by `⌈hi + 1⌉ <<< (e + 2 − W) ≥ 2 (q − ⌊q⌋_W) exp ⌊q⌋_W`, a correction proportional to `|q|`), total because `exp q − 1` is irrational for every rational `q ≠ 0`; `exp 0 − 1 = 0` exactly. Tests: `AzBigExpFloat/Tests/ExpM1Rat`.

<a id="core-270"></a>
### `AzBigExpFloat/Equiv/ExpM1Rat`

**`expM1RatPrecRound_eq`** (`= roundVal p mode (Spec.expM1 (toRat q))`). In `Equiv/ExpApprox`: `expM1Rat_width` (the real arithmetic of the widened end), `expM1Eps_le` (the bound at `⌊q⌋_W` in terms of `q`), `expM1RatBracket_spec` (width `≤ expM1RatEps q c w`, `tendsto_expM1RatEps`; `Int.zpow_log_le_self`/`Int.lt_zpow_succ_log_self` for the exponent), `irrational_exp_sub_one_toRat`, `expM1RatApprox_spec`, `expM1RatApprox_isSome_exists`.

<a id="core-271"></a>
### `AzBigExpFloat/Pow2Bracket`

**The bracket of `2^x`**: `absLn2Bracket x W` (`|x|` times the ends of `ln2Bracket W`), `ln2MulBracket x e w` (at `expWork e w`, ends swapped and negated for `x < 0`), `pow2Bracket = expOfBracket` of it, `pow2Approx`; for a rational `q`, `absLn2RatBracket q W` (the floats below and above `|q|` times the ends of `ln2Bracket W`), `ln2MulRatBracket q w` (at `w + 16 + size (num q)`), `pow2RatBracket`, `pow2RatApprox`; for `2^x − 1`, `expM1OfBracket X e w` (the `exp v − 1` analogue of `expOfBracket`: `expM1Bracket` at the lower end, the upper end widened by `⌈(b + 1) · 2d⌉`), `pow2M1Bracket x e w` (`expM1OfBracket` of the bracket of `x ln 2` at the compensated precision `w + max(−e, 0)`), `pow2M1Approx`; for a rational `q`, `pow2M1RatExp q = ⌊log₂ \|q\|⌋ + 1`, `pow2M1RatBracket` (`expM1OfBracket` of `ln2MulRatBracket` at the compensated precision), `pow2M1RatApprox`. Since 2026-11-16 `absLn2Bracket`, `ln2MulBracket`, `ln2MulRatBracket` take the bracket `L` of `ln 2`, computed once per Ziv step and passed on to the exponential through `ln2Reuse` (`expOfBracketBy`, `expM1OfBracketBy`).

<a id="core-272"></a>
### `AzBigExpFloat/Equiv/Pow2Bracket`

- `irrational_two_rpow_of_dyadic` (`2^x` irrational for a non-integer dyadic `x`: `2^x = 2^⌊x⌋ · 2^f`, `(2^f)^(2^J)` an integer, `1 < 2^f < 2`, `irrational_nrt_of_notint_nrt`), `exists_dyadic_of_finiteVal`, `ln2MulBracket_spec` (width `≤ 2^(−w)`), `two_rpow_eq_exp`, `pow2Bracket_spec` (width `pow2Eps x w = expOfBracketEps (x ln 2) 2^(−w) w`, `tendsto_exp2Eps`), `pow2Approx_spec`, `pow2Approx_isSome_exists`; `irrational_two_rpow_of_rat` (the general `x = N/D`, of which the dyadic lemma is the case `D = 2^J`), `ln2MulRatBracket_spec` (width `≤ 2^(−w)` from `|q| < 2^(size (num q))` and the rounding errors `≤ 2 |q| 2^(−W)` of `ofAzRatRound`), `pow2RatBracket_spec` (width `pow2Eps q w`), `irrational_two_rpow_toRat` (`den ≠ 1`), `pow2RatApprox_spec`, `pow2RatApprox_isSome_exists`; `expM1OfBracket_width` (the real arithmetic: the upper end encloses `exp v − 1`, width `≤ 2D + 32 exp lo · δ + \|exp lo − 1\| u` for a bracket of width `δ ≤ 1/64`), `half_pow_comp_le` (`2^(−w−c) ≤ 2^(−64) 2^e`), `expM1RatEps_slack`, the generic `expM1OfBracket_spec_of_bounds` (any bracket `[lo, hi]` of `v` of width `δ ≤ 1/64` with `\|lo\| < 2^e`, `\|lo\| ≤ 2\|v\|`: width `(2/3) expM1RatEps v c w + (\|exp v − 1\| + exp v) 2^(−w) + 32 exp v · δ`, via `expM1Eps_le`), `expM1OfBracket_spec` (a bracket of `x ln 2` of width `≤ 2^(−w−c)` with `2^(e−1) ≤ \|x\| < 2^e`: width `expM1RatEps (x ln 2) c w`), `pow2M1Bracket_spec` (width `pow2M1Eps x c w = expM1RatEps (x ln 2) c w`), `irrational_two_rpow_sub_one_finiteVal`, `pow2M1Approx_spec`, `pow2M1Approx_isSome_exists`; `pow2M1RatExp_bounds`, `pow2M1RatBracket_spec`, `irrational_two_rpow_sub_one_toRat`, `pow2M1RatApprox_spec`, `pow2M1RatApprox_isSome_exists`.

<a id="core-273"></a>
### `AzBigExpFloat/Pow2M1`

**`2^x − 1`**: `pow2M1PrecRound x p mode`, `pow2M1 x` — an integer `x` gives the exact `2^n − 1` (`subPrecRound (powerOf2 (truncToAzInt x)) one`, one correctly rounded subtraction); otherwise the certified Ziv loop (no fuel) over `pow2M1Approx`; specials `+∞ ↦ +∞`, `−∞ ↦ −1`, `0 ↦ 0`. Tests: `AzBigExpFloat/Tests/Pow2M1`.

<a id="core-274"></a>
### `AzBigExpFloat/PowBaseBracket`

- **The bracket of `u^x`** for a 64-bit natural base `u ≥ 2`: `absMulBracket`/`mulBracketSigned` (`x` times a nonnegative bracket, directed products, ends swapped and negated for `x < 0`), `lnBaseMulBracket x e u w` (`x` times `lnBaseBracket u` at `expWork e w`), `powBaseBracket = expOfBracket` of it, `powBaseApprox`; `powBaseW₀ e u = 88 + max(e, 0) + \|exponent of u\|` and `powBaseStart e u p = max (p + zivGuardBits) (powBaseW₀ e u)` (the Ziv loop starts at the guard-bit precision, or at `W₀` when that is larger — the start precisions of the whole family were retuned to this form 2026-11-09); `powBaseExact? x u` (`some (r, n)` with `u^x = r^n` when `s x` is an integer, `u = r^s` with `r` the primitive root `maxRootBase`); for a rational `q`: `absMulRatBracket` (the floats below and above `\|q\|` times a nonnegative bracket), `lnBaseMulRatBracket q u w` (at `w + 16 + size (num q)` bits), `powBaseRatBracket`, `powBaseRatApprox`, `powBaseRatW₀`/`powBaseRatStart` (`88 + size (num q) + \|eb\|`), `powBaseRatExact?`; for `u^x − 1`: `powBaseM1Exp e = e + 6`, `powBaseM1Bracket x e u w` (`expM1OfBracket` at the exponent `e + 6` of the bracket of `x ln u` at the compensated precision `w + max(−e − 6, 0)`), `powBaseM1Approx`, `powBaseM1W₀`/`powBaseM1Start` (`88 + \|e\| + \|eb\|`); for a rational `q`: `powBaseM1RatBracket q u w` (at the exponent `pow2M1RatExp q + 6`), `powBaseM1RatApprox`, `powBaseM1RatW₀`/`powBaseM1RatStart` (`88 + \|pow2M1RatExp q\| + size (num q) + \|eb\|`).
- The starting precisions (`powBaseW₀`, `powBaseRatW₀`, `powBaseM1W₀`, `powBaseM1RatW₀`, and `powW₀` of `x^y`) are `lnMulW₀ n = min (88 + n) (110 + 6 size (n + 24))` (`ExpApprox`), logarithmic in the exponent of `x`: a huge `x` raises the precision of the bracket of `x ln u` once, not that of the final exponential.
- `powBaseExact?` first runs `powBaseExactSkip` (more than six fractional bits ⇒ `none`, no conversion to a rational).
- Since 2026-11-16 `lnBaseMulBracket B x e w` and `lnBaseMulRatBracket B q w` take the bracket `B` of `ln u` (`lnBaseBracketWith K u W`), and the four brackets share one `LnConsts` `K = powLnConsts W` (`LnBracket.lean`) between the logarithm and the reduction of the exponential (`K.ln2At`).

<a id="core-275"></a>
### `AzBigExpFloat/Equiv/PowBaseBracket`

- `pow_ne_pow_of_not_pow` (`M^D ≠ r^N` for `0 < N < D`, `r` not a perfect power: divide the exponents by their gcd, `Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow`), `irrational_rpow_of_rat_of_not_pow` (`r^y` irrational for a non-integer rational `y`: `r^fract y` is not an integer, `irrational_nrt_of_notint_nrt`), `lnBaseMulBracket_spec` (width `mulLnEps e eb w = lnEps (\|eb\| + 16 + max(e, 0)) w + 2^(−w)`: the `|x| < 2^max(e, 0)` factor is absorbed by the `expWork` precision), `two_pow_54_mul_pow5_le`, `mulLnEps_le_inv256`/`mulLnEps_le_one`, `powBaseBracket_spec` (width `powBaseEps`), `powBaseExact?_some`, `irrational_of_powBaseExact?_none`, `powBaseApprox_spec`, `powBaseApprox_isSome_exists`; `lnBaseMulRatBracket_spec` (width `mulLnEps (size (num q)) eb w`: `b d − a c = b (d − c) + (b − a) c` with the floats `a ≤ \|q\| ≤ b` of relative error `2^(1−W)`), `powBaseRatBracket_spec`, `powBaseRatExact?_some`, `irrational_of_powBaseRatExact?_none` (`irrational_rpow_of_rat_of_not_pow` at `D = den (s q)`), `powBaseRatApprox_spec`, `powBaseRatApprox_isSome_exists`; `expM1Comp_powBaseM1Exp_le` (`c + max(e, 0) ≤ \|e\|`), `mulLnEps_comp_le_of`/`mulLnEps_comp_le` (the compensated bracket of `x ln u` has width `≤ 2^e / 4` from `88 + B + \|eb\|` bits, `B ≥ c + max(E, 0)`: `(1/2)^max(−e−6, 0) ≤ 64 · 2^e`, `2^53 w^5 + 2^8 ≤ 2^w`), `powBaseM1Eps`, `powBaseM1Bracket_spec` (through `expM1OfBracket_spec_of_bounds`), `powBaseM1Approx_spec`, `powBaseM1Approx_isSome_exists`, `irrational_sub_one_of_powBaseExact?_none`; `powBaseM1RatBracket_spec` (`B = \|pow2M1RatExp q\| + size (num q)`), `powBaseM1RatApprox_spec`, `powBaseM1RatApprox_isSome_exists`, `irrational_sub_one_of_powBaseRatExact?_none`.
- `mulLnEps_le_inv256_of_lnMulW₀`, `mulLnEps_comp_le_of_lnMulW₀` (the logarithmic thresholds, from `mulLnEps_le_inv256_of_size'`, `mulLnEps_comp_le_of_size`); `powBaseExactSkip_spec`, `odd_mul_small_ne`.

<a id="core-276"></a>
### `AzBigExpFloat/Pow`

- **`x^y` for floats `x` and `y`**: `powPrecRound x y p mode`, `pow x y`; `powIntPrecRound x n p mode`, `powInt x n` (an `AzInt` exponent: `powIntOrZiv` for a finite `x`, `n ≠ 0`; the exact `powIntExactPrecRound` for the special values; huge `\|n\|` never forms `m^\|n\|`, 2026-11-10); `isOddInteger y` (parity read off the exponent and trailing zeros), `negOnePow`, `powIntOfFloat` (integer `y`: `±1` for `x = −1` without converting `y`, else `powIntOrZiv`); `natPowOrZiv r n` (`r^n` for a natural `r` through `powIntOrZiv`, used by the natural-base powers).
- Integer exponents (`isInteger`/`truncToAzInt`): `powIntOrZiv` — the exact `powIntExactPrecRound` when `|n| (size m' − 1) ≤ p + 1` for the odd part `m'` of the significand (`powIntCheap`; the power may then be a float or a midpoint), otherwise Ziv's loop on `powApprox` (`exp (n ln |x|)`, sign `(−1)^n`), certified because such a power is never a rounding boundary.
- Non-integer exponents with `x > 0`: `powExact?` (`x = m 2^t`, `y = N/2^J`; rational iff `2^J ∣ t` and `m = u^(2^J)`, then `x^y = (u 2^(t/2^J))^N` as an integer power), Ziv's loop certified by irrationality otherwise; `x < 0` gives `NaN`.
- Special values after IEEE 754 / Malachite without negative zero: `x^0 = 1`, `1^y = 1` even for `NaN`; `x^(±∞)` by `\|x\|` against `1` (`(±1)^(±∞) = 1`); `(±∞)^y`, `0^y` by the sign of `y`, `(−∞)^y = −∞` for positive odd integers `y`.
- `3^(10^11)` at 10 bits takes 34 ms (no exact power of a huge exponent is ever formed).
- Tests: `AzBigExpFloat/Tests/Pow`. All start precisions of the family are `max (p + zivGuardBits) W₀` (tuning pass 2026-11-09).
- Benchmarks: `az_float_pow` (the five drivers and the pieces of a bracket), `az_float_pow_width` (bits lost per piece), `az_float_pow_first` (first-attempt success).

<a id="core-277"></a>
### `AzBigExpFloat/Equiv/Pow`

`Spec.powVal`, `Spec.pow` (on `Option EReal`: `x^0 = 1`, `1^y = 1`, `NaN` propagation, IEEE infinities and zeros, the real `rpow` for `a > 0` or an integer `b`, `none` for a negative `a` and a non-integer `b`), `eqIEEE_one_iff`, `eqIEEE_abs_one_iff`, `sign_and_ne_zero_iff`, `abs_finiteVal_lt_one_iff`, `finiteVal_zpow_eq_sign_mul`, `isInteger_and_odd_iff`, `powIntOrZiv_eq`, `isOddInteger_iff`, `negOnePow_eq`, `powIntOfFloat_eq`, **`powIntPrecRound_eq_liftVal`** (the public `x^n`), **`powPrecRound_eq`** (`= roundVal p mode (Spec.pow x.toVal y.toVal)`, every mode, no fuel).

<a id="core-278"></a>
### `AzBigExpFloat/PowBracket`

**The bracket of `b^y`**: `mulBracketAny y B W` (`y` times a bracket of any signs, ends swapped for `y < 0`), `lnMulBracket b eb y ey w` (`y` times `lnBracket b eb` at `W = expWork ey w`), `powBracket = expOfBracket` of it, `powApprox neg` (the ends as `Roundable`s, negated and swapped for a negative result), `powW₀ ey eb = 88 + max(ey, 0) + \|eb\|`, `powStart`. **Exact powers**: `splitOdd m = (odd part, 2-adic valuation)`, `iterSqrt`/`oddPow2Root m J` (the `2^J`-th root of an odd `m` by `J` square roots, impossible for `J ≥ size m`, `m ≥ 3`), `powExact? ex mx sy ey my`, `powIntCheap m n p` (`\|n\| (size m' − 1) ≤ p + 1`), `natPowM1Cheap r n p` (`\|n\| (size m' − 1) ≤ p + 3 + 2 size r + size \|n\|`, the test for `r^n − 1`).

<a id="core-279"></a>
### `AzBigExpFloat/Equiv/PowBracket`

`mulFloor_abs`/`mulCeiling_abs` (directed products of any sign), `abs_log_finiteVal_le` (`\|ln b\| ≤ \|eb\| + 1`), `lnMulBracket_spec` (width `≤ mulLnEps ey eb w`, the natural-base bound), `powBracket_spec`, `powApprox_spec`, `powApprox_isSome_exists` (certificate for any result outside `floatSet (p+1)`); non-boundaries `odd_mul_two_pow_inj`, `odd_eq_of_mul_two_zpow_eq`, `not_mem_floatSet_of_odd_mul` (`±a 2^k`, `a ≥ 2^(p+1)` odd), `not_mem_floatSet_of_div_odd` (`±2^k/a`, `a ≥ 3` odd), `not_mem_floatSet_of_not_cheap`; `splitOdd_spec`, `iterSqrt_some/none`, `oddPow2Root_some/none`; `irrational_natCast_rpow_div_of_not_pow` (`M^(N/D)` irrational for `M` not a `D`-th power, `gcd(D, N) = 1`: `irrational_nrt_of_notint_nrt` + `Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow`), **`irrational_dyadic_rpow`** (`(m 2^t)^(N/2^J)` irrational unless `2^J ∣ t` and `m` is a `2^J`-th power; the base is scaled to a natural number and the exponent sign handled by `irrational_inv_iff`), `powExact?_some`, `irrational_of_powExact?_none`; for the natural-base `r^n − 1`: `not_mem_floatSet_of_div_odd_coprime`, `padicValNat_two_pow_sub_one_le` (**lifting the exponent**: `v₂(r^a − 1) + 3 ≤ 2 size r + size a` for odd `r ≥ 3`, from Mathlib's `padicValNat.pow_two_sub_pow` at `2a`), `not_mem_floatSet_natPow_sub_one`, the non-strict `powBaseM1Approx_spec'`/`powBaseM1RatApprox_spec'` and the certificates `powBaseM1Approx_isSome_exists_of_not_cheap`/`powBaseM1RatApprox_isSome_exists_of_not_cheap`.

<a id="core-280"></a>
### `AzBigExpFloat/RatPow`

**`q^y` for a rational `q` and a float `y`**: `ratPowPrecRound q y p mode`, `ratPowFloat q y p`. The structure of `powPrecRound` with the base `±a/b` in lowest terms: integer exponents through `ratPowIntOrZiv` (one correctly rounded division of the exact floats `a'^|n| 2^(c_a|n| − c_b|n|)` and `b'^|n|` when both `a^n`, `b^n` pass `powIntCheap`, Ziv's loop on `ratPowApprox` otherwise, certified by `not_mem_floatSet_ratPow_of_not_cheap`); non-integer exponents with `q > 0` through `ratPowExact?` (rational iff `a`, `b` are both `2^J`-th powers, then `(u/v)^N`) or Ziv's loop certified by irrationality; `q < 0` gives `NaN`; the special values of `powPrecRound` (`q^(±∞)` by `num` against `den`). `mkPosRat a b` builds the positive rational of coprime `a`, `b`. Tests: `AzBigExpFloat/Tests/RatPow`.

<a id="core-281"></a>
### `AzBigExpFloat/RatPowBracket`

**The bracket of `q^y`** for a rational `q > 0`: `lnRatMulBracket q y ey w` (`y` times the bracket of `ln q` from `⌊q⌋_W`, `lnFloorBracket`, at `W = expWork ey w`), `ratPowBracket = expOfBracket` of it, `ratPowApprox neg`, `ratPowE q = 2 (size num + size den) + 2 ≥ ⌊2 \|ln q\|⌋ + 2`, `ratPowW₀ ey q = 88 + max(ey, 0) + ratPowE q`, `ratPowStart`. **Exact powers**: `natPow2Root? m J` (the `2^J`-th root of any natural: `oddPow2Root` of the odd part and divisibility of the power-of-two exponent), `ratPowExact? a b sy ey my`, `ratPowIntCheap a b n p = powIntCheap a n p && powIntCheap b n p`. Since 2026-11-16 `ratPowW₀ = lnMulW₀ (max(ey, 0) + ratPowE q)` (logarithmic), and `lnRatMulBracket K` uses `lnFloorBracketWith K` with the constants `ratPowLnConsts q W` shared with the exponential; `powBracket`, `powRatBracket`, `ratPowRatBracket` likewise.

<a id="core-282"></a>
### `AzBigExpFloat/Equiv/RatPowBracket`

`mulBracketAny_spec` (`y` times any bracket, width `\|y\| (d − c) + 2 \|y\| (\|c\| + \|d\|) 2^(−W)`), `log_nat_lt_size`, `abs_log_div_le` (`\|ln (a/b)\| ≤ size a + size b`), `lnRatMulBracket_spec` (width `≤ mulLnEps ey (ratPowE q) w`, from `lnFloorBracket_spec` and `lnRatEps`), `ratPowBracket_spec`, `ratPowApprox_spec`, `ratPowApprox_isSome_exists`; `natPow2Root?_some/none`; **`irrational_div_rpow_of_not_pow`** (`(a/b)^(N/2^J)` irrational for coprime `a`, `b` not both `2^J`-th powers: `a/b = a b^(2^J−1) / (b^(2^J))`, `irrational_natCast_rpow_div_of_not_pow` and `exists_eq_pow_of_mul_eq_pow`), `ratPowExact?_some` (roots nonzero and coprime, `(a/b)^y = (u/v)^N`), `irrational_of_ratPowExact?_none`, `not_mem_floatSet_ratPow_of_not_cheap` (odd denominator `≥ 3`, or an odd numerator part of more than `p + 1` bits).

<a id="core-283"></a>
### `AzBigExpFloat/PowRat`

**`x^q` for a float `x` and a rational `q`**: `powRatPrecRound x q p mode`, `powRat x q p`. The structure of `powPrecRound` with the exponent `±num/den` in lowest terms: `den = 1` through `powIntOrZiv` with `n = ±num`; `den ≥ 2` and `x > 0` through `powRatExact?` (rational iff `den ∣ t` and the odd part of the significand is a `den`-th power, then `(u 2^(t/den))^(±num)` as an integer power) or Ziv's loop on `powRatApprox` certified by irrationality; `x < 0` gives `NaN`; the special values of `powPrecRound` (`(−∞)^q = −∞` iff `den = 1` and `num` odd). Tests: `AzBigExpFloat/Tests/PowRat`.

<a id="core-284"></a>
### `AzBigExpFloat/PowRatBracket`

**The bracket of `b^q`** for a rational exponent: the rational enters through the float `⌊q⌋_W` below it — `lnMulRatBracket b eb q w` is `lnMulBracket b eb ⌊q⌋_W eq w` (`eq = ratExpBound q = size num − size den + 2`, an exponent bound for `|q|`) widened by the slack `powRatSlack q eb W = 2^(eq + size(\|eb\| + 1) + 1 − W)` covering `\|q − ⌊q⌋_W\| \|ln b\|`; `powRatBracket = expOfBracket` of it, `powRatApprox neg`, `powRatW₀ q eb = powW₀ eq eb + size(\|eb\| + 1) + 1`, `powRatStart`. **Exact powers**: `oddRootD m D` (the `D`-th root of an odd `m` by `AzNat.rootInt` and a check; `1` for `m = 1`, none for `D ≥ size m`), `powRatExact? ex mx q`.

<a id="core-285"></a>
### `AzBigExpFloat/Equiv/PowRatBracket`

`abs_toRat_lt_two_zpow` (`\|q\| < 2^(eq − 1)`), `abs_add_one_lt_two_pow_size`, `toVal_powRatSlack`, `powRatEps q eb w = 2 mulLnEps eq eb w + 2^(size(\|eb\|+1)) 2^(−w)` with `tendsto_powRatEps`, `powRatEps_le_one`, `lnMulRatBracket_spec` (from `lnMulBracket_spec` at `⌊q⌋_W`, `subFloor_abs`/`addCeiling_abs` for the widened ends), `powRatBracket_spec`, `tendsto_powRatBracketEps`, `powRatApprox_spec`, `powRatApprox_isSome_exists`; `oddRootD_some/none` (`AzNat.rootIntNat_pow_eq_iff`), **`irrational_dyadic_rpow_gen`** (`(m 2^t)^(N/D)` irrational for odd `m`, `gcd(D, N) = 1`, `D ≥ 2`, unless `D ∣ t` and `m` is a `D`-th power), `mkNorm_ne_zero`, `coe_toRat_eq_mkNorm_div`, `powRatExact?_some`, `irrational_of_powRatExact?_none`.

<a id="core-286"></a>
### `AzBigExpFloat/RatPowRat`

**`q^r` for rationals `q` and `r`**: `ratPowRatPrecRound q r p mode`, `ratPowRat q r p`. `ratPowPrecRound` and `powRatPrecRound` combined, with `q = ±a/b`, `r = ±N/D` in lowest terms: `D = 1` through `ratPowIntOrZiv` with `n = ±N` (sign `(−1)^n` for `q < 0`); `D ≥ 2` and `q > 0` through `ratPowRatExact?` (rational iff `a`, `b` are both `D`-th powers, then `(u/v)^(±N)` as an integer power) or Ziv's loop on `ratPowRatApprox` certified by irrationality; `q < 0` gives `NaN`; the special values of `powPrecRound`. Tests: `AzBigExpFloat/Tests/RatPowRat`.

<a id="core-287"></a>
### `AzBigExpFloat/RatPowRatBracket`

**The bracket of `q^r`** for rationals: `lnRatMulRatBracket q r w` is the rational-base `lnRatMulBracket q ⌊r⌋_W er w` (`er = ratExpBound r`) widened by the slack `ratPowRatSlack r q W = 2^(er + size(size a + size b) + 1 − W)` covering `\|r − ⌊r⌋_W\| \|ln q\|`; `ratPowRatBracket = expOfBracket` of it, `ratPowRatApprox neg`, `ratPowRatW₀ r q = ratPowW₀ er q + size(size a + size b) + 1`, `ratPowRatStart`. **Exact powers**: `natRootD? m D` (the `D`-th root of any natural: `oddRootD` of the odd part and `D ∣` the power-of-two exponent), `ratPowRatExact? a b r` (`some (u, v, ±N)` when both roots exist).

<a id="core-288"></a>
### `AzBigExpFloat/Equiv/RatPowRatBracket`

`toVal_ratPowRatSlack`, `ratPowRatEps r q w = 2 mulLnEps er (ratPowE q) w + 2^(size(size a + size b)) 2^(−w)` with `tendsto_ratPowRatEps`, `ratPowRatEps_le_one`, `lnRatMulRatBracket_spec` (from `lnRatMulBracket_spec` at `⌊r⌋_W` and `abs_log_div_le`), `ratPowRatBracket_spec`, `tendsto_ratPowRatBracketEps`, `ratPowRatApprox_spec`, `ratPowRatApprox_isSome_exists`; `natRootD?_some/none`; **`irrational_div_rpow_of_not_pow_gen`** (`(a/b)^(N/D)` irrational for coprime `a`, `b` not both `D`-th powers, `gcd(D, N) = 1`, `D ≥ 2`), `ratPowRatExact?_some` (roots nonzero and coprime, `(a/b)^r = (u/v)^N`), `irrational_of_ratPowRatExact?_none`.

<a id="core-289"></a>
### `AzBigExpFloat/PowBase`

**`u^x` for a natural base**: `powBasePrecRound u x p mode`, `powBase u x` — a rational `u^x` (`powBaseExact?`) is the exact `r^n` rounded once (`setPrecRound (ofAzNat (r^n))`, or `divPrecRound one (r^\|n\|)` for `n < 0`); otherwise the certified Ziv loop (no fuel) from `powBaseStart e u p` bits; specials `0^x = 0`/`+∞` by the sign of `x`, `u^0 = 1`, `1^x = 1`, `1^(±∞) = NaN`, `u^(±∞) = +∞`/`0` (swapped for `u = 0`). Tests: `AzBigExpFloat/Tests/PowBase`. The exact case `u^x = r^n` goes through `natPowOrZiv` (2026-11-09): the power is formed only when `powIntCheap` allows, otherwise Ziv's loop certified by the non-boundary lemmas, so `3^(10^9)` at 10 bits takes 48 ms.

<a id="core-290"></a>
### `AzBigExpFloat/PowBaseRat`

**`u^q` for a natural base and a rational `q`**: `powBaseRatPrecRound u q p mode`, `powBaseRat u q p` — a rational `u^q` (`powBaseRatExact?`, including `q = 0` and every integer `q`) is the exact `r^n` rounded once; otherwise the certified Ziv loop (no fuel) from `powBaseRatStart q u p` bits; `0^q = 0`/`+∞` by the sign of `q`, `0^0 = 1`, `1^q = 1`. Tests: `AzBigExpFloat/Tests/PowBaseRat`. The exact case goes through `natPowOrZiv` (2026-11-09), as `powBase`.

<a id="core-291"></a>
### `AzBigExpFloat/PowBaseM1`

**`u^x − 1` for a natural base**: `powBaseM1PrecRound u x p mode`, `powBaseM1 u x` — a rational `u^x = r^n` (`powBaseExact?`) gives the exact `r^n − 1` by one correctly rounded subtraction, or `(1 − r^\|n\|) / r^\|n\|` by one division for `n < 0`; otherwise the certified Ziv loop (no fuel) from `powBaseM1Start e u p` bits over `powBaseM1Approx`; `negOneRound`; specials `0^x − 1 = −1`/`+∞` by the sign of `x`, `u^0 − 1 = 0`, `1^x − 1 = 0`, `1^(±∞) = NaN`, `u^(±∞) − 1 = +∞`/`−1` (swapped for `u = 0`). Tests: `AzBigExpFloat/Tests/PowBaseM1`. The exact case `r^n − 1` is formed only when `natPowM1Cheap` allows (2026-11-09), otherwise Ziv's loop certified by `powBaseM1Approx_isSome_exists_of_not_cheap`.

<a id="core-292"></a>
### `AzBigExpFloat/PowBaseM1Rat`

**`u^q − 1` for a natural base and a rational `q`**: `powBaseM1RatPrecRound u q p mode`, `powBaseM1Rat u q p` — `q = 0` gives `0`; a rational `u^q = r^n` (`powBaseRatExact?`) the exact `r^n − 1` by one subtraction or one division; otherwise the certified Ziv loop (no fuel) from `powBaseM1RatStart q u p` bits; `0^q − 1 = −1`/`+∞` by the sign of `q`, `1^q − 1 = 0`. Tests: `AzBigExpFloat/Tests/PowBaseM1Rat`. The exact case goes through `natPowM1Cheap` (2026-11-09), as `powBaseM1`.

<a id="core-293"></a>
### `AzBigExpFloat/Pow10`

**The base-`10` powers**: `pow10PrecRound`/`pow10`, `pow10RatPrecRound`/`pow10Rat`, `pow10M1PrecRound`/`pow10M1`, `pow10M1RatPrecRound`/`pow10M1Rat` — the instances `u = 10` of `powBase`, `powBaseRat`, `powBaseM1`, `powBaseM1Rat` (the primitive root of `10` is `10`, so `10^x` is rational exactly for integer `x`). Tests: `AzBigExpFloat/Tests/Pow10`.

<a id="core-294"></a>
### `AzBigExpFloat/PowInt`

**`x^n` through the exact power**: `powIntExactPrecRound x n p mode` — a finite `x = ±m 2^E` has the exact dyadic power `±m^n 2^(E n)` (`n ≥ 0`: the exact floats `±m^n` (`AzNat.pow`) and `powerOf2 (E n)` multiplied with one rounding; `n < 0`: `±2^(−E n) / m^\|n\|`, one correctly rounded division); `x^0 = 1`, `0^n = 0`/`+∞` and `(±∞)^n = +∞`/`±∞` (parity)/`0` by the sign of `n`, `NaN` propagates. `powOdd` skips the powering for odd part `1`. Costs about `\|n\| bits(m)` bits: the public `powIntPrecRound` (`AzBigExpFloat/Pow`) uses it only when cheap. Tests: `AzBigExpFloat/Tests/PowInt`.

<a id="core-295"></a>
### `AzBigExpFloat/Cbrt`

**Cube root**: `cbrtPrecRound x p mode`, `cbrt x` — `cbrtCore` is the cube-root analogue of `sqrtCore` (MCA §3.5): `M = n · 2^t ∈ [2^(3p−3), 2^(3p))` with `t = 3p − q − δ`, `δ = (−e) mod 3`, the integer cube root `c = ⌊∛⌊M⌋⌋` (`AzNat.rootInt`), exactness from `c³ = ⌊M⌋` and no shifted-out bits, the midpoint comparison `8M` vs `(2c + 1)³` (`compareScaled`), then `roundFromFloor` and `normalizeCarry`; a negative `x` by symmetry with the mode negated (`RoundingMode.neg`) and the comparison swapped; `∛(±∞) = ±∞`, `∛0 = 0`, `NaN` propagates. Tests: `AzBigExpFloat/Tests/Cbrt`.

<a id="core-296"></a>
### `AzBigExpFloat/Equiv/Cbrt`

`realCbrt` (the odd real cube root: `realCbrt_pow_three`, `realCbrt_neg`, `realCbrt_eq_of_pow_three`), `Spec.cbrt`, **`cbrtCore_eq`** (the integer cube root gives the floor, exactness and midpoint comparison for `roundFromFloor`; `pow_le_pow_iff_left₀`/`pow_lt_pow_iff_left₀` for the comparisons), **`cbrtPrecRound_eq_liftVal`** (negative inputs through `roundVal_neg`).

<a id="core-297"></a>
### `AzBigExpFloat/CbrtRat`

**Cube root of a rational**: `cbrtRatPrecRound q p mode`, `cbrtRat q p` — `cbrtRatCore n d` is the cube-root analogue of `sqrtRatCore`: `e = ⌊log₂ (n / d)⌋` from the sizes and one normalized comparison, `h = ⌊e / 3⌋`, the shift `3k` with `k = p − 1 − h` on `n` or `d` so that `A / D ∈ [2^(3p−3), 2^(3p))`, the integer cube root of the integer quotient `⌊A / D⌋` (`⌊∛⌊x⌋⌋ = ⌊∛x⌋`), exactness `c³ · D = A` and the midpoint `8A` vs `(2c + 1)³ · D` by `AzNat.compareProduct`, `roundFromFloor`, `normalizeCarry` at exponent `h + 1`; negative `q` by symmetry (mode negated, comparison swapped), `∛0 = 0`. Tests: `AzBigExpFloat/Tests/CbrtRat`.

<a id="core-298"></a>
### `AzBigExpFloat/LogBasePow2`, `AzBigExpFloat/LogBasePow2Bracket`

**`log_{2^k} x` for a float `x` and an integer `k ≠ 0`** (possibly negative): `logBasePow2PrecRound x k p mode = log₂ x / k` correctly rounded; a power-of-two significand gives the rational `(e − 1)/k` rounded once (`ofAzRatRound`), otherwise the certified Ziv loop on `logBasePow2Approx` (the `log₂` bracket divided by the exact float `|k|` with directed rounding, ends swapped for `k < 0`).  `NaN` for `k = 0`; `log_{2^k} (+∞) = ±∞` and `log_{2^k} 0 = ∓∞` by the sign of `k`.  `logBasePow2 x k` at the precision of `x`. `logBasePow2ApproxWith`, `logBasePow2RatApproxWith`, `logBasePow2P1ApproxWith` with an `LnConsts`; `logBasePow2PrecRoundCore A hA`, `logBasePow2PrecRoundWith c`/`logBasePow2With c`.

<a id="core-299"></a>
### `AzBigExpFloat/Equiv/LogBasePow2`, `AzBigExpFloat/Equiv/LogBasePow2Bracket`

`Spec.logBasePow2 k a = (Spec.log2 a).map (· * ↑(k⁻¹))`; **`logBasePow2PrecRound_eq_liftVal`** (`= liftVal (Spec.logBasePow2 k.toInt) x p mode` for `k ≠ 0`).  Bracket: `divBracketByInt_spec` (dividing a bracket of `L` by `k ≠ 0` with the exact float `|k|` and directed rounding, ends negated and swapped for `k < 0`, gives a bracket of `L / k`, strict for irrational `L / k`, of width `ε + 4 (|L| + ε) 2^-w`, from `log2Lower_spec`/`log2Upper_spec` with the constant divisor bracket `(|k|, |k|)`), instantiated as `logBasePow2Approx_spec` (width `logBasePow2Eps e |ln x| w`, `|log₂ x| ≤ 2 |ln x|`) and `logBasePow2RatApprox_spec` (width `logBasePow2RatEps`), with the certificates `logBasePow2Approx_isSome_exists`/`logBasePow2RatApprox_isSome_exists`. `logBasePow2ApproxWith_spec`, `logBasePow2RatApproxWith_spec`, `logBasePow2P1ApproxWith_spec` (+ certificates); `logBasePow2PrecRoundCore_eq_liftVal`, `logBasePow2PrecRoundWith_eq_liftVal`, `logBasePow2PrecRoundWith_eq_logBasePow2PrecRound`, `logBasePow2With_eq_logBasePow2`.

<a id="core-300"></a>
### `AzBigExpFloat/LogBasePow2P1`

**`log_{2^k} (1 + x)` for a float `x` and an integer `k ≠ 0`** (possibly negative): `logBasePow2P1PrecRound x k p mode = log₂ (1 + x) / k` correctly rounded, working precision from `p + 64 + leadingZeroBits e` as `lnP1`; `1 + x = 2^j` (`onePlusPow2Exponent?`) gives the rational `j/k` rounded once, otherwise the certified Ziv loop on `logBasePow2P1Approx` (the `lnP1` bracket as a `log₂` bracket, `divBracketByInt` by `k`).  Specials: `0 ↦ 0`, `+∞ ↦ ±∞` and `−1 ↦ ∓∞` by the sign of `k`, `NaN` below `−1` and for `k = 0`.  `logBasePow2P1 x k` at the precision of `x`. `logBasePow2P1Finite A hA`/`logBasePow2P1PrecRoundCore`, `logBasePow2P1PrecRoundWith c`/`logBasePow2P1With c`. `logBasePow2P1Finite A hA`/`logBasePow2P1PrecRoundCore`, `logBasePow2P1PrecRoundWith c`/`logBasePow2P1With c`.

<a id="core-301"></a>
### `AzBigExpFloat/Equiv/LogBasePow2P1`

**`logBasePow2P1PrecRound_eq_liftVal`** (`= liftVal (fun a => Spec.logBasePow2 k.toInt (a + 1)) x p mode` for `k ≠ 0`), through `logBasePow2P1Finite_eq`; the bracket `logBasePow2P1Approx_spec` (width `logBasePow2RatEps`, from `lnFloorBracket_spec`, `log2Quotients_spec` and `divBracketByInt_spec`) and certificate `logBasePow2P1Approx_isSome_exists` live in `Equiv/LogBasePow2Bracket`. `LogBasePow2P1ApproxFn`, `logBasePow2P1PrecRoundCore_eq_liftVal`, `logBasePow2P1PrecRoundWith_eq_liftVal`, `logBasePow2P1PrecRoundWith_eq_logBasePow2P1PrecRound`, `logBasePow2P1With_eq_logBasePow2P1`. `LogBasePow2P1ApproxFn`, `logBasePow2P1PrecRoundCore_eq_liftVal`, `logBasePow2P1PrecRoundWith_eq_liftVal`, `logBasePow2P1PrecRoundWith_eq_logBasePow2P1PrecRound`, `logBasePow2P1With_eq_logBasePow2P1`.

<a id="core-302"></a>
### `AzBigExpFloat/LogBasePow2Rat`

**`log_{2^k} q` for a rational `q` and an integer `k ≠ 0`** (possibly negative), returning an `AzBigExpFloat`: `logBasePow2RatPrecRound q k p mode = log₂ q / k` correctly rounded; a rational power of two (`AzRat.checkedLogBase2 q = some j`) gives the rational `j/k` rounded once (`ofAzRatRound`), otherwise the certified Ziv loop on `logBasePow2RatApprox` (the rational `log₂` bracket divided by `|k|`, `divBracketByInt`).  `NaN` for `k = 0` and `q < 0`; `log_{2^k} 0 = ∓∞` by the sign of `k`.  `logBasePow2Rat q k p` to nearest. `logBasePow2RatPrecRoundCore`, `logBasePow2RatPrecRoundWith c`/`logBasePow2RatWith c`. `logBasePow2RatPrecRoundCore`, `logBasePow2RatPrecRoundWith c`/`logBasePow2RatWith c`.

<a id="core-303"></a>
### `AzBigExpFloat/Equiv/LogBasePow2Rat`

**`logBasePow2RatPrecRound_eq`** (`= roundVal p mode (Spec.logBasePow2 k.toInt (toRat q))` for `k ≠ 0`), from `AzRat.checkedLogBase2_eq_some`/`toRat_of_isPowerOfTwo` for the exact branch and `logBasePow2RatApprox_spec` (width `logBasePow2RatEps`) for the Ziv branch. `logBasePow2RatPrecRoundCore_eq`, `logBasePow2RatPrecRoundWith_eq`, `logBasePow2RatPrecRoundWith_eq_logBasePow2RatPrecRound`, `logBasePow2RatWith_eq_logBasePow2Rat`. `logBasePow2RatPrecRoundCore_eq`, `logBasePow2RatPrecRoundWith_eq`, `logBasePow2RatPrecRoundWith_eq_logBasePow2RatPrecRound`, `logBasePow2RatWith_eq_logBasePow2Rat`.

<a id="core-304"></a>
### `AzBigExpFloat/Log2Rat`

**The base-2 logarithm of a rational**: `log2RatPrecRound q p mode`, `log2Rat q p`. A rational power of two (`AzRat.isPowerOfTwo`) gives the integer `powerOfTwoExponent q` exactly; otherwise `log₂ q` is irrational and the certified Ziv loop runs on `log2RatApprox` (the quotient of the `ln q` bracket from `⌊q⌋_w` by the `ln 2` bracket). `log₂ 0 = −∞`, negatives `NaN`. Tests: `AzBigExpFloat/Tests/Log2Rat`. `log2RatPrecRoundCore`, `log2RatPrecRoundWith c`/`log2RatWith c`.

<a id="core-305"></a>
### `AzBigExpFloat/Log2P1`

**`log₂ (1 + x)`** (C23 `log2P1`): `log2P1PrecRound x p mode`, `log2P1 x`. If `1 + x = 2^k` — `onePlusPow2Exponent?` (in `AzBigExpFloat/Log2Bracket`): floor and ceiling of `1 + x` at the starting precision coincide and the significand is a power of two — the integer `k` is returned exactly; otherwise `log₂ (1 + x)` is irrational and the certified Ziv loop runs on `log2P1Approx` (the `lnP1` bracket divided by the `ln 2` bracket), started at `p + 64 + leadingZeroBits e`. Special values as `lnP1`. Tests: `AzBigExpFloat/Tests/Log2P1`. `log2P1PrecRoundCore`, `log2P1PrecRoundWith c`/`log2P1With c` (the loop starts at `p + 64 + leadingZeroBits e`, so small `|x|` needs finer constants to profit). **Huge powers of two** `x = 2^K`: `log2P1Pow2Fast?` (`AzBigExpFloat/Log2Bracket`; `pow2P1Core`, `pow2P1Fast?`) rounds `(K + ε)/k`, `0 < ε ≤ 2^(1−K)`, by one test at `p + 72` bits (the Ziv loop would need `K` bits when `K/k` is a boundary); used by `log2P1`, `logBasePow2P1`, `logBaseP1` (power-of-two bases), `logBaseFloatP1`, `logBaseRatBaseP1`; `log2P1Pow2Fast?_eq`, `logb_two_one_add_zpow` in the Equiv.

<a id="core-306"></a>
### `AzBigExpFloat/Equiv/Log2P1`

`log2P1PrecRound_eq_liftVal : log2P1PrecRound x p mode = liftVal (fun a => Spec.log2 (a + 1)) x p mode` for `p ≠ 0` (through `log2P1_finite_eq`, the exact branch by `onePlusPow2Exponent?_some`, the loop by `irrational_logb_two_one_add_of_none`). `Log2P1ApproxFn`, `log2P1PrecRoundCore_eq_liftVal`, `log2P1PrecRoundWith_eq_liftVal`, `log2P1PrecRoundWith_eq_log2P1PrecRound`, `log2P1With_eq_log2P1`.

<a id="core-307"></a>
### `AzBigExpFloat/Rem`

**The remainder** (`%` on primitive floats, C's `fmod`): `remPrecRound x y p mode = x − y·trunc(x/y)` rounded once to `p` bits, with the comparison against the exact remainder; `x % y` to nearest at the larger precision.  The exact remainder is a float (`remExact`): `|x| < |y|` gives `x`, otherwise the significands are brought to the smaller exponent and reduced with one `AzNat` mod, shift-free when the dividend's exponent is far above the divisor's (`AzNat.shiftLeftMod a k n = (a·2^k) mod n` via `AzZMod` exponentiation).  `NaN` for a `NaN`, an infinite `x`, or a zero `y`; `x` for an infinite `y`; `zero` for a zero `x` or an exact zero remainder (the sign of `x` is not carried).

<a id="core-308"></a>
### `AzBigExpFloat/Equiv/Rem`

`Spec.rem a b = a − b·trunc(a/b)` with `trunc = round intSet .Down`; **`remPrecRound_eq_liftVal₂`** from `toVal_remExact`, the integer identity `rem_scaled` (`±X·2^c mod ±Y·2^c = ±(X mod Y)·2^c`, sign of the dividend, via `toInt_round_down_sign_div`), `AzNat.toNat_shiftLeftMod`, and `toInt_round_down_of_abs_lt_one` for `|x| < |y|`.

<a id="core-309"></a>
### `AzBigExpFloat/RoundToInteger`

**Rounding to an integer**: `roundToIntegerPrecRound x p mode : AzBigExpFloat × Ordering × Bool`, `x` rounded in `mode` to an integer representable at precision `p` in one step (`10.5` to nearest at 2 bits is `12`), with the comparison against `x` and whether `x` was an integer (`(.eq, true)` unchanged, `(.lt/.gt, true)` an integer rounded to fit, `(.lt/.gt, false)` a non-integer; `NaN`, `±∞`, zero unchanged with `.eq`, only zero an integer); `isInteger`; `roundToIntegerPrec`, `roundToIntegerRound`, `roundToInteger` (nearest, own precision).  Implementation: `setPrecRound` when the exponent is at least `p` or `x` is an integer, else the rounded shift `AzInt.shiftRightRound`.  `roundToIntegerThenPrecRound x irm p rm` is the composition of two roundings instead (MPFR's `mpfr_rint_*`): the exact integer rounding in `irm` (`roundToIntegerPrecRound` at the float's own precision, always exact), then `setPrecRound` in `rm`, with the comparison against the exact integer (`10.5 → 10 → 8` at 2 bits, where the single rounding gives `12`); `roundToIntegerThenPrec`.

<a id="core-310"></a>
### `AzBigExpFloat/Equiv/RoundToInteger`

**`roundToIntegerPrecRound_spec`**: for a float of value `v`, the result's value is `round (intPrecisionSet p) mode v` (the target of `Rounding/IntPrecision`), the `Ordering` is `compare` of that with `v`, and the `Bool` is `∃ n : ℤ, v = n` (`isInteger_finite`); the two branches are `val_round_intPrecision_large`/`_small`.  `toVal_roundToIntegerPrecRound_self` (at the float's own precision the result is exactly `round intSet irm v`) and **`roundToIntegerThenPrecRound_eq_liftE`** (`= liftE (Spec.rint irm)`, `Spec.rint irm v = (round intSet irm v).val` with `±∞` passing through).

<a id="core-311"></a>
### `AzBigExpFloat/AddMul`

**Fused multiply-add / multiply-subtract**: `addMulPrecRound x y z p mode` (`x + y·z`, one rounding) and `subMulPrecRound` (`x − y·z`), as an exact product (`exactMul y z = mulPrecRound y z (q_y + q_z) .Floor`, which loses nothing) followed by one `addPrecRound`/`subPrecRound`; `addMul`/`subMul` at the largest operand precision (`fusedPrecision`); `addMulFloat64`/`subMulFloat64`, the correctly rounded `Float` versions (IEEE `fma`) via `emulate₃`.

<a id="core-312"></a>
### `AzBigExpFloat/Equiv/AddMul`

`toVal_exactMul` (the product of two floats of precisions `q₁`, `q₂` is `k · 2^j` with `|k| < 2^(q₁+q₂)`, so `exactMul` is exact on every input, special values included; via `toVal_fst_roundVal`, rounding a value that is `NaN`, infinite, or already in `floatSet p` is the identity); `liftVal₃`, `Spec.addMul a b c = (Spec.mul b c).bind (Spec.add a)`, `Spec.subMul`; **`addMulPrecRound_eq_liftVal₃`**, **`subMulPrecRound_eq_liftVal₃`**; `toVal_addMulFloat64`/`toVal_subMulFloat64` (binary64 rounding of the exact `x ± y·z`).

<a id="core-313"></a>
### `AzBigExpFloat/AddMulRat`

**Fused multiply-add / multiply-subtract with a rational factor**: `addMulRatPrecRound x y z p mode` (`x + y·z` for floats `x`, `y` and a rational `z`, one rounding) and `subMulRatPrecRound`, via the common shape `fusedMulRat opF opR`: a finite `y` becomes a rational exactly (`toAzRat?`), `y·z` is exact in `AzRat`, and `addRatPrecRound`/`subRatPrecRound` does the one rounding; an infinite `y` gives `±∞` (`NaN` for `z = 0`) added with `addPrecRound`/`subPrecRound`.  `addMulRat`/`subMulRat` at the larger float precision; `addMulRatFloat64`/`subMulRatFloat64`, the correctly rounded `Float` versions via `emulate₂Rat`. Since 2026-11-16 a finite `y = ±m·2^k` is not converted to a rational: the operation runs on `x·2^(−k)` and `±m·z` and the result is shifted by `k` (`shift_roundVal_add/sub` in the `Equiv` file), so the cost is independent of the exponent of `y`.

<a id="core-314"></a>
### `AzBigExpFloat/Equiv/AddMulRat`

`fusedMulRat_eq` (if `opF = liftVal₂ opE` and `opR x q = liftVal (fun a => opE a q)` then `fusedMulRat opF opR = liftVal₂ (fun a b => (Spec.mul b z).bind (opE a))`), hence **`addMulRatPrecRound_eq_liftVal₂`** and **`subMulRatPrecRound_eq_liftVal₂`** with `Spec.addMul`/`Spec.subMul` at the rational `z`; `toVal_addMulRatFloat64`/`toVal_subMulRatFloat64` (binary64 rounding of the exact `x ± y·z`).

<a id="core-315"></a>
### `AzBigExpFloat/MulAddMul`

**Sums and differences of two products**: `mulAddMulPrecRound x y z w p mode` (`x·y + z·w`, one rounding) and `mulSubMulPrecRound` (`x·y − z·w`), as two exact products (`exactMul`) and one `addPrecRound`/`subPrecRound`; `mulAddMul`/`mulSubMul` at the largest operand precision; `mulAddMulFloat64`/`mulSubMulFloat64`, the correctly rounded `Float` versions via `emulate₄`.

<a id="core-316"></a>
### `AzBigExpFloat/Equiv/MulAddMul`

`liftVal₄`, `Spec.mulAddMul a b c d = (mul a b).bind fun ab => (mul c d).bind fun cd => add ab cd`, `Spec.mulSubMul`; **`mulAddMulPrecRound_eq_liftVal₄`**, **`mulSubMulPrecRound_eq_liftVal₄`** (from `toVal_exactMul` and the add/sub specs, with `bind_products` commuting the independent product binds); `toVal_mulAddMulFloat64`/`toVal_mulSubMulFloat64`.

<a id="core-317"></a>
### `AzBigExpFloat/MulAddMulRat`

**A product plus or minus a product with a rational factor**: `mulAddMulRatPrecRound x y z w p mode` (`x·y + z·w` for floats `x`, `y`, `z` and a rational `w`, one rounding) and `mulSubMulRatPrecRound`, as the exact product `exactMul x y` fed to `addMulRatPrecRound`/`subMulRatPrecRound`; `mulAddMulRat`/`mulSubMulRat` at the largest float precision; `mulAddMulRatFloat64`/`mulSubMulRatFloat64` via `emulate₃Rat`.

<a id="core-318"></a>
### `AzBigExpFloat/Float64Emulate`

**Correctly rounded `Float` functions through `AzBigExpFloat`** (the author's Malachite recipe for primitive floats): `toUnpackedTernary x o` is `toUnpacked x .Nearest` with the subnormal shift resolved by the ternary `o` (`AzInt.shiftRightNearestTernary`), so a 53-bit round-to-nearest result plus its ternary packs to the binary64 rounding of the *exact* value (no double-rounding error below `2^-1022`); `emulateFinish`, and the wrappers `emulate` / `emulate₂` / `emulate₃` / `emulate₄` / `emulate₂Rat` / `emulate₃Rat` / `emulateRat` / `emulateList` (`ofFloat64` in, 53-bit `.Nearest` computation, `emulateFinish` out); the emulated functions themselves live next to the operations they wrap (`sumFloat64` in `AzBigExpFloat/Sum`, `productFloat64` in `AzBigExpFloat/Product`).  Exact zeros become `+0.0` (`AzBigExpFloat` has one zero).

<a id="core-319"></a>
### `AzBigExpFloat/Equiv/Float64Emulate`

`roundBinary64 v` (IEEE 754 nearest-even to binary64 as an `EReal`: multiples of `2^-1074` below `2^-1022`, else the 53-bit rounding with `±∞` at or beyond `±2^1024`) and `roundBinary64Val` on specification values; **`toVal_emulateFinish_roundVal : (emulateFinish (roundVal 53 .Nearest w)).toModel.unpack.toVal = roundBinary64Val w`**, hence `toVal_emulate`/`toVal_emulate₂`/`toVal_emulate₃`/`toVal_emulate₄`/`toVal_emulate₂Rat`/`toVal_emulate₃Rat`/`toVal_emulateRat`/`toVal_emulateList` for any operation proven equal to a `liftVal`/`roundVal` (used by `toVal_sumFloat64` in `Equiv/Sum`).  Proof: `toUnpackedTernary_finite` (`NearestTernary` of the shifted value), normal range exact via the core significand, overflow via `toVal_finishUnpacked_overflow`, subnormal range via `toInt_round_nearest_of_ternary` with the 53-bit grid containing the subnormal grid and its midpoints (`abs_toInt_round_nearest_sub_le`).

<a id="core-320"></a>
### `AzNat/AtanhSplit`

Binary splitting (MCA §4.9.1), generic in the leaf: states `(T, B, Q)` representing `T/(B·Q)`, `splitMerge = (T₁B₂Q₂ + B₁T₂, B₁B₂, Q₁Q₂)`, `splitFuelOf leaf` (halving with fuel, sequential fallback `seqOf`), `splitOf` (fuel `n`). Instances: `atanh(1/q) = ∑ 1/((2k+1) q^(2k+1))`, the core of the `ln 2` constant (`atanhLeaf = (1, 2l+1, q²)`, `atanhSeq`/`atanhSplitFuel`/`atanhSplit`, `atanhNumDen q N = (q·T, B·Q)`), and `arctan(1/q)` by **pairs** of the alternating series, each pair positive (`atanLeaf = ((4l+3)q² − (4l+1), (4l+1)(4l+3), q⁴)`, `atanNumDen q N` = the first `2N` terms), the core of the `π` constant. Tests: `AzNat/Tests/AtanhSplit`.

<a id="core-321"></a>
### `AzNat/Equiv/AtanhSplit`

`SplitSeries` (a series `∑ a k/(b k · r^(k+1))`) and `SpecOf s l n (T,B,Q)` (`B = ∏ b(l+k)`, `Q = r^n`, `T/(BQ) = ` the range sum), preserved by the merge (`spec_splitMerge`: the second range carries `1/Q₁`), the sequential fallback and every fuel given a leaf that represents its term (`spec_seqOf`, `spec_splitFuelOf`, `spec_splitOf`); instances `atanhSeries` (`atanhNumDen_eq : num/den = ∑_{k<N} atanhTerm q k`, `atanhNumDen_den_pos`) and `atanSeries` (`atanNumDen_eq : num/den = ∑_{j<N} atanPair q j`, `atanNumDen_den_pos`).

<a id="core-322"></a>
### `AzNat/HypSplit`

**Binary splitting for hypergeometric series** `∑_k ∏_{j≤k} p(j)/q(j)` (MCA §4.9.1), generic in the leaf: states `(P, Q, T)` representing `T/Q`, `hypMerge = (P₁P₂, Q₁Q₂, T₁Q₂ + P₁T₂)`, `hypSplitFuel`/`hypSplit` (halving with fuel, sequential fallback `hypSeq`). Instances for Catalan's constant: `catalanLeaf` (`p(k) = k(2k−1)`, `q(k) = 2(2k+1)²`), `catalanNumDen N` (the fraction of `(3/8)∑_{k<N} 1/((2k+1)²C(2k,k))`), and, on the `(T, B, Q)` engine of `AtanhSplit`, `atanhSqrtThreeLeaf`, `atanhSqrtThreeNumDen N` (the fraction of `(1/4)∑_{k<N} 1/((2k+1)3^{k+1})`).

<a id="core-323"></a>
### `AzNat/ExpSplit`

Binary splitting (MCA §4.9.1) for the exponential series `exp(p/2^s) = ∑ (p/2^s)^m/m!`: states `(P, B, T)` with `P = p^n`, `B = ∏(l+i+1)`, `T/(B·2^(sn)) = ∑_{k<n} ∏_{i≤k} (p/2^s)/(l+i+1)`; `expLeaf = (p, l+1, p)`, `expMerge s n₂ = (P₁P₂, B₁B₂, (T₁B₂) <<< (s n₂) + P₁T₂)`, `expSplitFuel` (halving with fuel, sequential fallback `expSeq`), `expSplit`, `expNumDen p s N = (B <<< (sN) + T, B)` with `num/(den · 2^(sN)) = ∑_{m ≤ N} (p/2^s)^m/m!`. Tests: `AzNat/Tests/ExpSplit`.

<a id="core-324"></a>
### `AzNat/Equiv/ExpSplit`

`ExpSpec p s l n st` preserved by leaf, merge (`expSpec_merge`: the second range carries `(p/2^s)^{n₁}/B₁`, `prod_ratio`), sequential fallback and every fuel (`expSpec_splitFuel`, `expSpec_split`); `expNumDen_eq` (the partial sum `∑_{m ∈ range (N+1)} x^m/m!` via `expPartial_zero` and `Finset.prod_range_add_one_eq_factorial`) and `expNumDen_den_pos`.

<a id="core-325"></a>
### `AzNat/`

- Computable multi-limb natural numbers over `Array UInt64`. Three-way multiplication (schoolbook / Karatsuba / Toom-Cook 3, with configurable basecase thresholds) and matching three-way `square`.
- Division: schoolbook `divMod` (Möller–Granlund reciprocal steps from `UInt64/`, with single- and double-limb divisor fast paths) for one- and two-limb divisors, and for longer divisors the recursive divide-and-conquer division of MCA Algorithm 1.8 (`Div/Recursive`, products through the full multiplication ladder) falling back to schoolbook below `divDispatchThreshold` quotient limbs; `divModWith threshold` exposes the threshold (`divMod`/`div`/`mod` use the default), with `divModWith_toNat` for every threshold and `divModWith_eq_divMod` (threshold confirmed by the fixed-size `az_nat_div_cross` benchmark); integer square root with remainder (`sqrtRem`); proven perfect-square test (`isSquare`, mod-256 quadratic-residue filter on the low byte + `square (sqrt n) == n` fallback).
- Newton–Barrett division (`Div/Newton`: an approximate reciprocal by Newton's iteration, MCA Algorithm 3.5, then Barrett's quotient step, MCA Algorithm 2.5, block by block — `O(M(n))`) with the FFT-range tricks of MCA §3.4.1/§2.4.1 (`Mul/SSCached`: cached forward transforms, products in the Fermat ring) and with Mulders' short products below it (`Mul/ShortProduct`, MCA §3.3) is dispatched from `Div` for long quotients (`useNewtonDiv`: divisor `≥ 32768` limbs and dividend `≥ 2×`, `≥ 8192` and `≥ 3×`, `≥ 4096` and `≥ 4×`, or `≥ 1024` and `≥ 8×`, measured 2026-10-19 with `az_nat_div_newton`, 56–91 % of the classical time); the classical dispatcher is `Div/Classic`.
- Exponentiation `pow` (sliding-window) and `powBinary` (binary, for benchmarking), both using the fast `square`.
- GCD (`gcd`, dispatching on size): Euclid on `UInt64` for single limbs and the binary GCD (Stein's algorithm, `Gcd/Binary`, bulk trailing-zeros shifts) up to `halfBinaryGcdThreshold` bits, then the **half-binary GCD** (`Gcd/HalfBinary`, MCA §1.6.3: `binaryDivide`, `halfBinaryGcd` on `AzInt` with a two-word base case (`Word2` operands, `Int64` cofactors with a runtime magnitude check), and the driver `gcdHalfBinary` — quadratic word rounds (the LSB analogue of MCA's DoubleDigitGcd, ≈ 57 bits per round, each output by one fused `linCombShift` pass with the shift folded in, plus a short two's-complement fix-up for negative differences) up to `halfBinaryGcdQuadraticThreshold` bits, the subquadratic `k = n/2` recursion above).
- Rounded division and right shift (`divRound`, `shiftRightRound`) correct against the `Rounding/` spec.
- Bit-level toolkit (`testBit`/`setBit`/`clearBit`/`getBits`, `modPow2`, `lowMask`, `size`, `trailingZeros`, `isMultipleOfPow2`).
- Base-`b` string conversion and parsing (`toStringBase`/`parseBase`) via base-10¹⁹ limb digits (`DivMod10p19`, `LimbDigits`).
- Also provides a `ParsableElement` instance for use as an `AzVector` / `AzMatrix` coefficient type.
- The verified `CommSemiring` instance routes all its data through the fast operations: `npow` is the sliding-window power, `natCast` is the limb-level `AzNat.ofNat` (not the default unary cast), and `n • a` is one cast plus one multiplication (not `n` additions).
- **Montgomery reduction** (2026-11-24, `Montgomery.lean`, proofs `Equiv/Montgomery.lean`, arithmetic `Theory/Montgomery.lean`): `MontCtx.make m extra` precomputes, for an odd `m`, the limbs padded to an even count `ne`, `montNegInv` of the lowest limb (`−m⁻¹ mod 2^64`, five Newton steps), `R mod m` and `R² mod m` (`R = 2^(64 ne)`); `MontCtx.redc` computes `t R⁻¹ mod m` for `t < m R` on a `2 ne + 1`-limb buffer by `ne/2` passes (`redcStep`: two quotient limbs from the two lowest live limbs, one fused two-row `mulAdd2Limbs`, the carry added on top), then one conditional subtraction; `mul`, `sqr`, `toMont`, `fromMont` on top.
- Timed 2026-11-24 (`benchmark ecpp 1 "modmul:1"`, ns): the reduction 146 / 282 / 1650 / 4900 at 64 / 256 / 1024 / 2048 bits against 200–220 / 830 / 4220–4260 / 12 300 for `%`, about 1.3 multiplications; a Montgomery product 173–181 / 406 / 2806–2861 / 8895–8984 against 226–256 / 954–962 / 5390–5494 / 16 223–16 420 for multiply-then-`%`.

<a id="core-326"></a>
### `AzInt/`

Computable integers as a sign-magnitude pair `(sign : Bool, abs : AzNat)` with a canonical zero invariant (`abs = 0 → sign = true`). Includes conversions to/from all Lean fixed-width int/uint types and `AzNat`, comparison against `UInt64`/`Int64`/`AzNat`, a custom `compare` with derived `Ord`/`LE`/`LT`/`Max`/`Min`, full ring arithmetic (add/sub/mul over `AzNat` magnitudes), Euclidean division `edivMod`, shifts (`shiftLeft`/`shiftRight`) and rounded division/right-shift (`divRound`/`shiftRightRound`, correct against the `Rounding/` spec), parity tests, `pow2`, `lowMask`, `isPowerOfTwo`, exponentiation `pow` (sign rule over `AzNat`'s sliding-window power, also the `CommRing`'s `npow`), bit-size, trailing-zeros, parsing, `toString`, and a `ParsableElement` instance (so `AzInt` works as a coefficient type for `AzVector` / `AzMatrix` `parseStr`). The verified `CommRing` instance routes all its data through the fast operations: `NatCast`/`IntCast` are the limb-level `AzNat.ofNat`/`ofInt` (with `toInt_natCast`/`toInt_intCast`, not the default unary casts), and `n • z` / `i • z` are one cast plus one multiplication (not `n` additions).

<a id="core-327"></a>
### `AzInt/SweeneyHorner`

- **Sweeney's partial sum by a truncated backward recurrence**: `Z_N = 0`, `Z_k = (n/(k+1))((−1)^k/(k+1) + Z_{k+1})`, `S = Z₀`; with `Z = ν/δ` one step is the matrix `[[n(k+1), (−1)^k n], [0, (k+1)²]]` (no division).
- The matrices of consecutive indices are multiplied in machine words as long as the entries stay below `2^63` (`sweeneyFits`, on bit lengths; the signed entry kept as a difference of naturals), then applied to the long pair (`sweeneyFlush`: three single-limb products and one sum for several terms) — or first collected into a long block `SweeneyBlock` of `Lb` bits (`sweeneyPush`, `sweeneyApply`; `sweeneyHornerLoop₂`).
- `ν`, `δ` are cut back to `V` bits by whole limbs (`sweeneyTrim`) and the truncation error is carried as an exact radius: the state `(nm, dn, rn)` stands for every `Z` with `\|Z·dn − nm\| ≤ rn`.
- `sweeneyHorner n N V Lb`, `sweeneyHornerEncl` (`a/d ≤ S ≤ c/d`); `AzInt.mulNat` (`AzNat.mulNat` is in `AzNat/MulNat`).
- Proofs (`AzInt/Equiv/SweeneyHorner`): `sweeneyRatio`, `sweeneyPartial` (ratio and normalized sum of an index range, `sweeneyPartial_add`, `sweeneyPartial_zero`), `SweeneyRepr` (a block stands for an index range), `sweeneyRepr_single`, `SweeneyRepr.mul`, `SweeneyState.Encl`, `SweeneyState.Encl.apply`, `sweeneyTrim_encl`, `sweeneyHornerLoop_encl`, `sweeneyHornerLoop₂_encl`, **`sweeneyHorner_encl`**, **`sweeneyHornerEncl_spec`** — valid for every `V ≥ 1` and `Lb`; nothing is proven (or needed) about the width.
- Tests: `AzInt/Tests/SweeneyHorner`. (The exact signed binary splitting `AzInt/SignedSplit` that this replaced was deleted 2026-11-17.)

<a id="core-328"></a>
### `AzNat/LinComb`

`AzNat.linComb x y s t`: `x · s + y · t` for `Nat` coefficients, one fused pass over the limbs when both are below `2^63` (the pass `linCombLimbs` of the half-binary GCD) instead of two products and a sum; the step of the tangent-number table since 2026-11-20 (table 1.2–1.9× faster: 592 ms at `m = 837`, was 1030). `toNat_linComb` (`AzNat/Equiv/LinComb`).

<a id="core-329"></a>
### `AzNat/Combinatorics/TangentNumbers`

**Tangent numbers** `T_1, T_2, … = 1, 2, 16, 272, …` (`tan x = ∑ T_j x^(2j−1)/(2j−1)!`): `tangentNumbers m = #[T_1, …, T_m]` by Algorithm 4.3 of Brent–Zimmermann §4.7.2 (in place: `T_j ← (j−1)!`, then `T_j ← (j−k) T_{j−1} + (j−k+2) T_j` for `k = 2..m`, `j = k..m`; `tangentPassArr`, `tangentOuterArr`), `m²/2` steps of two small multiplications and an addition, `O(m³ log m)` bit operations. Proof (`AzNat/Equiv/Combinatorics/TangentNumbers`): `TangentRepr` (the array holds the row of the model `BZ.tangentOuter`), `size_tangentNumbers`, **`toNat_tangentNumbers`** (`= BZ.tangentNumber j` at index `j − 1`).

<a id="core-330"></a>
### `AzRat/Bernoulli`

**Bernoulli numbers** as exact rationals, `B_1 = −1/2` (Mathlib's `bernoulli`): `bernoulli n`, the table `bernoulliEvens m = #[B_2, …, B_{2m}]`, `bernoulliOfTangent j T = (−1)^(j−1)·2j·T/(4^(2j) − 2^(2j))` reduced (MCA (4.62)). Cost: the tangent table — 0.47 ms for `m = 50`, 15 ms for 200, 0.94 s for 800, 9.5 s for 1600 (compiled) — also for a single `B_n`. Proofs (`AzRat/Equiv/Bernoulli`): `toRat_bernoulliOfTangent`, **`toRat_bernoulli`** (`= _root_.bernoulli n`), `size_bernoulliEvens`, **`toRat_bernoulliEvens`**. Tests: `AzRat/Tests/Bernoulli`. Benchmark: `az_rat_bernoulli`.

<a id="core-331"></a>
### `AzInt/SinCosSplit`

**Binary splitting for the sine and cosine series at a dyadic rational** (MCA §4.9.1, step 5 of Algorithm 4.4): for `y² = d₂/2^s`, states `(P, B, T)` with `P = (−d₂)^n`, `B = ∏ (2k+1+o)(2k+2+o)` (`altDen`; offset `o = 0` cosine, `o = 1` sine) and `T/(B 2^(sn))` the range sum; `altMerge = (P₁P₂, B₁B₂, (T₁B₂)·2^(s n₂) + P₁T₂)` (the power of two is a shift, the sign is carried by `P`, `T : AzInt`), `altLeaf`, `altSeq`, `altSplitFuel`, `altSplit`.

<a id="core-332"></a>
### `AzRat/`

- Computable rationals in lowest terms: a `(sign : Bool, num : AzNat, den : AzNat)` with proofs `den ≠ 0`, `num = 0 → sign = true` (canonical zero), and `AzNat.coprime num den` (reduced).
- Computable conversions `toRat`/`ofRat` to/from `ℚ` (`toRat` builds the `ℚ` directly via `Rat.mk'`, the AzRat invariants being exactly `Rat.mk'`'s nonzero-denominator and coprimality requirements via `AzNat.coprime_iff`) with round-trip equivalence both ways (`toRat_ofRat`, `ofRat_toRat`, axiom-clean).
- Conversions `AzNat.toAzRat` (`n` as `n/1`), `AzInt.toAzRat` (`z` as `|z|/1` with `z`'s sign), and every primitive `UIntN`/`IntN`/`USize`/`ISize` (`.toAzRat`, delegating through `.toAzInt`) with correctness (`toRat_toAzRat`, `toRat_toAzRat_int`, and per-primitive `*.toRat_toAzRat` agreeing with `toNat`/`toInt` casts into `ℚ`).
- Pair constructors `ofAzNats`/`ofAzInts` (via the shared sign-aware core `ofSignAzNats`): reduce by a single `AzNat.gcd`, canonicalize zero, and map a zero denominator to `0` (the `mkRat` convention); correctness `toRat_ofAzNats`/`toRat_ofAzInts` (`= n / d` as field division in `ℚ`, no nonzero hypotheses needed).
- Canonical zero `0 : AzRat` and one `1 : AzRat` (`OfNat`/`Zero`/`One`/`Inhabited` instances mirroring `AzNat`/`AzInt`, with `toRat_zero`/`toRat_one`/`default_eq_zero` and the `ofRat_zero`/`ofRat_one` converses).
- String rendering `toChars`/`toString` (`"0"`, `"4"`, `"1/3"`, `"-1/3"`: sign on the numerator, no `"/den"` suffix for integers) and permissive parsing `parse` (unreduced fractions reduce, `"5/0" ↦ 0` per the `mkRat` convention; negative denominators and `"-0"` rejected), with the round-trip `parse_toString : parse (toString q) = some q`.
- Unary operations `neg` (the `Neg` instance), `abs`, and `inv` (the `Inv` instance, `0⁻¹ = 0`) — all sign/field-level with no limb arithmetic (`inv` swaps `num`/`den`, which preserves coprimality) — with correctness in both directions (`toRat_neg`/`toRat_abs`/`toRat_inv` and `ofRat_neg`/`ofRat_abs`/`ofRat_inv`).
- Multiplication (`Mul` instance) with **cross-gcd reduction**: exactly two `AzNat.gcd` calls on the cross pairs `(num x, den y)`/`(den x, num y)`, after which the product of the reduced parts is already in lowest terms (`coprime_cross_mul`) — no gcd of the products is ever computed; correctness `toRat_mul`/`ofRat_mul`.
- Division (`Div` instance, `x / 0 = 0`) duplicates the multiplication algorithm with the divisor's `num`/`den` roles swapped — no intermediate `y⁻¹` is allocated, yet `div_eq_mul_inv : x / y = x * y⁻¹` holds *structurally*; correctness `toRat_div`/`ofRat_div`.
- Shifts `<<<`/`>>>` (`HShiftLeft`/`HShiftRight` instances) scale by `2^n` with **no gcd at all**: the shift splits at `k = min n v₂(·)` (read off by `AzNat.trailingZeros`) into an exact limb shift on one component and a pure shift on the other (`coprime_shift`); correctness `toRat_shiftLeft`/`toRat_shiftRight` + `ofRat` converses.
- Addition (`Add` instance) with **cross-denominator gcd splitting**: `g = gcd(b,d)`; if `g = 1` the sum `(ad+bc)/(bd)` needs no reduction at all; otherwise the small numerator `t = a·d' + b'·c` over `g·b'·d'` is automatically coprime to `b'` and `d'`, so only `g₂ = gcd(t, g)` (small arguments) remains to divide out — signs via `combineSigned` (magnitude compare, cancellation to canonical zero); correctness `toRat_add`/`ofRat_add`.
- Subtraction (`Sub` instance) duplicates the addition algorithm with the subtrahend's sign flipped inline — no intermediate `-y` is allocated, yet `sub_eq_add_neg : x - y = x + (-y)` holds *structurally*; correctness `toRat_sub`/`ofRat_sub`.
- Exponentiation `pow`/`zpow` with **no reduction at all**: numerator and denominator are powered separately by `AzNat`'s sliding-window power (coprimes stay coprime under powers), the sign rule is `AzInt.pow`'s, and a negative exponent runs the same powers with the num/den roles swapped (the reciprocal of a reduced fraction is the swap, `0^-k = 0`) — installed as the `Field`'s `npow`/`zpow`, so `q ^ (n : ℕ)` and `q ^ (z : ℤ)` are `O(log n)` multiplications and `q.pow n = q ^ n` definitionally; correctness `toRat_pow`/`toRat_zpow` + `ofRat` converses.
- Rounding `AzRat.round q mode : AzInt × Ordering` (signed numerator over denominator via `AzInt.divRound`, accepting a `RoundingMode`; the `Ordering` records how the result compares to `toRat q`) with correctness `toInt_round` (value agrees with abstract `RoundingTarget.round intSet mode (toRat q)`) and `snd_round` (ordering tag = `compare` of rounded value vs `toRat q`).
- Base-2 logarithm `floorLogBase2Abs`/`ceilingLogBase2Abs : AzRat → ℤ` (limb-level via `AzNat.size` + `AzNat.normalizedCompare`, no GMP-backed `Nat.log2`) with correctness `floorLogBase2Abs_eq`/`ceilingLogBase2Abs_eq` (`= ⌊/⌈logb 2 |toRat q|⌋/⌉`, axiom-clean).
- Fast comparison `AzRat.cmp x y : Ordering` (staged, limb-level: sign → `|·|` vs 1 → num/den magnitudes → `floorLogBase2Abs` → cross-multiply, via `AzNat.compare`/`AzNat` mul) with correctness `cmp_eq_compare : cmp x y = compare (toRat x) (toRat y)`, backing the derived `Ord`/`LE`/`LT`/`Max`/`Min` instances and the verified `LinearOrder AzRat` (with `compare = cmp`, so deciding an inequality never computes in `ℚ`).
- Algebraic instances (`Instances.lean`): computable casts `NatCast`/`IntCast` (limb-level via `AzNat.ofNat`/`AzInt.ofInt` + `toAzRat`) and `RatCast`/`NNRatCast` (= `ofRat`) with `toRat_natCast`/`toRat_intCast`/`toRat_ratCast`, plus verified `Field` and `IsStrictOrderedRing` instances (every law transported from `ℚ` through `toRat`; all data fields are the existing verified operations — including `npow`/`zpow` = `pow`/`zpow` and `n • q` / `z • q` / `q • r` as one cast plus one multiplication — so no diamonds and no `O(n)` recursor defaults) — together with the `LinearOrder` this is the complete linearly-ordered-field API, and Mathlib's lattice `\|·\|` agrees with the constant-time `AzRat.abs` (`abs_eq`, oriented so `simp` normalizes to the `\|·\|` notation; `toRat_abs'`/`ofRat_abs'` restate the commutation facts in that normal form).
- `ParsableElement` and `ParsableCoeff` instances (both routing through the limb-level `toChars`/`parse`, with the proven char-set facts `mem_toChars_digit_or_dash_or_slash` etc.), so `AzRat` works as an entry type for `AzVector`/`AzMatrix` and as a coefficient type for `AzPolynomial`/`AzMvPolynomial` string conversion — e.g. `"[1/2, -1/3; 0, 2]"` parses as an `AzMatrix AzRat 2 2` and `"3/2*x^2-1/3*x+5"` as an `AzPolynomial AzRat`, both round-tripping.
- Scientific-notation output `toSci` (`Sci/`, `AzRat/ToSci.lean`), a port of the author's own Malachite `Rational::to_sci`: `SciOptions` (base `2`–`36`, rounding mode, `complete` / `precision p` / `scale s`, formatting flags) → `toSciNumber : AzRat → SciOptions → Option SciNumber` (sign, base, digits, scale; all the arithmetic: `floorLogBaseAbs`, `lengthAfterPoint`, one signed division) → `SciNumber.toString` (digits only); `toSciExact` is Malachite's `Exact` mode as a predicate.
- The inverse `fromSci` (`AzRat/FromSci.lean`, the author's `Rational::from_sci_string`) parses the notation in any base `2`–`36`: an optional exponent suffix (`e`/`E` for bases below `15`, a signed exponent after `e`/`E` from base `15` on, where `e` is a digit), at most one point, an optional sign and base-`b` digits, with the exponent confined to the `i64` range as in Malachite; `fromSci "123.4" = some 617/5`.
- `Pow2`: `isPowerOfTwo q` (positive, numerator and denominator powers of two — reduced, so `q = 2^k`) and `powerOfTwoExponent q = size num − size den` (`isPowerOfTwo_iff`; the value lemma `toRat_of_isPowerOfTwo` lives in `AzBigExpFloat/Equiv/Log2Bracket`); tests `AzRat/Tests/Pow2`.

<a id="core-333"></a>
### `AzBigExpFloat/`

- Arbitrary-precision binary floating point, representation after the author's Malachite `Float` (algorithms are not from Malachite, which is MPFR-derived; see `docs/azfloat_plan.md`): constructors `nan`, `infinity sign`, `zero` (no negative zero: with an unbounded exponent nothing underflows) and `finite sign exponent precision significand`, where the exponent is an `AzInt` (no minimum or maximum, no overflow or underflow), the precision a `Nat`, and the significand is **left-aligned** at a limb boundary (`FiniteValid`: bit length `alignedBits p = 64·⌈p/64⌉`, low `alignedBits p − p` bits zero); value `± m · 2^(e − m.size)`, so `2^(e−1) ≤ |x| < 2^e`.
- The smart constructor `mkFinite` left-aligns any significand of at most the requested precision (establishing the invariant once); classification (`isNaN`/`isInfinite`/`isZero`/`isFinite`/`isNormal`/`isPositive`/`isNegative`), accessors (`sign?`/`exponent?`/`precision?`/`significand?`), `neg`/`abs`, constants (`powerOf2`, `one`, `two`, `oneHalf`).
- Conversions: `ofAzNat`/`ofAzInt` (exact), `ofAzRatRound q p mode : AzBigExpFloat × Ordering` (first principles: the `p`-bit significand is the integer rounding of `q · 2^(p−1−⌊log₂\|q\|⌋)`, one signed division, with a carry to `2^p` halved) and `ofAzRat` (nearest), `toAzRat?` (exact value of a finite float).
- Precision changes (`Precision.lean`): `setPrecRound x p mode : AzBigExpFloat × Ordering` (raising is exact, lowering is one signed `shiftRightRound` of the padding-free significand with the carry to `2^p` halved), `setPrec` (nearest), `ulp?` (`2^(exponent − precision)` at precision 1).
- Comparison (`Compare.lean`): `partialCompare : AzBigExpFloat → AzBigExpFloat → Option Ordering` (`none` iff a `NaN` is involved), `maxOf`/`minOf` (the larger/smaller of two floats by value; exponents first, then the left-aligned significands padded with whole zero limbs), and the Boolean `eqIEEE`/`lt`/`le`/`gt`/`ge` (all `false` on `NaN`; `=` stays structural and sees the precision).
- Shifts (`Shift.lean`): `shiftLeft`/`shiftRight` by an `AzInt` (notations `<<<`/`>>>`, also with a `Nat`) only move the exponent — exact, no rounding, no precision change, specials fixed.
- Debug format (`HexString.lean`), the author's Malachite `{:#x}` of a `ComparableFloat`: `toHexString` writes the exact value in hexadecimal with `#precision` (`0x1.0#1`, `0x0.8#5`, `-0x1.8#2`, `0xff.0#8`, `0x0.0050df15a4acf314#53`, `0x6.f70E+25#13`, `0x1.0E-250000000#1`; specials `NaN`, `Infinity`, `-Infinity`, `0x0.0`), with scientific layout when the hexadecimal exponent is `≤ −6` or exceeds the digit count, and `ofHexString` reads it back (strict: exactly the writer's language, either digit case).
- Decimal output (`ToString.lean`, the `ToString` instance): `toDecimalString` prints the **shortest round-tripping decimal** — the smallest `p` such that the exact value rounded to nearest at `p` significant decimal digits (`AzRat.toSci`) converts back to the float at its precision, found below the bound `⌈P·log₁₀ 2⌉ + 2` by galloping down from it and bisecting the last step (`searchLeastFromTop`, `searchLeast`, `expandUntil`), two or three probes in the usual case; each probe rounds the unreduced fraction `mantissa / 10^scale` with `ofFractionRound` instead of building a reduced `AzRat`, whose gcd dominated the cost; lossy by design, with the `.0` convention and `toSci`'s exponent layout (`1.0`, `0.5`, `0.3333333333333333`, `1.2676506002282294e30`, `8.0e-6`).
- `toDecimalAt x p` renders at a given `p`; `SciNumber.toAzRat` is the computable value of a `SciNumber`.
- Decimal input (`OfString.lean`): `ofDecimalStringRound s p mode` reads `AzRat.fromSci`'s language with an exponent of any size (`parseSciBig`) plus `NaN`/`Infinity`/`-Infinity`, and rounds `± n · 10^e` with `ofSciRound` (`OfSci.lean`): the exact rational (`ofAzRatRound`) when `|e|` is at most `sciExactExponent n p` (`max (p + bits of n) (2048 + 3 p)` since 2026-12-13, was `16384 + 32 p`: the certificate's bound and the measured crossover, benchmark `az_float_of_sci`), otherwise the certified Ziv loop on `sciApprox` (`SciBracket.lean`), which never forms `10^|e|` and needs no fuel; `ofDecimalString` rounds to nearest.
- Output with options (`Sci.lean`): `toSci x o`/`toSciNumber` render the exact value with `AzRat.toSci`'s `SciOptions`.
- Literals (`Literals.lean`): `OfNat` (exact), `OfScientific` (nearest at `literalPrecision = 53`), `Repr` (the exact hexadecimal debug format).
- Lean's `Float` (`Float64.lean`): `ofFloat64` (exact, through the model's unpacked form) and `toFloat64 x mode` (53-bit rounding in the normal range, multiples of `2^-1074` below it, IEEE overflow by mode), assembled from `toUnpacked`/`finishUnpacked` and the model's `pack`.
- Lean's `Float32` (`Float32.lean`): `ofFloat32` (exact, precision 24) and `toFloat32 x mode` (24-bit rounding in the normal range, multiples of `2^-149` below it, IEEE overflow by mode), the binary32 port of the above (`toUnpacked32`, `finishUnpacked32`).
- Arithmetic, one module per operation as for `AzInt` — `RoundScaled.lean` (shared primitives `roundScaled`, `normalizeCarry`, `roundFromFloor`, `combinedPrecision`), `Add.lean`, `Mul.lean`, `Div.lean`, `Sqrt.lean`, `Rsqrt.lean` (MCA §3.2–3.5 reorganized): `addPrecRound x y p mode : AzBigExpFloat × Ordering` and `subPrecRound` round the exact sum or difference once — `roundScaled` rounds an exact `±S · 2^w`; operands within `T + 1 = max(p_B, p) + 1` exponents of each other are combined exactly on the common scale (cancellation included), farther ones through the representative `8B ± 2^(e_B − T − 3)`, which rounds the same way as `B ± C` in every mode; `∞ + (−∞)` is `NaN`, a zero operand re-rounds the other.
- `Add`/`Sub` instances round to nearest at the larger operand precision. `mulPrecRound` multiplies the two cores in full and rounds once (MCA Algorithm FPmultiply, no truncation), `sqrPrecRound` squares with `AzNat.square`; `0 · (±∞)` is `NaN`; `Mul` instance and `sqr`.
- `divPrecRound` (MCA §3.4.2) shifts the dividend's core so the integer quotient has exactly `p` bits (one comparison of the aligned significands picks the shift), takes one `AzInt.divRound`, whose remainder decides the rounding and the comparison tag, and normalizes a carry with `normalizeCarry`; `∞ / ∞` and `0 / 0` are `NaN`, `x / 0 = ±∞` by the sign of `x`; `Div` instance.
- `sqrtPrecRound` (MCA §3.5 FPSqrt plus a nearest mode): scales the core so the integer square root `AzNat.sqrtRem` has exactly `p` bits, decides exactness from the remainder and the shifted-out bits and the midpoint from the exact comparison of `4M` with `(2s+1)²`, and rounds with the generic `roundFromFloor`; negatives give `NaN`, `√∞ = ∞`; `sqrt`.
- `sqrtRatPrecRound q p mode` (square root of an `AzRat` as a float, with the comparison tag): `e = ⌊log₂ (n/d)⌋` from the sizes and one normalized comparison, an even shift `2k` with `k = p − 1 − ⌊e/2⌋` applied to `n` or `d` so that `√(A/D) ∈ [2^(p−1), 2^p)`, floor = `AzNat.sqrt (A / D)` (one division, no reduction, since `⌊√⌊x⌋⌋ = ⌊√x⌋`), exactness `s²·D = A` and midpoint `4A ⋚ (2s+1)²·D` both by `AzNat.compareProduct`, then `roundFromFloor` and `normalizeCarry`; negatives give `NaN`. `rsqrtRatPrecRound q p mode`: the same core on the reciprocal fraction (`1/√(n/d) = √(d/n)` exactly), `0 ↦ +∞`. `rsqrtPrecRound` (MCA §3.5.1 by the same exact-integer method, with the scaling chosen by the exponent's parity and the power-of-two boundary case): `1/√x` correctly rounded, `0 ↦ +∞`, `+∞ ↦ 0`; `rsqrt`. `ofFractionRound s num den p mode` rounds an unreduced fraction with the same machinery (no gcd; used by the decimal round-trip test). **Mixed operations with `AzRat` by Ziv's strategy** (`Ziv.lean`, MCA §3.1.10 and Algorithm 3.1): `zivLoop approx p mode fuel w` brackets the exact result `v` at a working precision `w` between two exact values `l ≤ v ≤ h`, with `h = l` whenever the approximation is exact; the ends are not materialized but given by their rounding procedures (`Roundable`: the correct rounding at any precision in any mode, which the exact operations of the library provide cheaply in every regime). `roundingPossible` is MCA's RoundingPossible in bracket form — rounding is determined when no boundary (no float of precision `p + 1`, which covers the floats of precision `p` and the midpoints) lies in `(l, h]`, i.e. when the two ends have the same `(p + 1)`-bit truncation, the result being the rounding of `h` — and otherwise `w` doubles.
- The fuel is proven sufficient for each operation, so there is no exact fallback (`zivGuardBits = 64`; `zivFuel W`, the bit length of `W`, is the number of doublings reaching the working precision `W`; `truncError` is the one-ulp error of a truncation, `0` if exact, so that a truncation plus its error is the next float up).
- `AddSubRat.lean`: `addRatPrecRound x q p mode` (`x + q` correctly rounded; at working precision `w` the bracket is `x + lo ≤ x + q ≤ x + hi` with `lo` the `w`-bit truncation of `q` — the only division — and `hi` the next float up, both ends rounded by `addPrecRound`; the first working precision `zivStart` is `p + 64`, or the numerator's bit length for a dyadic `q`, which is then exact at once; the fuel `addRatFuel` reaches the working precision `p + |num| + 2|den| + |m| + |e| + 2`, from which rounding is always possible), `subRatPrecRound` (`x − q`), `ratSubPrecRound` (`q − x`); the `+`/`−` instances between an `AzBigExpFloat` and an `AzRat` round to nearest at the float's precision (`ratOpPrecision`: `1` for a special float, as `combinedPrecision` does — so `zero + 1/3 = 1/4`).
- `MulRat.lean` and `DivRat.lean`: for a product or a quotient the exponent of `x` factors out as a pure shift — `x · q = ±(m · num / den) · 2^(e − |m|)`, `x / q = ±(m · den / num) · 2^(e − |m|)`, `q / x = ±(num / (den · m)) · 2^(|m| − e)` — so `mulRatPrecRound`, `divRatPrecRound` (`x / q`) and `ratDivPrecRound` (`q / x`) are one `ofFractionRound` of the small unreduced fraction (a single division, no gcd) followed by an exact shift, with no approximation loop (Ziv is needed only for sums, whose exact value involves the exponent); special values follow `Spec.mul`/`Spec.div`; `*` and `/` instances at the float's precision.
- **Constants** (`Constants.lean`, after the author's Malachite `Float` constants): functions of a destination precision and a rounding mode returning the correctly rounded constant and its comparison tag — the quadratic irrationals `sqrt2PrecRound`, `sqrt3PrecRound`, `sqrt5PrecRound` (square roots of exact floats), `cbrt2PrecRound` (`∛2`, the cube root of the exact float `two`), `sqrt2Over2PrecRound`, `sqrt3Over3PrecRound`, `sqrt5Over5PrecRound` (`√n/n = 1/√n`, reciprocal square roots), and the golden ratio `phiPrecRound` (`φ = (1 + √5)/2`, through Ziv's loop with the bracket `(1 + l)/2 ≤ φ ≤ (1 + h)/2` from a truncation `l ≤ √5 ≤ h` and its successor, both ends exact floats plus one half; rounding is always possible from working precision `2p + 6` since `φ` is irrational and at distance at least `2^(−2p−4)` from every boundary), each with a nearest-rounding companion (`sqrt2 p`, …, `phi p`).
- The Prouhet–Thue–Morse constant (`ProuhetThueMorse.lean`, one of Malachite's just-for-fun constants): `τ = Σ tₙ/2^(n+1) = 0.0110100110010110…₂ ≈ 0.4124540336` with `tₙ` the Thue–Morse sequence (`prouhetThueMorseSeq`, the parity of the number of ones in `n`); its binary expansion *is* the sequence, and `t (64j + l) = t j xor t l`, so the first `64N` bits form an `AzNat` whose limbs take only two values, the word `0x6996966996696996` and its complement (`prouhetThueMorseLimb`, `prouhetThueMorseLimbs`); `prouhetThueMorsePrecRound p mode` extracts the first `p + 1` significant bits and rounds with `roundFromFloor`, the truncation being never exact and the value never a midpoint since the sequence is not eventually constant; `prouhetThueMorse p` rounds to nearest.
- The prime constant (`PrimeConstant.lean`): `ρ = Σ_{n prime} 2^(−n) = 0.011010100010100010…₂ ≈ 0.4146825099`, whose bit `n` is `1` iff `n` is prime; the first `64 N` bits are the prime sieve up to `64 N` (`primeSieve`, the existing bitmap sieve) read backwards, assembled word by word from its `testBit`s (`wordOfBits`, `primeConstantLimbs`), and `primeConstantPrecRound p mode` rounds like the Prouhet–Thue–Morse constant (never exact, never a midpoint, since there are infinitely many primes and composites); `primeConstant p` rounds to nearest.
- **Sums of lists** (`Sum.lean`, first principles): `sumPrecRound xs p mode : AzBigExpFloat × Ordering` rounds the exact sum of a list once — `NaN` for a `NaN` term or infinities of both signs, the infinity for one sign; otherwise the terms within `W = p + ⌈log₂ n⌉ + 3 + 64` exponents of the largest are summed exactly (`exactAdd`/`exactSum` at a precision holding the whole sum, `exactSumPrec`), the rest `R` is bounded by `T = 2^(e_max(R) + ⌈log₂ |R|⌉)` (`tailBound`); a window sum below `2^(p+4) T` has cancelled and replaces its terms (a shorter list, so the fuel is the length); otherwise the bracket `(S₁ − T, S₁ + T)`, with its ends rounded outward at precision `W` by `addPrecRound`, is handed to `roundingPossible`, and when a boundary lies inside — exactly one `(p + 1)`-bit float `b`, the truncation of the upper end, since the bracket is narrower than their spacing — the sign of the exact `(S₁ − b) + ΣR` (`signSum`, the same windowing) picks `b` or the midpoint of the half-bracket, which rounds like the sum.
- **Products of lists** (`Product.lean`): `productPrecRound xs p mode : AzBigExpFloat × Ordering` rounds the exact product once — `NaN` for a `NaN` factor or a zero with an infinity, the infinity with the sign of the product (`productSign`, the parity of the negative factors), zero for a zero; a finite nonzero product is formed exactly, since the value of a finite float is `±core · 2^scale` (`coreParts`): a balanced product tree of the cores (`AzNat.product`), a sum of the scales, and one `roundScaled`.
- The empty product is `1`.

<a id="core-334"></a>
### `ExhaustiveGenerator/`

- The `Azurite.ExhaustiveGenerator T` typeclass (a Lean port of Malachite's `exhaustive_*` iterators): a generator `gen : ℕ → Option T` bundled with the headline field `occurs_exactly_once : ∀ t, ∃! n, gen n = some t` — every value occurs at exactly one position.
- The `Option` codomain lets a generator be **infinite** (always `some`) or **finite** (eventually `none`, e.g. `UInt8` stops after `2^8` values).
- Two `@[reducible]` builders factor the proofs: `ExhaustiveGenerator.ofBijective (f : ℕ → T) (hf : Function.Bijective f)` (infinite, `gen n = some (f n)`, reuses existing bijectivity proofs) and `ExhaustiveGenerator.ofBoundedBij (card) (f) (hinj) (hsurj)` (finite, `gen n = if n < card then some (f n) else none`).
- The `ExhaustiveGenerator.firstN T n` helper (`(List.range n).filterMap gen`) previews the first `n` values, recovering the whole finite enumeration when `card ≤ n`.
- Instances (each named `<name>Gen`): `naturalsGen : ExhaustiveGenerator AzNat` (`0,1,2,…`, `f = AzNat.ofNat`, `naturals_bijective` from the `AzNat.toNat_ofNat`/`ofNat_toNat` round-trips).
- `PositiveNaturals` — `positiveNaturalsGen : ExhaustiveGenerator {n : AzNat // 0 < n}` (`1,2,3,…`, `ofNat_succ_pos` via the `AzNat.lt_iff_toNat_lt` bridge, surjectivity via `Nat.sub_add_cancel`).
- `Integers` — three half-line generators `positiveIntegersGen`/`nonnegativeIntegersGen`/`negativeIntegersGen` (subtypes `{z // 0 < z}`/`{z // 0 ≤ z}`/`{z // z < 0}`) plus the two zig-zag generators `integersGen : ExhaustiveGenerator AzInt` (`0,1,-1,2,-2,…`, the full type incl. `0`) and `nonzeroIntegersGen : ExhaustiveGenerator {z // z ≠ 0}` (`1,-1,2,-2,…`) — all on `AzInt.ofInt` with bijectivity from the `AzInt.toInt_ofInt`/`ofInt_toInt` round-trips and `AzInt.lt_iff_toInt_lt`/`le_iff_toInt_le` bridges (`split_ifs <;> omega` on parity for the zig-zags, `by_cases`/`omega` over `Int.toNat` for the surjective witnesses).
- `Unsigneds` — the FINITE generators `uint8Gen`/`uint16Gen`/`uint32Gen`/`uint64Gen` (Malachite `exhaustive_unsigneds`), each `ofBoundedBij (2^width) UIntXX.ofNat` with `hinj` from `UIntXX.toNat_ofNat'` and `hsurj` witness `t.toNat` via `UIntXX.toNat_lt`/`UIntXX.ofNat_toNat`; e.g. `firstN UInt8 300` has length `256` (stops at cardinality, demonstrating the finite path).
- The dependent `ExhaustiveGenerator.ofBoundedBijOn` builder (value `f n h` may use the in-range proof `h : n < card`) powers the FINITE monotone half-line generators over the fixed-width integers: `Signeds` (Malachite `exhaustive_natural_signeds`/`negative_signeds`/`positive_signeds`) has `nonnegative`/`negative`/`positive` × `Int8/16/32/64` (12 instances: `nonnegativeInt8Gen`…`positiveInt64Gen`, subtypes `{x // 0 ≤ x}`/`{x // x < 0}`/`{x // 0 < x}`, cards `2^(w-1)`/`2^(w-1)`/`2^(w-1)-1`), and `Unsigneds` adds `positiveUInt8Gen`…`positiveUInt64Gen` (`{x // 0 < x}`, card `2^w-1`).
- Three generic `positiveSignedGen`/`nonnegativeSignedGen`/`negativeSignedGen` builders (plus `positiveUnsignedGen`) do each proof once over an abstract `T` given its `toInt`/`ofInt` (or `toNat`/`ofNat`), an in-range round-trip `canon` (per width: `IntX.toInt_ofInt`'s `bmod` reduced by `Int.bmod_eq_of_le`; `UIntX.toNat_ofNat'`'s `%` by `Nat.mod_eq_of_lt`), range bounds `IntX.toInt_lt`/`le_toInt` (`UIntX.toNat_lt`), and the order↔`toInt`/`toNat` bridge `IntX.lt_iff_toInt_lt`/`le_iff_toInt_le` (`UIntX.lt_iff_toNat_lt`); each width is a one-line application.
- `Signeds` also has the two ZIG-ZAG signed generators (Malachite `exhaustive_signeds`/`nonzero_signeds`): `int8Gen`…`int64Gen : ExhaustiveGenerator IntX` (`0,1,-1,2,-2,…,MAX,-MAX,MIN`, full type) and `nonzeroInt8Gen`…`nonzeroInt64Gen : ExhaustiveGenerator {x // x ≠ 0}` (`1,-1,2,-2,…,MAX,-MAX,MIN`), built by the generic `zigZagSignedGen`/`zigZagNonzeroSignedGen`.
- These handle the ASYMMETRIC signed range `[-2^(w-1), 2^(w-1)-1]` (one extra negative): the symmetric zig-zag covers `[-MAX, MAX]` and `MIN = IntX.minValue` lands alone at the final index (via `IntX.toInt_minValue = -2^(w-1)`); injectivity/surjectivity reduce to `ℤ` through a `key` bridge (`toInt` of the finite value = the intended `ℤ`) then `split_ifs <;> omega`, the `MIN`-branch disjoint from the zig-zag branch since `MIN < -MAX`.
- `Count` proves how many elements each generator produces (from `occurs_exactly_once`, the count is `|T|`): the 7 infinite generators get `<name>Gen_infinite : Infinite T` (via `Infinite.of_injective` + the existing `_bijective` lemmas), and the 28 finite ones get `<name>Gen_card : Fintype.card T = N` (`N = 2^w`, `2^w-1`, `2^(w-1)`, or `2^(w-1)-1`).
- The ambient `Fintype` instances are Mathlib's own computable ones (`FinEnum`-derived for `UIntX`/`IntX`, `Subtype.fintype` for the order subtypes); each `<gen>_card` is a one-line application of the bridge `fintypeCard_eq_finiteCard` to the generator's `FiniteGenerator` data (below), on top of the framework lemmas `ExhaustiveGenerator.equivFin` (the finite `gen` shape yields `T ≃ Fin N`) and `fintypeCard_eq` (instance-independent card read-off, no `decide`).
- `Basic` also defines the two composition mixins: proof-only `Contiguous` (the `some`s form an initial segment) and `FiniteGenerator` (the finite BOUND as literal DATA `card` plus `gen_none`/`gen_some` bound proofs — the runtime radix for compositional generators, since even a computable `Fintype.card UInt64` would materialize a `2^64`-element `univ`; implies `Contiguous` via `FiniteGenerator.toContiguous`), with shape-keyed builders `FiniteGenerator.ofBoundedBij`/`ofBoundedBijOn`/`ofListNodup`/`map` giving every finite base generator a one-line instance carrying its literal bound (`2^w`, `2^w-1`, `2^(w-1)`, `2^(w-1)-1`, list length).
- `ZMods` supplies the modular-integer generators — `azZModGen : ExhaustiveGenerator (AzZMod m)` (residues `0..m-1`, card `m.toNat`) and `azZModPow2Gen : ExhaustiveGenerator (AzZModPow2 k)` (card `2^k`), each with `FiniteGenerator` data — the Azurite-native `exhaustive_unsigneds` analogue for the computable coefficient rings (no Malachite counterpart exists).
- Both types carry their canonicity proof (`⟨val, isLt⟩`), so `ofBoundedBijOn` constructs each residue DIRECTLY with no modular reduction; bijectivity = the `AzNat.toNat/ofNat` round-trips.
- Guards: base tables + caps, `AzZMod 3 × AzNat` (capped fair pair), `AzZMod 3 × AzZModPow2 1` (finite × finite), and **the chapter's motivating shape: `List (AzZMod 3)` — fair streams of polynomial coefficient lists over `ZMod p`, resolving through the finite rail of `exhaustive_vecs`** (same table as `List Ordering` under the card-3 relabeling — the fair machinery depends only on the cards).
- `Enums` ports four tiny explicit enumerations (Malachite `exhaustive_bools`/`orderings_increasing`/`exhaustive_orderings`/`exhaustive_rounding_modes`) via the `ExhaustiveGenerator.ofListNodup` builder (`gen n = l[n]?`, existence from completeness, uniqueness from `List.getElem?_inj` on a `Nodup` list): `boolsGen : ExhaustiveGenerator Bool` (`[false, true]`), `orderingsIncreasingGen`/`orderingsGen : ExhaustiveGenerator Ordering` (`[.lt,.eq,.gt]` and Equal-first `[.eq,.lt,.gt]`; the latter a named non-instance `def`), and `roundingModesGen : ExhaustiveGenerator RoundingMode` (Azurite's five-variant `RoundingMode` — no Malachite `Exact` — as `[.Down,.Up,.Floor,.Ceiling,.Nearest]`); `Nodup`/completeness by `decide` (`cases`+`decide` for `RoundingMode`).
- Counts `boolsGen_card = 2`, `orderingsIncreasingGen_card`/`orderingsGen_card = 3`, `roundingModesGen_card = 5` via `fintypeCard_eq_finiteCard` (`Fintype Bool`/`Ordering` exist in Mathlib; `Fintype RoundingMode` is a computable hand-written instance here).
- `Ranges` ports the two parametrized increasing range constructors (Malachite `primitive_int_increasing_range`/`primitive_int_increasing_inclusive_range`): given runtime bounds `(a b)`, `<type>RangeGen a b : ExhaustiveGenerator {x // a ≤ x ∧ x < b}` and `<type>RangeInclusiveGen a b : ExhaustiveGenerator {x // a ≤ x ∧ x ≤ b}` ascend `a, a+1, …` over all 8 fixed-width types (`int8RangeGen`…`uint64RangeInclusiveGen`, 16 wrappers).
- Four generic builders (`increasingRange{Signed,Unsigned}Gen`, `…Inclusive…`) via `ofBoundedBijOn` with the value carrying its membership proof; the EMPTY range (`a ≥ b`) needs no special case — card `0`, `gen ≡ none`, surjectivity vacuous.
- Each has a derived parametrized `Fintype` instance and a count `<type>RangeGen_card a b : Fintype.card … = (b−a)` (`.toNat` of `b.toInt − a.toInt`, `+1` inclusive; unsigned via `b.toNat − a.toNat`, inclusive `b.toNat + 1 − a.toNat` — the `+1` before the ℕ subtraction so reversed ranges give `0`).
- It also has the two MAGNITUDE-ordered signed range constructors (Malachite `exhaustive_signed_range`/`exhaustive_signed_inclusive_range`): `int8SignedRangeGen`…`int64SignedRangeGen` and `…SignedRangeInclusiveGen` enumerate the same range SET as the ascending versions but sorted by the key `(|x|, positive-first)` — realized by `List.mergeSort`ing the ascending list then `ofListNodup`, with `Nodup`/completeness transferred through `List.mergeSort_perm` (framework lemmas `nodup_range_filterMap_gen`/`mem_range_filterMap_gen`).
- Their counts reuse the ascending `…RangeGen_card` directly (order-independent, identical subtype).
- `AzRanges` adds ascending range iterators over the arbitrary-precision `AzNat`/`AzInt` (Malachite `exhaustive_natural_range`/`_inclusive_range`/`_range_to_infinity` and `integer_increasing_range`/`_inclusive_range`/`_range_to_infinity`/`decreasing_range_to_negative_infinity`) — simpler than the fixed-width ones since `ofNat`/`ofInt` round-trip unconditionally (no `MAX`/`bmod`): bounded `azNatRangeGen`/`azNatRangeInclusiveGen`/`azIntIncreasingRangeGen`/`azIntIncreasingRangeInclusiveGen` (finite, `ofBoundedBijOn`, with derived `Fintype` instances + `…_card` counts) and infinite `azNatRangeToInfinityGen`/`azIntIncreasingRangeToInfinityGen` (`[a, ∞)` ascending) plus `azIntDecreasingRangeToNegativeInfinityGen` (`(-∞, b]` descending `b, b-1, …`) — the three via `ofBijective` with `…_infinite : Infinite {…}` theorems. Descending bounded `AzNat` ranges (2026-12-14, Malachite's `.rev()` on `exhaustive_natural_range`/`_inclusive_range`): `azNatRangeRevGen a b` (`b-1, …, a`) and `azNatRangeInclusiveRevGen a b` (`b, …, a`), empty when reversed; `azNatRangeRevGen_gen_eq`/`azNatRangeInclusiveRevGen_gen_eq`: index `k` is index `card − 1 − k` of the ascending generator; `…_gen_val`, `…_gen_none`.
- It also has the four MAGNITUDE-ordered `AzInt` ranges (Malachite `exhaustive_integer_range`/`_inclusive_range`/`_range_to_infinity`/`_range_to_negative_infinity`, key `(|x|, positive-first)`): bounded `azIntRangeGen`/`azIntRangeInclusiveGen` (via `List.mergeSort` of the ascending list + `ofListNodup`, counts reused from the ascending versions) and INFINITE `azIntRangeToInfinityGen` (`[a, ∞)`) / `azIntRangeToNegativeInfinityGen` (`(-∞, b]`), whose value functions dispatch on the bound's sign — monotone when the ray is one-sided, else interleave `0,+1,-1,…` up to the finite side then continue linearly — with bijectivity proved by phase/parity `split_ifs <;> omega` on the `ℤ` formula (`toInfF`/`toNegInfF`), giving `…_infinite` theorems.
- `LexPairs` ports the first COMPOSITIONAL generator (Malachite `lex_pairs`): given `gA : ExhaustiveGenerator A` (possibly infinite) and a FINITE `gB`, `ExhaustiveGenerator.lexPairGen`/`lexPairGenOfFinite` enumerate the newtype `LexPair A B` (a distinct `A × B` so it can carry its own generator) in lexicographic order with the LAST coordinate varying fastest — a mixed-radix odometer `k ↦ ⟨gA(k/cB), eB(k%cB)⟩`; the finite component travels as a plain computable function `Fin cB → B` plus a `Prop`-level `Function.Bijective` (NEVER the `noncomputable` `equivFin`, which would poison `#eval`), with `card = |A|*|B|`.
- `Basic` also has the general transport combinator `ExhaustiveGenerator.mapGen (f : S → T) (hf : Function.Bijective f) (g)` (`gen k := (g.gen k).map f`; relabel a generator along a computable bijection, `f` DATA + `hf` Prop).
- `LexTuples` ports `lex_triples`/`lex_quadruples` as the FLAT newtypes `LexTriple A B C`/`LexQuadruple A B C D` (faithful to Malachite's flat tuples) built by NESTING `LexPair`s and relabeling via `mapGen flattenTriple`/`flattenQuad` — reusing the pair odometer wholesale, no new mixed-radix arithmetic.
- The enabler is `lexPairGen_contiguous`/`lexPairGenOfFinite_contiguous` (in `LexPairs`): a composed pair generator of contiguous generators is itself contiguous (bound `cA*cB`), so the inner `LexPair …` generator can serve as the finite second argument of the next `lexPairGen` out — hence ALL BUT THE FIRST component must be finite (`B,C[,D]`), the first (`A`) may be infinite.
- The pair/triple/quadruple/vec generators are also genuine INSTANCES (`instExhaustiveGeneratorLexPair` etc.), gated on `[FiniteGenerator]` for the non-first components — the literal `card` is the odometer radix, keeping the instances computable — with composite `FiniteGenerator` instances (product cards) so composition nests; `instExhaustiveGeneratorLexPair_gen_eq` proves the instance path matches the `Fintype`-witness builder path (`finiteBound_none`/`finiteBound_some` from `[Fintype]+[Contiguous]` remain as the theorem-layer bridge).
- Counts `LexTriple.card = |A|*|B|*|C|` / `LexQuadruple.card = |A|*|B|*|C|*|D|` (via flat `equivProd`), `Infinite` when `A` is.
- `LexDepPairs` ports `lex_dependent_pairs` as a DEPENDENT-pair (Σ-type) generator over the newtype `LexDepPair A B` (`fst : A`, `snd : B fst`, `B : A → Type*`), where the second component's TYPE depends on the first's VALUE — for each `a` from `gA` (possibly infinite, slowest coordinate) a finite `a`-specific block of `B a` values is enumerated, then the next `a`, lexicographically.
- Block sizes VARY per `a` ("ragged"), so the odometer is a RAGGED prefix sum `S(i) = Σ_{j<i} card(dB aⱼ)` (via `blockSum`) rather than a fixed radix.
- Each per-`a` block is packaged computably as `DepFinGen B a` (a `card`, a `pos : 0 < card` REQUIRING nonempty blocks, a plain `enum : Fin card → B a`, and a `Prop` `bij`).
- `ExhaustiveGenerator.lexDepPairGen gA dB hA` walks the odometer via a FUEL recursion `depFind` (fuel `k+1` always resolves: nonempty blocks make the remaining index strictly decrease); `hA` is the `contig`-step hypothesis on `gA` (a `none` at `n` forces `none` at `n+1`), needed because the walk STOPS at the first `none` — every Azurite base generator supplies it via `Contiguous.contig`.
- `occurs_exactly_once` is the ragged-sum bijection `ℕ ≃ Σ a, Fin (dB a).card`: existence via `depFind_hit_gen` (induction on the block gap) and uniqueness via `depFind_decode` (induction on fuel) + `gA`-index uniqueness + `enum` injectivity, with the key arithmetic lemma `le_blockSum_of_some` (`i ≤ S(i)` across nonempty `some`-blocks).
- Counts `LexDepPair.card = ∑ a, |B a|` (via `equivSigma` + `Fintype.card_sigma`), `Infinite` when `A` is and all fibers nonempty.
- Its composition kit: `lexDepPairGen_contig_step`/`lexDepPairGen_contiguous` (the walk preserves the contig step, via fuel-irrelevance `depFind_fuel_irrel` + `depFind_none_step`), exact finite bounds `lexDepPairGen_gen_none`/`gen_some` at the total block count `blockSum gA dB cA` when `gA` is finite (via the miss lemma `depFind_miss_gen` + block locator `exists_block`), packaged as `lexDepPairGen_finiteGenerator`; `DepFinGen.card_eq` bridges each block size to `Fintype.card (B a)`, and `DepFinGen.ofBounded` (via `boundedEnum`/`boundedEnum_bijective`) builds block data from ANY bounded generator of the fiber — reading the generator at `Fin`-positions, with bijectivity from `occurs_exactly_once` + the bounds.
- Empty blocks are NOT handled (would break strict-decrease termination). `ShortlexVecs` ports `shortlex_vecs` — all vecs over a finite NONEMPTY type in SHORTLEX order (shortest first, same-length vecs lexicographically) — as the newtype `ShortlexVec T` (wrapping `List T`, kept distinct from the bare list type so the later `exhaustive_vecs` port can claim its own default order).
- Faithful to Malachite's own structure (`ShortlexVecs` IS `LexDependentPairs<u64, Vec<T>>` projected to the second coordinate): `shortlexVecs g hpos hnone hsome = mapGen flattenShortlex _ (lexDepPairGen lengthsGen (shortlexBlocks …) …)` — the lengths `0,1,2,…` (local non-instance `lengthsGen : ExhaustiveGenerator ℕ`; `AzNat` stays the computational number type, lengths are structural `LexVec`-indices) as the slow coordinate, per-length blocks the `cT^n` length-`n` lex vecs read off each `lexVecData` level through `DepFinGen.ofBounded`, flattened by the genuine bijection `⟨n, v⟩ ↦ v.toList` (a list determines its length).
- Nonemptiness (`0 < cT`, from `[Nonempty T]` via the new `FiniteGenerator.card_pos`) is required by the nonempty-blocks rule; Malachite's empty-`xs` boundary (single empty vec) is the excluded degenerate case.
- INFINITE (`ShortlexVec.instInfinite`) + `Contiguous`, so it composes as an infinite first component.
- Guards: Malachite's 20-value `Bool` doctest VERBATIM, `Ordering` through length 2, `UInt8` deep spot-checks (`gen 300 = [0, 43]`, `gen (257 + 5*256 + 7) = [5, 7]`), builder = instance, and a `LexPair (ShortlexVec Bool) Bool` composite.
- `RulerSequence` ports `ruler_sequence` (OEIS A007814, `0,1,0,2,0,1,0,3,…`; the length iterator pacing Malachite's fair all-length vec enumeration): `rulerSequence n = twoAdicVal (n+1)` (the recursive strip-a-factor-of-two `trailing_zeros`), with the Mathlib spec `rulerSequence_eq_padicValNat` (`= padicValNat 2 (n+1)`, wedged between `2^v ∣ n+1` and `¬2^(v+1) ∣ n+1`) and ALL THREE documented properties PROVEN: **logarithmic growth** `rulerSequence_le_log` (`≤ Nat.log 2 (n+1)`, power form `two_pow_rulerSequence_le`, TIGHT at `rulerSequence (2^k - 1) = k`), **every value infinitely often** (`infinite_setOf_rulerSequence_eq`: value `k` sits at every `2^k - 1 + m*2^(k+1)`; unbounded form `exists_le_and_rulerSequence_eq`), and **ordered first occurrences** (`rulerSequence_lt_of_lt_two_pow`: below position `2^k - 1` only values `< k` appear, so `k` first appears at `2^k - 1`).
- Guards replay the Malachite doctest verbatim + tightness at `2^20 - 1` + occurrence/density spot-checks.
- `BitDistributorSequence` ports `bit_distributor_sequence` (slot `1` of a two-output BitDistributor — Malachite streams `get_output(1)` of `new(&[y, x])`): `bitDistributorSequence P n = P.deinterleave 1 n`, GENERIC over the 2-slot `BitAssignment` (so one def covers normal/normal of any weights + both tiny arrangements); `bitDistributorSequenceNormal p q` recovers Malachite's weighted argument order (`x` weight `p`, `y` weight `q` → weights vector `![q, p]`; `p = q = 1` is OEIS A059905), tiny configs via the existing `fairPairAssignmentTinyFirst`/`TinySecond` (Malachite's "panics if both tiny" is `tinyAssignment`'s `0 < normalCount` HYPOTHESIS — not a runtime possibility).
- **Every number occurs infinitely many times PROVEN at the `BitAssignment` level** (`BitAssignment.infinite_setOf_deinterleave_eq`: for ANY assignment/slot with another slot to absorb variation, `interleave` with slot `j` pinned to `k` and slot `i` sweeping lands injectively in the fiber — the same one-proof-serves-all pattern as `deinterleaveTuple_bijective`), instantiated as `infinite_setOf_bitDistributorSequence_eq` + unbounded form `exists_le_and_bitDistributorSequence_eq`.
- Guards: both 50-value Malachite doctests VERBATIM, A059905 prefix, both tiny tables, and the theorem made concrete at depth (`interleave ![10^6, 5] ↦ 5`).
- `ExhaustiveDepPairs` ports `exhaustive_dependent_pairs` — FAIR dependent pairs where fibers may be INFINITE (unlike `lexDepPairGen`'s finite blocks): a scheduling sequence `s` decides which fiber to advance, step `n` emitting fiber `s n`'s `occCount s (s n) n`-th value (occurrences of `s n` before `n` = prior pulls).
- Malachite's scheduler contract ("must generate every natural number infinitely many times; good generators … `ruler_sequence` or `bit_distributor_sequence`") is VERBATIM the `hs` hypothesis, certified by `exists_le_and_rulerSequence_eq` / `exists_le_and_bitDistributorSequence_eq` — the two theorems proven in those ports.
- `occurs_exactly_once` = schedule combinatorics: pair `(i, j)` realized at exactly the `(j+1)`-th occurrence of `i` (existence `exists_occCount_eq` by induction through least-next-occurrences; uniqueness `eq_of_occCount_eq` — later occurrences strictly grow the count).
- Output = the bare Σ-type with DEFAULT ruler-scheduled instance `instExhaustiveGeneratorSigma` (fair owns the type, lex is the `LexDepPair` newtype — the product precedent); NO finiteness/contiguity constraints, finite parts yield holes (the Rust instead REMOVES exhausted iterators and re-targets its scheduler — a stateful liveness optimization; same coverage, different post-exhaustion order, noted honestly in the header).
- Guards: Malachite's 50-pair multiples doctest VERBATIM through the Σ-instance (`{n : AzNat // 0 < n} × AzNat` displayed via `(j+1)·x` — the no-holes regime where port and Rust agree step for step), a genuinely dependent mixed-fiber table (`Bool → Ordering/AzNat`, holes skipped), and the bit-distributor-scheduled builder.
- `ExhaustiveVecs` ports `exhaustive_vecs` — ALL lists, fairly — as the composition Malachite itself uses (`ExhaustiveVecs` IS ruler-scheduled `ExhaustiveDependentPairs` of lengths × fair fixed-length vecs): `exhaustiveVecsFromLengthGen s hs gLen gV = mapGen flattenVec _ (exhaustiveDepPairGen …)` (generic scheduler + length generator = `exhaustive_vecs_from_length_iterator` restricted to honest length GENERATORS — Rust's repeating length iterators repeat vecs), `exhaustiveVecs` pins ruler + `lengthsGen`, and the DEFAULT instance lands on the bare `List T` (`instExhaustiveGeneratorList`; shortlex keeps the `ShortlexVec` newtype) gated on the single `[∀ n, ExhaustiveGenerator (List.Vector T n)]` — resolved by EITHER rail (infinite `T` fair vecs, finite `T` capped/compressed).
- **The length-0 fiber is FINITE (one empty vec) — the first composition exercising `exhaustiveDepPairGen`'s finite-fiber holes**: every even counter past 0 revisits the exhausted slot (guards pin `gen 2/4/6 = none`, 19 holes in 40 counters); finite `T` makes EVERY fiber finite (hole-dense stream, `List Ordering` table).
- Interleaving is OURS (the Rust REMOVES the exhausted length-0 iterator at step 2 and every scheduler index shifts — its third output is `[1]`, ours `[0,0]`); the per-length SUBSEQUENCES agree step for step and the guards pin them against the Rust doctest's fiber values verbatim (length-1 `[0]..[9]`, length-2 `[0,0],[0,1],[1,0],[1,1]`, length-3 prefix), plus a 200-counter `Nodup` occurs-once check.
- `ExhaustiveDepPairsSim` is the Rust-EXACT simulator (Level-1 fidelity artifact for differential testing against Malachite): the `ExhaustiveDependentPairs` state machine ported literally — the live fiber list with per-fiber cursors, the pull phase (`take` semantics, `xs`-end discovered by a short pull), the retry loop with `xs_yss.remove(i)` index shifts and `i %= len` re-targeting once `xs` is done — so `DepPairsSim.firstN` emits BIT-FOR-BIT the Rust stream.
- Inputs are raw iterator functions (`xs : ℕ → Option X`, fibers `X → ℕ → Option Y`) read with iterator semantics BY CONSTRUCTION (a `none` permanently ends its source: the cursor never advances past it, exhausted fibers are removed not re-read) — so NO contiguity hypotheses, and `xs` needn't be a generator (duplicates give fresh fibers, as in Rust).
- The inner loop is FUELED (`s n + live.length + slack + 2`): Rust's documented hang (all remaining fibers empty, infinite `xs`) is exactly where no finite slack suffices; the simulator marks the stream done there instead of spinning.
- No occurs-exactly-once claimed (Rust's stream violates it for repeating `xs` anyway).
- Guards, all VERBATIM: the `exhaustive_vecs` doctest in the RUST order (third output `[1]` — the re-targeted slot the clean port renders as a hole), the duplicated-`xs`/empty-fiber doctest with its repeated `(3, 300)` and exact 9-value termination (mid-call cascaded removals + `xs`-end + wraparound, structurally out of the clean port's reach), the no-exhaustion 50-pair doctest where simulator ≡ clean generator step for step, and a sim-vs-clean cross-check (`Nodup` + membership).
- `ExhaustiveDepPairsSimGen` is **Level 2: the Rust-exact stream as a PROVEN `ExhaustiveGenerator`** (`DepPairsSim.simGen`, 1700 lines — the largest single proof of the generator arc): `occurs_exactly_once` for the full removal/re-targeting semantics, under exactly the hypotheses the Rust forces and the clean port doesn't need — contiguity on both sides (iterator = generator semantics), NONEMPTY fibers (excluding the documented hang, which genuinely breaks coverage), and the scheduler certificate.
- Architecture: per-call fuel accounting (`fuelLB`, each retry permanently removes a fiber; a filled pull emits from a FRESH nonempty fiber — `phases_trichotomy` excludes the fourth case) makes the hang-marker branch unreachable; UNIQUENESS via the monotone witness `Iwit a iA c` (created + all live cursors ≥ c) — established by an emission through the invariant-parametric emission-source lemma `next_emit_inv` (every emission = a phase-image entry pulled at its cursor, `P`-transported for free), preserved by every step (appends read fresh `xs` indices), and blocking any repeat; EXISTENCE via creation at the first step scheduling `iA` (`next_created`/`next_fresh`: the fresh entry ends its call alive at cursor ≤ 1), then the CURSOR CLIMB — removal impossible below the target (fiber contiguity), positions nonincreasing (`next_entry`), so a **strong induction on the position** replaces the stabilization argument: the scheduler hit (`next_hit`) either lands (emission, cursor bump) or the position strictly dropped.
- Guards: Level 2 ≡ Level 1 value-for-value on the all-infinite ℕ-pairs config AND on the `exhaustive_vecs` config (the RUST order, `[1]` third — now emitted by a PROVEN generator), plus a 60-counter `Nodup`.
- `VecsLengthRange` ports the length-range pair — `shortlexVecsLengthRange a b` (Malachite `shortlex_vecs_length_range`: length `a` fully lexicographic, then `a+1`, …, through `b-1`, exhausted — doctest VERBATIM, finite first components being native to `lexDepPairGen`) and `exhaustiveVecsLengthRange a b` (`exhaustive_vecs_length_range` — **the bounded-degree polynomial shape**: coefficient lists of length `< b` = polynomials of degree `< b-1`, enumerated fairly) — both on the subtype `{l : List T // a ≤ l.length ∧ l.length < b}` via `natRangeGen a b : ExhaustiveGenerator {n : ℕ // a ≤ n ∧ n < b}` (`primitive_int_increasing_range` as a length iterator; `a ≥ b` = empty, matching Malachite's clamp) and range-tagged flattens.
- ORDER: the FINITE length iterator makes the Rust machine exhaust it and mod-wrap its scheduler (`i %= len`), so the fair interleaving differs from our absolute-slot order — the guards pin OUR order AND replay Malachite's doctest VERBATIM through the Rust-exact simulator (finite-xs exhaustion + wrap handled exactly).
- Bounded-degree guard: all 13 `AzZMod 3` coefficient lists of length `< 3`, then exhausted.
- `Polynomials` delivers **the chapter's goal: `azPolynomialGen : ExhaustiveGenerator (AzPolynomial R)` — every polynomial of every degree, exactly once, fairly** (ORIGINAL — Malachite has no polynomials).
- `AzPolynomial`'s canonicity (`back? ≠ some 0`) is built into the SHAPE, not filtered (filtering discards a `1/card` fraction per length — hopeless for large/infinite coefficient rings): a length-`(n+1)` vec with nonzero last entry IS a pair `List.Vector T n × {t // t ≠ 0}` (`snocNZ` bijection), so `nonzeroLastVecGen` — the constrained analogue of the fixed-length vec generator — draws ONLY the last coordinate from the nonzero elements.
- The polynomial generator = fair dependent pair of lengths and these fibers (length 0 = the zero polynomial), flattened onto the canonical-list subtype and transported (all-`rfl` `List ↔ Array` round-trips) onto `AzPolynomial R` itself.
- Gates: `[ExhaustiveGenerator {t : R // t ≠ 0}]` + the `(n+1)`-SHAPED `[∀ n, ExhaustiveGenerator (List.Vector R (n+1) × {t // t ≠ 0})]` — instance search cannot case-split an abstract `n`, so the `n = 0` pair (singleton vec side, finite even over infinite `T`) is built by hand (`pairZeroGen`) and the ∀-gate quantifies only over the uniform shapes.
- Nonzero-element instances provided for `AzZMod m`/`AzZModPow2 k` (residues `1..card-1`); `AzInt` already had one; plus the new `instInfiniteVector : Infinite (List.Vector T (n+1))`.
- Guards: nonzero residues, structural nonzero-last vecs, and the streams themselves — `AzZMod 3` (`0, 1, x, 2, x², 2x, x³, x+1, …`) and the infinite ring `AzInt` (`0, 1, x, -1, x², 2, -x, -2, x³, 3, x+1, …`), both resolved purely by instance search, plus 200-counter `Nodup`s AND the first 100 of each stream as guard-string-style `toString` tables through the real `AzPolynomial` printer (`instFactOneLtToNatOfNat` transports `Fact (1 < n)` onto literal `AzNat` moduli for the `ParsableCoeff` gates).
- **Bounded degree**: `azPolynomialDegreeLtGen b : ExhaustiveGenerator {p : AzPolynomial R // p.degree < (b : WithBot ℕ)}` — the polynomial fiber family over the length range `[0, b+1)` (`degree_lt_iff_size_le` bridges the `WithBot` bound to the size form; the flatten REUSES `flattenPoly`/`listToPoly` and their bijectivity, just re-packaged with the bound). Guards: the COMPLETE 27-polynomial space of `degree < 3` over `AzZMod 3` (`1 + 2 + 6 + 18`, then exhausted) and the `degree < 2` `AzInt` prefix — the bounded-candidate shape the factorization steps will draw from. `BitInterleave` supplies the m-way bit interleaving underlying Malachite's `BitDistributor`, refactored around an ABSTRACT slot assignment: `BitAssignment m` partitions the counter-bit positions `ℕ` among `m` slots via three maps `slotOf : ℕ → Fin m` / `rank : ℕ → ℕ` / `pos : Fin m → ℕ → ℕ` and four laws (`pos_slotOf`/`rank_pos`/`pos_rank` — `(slotOf, rank)` and `pos` are mutually inverse `ℕ ≃ (j : Fin m) × ℕ` — plus `pos_strictMono`, each slot's positions ascending; derived `le_pos : r ≤ pos j r` and `pos_inj`). `A.deinterleave j k`/`A.interleave f` are BOUNDED `Finset.range` bit sums (no recursion — bits at `r ≥ k.size` vanish since `pos j r ≥ r`), and the whole theory is proved ONCE against the laws: `testBit_deinterleave : (A.deinterleave j k).testBit r = k.testBit (A.pos j r)` and `testBit_interleave : (A.interleave f).testBit i = (f (A.slotOf i)).testBit (A.rank i)` (via `testBit_sum_pow` — bit-vector reading of a distinct-power sum, the double sum flattened by `Finset.sum_sigma'` — plus the reusable carry-free `testBit_add_two_pow_of_testBit_false`), the round-trips `deinterleave_interleave`/`interleave_deinterleave`, and the headline `BitAssignment.deinterleaveTuple_bijective : Function.Bijective A.deinterleaveTuple` (`ℕ ≃ (Fin m → ℕ)`) — so future assignments (weighted round-robin, tiny/ruler) get the bijection FREE by proving the four laws; capped slots (finite components) are the sibling `BitInterleaveCapped` (below). The first instance is `roundRobin m (0 < m)`: Malachite's all-normal weight-1 case, `slotOf i = m-1-(i%m)` (last slot owns bit 0), `pos j r = r*m + (m-1-j)`, laws by `%`/`/` arithmetic; `roundRobin_deinterleave_one` is the `m=1` identity. The `#guard`s pin Malachite's exact `BitDistributor` pairs doctest against `roundRobin 2` (slot 0 owns offset 1, slot 1 offset 0). Self-contained pure-ℕ theory (imports no generator machinery); it is the mathematical core for the fair `m`-way product enumerations to be built on top. `BitInterleaveCapped` is the CAPPED sibling for finite components: `CappedBitAssignment m` adds `cap : Fin m → Option ℕ` (`some b` = the slot owns EXACTLY `b` positions, `none` = infinitely many) and an `Option`-valued `slotOf : ℕ → Option (Fin m)` (`none` = unowned, possible only when ALL slots are capped), with the same four laws guarded by rank validity (`∀ b, cap j = some b → r < b`); `deinterleave`/`interleave` are the same bounded bit sums with the guard folded into the summand/summation range, and the bijection becomes the guarded quadruple `deinterleave_interleave` (under per-slot bounds `f j < 2^b`) / `interleave_deinterleave` (under `Valid k` = every set bit of `k` owned, decidable) / `interleave_valid` / the UNCONDITIONAL output bound `deinterleave_lt_two_pow : cap j = some b → deinterleave j k < 2^b`. The instance `cappedRoundRobin cap` is Malachite `update_bit_map`'s weight-1 DROP-OUT rotation (positions go to the active slots in decreasing cyclic order, slot `m-1` first; a slot leaves the rotation once its cap is used up — the `set_max_bits` doctest is the semantics oracle: the cap belongs to the slot INDEX, not the rotation order), formalized not as a scan but by aggregating into ROUNDS: slot `j` is active in round `t` iff its cap exceeds `t`, so `pos j r = roundStart r + offsetIn r j` with `roundStart`/`offsetIn`/`rankFun`/`slotOfFun` all computable `Finset`-count/`List.find?` expressions, and the laws follow from round arithmetic (`rankFun_eq` locates the round; in-round surjectivity via `Finset.surjOn_of_injOn_of_card_le`). With `cap ≡ none` it DEGENERATES to `roundRobin` (`cappedRoundRobin_pos_none`/`_slotOf_none`); a cap of `some 0` owns nothing (the `card = 1` component case). Ownership characterizations: any uncapped slot ⟹ every position owned and every `k` valid (`cappedRoundRobin_owned_of_none`/`_valid_of_none`); all slots capped by `b` ⟹ `Owned i ↔ i < ∑ j, b j` and `Valid k ↔ k < 2^(∑ j, b j)` (`cappedRoundRobin_owned_iff`/`_valid_iff`, via the closed form `roundStart t = ∑ j, min t (b j)`). Guards pin the drop-out tables (2-slot, symmetric, 3-slot mixed) and round-trips; all axiom-clean. `FairPairs` builds the first of those: the FAIR pair generator on the PLAIN product `A × B` (Malachite `exhaustive_pairs`), the DEFAULT `ExhaustiveGenerator (A × B)` instance (`instExhaustiveGeneratorProd`) for two INFINITE contiguous components — position `k`'s bits are split by `fairPairAssignment` (= `roundRobin 2`; slot 0 = fst = odd bits, slot 1 = snd = even bits) so both component indices grow like `√k`, unlike the lex generators (which live on newtypes precisely to leave `A × B` to this instance). Its `gen` is unconditionally `some` via the new infiniteness bridge `ExhaustiveGenerator.gen_ne_none_of_infinite` (`[Contiguous T] + [Infinite T]` ⟹ the generator never runs out: pigeonhole — a `none` propagates rightward, so every unique index `idx` injects `T ↪ Fin n`; plus the `Option.get`-ready `gen_isSome_of_infinite`); the explicit builder `fairPairGen gA gB hA hB` takes the never-`none` witnesses directly (`Prop`-level, computability unaffected) and the instance is defined through it. Exactly-once composes the components' `occurs_exactly_once` with the `BitInterleave` round-trips: the unique index of `(a,b)` is `fairPairAssignment.interleave ![idx a, idx b]`. `Contiguous (A × B)` is vacuous (always-`some`), `Infinite (A × B)` is Mathlib's `Prod.infinite_of_left`. The `#guard`s replay the `BitDistributor` pairs doctest at the product level (`firstN (AzNat × AzNat) 10`), a heterogeneous `AzNat × AzInt` prefix, a `k = 100` fairness spot check (`(4, 10)`), and an `interleave`-computed index round-trip. `FairTuples` adds the FLAT fair triple/quadruple instances on the plain products (Malachite `exhaustive_triples_from_single`/`exhaustive_quadruples_from_single`, generalized heterogeneous): `instExhaustiveGeneratorProd3`/`Prod4` via builders `fairTripleGen`/`fairQuadrupleGen` over `fairTripleAssignment`/`fairQuadrupleAssignment` (= `roundRobin 3`/`4`; slot 0 = FIRST component = highest bit offset). WHY FLAT: nested pair-of-pair resolution of `A × B × C` gives component growth `O(√n), O(n^¼), O(n^¼)`; the flat 3-slot interleave gives all three `O(n^⅓)` (4 slots all `O(n^¼)`). Instance PRIORITIES make a bare right-nested product resolve at maximal flat width: quadruple (1200) > triple (1100) > pair (default 1000) — so a 5-tuple resolves as the flat quadruple with its last slot a fair pair; flat arity 5+ is a mechanical later extension. Exactly-once generalizes the pair proof (witness `interleave ![iA, iB, iC(, iD)]`, uniqueness pinning each `deinterleave j` through the component's uniqueness), with matching-priority `Contiguous` instances via `contiguous_of_gen_some`. The `#guard`s replay Malachite's 20-term `exhaustive_triples_from_single` test sequence, an explicit priority check (the forced nested instance yields `(1,0,0)` at index 2 where the flat instance yields `(0,1,0)`), balance spot checks (`gen 511 = (7,7,7)`; quad `gen 65535 = (15,15,15,15)`), and the 16-term quadruple prefix. `FairVecs` puts the fair fixed-length enumeration on the PLAIN `List.Vector T n` (Malachite `exhaustive_vecs_fixed_length_from_single`; the polynomial-coefficients carrier — plain types carry FAIR, the `LexVec` newtype keeps lex): `instExhaustiveGeneratorVector` by cases on `n` — length `0` is the singleton empty-vec generator (`fairVecGenZero`, with a card-1 `FiniteGenerator`), length `m+1` the flat `(m+1)`-way `fairVecGen` over `fairVecAssignment m` (= `roundRobin (m+1)`), `gen k = some (List.Vector.ofFn fun j => …deinterleave j k…)` with exactly-once via per-coordinate uniqueness (`choose`) + the `interleave` round-trips; `Contiguous` by cases (`contiguous_of_getElem?`/`contiguous_of_gen_some`). Guards match Malachite's length-2/length-3 fixed-length-vecs test sequences, the `n = 0`/`n = 1` degenerate cases, and a `gen 511 = [7,7,7]` balance check. `FairCapped` wires `BitInterleaveCapped` into the fair products/vecs, admitting FINITE components: the `FairSlot T` class packages a component's slot spec (`bits : Option ℕ` — `none` = infinite slot, `some b` = capped at `b` counter bits — plus `card` with `card ≤ 2^bits` and the initial-segment production bounds; instances `fairSlotOfInfinite` via `gen_ne_none_of_infinite`, `fairSlotOfFinite` with `bits = (card - 1).size` via `Nat.lt_size_self`), and the capped builders `fairPairGenCapped`/`fairTripleGenCapped`/`fairQuadrupleGenCapped`/`fairVecGenCapped` run the counter through `cappedRoundRobin` on the slots' cap vector: `gen k` is a `Valid k`-guarded `Option.bind` chain through the component `gen`s at the deinterleaved indices — a component's own `none` above its card IS the interior-hole check (non-power-of-two cards fill only `card` of their `2^bits` patterns), and when all slots are capped, counters `k ≥ 2^∑bits` are invalid. Exactly-once: witness `interleave ![idx a, idx b, …]` (per-slot bounds `idx < card ≤ 2^bits` feed the guarded `deinterleave_interleave`; `interleave_valid` discharges the guard), uniqueness by pinning each `deinterleave j k` through component uniqueness then `interleave_deinterleave`. Instances `instExhaustiveGeneratorProdCapped`/`Prod3Capped`/`Prod4Capped`/`VectorCapped` sit each BELOW its all-infinite counterpart and ABOVE the lower-arity capped ones (quad 1200 > capped 1150 > triple 1100 > capped 1050 > pair 1000 > capped 900; vec 1000 > capped 900), so all-infinite products keep the uncapped path and mixed products resolve capped at maximal flat width. The raw capped builders have HOLES (a non-power-of-two `card` fills only `card` of its `2^bits` slot patterns; all-capped products are invalid past `2^∑bits`), so the public instances run them through `Compress` (below): the VALUE sequence is unchanged but positions are DENSE, making every capped composite `Contiguous` (`instContiguousProdCapped`/`Prod3`/`Prod4`/`VectorCapped`) and every all-finite one a `FiniteGenerator` at the EXACT product card (`instFiniteGeneratorProdCapped` card `cardA*cardB`, triple/quad analogues, vec `card^n`, plus the length-0 card-1 instances) — restoring composite `FairSlot`s and closing 4b's 5-tuple gap: a 5-tuple's tail pair now always slots in (a MIXED tail pair is `Contiguous`+`Infinite`, so such 5-tuples resolve through the UNCAPPED quad; an all-finite tail pair rides its restored `FiniteGenerator` into the capped quad). The live count fed to `compress` is `mulCount` over the per-slot `FairSlot.count`s (`none` infinite, `some card` capped), with hypotheses from `FairSlot.hasCount` (a slot spec is honest cardinality data: `equivFin` on capped slots, the never-`none` injection on infinite ones) composed by `HasCount.prod`/`HasCount.vector`. Guards: the motivating `firstN (UInt64 × UInt64) 10` Z-order table (instant, `(1,0)` at index 2 — unreachable by lex; hole-free, identical pre/post compression), mixed `AzNat × UInt8` prefix, DENSE tables for `Ordering × AzNat` (`firstN 12` now yields 12 values) and all-capped `Ordering × Ordering` (9 values, `gen 8` some / `gen 9` none — the contiguous cutoff — and `FiniteGenerator.card = 9`), hole-free power-of-two `Bool × AzNat` (identical to 4b), a card-1 degenerate slot, mixed flat triple/quad tables, capped vec tables (`UInt8`/`Ordering`, lengths 0–2, exact cards), a finite-tail 5-tuple table, and `rfl`-pins of the instance resolutions; the DEEP post-cap spot checks (`k = 2^16` decodes to `(256, 0)`; triple `2^24`/`2^25`) are pinned on the RAW builders — the spec `unrank` reaches a compressed position by a linear scan; deep compressed positions go through `CompressFast`'s digit DP (below). `Compress` is the generic spec-layer HOLE COMPRESSION, for ANY generator: the live counters are the `k` with `(gen k).isSome`; `rankSpec g k` counts the live counters below `k` (a computable `Finset.range`-filter card — the linear-time SPEC; `CompressFast` below is the fast digit-DP replacement) and `unrank g N h i` walks to the `i`-th live counter by iterated `Nat.find` (`unrankAux` packages the walk with its invariant `(gen (unrank i)).isSome ∧ rankSpec (unrank i) = i`, so the runtime cost is ONE left-to-right scan — `rankSpec` is proof-only, never evaluated). The two regimes (infinitely many live counters vs exactly `n`) are unified by an optional live count `N : Option ℕ` with the decidable guard `Under N c` (`∀ b, N = some b → c < b`); `compress g N h h'` (`gen i = if Under N i then g.gen (unrank … i) else none`) consumes the at-least count hypothesis `h` (below the count there is always a next live counter — powers the `Nat.find`s) and the at-most hypothesis `h'` (every live counter's rank is under the count — places every value), with `occurs_exactly_once` transported along the order isomorphism `rankSpec`/`unrank` (`rankSpec_unrank`/`unrank_rankSpec`/`unrank_lt_unrank`). Always `Contiguous` (`compress_contiguous`: `some` exactly on the initial segment under `N`); `FiniteGenerator.ofCompress` supplies card-`n` data at `N = some n`; the no-holes lemmas `unrank_eq_self`/`compress_gen_eq_of_no_holes` make compression gen-pointwise the IDENTITY on already-hole-free generators (why the power-of-two tables are untouched). The count hypotheses come from pure CARDINALITY data: the live counters of any generator for `T` biject with `T` (`occurs_exactly_once`), so `HasCount T N` (`Nonempty (T ≃ Fin n)` for `some n`, an injection `ℕ → T` for `none`) yields both hypotheses for EVERY generator of `T` (`hasCount_h`/`hasCount_h'`, pigeonhole on the unique indices `idx`), and `HasCount.prod` composes counts across products via `mulCount` (optional-count multiplication with the `∞ * 0 = 0` convention, so an infinite × empty product is correctly empty). `CompressFast` is the fast digit-DP rank/unrank for capped-product compression (chunk 4d): the capped builders' liveness is `CompressFast.Live cap cards k` (= `Valid k` ∧ every capped slot's `deinterleave j k < cards j`; bridge `fairPairGenCapped_gen_isSome_iff`), and `countBelow cap cards n` computes `#{k < n | Live k}` WITHOUT scanning via the FIRST-DIFFERING-BIT partition (`lt_iff_exists_diff_bit`: `k < n` iff `k` agrees with `n` above some set bit `i` of `n` and has bit `i` clear; witness unique, `diff_bit_unique`) — per set bit the live class factors as a PRODUCT over slots of completion counts (`card_class`, an explicit `Finset.card_bij'` against a `Fintype.piFinset`: each slot reads an initial segment of `f` free sub-boundary ranks with `2^f - 1 = deinterleave j (2^i - 1)` (`exists_freeCount`), the prefix `(n >>> (i+1)) <<< (i+1)` pins the high bits AND the forced 0 at `i` (`deinterleave_add_of_prefix`), and a capped slot clamps to `min (2^f) (cards j - D)` (`card_filter_range_add_lt`)); validity is folded in by clipping `n` to `2^totalBits` in the all-capped case (`owned_iff_totalBits` unifying the two ownership regimes as `Under (totalBits cap)`). Correctness `countBelow_eq_card` (= the `Finset`-filter count) and `countBelow_eq_rankSpec` (= `rankSpec g` for any generator with the `Live` bridge). `fastUnrank` finds the `i`-th live counter as the least `k` with `i < countBelow (k+1)` — doubling upper bound (`Nat.find` over `countBelow (2^t)`, existence witnessed by the SLOW `unrank`, erased at runtime) + monotone `binSearch` (`binSearch_spec`) — with `fastUnrank_eq_unrank` (UNCONDITIONAL, junk `0` past the count on both sides) via order-iso uniqueness; `compressFast` is the gen-pointwise-identical re-pointing vehicle (`compressFast_gen_eq_compress`), and `fastUnrankPair`/`specUnrankPair` package the pair case with all hypotheses derived from the `FairSlot` specs (`fastUnrankPair_eq_specUnrankPair`). The position arithmetic is made cheap first: `roundStart` gets the mixed-cap closed form `∑ j, min t (cap j)` (`CappedRoundRobin.roundStart_eq_sum`, generalizing `roundStart_allCapped`), so `posFast`/`deiFast` avoid `posFun`'s quadratic per-round rescan. Guards: range-64 brute-force sweeps (`Ordering × Ordering`, `Ordering × AzNat`) for `countBelow` = filter count = `rankSpec`, `fastUnrankPair` = spec `unrank` sweeps (incl. past-the-count junk), and the SCALE demonstration — a `10^12 + 39`-card component (`bigDemoGen`, a 40-bit capped slot) × `Ordering`: total live count `3·(10^12+39)` read off at the `2^42` budget, and `fastUnrank` at compressed index `10^9` answering `1333333332` instantly (hand-checkable: holes at counter bits `{0,2}` both set, 6 live per 8-block) with round-trip `countBelow = 10^9`, liveness, and the decoded `.gt` coordinate pinned — where the spec path would scan ~`1.3 × 10^9` raw counters. All axiom-clean. `BitInterleaveWeighted` is the WEIGHTED round-robin `BitAssignment` (Malachite `BitDistributorOutputType::normal(w)`): `weightedRoundRobin w hm hw` has period `W = ∑ j, w j` and hands the slots CONSECUTIVE blocks of their weight within each period in DECREASING slot order (slot `m-1` owns the least-significant bits — the `[normal(2); 3]` bit-map doctest `[2, 2, 1, 1, 0, 0, …]` is a `#guard`), so slot `j`'s deinterleaved component grows like `k^(w j / W)`. Closed forms over reversed weight prefix sums (`revWeightSum`, spec lemmas `revWeightSum_total = ∑ j, w j` and `weightBlockStart_eq_sum_Ioi : weightBlockStart w j = ∑ j' > j, w j'`): `slotOf i = m - 1 - weightBlockIdx w (i % W)` (block lookup `weightBlockIdx` is a `Finset` count with uniqueness `weightBlockIdx_eq` and existence `exists_weightBlock_decomp` — every `t < W` splits as `weightBlockStart w j + s`, `s < w j`), `rank i = (i / W) * w j + (i % W − weightBlockStart w j)`, `pos j r = (r / w j) * W + weightBlockStart w j + r % w j`; the four laws are div/mod arithmetic (generic strict-monotonicity core `weightedPos_strictMono_aux`), so the `ℕ ≃ (Fin m → ℕ)` bijection is inherited FREE. All weights `1` degenerates pointwise to `roundRobin` (`weightedRoundRobin_one_slotOf`/`_rank`/`_pos`). Guards also pin both Rust `bit_distributor_sequence` doctests (`normal(1), normal(2)` and `normal(2), normal(1)`) — NB the Rust constructor SWAPS its arguments into `BitDistributor::new(&[y, x])` and streams `get_output(1)`, so the doctest sequences are slot 1 of the `![2, 1]`- and `![1, 2]`-weighted distributors. `BitInterleaveWeightedCapped` is the WEIGHTED+CAPPED `CappedBitAssignment` (Malachite `normal(w)` under `set_max_bits`): `weightedCappedRoundRobin w capBits hw` runs the weighted rounds of `weightedRoundRobin` but lets a per-slot bit-cap cut a block SHORT mid-round — round `t` gives slot `j` a block of `contrib = min (w j) (cap j − t·w j)` positions (ℕ-truncation zeroes an exhausted slot), with the bits-used closed form `∑_{t'<t} contrib = min (t·w j) (cap j)` and the performance-form round start `roundStart t = ∑ j, min (t·w j) (cap j)` (mirroring `CompressFast.roundStart_eq_sum`). Slot `j`'s `r`-th position stays in round `r / w j` until saturation (`r < cap j`), so `posFun j r = roundStart (r/w j) + offsetIn (r/w j) j + r % w j`. The Malachite `set_max_bits(&[0, 2], 5)` doctest — `[normal(2); 3]` capped at 5 on slots `{0, 2}`, bit-map `[2,2,1,1,0,0, 2,2,1,1,0,0, 2,1,1,0, 1,1,1,…]` with both capped blocks cut short mid-round — is a `#guard`, alongside a minimal mid-block-cut case, all-capped `Owned`/`Valid` ranges, weighted+capped round-trips, and two degeneration lemmas (`weightedCappedRoundRobin_one_slotOf` recovers `cappedRoundRobin`, `_none_slotOf` recovers `weightedRoundRobin`). All axiom-clean. `BitInterleaveTiny` is the TINY output-type `BitAssignment` (Malachite `BitDistributorOutputType::tiny()`): `tinyAssignment isTiny w ht hn hw` gives the tiny slots the RULER positions — `i` with `i + 1` a power of two, `{0, 1, 3, 7, 15, …}` (computable test `isRulerPos i = decide (i + 1 = 2 ^ i.size)`, spec `isRulerPos_iff`; NB `i = 0` AND `i = 1` are both ruler positions) — rotating in DECREASING slot order starting from the LAST tiny slot (`i = 0` goes to the last tiny; the `[normal(2), tiny()]` bit-map doctest `[1, 1, 0, 1, 0, 0, 0, 1, …]` is a `#guard`), so a tiny component grows like `(log k)^(1/tinyCount)`; the normal slots take the non-ruler positions in the `weightedRoundRobin` rotation. Closed forms: the `r`-th ruler position is `2 ^ r - 1` with the rank read back by `Nat.size` (`size_two_pow_sub_one`), so the tiny side is `roundRobin tinyCount` conjugated by `r ↦ 2 ^ r - 1` and the `Finset.orderEmbOfFin` slot embedding `tinyEmb`/`tinyIdx`; the non-ruler rank of a non-ruler `i` is `i - (i + 1).size` (`(i + 1).size` counts the rulers `≤ i`), with inverse `nonRulerPos n = n + rulerBlockIdx n + 1` where the inter-ruler block index `rulerBlockIdx` (the unique `s ≥ 1` with `2^s - s - 1 ≤ n < 2^(s+1) - s - 2`) is a `Finset` count in the `weightBlockIdx` style (uniqueness `rulerBlockIdx_eq`, spec via `Nat.find`, monotone; generic helper `two_pow_add_le : a ≤ b → 2 ^ a + b ≤ 2 ^ b + a`) — so the normal side is `weightedRoundRobin (normalWeights)` conjugated by `nonRulerPos`/the non-ruler rank behind `normalEmb`/`normalIdx`. Signature: an `isTiny : Fin m → Bool` mask plus weights `w : Fin m → ℕ` read only on normal slots (Malachite stores weight 0 on tinys), with hypotheses `0 < tinyCount` (the all-normal case has DIFFERENT semantics — no reserved positions — use `weightedRoundRobin`), `0 < normalCount` (Malachite panics on all-tiny), and positive normal weights; the four laws reduce to the `roundRobin`/`weightedRoundRobin` laws through the ruler characterizations, so the bijection is FREE. Convenience 2-slot assignments `fairPairAssignmentTinyFirst`/`fairPairAssignmentTinySecond` and builders `ExhaustiveGenerator.fairPairGenTinyFirst`/`fairPairGenTinySecond` (via `fairPairGenWith`). Guards: the exact `[normal(2), tiny()]` bit-map doctest (32 positions), a two-tiny rotation table pinning the decreasing start (`twoTinyDemoAssignment`, `[2, 0, 1, 2, …]`), a tiny+weighted-normals table, the logarithmic tiny stream (`[0, 1, 2, 3, 0, 1, 2, 3, 4, …]`, `≤ 7` through `k = 127`, first `8` at `k = 128` — the Rust `bit_distributor_sequence(tiny(), normal(1))` growth claim), a 30-pair `[tiny, normal]` prefix over `AzNat × AzNat` with deep spot check `gen 100 = (0, 13)`, and `interleave`/`deinterleave` round-trips. `FairWeighted` exposes the weighted enumerations as USE-SITE builders (weights are call-site parameters, so builders, NOT instances — the defaults stay weight-1): `ExhaustiveGenerator.fairPairGenWeighted wA wB …`/`fairTripleGenWeighted`/`fairQuadrupleGenWeighted` over the assignments `fairPairAssignmentWeighted` etc., each an application of the new ASSIGNMENT-GENERIC builders `fairPairGenWith (P : BitAssignment 2)`/`fairTripleGenWith`/`fairQuadrupleGenWith` (factored out of `FairPairs`/`FairTuples`; `fairPairGen`/`fairTripleGen`/`fairQuadrupleGen` are now their weight-1 specializations) — pair weights `(p, q)` give component growth `~k^(p/(p+q))`/`~k^(q/(p+q))`. Guards: hand-derived weighted pair prefixes for weights `(1, 2)` and `(2, 1)` over `AzNat`, deep imbalance spot checks (`gen 63 = (3, 15)`, `gen 100 = (3, 16)`), a weighted `(1, 1, 2)` triple table with `gen 63 = (1, 1, 15)`, and `interleave`-computed index round-trips. This COMPLETES the planned BitDistributor port surface (chunks 1–5); tiny output types (`BitInterleaveTiny` above) and the fast rank/unrank (`CompressFast` above, chunk 4d) have since landed, leaving the weighted-capped assignment as the flagged extension. `Stream` — `StreamFor g`, the sequential COMPUTE rail (chunk C1 of the caching layer): computable iterator data (`σ`/`init`/`next`) tied to the pure spec by the bridge law `emits : ∀ n, (emitAt next init n).1 = g.gen n` (`emitAt` = `n`-fold `advanceN`, then step), with `firstNStream` collecting a prefix in ONE forward pass and provably equal to `firstN` (`firstNStream_eq_firstN`). Streams: `ofGen` (trivial, state = index, total coverage); the five Calkin–Wilf rational streams (`positiveRationalsStream` … `rationalsStream`, state = the Stern–Brocot pair in a reachability-carrying `CWState`, at most one `sternBrocotStep` per position — `firstN n` drops from O(n²) to O(n) bignum steps; pinned by the doctest prefixes plus a 300-term guard with spot value `18/25`); `compressStream` (state = `CompressState` = compressed index + raw scan position with a `rankSpec` invariant, each `next` resumes the raw scan via `Nat.find`, so a prefix is ONE pass over the raw counters — key lemma `unrank_eq_find`; exercised by the hole-y `holeyDemoGen`/`holeyDemoCompressed` demo); and cheap exemplars `naturalsStream` (`+ 1` per step instead of re-running the limb-decomposition `AzNat.ofNat` per index), `integersStream` (zig-zag by negate/increment via `zigZag`), `azNatRangeStream` (current value + remaining count). Streams for the FAIR COMPOSITES are the cached drivers of `Cache` (the `IteratorCache` port): `GenCache s` wraps a component stream in an Array-backed fill-forward cache — data `state`/`cache` plus the `Prop` invariant `state = advanceN … cache.size ∧ ∀ i < size, cache[i] = gen i` — with `get i` reading covered indices for free and otherwise filling forward one `next` per new entry (`get_fst : (c.get i).1 = gen i`, `get_snd_cache_size`: any access pattern touching indices `≤ M` costs `≤ M + 1` stream steps TOTAL; no Malachite `done` flag — `Option` entries mark exhaustion and `next` is total). On top: `StreamFor.map` (transport along `mapGen`) and the cached drivers `fairPairFirstNCached`/`fairTripleFirstNCached`/`fairQuadrupleFirstNCached`/`fairVecFirstNCached` (one counter walk, per-component caches threaded through the fold, each component value computed ONCE — the vec driver shares a single cache across all coordinates), each PROVEN equal to the spec rail at instance level (`… = firstN _ n`, e.g. `fairPairFirstNCached_eq_firstN`) via assignment-generic walker laws; plus the capped siblings `fairPairCappedFirstNCached` / `fairTripleCappedFirstNCached` / `fairQuadrupleCappedFirstNCached` / `fairVecCappedFirstNCached` on the RAW capped builders (laws `fair*CappedFirstNCached_eq` against `fair*GenCapped`'s prefix — the public capped instances are hole-compressed, so their prefixes are the walker run until `n` values accumulate; the vec driver threads one shared cache across coordinates and reconstructs each vec through the capped validity-and-`isSome` guard). Guards replay the Z-order tables and the motivating Calkin–Wilf case (each rational computed once; 100-pair run pinned to the spec rail).

<a id="core-335"></a>
### `FoerSequence/`

Finite-Or-Eventually-Repeating sequences over `[DecidableEq T]` (a Lean port of Malachite's `RationalSequence`): a `FoerSequence T` denotes `nonRepeating ++ (repeating cycled forever)`, stored in a *unique canonical (reduced)* form — `repeating` at its minimal period and no trailing `nonRepeating` element absorbable into the cycle. Core list algorithms `minRepeatingLen` (smallest divisor-period, via `find?` over `range' 1 (len/2)` with the adjacent-difference period check `periodicB`), `trailingCount`/`trailingMatch` (cyclic reverse-match count), `foerIsReduced` (the checkable invariant), and `reduce` (canonicalization: truncate to minimal period, then absorb + `rotateRight` trailing matches). The canonicalization guarantee **`reduce_isReduced`** is fully proved (pure 3-axiom) — resting on the reusable periodicity theory `HasPeriod`/`hasPeriod_take_compose` (period composition), `hasPeriod_rotate`/`minRepeatingLen_rotate` (rotation-invariance of the minimal period), `minRepeatingLen_take` (truncation idempotence), and the `trailingCount_stop`/`trailingMatch_reduce` "no residual match after absorption" lemmas. The bundled type carries the invariant proof; smart constructors `ofLists`/`ofList` canonicalize, with accessors `isEmpty`/`isFinite`/`len`/`componentLen`, `get`, `mutate`/`set` (expand-then-`reduce`), a `ToString` matching Malachite's `Display` (`[1, 2, [3, 4]]`), and `#guard`s translating the Rust doctests.

<a id="core-336"></a>
### `AzPolynomial/`

- Dense univariate polynomials over a semiring `R`, stored as `Array R` with a trailing-nonzero invariant.
- Includes add, mul (basecase + Karatsuba), negation, scalar multiplication, multiplication by `X^n` (`mulXPow`), truncation (`truncate`, BPR Notation 1.16), derivative, evaluation, composition (Horner), exponentiation (sliding-window), quotient/remainder (Euclidean division), signed pseudo-remainder (`pRem`, works over any `CommRing`), root bounds, the Sturm sequence (`sturmSequence`, BPR Chapter 2.2), parsing, and `toString`.
- **Multiplication** (restructured 2026-11-24): `*` on `AzPolynomial R` — and with it the ring structure — is the product of the class `AzPolynomialMulConfig R`, which holds an implementation `dmul` *and the law* `dmul_eq : dmul p q = mulBasecaseFold p q` (`mul_eq_mulBasecaseFold`, from which `toPoly_mul`).
- So the algorithm is chosen by the coefficient type, every statement about `*` holds for whichever algorithm that is, and code generic in `R` (statements and algorithms alike) takes `[AzPolynomialMulConfig R]`.
- There is no generic default instance: each coefficient type has exactly one, so generic code cannot silently fix an algorithm.
- `FastMul.lean` has the instances for `AzInt`, `AzNat`, `AzRat`, `AzZMod m`, `ℤ`, `ℚ` (a file multiplying polynomials over these imports it) and the ready-made values `.karatsuba`/`.karatsubaWith t`; `Mul.lean` has `.basecase` and the instance for polynomials over polynomials; `AzMvPolynomial`, `AzPolyMod` towers and the GCD-ring tower (`GcdRing.mulConfig`) carry schoolbook instances.
- Every instance takes the schoolbook product for short factors after a test on the sizes alone, so that the kernel can still evaluate small products.
- Theorems in a section with the config that do not use it need `omit [AzPolynomialMulConfig R] in` (the unused-section-variable linter).
- Timed 2026-11-24 (`benchmark poly_default`, generic code run with the type's config and with `.basecase`, which is what every product was before): `*` over `AzInt` with 60-bit coefficients 1.2 / 1.9 / 2.6 / 3.6 / 4.8 / 7.0 times faster at 8 / 16 / 32 / 64 / 128 / 256 coefficients; `p ^ 5` 1.0 / 1.7 / 3.2 times at 8 / 32 / 128; `powModByMonic` over `AzZMod m` (the power in `AzPolyMod`) only 1.04–1.2 times for a 60-bit and 1.2–1.4 times for a 250-bit modulus, because the reduction `modByMonic` (schoolbook, one polynomial allocated per quotient coefficient) dominates — a fast reduction is the next step there.
- APR-CL (`isPrime`), the Cauchy-index benchmark and the ECPP generator are unchanged (old and new binaries alternated): their hot paths do not multiply `AzPolynomial`s.
- **Remainder modulo a monic polynomial in place** (2026-11-24, `DivModByMonic.lean`): `modByMonicFast` runs the steps of `modByMonic` on the coefficient array of the remainder (`subScaledLoop`: one pass `b[k+i] -= c·f[i]`, then the trailing zeros are dropped) instead of building `c·Xᵏ·f` and a new remainder at every step, and builds no quotient; `modByMonic_eq_modByMonicFast` proves `@modByMonic = @modByMonicFast` for every divisor, monic or not, and is tagged `@[csimp]`, so the compiler runs the in-place version wherever `modByMonic` is called (`AzPolyMod`'s reduction, hence `powModByMonic` and the finite field factorization) while the theory keeps talking about `modByMonic`.
- Timed 2026-11-24 (`benchmark poly_default`): `powModByMonic` with a 60-bit modulus went from 4.9 / 194 / 10 420 ms to 1.84 / 25.1 / 382 ms at degree 8 / 32 / 128 (2.7 / 7.7 / 27 times), with a 250-bit modulus from 57 / 1340 / 44 520 ms to 45 / 661 / 9920 ms (1.3 / 2.0 / 4.5 times).
- One reduction at degree 128 is now 2.9 ms (60 bits) and 18 ms (250 bits) against 89 and 88 ms, but still 7–9 times the Kronecker product next to it (0.41 and 1.9 ms): a reduction by a precomputed inverse (two products) is the next step.
- **Reduction by a precomputed inverse** (2026-11-24, `ModByMonicInv.lean`, proofs `Equiv/ModByMonicInv.lean`): for monic `f` of degree `d`, `invRev f` is the power-series inverse of the reversed `f` modulo `X^(d−1)` (`invRev_spec`), and `modByMonicInv f g P` reduces a `P` of degree at most `2d − 2` by two polynomial products — the quotient from the top `d − 1` coefficients of `P` times `g` (`quotByInv`, `toPoly_quotByInv`: it is `P /ₘ f`; the Mathlib-level statement is `divByMonic_coeff_of_inverse`), then `P − q·f` — falling back to `modByMonic` outside that range; **`modByMonicInv_eq`**: `modByMonicInv f (invRev f) P = modByMonic P f` for monic `f`.
- Used by `AzPolyMod`'s powers: `powFast`/`powAzNatFast` compute the inverse once and run the sliding-window power with `mulInv` (`mulInv_invRev : mulInv (invRev f) a b = a * b`) when `useInv f`: `f` is monic and has at least as many coefficients as the multiplication config of the coefficient type asks for — the class field `AzPolynomialMulConfig.invThreshold : Option ℕ`, `none` by default and for every quadratic product (two schoolbook products cost more than the in-place division: measured 1.6 times slower), `some 9` for `AzZMod m`; `pow_eq_powFast` and `powAzNat_eq_powAzNatFast` hold for every `f` and are `@[csimp]` (stated before the `Pow` instances, which therefore compile to the fast powers), so every `a ^ n` in `AzPolyMod` runs them.
- Timed 2026-11-24 (`benchmark poly_default`; `"parts:1"` compares the plain and the inverse-based power at every degree): `powModByMonic` over `AzZMod m`, exponent of the size of the modulus, at degree 8 / 32 / 128 — 60-bit modulus 1.6 / 10.1 / 120 ms (in-place reduction alone 1.8 / 25 / 382 ms; before both 4.9 / 194 / 10 420 ms), 250-bit modulus 40 / 350 / 3030 ms (45 / 661 / 9920; before 57 / 1340 / 44 520).
- Only powers benefit — a single product in `AzPolyMod` has nowhere to keep the inverse — and `invRev` is still the quadratic recurrence.
- **Monic gcd over a field by Euclid** (2026-11-24, `GcdEuclid.lean`): `gcdMonicEuclid` — the divisor made monic at every step by one inversion and a scalar multiplication (`monicizeFast`), the remainder by `modByMonic` (in place) — has the value of `gcdMonic` for all inputs (`toPoly_gcdMonicEuclid`: Mathlib's normalized gcd; `gcdMonic_eq_gcdMonicEuclid`, `@[csimp]`), so `gcdMonic` (defined through the signed subresultant sequence) compiles to it in every file that imports `GcdEuclid.lean` (the factorization files do).
- Timed 2026-11-24 with `benchmark poly_factor` (factorization over `𝔽_p`, `p = 1000003` and `1000000007`, with one round's pieces): at degree 64 one `gcd(h − X, f)` went from 20.6 to 1.2 ms and `factorization` from 562–609 to 140–165 ms (`p = 1000003`) and from 681–807 to 245–389 ms (`p = 1000000007`); at degree 32 from 94 to 29–31 ms and from 320 to 123 ms.
- The power `h^p mod f` (2.7 and 8.5 ms at degree 64) is now the larger piece of a round again; `factorizationLoop` has no early abort (a factor of degree above `deg/2` is found only after that many rounds).
- **Kronecker substitution** (`Kronecker.lean`): the coefficients packed `w` limbs apart with `AzNat.kroneckerPack`, one `AzNat` product, the coefficients read back.
- Three proven variants: `mulKronecker` over `AzZMod m` (each block reduced modulo `m`), `mulKroneckerNat` over `AzNat` (width from the largest limb count), `mulKroneckerInt` over `AzInt` (a signed packed number per factor, an offset `∑ 2^(64w−1)·2^(64wk)` that makes every block nonnegative).
- Used by the `FastMul.lean` instances as measured with `benchmark poly_kronecker` (2026-11-23): over `AzZMod m` from `kroneckerThreshold = 3` coefficients (1.05–13 times faster than Karatsuba, more for small moduli and long factors); over `AzInt` for coefficients of at most 4 limbs and at least `8s` coefficients (`useKroneckerInt`, up to 2.6 times); over `AzNat` from `4s + 4` coefficients (`useKroneckerNat`, up to 5 times against the schoolbook product); `s` is the largest limb count, and both factors must be dense (`kroneckerDense`).
- **Two points, squares, one-limb reduction** (2026-11-25). Profile of one product over `AzZMod m` (`benchmark poly_kronecker 100 "split:1"`): the `AzNat` product is 50–90 % of the time from 16 coefficients on, the per-block `% m` 10–45 % (most at short lengths), packing and reading under 10 %.
- Three changes, all behind the same theorems (`toPoly_mulKronecker`, `toPoly_mulKronecker2`).
- (1) *Squares*: both Kronecker products test `p = q` and then pack once and call `AzNat.square` (0.65–0.75 of the product).
- (2) *Two points* (`mulKronecker2`; arithmetic in `Theory/Kronecker.lean`, independent of limbs: `evenPart`/`oddPart`, `eval_eq_even_add_odd`, `eval_neg_eq_even_sub_odd`, `two_mul_evenValue_mul`, `two_mul_oddValue_mul`; limb functions in `AzNat/Kronecker2.lean`, values in `AzNat/Equiv/Kronecker2.lean`): the factors are evaluated at `B = 2^(64w)` and `−B` for `w` half the one-point width (`kroneckerEvalPair`: even and odd coefficients packed `2w` limbs apart, sum and signed difference), the two pairs of values multiplied, and `(u ± v)/2` (`kroneckerHalves`) hold the even and the odd coefficients of the product without overlap (`kroneckerCoeff2`) — two products of half the size instead of one.
- Used when `useKronecker2`: one-point width even or at least 7, at least 3 coefficients and 64 limbs in the shorter packed factor, at most 12000 limbs in the longer; there it takes 0.75–0.93 of the one-point time (0.75–0.8 for even width from 128 limbs), below it the extra linear passes (about 7 ns per limb each) cost more than the products save.
- (3) *One-limb moduli* (`kroneckerRead`, `kroneckerRead2`; `AzNat/BlockRem.lean`, values in `AzNat/Equiv/BlockRem.lean`): the blocks are reduced where they lie by `blockRemsMod` — the loop of the one-limb division without its quotient (`modLimbPre`, proven the remainder of `divModLimb`), shift, normalized divisor and reciprocal computed once — instead of an `extract`, an `ofLimbs` and a `%` per block: a product of 8 coefficients went from 2.57 to 2.24 µs (20-bit modulus), 4.58 to 3.30 µs (60 bits), 7.09 to 4.53 µs (64 bits).
- A first version that ran `divModLimb` itself on each block (reciprocal per block, quotient written) was slower than before at 20–30 bits.
- End to end (`benchmark poly_default 1 "nobase:1"`, `x^m mod f` with the old config kept in the benchmark as `configOld`, ms new / before): 20-bit modulus degree 8 / 32 / 128: 0.26 / 0.29, 1.31 / 1.53, 10.1 / 11.3; 60 bits: 1.12 / 1.57, 7.64 / 10.0, 98.7 / 119.6; 64 bits: 1.73 / 2.68, 14.0 / 19.0, 136 / 163; 120 bits: 6.83 / 6.91, 42.2 / 55.3, 336 / 474; 250 bits: 31.7 / 32.8, 228 / 317, 1985 / 2718; 500 bits: 156 / 199, 1314 / 1890, 11128 / 15576.
- **Prepared divisors for moduli of two or more limbs: measured and removed** (2026-11-25; `blockReduce`, the common reader behind `kroneckerRead` and `kroneckerRead2`, is one-limb division or block by block).
- Version 1 (blocks divided in place by `recursiveDivModLimbsArr`, divisor normalized once): 0.96–1.02 of block by block for three or more limbs, 4–20 % slower for two.
- Version 2 (block copied into one buffer, reciprocal computed once and passed to `divModLimb2.go` or to the two-limbs-per-pass loop `goFast`): products 0–5 % faster (10–12 % at 128 bits), 5–20 % slower at length 2, modular powers unchanged within noise.
- Lessons: the division itself is the cost of a reduction, not the copy, comparison, normalization and reciprocal around it; a quotient longer than the divisor is computed in two pieces (trim zero top limbs); a `let` array before an `Array.ofFn` closure was rebuilt per block (make it a function argument); the one-limb loop `schoolbookDivModLimbs.go` is 40–60 % slower than what `%` runs.
- Barrett reduction, prototype only (`benchmark az_nat_barrett 1`, unproven, on `AzNat` operations, compared with `%`; TIMED 2026-11-26, ns per reduction of a `2n`-limb product, `%` / Barrett / one multiplication): 2 limbs 318 / 319 / 80; 3: 466 / 386 / 125; 4: 552 / 550 / 163; 8: 1190 / 1292 / 450; 16: 2764 / 3132 / 1251; 32: 7845 / 9397 / 4175 — no gain; no correction subtraction was needed in 2000 operands at any size.
- The existing low product `mulSchoolbookModPow2` of `n + 1` limbs costs more than a full `n × n` product (1370 against 1251 ns at 16 limbs: a one-row loop against the two-row multiplication), so a gain would need new two-row short-product loops (high and low) at limb level, in the best case about one multiplication plus overhead per reduction.
- Not built. Not done: low short products in the reduction by inverse (`AzNat.mulLow` with threshold 32 takes 0.69–0.78 of a full product from 64 limbs on, `benchmark poly_kronecker 100 "low:1"`, about what the two-point product already gives, so the gain needs a two-point low product).

<a id="core-337"></a>
### `AzMvPolynomial/`

- Sparse multivariate polynomials over `R` in variables `σ`, stored as a sorted array of monomials (descending by monic part).
- Supports multiple monomial orderings (lex, deglex, degrevlex). Includes add, mul (naive + optimized), negation, scalar multiplication, partial derivative, evaluation (`eval`, plus generic `eval₂`/`aeval` into any commutative semiring or `R`-algebra), exact division, monomial exponentiation, rename, map, merge-sorted operations, `bind₁`/`bind₂`/`join₂` substitution, `finSuccEquiv` (both computable directions: `AzMvPolynomial (n+1) R ord ↔ AzPolynomial (AzMvPolynomial n R ord)`), and the multivariate gcd suite over `AzInt` in `Gcd.lean` (`AzMvPolynomial.gcd`: full descent to the nested univariate tower `NestedPoly n`, recursive `NormalizedGcd` there — see `AzPolynomial/GcdTower.lean` — and ascent back; plus `normalized`, first-variable `content`/`primitivePart`, `isPrimitive`, fraction-field `coprime` (with `coprime_toAzMvPolynomial`: univariate-lift preservation), fraction-field `isSquarefree` (gcd of `P` with its whole gradient `squarefreeGradientGcd` is a nonzero constant), and the canonical pair `gcdGcdFreePart = (g, P/g)`).
- `IntContent.lean` adds the full-content helpers over `AzInt` (`leadingCoeff`, `intContent`, `signedIntContent`, `primPos`) — with `Equiv/IntContent.lean` proving `leadingCoeff_mul` (leading coeff multiplicative, no Gauss) — backing the factored canonical form of `AzMvRationalFunction` (`AzMvRationalFunction/Basic.lean`: the multivariate `AzRationalFunction` analogue — `factor·num/den` with primitive, positive-leading, coprime parts; structure + normalizer `ofNumDen` + conversions, canonicity proofs deferred).

<a id="core-338"></a>
### `AzVector/`

Fixed-length vectors wrapping Lean's `Vector R n`. Includes addition, negation, subtraction, scalar multiplication, dot product, cross product, and basis vectors. Strings as Malachite's `Vector`: `"(e₀, e₁, …)"` (`AzVector.toChars`/`parseChars`, round trip `parseChars_toChars`); matrices as Malachite's `Matrix`: `"[r₀; r₁; …]"` with comma-space-separated rows, and `"[]_{m,n}"` when there are no entries (`AzMatrix/Parse`).

<a id="core-339"></a>
### `AzMatrix/`

Fixed-size `m × n` matrices wrapping `Vector (Vector R n) m`. Includes addition, negation, subtraction, scalar multiplication, matrix multiplication, matrix-vector multiplication, transpose, row/column access, Gaussian elimination (`gauss`, BPR Algorithm 8.15, early-abort; `gaussSteps`, indexed step iteration), row-echelon reduction (`rowEchelon`, always upper-triangular), determinant via Gauss (`det`), determinant via Bareiss recurrence (`bareissDet`, BPR Algorithm 8.16, fraction-free over a domain), the Bareiss block/minor (`bareissBlock`, `bareissMinor`, `principalMinor`; BPR Notation 8.19), the computable symmetry test (`isSymmetricB`/`isSkewSymmetricB`, proven `= (toMat M).IsSymm` in `AzMatrix/Equiv/Symmetric`), trace and trace-of-product (`trace`, `traceMul`), and the characteristic polynomial via baby-step/giant-step Newton sums (`charPoly`, BPR Algorithm 8.17, over a field; proven equal to Mathlib's `Matrix.charpoly` in `AzMatrix/Equiv/CharPoly` via the eigenvalue-power-sum identity `Module.End.trace_pow_eq_sum_roots_pow`).

<a id="core-340"></a>
### `AzFermat/`

Integers modulo `2^N + 1` (the coefficient ring of the Schönhage–Strassen multiplication), as canonical `AzNat` residues in `[0, 2^N]`: `add`/`sub`/`neg` with one conditional correction, `reduceSplit`/`reduceAny` (`hi·2^N + lo ≡ lo − hi`), `mulWith mulFn` (a caller-supplied `AzNat` multiplier, reduced), `mulPow2 t`/`divPow2 t` (shifts, since `2^N ≡ −1` and `2^{2N} ≡ 1`), and in `FFT.lean` Algorithms 2.2/2.3 of Brent–Zimmermann on arrays of residues with root `2^e` (`forwardFFT`: natural to bit-reversed order; `backwardFFT`: back).

<a id="core-341"></a>
### `AzFormula/`

Computable first-order formulas over `AzFieldAtom` (field atoms using `AzMvPolynomial`). Provides computable free-variable computation, bound-variable computation, sentence checking, formula constructors, variable renaming, negation normal form (`toNNF`), prenex normal form conversion (`toPrenex`), and noncomputable realization. Generic `AtomVars`, `AtomRename`, `AtomRealization` typeclasses. Modular simplification passes (`elimDoubleNeg`, `elimVacuousQuantifiers`).
