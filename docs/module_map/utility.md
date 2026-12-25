# Module map details: Utility modules

The full entries behind the one-line rows of [`module_map.md`](../module_map.md).

<a id="utility-422"></a>
### `Rounding/`

- Abstract rounding framework. `RoundingMode` (`Floor`/`Ceiling`/`Down`/`Up`/`Nearest`, with a negation involution swapping `Floor`/`Ceiling`) and the `RoundingTarget S` typeclass on subsets `S : Set EReal` (`S` contains a real, every real has a greatest element of `S` below it and a least element above it, plus `tiebreak : NeighborPairs S → Bool` for `Nearest`, defined only on the **neighboring pairs** — reals `a < b` of `S` with nothing of `S` between them, the only pairs that can tie; `false` picks the first). Ties go through `tieChoice` (`tie_cases`: a tie is either `F = C` or a real neighboring pair; `mem_neighborPairs_floor_ceil`, `val_tieChoice_floor_ceil`, `tieChoice_of_val_eq`, `tieChoice_mem`, `val_roundFloor_of_neighbor`/`val_roundCeiling_of_neighbor`). `SymmetricRoundingTarget` adds `0 ∈ S`, negation closure, and `tiebreak_neg` (the mirror pair `(−b, −a)` gets the opposite choice; `neg_mem_neighborPairs`), yielding the symmetry theorem `round_neg`.
- Instances: ℤ (`intSet`; neighbors are `(n, n + 1)`, `neighborPairs_intSet`; ties to even, `val_tieChoice_intSet`), ℕ∪{−∞} (`natBotSet`, ties to even, `val_tieChoice_natBot`; bare ℕ proven *not* a target), bounded integer ranges with ±∞ (`intIccBotTopSet a b`, for `[Fact (a ≤ b)]` so that the set contains a real), `UInt64`/`Int64` ranges (`uInt64BotTopSet`/`int64BotTopSet`), and ℝ (trivially; no neighboring pairs, `neighborPairs_realSet`); ℚ proven *not* a target (density without order-closedness fails at irrationals).
- Bridges/helpers: `NatBotInt` (`natBotSet` and `intSet` rounding agree on nonnegative reals), `NatDivPow` (shared lemmas for rounding `v / 2^sh`).
- This is the correctness spec for the computable rounding operations `divRound`/`shiftRightRound` in `UInt64/`, `AzNat/`, `AzInt/` and for `AzRat.round`.
- `Rounding/Extent`: how large a target must be. It contains `+∞` or arbitrarily large reals (`top_mem_or_unbounded_above`), likewise `-∞` (`bot_mem_or_unbounded_below`); a finite target contains both (`bot_mem_and_top_mem_of_finite`); every target has at least three elements (`three_le_encard`), one with exactly three is `{-∞, r, +∞}` (`eq_triple_of_encard_eq_three`), and `{-∞, 0, +∞}` attains the bound (`exists_encard_eq_three`).
- `Rounding/Sci` and `Rounding/SciPrecision` add the targets of `toSci`: `scaleSet b s` (multiples of `b^(−s)`; `val_round_scaleSet`: rounding is integer rounding of `x · b^s` scaled back) and `precisionSet b p` (numbers with at most `p` significant base-`b` digits; `val_round_precisionSet`: for `x ≠ 0` it is integer rounding at the local scale `b^(⌊log_b |x|⌋ − p + 1)`, tiebreak to the even coordinate, `precTiebreak`); neighbors are consecutive at their local scale (`precNeighbor_coords`), so `precisionSet` is moreover a `SymmetricRoundingTarget` (`precisionSymmetricRoundingTarget`), and `round_neg` applies.
- `Rounding/IntPrecision`: `intPrecisionSet p`, the integers with at most `p` significant bits, as a `RoundingTarget` (floor/ceiling are the integer floor/ceiling below `2^(p−1)` and the `p`-bit ones from there on; tiebreak `ipTiebreak`, the parity rule at the local scale floored at `1`), with the characterizations `val_round_intPrecision_small` (`= round intSet`, ties to even) and `val_round_intPrecision_large` (`= round (precisionSet 2 p)`) — the specification of `AzBigExpFloat.roundToIntegerPrecRound`.
- `Rounding/IntNearest`: facts about `round intSet .Nearest` (`abs_sub_toInt_round_nearest_le`, `abs_toInt_round_nearest_sub_le`: it is a nearest integer; `toInt_round_nearest_half`: ties to even) and `NearestTernary y R o` (a nearest integer with an exact tie resolved by a ternary) with `toInt_round_nearest_of_ternary`: re-rounding a nearest rounding on a finer grid that contains the coarse grid and its midpoints, with the ternary, equals direct nearest rounding — the double-rounding repair behind `AzBigExpFloat/Float64Emulate`.

<a id="utility-423"></a>
### `Theory/Transcendental/Exp`

**Hermite's theorem**: `e` is transcendental (`transcendental_exp_one : Transcendental ℚ (Real.exp 1)`, also over `ℤ`), from Mathlib's `LindemannWeierstrass.exp_polynomial_approx` applied to `rootsPoly n = ∏ (X − k)`: a relation `∑ a_k e^k = 0` gives the integer `E = a₀nₚ + p∑ a_k gₚ(k)` with `|E| ≤ (∑|a_k|) c^p/(p−1)! < 1` for a large prime `p`, so `p ∣ a₀ nₚ`, contradiction (`aeval_exp_one_ne_zero`). Corollaries: `transcendental_exp_nat`, `transcendental_exp_rat` (`e^q`, `q ≠ 0`), `irrational_exp_one`, `irrational_exp_rat`, `irrational_log_rat` (`ln r`, `r ∈ ℚ_{>0}∖{1}`), `irrational_log_two` — the termination certificate for the `AzBigExpFloat` constant `ln 2`.

<a id="utility-424"></a>
### `Theory/Transcendental/Ramanujan`

**`e^(π √163)` is not an integer, but within `10^(−12)` of `640320³ + 744` — by computation**: the kernel evaluates `ramanujanPrecRound 110 .Floor`/`.Ceiling` (`decide +kernel` on `ratData`, the sign/numerator/denominator of the result; about 4 minutes each), `ramanujanPrecRound_eq_or` + `roundVal_floor_err`/`roundVal_ceiling_err` + `toVal_of_toAzRat?` turn the rounded floats into `⌊x⌋₁₁₀ ≤ x ≤ ⌈x⌉₁₁₀` (`toVal_of_ratData`), and two rational comparisons with 34-digit numerators finish `ramanujan_gt`/`ramanujan_lt`; corollaries `ramanujan_near_integer`, `ramanujan_not_integer`, `floor_ramanujan`. No `native_decide`, no big-operand `norm_num` certificates.

<a id="utility-425"></a>
### `Theory/Transcendental/EulerGamma`

**Sweeney's formula for Euler's constant** (1963): `eulerMascheroni_eq_sweeney : γ = ∑' k, sweeneyTerm n k − ln n − E₁(n)` for `n ≥ 1`, `sweeneyTerm n k = (−1)^k n^(k+1)/((k+1)(k+1)!)`, `expIntegralE1 n = ∫_n^∞ e^(−t)/t dt`, from Mathlib's `γ = −∫₀^∞ ln t e^(−t) dt`: the integral over `(n, ∞)` by parts (`integral_log_mul_exp_neg_Ioi = e^(−n) ln n + E₁(n)`), the one over `(0, n]` by the exponential series and `∫₀^n t^k ln t = n^(k+1) ln n/(k+1) − n^(k+1)/(k+1)²` (`integral_pow_mul_log_Icc_zero`, dominated convergence in `hasSum_integral_log_mul_exp_neg`), and `∑ (−1)^k n^(k+1)/(k+1)! = 1 − e^(−n)`. Bounds: `0 ≤ E₁(n) ≤ e^(−n)/n` (`expIntegralE1_nonneg`, `expIntegralE1_le`), the terms halve from `k ≥ 2n` (`abs_sweeneyTerm_succ_le`), `n^m/m! ≤ e^n (1/2)^(m−2n)` and `e^n ≤ 4^n`, so **`abs_tsum_sweeneyTerm_sub_sum_le`**: the tail after `N ≥ 4n` terms is at most `2^(4n−N)`. The computation is `AzBigExpFloat/EulerGamma`.

<a id="utility-426"></a>
### `Theory/Transcendental/Catalan`

**Catalan's constant** `catalanConstant = ∑ (−1)^j/(2j+1)²` and **Ramanujan's formula** `G = (π/8) ln(2 + √3) + (3/8) ∑ 1/((2k+1)² C(2k,k))` (`catalanConstant_eq_log_add_tsum`), proved from first principles: `∫₀¹ ln t/(1+t²) = −G` (`integral_log_div_one_add_sq`), `∫₀^{π/4} ln tan = −G` (`integral_logTan_pi_div_four`), the triplication `ln tan 3x = ln tan x + ln tan(π/3 − x) + ln tan(π/3 + x)` (`logTan_three_mul`) ⇒ `∫₀^{π/12} ln tan = (2/3)∫₀^{π/4} ln tan`, integration by parts ⇒ `∫₀^{π/6} φ/sin φ = (4/3)G − (π/6) ln(2+√3)` (`integral_inv_sinc`), the generating function `∑ w_k (2 sin φ)^{2k+1} = 2φ/cos φ` of `w_k = 1/((2k+1)C(2k,k))` (`hasSum_wallisCoeff_mul_pow`, via Wallis' integrals), and term-by-term integration (`hasSum_catalanTerm`). With `ln(2+√3) = 2√3 ∑ 1/((2k+1)3^{k+1})` (`hasSum_atanhSqrtThreeTerm`): `catalanConstant_eq : G = (√3π/4) ∑ atanhSqrtThreeTerm + (3/8) ∑ catalanTerm`. Tails `tsum_catalanTerm_sub_sum` (`∈ [0, (4/3)4^{−N}]`), `tsum_atanhSqrtThreeTerm_sub_sum` (`∈ [0, (1/2)3^{−N}]`), generic `tail_le_of_ratio`.

<a id="utility-427"></a>
### `Theory/Transcendental/DigammaStirling`

**The asymptotic series of `ψ` with its remainder, in tangent numbers**: `psiCoeffT k = T_k / (4^(2k) − 2^(2k))` (`psiCoeffT_eq`: `= (2k − 1) stirlingCoeffT k`; `psiCoeffT_pos`, `bernoulli_div_eq_psiCoeffT`: `B_{2k}/(2k) = (−1)^(k+1) c_k`; `psiCoeffT_one`), `psiTermT`, `psiNu x = ψ(x) − ln x + 1/(2x)`, `psiRem_eq_psiNu_sub`, **`psiNu_eq_sum_add`** (`ν(x) = ∑_{i<n−1} t_{i+1}(x) + r`, `0 ≤ (−1)^n r ≤ c_n / x^(2n)`, every `n ≥ 1`, from `DLMF.dlmf_5_11_ii_psi_real`); `psiR_bounds` (`ln x − 1/(2x) − 1/(12x²) ≤ ψ(x) ≤ ln x − 1/(2x)`), `psiR_near_zero` (`−1/x − 2 < ψ(x) < −1/x` for `0 < \|x\| ≤ 1/4`).

<a id="utility-428"></a>
### `Theory/Transcendental/BarnesG`

**The Barnes `G`-function on the real line**: `barnesGR`, `barnesG_ofReal` (real on the reals), `barnesG_neg_nat`/`barnesGR_neg_nat` (zeros), `barnesGR_pos`, `barnesGR_add_one`, `barnesGR_one`, `barnesGR_natCast`, `prod_gamma_mul_prod_pow`, `barnesGR_add_nat`, `barnesGR_eq_shift` (`G(x) = G(x+N) ∏ (x+j)^(j+1) / Γ(x+N)^N`), `log_barnesGR_add_one`; **the expansion of DLMF 5.17.5 with its remainder at a real `y > 0`**: `barnesTerm`, `barnesTau`, `barnesRho`, `bernInt_ofReal`, `barnesRho_eq`, `barnesRho_pred_eq` (`ρ_{j−1}` as an integral of `B_{2j+2} − B̃_{2j+2}`), `barnesRho_sign`, `barnesRho_enveloping`, `barnesTau_anti`, `barnesTau_le`.

<a id="utility-429"></a>
### `Theory/Transcendental/GlaisherKinkelin`

**The expansion of `ln A` with its remainder** (2026-11-20): `glaisherTerm`, `sum_glaisherCoeff`, **`abs_glaisherC_sub_le`** (`|C − (glaisherSeq n + ∑_{k≤j} t_k)| ≤ |t_j|`), `abs_bernoulli_two_mul_le_pow`, `abs_glaisherTerm_le`, `sum_mul_log_eq_log_hyper`, `sum_mul_log_bounds`, the enveloping form on the tangent numbers (`glaisherTau`, `glaisherTerm_eq_tau`, `glaisherTau_le_sixteen`, `exTerm_succ_eq_tau`, **`glaisherSeq_sub_eq`**), `glaisherA_eq_exp_zeta` (`A = exp (1/12 − ζ′(−1))`).

<a id="utility-430"></a>
### `Theory/Transcendental/PsiZero`

**The zeros of `ψ` on the real line**: `psiZeroPos` (`x₀`, `psiZeroPos_spec`: `1 < x₀ < 3/2`, `ψ(x₀) = 0`), `psiZeroAt n` (`x₀` for `n = 0`, `DLMF.psiZero n` otherwise); slope bounds without `ψ′`: `psiR_sub_ge_pos` (`1/a − 1/b ≤ ψ(b) − ψ(a)`, `0 < a ≤ b`), `psiR_sub_ge_neg` (`y − x ≤ ψ(y) − ψ(x)` on `(−n, −n + 1)`); enclosures from a residual: `abs_psiZeroAt_zero_sub_le` (`\|x₀ − x\| ≤ 4δ` for `0 < x ≤ 2`, `\|ψ(x)\| ≤ δ`), `abs_psiZeroAt_sub_le` (`\|xₙ − x\| ≤ δ`).

<a id="utility-431"></a>
### `Theory/Transcendental/QGamma`

**The `q`-gamma function on the real line**: `qPochR` (`(a; p)_∞` for reals), `multipliable_qPochR`, `qPochR_split`, `qPochR_bounds` (`1 − a/(1 − p) ≤ (a; p)_∞ ≤ 1`), `qPochhammerInf_ofReal`, `qGammaR` (DLMF 5.18.4 at a real argument: `qGamma_ofReal_eq`), `qPochR_self_split`, `qPochR_rpow_split`, `qGammaR_eq_trunc` (the product of `K` factors and the two tails), `qGammaR_nat`, `qGammaReal` (every base `q > 0`: `Γ` at `1`, `Γ_{1/q}(x) q^((x−1)(x−2)/2)` above), `qGammaReal_nat` (the `q`-factorial). `qPochR_pos`, `qGammaR_pos`, `qGammaReal_pos` (`Γ_q(x) > 0` for `x > 0`), `one_lt_qFactorial`.

<a id="utility-432"></a>
### `AzComplexBigExpFloat/`

**Arbitrary-precision complex floats** (2026-11-23; the minimal set for class polynomials, `docs/ecpp_plan.md`).  `Basic`: `AzComplexBigExpFloat` (a pair `re`, `im` of `AzBigExpFloat`s), `ofFloat`, `zero`, `one`, `i`, `nan`, `isFinite`, `isNaN`, `isZero`, `neg`, `conj`.  `Arith`: `Rounded` (value and two `Ordering`s; every function takes a pair of precisions and a pair of rounding modes, as in MPC and rug), `addPrecRound`, `subPrecRound`, `mulPrecRound` (`ac − bd`, `ad + bc`, one rounding each), `sqrPrecRound`, `mulFloatPrecRound`, `divFloatPrecRound`, `normSqrPrecRound`, `divPrecRound` (exact numerators and denominator, one rounding per component; `NaN` for a zero divisor or non-finite operands), `cisPrecRound` (`e^(ix)`).  `Equiv/Arith`: `toComplex`, `roundC` (both components correctly rounded), and for finite operands `addPrecRound_eq_roundC`, `subPrecRound_eq_roundC`, **`mulPrecRound_eq_roundC`**, `sqrPrecRound_eq_roundC`, `mulFloatPrecRound_eq_roundC`, `divFloatPrecRound_eq_roundC`, **`divPrecRound_eq_roundC`**, `normSqrPrecRound_eq_roundVal`, `cisPrecRound_eq_roundC`; for all operands the componentwise liftings `addPrecRound_eq`, …, `cisPrecRound_eq`.  Tests: `Tests/Arith`.  **2026-12-25:** renamed from `AzComplexFloat` (Malachite's `ComplexBigExponentFloat`); `normSqrPrecRound` is `absSquaredPrecRound`; products, squares and quotients treat infinities as Annex G of C99; every function is proven to be the lift (`Equiv/Lift`: `liftC`, `liftC₂`, `liftRC`, `liftCR`, the two parts rounded independently) of its specification for all operands. New: `expPrecRound`, `expM1PrecRound` (`Exp`), from `ExpSeries` (enclosures of the series with a small relative error at tiny arguments) and `ExpParts` (`e^a cos b`, `e^a sin b`, `e^a cos b − 1` as certified loops without fuel).

<a id="utility-433"></a>
### `Primality/ECPP/`

- **Elliptic curve primality proving: the certificate checker on `Az*` types** (2026-11-23).
- `Curve`: `JacPoint n` (triples of `AzZMod n`), `jacDbl` (doubling on `y² = x³ + ax + b`), `jacAddMixed` (the usual mixed addition of an affine point, `Z₃ = Z·(uZ² − X)`), `jacMul` (`k · (u, v)` by halving `k`; the final `Z` is the product of the `Z`-factors of all the steps).
- `Check`: `StepCert` (`a`, `b`, `u`, `v`, `q`), `checkStep`, `check` (the chain, ending with `AzNat.isPrime`).
- `Equiv/Curve`: `mapPt`, `mapPt_jacDbl`, `mapPt_jacAddMixed`, `jacMul_map` (equality with the specification functions of `Theory/Ladder` through `AzZMod.toZMod`).
- `Equiv/Check`: `checkStep_sound`, `check_sound`, **`check_prime`** (`check n cert = true → Nat.Prime n.toNat`).
- **The generator** (unproven; its output is checked), `Gen/`: `Forms` (`reducedForms`, `classNumber`, `isFundamental`, `primeDiscriminants`, `discriminantTable`), `ClassPoly` (`jOfForm`, `eulerProduct`, **`hilbertClassPoly`** — Hilbert class polynomials by `AzComplexBigExpFloat`), `Modular` (`AzZMod.inv?`, `sqrtSmall?`, `cornacchia4`, `trialDivide`, `rootOfSplitPoly`), `Search` (`findStep` — square roots of prime discriminants shared by all `D`, Cornacchia, cofactor by trial division, curve from a root of `H_{−D}`, point — `findStepTiers` (enlarging the discriminant set when no step is found), `genChain`, **`ecppCertificate`**, **`provePrime`**; timed 2026-11-23: on a par with APR-CL from 50 digits, 300 digits in 34–44 s + 3.5 s check against 50 s); `Equiv/Search`: **`provePrime_sound`** (`provePrime n P = true → Nat.Prime n.toNat`).
- **Montgomery form** (2026-11-24): `CurveMont` has the curve formulas over any type with the ring operations they use (`jacDblG`, `jacAddMixedG`, `jacMulG`), proves that over `AzZMod.Mont n` they are the specification's ladder (`jacMulG_map`), and replaces the compiled `jacMul` for odd `n` and multipliers of at least 32 bits (`jacMulMont`, `jacMulFast`, **`jacMul_eq_jacMulFast`**, `@[csimp]`; `Check` imports it, so `checkStep` and the generator run it); the generator's `PackedMod` keeps its coefficients in Montgomery form.
- Timed 2026-11-24 (with the Montgomery powers of `AzZMod`): generator 0.21–0.36 s / 1.5–3.2 s / 12.7–16.8 s at 100 / 200 / 300 digits (before 0.29–0.54 / 2.4–5.1 / 20.1–28.7), checker 0.24–0.27 s / 0.88–0.96 s at 200 / 300 digits (before 0.51–0.57 / 2.0–2.3).
- **Root of the class polynomial** (2026-11-24): products in `PackedMod` by evaluation at `±2^(64 hw)` (`EvalPM`: two products of half the size), and `classPolyRoot` takes the root from a factor of `H_{−D}` over the genus field when `−D` has `t ≥ 2` prime discriminants (`genusClassPoly`, `genusPolyMod`: degree `h / 2^(t−1)`, coefficients `2^(−t) ∑_S A_S ∏ √dᵢ` evaluated with the square roots modulo `n`); timed: generator 8.5–13.7 s at 300 digits (root 5.8 → 1.6 s of one run).
- Tests: `Tests/Check`, `Tests/Gen`.   **Weber class invariants (2026-11-26, generator, unproven; TIMED 2026-11-26: certificates at 100–300 digits unchanged with `D ≤ 2000`, class polynomial alone 3× faster at `h ≈ 40`, 9× at 85, 28× at 180, 50× at 360 — figures in `docs/ecpp_plan.md`):** for `D ≡ 7 (mod 8)` `Gen/ClassPoly` has `weberFn`, `weberValue` (Yui–Zagier recipe), `weberClassPoly`, `genusWeberPoly` (shared `formsPoly`, `genusPolyAt`, `retry3`), and `Gen/Search` `weberRoot` (root `u`, then `(u^24 − 16)³/u^24`, cubes for `3 ∣ D`), tried first by `classPolyRoot`, `hilbertRoot` as fallback; tests compare with roots of `H_{−D}` modulo primes.
- The search gives up on signs of compositeness (`SqrtCache.composite`, `GenParams.maxFailures`).
- **Discriminant set (2026-11-26, TIMED):** `Gen/Forms` `smoothFundamental`, `smoothDiscriminantTable` (fundamental `D ≤ 20000` from primes ≤ 1000, `g ≤ 8`, `h ≤ 24` / 64 for Weber, greedy order by estimated cost of class polynomial + root + new square roots), cached default tables (`defaultTierTables`, `smallTierTables`); generator −12 % / −13 % / −19 % at 100 / 200 / 300 digits (62 s per ten 300-digit primes).
- **Per-process caches (2026-11-26, TIMED):** `classPolys` (table of lazily computed Weber / Hilbert polynomials and genus factors by `D`), `sharedPrimorials` (one incremental ladder of prime products); −3 % / −4 % at 50 / 100 digits, no measurable change at 200–300.
- **Certificates for exchange (2026-11-26):** `Export` (`ExportStep` with curve order and the point before the cofactor, `toStepCert`, **`checkExport`**, multi-line and one-line text formats `printFlint`/`parseFlint`, `printPari`/`parsePari`; `D : AzInt` since 2026-12-07 (FLINT writes it negative); **`parseCertificate`** reads either format exactly as Malachite's `EcppCertificate::from_str` / FLINT's `ecpp_cert_set_str` (2026-12-07: multi-line labels found by search, `D ∈ [−2^63, 2^63)`; one-line integers without inner white space, negative `a`/`x`/`y` reduced mod `N`, text after the closing `]` ignored; `none` without a step)), `Equiv/Export` (**`checkExport_prime`**), `ecppCertificateExport` in `Gen/Search`, `CertTool` + `lake exe ecpp_cert <pari|flint> <file>`, oracle modes `az_ecpp_cert_check`, `az_ecpp_cert_roundtrip`; tests `Tests/Export`.

<a id="utility-434"></a>
### `Theory/Montgomery`

**Montgomery reduction: the arithmetic** (2026-11-24), on `ℕ` and in `ZMod`, independent of any representation: `dvd_two_digit_step` (two quotient digits chosen from the two lowest digits of the running value make it divisible by `β²`), `quotient_lt_two_mul`, `quotient_modEq`, `quotient_sub_modEq` (the quotient `(T + QN)/R` is below `2N` and represents `T R⁻¹`, also after the final subtraction), `natCast_eq_mul_inv`.  The limb implementation is `AzNat/Montgomery`.  **Powers of `AzZMod m`** (`AzZMod/Pow.lean`): `Mont m` (a reduced residue in Montgomery form, with `+`, `−`, `*`, squaring and `1` given the class `MontData m`; `Mont.toZMod` and its `toZMod_mul`/`_add`/`_sub`/`_one`), `toMont`/`ofMont`, `powMont`/`powAzNatMont` (`toZMod_powMont`, `toZMod_powAzNatMont`), and the `@[csimp]` replacements **`pow_eq_powFast`**, **`powAzNat_eq_powAzNatFast`**: for an odd modulus and an exponent of at least `montPowMinBits = 32` bits the compiled `pow`/`powAzNat` (hence `^`, Miller–Rabin, `sqrt?`) run in Montgomery form, while the definitions and every theorem about them are unchanged.  The Montgomery data is bound once per power with `let` (`letI` would inline the two divisions of `MontCtx.make` into every multiplication).

<a id="utility-435"></a>
### `Primality/ECPP/Theory`

- **Elliptic curve primality proving: the theory** (2026-11-23; Mathlib objects only, no `Az*` type; plan `docs/ecpp_plan.md`).
- `Chain`: `MulChain` (a Jacobian triple over a ring obtained along a computation of `k · U` by Mathlib's `dblXYZ`/`addXYZ` with every addition's `Z` a unit), `MulChain.toAffine` (it reduces to `k • U` in every field).
- `Hasse`: `shortW`, `HasseBound` (the statement `(#E(𝔽_p) − (p + 1))² ≤ 4p` for `y² = x³ + ax + b`, `p ≥ 5`), `finite_point`.
- `Manin`: the arithmetic end of Manin's proof of the Hasse bound after Chahal–Osserman (`degree_quadratic`, `sq_le_of_quadratic_nonneg`, `sq_le_of_degree`, `prime_ne_mul_succ`); `ManinAlgebra`: the polynomial algebra of the Basic Identity after Knapp §X.3 (`formN1`, `formN2`, `formM`, `isUnit_of_dvd_forms`, `exists_unit_of_relations`, `height_add_height`, `max_natDegree_forms`).
- `ManinHeight`: `rfHeight`, **`rfHeight_add_of_relations`** (the Basic Identity for rational functions).
- `ManinCurve`: the twisted curve over `F(x)` in Weierstrass form (`lam`, `twist`, `basePt`, `ptHeight`), `twist_sum_prod` (Knapp (10.19), (10.20)), `twist_dbl`, `isCoprime_dbl`, `rfHeight_div_of_coprime`, **`ptHeight_sub_add`** (the Basic Identity for every point).
- `ManinCount`: the point count of Knapp's Lemma 10.7 over `𝔽_p` (`cubic`, `countNum`, `expG`, `expR`, `prod_X_sub_C_eq` (`x^p − x = ∏ (x − j)`), `natDegree_countNum`, **`rfHeight_countNum`**).
- `ManinHasse`: `startPt`, `ptHeight_startPt` (`d_0 = p`), `ptHeight_startPt_sub` (`d_{−1} = N_p + 1`), `card_sq_eq`, `card_point`, `hasse_short`, **`hasseBound : HasseBound`** (the Hasse bound over `𝔽_p`, `p ≥ 5`, by Manin's proof).
- `Ladder`: the specification of the checker's scalar multiplication over any commutative ring (`dblShort`, `addShort`, `addZShort` with `dblXYZ_toFin3`, `addXYZ_toFin3`, `addZ_toFin3`; `OnCurve`, `addMixed`, **`addMixed_eq_smul`** (the usual mixed addition is Mathlib's representative scaled by `−Z` on the curve), `onCurve_dblShort`, `onCurve_addMixed`; `ladder`, `ladder_chain`, `ecppStep_of_ladder`).
- `Soundness`: **`EcppStep.isPrime`**, **`EcppProof.isPrime`** (unconditional).  `Criterion`: **`prime_of_point_of_order`** (Goldwasser–Kilian with a point of order `q`, with `HasseBound` as a hypothesis), `EcppStep`, `EcppProof`, `EcppProof.prime`.

<a id="utility-436"></a>
### `Theory/Transcendental/LambertW`

**The real Lambert `W` function, analytic facts** for `AzBigExpFloat/LambertW`: a priori enclosures (`lambertW0_le_self`, `div_one_add_le_lambertW0`, `lambertW0_le_log`, `log_sub_log_log_le_lambertW0`, `lambertW0_branch_bounds` — `−1 + √(2q/e) ≤ W₀ ≤ −1 + √(2q)`, `q = 1 + ex` — from `s²/2 ≤ (s − 1)eˢ + 1 ≤ e s²/2` on `[0, 1]`; `lambertWm1_le_branch`, `branch_le_lambertWm1` (`q ≤ 1/4`) from `e⁻ᵗ t²/2 ≤ 1 − (1 + t)e⁻ᵗ ≤ t²/2`; `lambertWm1_le_log_sub_log`, `log_sub_log_sub_one_le_lambertWm1` — `W₋₁ ∈ [L − 1, L]`, `L = ln y − ln(−ln y)`), the inverse Lipschitz bounds `mul_abs_sub_le_abs_sub_mul_exp_W0/_Wm1` (`D \|W − m\| ≤ \|x − m eᵐ\|` for `D` below the derivative on an interval avoiding `−1`, by `Convex.mul_sub_le_image_sub_of_le_deriv`), and `irrational_lambertW0`, `irrational_lambertWm1` (rational `x ≠ 0`: `e^W = x/W` would be a rational power of `e`), `irrational_neg_exp_neg_one`.

<a id="utility-437"></a>
### `Theory/Transcendental/WrightOmega`

**The real Wright `ω` function, analytic facts** for `AzBigExpFloat/WrightOmega`: `factor_bounds`, `exists_factor` (for `n, ω > 0`: `n − ω = d c` with `d` the difference of `y + ln y` and `c` between `t/(1 + t)` at `min(n, ω)` and at `max(n, ω)` — the mean value theorem from `1 − 1/t ≤ ln t ≤ t − 1` alone), `div_one_add_mono`, `div_one_add_le_min`; the bounds from a residual `sub_mul_min_le`, `le_add`, `le_add_mul`, and `candidate_encl` (`ω ∈ n − [D₁, D₂]·[c₁, c₂]`); `wrightOmegaReal_one`, `wrightOmegaReal_mul_exp`, `bounds_of_one_lt` (`x − ln x < ω(x) < x` for `x > 1`), `bounds_of_nonpos` (`eˣ − e^(2x) ≤ ω(x) ≤ eˣ − e^(2x) + 2e^(3x)` for `x ≤ 0`); `eq_one_of_add_log_rat`, **`irrational_wrightOmegaReal`** (rational `r ≠ 1`), `mul_exp_ne_exp_rat`.

<a id="utility-438"></a>
### `Theory/Transcendental/Cos`

**`cos q`, `sin q` irrational for rational `q ≠ 0`** (`irrational_cos_rat`, `irrational_sin_rat`, `irrational_cos_int`): Hermite–Lindemann at the conjugate pair `±in` from Mathlib's `LindemannWeierstrass.exp_polynomial_approx` applied to `X² + n²` — the two approximations `nₚ e^{±in} ≈ p gₚ(±in)` sum to `2 nₚ cos n ≈ p m` with `m = gₚ(in) + gₚ(−in) ∈ ℤ` (`exists_int_aeval_add_aeval_neg`: only even powers survive), and `cos n = c/d` would make the integer `2c nₚ − p d m` vanish, forcing `p ∣ 2c` for every large prime `p` (`not_cos_int_eq_div`); `cos n = 0` via `cos 2n = −1`, rationals via Chebyshev `cos (num q) = T_{den q}(cos q)` (`Chebyshev.T_real_cos`, `map_T`), `sin` via `cos 2q = 1 − 2 sin² q`. This is what makes the rounding loops of `cos`/`sin` provably terminating.

<a id="utility-439"></a>
### `Theory/Transcendental/Dottie`

**The Dottie number** as a real: `dottieNumber` (`exists_cos_eq_self`), `cos_dottie`, `dottie_nonneg`, `dottie_le_one`, `eq_dottie_of_cos_eq`; `abs_sub_dottie_le` (`\|x − d\| ≤ \|x − cos x\|` on `[0, 1]`), `abs_cos_sub_dottie_le` (contraction by `9/10`), `sin_one_le`, **`irrational_dottie`** (from `irrational_cos_rat`).

<a id="utility-440"></a>
### `Theory/Transcendental/Niven`

**Niven's theorem**: `cos (2πr)` for rational `r` is rational exactly when `r.den ∈ {1, 2, 3, 4, 6}`. `isIntegral_two_cos_two_pi_mul_rat` (`e^{2πir} + e^{−2πir}` is an algebraic integer), `cos_two_pi_mul_rat_mem_of_rat` (a rational value is in `{−1, −1/2, 0, 1/2, 1}`), `den_eq_*_of_cos_two_pi_mul_rat_eq_*`, **`irrational_cos_two_pi_mul_rat`**, `cos_two_pi_mul_rat_of_den_eq_{one,two,three,four,six}`, `cos_two_pi_div_three`. For `AzBigExpFloat/CosWithPeriod`.

<a id="utility-441"></a>
### `Theory/Transcendental/NivenSin`

**Niven's theorem for the sine**: `irrational_sin_two_pi_mul_rat` (`sin (2πr)` irrational unless the reduced denominator of `r` is `1, 2, 4, 12`; from the cosine version by `sin (2πr) = cos (2π(r − 1/4))`), `irrational_sin_two_pi_mul_rat_of_small` (`0 < r < 1/12`), the values `sin_two_pi_mul_rat_of_den_dvd_two`, `_of_den_eq_four`, `_of_den_eq_twelve`; `exists_int_mul_of_den_dvd`, `den_dvd_of_mul_eq_int`.

<a id="utility-442"></a>
### `Theory/Transcendental/NivenTan`

**Niven's theorem for the tangent**: `irrational_tan_two_pi_mul_rat` (`tan (2πr)` irrational unless the reduced denominator of `r` is `1, 2, 4, 8`; from the cosine via `cos 4πr = 2/(1 + tan² 2πr) − 1` and the irrationality of `√3`), `irrational_tan_two_pi_mul_rat_of_small` (`0 < r < 1/8`), the values `tan_two_pi_mul_rat_of_den_dvd_two` (`0`), `tan_two_pi_mul_rat_of_den_eq_eight` (`±1`), `rat_sq_ne_three`.

<a id="utility-443"></a>
### `Theory/Transcendental/Sinh`

`isAlgebraic_of_quadratic`, **`irrational_sinh_rat`**, **`irrational_cosh_rat`** (`sinh q`, `cosh q` irrational for a rational `q ≠ 0`: otherwise `e^q` is a root of `y² − 2ry ∓ 1`, against Hermite), `exp_two_mul_eq_tanh`, **`irrational_tanh_rat`** (`e^(2q) = (1 + tanh q)/(1 − tanh q)`)., **`irrational_arsinh_rat`** (its `sinh` is rational)., **`irrational_arcosh_rat`** (`q > 1`: its `cosh` is rational)., **`irrational_artanh_rat`** (`0 < \|q\| < 1`: its `tanh` is rational).

<a id="utility-444"></a>
### `Theory/Transcendental/Gudermannian`

**`gd q` irrational for rational `q ≠ 0`** (`irrational_gd_rat`): `cos r · cosh x ≠ 1` for rationals `r`, `x ≠ 0` (`cos_mul_cosh_ne_one`, `cos_rat_mul_cosh_rat_ne_one`) by the Hermite–Lindemann argument at the four roots `(±a ± ib)/N` of the non-monic `gdPoly a b N`, with `exists_int_pow_sum`, `exists_int_scaled_aeval_sum` (`N^D ∑ g(α) ∈ ℤ`).

<a id="utility-445"></a>
### `UInt64/`

- Helpers on Lean's built-in `UInt64` type. **Carry/borrow and wide arithmetic**: `addWithCarry`, `subWithBorrow`, `mulWithCarry`, `mulAddWithCarry`, `wideMul` (full 128-bit product as a `(hi, lo)` pair), and multi-limb primitives `wideAdd`/`wideAdd3`/`wideSub`/`wideSub3`.
- The multiply carry chains add their carries as conditional *scalars* (never branching on the result pair), so Lean's codegen keeps the `(hi, lo)` pairs in registers instead of boxing them at control-flow join points — measured 1.5–1.6× on AzNat mul/square; the bridge lemma `add_ite_zero` (`Equiv/WideMul`) lets the correctness proofs still reason about the branching form.
- **Division**: `divMod`, plus the Möller–Granlund machinery — precomputed reciprocals (`reciprocal`, `reciprocal3By2`) and the two-/three-limb-by-one/two division steps (`div2By1`, `div3By2`) underlying `AzNat`'s schoolbook division.
- **Rounded division**: `divRound` and `shiftRightRound`, correct against the `Rounding/` spec.
- **Integer square root**: `sqrtRem` (floating-point initial guess + integer correction; the correctness proof needs no floating-point semantics).
- **Bit operations**: `isPowerOfTwo`, `isMultipleOfPow2`, `testBit` (returns `false` for `i ≥ 64`), `setBit`/`clearBit` (identity for `i ≥ 64`), `leadingZeros`, `trailingZeros` (lowest-set-bit isolation plus the hardware `ln2`; `Equiv/TrailingZeros` proves `trailingZeros_eq_ctz`, so no hot path goes through the slow `BitVec.ctz`).
- **Halves and digits**: `splitInHalf`/`joinHalves` (`UInt64` ↔ pair of `UInt32` halves), base-`b` digit conversion (`digits`/`ofDigits` with optimized power-of-two paths), and `maxPow` (largest base power fitting in 64 bits, for batched string conversion).
- `Equiv/Basic` provides `UInt64.eq_of_toNat_eq`; the remaining `Equiv/*` files prove the `toNat` semantics of every helper (e.g. `toNat_wideAdd`, `toNat_wideMul`, `toNat_div2By1`, `toNat_div3By2`, `toNat_divRound`).

<a id="utility-446"></a>
### `AzNat/NormalizedCompare`

`normalizedCompare`: **allocation-free** comparison of two `AzNat`s by their normalized (MSB-aligned) bit representations — reads the `k`-th limb of `x·2^shift` on the fly via `getBitsAsLimb` (no temporary shifted `AzNat`), comparing top-down against `y`'s limbs. Proven (`normalizedCompare_eq_cross`, axiom-clean) equal to the cross-multiplication `compare (x·2^size(y)) (y·2^size(x))`, i.e. comparing `x / 2^size(x)` vs `y / 2^size(y)`.

<a id="utility-447"></a>
### `Benchmark/`

Performance benchmarks: polynomial multiplication (basecase vs Karatsuba), `AzNat` add/sub/mul/square (schoolbook vs Karatsuba vs Toom-Cook 3, and vs `Nat`), division algorithms (schoolbook vs recursive, div/mod vs divMod, for `AzNat` and `AzInt`), exponentiation strategies, integer square root (`AzNat` and `UInt64`), and a limb-width experiment (`LimbWidth`: boxed 64-bit versus tagged 32-bit limbs, addition pass and schoolbook product). Uses a C FFI nanosecond timer; result charts live in `charts/`. `az_nat_div_newton` (`AzNatDivNewton`): classical `divModClassic` vs `divModNewton base` at exact sizes, config `limbs:…,bases:…,ratio:r,iters:k` (note that `az_nat_div_cross` goes through `divModWith`, whose columns all take the Newton path once `useNewtonDiv` holds).

<a id="utility-448"></a>
### `Oracle/`

- The Malachite oracle, `lake exe oracle <mode> <file>`: reads the lines a Malachite demo printed, recomputes each with Azurite, and exits nonzero on the first disagreement.
- The Azurite backend of Malachite's differential-testing driver (`oracle-test/` in the Malachite repository); every mode is strict, erroring on an unrecognized line or an input in which nothing was checked.
- `Parse` takes apart Malachite's `Display`/`Debug` renderings (tuples, vectors, options, orderings, rounding modes, `&` borrow markers); `AzNat` holds one check per `Natural` demo line shape, including Malachite's base-62 digit rule and its `Exact` rounding mode, which Azurite lacks; `AzInt` does the same for the `Integer` demos, checking Malachite's Euclidean and floor division families by name (its `/` truncates, Azurite's is Euclidean) and the documented normalization of its Bézout coefficients; `AzZModPow2` checks the `mod_power_of_2_*` demos against the residue type, requiring the printed inputs to be reduced as Malachite does, and `AzZMod` the general-modulus `mod_*` demos (including `mod_div`, checked by its documented existence condition and the defining congruence, since the quotient is not unique); `AzRat` the `Rational` demos, including `to_sci` with Malachite's `ToSciOptions` parsed into `SciOptions` and `from_sci_string` in every base; `AzFloat` the `Float` demos in their exact hexadecimal `_debug` form, comparing each result exactly with `AzFloat`'s, which follows `Float`'s exponent range and signed zeros; `AzBigExponentFloat` the `BigExponentFloat` demos (Malachite's float with an unbounded exponent, no stored precision, and no negative zero), reusing the `AzFloat` checks through a `FloatDialect` instance whose float type is `AzBigExpFloat`; `AzNatExtra` the remaining `Natural` demos built from existing Azurite functions (comparisons with primitives, Rust's `format!` padding, limbs, logarithms, CRT, scientific strings, the exhaustive generators); `AzNatFactor` the partial factoring demos (trial division, Pollard rho, ECM, and factor refinement so far), validating each output instead of recomputing it: every listed factor prime by the proven `isPrime`, the primes increasing, the product equal to (or dividing) the input, the unfactored cofactor coprime to the primes tried, taken from the proven sieve, a factor found by a method that may fail a proper divisor, and a refinement's bases pairwise coprime with the input bases splitting over them; it also recomputes the arithmetic functions of a factorization (Euler's totient, the Möbius function, the divisor sums, the divisor list, and Ramanujan's tau function and its series) with their proven Azurite counterparts; `AzNatFloat` the `Natural`–`f32`/`f64` conversions and scientific mantissas, reading each printed float back as an exact rational rounded to the IEEE 754 format (`ieeeNearest`, subnormals included) and overflowing after rounding, as IEEE 754 does.
