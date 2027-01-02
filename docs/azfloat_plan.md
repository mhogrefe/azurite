# Plan: `AzBigExpFloat`, arbitrary-precision binary floating point

Status: started 2026-10-01; see the status log at the end.

## Provenance rules (important)

* The **representation** follows the author's own Malachite `Float` (`malachite-float`): a
  sign, an exponent, a precision, and a limb-aligned significand, with `NaN`, `±∞` and zero as
  separate constructors.  That layout may be used as a template.
* **No algorithm may be ported from `malachite-float`.**  Its arithmetic is largely ported from
  MPFR, which is off limits for Azurite like GMP (`docs/bibliography.md`).  Every `AzBigExpFloat`
  operation is derived from first principles or from public descriptions, chiefly Brent and
  Zimmermann, *Modern Computer Arithmetic* (MCA), Chapter 3 (floating-point arithmetic).  Each
  operation's docstring and this plan record its source.
* MCA text is supplied by the author in reformatted chunks on request (the raw PDF copy mangles
  the mathematics); nothing is read from the PDF directly.
* Expected values in tests are computed independently (by hand or by exact rational
  arithmetic), not copied from `malachite-float`'s tests.

## Design decisions

| Question | Decision | Why |
|---|---|---|
| Exponent type | `AzInt`, unbounded | Author's requirement: no minimum or maximum exponent, hence no overflow, no underflow, no subnormals.  A huge exponent costs a few limbs, not a huge significand; Lean's `Int` would silently use its own big-number arithmetic for such exponents. |
| Precision type | `Nat` | Bounded by the significand's bit length, so always a small scalar; `Nat` avoids `UInt64` wraparound side conditions in proofs and an `AzNat` would be pure overhead. |
| Significand layout | left-aligned at a limb boundary: bit length `alignedBits p = 64·⌈p/64⌉`, low `alignedBits p − p` bits zero, top bit set | Comparisons and same-exponent additions work limb by limb from the top with no shift; multiplication renormalizes by at most one bit and rounds at a fixed position in the lowest limb; precision changes within a limb count are masks.  The price is the invariant `FiniteValid`, established once in `mkFinite`. |
| Exponent convention | `2^(e−1) ≤ |x| < 2^e`, i.e. `e = ⌊log₂ |x|⌋ + 1`; value `± m · 2^(e − m.size)` | Malachite's convention; `1.0` has exponent `1`. |
| Negative zero | **none** | Its IEEE 754 purpose is to remember the sign of a value that underflowed to zero; with an unbounded exponent nothing underflows (a nonzero value rounded to any positive precision is nonzero).  Dropping it removes a case from every operation's sign rules and makes the value model faithful. |
| `NaN` and `±∞` | kept | `x / 0`, `∞ − ∞`, `0 · ∞`, `√(−1)` and friends need them; `NaN` is also the result for a zero precision. |
| Value model | `toVal : AzBigExpFloat → Option EReal` (`none` = `NaN`, `⊤`/`⊥` = `±∞`) | `Option EReal` is enough: `NaN` propagation is `Option.bind`, and the exceptional cases of each operation are stated by its specification function, not by `EReal`'s conventions (Mathlib has `⊤ + ⊥ = ⊥`).  A dedicated inductive would be isomorphic and lose the library. |
| Rounding target | `floatSet p` = values of the precision-`p` floats = `precisionSet 2 p ∪ {⊤, ⊥}` (`AzBigExpFloat/Equiv/Rounding.lean`, `Rounding/SciPrecision.lean`) | The numbers with at most `p` significant bits are exactly the precision-`p` floats of unbounded exponent, so every correctly rounded operation is specified as `round (floatSet p) mode (exact result)`, which agrees with `precisionSet 2 p` on reals.  Nearest ties go to even. |
| Lifting | `lift (f : ℝ → ℝ) (top bot := none) : AzBigExpFloat → (p) → mode → AzBigExpFloat × Ordering`, via `roundVal p mode : Option EReal → AzBigExpFloat × Ordering` and `liftVal` on `EReal → Option EReal` (binary: `lift₂`, `liftVal₂`) | Every operation is *specified* as a lift (`op x p mode = lift f … x p mode`, as `neg_eq_lift`) and *implemented* computably; the `Ordering` is the comparison of the rounded result with the exact value, `eq` for `NaN` and infinities. `floatSet p` is a `SymmetricRoundingTarget` (the precision tiebreak was made symmetric for this), so `round_neg` is available for sign arguments. |
| Noncomputable rounding | `ofEReal p mode : EReal → AzBigExpFloat`, `ofVal p mode : Option EReal → AzBigExpFloat` | The specification-side inverse of `toVal`: the float of precision `p` with the rounded value (`±∞` stay, `none ↦ nan`).  The representation of a value at a precision is unique (`toVal_injective`), so computable operations can be proven *equal* to `ofVal` of their specification, not just equal in value (`ofAzRatRound_eq_ofEReal`). |

## Milestones

1. **Core (done).**  `AzBigExpFloat/Basic.lean`: the type, `FiniteValid`, `alignedBits`, the smart
   constructor `mkFinite` (left-aligns a significand of at most the requested precision; zero
   significand gives `zero`), classification, accessors, `neg`/`abs`, constants
   (`powerOf2`, `one`, `two`, `oneHalf`, …).  `AzBigExpFloat/Conversion.lean`: `ofAzNat`, `ofAzInt`
   (exact), `ofAzRatRound`/`ofAzRat` (first principles: with `e = ⌊log₂ |q|⌋` the significand is
   the integer rounding of `q · 2^(p−1−e)`, one signed division via `AzRat.scaledRound`; a carry
   to `2^p` is halved with the exponent raised), `toAzRat?`.  Proofs: `toVal_mkFinite`,
   `toVal_neg`, `toVal_abs`, `toVal_ofAzNat`, `toVal_ofAzInt`, `toVal_of_toAzRat?`,
   `toVal_ofAzRatRound` (`= round (precisionSet 2 p) mode (toRat q)`), `precision?_ofAzRatRound`,
   `snd_ofAzRatRound`.  Tests `AzBigExpFloat/Tests/Basic.lean`.  `AzBigExpFloat/Equiv/Rounding.lean`: the
   target `floatSet p` with its `RoundingTarget` instance and `val_round_floatSet`, the
   noncomputable `ofEReal`/`ofVal`, `toVal_injective`, `ofAzRatRound_eq_ofEReal`, `ofVal_toVal`.
2. **Precision and comparison (done).**  `AzBigExpFloat/Precision.lean`: `setPrecRound x p mode`
   (raising the precision re-aligns the padding-free significand; lowering it is one signed
   `AzInt.shiftRightRound`, carry to `2^p` halved), `setPrec`, `ulp?`; proven
   `setPrecRound_eq_liftE : setPrecRound x p mode = liftE id x p mode` through the reusable
   `normalize_spec`.  `AzBigExpFloat/Compare.lean`: `partialCompare` (exponents, then limb-padded
   significands), `eqIEEE`/`lt`/`le`/`gt`/`ge`; proven `partialCompare_eq` (comparison of the
   values, `none` iff a `NaN` is involved).  Structural `=` keeps seeing the precision; no
   `LT`/`LE` instances, since `NaN` makes the relations irreflexive.  `min`/`max` deferred to
   the arithmetic milestone.  Tests `AzBigExpFloat/Tests/Precision.lean`.
2b. **Shifts (done).**  `AzBigExpFloat/Shift.lean`: `shiftLeft`/`shiftRight` by an `AzInt` (and `Nat`)
   move the exponent only — exact with an unbounded exponent; proven `toVal_shiftLeft` and
   `shiftLeft_eq_liftE`.
3. **Addition and subtraction (done)** (MCA §3.2.1 Algorithm FPadd and §3.2.2 as supplied,
   reorganized).  `AzBigExpFloat/Add.lean` (primitive in `RoundScaled.lean`): `roundScaled s S w p mode` rounds the exact
   `±S · 2^w` once (no round/sticky/round2 bookkeeping, no double rounding).  With `B` the larger
   magnitude, `T = max(p_B, p)` and gap `G = e_B − e_C`: in the **near** case (`G ≤ T + 1`) the sum
   or difference is formed exactly on the common scale `min(ulp B, ulp C)` and rounded, which
   also covers cancellation (the exact difference is short; Sterbenz comes for free); in the
   **far** case (`G ≥ T + 2`) `C < 2^(e_B − T − 2)`, so `B ± C` lies in an open cell of width
   `2^(e_B − T − 2)` containing no precision-`p` grid point or midpoint (even below a power of
   two), and the representative `8 B ± 2^(e_B − T − 3)` rounds the same way.  `addPrecRound`,
   `subPrecRound` (`x + (−y)`), `Add`/`Sub` instances at the larger operand precision.  Proven
   (`Equiv/Add.lean`): `addPrecRound_eq_liftVal₂ : addPrecRound x y p mode = liftVal₂ Spec.add
   x y p mode` and `subPrecRound_eq_liftVal₂`, where `Spec.add a b` is `EReal` addition with
   `∞ + (−∞) = none`.  Tests `AzBigExpFloat/Tests/Add.lean`.
4. **Multiplication, squaring, division, square root (done)** (MCA §3.3–§3.5 as supplied): `mulPrecRound x y p mode` multiplies the two cores in full and rounds once with
   `roundScaled` on the scale `(e₁ − p₁) + (e₂ − p₂)` (MCA Algorithm FPmultiply without the
   `n + g` truncation; the short product of Algorithm 3.4 is only an approximation and is left
   for a later performance pass); `sqrPrecRound` uses `AzNat.square`; `0 · (±∞)` is `NaN`, the
   sign of an infinite product is the product of the signs; `Mul` instance at the larger
   operand precision, `sqr` at the operand's.  Proven: `mulPrecRound_eq_liftVal₂` with
   `Spec.mul` (`EReal` multiplication, `0 · (±∞)` undefined) and
   `sqrPrecRound_eq_liftE : sqrPrecRound x p mode = liftE (fun v => v * v) x p mode`.
   `divPrecRound x y p mode` (MCA §3.4.2, the single-division reduction): with `g = p + p₂ − p₁`,
   or one less when `n₁ / 2^p₁ ≥ n₂ / 2^p₂` (one `compareMagnitude` of the aligned significands),
   the quotient `n₁ · 2^g / n₂` lies in `[2^(p−1), 2^p)`, so one `AzInt.divRound` of the shifted
   cores gives the `p`-bit significand and the comparison tag from the remainder, and
   `normalizeCarry` handles a carry to `2^p`; `∞ / ∞` and `0 / 0` are `NaN`, `x / 0 = ±∞` with
   the sign of `x`, `x / ∞ = 0`; `Div` instance.  Proven `divPrecRound_eq_liftVal₂` with
   `Spec.div` (`EReal` division except `a / 0 = ±∞`).  The approximate methods of §3.4 (Newton
   reciprocal with the wrap-around trick, DivideNewton, ShortDivision, Barrett) all need a
   correction step before they round correctly and were not used; the truncated division of
   Lemma 3.10 with a full-width remainder correction is the planned fast path for operands much
   wider than the result.  `sqrtPrecRound x p mode` (MCA §3.5 Algorithm FPSqrt, extended to
   nearest per Exercise 3.14): with `e − q = t + 2w`, `t = 2p − q − (e mod 2)`, the scaled
   significand `M = n · 2^t` lies in `[2^(2p−2), 2^(2p))`, so `s = ⌊√⌊M⌋⌋` (`AzNat.sqrtRem`) has
   `p` bits; exactness is "remainder zero and no bits shifted out", the midpoint test is the
   exact integer comparison of `4M` with `(2s + 1)²`, and `roundFromFloor` turns the three facts
   into the rounded integer and the tag in every mode; negatives (and `−∞`) give `NaN`,
   `√∞ = ∞`; `sqrt` at the operand's precision.  Proven `sqrtPrecRound_eq_liftVal` with
   `Spec.sqrt` (`EReal` square root, undefined on negatives), through the reusable
   `roundFromFloor_spec` (integer rounding of a real from its floor, exactness and midpoint
   position) and `scaled_floor`.
   Reciprocal square root (MCA §3.5.1; the Newton iteration of Algorithm 3.9 with the bound of
   Lemma 3.15 is an approximation kept for a later performance path): `rsqrtPrecRound x p mode`
   scales so that `√(2^D / n)` has exactly `p` bits — `D = 2p + q − 2` for even `e`, `2p + q − 1`
   for odd `e`, `2p + q − 3` when `e` is odd and `n = 2^(q−1)` (then `x` is an even power of two
   and the result's exponent is one higher) — takes `⌊√⌊2^D / n⌋⌋`, decides exactness by
   `s² n = 2^D` and the midpoint by `2^(D+2) ⋚ (2s+1)² n`, and rounds with `roundFromFloor`;
   `0 ↦ +∞`, `+∞ ↦ 0`, negatives `NaN`; `rsqrt` at the operand's precision.  Proven
   `rsqrtPrecRound_eq_liftVal` with `Spec.rsqrt`.
4b. **Hexadecimal debug format (done).**  `AzBigExpFloat/HexString.lean`: `toHexString`/`ofHexString`,
   the author's Malachite `{:#x}` of a `ComparableFloat` (`0x0.8#5`); proven
   `ofHexString_toHexString : ofHexString (toHexString x) = some x` for every float.
4c. **Decimal output (done).**  `AzBigExpFloat/ToString.lean`: `toDecimalString`, the shortest
   round-tripping decimal (smallest `p` whose nearest `p`-digit decimal converts back to the
   float at its precision; exponential-then-binary search), with `toDecimalAt`; proofs of the
   search and of the rendering's value in `Equiv/ToString.lean`.  The bound
   `⌈P·log₁₀ 2⌉ + 2` is checked at run time, not formalized.
5. **Conversions and text (done).**  Text input: `ofDecimalStringRound s p mode` reads the
   language of `AzRat.fromSci` (sign, digits, optional point, optional `e` exponent) plus the
   special spellings `NaN`, `Infinity`, `-Infinity`, and rounds the exact rational with
   `ofAzRatRound`; `ofDecimalString` rounds to nearest.  Proven `toVal_ofDecimalStringRound` and
   the round trip `ofDecimalString_toDecimalString` (via `fromSci_ensurePoint_toString`, the
   parser's inverse theorem redone for the writer's `.0` convention).  Output with options:
   `toSci x o` / `toSciNumber` render the exact value with `AzRat.toSci`'s `SciOptions` (base,
   digit count, digit rounding, layout); proven `toSciNumber_value_precision`.  Literals:
   `OfNat` (exact), `OfScientific` (nearest at `literalPrecision = 53`), `Repr` (the exact
   hexadecimal debug format; `ToString` stays the shortest decimal); proven `toVal_ofNat`,
   `toVal_ofScientific`.  Lean's `Float`: `ofFloat64` (exact, through the model's unpacked form)
   and `toFloat64 x mode` (53-bit rounding in the normal range, rounding to a multiple of
   `2^-1074` below it, IEEE overflow to `±∞` or the largest finite value by mode), packed with
   the model's `pack`.  Since `Float` is a structure around `Float.Model`, these are proven end
   to end: `toVal_ofFloat64`, `unpack_pack`/`model_unpack_pack` (the model's `pack` and `unpack`
   are inverse on representable unpacked floats), `toUnpacked_binary64` (every result is
   representable), hence `ofFloat64_toFloat64 : ofFloat64 (toFloat64 x mode) = ofUnpacked
   (toUnpacked x mode)` unconditionally, and the value theorems
   `toVal_ofFloat64_toFloat64_normal` (`= round (precisionSet 2 53) mode (toVal x)` for
   `-1021 ≤ e ≤ 1023`) and `_subnormal` (`e ≤ -1022`).  Not formalized: the overflow rule
   (tested), and a `binary64` rounding target unifying the three regimes.
6. **Elementary functions** (later): `exp`, `log`, trigonometric functions, with MCA Chapter 4
   as the source.

## Housekeeping

Each item: `Azurite.lean` and `AzuriteTests.lean` imports (sorted), `docs/module_map.md`
(`AzBigExpFloat/` row and `Equiv/*` rows), this status log, the blueprint chapter
`blueprint/src/azurite/azfloat.tex`, memory.

## Status log

- 2026-10-05: `Arith.lean` split per operation like `AzInt`: `RoundScaled.lean` (shared `roundScaled`,
  `normalizeCarry`, `roundFromFloor`, `combinedPrecision`), `Add.lean`, `Mul.lean`, `Div.lean`, `Sqrt.lean`,
  `Rsqrt.lean`, with matching `Equiv/` (specs `Spec.op` next to their proofs; the cell lemma and
  `decide_pos_finiteVal` in `Equiv/RoundScaled`) and `Tests/` files.  No statement changed.
- 2026-10-05: **Ziv's strategy and `AzBigExpFloat ± AzRat`** (`Ziv.lean`, `AddSubRat.lean`, Equiv, tests).
  Source: the author's MCA §3.1.8–3.1.10 text (Ziv's strategy, Algorithm 3.1 RoundingPossible, Theorem 3.2,
  Table 3.1).  Three user interventions shaped the design: (1) a first draft squeezed the result between
  *two* approximations per level (floor and ceiling of `q`, two divisions) — Ziv computes ONE approximation
  and tests it; (2) the user asked whether the exact fallback was needed — examining that showed the
  closed-interval test fails forever when the truncated sum is itself a boundary (`x ≫ q`), so far-apart
  operands silently fell through to the fallback and materialized `2^|e|`; the user chose a proven fuel
  bound with no fallback; (3) the truncation design that followed (`y = ⌊x + lo⌋_{w+2}` plus an error
  bound) still needed `w ≈ |e|` when the sum lies just *below* a boundary (`2^(10⁹) − 1/3`: the truncation
  error added back overshoots the boundary), which the test suite caught as a 36-minute hang; the user
  approved the final **exact-bracket** design.  Final design: `Roundable := Nat → RoundingMode → AzBigExpFloat ×
  Ordering` (an exact real given by its rounding procedure); `truncError r` is `0` for an exact truncation
  (tag `.eq`) else one ulp, and `lo + truncError lo` is the next float up (`truncError_spec` proves it is
  again a `w`-bit float); the bracket of `x + q` at level `w` is `x + lo ≤ x + q ≤ x + hi` with
  `lo = ⌊q⌋_w` (the one division) and `hi = lo + ulp`, both ends rounded on demand by `addPrecRound`,
  cheap in every regime (far cases via its sticky representative); `roundingPossible l h p mode` = MCA
  RoundingPossible in bracket form: `⌊l⌋_{p+1} = ⌊h⌋_{p+1}` (no boundary in `(l, h]`), result
  `round_p h`; `zivLoop approx p mode fuel w` (fuel+1 attempts, doubling, `(nan, .eq)` after the last —
  proven unreachable); NO fallback.  `zivStart q p = p + 64` or `max (p+64) q.num.size` for dyadic `q`;
  `addRatFuel` = `zivFuel (p + |num| + 2|den| + |m| + 2) + |e|.size + 1` doublings (`zivFuel W` = bit length
  of `W`, via `AzNat.size`, no `Nat.log2`).  Proofs: `Equiv/Ziv.lean` `roundVal_congr_of_no_boundary`
  (from `roundVal_congr_cell` with `j = ⌊log₂|v'|⌋ − p`, `k = ⌊v'/2^j⌋`), `Rounds`, `roundingPossible_eq`,
  `zivLoop_eq` (hypotheses: bracketing, `∀ w ≥ W` possible, `W ≤ w₀·2^fuel`), `lt_add_ulp_of_floor`
  (`x − ⌊x⌋_p < precScale x ≤ precScale ⌊x⌋_p`), `truncError_spec`, boundary arithmetic
  (`boundary_repr`, `exists_int_mul_sub_dyadic`, `one_div_le_abs_of_mul_eq_int`);
  `Equiv/AddSubRat.lean` `addRatApprox_spec`, **`addRatApprox_possible`** (termination: `v` boundary ⇒ `q`
  dyadic (`toRat_mem_precisionSet_of_dyadic`, via coprimality and `Nat.dvd_prime_pow`) ⇒ `lo = q` ⇒ bracket
  is a point; else `|v − b^±| ≥ 1/(den·2^a)` for the adjacent boundaries (`dist_sum_boundary`, integrality;
  their binade is at least `v`'s, and `⌊log₂|v|⌋ ≥ −|den| − a₀` from `|v| ≥ 1/(den 2^{a₀})`), while the
  bracket width `ε ≤ 2^(|num|+1−w)`), `addRatBound_le`, the three lift theorems.  The bound is deliberately
  loose (it costs a few doublings of fuel, never iterations: the loop stops at the first passing level,
  level 1 in all far cases).  Lean notes: `#guard` evaluates compiled code (the interpreter), not kernel
  reduction — a hang in a `#guard` is a runtime problem; the earlier `decide`-needs-structural-recursion
  rule is about kernel evaluation.  Tests include the exponent-`±10⁹` far cases in both directions and a
  sum `2^-80/3` above/below the one-bit midpoint.
**Timings (2026-11-15, `az_float_atan`, ms per call, median of 3 alternating passes;
`Benchmark/AzBigExpFloatAtan.lean`).**  `brkt` = one `atanBracket` at `w = P + 64`; `low` = the levels
of `atanLoop` below the top one (`|x| < 1` only).

| bits | x | `sin` | `ln` | `atan` | `brkt` | `low` | atan/sin | atan/ln |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 53 | 1/1000 | 0.101 | 0.067 | 0.191 | 0.189 | 0.087 | 1.88 | 2.84 |
| 53 | 5/7 | 0.136 | 0.080 | 0.384 | 0.415 | 0.252 | 2.81 | 4.77 |
| 53 | 3 | 0.114 | 0.082 | 0.404 | 0.415 | – | 3.53 | 4.88 |
| 53 | 1000 | 0.212 | 0.093 | 0.264 | 0.234 | – | 1.24 | 2.83 |
| 200 | 5/7 | 0.257 | 0.146 | 0.594 | 0.592 | 0.372 | 2.30 | 4.06 |
| 200 | 3 | 0.208 | 0.142 | 0.613 | 0.622 | – | 2.93 | 4.29 |
| 1000 | 1/1000 | 0.600 | 0.551 | 1.031 | 1.055 | 0.401 | 1.71 | 1.86 |
| 1000 | 5/7 | 0.786 | 0.542 | 1.308 | 1.346 | 0.664 | 1.66 | 2.41 |
| 1000 | 3 | 0.613 | 0.579 | 1.417 | 1.426 | – | 2.31 | 2.44 |
| 1000 | 1000 | 0.855 | 0.601 | 1.040 | 1.023 | – | 1.21 | 1.72 |
| 5000 | 5/7 | 7.50 | 5.44 | 7.83 | 7.48 | 2.12 | 1.04 | 1.44 |
| 5000 | 3 | 4.20 | 5.18 | 8.43 | 8.45 | – | 2.00 | 1.62 |
| 20000 | 1/1000 | 61.0 | 49.2 | 54.6 | 54.0 | 10.1 | 0.89 | 1.11 |
| 20000 | 5/7 | 72.0 | 50.1 | 63.7 | 64.5 | 12.3 | 0.88 | 1.27 |
| 20000 | 3 | 46.6 | 56.1 | 82.5 | 83.0 | – | 1.76 | 1.47 |
| 20000 | 1000 | 75.3 | 49.3 | 70.3 | 71.5 | – | 0.93 | 1.42 |

One bracket suffices everywhere (`atan` = `brkt`).  At large precision `atan` costs about one
`sin` (0.9–1.05 × for `|x| < 1`) and 1.1–1.5 × `ln`; the lower levels are under 20 % there, and
`|x| ≥ 1` pays `piBracket` (13 ms at 20000 bits) and two divisions on top.  At small precision
it is 2–3.5 × `sin` and 3–5 × `ln`, and the lower levels are 45–65 % of a bracket (0.25 of
0.38 ms at 53 bits for `5/7`): each of the ≈ 4 levels below the top works at
`K + lg K + 64` bits, so the 64 guard bits and the per-level overhead dominate.  Candidates:
fewer, cheaper low levels (a `UInt64`/table seed of ≈ 20 bits, smaller guard at the low
levels), order five, and the skipping of levels for small `t`.  `HAdd`/`HSub` instances (user
  decision): nearest at the float's precision, `1` for a special float (`ratOpPrecision`), consistent with
  `combinedPrecision` and with Malachite, although `zero + 1/3 = 1/4` is a little awkward.
- 2026-10-05: **`AzBigExpFloat × AzRat`, `AzBigExpFloat / AzRat`, `AzRat / AzBigExpFloat`** (`MulRat.lean`, `DivRat.lean`, Equiv,
  tests) — **without Ziv.**  A first `×` used the Ziv bracket (`x·lo`, `x·hi` by the sign of `x`) and needed
  an exactness pre-test (`3 · 1/3 = 1` is a boundary with non-dyadic `q`, and a bracket straddles it
  forever): product dyadic iff the odd part of `den` divides `m`, then `mulRatExact`; it was proven and
  gate-green (commit history), then replaced.  Working out `q / x` showed the structural fact: for a product
  or quotient the exponent of `x` factors out as a pure shift — `x·q = ±(m·num/den)·2^(e−|m|)`,
  `x/q = ±(m·den/num)·2^(e−|m|)`, `q/x = ±(num/(den·m))·2^(|m|−e)` — so each is ONE `ofFractionRound` of a
  small unreduced fraction (a single division, no gcd; the primitive from the decimal round-trip work)
  followed by an exact shift: no loop, no fuel, no termination proof, no exactness test, cost at or below
  one Ziv level.  Ziv is needed only for `±`, where the exponent enters the numerator.  (User: Malachite does
  not use Ziv for these either.)  Proofs: `Equiv/Shift.lean` `log_abs_mul_two_zpow`, `val_round_mul_two_zpow`
  (rounding commutes with scaling by `2^k`, via the integer-rounding form `val_round_precisionSet` and the
  scale-covariance of `precScale`), `roundVal_mul_two_zpow` (float by `toVal_injective`, tag by
  `compare_mul_right_pos`); `Equiv/MulRat.lean` `shift_ofFractionRound_eq`, `finiteVal_mul_toRat`,
  `sign_eq_decide_pos`, `mulRatPrecRound_eq_liftVal`; `Equiv/DivRat.lean` `finiteVal_div_toRat`,
  `toRat_div_finiteVal`, `divRatPrecRound_eq_liftVal`, `ratDivPrecRound_eq_liftVal` (specials by the
  `Spec.div` lemmas: `x/0 = ±∞` by the sign of `x`, `0/0` NaN, `q/±∞ = 0`, `q/0 = ±∞` by the sign of `q`).
  The Ziv termination geometry (`adjacent_boundaries`, `no_boundary_of_dist`, …) stays in `Equiv/Ziv.lean`
  for the sum.  `HMul`/`HDiv` instances at the float's precision.  Tests: exact and rounded products and
  quotients in all modes and both signs, ties, exponents `±10⁹`, the instances.  NOT timed.  The mixed
  `AzBigExpFloat`/`AzRat` arithmetic is complete.
- 2026-10-05: **Constants** (`Constants.lean`, `Equiv/Constants.lean`, `Tests/Constants.lean`; user request,
  after Malachite's `Float` constants `(prec, rm) ↦ Float`).  Spec form `liftVal₀ v p mode := roundVal p
  mode v` (nullary lift, in `Equiv/Rounding.lean`).  `sqrt2PrecRound p mode = sqrtPrecRound two p mode`,
  `sqrt2 p`; `sqrt2PrecRound_eq_liftVal₀ : … = liftVal₀ (some √2) p mode` via `sqrtPrecRound_eq_liftVal`,
  `toVal_two`, `Spec.sqrt_coe`.  Tests: 1, 2, 53 bits in several modes (binary64 `0x1.6a09e667f3bcd`
  is ABOVE `√2`, tag `.gt`), shortest decimals at 53 and 100 bits.  Note: `sqrtPrecRound` at precision `0`
  returns `(zero, .gt)` where the other operations return `NaN` — harmless (precision `0` is outside every
  spec) but inconsistent; left as is.
- 2026-10-05: **all quadratic-irrational constants of Malachite** (user request): `sqrt3`, `sqrt5`
  (`sqrtPrecRound (ofAzNat 3/5)`), `sqrt2Over2`, `sqrt3Over3`, `sqrt5Over5` (`rsqrtPrecRound`; spec value
  `√n / n`, from `(√n)⁻¹` by `Real.sqrt_div_self'`), and `phi` = `(1 + √5)/2` — the first constant that is
  not a single primitive: Ziv's loop (`phiApprox w`: `l = ⌊√5⌋_w`, `h = l + truncError`, ends
  `addPrecRound (l >>> 1) oneHalf` and `addPrecRound (h >>> 1) oneHalf`, exact floats plus one half; start
  `p + 64`, fuel `zivFuel (2p + 6)`).  Termination `phiApprox_possible`: `φ ∈ (1, 2)` is irrational
  (`irrational_sqrt_natCast_iff`, `¬ IsSquare 5` by `interval_cases` — `decide` cannot evaluate `Nat.sqrt`),
  so not a boundary; for a boundary `b` adjacent to `φ` (`1 ≤ b < 5/2`, `b = M 2^k`, `k ≥ −p`),
  `c = 2b − 1` is a multiple of `2^-p`, `5 − c²` a nonzero multiple of `4^-p`, hence
  `|φ − b| = |√5 − c|/2 = |5 − c²| / (2(√5 + c)) ≥ 2^(−2p−4)`, while the bracket has width
  `ε/2 ≤ 2^(1−w)`; `w ≥ 2p + 6` suffices.  Tests: hand-rounded low precisions for all seven constants,
  the 53-bit decimals, and `√2/2` against `√2 >>> 1` (an exact shift, so the two routes must agree).
  Further constants (`π`, `e`, `ln 2`, Euler's `γ`, …) need the elementary functions or dedicated series
  (MCA Ch. 4, user to supply text).
- 2026-10-05: **Prouhet–Thue–Morse constant** (`ProuhetThueMorse.lean`, `Equiv/ProuhetThueMorse.lean`, `Tests/ProuhetThueMorse.lean`;
  user request, "implement it efficiently: the limbs of an approximation take on only two values").
  Definition `prouhetThueMorseConstant : ℝ := ∑' n, tₙ / 2^(n+1)` (noncomputable, in Equiv), `prouhetThueMorseSeq` by binary
  recursion (WF on `n / 2`; equation lemma `prouhetThueMorseSeq_eq` holds at `0` too).  Key identity `t (2^k a + b) =
  t a xor t b` (`b < 2^k`) ⇒ word `j` of 64 bits is `T₆ = 0x6996966996696996` or its complement by `t j`;
  `prouhetThueMorseLimbs N = ofLimbs (Array.ofFn fun i => prouhetThueMorseLimb (N − 1 − i))` (no arithmetic at all).
  Rounding: `Y = first p + 2 bits`, floor `Y >>> 1`, round bit `Y % 2`, `exact = false` and `cmpMid ≠ .eq`
  always (the sequence is not eventually constant: `t (2^k) = 1`, `t (3·2^k) = 0`), then `roundFromFloor` +
  `normalizeCarry` with exponent `−1` (`1/4 < τ < 1/2`).  Proof pattern = the sqrt assembly
  (`roundFromFloor_spec`, `abs_toInt_round_bounds`, `normalizeCarry_spec`, `toVal_injective`,
  `compare_mul_right_pos`).  Word value: `ptmWord` (`T₀ = 0`, `T_(k+1) = T_k·2^(2^k) + (2^(2^k) − 1 − T_k)`),
  `ptmWord_eq_sum`, and `prouhetThueMorseWord.toNat = ptmWord 6` by `decide` (6 structural steps — `decide` on the
  64-term sum with the WF `prouhetThueMorseSeq` would not reduce).  Real side: `Summable.sum_add_tsum_nat_add`,
  `Summable.le_tsum`, `Summable.tsum_lt_tsum`, `tsum_geometric_two'`.  Lean notes: `congr 1` on an equation
  between `Finset.sum`s hits a whnf timeout (it unfolds the sum) — use `congrArg₂ (· + ·)`; `decide` cannot
  evaluate `Nat.sqrt`/WF functions (`¬ IsSquare 5` by `interval_cases`).  Values checked: 53 bits
  `0x0.69969669966968`, `0.4124540336401076`; 100 bits `0.4124540336401075977833613682584`.
- 2026-10-05: **prime constant** (`PrimeConstant.lean`, `Equiv/PrimeConstant.lean`, `Tests/PrimeConstant.lean`;
  user request, "use our existing prime sieve").  `primeConstantReal : ℝ := ∑' n, [n prime] / 2^n`
  (noncomputable, Equiv).  The bits are the sieve bitmap `primeSieve (64 N)` (bit `n` ↔ `n` prime) read
  backwards: `primeConstantLimbs N = ofLimbs (Array.ofFn fun i => wordOfBits fun l => S.testBit (64N − (64 i +
  l)))`, with `wordOfBits f` a 64-step `foldl` adding `1 <<< l` (`toNat_wordOfBits` by induction on the
  prefix length with the invariant `sum < 2^j`, so no overflow; UInt64 lemmas `toNat_add/shiftLeft/ofNat'`).
  Regrouping `sum_mul_pow_regroup` (plain, no reversal) then `Finset.sum_range_reflect` to reindex `m ↦ 64N −
  n`.  The rounding is the Prouhet–Thue–Morse assembly verbatim (`roundFromFloor` on the first `p+1`
  significant bits, exponent `−1`, `1/4 < ρ < 1/2`): tail in `(0, 1)` via `Nat.exists_infinite_primes
  (E+1)` and the composite `4(E+1) = 2 · 2(E+1)` (`Nat.not_prime_mul`).  Lean notes: rewriting the condition
  of `if Nat.Prime n` with the sieve iff timed out at whnf (the decidability instance of `Nat.Prime`
  unfolds) — use `by_cases` + `ite_eq_left/right`; `if_pos/if_neg` are deprecated.  Values: 53 bits
  `0.41468250985111166`, `0x0.6a28a20a08a208`; 100 bits `0.4146825098511116602481096221542`; 20000 bits
  in well under a second (sieve + bit copy).  Together with the Thue–Morse constant these are the two
  bit-pattern constants; the remaining Malachite constants need series.

* **2026-10-01 — representation decided and core implemented.**  The first draft stored no
  precision (significand of exactly `p` bits, LSB-aligned); switched to the Malachite layout for
  the constant-factor reasons above, at the author's request.  Negative zero removed, also at
  the author's request.  Milestone 1 files written: `AzBigExpFloat/Basic.lean`,
  `AzBigExpFloat/Conversion.lean`, `AzBigExpFloat/Equiv/Basic.lean`, `AzBigExpFloat/Equiv/Conversion.lean`,
  `AzBigExpFloat/Tests/Basic.lean`.
* **2026-10-01 — the fixed-precision target and the noncomputable conversion.**  At the author's
  request: `floatSet p` (values of the non-`NaN` floats of precision `p`; `floatSet_eq` shows it is
  `precisionSet 2 p ∪ {⊤, ⊥}`), a `RoundingTarget` instance built by adjoining the infinities to
  `precisionSet 2 p`'s (the tiebreak defers to `precTiebreak`; infinities never tie), and
  `val_round_floatSet`.  `ofEReal p mode x` chooses the float whose value is the rounding
  (`±∞` fixed), `ofVal` sends `none` to `nan`.  `toVal_injective` (the left-aligned
  representation of a value at a precision is unique: sign from the value's sign, exponent from
  `2^(e−1) ≤ |v| < 2^e`, significand from the value) turns value equalities into equalities of
  floats: `ofAzRatRound_eq_ofEReal` and `ofVal_toVal`.
* **2026-10-01 — symmetric targets and the lifting layer.**  `precTiebreak` redefined on the
  magnitudes' coordinates (even wins; equal parities fall back to the candidate nearer `0`, then
  the first), which agrees with the old rule on genuine ties and makes `precisionSet b p` a
  `SymmetricRoundingTarget`; `floatTiebreak` extended with the finite-beats-infinite rule and
  `floatSymmetricRoundingTarget` proven.  `roundVal`, `applyReal`, `liftVal`, `lift`, `liftVal₂`,
  `lift₂`, `liftE` (total `EReal → EReal` functions) with `roundVal_coe`, `roundVal_of_toVal`,
  `lift_coe`, and `neg_eq_lift` (`liftE (fun v => -v) x p mode = (-x, .eq)` at the float's
  precision; `EReal`'s own negation supplies `-(±∞) = ∓∞`, at the author's suggestion).
* **2026-10-02 — milestone 2.**  `setPrecRound`/`setPrec`/`ulp?` and `partialCompare` with the
  Boolean relations, each specified by a lift or by the values: `setPrecRound_eq_liftE`,
  `partialCompare_eq`, `eqIEEE_iff`.  `normalize_spec` factors the carry normalization shared by
  `ofAzRatRound` and `setPrecRound` (and by the coming arithmetic); `log_abs_finiteVal` turns
  the exponent convention into `Int.log`.  The hand-computed test for `1/3` at `64` bits caught
  a wrong expectation (the `63`-bit value) — the tests are doing their job.
* **2026-10-02 — shifts.**  `shiftLeft x k`/`shiftRight x k` (`k : AzInt`, `<<<`/`>>>` also with a
  `Nat`): exponent arithmetic only.  `toVal_shiftLeft : (x <<< k).toVal = x.toVal.map (· * 2^k)`
  (`EReal.top_mul_of_pos` handles the infinities) and `shiftLeft_eq_liftE`.
* **2026-10-02 — hexadecimal debug format.**  Writer: `E = ⌊(e−1)/4⌋`, leading digit holds
  `m' = ((e−1) mod 4) + 1` bits, `D = ⌈(p − m')/4⌉ + 1` digits of `N = core · 2^(4(D−1)+m'−p)`;
  scientific layout iff `E ≤ −6 ∨ E ≥ D`, never an empty fractional part, `#p` suffix; the
  layout rules were checked against an independent Python model and Malachite's own vectors.
  Reader: strict grammar (`NaN`, `±Infinity`, `0x0.0`, or `-?0x<digits>[E±d]#p`), rebuilding
  `mkFinite sign (|N| + 4(E − k)) p (N >>> (|N| − p))` and rejecting inexact or zero-with-precision
  inputs.  Proof `ofHexChars_toHexChars`: a shape lemma for the reader (`ofHexChars_shape`),
  digit-string lemmas via `AzRat.parseMagnitude_eq`, and per layout the rebuilt exponent equals
  `e` (`omega` over `4E + m' = e`).  No `i64` hypotheses: the exponent digits are parsed as an
  `AzNat`.
* **2026-10-02 — decimal output.**  Author's rule (as clarified: the literal Floor/Ceiling
  agreement would be exactness): the smallest `p` such that the nearest `p`-digit decimal of the
  exact value converts back to the float at its precision.  The predicate is monotone, so `p` is
  found by `searchLeast` below `⌈P·log₁₀ 2⌉ + 2` (doubled if the estimate ever failed).  Output
  layout is `toSci`'s with the `.0` convention: `1.0`, `0.5`, `1.0e6`, `8.0e-6`,
  `0.3333333333333333`.  Proven: `SciNumber.toRat_toAzRat`, the search lemmas, and
  `toDecimalString_spec`; the digit bound itself is checked at run time.
* **2026-10-02 — addition and subtraction.**  Source: the author's reformatted MCA §3.2.1
  (Algorithm FPadd, Table 3.2, Theorem 3.3) and §3.2.2 (cancellation, Sterbenz).  FPadd's
  round/sticky bits and `round2` were replaced by a single exact rounding `roundScaled` of
  `±S · 2^w`, with the near/far split at `G = T + 2` justified by the cell argument above; the
  near case is exact integer arithmetic on a common scale.  Proofs: `roundScaled_eq_roundVal`
  (via `normalize_spec`), `toInt_round_intSet_congr`/`roundVal_congr_cell` (two reals in the same
  open half-cell round identically in every mode, with equal tags), `roundVal_far`,
  `addMagnitudes_eq`/`subMagnitudes_eq`, `addPrecRound_eq_liftVal₂`, `subPrecRound_eq_liftVal₂`.
  Test expectations were computed by hand (e.g. `1 + 2^−100` at 53 bits rounds to `1` with tag
  `.lt`, Floor gives `0x0.fffffffffffff8#53` for the difference).
* **2026-10-02 — multiplication and squaring.**  Source: the author's reformatted MCA §3.3
  (FPmultiply, the short-product error analysis of Theorem 3.5, the middle product, Payne–Hanek).
  Only FPmultiply is used: a full product of the cores and one `roundScaled`.  The short
  product (error up to `3(n − 1)` units) would need a fallback to decide the rounding and the
  tag, so it is deferred; the middle product is noted for Newton division (§4.2).  Proofs are
  short on top of `roundScaled_eq_roundVal`: `mul_cores_scaled`, `Spec.mul_inf_coe`/`mul_coe_inf`
  (sign of an infinite product), `mulPrecRound_eq_liftVal₂`, `sqrPrecRound_eq_liftE`.
* **2026-10-02 — division.**  Source: the author's reformatted MCA §3.4 (reciprocal and Newton's
  iteration, Lemma 3.7, Algorithm ApproximateReciprocal and Lemma 3.8, the wrap-around trick,
  §3.4.2 with Theorem 3.9, DivideNewton, Lemma 3.10, ShortDivision and Theorem 3.11, Barrett and
  Lemma 3.12).  Decision: the correctly rounded primitive is the direct reduction of §3.4.2 to one
  rounded integer division of the scaled cores (`AzInt.divRound`, already proven against the
  rounding spec), since every approximate method needs a correction before it rounds correctly;
  the reciprocal, middle product and Lemma 3.10 truncation are recorded for later.  Proofs:
  `quotient_scale_bounds` (the `p`-bit scaling), `divCores_eq` (via `val_round_precisionSet`,
  `AzInt.toInt_divRound`/`snd_divRound`, `normalizeCarry_spec` = `normalize_spec`),
  `divPrecRound_eq_liftVal₂`.  Lean note: `set` variables had to be made opaque with
  `clear_value` once their defining facts were recorded, otherwise unification unfolded the
  symbolic `AzInt.divRound` and timed out.
* **2026-10-02 — square root.**  Source: the author's reformatted MCA §3.5 (Algorithm FPSqrt,
  Theorem 3.13).  FPSqrt covers directed modes only; round-to-nearest (Exercise 3.14) was derived
  from first principles: `√M` lies in `(s, s+1)` with `s = ⌊√⌊M⌋⌋`, is exactly `s` iff the
  remainder vanishes and nothing was shifted out, and sits below, at or above the midpoint
  `s + 1/2` according to the exact comparison `4M ⋚ (2s+1)²` (ties are real: `√(9/4) = 3/2`).
  The general decision procedure `roundFromFloor` and its spec `roundFromFloor_spec` (against
  `round intSet`, all five modes, including the even tiebreak) are reusable for any future
  irrational-valued operation computed through a floor and a midpoint test.  Proofs:
  `compareScaled_eq`, `scaled_floor`, `sqrtCore_eq`, `sqrtPrecRound_eq_liftVal`.
* **2026-10-02 — fast shortest-decimal output.**  The author observed that printing a
  10,000-bit square root took seconds under `#eval`.  Measured compiled (`az_float_to_string`):
  the square root itself is 0.02 ms; the print was 39 ms, of which a round-trip probe's `toSci`
  and `ofAzRat` were 0.04 and 0.03 ms but `SciNumber.toAzRat` was 9.5 ms — the gcd that reduces
  the fraction `mantissa / 10^scale` to lowest terms dominated everything.  Two changes:
  (1) `shortestDecimalPrecision` gallops down from the digit bound (`hi − 1, hi − 3, hi − 7, …`)
  and bisects the last step (`searchLeastFromTop`, same three lemmas as `searchLeast`), since the
  answer is almost always within a few digits of `⌈P·log₁₀ 2⌉ + 1`; (2) the probe rounds the
  unreduced fraction directly with the division machinery (`ofFractionRound`, proven equal to
  rounding the reduced rational by `ofFractionRound_eq` and `fst_ofFractionRound`, with
  `SciNumber.value_eq_fraction`), so no gcd is computed.  `decimalRoundTrips_iff` keeps its old
  statement, so `toDecimalString_spec` is unchanged.  Result (compiled, ms): 53 bits 0.115 →
  0.004; 1,000 bits 3.6 → 0.018; 10,000 bits 39 → 0.37; 100,000 bits 722 → 20; the interpreted
  `#eval` of the 10,000-bit print went from 3.8 s to 1.15 s (the rest is interpretation).  The
  interval test considered earlier is not needed.
* **2026-10-02 — text input.**  `AzBigExpFloat/OfString.lean`: `ofDecimalStringRound`,
  `ofDecimalString` (specials tested first, then `fromSci` and `ofAzRatRound`).
  `Equiv/OfString.lean`: `ensurePoint` lemmas (`ensurePoint_of_mem`, `ensurePoint_no_e`,
  `ensurePoint_e`, `mem_ensurePoint`, `ensurePoint_ne_special`), `sciVal_append_zero`,
  `fromSci_ensurePoint_toString` (a copy of the `fromSci_toString` case analysis in which the
  three point-free shapes acquire `.0`; restricted to bases at most 14 and a lowercase `e`, since
  `ensurePoint` looks for `'e'`), `toVal_ofDecimalStringRound`, `ofDecimalString_toDecimalString`.
  Lean notes: specials are tested before parsing so that the lemmas about them need no kernel
  evaluation of `fromSci` on string literals; `congr 1` on `some (ofAzRatRound (ofRat …) …).1 =
  some x` timed out (its `rfl` attempt unfolds the conversion), `Option.some.injEq` does not; the
  base of `decimalOptions` is rewritten to the literal `10` by `rfl` before unifying with
  `fromSci`'s default base.
* **2026-10-02 — milestone 5 complete.**  `toSci` with options, literals and `Repr`, and the
  `Float` conversions.  Discovery: Lean 4.34's `Float` is `structure Float where ofModel ::
  toModel : Float.Model`, a wrapper around a logical model (a valid binary64 bit pattern with
  `unpack`/`pack` to `UnpackedFloat`: `NaN`, signed infinity, signed zero, `± m · 2^e`), so
  `(Float.ofModel m).toModel = m` is `rfl` and conversions can be proven end to end rather than
  only at the bit level.  `toFloat64` rounds with our own proven `AzInt.shiftRightRound` (the
  model's `round` is nearest-even only and has no lemmas) and packs with the model's `pack`; the
  inverse theorem `unpack_pack` is BitVec bookkeeping (`unpackMantissa/Exponent_packComponents`
  from core, our `unpackSign_packComponents`, `Nat.two_pow_add_eq_or_of_lt` for the hidden bit).
  Lean notes: `rw` cannot rewrite under the `0 < mantissa` proof argument of `UnpackedFloat.finite`
  (unfold `Binary64`/`toVal` first); `UnpackedFloat` has no `DecidableEq` (closed cases via `simp
  +decide only`); `Int.ceil_nonpos` is an iff.
* **2026-10-04 — reciprocal square root.**  Source: the author's reformatted MCA §3.5.1 (Lemma
  3.14, Algorithm ApproximateRecSquareRoot with Lemma 3.15, and the FFT-range remark).  The
  Newton route is an approximation with error `2β^(−n)` and is recorded for later; the primitive
  reuses the square-root method with the scaling `D` chosen per parity and the power-of-two
  boundary case, so that no carry analysis is needed and `roundFromFloor` does the rounding.
  Proofs: `AzInt.toInt_shiftRight_one` (floor halving of the exponent), `rsqrtCore_eq` (the three
  `D` cases give `2^(2p−2) ≤ 2^D/n < 2^(2p)`, then the tail of `sqrtCore_eq`),
  `rsqrtPrecRound_eq_liftVal`.
* **2026-10-09 — sums of lists.**  `AzBigExpFloat/Sum.lean`: `sumPrecRound xs p mode`, the correctly
  rounded sum of a list, derived from first principles (no source text): exact accumulation of a
  window of `W = p + ⌈log₂ n⌉ + 3 + 64` exponents below the largest term (`exactAdd` at the
  precision `exactSumPrec`, which holds any sum of two floats exactly), the tail bounded by
  `T = 2^(e_max(R) + ⌈log₂ |R|⌉)`, a restart on `S₁ :: R` when the window sum is below
  `2^(p+4) T` (cancellation; the list shrinks, so the fuel is the length — a one-term window
  cannot cancel, since its term is at least `2^(e_max − 1)` and the tail lies `W` exponents
  lower), and otherwise the Ziv bracket `(S₁ − T, S₁ + T)` with `roundingPossible`; when a
  boundary lies inside, it is unique (two `(p+1)`-bit floats of magnitude at least `2^(E−2)`
  are at least `2^(E−2−p)` apart, the bracket is narrower) and equal to the `(p+1)`-bit
  truncation of the upper end, and the side is decided by the exact sign of `(S₁ − b) + ΣR`
  (`signSum`, the same windowing with window `⌈log₂ n⌉ + 2`), the midpoints of the two
  half-brackets rounding like the sum.  Pitfall found by the tests: the first version computed
  `S₁ − T` exactly, which for terms `2^(10⁹)` and `2^(−10⁹)` built `2·10⁹`-bit intermediates
  (a 396 s test build); the ends are now rounded outward at precision `W` by `addPrecRound`
  (error at most `2^(E+3−W)` each), which forced the cancellation threshold up to `2^(p+4) T`
  for the uniqueness argument.  `Equiv/Sum.lean`: `Spec.sum`, `Spec.sum_eq`, `exactAdd`
  exactness, `splitWindow_spec`, `tailBound_spec`, `signSum_eq`, `boundary_dist`,
  `floor_err_le`, `setPrecRound_floor_spec`, `sumFinite_eq`, `sumPrecRound_eq`.  The `none`
  answer of `roundingPossible` is never analysed: the boundary branch is correct whether or not
  rounding was possible.  Lean notes: the equation lemma of a catch-all match arm (`| _ =>`)
  carries the side hypothesis `l = [] → False` under `rw` — use `rw [f.eq_def]`; terms
  introduced after a `set` are not abstracted, so the bracket lemma takes the operands' values as
  hypotheses (`toVal_addPrecRound_floor`); `roundFloor` and `isGreatest_roundFloor` need
  `open RoundingTarget`.  Not timed.
* **2026-10-09 — products of lists.**  `AzBigExpFloat/Product.lean`: `productPrecRound xs p mode`.
  No approximation is needed: the value of a finite float is `±core · 2^scale`, so the exact
  product is the balanced product tree of the cores (`AzNat.product`) on the summed scale, and
  one `roundScaled` rounds it — the `n`-ary form of `mulPrecRound`.  Specials by flags (`NaN`;
  zero with an infinity; an infinity with the sign `productSign`, the parity of the negative
  factors; zero), the empty product is `1`.  `Equiv/Product.lean`: `Spec.product` (fold of
  `Spec.mul` from `1`), `Spec.product_eq` (case form, proven by explicit `by_cases` on the three
  flags of the tail rather than `split_ifs`, which also splits the `if productSign` inside the
  value), `realProd_spec`, `realProd_eq`, `productPrecRound_eq`.  Tests include agreement with
  a fold of exact two-operand multiplications over several lists, precisions and modes.  Lean
  notes: `AzRat.parse` reads fractions, not decimals (`"-3/2"`, not `"-1.5"`);
  `List.filterMap_cons_some` takes the `f a = some b` proof as its only explicit argument.
  Not timed.

* **2026-10-16 — square root of a rational.**  `AzBigExpFloat/SqrtRat.lean`: `sqrtRatPrecRound q p
  mode : AzBigExpFloat × Ordering`.  First principles, mirroring `sqrtCore`: `e = ⌊log₂ (n/d)⌋` from
  the sizes and one `normalizedCompare` (as `AzRat.floorLogBase2Abs`, recomputed in `AzInt` so no
  `ℤ → AzInt` conversion is needed), `h = ⌊e/2⌋` by `AzInt.shiftRight 1`, half shift
  `k = p − 1 − h` applied as `2k` to `n` (k ≥ 0) or `d` (k < 0), so `√(A/D) ∈ [2^(p−1), 2^p)`;
  floor `s = AzNat.sqrt (A / D)` (one division; `⌊√⌊x⌋⌋ = ⌊√x⌋`), exactness `s²·D = A` and
  midpoint `4A ⋚ (2s+1)²·D` through `AzNat.compareProduct` (the swap of the product comparison
  gives the midpoint tag), `roundFromFloor`, `normalizeCarry` at exponent `h + 1`.  No Ziv loop
  and no reduction of the fraction.  `Equiv/SqrtRat.lean`: `roundFromFloor_normalizeCarry_eq`
  (the tail of `sqrtCore_eq`, factored out as a reusable lemma: a `roundFromFloor` result
  normalized at exponent `E` is `roundVal` of `y · 2^(E − p)`), `floorLog2_bounds`,
  `toInt_shiftRight_one`, `sqrtRatCore_eq`, `sqrtRatPrecRound_eq = roundVal p mode (Spec.sqrt q)`.
  Tests include agreement with `sqrtPrecRound` on exactly representable rationals in all modes.
  `rsqrtRatPrecRound q p mode` (same files, same day): `1/√(n/d) = √(d/n)` exactly, so it is
  `sqrtRatCore d n` with `0 ↦ +∞`; `rsqrtRatPrecRound_eq` via `Real.sqrt_inv` and `inv_div`.
  Not timed.

## MCA Chapter 4 ledger (elementary and special functions)

Theory first, algorithms later (user instruction 2026-10-16): each chunk of MCA Ch. 4 is digested
into Lean theorem statements (proven where feasible) before anything is implemented.

* **§4.1 Introduction (2026-10-16).**  No theorems.  Conventions adopted for this chapter: binary
  radix; `n` is the target *relative* precision in bits (absolute error `2^(−n)` for values near
  `1`); rounding is not analysed in Ch. 4 — the Ch. 3 machinery (`roundVal`, Ziv) supplies correct
  rounding on top of the approximations.  Methods announced: Newton (§4.2, inverse functions,
  e.g. `exp` from `ln`), power series (§4.4), asymptotic expansions (§4.5), continued fractions
  (§4.6), recurrences (§4.7), AGM (§4.8), binary splitting (§4.9), contour integration (§4.10).

* **§4.2 Newton's method via linearization (2026-10-16).**  States: Taylor at `x₀` (4.1), the
  step `x₁ = x₀ − f(x₀)/f'(x₀)` with `x₁ − ζ = O(|x₀ − ζ|²)`, halving `|x₁ − ζ| ≤ |x₀ − ζ|/2` near
  the zero, the iteration (4.2), order of convergence at least two (`|e_{n+1}| ≤ K|e_n|²`), and
  (4.3) `e_{n+1} = f''(ζ)/(2f'(ζ)) e_n² + O(|e_n|³)` for `f ∈ C³`.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/Newton.lean` (namespace `Azurite.BZ`, all proven): Taylor
  with Lagrange remainder to orders 1–3 between any two points in either order (`uIcc`/`uIoo`,
  through the Cauchy mean value theorem rather than Mathlib's one-directional
  `taylor_mean_remainder_lagrange`), `newtonStep`/`newtonSeq`, `newtonStep_sub_root` (= (4.1)
  rearranged, exact), `abs_newtonStep_sub_root_le` (`K = M/(2m)` from `|f''| ≤ M`, `|f'| ≥ m` on
  the interval of radius `r` about `ζ`), `newtonSeq_bounds` (stay in the interval, halve,
  `K|e_n| ≤ (K|e_0|)^(2^n)` once `K|e_0| ≤ 1/2`), `abs_newtonSeq_sub_root_le`
  (`|e_n| ≤ |e_0|/2^n`), `tendsto_newtonSeq`, and (4.3) as the explicit bound
  `newtonStep_sub_root_cubic`: `|e₁ − f''(ζ)/(2f'(ζ)) e₀²| ≤ (7M₃/(6m) + M₂²/(2m²)) |e₀|³`
  (the `O(·)` form follows; not stated separately).  Hypotheses are explicit `HasDerivAt`
  derivatives, so the later concrete functions (`1/x`, `1/√x`, …) plug in directly.  Multi-
  variable Newton (Jacobian) not formalized — not needed for the planned scalar iterations.
  Lean notes: build `HasDerivAt` terms with a type ascription and `congr_deriv`, not `convert`
  (Pi-operation function shapes don't match syntactically); after `field_simp`, substitute the
  Taylor identities with `generalize … at` + `subst` before `ring`.

* **§4.2.1 Newton's method for inverse roots (2026-10-16).**  States: for `f(x) = y − x^(−m)`,
  `f'(x) = m x^(−(m+1))`, Newton's step is `x + x(1 − xᵐy)/m` (4.4), division-free apart from
  the integer `m`, converging to `y^(−1/m)` from a close enough start; `m = 1, 2` are the
  reciprocal and reciprocal square root (§4.2.2–4.2.3).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/InverseRoot.lean` (all proven): `inverseRootFun`/`'`/`''`
  (as `y − 1/xᵐ`, `m/x^(m+1)`, `−m(m+1)/x^(m+2)`, `HasDerivAt` for `x ≠ 0`), `inverseRootStep`,
  `inverseRootSeq`, `newtonStep_inverseRootFun` ((4.4) = Newton's step), `rpow_neg_inv_pow_mul`
  and `inverseRootFun_root` (the zero), `inverseRootStep_rel` (relative-error form, the tool
  for the exact error recurrences of the next two subsections), `exists_tendsto_inverseRootSeq`
  (local convergence from the generic `newtonSeq_bounds`/`tendsto_newtonSeq` with `r = ζ/2`,
  `M = m(m+1)/(ζ/2)^(m+2)`, `m_lo = m/(3ζ/2)^(m+1)`, `δ = min(r, 1/(2K))`; the iterates never
  vanish, so they are Newton's).  Lean notes: `HasDerivAt.inv` needs
  `Mathlib.Analysis.Calculus.Deriv.Inv` (otherwise field notation reports a missing
  `HasFDerivAtFilter.inv`); `eq_inv_of_mul_eq_one_left` for `a * b = 1 → a = b⁻¹`.

* **§4.2.2 Newton's method for reciprocals (2026-10-16).**  States: `m = 1` gives (4.5)
  `x_{j+1} = x_j + x_j(1 − x_j y)`; with `u_j = 1 − x_j y`, `u_{j+1} = u_j²` (4.6), `u_j = u_0^(2^j)`
  (4.7); convergence iff `|u_0| < 1` iff `x_0 y ∈ (0, 2)`; bits double per step so the iteration
  count is predictable; hardware use with `y ∈ [1/2, 1)` and a table start.  Computational
  issues: (4.8) `x_j(2 − x_j y)` is mathematically but not computationally equivalent — in (4.5)
  the correction product needs only `n/2` bits, in (4.8) the product needs `n`; rule: separate
  terms of different order (exception: Schönhage's `3M(n)/2` reciprocal, §3.8).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/Reciprocal.lean` (all proven): `reciprocalStep`/`Seq`
  (computable, real-valued), `recipError`, (4.6), (4.7), `reciprocalSeq_sub_inv`
  (`x_j − 1/y = −u_0^(2^j)/y`), `abs_recipError_lt_one_iff`, `tendsto_recipError_iff`,
  `tendsto_reciprocalSeq_iff` (both directions; the "only if" via `|u_0|^(2^j) ≥ 1`),
  `abs_recipError_reciprocalSeq_le` (`2^(−k)` → `2^(−k·2^j)`), `abs_recipError_reciprocalSeq_le_of_le`
  (`n ≤ k·2^j`), `recipError_one_le_half`; the precision remark as exact identities for a product
  with relative error `θ`: `recipError_reciprocalStep_perturbed` (`u² − θ·u·(xy)`) vs
  `recipError_reciprocalStep'_perturbed` (`u² − θ(1 − u²)`), and the bound `3ε²` when
  `|u|, |θ| ≤ ε ≤ 1`.  Not formalized: the table-lookup start (no table yet), §3.4.1's concrete
  algorithm (already implemented exactly, `divCores`), the §3.8 exception.  Design note for the
  implementation phase: Newton reciprocal steps must compute `x(1 − xy)` at half precision and
  add it at full precision.

* **§4.2.3 Newton's method for (reciprocal) square roots (2026-10-16).**  States: `m = 2` gives
  (4.9) `x_{j+1} = x_j + x_j(1 − x_j² y)/2` → `y^(−1/2)`, division-free except by 2 (Ex. 3.15);
  `y^(1/2) = y · y^(−1/2)` in one multiplication; Newton on `x² − y` gives Heron (4.10)
  `(x_j + y/x_j)/2`, which divides by `x_j` each step, so (4.9) is expected to be cheaper
  (division vs multiplication cost); both second order; see §3.5.1, §3.8.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/InverseSqrt.lean` (all proven; goes beyond the text with the
  exact error recurrence): `rsqrtStep`/`rsqrtSeq`, `rsqrtError u = 1 − x²y`,
  `rsqrtError_rsqrtStep` (`u' = u²(3 + u)/4`), `|u| ≤ 1 ⇒ |u'| ≤ u²`, `|u_j| ≤ |u_0|^(2^j)`,
  `rsqrtStep_rel` (`ε' = −(3ε² + ε³)/2`, via `inverseRootStep_rel`), `rsqrtStep_pos`,
  `abs_rsqrtError_lt_one_iff` (`x_0² y ∈ (0, 2)`), `rsqrtSeq_pos`, `tendsto_rsqrtSeq` (basin:
  every `x_0 > 0` with `x_0² y < 2`), `inv_sqrt_eq_rpow`; `sqrt_eq_mul_inv_sqrt`,
  `mul_inv_sqrt_rel` (the final multiplication preserves the relative error exactly); Heron:
  `heronStep`/`heronSeq`, `newtonStep_sq_sub`, `heronStep_sub_sqrt` (`(x − √y)²/(2x)`),
  `sqrt_le_heronStep`, `heronStep_le`, `heronStep_sub_sqrt_le`, `tendsto_heronSeq` (from every
  `x_0 > 0`: one step lands above `√y`, then the error halves).  Not formalized: the cost
  comparison (no cost model for ℝ-level iterations).  Implementation note: the library already
  has exact `rsqrtPrecRound`/`sqrtPrecRound` (§3.5); (4.9) is the candidate for a Newton-based
  high-precision variant later, with the correction `x(1 − x²y)/2` at half precision as for
  reciprocals.

* **§4.2.4 Newton's method for formal power series (2026-10-16).**  States (complementary view,
  not needed for function evaluation; applications to Bernoulli numbers, Ex. 4.41–4.42): Newton
  applies to series with `ord A = 0`; (4.5) with `y = 1 − z`, `x_0 = 1` converges quadratically to
  `∑ zⁿ`, where quadratic means `ord e_j ~ 2^j`; `u_0 = z`, `u_j = z^(2^j)`,
  `x_j = (1 − u_j)/(1 − z)`; formal derivative `∑ j a_j z^(j−1)` and integral `∑ a_j/(j+1) z^(j+1)`
  have no integer analogue (Ex. 4.1).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/FormalPowerSeries.lean` (all proven): `ringReciprocalStep`/
  `Seq`/`ringRecipError` with (4.6), (4.7) over any `CommRing` (the ℝ version of §4.2.2 is the
  instance, `reciprocalStep_eq_ringReciprocalStep`); `ringReciprocalSeq_one_sub` (`x_j = ∑_{n<2^j} zⁿ`,
  by induction `x_{j+1} = x_j (1 + z^(2^j))` + `Finset.sum_range_add`); in `PowerSeries R`:
  `powerSeriesReciprocalSeq_sub_inv` (cancel the unit `1 − X`, inverse `mk 1` from
  `mk_one_mul_one_sub_eq_one`), `order_powerSeriesReciprocalSeq_sub_inv` (`= 2^j` exactly, via
  `order_eq_nat` + `coeff_X_pow_mul'`, needs `Nontrivial R`); `coeff_derivative'` (Mathlib's
  `PowerSeries.derivative`, a `Derivation`, matches the text); own `integral` (Mathlib has none)
  with `derivative_integral`, `integral_derivative` for `[Field K] [CharZero K]`.  Not formalized:
  the Bernoulli-number application (exercises not supplied), Exercise 4.1.  Lean notes: `order_mul`
  needs `NoZeroDivisors` — use `order_eq_nat` directly; `mk_one_mul_one_sub_eq_one` takes the ring
  explicitly; `derivative` has the ring implicit (`derivative A`, notation `d⁄dX` is scoped).

* **§4.2.5 Newton's method for functional inverses (2026-10-16).**  States: for `g` with inverse
  `h`, Newton on `f = y − g` gives `x_{j+1} = x_j + (y − g(x_j))/g'(x_j)`, evaluating only `g`,
  `g'`: `h` costs the same order as `g` when `g'` and division cost no more than `g`.  Example
  `g = ln`: (4.11) `x_{j+1} = x_j + x_j(y − ln x_j)` and Algorithm 4.1 LiftExp (`t = ln x_j` to
  `n` bits, `u = y − t`, `v = x_j u` to `n/2` bits, `x_{j+1} = x_j + v`).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/FunctionalInverse.lean` (all proven): `inverseStep`/`Seq`,
  `inverseStep_eq_newtonStep` (`a/(−b) = −(a/b)` makes this unconditional), `inverseStep_root`,
  `tendsto_inverseSeq` (generic Newton theorem with `f'' = −g''`); `expStep`/`expSeq`,
  `inverseStep_log`; `abs_log_one_add_sub_le` (`|ln(1+ε) − (ε − ε²/2)| ≤ 2|ε|³`, from Mathlib's
  `Real.abs_log_sub_add_sum_range_le` at `n = 2`, `x = −ε`); `expStep_rel`
  (`ε' = (1+ε)(1 − ln(1+ε)) − 1`), `abs_expStep_relError_le` (`≤ (9/4)ε²`); LiftExp:
  `liftExp_rel` (exact: `t = ln x_j + δ`, correction product with relative error `θ`, result
  `e^y(1 + ε − (1+ε)(1+θ)(ln(1+ε) + δ))`) and `abs_liftExp_relError_le` (`|ε|, |θ| ≤ η ≤ 1/2`,
  `|δ| ≤ η²` ⇒ `≤ 9η²`), which is the algorithm's precision claim up to the constant 9 (≈3 bits;
  MCA ignores constants).  Not formalized: the complexity statement ("same order as `g`" — no cost
  model), the `tan`/`arctan` example (same theorem, no specific content).  Design note: an
  `exp` built on a fast `ln` needs the log at full precision and the correction at half
  precision, exactly as the reciprocal; Newton-based `exp` is only worthwhile once `ln` is
  faster than the direct series (§4.4 ff.).  Lean notes: pass `(f := fun x => y - g x)`
  explicitly when the root hypothesis `f ζ = 0` is a beta-redex (`y − g ζ = 0` unifies the wrong
  way); `simp only [seq_eq]` does not rewrite an unapplied sequence in `Tendsto` — use `.congr`.

* **§4.2.6 Higher-order Newton-like methods (2026-10-16).**  States: a second-order Taylor
  approximation (4.12) gives the cubic iteration `x − f/f' − f²f''/(2f'³)`; for the reciprocal
  (4.13) `x + xε + xε²` (`ε = 1 − xy`), for `exp` by inversion (4.14) `x + xε + xε²/2`
  (`ε = y − ln x`); systematically `1/y = x ∑ εᵐ` gives the order-`k` iteration (4.15)
  `x ∑_{m<k} εᵐ`, and `e^y/x = exp ε` gives (4.16) `x ∑_{m<k} εᵐ/m!`; `k = 2` Newton, `k = 3`
  the cubic ones; generalizations in Ex. 4.3, 4.6.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/HigherOrder.lean` (all proven): `cubicStep` + the two
  instance identities (`field_simp; ring`); (4.15) `recipOrderStep`/`Seq` over any `CommRing`,
  `ringRecipError_recipOrderStep` (`ε' = ε^k`, via `mul_neg_geom_sum`) and `ε_j = ε_0^(k^j)`,
  `inv_eq_mul_tsum_geometric`; (4.16) `expOrderStep`/`_two`/`_three`, `exp_eq_mul_exp_sub_log`,
  `exp_eq_mul_tsum` (`Real.exp_eq_exp_ℝ` + `NormedSpace.exp_eq_tsum_div`), and the order-`k`
  absolute bound `abs_expOrderStep_sub_exp_le` from Mathlib's `Real.exp_bound`.  Not formalized:
  the generic `O(e³)` claim for `cubicStep` (the (4.12) derivation neglects terms; the two
  instances have exact error formulas instead), Exercises 4.3/4.6.  Design note: for the
  reciprocal, order `k` costs `k − 1` extra multiplications per step for `log₂ k` bits-doublings'
  worth of progress — the usual conclusion is that `k = 2` or `3` is best; decide when
  implementing, with the §3.4 exact division as the oracle.

* **§4.3 Argument reduction, introduction (2026-10-16).**  States: evaluate `f x` as reduce →
  evaluate (`f` or another `g`, e.g. `sin(x + π/2) = cos x`) → reconstruct by a functional
  identity; addition formulae (4.17) for `exp`, `log`, `sin`, `tan`; doubling (4.18)
  `exp 2x = (exp x)²`, tripling `sin 3x = 3 sin x − 4 sin³ x` (one function; the doubling needs
  `cos` too — fixed in §4.3.4, §4.9.1); additive (`x − kc`, periodic, `c = 2π`) vs
  multiplicative (`x/c^k`, `c = 2` for `exp`) reduction, both possible for `sin`; "increase"
  for `Γ` via `xΓ(x) = Γ(x+1)` (§4.5); none known for `erf`.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ArgumentReduction.lean` (all proven): structure
  `ArgumentReduction f` (reduce, `g`, reconstruct, spec), (4.17) incl. `tan_add'` proven directly
  from `sin_add`/`cos_add` under `cos x ≠ 0`, `cos y ≠ 0`, `1 − tan x tan y ≠ 0` (Mathlib's
  `Real.tan_add` has the `(2k+1)π/2` form), (4.18), tripling, `exp_eq_pow_two_pow`,
  `sin/cos_sub_int_mul_two_pi`, four scheme instances, `Gamma_add_nat`.  Not formalized: the
  `erf` remark; cost of reconstruction (no model).  Design note for the implementation phase:
  multiplicative reduction of `exp` by `2^k` costs `k` squarings and loses ≈`k` bits of relative
  accuracy (relative error doubles per squaring: `(1+ε)² ≈ 1 + 2ε`), so the working precision
  must grow by `k` bits — to be proven when the algorithm is specified (§4.3.1).

* **§4.3.1 Repeated doubling + §4.3.2 Loss of precision (2026-10-16).**  §4.3.1 states:
  `exp x = exp(x/2^k)^(2^k)`; for `|x| = Θ(1)` the reduced argument is `O(2^(−k))` so the series
  converges faster; cost `k` squarings; with naive series evaluation the optimal `k ~ √n` gives
  `O(√n M(n))` (beaten in §4.4.3); optimal `k` depends on `|x|` (Ex. 4.5).  §4.3.2 states:
  alternating series cancel — `exp(−10)` terms grow until `k > |x|`; 51 terms at 10 digits give
  ~3 digits; use `exp x = 1/exp(−x)`; or a sign-free series for a related function (erf, (4.22)
  vs (4.23); Ex. 4.19–4.20).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/RepeatedDoubling.lean` (all proven):
  `abs_exp_sub_sum_div_two_pow_le` (series error at `x/2^k`, from `Real.exp_bound`); the squaring
  error model `squareSeq t θ` with `squareSeq_eq` and `abs_squareSeq_sub_exp_le` — generic
  perturbation lemmas `|(1+a)^e − 1| ≤ (1+|a|)^e − 1`, the product version, `∏(1+|a_i|)^(e_i) ≤
  exp(∑ e_i|a_i|)`, `exp S − 1 ≤ 2S` (`S ≤ 1`, from `Real.exp_bound'` at `n = 1`) — REUSABLE for any
  error analysis of products of perturbed factors; conclusion: starting relative error `ε` and
  per-squaring relative errors `θ_i` give relative error `≤ 2(2^k|ε| + ∑ 2^(k−1−i)|θ_i|)`, i.e.
  the working precision must carry `k + 1` extra bits (confirms the design note of §4.3);
  `expTerm` with `expTerm_succ` (ratio `x/(m+1)`), monotonicity switch at `m + 1 = |x|`,
  `expTerm_neg_eq` (alternation), `abs_sum_perturbed_le` (generic), `sum_abs_expTerm_le`
  (`≤ exp|x|`, from `Real.sum_le_exp_of_nonneg`), `abs_sum_perturbed_le_of_nonneg` (relative `η`
  for `x ≥ 0`), `relative_loss_of_neg` (`exp|x| = exp(2|x|) exp x` for `x ≤ 0`: the cancellation
  factor), `exp_twenty_gt` (`10^8 < exp 20`, via `exp_one_gt_d9` and `2.7^20`), `exp_eq_inv_exp_neg`.
  Not formalized: the `O(√n M(n))` / optimal-`k` cost statements, Ex. 4.5/4.19/4.20, the erf
  series (await §4.4).  Lean notes: `Finset.prod_le_prod` for ℝ is now `prod_le_prod₀`-style —
  `gcongr with i _` sidesteps the name; `abs_of_pos (by positivity)` needs the target typed
  when several `|·|` are present; `set` definitions get unfolded inside `simp`/`congr` goals,
  so state `h1 : ∀ i ∈ range k, …` and `prod_congr rfl h1` explicitly.

* **§4.3.3 Guard digits (2026-10-16).**  States: guard digits = working precision beyond the
  target; too few → inaccurate, too many → expensive.  Example `exp`, `t = x/2^k = O(2^(−k))`: `t`
  to `n` bits gives `1 + t` to `n + k` bits, but forward summation at precision `n` keeps `n`;
  the `k` squarings lose ≈1 bit each → `n − k` bits; backward summation at precision `n + k`
  through the squarings → `n` bits.  Alternative: `expm1 x = exp x − 1` with a doubling formula
  avoiding loss of significance for small `|x|` (Ex. 4.7–4.9).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/GuardDigits.lean` (all proven): `abs_one_add_mul_sub_le`
  (`|tε| ≤ 2^(−(n+k))`), `relError_one_add_le` (relative `≤ 2^(1−(n+k))`, `k ≥ 1`),
  `abs_mul_one_add_sub_one_le` (compounding with the rounding at `n`); from §4.3.1's
  `abs_squareSeq_sub_exp_le`: `abs_squareSeq_sub_exp_le_of_uniform` (`|ε| ≤ 3η`, `|θ_i| ≤ η`,
  `2^(k+2)η ≤ 1` ⇒ relative `≤ 2^(k+3)η`; uses `∑_{i<k} 2^(k−1−i) = 2^k − 1` via
  `sum_range_reflect` + `geom_sum_eq`), `forwardSummation_bits` (`η = 2^(−n)` ⇒ `2^(−(n−k−3))`),
  `backwardSummation_bits` (`η = 2^(−(n+k))` ⇒ `2^(−(n−3))`) — the text's `n − k` vs `n` up to the
  constant 8; `expm1`, `expm1_two_mul`, `expm1_add_two_pos`, `expm1_two_mul_perturbed` (exact
  relative error `ε(2(e+1) + eε)/(e+2)`), `abs_expm1_two_mul_relError_le` (`≤ 2|ε| + ε²`, `x ≥ 0`),
  `expm1_of_exp_perturbed` (`ρ exp x` absolute), `expm1_le_mul_exp` (`exp x − 1 ≤ x exp x`),
  `relError_expm1_of_exp_ge` (`≥ |ρ|/x` for `x > 0`: unbounded as `x → 0`).  Not formalized: a
  rounding model of forward/backward summation itself (the bit counts are captured through the
  start error `ε` of the squaring model; a real summation model belongs with §4.4's series
  evaluation), Ex. 4.7–4.9.  Design note: our `AzBigExpFloat` ops are exactly rounded, so "working
  precision" = the `p` passed to each op; the Newton/series `exp` will take `p + k + guard` as
  working precision with `k` the reduction count, justified by `backwardSummation_bits`.

* **§4.3.4 Doubling versus tripling (2026-10-16).**  States: `sinh 2x = 2 sinh x cosh x` needs
  `cosh`; `cosh² − sinh² = 1` gives `2 sinh x √(1 + sinh²x)` (a square root); tripling (4.19)
  `sinh 3x = sinh x(3 + 4 sinh²x)`; but reducing through `exp` with (4.18) is usually cheaper
  (tripling = 1 mul + 1 square vs two squarings for a factor 4 > 3); drawback: cancellation in
  `e^x − e^(−x)` for small `|x|`, cured by (4.20) `sinh x = (expm1 x − expm1(−x))/2` (Ex. 4.10);
  more in §4.12 (FFT range).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/DoublingTripling.lean` (all proven): the three formulae
  (`cosh_eq_sqrt`, `sinh_two_mul_sqrt`, `sinh_three_mul'` from Mathlib's `sinh_three_mul`),
  `three_pow_lt_four_pow`, `sinh_of_exp_perturbed` (`±ρ` on the two exponentials → error
  `ρ cosh x`), `sinh_le_mul_exp` (`sinh x ≤ x eˣ`, all `x`), `relError_sinh_of_exp_ge`
  (`≥ |ρ|/(2x)`), `sinh_eq_expm1`, `relError_sinh_expm1_le` (`x ≥ 0`: relative `≤ η`).  Not
  formalized: the operation-count comparison beyond `3^k < 4^k` (no cost model), Ex. 4.10, §4.12.
  Design note: `sinh`/`cosh` will be built from `exp` (or `expm1` for `|x| < 1`), not from their
  own doubling/tripling formulae.

* **§4.4 Power series, introduction (2026-10-16).**  States: series for exp, ln(1+x), arctan,
  sinh; notation `x`, `n`, `d`; Taylor at `c`; (4.21) `exp x = ∑_{j<d} x^j/j! + R_d`,
  `|R_d| ≤ |x|^d e^|x|/d! ≤ e/d!` for `|x| ≤ 1`; Stirling ⇒ `d ~ n/lg n`, Horner `O(nM(n)/log n)`;
  forward recurrence `t_j = x t_{j−1}/j`, stop when `|t_d| < 2^(−n)/e` (no `d` in advance;
  backward/Horner needs it, Ex. 4.4); rounding model `◦(x op y) = (x op y)(1+δ)`, `|δ| ≤ ε`:
  `|t̂_j − t_j|/|t_j| ≤ 2jε + O(ε²)`, `|Ŝ_d − S_d| ≤ (d+2)eε + O(ε²) = O(nε)` ⇒ `ε = O(2^(−n)/n)`,
  `lg n` guard digits; backward slightly better; vary the working precision with the term size;
  large `x > 0`: `Ω(|x|)` terms; large `x < 0`: max term `≈ e^|x|/√(2π|x|)` vs result `e^(−|x|)`,
  `2|x|/log 2` guard digits (Lehmer's "catastrophic cancellation"), avoid via `1/exp(−x)`; erf
  series (4.22) (alternating, no exp) vs (4.23) (positive terms, needs `e^(−x²)`), both `Ω(x²)`
  terms for large `|x|` → asymptotic `erfc` (§4.5), continued fraction (4.40) in between.
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/PowerSeriesEval.lean` (all proven):
  `hasSum_exp_series` (via `Real.exp_eq_exp_ℝ` + `NormedSpace.expSeries_div_hasSum_exp`),
  `hasSum_log_one_add_series` (from `Real.hasSum_pow_div_log_of_abs_lt_one` at `−x`);
  `abs_exp_sub_sum_le` for ALL `x` (tail = `∑' x^(n+d)/(n+d)!` via
  `Summable.sum_add_tsum_nat_add'` with `f` given explicitly; `d!n! ≤ (n+d)!` from
  `Nat.factorial_mul_factorial_dvd_factorial_add`; `norm_tsum_le_tsum_norm`, `Summable.tsum_le_tsum`,
  `tsum_mul_left`), `abs_exp_sub_sum_le_of_abs_le_one`, `exp_series_terms_suffice`,
  `exp_series_stop`; `expPartial`/`expPartial_succ`; rounding: `roundedExpTerm` (one combined
  relative error `θ_j` per term step, `|θ_j| ≤ 3ε` for mul+div), `roundedExpTerm_eq`,
  `abs_roundedExpTerm_sub_le` (`≤ 6jε|t_j|` for `3jε ≤ 1`, via the §4.3.1 product lemmas),
  `roundedSum` and the GENERIC `roundedSum_sub_le` (error recurrence
  `A_{j+1} = A_j + (t̂ − t) + σ(S_j + A_j + t̂)`; REUSABLE for any forward summation),
  `exp_roundedSum_error` (`≤ 46dε`, constants: `exp 1 ≤ 3`, `(1+ε)^d ≤ 2` from `exp_sub_one_le_two_mul`),
  `exp_guard_digits`, `guard_digits_of_neg`.  Not formalized: Stirling and `d ~ n/lg n`, Horner
  cost, the max-term estimate, arctan/sinh series (not in Mathlib), erf (no `Real.erf` in
  Mathlib; (4.22)/(4.23) deferred to §4.5), variable working precision (an algorithm, later).
  Lean notes: identifiers cannot contain combining accents (`t̂` fails to parse — use `tc`);
  `Summable.sum_add_tsum_nat_add'` needs `(f := …)` explicitly or `isDefEq` times out;
  `Real.logb` needs `Mathlib.Analysis.SpecialFunctions.Log.Base`.  Design note: our series
  `exp` will stop by the `exp_series_stop` test on the current term, work at `p + lg d + c`
  bits, and the whole error budget is `exp_guard_digits` + the §4.3 squaring loss.

* **§4.4 Assumption on the coefficients; radius of convergence (2026-10-16).**  States: assume
  `a_{j+δ}/a_j = R(j)` rational (`δ` fixed, usually 1 or 2), so the `a_j` are generated
  sequentially (exp: `1/(j+1)`); covers hypergeometric functions (holonomic: §4.9.2); `tan`
  fails it (tangent/Bernoulli numbers, §4.7.2) → Newton on `arctan` or `sin/cos`.  Entire
  functions (exp, sin): `deg den > deg num`, series converges everywhere; otherwise a boundary
  singularity: `ln(1+x)` and `arctan` have radius 1 (`arctan`: poles at `±i` despite being bounded
  on ℝ).  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/CoefficientRatio.lean` (all proven):
  `structure RationalRatio a δ` (num/den polynomials, `den` nonvanishing on ℕ, the ratio law),
  `R`, `eq_mul_prod`/`eq_mul_prod_one`, `tendsto_zero_of_degree_lt`,
  `tendsto_leadingCoeff_div_of_degree_eq` (Mathlib's `Polynomial.div_tendsto_atTop_*` composed
  with `tendsto_natCast_atTop_atTop`), `tendsto_ratio_of_degree_eq`; instances `expRatio`,
  `logRatio`, `arctanRatio` (zero even coefficients handled by the `if`), `arctanCompressedRatio`
  (`y = x²`); ratio test wrappers around Mathlib's `summable_of_ratio_test_tendsto_lt_one` /
  `not_summable_of_ratio_test_tendsto_gt_one` with `|L|` (so signed limits like `−1` work);
  radius 1 results for log and arctan, harmonic divergence at `x = −1`
  (`Real.not_summable_one_div_natCast` + `summable_nat_add_iff`).  Not formalized: `tan` has no
  rational ratio (would need the tangent numbers), hypergeometric/holonomic generalities
  (§4.9.2), the complex singularities themselves.  Lean notes: `show` cannot see through a
  `noncomputable def` structure literal — use `have hn : S.num = … := rfl` then `rw`; ascribe
  `(X + C 2 : ℝ[X])` and `(-1 : ℝ)` in leading-coefficient equations or the division elaborates
  in the wrong type; `if_pos/if_neg` are deprecated for `ite_eq_left/right`.

* **§4.4.1 Direct evaluation + §4.4.2 Series with argument reduction (2026-10-16).**  States:
  with `|x| ≤ 1/2` and radius ≥ 1, `n + O(1)` terms → `O(nM(n))` (`O(nM(n)/log n)` entire);
  reducing to `|x| < 2^(−k)` leaves `O(n/k)` terms, total `O((k + n/k)M(n))`, `k ~ √n` →
  `O(√n M(n))`; reductions `exp x = exp(x/2)²`, `log1p x = 2 log1p(x/(1+√(1+x)))`,
  `arctan x = 2 arctan(x/(1+√(1+x²)))` (square roots at `O(M(n))`, §3.5; Ex. 4.8–4.9);
  symmetries: `ln((1+y)/(1−y)) = 2∑ y^(2j+1)/(2j+1)`, `y = x/(2+x)`, halves the terms and
  `y < x/2`, usable once (Ex. 4.11).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/SeriesReduction.lean` (all proven): `abs_tail_le_of_abs_le`
  (geometric tail, `Summable.of_nonneg_of_le` + `tsum_geometric_of_lt_one`),
  `terms_suffice_direct`, `terms_suffice_reduced` (`A = 0` split off), `exp_terms_suffice_reduced`,
  `two_sqrt_le_add_div` (AM–GM), `exp_eq_sq_exp_half`, `log_one_add_eq_two_mul_log_one_add`
  (`1 + x/(1+s) = s` with `s = √(1+x)`, then `Real.log_sqrt`), `div_one_add_sqrt_lt_half`,
  `arctan_eq_two_mul_arctan` (half-angle via `sin_two_mul`/`cos_two_mul` at `θ/2`, `sin_arctan`,
  `cos_arctan`, `arctan_tan`), `abs_div_one_add_sqrt_sq_le_half`, `expHalf`, `arctanHalf`
  (`log1p` needs `x > −1` so no total instance), symmetric series via
  `Real.hasSum_log_sub_log_of_abs_lt_one` + `Real.log_div`.  Not formalized: cost statements
  (no model), Ex. 4.8/4.9/4.11.  Design note: the planned `exp` = reduce by `2^k` (`k ≈ √p`),
  series with `exp_series_stop`, `k` squarings at `p + k + lg d + c` bits; `log1p` and `arctan`
  by the same scheme with `sqrtPrecRound` in the reduction; `ln(1+x)` via the symmetric series
  as the first step.

* **§4.4.3 Rectangular series splitting — classical splitting (2026-10-16).**  States: evaluate
  `P(x) = ∑_{j<d} a_j x^j` at an `n`-bit `x`; coefficients/ratios are `O(log n)`-bit rationals, so
  scalar products are cheap and non-scalar (two `n`-bit numbers) cost `M(n)`; `O(√n)` non-scalar +
  `O(n)` scalar products + `O(n)` additions, `O(√n)` storage; classical splitting `d = jk`,
  `y = x^k`, `P = ∑_ℓ y^ℓ P_ℓ(x)`, powers `x², …, x^k` (even ones by squaring), inner `P_ℓ` by
  scalar products (NOT Horner), outer Horner in `y`; example `d = 12 = 3·4`: 5 vs `d − 2 = 10`.
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/RectangularSplitting.lean` (all proven):
  `polyEval_split` (induction on `j` with `sum_range_add`), `hornerEval` + `hornerEval_eq`
  (induction generalizing the coefficient function), `polyEval_eq_horner`, `pow_two_mul_eq_sq`,
  `classicalNonscalar` and its three facts (`≤ d − 2` for `j, k ≥ 2`; `3·4 ↦ 5` by `decide`;
  `≥ 2√d − 2` via `two_sqrt_le_add_div`).  Not formalized: a scalar/non-scalar cost model for
  the evaluation itself (the count is a definition, not derived from an evaluation trace), the
  storage bound, hypergeometric generalization.  Design note: the series `exp` should use
  rectangular splitting with `k ≈ √d` precomputed powers and the inner sums as
  `AzNat`-coefficient × `AzBigExpFloat` scalar products (cheap: the coefficient is a small rational —
  for `exp`, accumulate `∑ x^m · (k! / (kℓ+m)!)`-style with a common denominator to keep the
  scalar products integer); modified splitting (next chunk) may change this.

* **§4.4.3 Rectangular series splitting — modular splitting (2026-10-16).**  States: transpose
  the array (generalized odd–even scheme, §1.3.5): `y = x^j`, `P(x) = ∑_{ℓ<j} x^ℓ P_ℓ(y)`,
  `P_ℓ(y) = ∑_{m<k} a_{jm+ℓ} y^m`; compute `y, y², …, y^(k−1)`, accumulate row sums `S_ℓ` by scalar
  products, finish with `∑ x^ℓ S_ℓ` (Horner); complexity almost the same (Ex. 4.12); example
  `12 = 3·4`: 6 non-scalar (4 for `y` and powers, 2 for the combination).  Formalized in the same
  file `RectangularSplitting.lean` (all proven): `modularPoly`, `polyEval_modular_split`
  (induction on `k`, `Nat.mul_succ` + `sum_range_add`), `polyEval_eq_horner_modular`,
  `modularNonscalar` (`(j−1) + (k−2) + (j−1)`), `modularNonscalar_example` (6),
  `modularNonscalar_eq` (= classical + `(j − 2)`, so swapping roles makes them within a constant
  — the "almost the same").  Not formalized: Ex. 4.12, the transposition as an explicit matrix
  identity between `innerPoly` and `modularPoly`.  Design note: modular splitting is the natural
  fit for our forward term recurrence (rows are strided subsequences of the same coefficient
  stream), so prefer it when the `exp` series is implemented; the final Horner in `x` costs
  `j − 1` non-scalar products either way.

* **§4.4.3 Complexity of rectangular series splitting (2026-10-16).**  States: `O(j + k)`
  non-scalar (`M(n)` each) + `O(jk)` scalar (`c(d)n` each, `c(d) = O(1)`, Ex. 4.13); `j ~ k ~ √d`
  → (4.24) `O(√d M(n) + dn c(d))`; with argument reduction `T(n) = O((n/d)M(n) + √d M(n) + dn)`
  (Ex. 4.14); case 1 `M(n) ≫ n^(4/3)` (schoolbook, Karatsuba `lg 3 > 4/3`, Toom 3–6, not Toom 7
  as `log_7 13 < 4/3`): `d ~ n^(2/3)`, `T = O(n^(1/3) M(n)) ≫ n^(5/3)`; case 2 `M(n) ≪ n^(4/3)`:
  balance first and last terms, `Θ(n √M(n)) ≫ n^(3/2)`; AGM's `O(n^(1+ε))` out of reach (§4.8).
  (The first transcription read `d = M(n)`; the source says `d = √M(n)`, as formalized.)  Formalized
  in `Azurite/Texts/BrentZimmermann/Chapter4/SplittingComplexity.lean` (all proven; costs as reals, no
  operation-count model): `splitCost`, `splitCost_ge` (`n^(1/3) M` for all `d ≥ 1`, by cases on
  `d ≤ n^(2/3)`), `splitCost_le_case1` (`3 n^(1/3) M`), `splitCost_le_case2` (`3 n √M`, via
  `M^(1/4) ≤ n^(1/3)` and `√M ≤ n^(2/3)`), `rpow_three_halves_le_mul_sqrt`,
  `four_thirds_lt_logb_iff`, `karatsuba_exponent` (27 > 16), `toom3` (125 > 81), `toom4`
  (343 > 256), `toom5` (729 > 625), `toom6` (1331 > 1296), `toom7_exponent` (2197 < 2401).  Not
  formalized: the `O(·)` statements as asymptotics (constants given instead), Ex. 4.13/4.14, `c(d)`.
  Design note: Azurite's ladder is schoolbook/Karatsuba/Toom-3/Toom-4/FFT; below the FFT
  cutoff we are in case 1 (`d ~ p^(2/3)` terms after reduction by `2^k`, `k ~ p^(1/3)`); in the
  FFT range (`M(n) ~ n log n log log n ≪ n^(4/3)`) case 2 applies — the series `exp` should pick
  `(k, d)` from the measured `M(p)` rather than a fixed `√p` rule.  Lean notes: `Real.rpow`
  bookkeeping via `rpow_add`/`rpow_mul` + `norm_num` on the exponents; `Real.log_lt_log_iff`
  rewrites the wrong side inside an `↔` — split with `constructor` and use
  `Real.log_lt_log` / `.mp` directly.

* **§4.5 Asymptotic expansions, introduction (2026-10-16).**  States: `E₁(x) = ∫_x^∞ e^(−u)/u`
  (4.25) (also `Ei`, `li`, principal values); power series (4.26) `E₁ + γ + ln x = ∑ (−1)^(j−1) x^j/(j!j)`
  bad for large `x`; instead (4.27) `e^x E₁(x) = ∑_{j=1}^k (j−1)!(−1)^(j−1)/x^j + R_k(x)`,
  (4.28) `R_k = k!(−1)^k e^x ∫_x^∞ e^(−u)/u^(k+1)`, `|R_k| < k!/x^(k+1)`; `R_k → 0` in `x`, not in
  `k` (divergent, asymptotic (4.29)); error often ≤ first omitted term; alternating ⇒ value between
  consecutive partial sums (true here for `x > 0`); `k = ⌊x⌋`: relative error `O(√x e^(−x))` via
  (4.30) `|R_k(k)| ≤ k!/k^(k+1) = O(k^(−1/2) e^(−k))`; precision `n` once `x > n ln 2 + O(ln n)`;
  two-sided Stirling with `e^(1/(12k))`; small `x`: Ex. 4.19 cancellation-free series.
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/AsymptoticExpansion.lean` (all proven, Lebesgue
  integrals on `Ioi x`): `expTail`, `expIntegral`, `integrableOn_expTail` (domination by
  `e^(−u) x^(−(k+1))`, `Integrable.mono'`), `expTail_nonneg/pos` (`setIntegral_pos_iff_support_of_nonneg_ae`,
  `volume (Ioi x) = ⊤`), `expTail_le`, `expTail_succ` (Mathlib's
  `integral_Ioi_mul_deriv_eq_deriv_mul` with `u = t^(−(k+1))`, `v = −e^(−t)`; boundary terms by
  continuity at `x` and a squeeze at `∞`), `asymptoticTerm` (indexed from 0: text's `j+1`),
  `asymptoticRemainder`, `asymptoticRemainder_succ`, `exp_mul_expIntegral_eq` (4.27),
  `abs_asymptoticRemainder_le` (≤, the text's < not needed), `abs_asymptoticRemainder_le_abs_term`,
  `tendsto_asymptoticRemainder_atTop`, `not_summable_asymptoticTerm`
  (`not_summable_of_ratio_norm_eventually_ge` with ratio `(j+1)/x ≥ 2`), `sign_asymptoticRemainder`,
  `between_partialSums` (product of the two remainders `< 0`), `factorial_le_stirling_upper`
  (`Stirling.stirlingSeq'_antitone` + `stirlingSeq_one`), `abs_asymptoticRemainder_self_le` (4.30
  with constant `e`).  Not formalized: (4.26) (needs `Real.eulerMascheroniConstant` + the integral
  representation), `Ei`/`li`/complex domain, the `e^(1/(12k))` Stirling refinement (Mathlib has
  only the lower bound `le_factorial_stirling`), the `x > n ln 2 + O(ln n)` threshold, Ex. 4.16/4.19.
  Design note: an `E₁`/`erfc` implementation would switch between the series and the asymptotic
  expansion at `x ≈ p ln 2`; `between_partialSums` gives a rigorous two-sided bracket for a Ziv-style
  correct rounding of the asymptotic branch.  Lean notes: `IntegrableOn.congr_fun` must be called
  with the explicit name when the integrable term was built by `Integrable.const_mul` (field
  notation resolves to `And`); `HasDerivAt` of `−exp(−t)` via a typed `have` + `congr_deriv`;
  `abs_of_pos (by positivity)` grabs the first `|·|` — name the argument.

* **§4.5 Euler–Maclaurin examples: γ and ζ (2026-10-16).**  States: asymptotic expansions for
  erfc, Γ, Bessel; Euler–Maclaurin `∑ f(k) − ∫ f ~ (f(a)+f(b))/2 + ∑ B_{2k}/(2k)! (f^(2k−1)(b) −
  f^(2k−1)(a))`; γ (4.31) converges slowly → split at `p`, EM on `1/x` → (4.32)
  `γ ~ H_p − ln p + ∑ B_{2k}/(2k) p^(−2k)` (faster Bessel-based method in §4.12); ζ (4.33), EM
  (4.34)–(4.36) with terms `T_{k,p}(s) = B_{2k}/(2k)! p^(1−s−2k) ∏(s+j)`, `|E_{m,p}| <
  |T_{m+1,p}(s)(s+2m+1)/(σ+2m+1)|`; for polynomial time both `m, p → ∞` so Bernoulli numbers must
  be computed on demand (§4.7); prefer expansions with known coefficients (`ln Γ` (4.38) vs
  Stirling for Γ, Ex. 4.42).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/AsymptoticExamples.lean` (all proven):
  `tendsto_harmonic_sub_log'` (Mathlib), `harmonic_sub_log_sub_gamma_bounds` (from Mathlib's
  `eulerMascheroniSeq n < γ < eulerMascheroniSeq' n` and `log(1 + 1/N) ≤ 1/N`); `zetaReal`,
  `zetaReal_eq_riemannZeta` (`zeta_eq_tsum_one_div_nat_cpow` + `Complex.ofReal_tsum`/`ofReal_cpow`),
  `zetaTail`, `summable_zetaTail`, `zetaReal_eq_sum_add_tail`, `antitoneOn_rpow_neg`,
  `integral_Ioi_rpow_neg`, `zetaTail_bounds` (finite `AntitoneOn.integral_le_sum`/`sum_le_integral`
  on `[p, p+a]`, then `a → ∞` with `intervalIntegral_tendsto_integral_Ioi` and
  `HasSum.tendsto_sum_nat`, `le_of_tendsto_of_tendsto`), `abs_zetaReal_sub_euler_maclaurin_zero_le`
  ((4.34) with `m = 0`, error `≤ p^(−s)/2`), `zeta_tail_le_of_pow`, `zetaEMTerm`, `zetaEMTerm_one`.
  Not formalized: Euler–Maclaurin itself (no Mathlib version), hence (4.32) and (4.34)–(4.36) for
  `m ≥ 1`; analytic continuation; the lower bound showing (4.31)'s error is really `Θ(1/N)`.
  Design note: computing `γ` or `ζ(s)` to `p` bits via EM needs Bernoulli numbers `B_2..B_{2m}` with
  `m ~ p/log p` — Azurite has `AzRat`; a `bernoulli` routine (§4.7.2, tangent numbers) is the
  prerequisite; the `m = 0` bracket is already a correct-rounding-capable two-sided bound for
  `ζ(s)` at exponential cost.  Lean notes: `Real.rpow_le_rpow_of_nonpos` is the antitone lemma;
  `Summable.sum_add_tsum_nat_add'` with `k := 1` plus `sum_range_one` peels the first tail term;
  `congr 3; omega` closes `((↑(j + (p+1)))^s)⁻¹ = ((↑(j+1+p))^s)⁻¹`.

* **§4.5 The error function (2026-10-16).**  States: (4.22)/(4.23) need `Ω(x²)` terms (erf 1000
  to 6 digits: 2718279 terms); erfc (4.37) `e^(−x²)/(x√π) ∑ (−1)^j (2j)!/j! (2x)^(−2j)`, error ≤ next
  term and of its sign; `erfc 1000 ≈ 1.86·10^(−434298)`; the sum diverges, `j`-th term
  `~ √2 (j/(ex²))^j`, terms decrease while `j < x² + 1/2`, smallest `~ e^(−x²)`, so `x > √(n ln 2)`
  (833 for `n = 10⁶`; confirmed by the user as `√(n ln 2)`); only
  `m = n − λ` bits of erfc needed (`erfc ≈ 2^(−λ)`); for `j < x²`, (4.22)'s terms grow and (4.37)'s
  shrink ⇒ prefer (4.37) when accurate enough; Algorithm 4.2 Erf (`m = ⌈n − (x² + ln x +
  ln π/2)/ln 2⌉`, `(m + 1/2) ln 2 < x²` ⇒ asymptotic at precision `m`, else (4.22) for `x < 1`,
  (4.23) otherwise); `j₀` root of `j(ln j − 2 ln x − 1) = n ln 2`; examples `x = 800, 589`.
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/ErrorFunction.lean` (all proven):
  `gaussTail`/`erfc`/`erf` (own definitions; Mathlib has no erf), `integrableOn_exp_neg_sq_Ioi`
  (from `integrable_exp_neg_mul_sq`), `gaussTail_succ` (parts with `u = t^(−(2k+1))`,
  `v = −e^(−t²)/2`; the `∞` boundary via `e^(−t²) ≤ e^(−t)` for `t ≥ 1`), `gaussTail_le`,
  `erfcCoeff`/`_succ`/`_zero`, `erfcTerm`, `erfcRem`, `erfcRem_succ`, `erfc_eq_sum_add_rem` (4.37),
  `abs_erfcRem_le_abs_term`, `sign_erfcRem`, `erfc_le_leading`, `leading_mul_le_erfc`,
  `erfcTermMag_succ_lt`, `pow_div_factorial_le_succ`, `erfcCoeff_le_stirling` (upper Stirling for
  `(2j)!`, lower for `j!`), `erfcTermMag_le`, `erfSeriesTerm_le_two_pow` (`x^(2j)/j! ≤ 2^(−n)` from
  `j! ≥ (j/e)^j`), `erf_error_of_erfc`, `asymptotic_gives_bits` (constant `(m + 4) ln 2` instead of
  `(m + 1/2) ln 2`: our term bound has constant `2e²/√π ≈ 8.3 ≤ 16`).  Not formalized: the link
  to `(2/√π)∫_0^x e^(−u²)` and oddness (would use `integral_gaussian`), the series (4.22)/(4.23)
  as series of erf (need the integral representation), the numerical examples, (4.40).
  Design note: `erf`/`erfc` implementation = Algorithm 4.2 with our `exp`; the bracket
  `leading_mul_le_erfc`/`erfc_le_leading` plus `sign_erfcRem` give two-sided bounds for correct
  rounding of the asymptotic branch; the series branch needs the §4.4 machinery with
  `j₀` from `erfSeriesTerm_le_two_pow`.  Lean notes: build `HasDerivAt (fun t => -t^2)` by
  `(hasDerivAt_pow 2 t).neg.congr_deriv` (a `simpa` produces an instance-path mismatch);
  `Even.pow_nonneg (even_two_mul j)` for `0 ≤ x^(2j)`; `Real.pi_gt_three` lives in
  `Mathlib.Analysis.Real.Pi.Bounds`.

* **§4.5 Stirling's asymptotic expansion of ln Γ (2026-10-16).**  States: (4.38) `ln Γ(x) =
  (x − 1/2) ln x − x + ln(2π)/2 + ∑_{k<m} B_{2k}/(2k(2k−1)x^(2k−1)) + R_m`, `|R_m| ≤` first omitted
  term, same sign (complex `|arg x| < π` version more delicate); ratio `t_{k+1}/t_k ≈ −(k/(πx))²`,
  terms grow for `k > πx`, so `ln|R_m(x)| > −2πx ln x + O(x)`; shift by `Γ(x+1) = xΓ(x)` to a large
  `x' = x + δ` (Ex. 4.21).  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/StirlingLogGamma.lean`
  (all proven except the remainder bound, which is stated only as a definition `stirlingRem`):
  `zetaReal_two_mul_eq` (Mathlib's `hasSum_zeta_nat`), `one_le_zetaReal_two_mul`,
  `zetaReal_two_mul_le` (`≤ ζ(2) = π²/6` via `hasSum_zeta_two`), `bernoulli_two_mul_eq_zeta`,
  `sign_bernoulli_two_mul` (alternation), `abs_stirlingTerm_eq`, `stirlingTerm_ratio_bounds`
  (`(2k)(2k−1)/(2(2πx)²) ≤ |t_{k+1}/t_k| ≤ 2(2k)(2k−1)/(2πx)²`), `abs_stirlingTerm_lt_succ`,
  `mul_log_ge_neg_inv_exp` (`y ln y ≥ −1/e`), `div_pow_self_ge` (`(u/c)^u ≥ e^(−c/e)`),
  `abs_stirlingTerm_ge` (`|t_k| ≥ e^(−2πx)/(2π²x)` — the minimal term is `≈ e^(−2πx)`, i.e. about
  `2πx/ln 2` bits attainable; the text's `−2πx ln x + O(x)` is the weaker form),
  `log_Gamma_eq_log_Gamma_add_sub`.  Not formalized: (4.38) with its remainder bound (needs
  Binet's formula / Euler–Maclaurin for ln Γ; Mathlib has neither), the complex version, Ex. 4.21.
  Design note: a `logGamma`/`Gamma` implementation = shift by `δ ≈ p ln 2/(2π)` then (4.38) with
  `m ≈ πx'` terms; Bernoulli numbers `B_2..B_{2m}` via §4.7.2; the sign/next-term facts give the
  bracket for correct rounding once (4.38) is available as a theorem (external proof needed).
  Update 2026-11-13: the remainder bound of (4.38) IS available from DLMF §5.11: exact remainder
  (`Gamma_eq_exp_stirlingJ`, `stirlingJ_eq_sum`), "first omitted term, same sign" for real `x > 0`
  (`dlmf_5_11_ii_real`, `Section11Bounds.lean`; complex: `dlmf_5_11_ii_complex` with
  `sec^{2n}(½ ph z)`), and the explicit `|B̃_{2n}| ≤ |B_{2n}|` sector bounds
  (`Section11StirlingK.lean`). See the §5.21 note in `docs/dlmf_plan.md`.
  Lean notes: `zetaReal (2 * k)` elaborates with `2 * (k : ℝ)` — convert to `((2 * k : ℕ) : ℝ)` with
  `push_cast; ring` before `Real.rpow_natCast`; `generalize hε : (-1)^(k+1) = ε` and `ε^2 = 1`
  make the sign algebra a plain `calc`; `Summable.le_tsum` (not `le_tsum`); `Real.pi_lt_d2` for
  `π < 3.15`.

* **§4.6 Continued fractions, introduction (2026-10-16).**  States: `e^x E₁(x)` as a continued
  fraction, shorthand `b₀ + a₁/b₁+ a₂/b₂+ …` (4.39) `1/x+ 1/1+ 1/x+ 2/1+ 2/x+ 3/1+ …`; (4.40)
  `erfc x = (e^(−x²)/√π) 1/x+ (1/2)/x+ (2/2)/x+ …`; formal definition via `(a_j)_{j≥1}`, `(b_j)_{j≥0}`
  in `Ĉ`, value `lim f_k`, `k`-th approximant (4.41); Euler's (4.39) converges for all `x > 0`, best
  for `E₁` between cancellation and asymptotic regimes, slow for small `x`: use for
  `x ∈ (c₁n, c₂n)`, `c₁ ≈ 0.1`, `c₂ = ln 2` (Ex. 4.24).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ContinuedFraction.lean` (all proven) on Mathlib's
  `GenContFract`: `contFrac` (via `Stream'.Seq.ofStream`; `get?`/`head`/`tail` are `rfl`),
  `approximant := convs'`, `approximant_succ` (shift lemma, `rfl` after `convs'Aux_succ_some`),
  `HasContFracValue`, continuant initial values and recurrences re-exported from Mathlib
  (`zeroth_num_eq_h`, `first_num_eq`, `nums_recurrence`, …), `approximant_eq_convs` (Mathlib's
  `convs_eq_convs'` needs positive partial numerators/denominators), (4.39)/(4.40) coefficient
  sequences (`eulerNum j = max 1 ⌊j/2⌋`; `erfcCFNum 1 = 1`, else `(j−1)/2`), first two
  approximants (`1/x`, `1/(x+1)`; `1/x`, `1/(x + 1/(2x))`), `erfcCF_approximant_two_mem`.  Not
  formalized: convergence of (4.39)/(4.40) to `e^x E₁`/`erfc` (needs Stieltjes/hypergeometric
  continued-fraction theory; none in Mathlib), the `(c₁n, c₂n)` interval, Ex. 4.24, `Ĉ`.  Design
  note: continued-fraction evaluation = either backward recurrence from `f_k` (nested, needs `k`
  in advance) or forward continuants `A_k/B_k` (Mathlib's `nums`/`dens`, stoppable), both
  `O(k)` divisions/multiplications — expected to be the subject of the next chunks; our `AzBigExpFloat`
  has exact `divPrecRound` for the division steps.  Lean notes: `convs_eq_convs'` takes the
  positivity hypothesis in the form `∀ {gp m}, m < n → g.s.get? m = some gp → 0 < gp.a ∧ 0 < gp.b`.
* **§4.6 Evaluating continued fractions; Theorem 4.1 (2026-10-16).**  States: for the finite
  fraction `y = a₁/b₁+ … a_k/b_k` (4.42) the backward recurrence `R_k = 1`, `R_{k−1} = b_k`,
  `R_j = b_{j+1}R_{j+1} + a_{j+2}R_{j+2}` (4.43) gives `y = a₁R₁/R₀` via the invariant
  `R_j/R_{j−1} = 1/b_j+ a_{j+1}/b_{j+1}+ … a_k/b_k`; the forward recurrence `P₀ = 0, P₁ = a₁, Q₀ = 1,
  Q₁ = b₁`, `P_j = b_jP_{j−1} + a_jP_{j−2}`, `Q_j` likewise (4.44) gives `y = P_k/Q_k`; backward
  needs `k` in advance, forward can stop when `D_k = P_k/Q_k − P_{k−1}/Q_{k−1}` (4.45) is small but
  costs twice as much and may be less stable; strategy: forward in single precision to find `k`,
  then backward in multiple precision; compute `D_k` by `D₁ = a₁/b₁`, `D_j = −a_jQ_{j−2}D_{j−1}/Q_j`
  (4.46) to avoid cancellation.  Theorem 4.1: for `a_j, b_j > 0` (`j ≥ 1`), `(f_{2k})` strictly
  increasing, `(f_{2k+1})` strictly decreasing, so `f_{2k} < f < f_{2k+1}` and
  `|f − (f_{m−1}+f_m)/2| < |f_m − f_{m−1}|/2`.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ContinuedFractionEval.lean` (all proven), with `b₀` kept as the
  head so (4.42) is `approximant a b k` at `b 0 = 0`: `tailFrac` (well-founded on `k + 1 − j`;
  `tailFrac_shift`, `approximant_eq_tailFrac`, `tailFrac_nonneg`), `backR` (well-founded on
  `k − j`; `backR_pos`, invariant in product form `backR_pred` and quotient form `backR_div`,
  `approximant_eq_backR`), forward recurrence = Mathlib continuants (`dens_pos`), `diff` (4.45)
  with `det_succ` (`Δ_{j+1} = −a_{j+1}Δ_j`), `diff_eq_det_div`, `diff_one`, `diff_succ` (4.46),
  `sign_diff`, `abs_diff_succ_lt` (uses `Q_{j+2} > a_{j+2}Q_j`), `diff_odd_pos`, `diff_even_neg`,
  `approximant_even_strictMono`, `approximant_odd_strictAnti`, `approximant_even_lt_odd` (through
  `max k m`), and with `HasContFracValue`: `approximant_even_lt`, `lt_approximant_odd`
  (`Monotone.ge_of_tendsto`/`Antitone.le_of_tendsto` on the subsequences), `abs_sub_midpoint_lt`.
  Not formalized: the cost/stability remarks, the single-precision forward pass, the claim that
  the forward recurrence is "twice as expensive".  Design note for the eventual `AzBigExpFloat`
  implementation: evaluate backward with `R` as exact `AzRat` or as `AzBigExpFloat` with a few guard
  bits, choosing `k` from a cheap forward pass at low precision with the (4.46) stopping rule;
  Theorem 4.1 gives a rigorous bracket `(f_{m−1}, f_m)` for `a_j, b_j > 0`, i.e. a certified
  error bound `|f_m − f_{m−1}|/2` from the midpoint, which fits the Ziv-style
  `(value, Ordering)` API.  Lean notes: `induction'` is no longer available — write the
  "strong induction on the measure" proofs as recursive theorems with `termination_by`
  (`tailFrac_shift`, `tailFrac_nonneg`, `backR_pred`, `backR_pos`); `positivity` does not look
  inside conjunctions — `obtain ⟨ha, hb⟩ := hpos j hj` first; index normalization
  `show 2 * k + 1 + 1 = 2 * k + 2 by omega` is needed before `rw [abs_of_pos h]` since `rw` is
  syntactic; `tendsto_atTop_mono (fun k => by show k ≤ _; omega) tendsto_id` for the subsequence
  `2k` (omega does not unfold `id`); `field_simp` now closes the goals of `backR_pred`/`diff_succ`
  outright (a trailing `ring` errors with "No goals").
* **§4.7 Recurrence relations, introduction (2026-10-16).**  States: continued fractions are a
  special case of evaluation by recurrences; Bessel functions `J_ν(x)` (`ν ∈ ℤ`, `x ∈ ℝ` here) via
  the generating function `exp((x/2)(t − 1/t)) = ∑_{ν∈ℤ} t^ν J_ν(x)` (4.47) or the power series
  `J_ν(x) = (x/2)^ν ∑ (−x²/4)^j/(j! Γ(ν+j+1))` (4.48, also for `ν ∉ ℤ`); second kind
  `Y_ν(x) = lim_{μ→ν} (J_μ cos πμ − J_{−μ})/sin πμ` (4.49); both solve
  `x²y'' + xy' + (x² − ν²)y = 0` (4.50).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/Bessel.lean` (all proven; Mathlib has no Bessel functions):
  `besselJTerm`/`besselJ` from (4.48) — Mathlib's `Real.Gamma` is `0` at non-positive integers,
  so `1/Γ = 0` kills the first `−ν` terms for `ν < 0` and (4.48) literally gives the standard
  `J_{−n} = (−1)^n J_n` (`besselJ_neg`); `abs_inv_Gamma_int_le_one`, `summable_besselJTerm`;
  factorial form `besselJNat n x = ∑ (−1)^j/(j!(n+j)!) (x/2)^(2j+n)` (`besselJ_natCast`);
  `besselJ_zero_left` (`J_0(0) = 1`), `besselJ_zero_of_ne`; majorant
  `besselBound R n j = (4(R+1))^(2j+n)/j!` for the series and its first two termwise derivatives
  on `|x| ≤ R` (`abs_besselCoeff_mul_le`, using `m^k ≤ 4^m`); (4.47) as
  `hasSum_besselJ_generating : HasSum (fun ν : ℤ => t^ν J_ν(x)) (exp((x/2)(t − 1/t)))` for
  `t ≠ 0`: Cauchy product of the two exponential series (`summable_mul_of_summable_norm`,
  `tsum_mul_tsum_of_summable_norm`), regrouped along the fibers of `(a, b) ↦ a − b` through the
  bijection `pairEquiv : ℕ × ℕ ≃ ℤ × ℕ`, `(a, b) ↦ (a − b, min a b)`, and
  `HasSum.prod_fiberwise`, each fiber summed by `hasSum_fiber_nonneg`/`hasSum_fiber_neg`; (4.50)
  via termwise differentiation (`hasDerivAt_tsum_of_isPreconnected` on `ball 0 (|x|+1)`, twice:
  `hasDerivAt_besselJNat`, `hasDerivAt_besselJNat'`), the termwise identity `bessel_ode_term`
  (`c_j (m(m−1)u^(m−2)/4 · x² + m u^(m−1)/2 · x − n² u^m) = 4j(j+n) c_j u^m`, `u = x/2`), the
  shifted-series identity `bessel_ode_series` (`x²S₂ + xS₁ − n²S₀ = −x²S₀` by
  `Summable.tsum_eq_zero_add` and `besselCoeff_succ`), `besselJNat_ode`, `besselJ_ode` (all
  `ν ∈ ℤ`, with `deriv`).  `besselJReal μ x` (real order, `rpow`, `besselJReal_intCast`) and
  `besselY ν x` as a `limUnder` of (4.49).  Not formalized: existence of the limit (4.49) and
  `Y_ν` solving (4.50) (needs `∂J_μ/∂μ`), complex arguments.  Design note: for an `AzBigExpFloat`
  Bessel routine the series (4.48) with `(x/2)^(2j+n)` and the exact rational coefficients
  `(−1)^j/(j!(n+j)!)` is directly usable at small `x` (alternating, so the first omitted term
  bounds the error once terms decrease); the recurrence/Miller's algorithm of the coming chunks
  will be the large-order route.  Lean notes: avoid `ring` across `(x/2)^n` and `2^(2j+n)` at
  once — it normalizes `(2^n)⁻¹` to `2⁻¹^n` and `4^j` separately from `2^(2j)` and cannot
  cancel them; keeping everything as powers of `x/2` (and `u`) removed all such goals, with
  `t^i (t^i)⁻¹ = 1` supplied to `linear_combination` where `t ≠ 0` matters;
  `Summable.sum_add_tsum_nat_add'` must be called with `(f := …)` (dot notation feeds the
  summability proof into the wrong slot and the HO unification times out);
  `summable_nat_add_iff` likewise needs `(f := …)`; `hasDerivAt_tsum_of_isPreconnected` takes
  the bound hypothesis as `∀ n y, y ∈ t → ‖g' n y‖ ≤ u n` and the derivative family as
  `∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y`; `isPreconnected_ball` lives in
  `Mathlib.Analysis.Normed.Module.Connected` (namespace `Metric`); `Int.negSucc_eq` +
  `← Nat.cast_succ` turns `Int.negSucc n` into `-↑(n+1)` (there is no `Int.negSucc_coe`);
  `omega` understands `Int.toNat`; `positivity` ignores conjunction hypotheses — destructure.
* **§4.7.1 Evaluation of Bessel functions (2026-10-16).**  States: the recurrence
  `J_{ν−1} + J_{ν+1} = (2ν/x) J_ν` (4.51); dividing by `J_ν` gives the continued fraction
  `J_ν/J_{ν−1} = 1/(2ν/x −) 1/(2(ν+1)/x −) …` (4.52) for the ratio only; Miller's algorithm: start
  at large `ν'` with `f_{ν'+1} = 0`, `f_{ν'} = 1`, run (4.53) (= (4.51)) backwards to `f_0 ≈ c J_0`,
  and fix `c` from `J_0 + 2∑_{ν≥1} J_{2ν} = 1` (4.54); why it works / why forward is unstable for
  `ν > x`: the recurrence has the two independent solutions `J_ν`, `Y_ν`, rounding gives
  `aJ_ν + bY_ν`, and `|Y_ν|` grows exponentially for `ν > ex/2` while `J_ν` is bounded; precisely
  `J_ν(x) ~ (ex/2ν)^ν/√(2πν)`, `Y_ν(x) ~ −√(2/πν) (2ν/ex)^ν` (4.55); Miller is best where the
  series (4.48) cancels catastrophically but asymptotics are not yet accurate (more in §4.12).
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/BesselRecurrence.lean` (all proven): (4.51)
  from the series (`bessel_rec_term`: `c^n_{j+1} + c^{n+2}_j = (n+1) c^{n+1}_{j+1}` after the
  `(x/2)` shift; `besselJNat_recurrence` by `hasSum_nat_add_iff'`/`HasSum.unique`), extended to
  all `ν ∈ ℤ` by `besselJ_neg` (`besselJ_recurrence`, product form; `besselJ_recurrence'` for
  `x ≠ 0`); (4.52) as the one-step identity `besselJ_ratio_step` and the *exact* finite form
  `besselJ_ratio_eq_cf` (the `k`-fold fraction `besselRatioCF x ν k r` closed by the true tail
  `r = J_{ν+k}/J_{ν+k−1}`, needing `J_ν, …, J_{ν+k−1} ≠ 0`), plus the (4.52) coefficient sequences
  in the `contFrac` framework and `approximant_besselCF` (`f_k = besselRatioCF x ν k 0`, via the
  generic inner lemma `approximant_besselCF_inner` for all-`−1` partial numerators); (4.54) from
  the generating function at `t = ±1`: `hasSum_besselJ_int`, `hasSum_neg_one_zpow_besselJ`,
  `HasSum.nat_add_neg` + `Function.Injective.hasSum_iff` on `k ↦ 2k` (odd terms vanish) give
  `hasSum_two_mul_besselJ_even` and `besselJ_even_sum`; Miller's sequence `millerSeq x N`
  (well-founded on `N + 1 − ν`), `millerSeq_rec` (satisfies (4.53) for `1 ≤ μ ≤ N`), and the exact
  Casoratian identity `millerSeq_casoratian`: `f_ν J_{ν+1} − f_{ν+1} J_ν = J_{N+1}(x)` for `ν ≤ N`
  (downward induction; so `f_ν/J_ν − f_{ν+1}/J_{ν+1} = J_{N+1}/(J_ν J_{ν+1})`, `millerSeq_div_sub`
  — the computed sequence is proportional to `J` up to a defect of size `J_{N+1}(x)`, which is
  what Miller's algorithm relies on); the solution space of (4.53): `IsBesselRecSol`, `add`,
  `smul`, constant `casoratian`, `eq_of_init` (`Nat.twoStepInduction`), `exists_eq_comb` (every
  solution is `a g + b h` for two solutions with nonzero Casoratian — the "general solution"
  statement, instantiable with `g = J_ν` by `isBesselRecSol_besselJ`, and with `h = Y_ν` once `Y`
  is shown to solve (4.53)); the `J` half of (4.55) as inequalities: `abs_besselJNat_le`
  (`|J_n(x)| ≤ (|x|/2)^n/n! · e^(x²/4)`, from `(n+j)! ≥ n!`), `abs_besselJNat_le_stirling`
  (`≤ e^(x²/4)/√(2πn) · (e|x|/(2n))^n`, via `Stirling.le_factorial_stirling`), and
  `tendsto_besselJNat_atTop`.  Not formalized: convergence of (4.52) (not claimed by the text
  either), `Y_ν` solving (4.53) and its growth, the forward instability, the asymptotic
  equivalences themselves, §4.12.  Design note: an `AzBigExpFloat` Bessel routine for integer order
  would use the series for `|x|` small relative to `n`, and Miller's backward recurrence with
  the (4.54) normalization otherwise; the Casoratian identity gives a rigorous handle on the
  Miller defect once a lower bound on `|J_ν(x)|` is available, and `abs_besselJNat_le_stirling`
  tells how far to start (`N` with `(e|x|/(2N))^N` below the target).  Lean notes: `rw [h]` with
  `h : ∀ …` from `Summable.sum_add_tsum_nat_add'` — use `hasSum_nat_add_iff' 1` +
  `sum_range_one` + `HasSum.unique` instead of tsum rewriting; `div_sub_div` yields
  `(a d − b c)/(b d)` with `b * c` in that order; `field_simp` does not see a nonzero hypothesis
  whose terms it has reordered (`g 0 * h 1 − g 1 * h 0`) — clear denominators by hand with
  `div_mul_eq_mul_div`, `← add_div`, `eq_div_iff`; a `calc` whose first step is `|∑'…| = ‖∑'…‖`
  timed out at `whnf` where the same steps as separate `have`s compile instantly;
  `← Real.norm_eq_abs` rewrites the first `|·|` it finds (which may be `|x|`, not the sum);
  `FloorSemiring.tendsto_pow_div_factorial_atTop`; `squeeze_zero_norm`.
* **§4.7.2 Evaluation of Bernoulli and tangent numbers (2026-10-17).**  States: `B_{2k}` and
  `C_k = B_{2k}/(2k)!` (needed in (4.35), (4.38)) via the generating functions
  `∑ B_k x^k/k! = x/(e^x−1)` (4.56), `∑ C_k x^{2k} = x/(e^x−1) + x/2 = (x/2)/tanh(x/2)` (4.57);
  multiplying by `e^x − 1` gives `B_0 = 1`, `∑_{j≤k} C(k+1,j) B_j = 0` (`k > 0`) (4.58) and
  `∑_{j≤k} C_j/(2k+1−2j)! = 1/(2(2k)!)` (4.59); precision is not known in advance, so no table —
  compute at runtime; forward (4.58)/(4.59) is unstable (relative error `4^k 2^{−n}`, Ex. 4.35),
  tolerable if the `C_k` only feed an Euler–Maclaurin sum whose terms shrink by ≥ 4, or with
  exact rationals; otherwise guard digits or the stable recurrence from (4.57) × `sinh(x/2)/x`:
  `∑_{j≤k} C_j/((2k+1−2j)! 4^{k−j}) = 1/((2k)! 4^k)` (4.60), relative error `O(k² 2^{−n})`.
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/BernoulliRecurrence.lean` (all proven, exact,
  in `ℚ` and `ℚ⟦X⟧`): `scaledBernoulli`; (4.56) is Mathlib's `bernoulliPowerSeries_mul_exp_sub_one`
  (Mathlib's `bernoulli` has `B_1 = −1/2`, matching the text); (4.57) as
  `scaledBernoulliPowerSeries = bernoulliPowerSeries ℚ + C (1/2) X` with even coefficients `C_k`
  and vanishing odd ones (`B_1 + 1/2 = 0`, `bernoulli_eq_zero_of_odd`), the identity
  `S (e^x − 1) = X + (1/2) X (e^x − 1)`, and the real closed form `div_exp_sub_one_add_half`
  (`tanh(x/2) = (e^x − 1)/(e^x + 1)`); (4.58) `bernoulli_recurrence` from `sum_bernoulli`;
  (4.59) `scaledBernoulli_rec` **for `k ≥ 1` only** — at `k = 0` the left side is `C_0 = 1`, not
  `1/2`, so the text's "for all k" needs `k ≥ 1` (like (4.58)); proof by extracting the
  `x^{2k+1}` coefficient (`coeff_mul` → `sum_antidiagonal_eq_sum_range_succ_mk` → even/odd
  split `sum_range_two_mul`, `coeff_scaledBernoulliPowerSeries_mul`); (4.60)
  `scaledBernoulli_rec_stable` for all `k`, from `scaledBernoulliPowerSeries_mul_sinh`
  (`S (E₊ − E₋) = (1/2) X (E₊ + E₋)` with `E± = rescale (±1/2) exp`, i.e. (4.57) × `2 sinh(x/2)`,
  derived by multiplying (4.57) with `e^{−x/2}` via `exp_mul_exp_eq_exp_add`) at the `x^{2k+1}`
  coefficient (`coeff m (E₊ − E₋) = ((1/2)^m − (−1/2)^m)/m!`); size: `scaledBernoulli_eq_zeta`
  and `abs_scaledBernoulli_le` (`|C_k| ≤ (π²/3)/(2π)^{2k}`), which is what makes (4.59) lose
  `≈ (2π)^{2k}` relative accuracy (the terms are `O(1)`, the result `O((2π)^{−2k})`) while in
  (4.60) the terms are themselves `O(4^{−k})`.  Not formalized: analytic convergence of
  (4.56)/(4.57) (radius `2π`, not in Mathlib), the rounding-error analysis (Ex. 4.35), tangent
  numbers (later chunks).  Design note: for `AzBigExpFloat` Euler–Maclaurin/Stirling coefficients the
  natural route is exact `AzRat` Bernoulli numbers via (4.60) (or (4.58)/(4.59) in exact
  arithmetic, where instability is irrelevant) — `C_k` sizes from `abs_scaledBernoulli_le` give
  the needed count; a floating `AzBigExpFloat` evaluation of (4.60) is the stable alternative.  Lean
  notes: `Algebra.id.map_eq_id` is gone — `algebraMap ℚ ℚ q = q` is `rfl`; `ring` does NOT
  identify `(4⁻¹)^n` (normal form `(1/4)^n`) with `(4^n)⁻¹` (normal form `4⁻¹^n`) nor `(1/2)^(2n)`
  with `4^n` — rewrite numerals to a common base (`div_pow`, `one_pow`, `Even.neg_one_pow`,
  `Odd.neg_one_pow`, `pow_mul`, `show (4:ℚ) = 2^2`) before `ring`; `rw [neg_div] at h` also
  rewrites `rescale (-1/2)` inside `h`, breaking later syntactic matches — use `div_pow` +
  `neg_one_pow` instead; `sum_eq_zero` in a `rw` list unifies with the first sum it meets — state
  the intended sum with `show … from`; identifiers cannot contain `₊`/`₋` subscripts; the
  antidiagonal/range conversion is `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`
  (`simp only` with `Nat.succ_eq_add_one`); `C (1/2) * 2 = 1` in `ℚ⟦X⟧` needs
  `map_ofNat C 2` + `map_mul` (ring treats `C (1/2)` as an atom).
* **§4.7.2, tangent numbers (2026-10-17).**  States: `tan x = ∑_{j≥1} T_j x^{2j−1}/(2j−1)!` (4.61),
  `T_j` positive integers, `T_j = (−1)^{j−1} 2^{2j}(2^{2j} − 1) B_{2j}/(2j)` (4.62) and the inverse
  `B_j = (−1)^{j/2−1} j T_{j/2}/(4^j − 2^j)` (even `j > 0`); odd primes in `den B_{2j}` divide
  `2^{2j} − 1` (von Staudt–Clausen: `p ∣ den B_{2j}` iff `(p−1) ∣ 2j`); with `t = tan x`,
  `Dt = 1 + t²`, `D(tⁿ) = n tⁿ⁻¹(1 + t²)`, `Dⁿ t = P_n(t)`, `deg P_n = n + 1`,
  `p_{n,j} = (j−1) p_{n−1,j−1} + (j+1) p_{n−1,j+1}` (4.63), `p_{n,j} = 0` for `n + j` even.
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/TangentNumbers.lean` (all proven):
  `tanDerivPoly : ℕ → ℤ[X]` by `P_{n+1} = P_n'(1 + X²)`; (4.63) split as `p_{n+1,0} = p_{n,1}` and
  `p_{n+1,j+1} = j p_{n,j} + (j+2) p_{n,j+2}` (so the text's `(j−1) p_{n−1,j−1}` term is read as `0`
  at `j = 0`); nonnegativity, parity, `p_{n,j} = 0` for `j > n+1`, `p_{n,n+1} = n!`,
  `natDegree = n + 1`; the Leibniz identity `P_{n+1} = [n=0] + ∑_a C(n,a) P_a P_{n−a}` by induction
  with a standalone Pascal-reindexing lemma `pascal_sum`; the real statement
  `iteratedDeriv n tan x = P_n(tan x)` for `cos x ≠ 0` (induction with `Filter.EventuallyEq.deriv_eq`
  on the open set `cos ≠ 0`, `Polynomial.hasDerivAt` ∘ `Real.hasDerivAt_tan`,
  `Real.inv_one_add_tan_sq`), hence `Dⁿ tan 0 = p_{n,0}`; `tangentNumber j := p_{2j−1,0}` (`T_1 = 1`,
  `T_2 = 2`, `T_3 = 16` by unrolling the recurrence); (4.62) via formal power series over `ℚ`:
  `tanDerivSeries = ∑ p_{n,0} Xⁿ/n!` solves `y' = 1 + y²` (Leibniz identity at `t = 0`), the
  hyperbolic series `cosh = (e^x + e^{−x})/2`, `sinh`, `tanh = sinh · cosh⁻¹` (`PowerSeries.inv`,
  `constantCoeff cosh = 1`) satisfy `tanh' = 1 − tanh²` (`Derivation.leibniz`,
  `Derivation.leibniz_of_mul_eq_one` for the inverse), `X · tanh = S(4X) − S(2X)` from (4.57) rescaled
  by 2 and 4 (`exp_mul_exp_eq_exp_add`, `exp_pow_eq_rescale_exp`, cancelling `e^x − e^{−x} ≠ 0` in the
  domain `ℚ⟦X⟧`), so `coeff (2k+1) tanh = (16^{k+1} − 4^{k+1}) C_{k+1}` and even coefficients vanish;
  the sign twist `tanSeries` (`(−1)^k` at `X^{2k+1}`, i.e. `tan x = −i tanh(ix)` made rational)
  satisfies `y' = 1 + y²` (products of two odd coefficients pick up `−(−1)^k`), the formal ODE with
  `y(0) = 0` has a unique solution (strong induction on coefficients), hence
  `tanDerivSeries = tanSeries` and `T_{k+1} = (−1)^k 4^{k+1}(4^{k+1} − 1) B_{2k+2}/(2k+2)`
  (`tangentNumber_eq_bernoulli`), the inverse `bernoulli_two_mul_eq_tangentNumber`,
  `tangentNumber_pos` (via `sign_bernoulli_two_mul`), `bernoulli_den_dvd`
  (`den B_{2k+2} ∣ 4^{k+1}(4^{k+1} − 1)` by `Rat.den_dvd`) and `odd_prime_dvd_den_bernoulli`.  Not
  formalized: the analytic (4.61) (no Taylor series of `tan` in Mathlib; the Taylor coefficients
  are identified by `iteratedDeriv_tan_zero` instead); von Staudt–Clausen is Mathlib's
  `Bernoulli.vonStaudt_clausen`/`Bernoulli.dvd_den_bernoulli` (not restated).  Design note: this
  is the proven bridge for an exact integer algorithm for `T_j` (the recurrence (4.63) on a row of
  `p_{n,·}`, presumably Algorithm TangentNumbers in the next chunk) and hence for exact `B_{2j}`
  via the inverse formula — an `AzNat`-based implementation can be verified against
  `tangentNumber` directly.  Lean notes: never `open Polynomial` and `open PowerSeries` together
  (`C`, `X`, `coeff_C`, `coeff_derivative`, `derivative_C` all clash) — use two sections;
  `/.` (`Rat.divInt`) is scoped notation, write `Rat.divInt`; `Derivation.leibniz_of_mul_eq_one`
  takes the derivation explicitly (`d⁄dX`); `exp_mul_exp_neg_eq_one` has `A` implicit
  (`(A := ℚ)`); `evalNegHom (exp ℚ)` is defeq to `rescale (−1) (exp ℚ)`; `rescale_mul` is
  `rescale (a*b) = (rescale b).comp (rescale a)` — use `← RingHom.comp_apply, ← rescale_mul` to
  merge nested rescales; `ring` cannot simplify `((−1)^k)^2` — supply `hsq : ((−1)^k)^2 = 1` to
  `linear_combination`; identifiers may not contain `₊`/`₋` (but `S₂`, `S₄` are fine); for
  `tangentNumber_three` the `show (4:ℕ) = 3 + 1 by rfl` rewrites every `4`, so finish with
  `simp [tanDerivPoly_zero, coeff_X]`; `Polynomial.finset_sum_coeff` → `finsetSum_coeff`.
* **§4.7.2, Algorithm 4.3 TangentNumbers and growth (2026-10-17).**  States: using (4.63) but
  skipping the vanishing coefficients gives the in-place Algorithm 4.3 (`T_1 ← 1`;
  `T_k ← (k−1)T_{k−1}`; then for `k = 2..m`, for `j = k..m`: `T_j ← (j−k)T_{j−1} + (j−k+2)T_j`),
  non-negative integers only (overflow risk in single precision; stable in floating point, no
  cancellation); SecantNumbers is Ex. 4.40; `T_k` grows like `(2k−1)!(2/π)^{2k}` (poles of `tan` at
  `±π/2`): `T_k/(2k−1)! = 2^{2k+1}(1 − 2^{−2k})ζ(2k)/π^{2k}` (4.64) with the odd zeta function
  `(1 − 2^{−s})ζ(s) = 1 + 3^{−s} + 5^{−s} + …`; Bernoulli numbers grow more slowly (singularities at
  `±2πi`): `(−1)^{k−1}B_{2k}/(2k)! = 2ζ(2k)/(2π)^{2k}` (4.65), `ζ(2k) = 1 + O(4^{−k})`, so
  `|B_{2k}| ∼ 2(2k)!/(2π)^{2k}` (4.66); (4.64) ⟺ (4.65) via (4.62); fast Bernoulli computation is
  Ex. 4.41, low-space in §4.10.  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/TangentAlgorithm.lean`
  (all proven): the algorithm as a **model over `ℕ`** (not the `AzNat` implementation — per the
  standing "theorems, no algorithms yet" instruction): `tangentInit j = (j−1)!`, `tangentStep`
  (`Function.update`), `tangentPass k a s` (`s` inner steps), `tangentOuter m a r` (`r` passes),
  `tangentNumbersModel m = tangentOuter m tangentInit (m−1)`; loop invariant `tangentPass_spec`:
  before pass `k` the entry `j ≥ k` holds `p_{j+k−3, j−k+2}` and entries `j < k` hold the finished
  `T_j`; after `s` steps the entries `k ≤ j < k+s` hold `p_{j+k−2, j−k+1}` (one application of
  (4.63) per update, with the `j = k` step reading `(j−k) = 0` so the stale neighbour is harmless);
  `tangentOuter_spec`; `tangentNumbersModel_eq : tangentNumbersModel m j = T_j` for `1 ≤ j ≤ m`;
  `tangentNumbersModel_three` (1, 2, 16, derived); `oddZeta` and
  `one_sub_two_rpow_neg_mul_zetaReal` (`HasSum.even_add_odd` on `n^{−s}`, the even half is
  `2^{−s}ζ(s)` by `Real.mul_rpow`); (4.64) `tangentNumber_div_factorial_eq_zeta` (indexed as
  `T_{k+1}`), from (4.62) and `bernoulli_two_mul_eq_zeta` (the sign `(−1)^k·(−1)^k` handled by
  `hsq : ((−1)^k)^2 = 1` fed to `linear_combination` before clearing denominators) and
  `_eq_oddZeta`; (4.65) `neg_one_pow_mul_bernoulli_div_factorial`; `ζ(2k) − 1 ≤ 8/4^k`
  (`zetaReal_two_mul_sub_one_le`, via `n^{−2k} ≤ 4^{1−k} n^{−2}` for `n ≥ 2` and
  `∑_{n≥2} n^{−2} ≤ ζ(2) ≤ 2`), `tendsto_zetaReal_two_mul`, (4.66) `abs_bernoulli_isEquivalent`
  (`Asymptotics.isEquivalent_of_tendsto_one`, ratio `= ζ(2k)`), `tangentNumber_isEquivalent`
  (`T_k ∼ 2(2k−1)!(2/π)^{2k}`, ratio `(1 − 4^{−k})ζ(2k)`).  Not formalized: floating-point
  stability/overflow remarks, Exercises 4.40/4.41, §4.10.  Design note: the `AzNat`
  implementation of Algorithm 4.3 should be verified against `tangentNumbersModel` (a pure
  function on `ℕ → ℕ`) and hence `tangentNumber`; `tangentNumber_isEquivalent` with
  `(2k−1)!(2/π)^{2k}` sizes the integers (about `2k log₂(2k/πe)` bits for `T_k`); Bernoulli numbers
  then follow exactly from `bernoulli_two_mul_eq_tangentNumber`.  Lean notes: `HasSum.even_add_odd`,
  `summable_nat_add_iff`, `Summable.sum_add_tsum_nat_add'` all need `(f := …)` whenever `f` would
  be inferred by higher-order unification from a lambda (otherwise `whnf` timeouts); likewise
  `Summable.comp_injective (i := …)`; `local notation` cannot abbreviate a lambda with projections
  (`quotPrecheck` error) — write `(tanDerivPoly n).coeff i` out; keep `zetaReal (2 * k)` arguments
  in one cast form (`2 * ((k+1 : ℕ) : ℝ)` from Mathlib lemmas versus `2 * (↑k + 1)` from a statement)
  and `push_cast` before `field_simp`/`ring`; `decide` on the `Function.update`-based model times
  out at `whnf` — derive concrete values from the correctness theorem instead.
* **§4.8 Arithmetic-geometric mean, introduction (2026-10-17).**  States: the AGM iteration of
  Gauss/Legendre `(a_{j+1}, b_{j+1}) = ((a_j+b_j)/2, √(a_j b_j))` gives the theoretically fastest
  methods at very large precision, `O(M(n) log n)` with a large constant; for real positive starts
  it converges quadratically to `AGM(a_0, b_0)`; useful because (1) quadratic convergence ⇒
  `O(log n)` iterations, (2) each iteration `O(M(n))` (Newton square root, §3.5/§4.2.3), (3)
  suitable starts give `log` directly, other elementary functions less directly, and `π`, `ln 2`.
  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/AGM.lean` (all proven, real positive starts):
  `agmSeq` by recursion with `agmA`/`agmB`; `agm_pos`; AM–GM `b_{j+1} ≤ a_{j+1}`
  (`Real.sqrt_le_iff` + `nlinarith`), `a` antitone / `b` monotone from index 1; the gap identity
  `a_{j+1} − b_{j+1} = (√a_j − √b_j)²/2`; `≤ (a_j − b_j)/2` and `≤ (a_j − b_j)²/(8 b_j)`
  (the latter by `(s−t)²·((s+t)² − 4t²) ≥ 0`), hence `a_{j+1} − b_{j+1} ≤ (a_1 − b_1)/2^j` and, via the
  generic `quadratic_decay` (`e_{j+1} ≤ C e_j² ⇒ C e_j ≤ (C e_0)^{2^j}`), the quadratic bound
  `a_{j+1} − b_{j+1} ≤ 8 b_1 ((a_1 − b_1)/(8 b_1))^{2^j}`; the limit `AGM a b := ⨅ j, a_{j+1}` with
  `tendsto_atTop_ciInf`, the gap → 0 by squeezing, so `b_j → AGM` too; `b_j ≤ AGM ≤ a_j` (`j ≥ 1`),
  `min a b ≤ AGM ≤ max a b`, `AGM_comm`, `AGM_self`, `AGM_step` (`AGM(a,b) = AGM((a+b)/2, √(ab))`, by
  uniqueness of limits), `AGM_smul` (`AGM(ca, cb) = c·AGM(a,b)`); iteration count: once
  `a_1 ≤ 5 b_1` (i.e. `(a_1 − b_1)/(8 b_1) ≤ 1/2`), `n ≤ 2^j ⇒ a_{j+1} − b_{j+1} ≤ 8 b_1/2^n`, so
  `Nat.clog 2 n + 1` iterations give `n` bits (`agm_iterations`) — the `O(log n)` claim; the
  linear phase before that costs `O(log(a/b))` halvings (`agm_gap_le_half_pow`).  Not formalized:
  the cost model, complex starts (§4.8.5/§4.12), the applications (coming subsections).  Design
  note: an `AzBigExpFloat` AGM would iterate `(add, sqrt)` at precision `p + guard` and stop via the
  `a_j − b_j` gap, which the Ziv-style API can certify directly from the bracket
  `b_j ≤ AGM ≤ a_j`; the rounding-error propagation of the iteration (each step is a contraction
  for the gap but perturbs the common limit) is not yet analysed — the text presumably returns to
  it.  Lean notes: `le_or_lt` is gone — use `le_or_gt`; `pow_le_pow_of_le_one` needs `(a := …)` when
  the base is a numeral under `by norm_num`, and `gcongr` on `c * r^(2^j) ≤ c * r^n` wrongly tries
  the exponent-monotone lemma (asks `1 ≤ r`) — apply `mul_le_mul_of_nonneg_left` by hand;
  `simp only at h` fails with "no progress" when the lambda is already beta-reduced; convert
  `C * e_j ≤ R` to `e_j ≤ (1/C)·R` through an explicit `calc` with `field_simp` rather than
  `div_le_iff₀'` rewrites.
* **§4.8.1 Elliptic integrals (2026-10-17).**  States: `K(k) = ∫_0^{π/2} dθ/√(1 − k² sin²θ) =
  ∫_0^1 dt/√((1−t²)(1−k²t²))` (4.67), `E(k) = ∫_0^{π/2} √(1 − k² sin²θ) dθ`, modulus `k ∈ [0,1]`,
  complementary `k' = √(1−k²)`, `K'(k) := K(k')`; Gauss: `1/AGM(1,k) = (2/π) K'(k)` (4.68) — computes
  `K` fast and leads to logarithms; `K(k) = (π/2) ₂F₁(1/2,1/2;1;k²)`, `K(k) = (π/2)(1 + k²/4 + O(k⁴))`
  (4.69), `K'(k) = (2/π) ln(4/k) K(k) − k²/4 + O(k⁴)` (4.70).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/EllipticIntegrals.lean` (all proven): `ellipticK`/`ellipticE` as
  interval integrals (θ-form), `K(0) = E(0) = π/2`, `E ≤ π/2 ≤ K` (`k² < 1`), (4.69) as
  `(π/2)(1 + k²/4) ≤ K(k) ≤ (π/2)(1 + k²/4 + 3k⁴/8)` for `k² ≤ 1/2` (from
  `1 + x/2 ≤ (1−x)^{−1/2} ≤ 1 + x/2 + x²` on `[0, 1/2]` and `∫_0^{π/2} sin² = π/4`, `∫ sin⁴ = 3π/16`);
  **Gauss's theorem (4.68) PROVEN**: `J(a,b) := ∫_0^∞ dt/√((t²+a²)(t²+b²))`; `J(c,c) = π/(2c)`
  (`integral_comp_mul_left_Ioi` + `integral_Ioi_inv_one_add_sq`); kernel bounded by
  `(t² + min(a,b)²)⁻¹` ⇒ integrable on `ℝ` (comparison with `(1+t²)⁻¹`); `J` antitone in each
  argument (`setIntegral_mono_on`); the Landen map `u = (t − ab/t)/2` is injective on `(0,∞)` with
  image `ℝ` (`t = u + √(u² + ab)`), and the one-dimensional change of variables
  `integral_image_eq_integral_abs_deriv_smul` with the pointwise identity
  `|u'| · kernel(a₁,b₁)(u) = 2 kernel(a,b)(t)` (`(a₁² + u²)(b₁² + u²) = (t²+a²)(t²+b²)((t²+ab)/(4t²))²`)
  plus evenness (`integral_Iic_add_Ioi`, `integral_comp_neg_Iic`) gives `J((a+b)/2, √(ab)) = J(a,b)`;
  iterating along the AGM and squeezing `π/(2a_j) ≤ J(a,b) ≤ π/(2b_j)` gives `J(a,b) = π/(2 AGM(a,b))`
  (no continuity of `J` needed); `t = tan θ` on `(0, π/2)` (image `(0,∞)`, `Real.strictMonoOn_tan`,
  `Real.hasDerivAt_tan`) turns `J(1,k)` into `∫_0^{π/2} dθ/√(sin²θ + k² cos²θ)`, then `θ ↦ π/2 − θ`
  (`integral_comp_sub_left`) into `∫ dθ/√(cos²θ + k² sin²θ) = K(k')`; hence `one_div_AGM_one` and the
  general `∫_0^{π/2} dθ/√(a²cos²θ + b²sin²θ) = π/(2 AGM(a,b))` by homogeneity (`AGM_smul`).  Not
  formalized: the `t`-forms of (4.67) (improper at `t = 1`), the hypergeometric identification, and
  (4.70) (asymptotics of `K` near `k = 1`; the text says "it can be shown").  Design note: (4.68) is
  the rigorous basis for an `AzBigExpFloat` `ellipticK` via the AGM bracket, and together with (4.70) (still
  to be proven) for `ln`; the bracket `b_j ≤ AGM ≤ a_j` certifies the error directly.  Lean notes:
  `open Set MeasureTheory intervalIntegral` together makes `integral_const_mul` ambiguous — qualify;
  `rw [← h]` with `h : ∫_0^{π/2} 1 = π/2` rewrites the integration limit `π/2` too — use `calc`;
  `Continuous.intervalIntegrable` leaves the measure undetermined inside `integral_mono_on` (stuck
  `IsLocallyFiniteMeasure ?μ`) — state the `IntervalIntegrable … volume …` facts first; `positivity`
  cannot see `0 < min a b` for `min a b ^ 2` — use `pow_pos`; `(by positivity)` inside
  `Real.sqrt_pos.mpr` within a `rw` term runs on a metavariable goal — ascribe the type;
  `setIntegral_congr_fun` with an unspecified target function lets `rw` close the pointwise goal by
  unifying the target with the source (silently useless) — state the target integral explicitly;
  `integral_comp_sub_left` is best used forward as a `have` with `(a := 0) (b := π/2)` then
  `rw [sub_self, sub_zero]`; `Real.cos_pos_of_mem_Ioo` needs `-(π/2) < θ` (feed `Real.pi_pos`);
  `Real.pi_div_two_pos`; the Jacobian theorem lives in `Mathlib.MeasureTheory.Function.JacobianOneDim`.
* **§4.8.2 First AGM algorithm for the logarithm (2026-10-17).**  States: from (4.68)–(4.70),
  `(π/2)/AGM(1,k) = ln(4/k)(1 + O(k²))` (4.71), so `ln x = (π/2)/AGM(1, 4/x)(1 + O(1/x²))` for large
  `x`; `x ≥ 2^{n/2}` gives precision `n` in about `2 lg n` iterations for `x ∈ [2^{n/2}, 2^n]`; `π`
  needed (Ex. 4.44 via two evaluations, or Brent–Salamin from the Legendre relation
  `EK' + E'K − KK' = π/2` (4.72)); argument expansion `ln(2^ℓ x) = ℓ ln 2 + ln x` (needs `ln 2`) or
  `ln(x^{2^ℓ}) = 2^ℓ ln x` (gives `ln 2` from `π`); rigorous error `|(π/2)/AGM(1,k) − ln(4/k)| ≤
  4k²(8 − ln k)` on `(0,1]` (4.73), `0.37k²(2.4 − ln k)` on `(0, 0.5]`; the `O(k²|ln k|)` error blocks
  using larger `k`, motivating the exact theta-function formula (next).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/AGMLog.lean` (all proven): `agmLog x := (π/2)/AGM(1, 4/x)`, exactly
  `= K(√(1 − (4/x)²))` for `x ≥ 4` and `= ∫_0^{π/2} dθ/√(cos²θ + (4/x)² sin²θ)` for `x > 0` (from
  §4.8.1); `log_two_pow_mul`, `log_pow_two_pow`; error transport: shifting by `2^ℓ` keeps the absolute
  error, squaring `ℓ` times divides it by `2^ℓ` (`abs_agmLog_pow_sub`); iteration count:
  `√(b_j/a_j) ≤ b_{j+1}/a_{j+1}` (so `b_j/a_j ≥ (b/a)^{1/2^j}`, `agm_ratio_rpow_le`, rpow), the shifted
  sequence `agmSeq_shift`, `agm_ratio_one_half_le` (`n ≤ 2^m`, `k ≥ 2^{−n}` ⇒ `b_{m+1}/a_{m+1} ≥ 1/2`),
  and `agm_log_iterations`: for `2^{−n} ≤ k ≤ 1`, `a_j − b_j ≤ 8/2^n` at `j = 2⌈lg n⌉ + 1` (linear
  phase `⌈lg n⌉ + 1` steps until the ratio is ≥ 1/2, then the quadratic phase of §4.8) — the text's
  "about `2 lg n`".  **Not formalized at the time: (4.71) and (4.73)** (both proven later, see the §4.8.2 continued
  bullet below) — they need the behaviour of `K(k')` as
  `k → 0`, i.e. (4.70); a direct elementary proof (split `J(1,k) = ∫_0^∞ dt/√((1+t²)(k²+t²))` at
  `t = 1`, `asinh(1/k) = ln(2/k) + O(k²)`, and the `O(k² ln(1/k))` piece `∫_0^1 (1 − (1+t²)^{−1/2})
  (1/t − (k²+t²)^{−1/2}) dt`) is feasible but long; the planned route is the exact theta formula of
  the coming subsections, from which a clean bound should follow; also not formalized: (4.72),
  Brent–Salamin, Ex. 4.44.  Design note: an `AzBigExpFloat` `log` via AGM would use `agmLog` with
  `x ← 2^ℓ x ≥ 2^{p/2}` (needs `ln 2` and `π` as proven constants) or repeated squaring (error
  shrinks by `2^ℓ`, no `ln 2` needed), with the AGM bracket certifying the AGM value and a proven
  (4.73)-type bound certifying the truncation — the latter is the missing piece.  Lean notes:
  `(1/2 : ℝ) ^ (m + 1 : ℕ)` inside an rpow context still elaborates the exponent with a cast
  (`↑(m+1)`, rpow) — bind the natural power to a `set e := …` variable first; `agmSeq A B 0 = agmSeq
  a b m` for `A = a_m, B = b_m` needs `Prod.ext rfl rfl` (eta), not `rfl`; use
  `congrArg Prod.fst (agmSeq_shift …)` for the component shifts instead of `simp only [agmA, …]`
  (which unfolds the wrong occurrences); `mul_one_div` + `div_le_one` for `n * (1/2^m) ≤ 1`.
* **§4.8.3 Theta functions (2026-10-17).**  States: `θ₂(q) = ∑_ℤ q^{(n+1/2)²} = 2q^{1/4}∑ q^{n(n+1)}`
  (4.74), `θ₃(q) = ∑_ℤ q^{n²} = 1 + 2∑_{n≥1} q^{n²}` (4.75), `θ₄(q) = θ₃(−q)` (4.76), sparse series
  (rectangular splitting does not help; AGM-based theta evaluation would be circular); identities
  `(θ₃² + θ₄²)/2 = θ₃²(q²)`, `θ₃θ₄ = θ₄²(q²)`, so `AGM(θ₃²(q), θ₄²(q)) = AGM(θ₃²(q^{2^k}), θ₄²(q^{2^k})) = 1`
  (limit 1 since `q^{2^k} → 0`): the AGM is parameterized by `(θ₃²(q^{2^k}), θ₄²(q^{2^k}))`; scaling:
  `AGM(1, k') = 1/θ₃²(q)` for `k' = θ₄²/θ₃²`, equivalently `k = θ₂²/θ₃²` by Jacobi `θ₂⁴ + θ₄⁴ = θ₃⁴`, and
  with (4.68) `K(k) = (π/2)θ₃²(q)` (4.77), `q` the nome; inverse `q = exp(−πK'/K)`, `ln(1/q) = πK'(k)/K(k)`
  (4.78); Sasaki–Kanada `ln(1/q) = π/AGM(θ₂²(q), θ₃²(q))` (4.79).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ThetaFunctions.lean` (all proven): `theta3`/`theta4` as `ℤ`-sums
  with `m.natAbs` exponents (keeps everything in `Monoid.npow`), `theta2` one-sided with `rpow q^{1/4}`;
  summability via `|q|^{m²} ≤ |q|^{|m|}` and `Summable.int_rec`; one-sided forms by `tsum_int_rec` +
  `tsum_eq_zero_add`; `θ₄(q) = θ₃(−q)`; `theta2_eq_tsum_int` (`0 < q < 1`); **both AGM identities
  PROVEN**: the double series over `ℤ²` (`tsum_mul_tsum_of_summable_norm`) is split by the parity of
  `m + n` (`Summable.tsum_add_tsum_compl` + explicit `Equiv`s `(a,b) ↦ (a+b, a−b)` onto the even pairs
  and `(a,b) ↦ (a+b+1, a−b)` onto the odd pairs, proofs by `omega` on `Int` division), the odd part
  vanishes pointwise (for `θ₃² + θ₄²`) or by the involution `(a,b) ↦ (a, −b−1)` (for `θ₃θ₄`), the even
  part is reassembled with `(a+b)² + (a−b)² = 2(a² + b²)` (`zify` + `sq_abs`) and the parity rule
  `(−1)^{|m|}(−1)^{|n|} = ±1` by `Even (m+n)`; bounds for `0 ≤ q < 1`: `1 ≤ θ₃ ≤ 1 + 2q/(1−q)`,
  `1 − 2q/(1−q) ≤ θ₄ ≤ θ₃`, `θ₄ ≥ 0` (from `θ₃θ₄ = θ₄(q²)² ≥ 0`) and `θ₄ > 0` (descent along `q^{2^k}`
  to a `q^{2^k} < 1/3` where the series bound is positive); `AGM_theta_step` via `AGM_step`,
  `AGM_theta_pow`, and `AGM_theta : AGM(θ₃²(q), θ₄²(q)) = 1` by squeezing between
  `(1 − 2r/(1−r))²` and `(1 + 2r/(1−r))²`, `r = q^{2^k} → 0`; `AGM_one_nomeK'` (`AGM_smul`) and (4.77)
  as `ellipticK_nome : K(√(1 − k'²)) = (π/2)θ₃²(q)` from Gauss (4.68) — no Jacobi quartic identity
  needed in this form.  **Not formalized: Jacobi's `θ₂⁴ + θ₄⁴ = θ₃⁴`** (so `nomeK = θ₂²/θ₃²` is a
  definition only and `k = √(1 − k'²)` is the modulus actually used), **the inverse nome formula
  (4.78)** and hence **Sasaki–Kanada (4.79)** — (4.78) is the Jacobi imaginary transformation
  (Mathlib: `jacobiTheta_S_smul : jacobiTheta (−1/τ) = (−Iτ)^{1/2} jacobiTheta τ` for `θ₃`, and
  `jacobiTheta₂_functional_equation` for the two-variable theta giving `θ₂ ↔ θ₄`); a real-`q`
  bridge `theta3 (exp (−πs)) = jacobiTheta (I s)` plus the `θ₂/θ₄` swap would give (4.78) and then
  (4.79) via (4.68)+(4.77)+Jacobi — the planned route to the exact log formula and to a clean (4.73).
  Design note: `θ₃`, `θ₄`, `θ₂` at a small nome are a handful of terms (`q^{n²}`) — an `AzBigExpFloat`
  implementation is a sparse-series loop with the tail bound `2q^{(N+1)²}/(1−q)`; the AGM then runs
  on `(θ₃², θ₄²)` exactly as in §4.8.  Lean notes: `Int.rec f g` is the canonical two-sided sequence
  (`tsum_int_rec`, `Summable.int_rec`, `HasSum.int_rec`), match it with `funext; rcases m with n | n <;>
  rfl`; `Summable.tsum_add_tsum_compl` is `protected` with explicit `(hs) (hsc)` and implicit `f` —
  never via dot notation on `hf`; `Equiv.tsum_eq` reversed pulls a subtype sum back to `ℤ × ℤ`;
  `rw [neg_pow]` grabs `(-1)^k` first — pass the base `neg_pow q`; `Even.pow` is not available by dot
  notation on an unfolded `Even` (use `Nat.even_pow.mpr ⟨h, two_ne_zero⟩` / `Odd.pow h`); rewriting an
  `if Even …` condition with `rw` fails (motive/Decidable) — `by_cases` + `ite_eq_left/right`;
  `zify` turns `(x.natAbs : ℤ)` into `|x|`, so finish with `sq_abs`, not `Int.natAbs_sq`; `omega`
  does not take `∧` goals from `Prod.mk.injEq` — use `Prod.ext rfl (by show …; omega)`;
  `(f / g)` (Pi) is defeq to `fun x => f x / g x`, so `exact` works where `simpa` does not.
* **§4.8.3 continued: Jacobi's identity, nome inverse (4.78), Sasaki–Kanada (4.79) (2026-10-17).**
  States: `θ₂⁴ + θ₄⁴ = θ₃⁴` (Jacobi), so `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²` are complementary moduli and
  `K(k) = (π/2)θ₃²(q)` (4.77); the nome inverse `ln(1/q) = πK'(k)/K(k)` (4.78); Sasaki–Kanada
  `ln(1/q) = π/AGM(θ₂²(q), θ₃²(q))` (4.79).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ThetaModular.lean` (all proven): `theta2Int q = ∑_ℤ q^{a(a+1)}`
  with `θ₂ = q^{1/4}·theta2Int` (`theta2_eq_rpow_mul`, summability via `|a||a+1| ≥ |a| − 1`); two more
  `ℤ²` parity splits `θ₃² − θ₄² = 2q θ₂Int(q²)²` (`theta3_sq_sub_theta4_sq`, odd pairs via
  `(a+b+1, a−b)`) and `θ₂Int(q)² = 2θ₃(q²)θ₂Int(q²)` (`theta2Int_sq`, even pairs via `(c+d, c−d)`,
  odd via `(c+d+1, c−d)`); with `(θ₃² + θ₄²)/2 = θ₃²(q²)` these give **Jacobi's identity**
  `theta2_pow_four_add_theta4_pow_four` for `0 ≤ q < 1` by `linear_combination`, hence
  `nomeK_sq_add_nomeK'_sq`, `theta2_le_theta3`, `sqrt_one_sub_nomeK'_sq = nomeK`, and (4.77) as
  `ellipticK_nomeK : K(k) = (π/2)θ₃²`.  Bridge to Mathlib: for `q = nome s = exp(−πs)`, `τ = is`,
  `(θ₃ q : ℂ) = jacobiTheta₂ 0 τ`, `θ₄ q = jacobiTheta₂ (1/2) τ`, `θ₂ q = e^{−πs/4} jacobiTheta₂ (τ/2) τ`
  (`theta3_nome_eq`, `theta4_nome_eq`, `theta2_nome_eq`); `jacobiTheta₂_functional_equation` at
  `z = 0` and `z = 1/2` (plus evenness in `z`, `jacobiTheta₂_neg_left'`, and `(-1/τ) = i/s`) yields
  Jacobi's imaginary transformation `θ₃(q') = √s θ₃(q)`, `θ₂(q') = √s θ₄(q)`, `θ₄(q') = √s θ₂(q)` for
  `q' = exp(−π/s)` (`theta3_nome_inv`, `theta2_nome_inv`, `theta4_nome_inv`), so `k'(q) = k(q')`
  (`nomeK'_nome_eq_nomeK_inv`).  Then **(4.78)** `log_inv_nome`: `π K(k'(q))/K(k(q)) = ln(1/q)` by
  (4.77) at `q` and `q'`, and **(4.79)** `sasaki_kanada` via `AGM_smul`, `one_div_AGM_one` (Gauss),
  `sqrt_one_sub_nomeK_sq = nomeK'`, and (4.78).  Not formalized: nothing in this chunk; the (4.73)
  error bound of §4.8.2 is now derivable from (4.79) (still open), as is the Legendre relation (4.72).
  Design note: (4.79) is the exact formula an `AzBigExpFloat` log via theta functions would be certified
  against: evaluate `θ₂²(q), θ₃²(q)` by sparse series, run the AGM, divide `π` — no asymptotic
  `ln(4/k)` error term is needed.  Lean notes: no `jacobiTheta₂_neg_left` in Mathlib — evenness in
  `z` is `(Equiv.neg ℤ).tsum_eq` + `ring_nf` on the term; `Complex.exp_mul` does not exist — push the
  real `rpow` to `Real.exp (… * …)` with `← Real.exp_mul` *before* casting (`Complex.ofReal_exp`);
  `((s:ℂ))^(1/2:ℂ) = √s` is `Complex.ofReal_cpow` + `Real.sqrt_eq_rpow`; small complex identities such
  as `-1/(i s) = i/s` go through `div_eq_iff` + `linear_combination … * Complex.I_sq` rather than
  `field_simp; ring` (which loops on `I`); `Equiv.tsum_eq` reversed needs the summand given
  explicitly `(f := …)` or `rw` fails to find the pattern; after `field_simp` closes a goal, a trailing
  `ring` is an error ("No goals") — check the goal state rather than appending finishers.
* **§4.8.2 continued: the error bound (4.73) and (4.71) (2026-10-17).**  States:
  `|(π/2)/AGM(1,k) − ln(4/k)| ≤ 4k²(8 − ln k)` for `k ∈ (0,1]` (4.73); `(π/2)/AGM(1,k) =
  ln(4/k)(1 + O(k²))` (4.71).  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/AGMLogBound.lean`
  (all proven), by an elementary argument instead of the theta route: Gauss (4.68) gives
  `(π/2)/AGM(1,k) = ∫_0^∞ dt/√((1+t²)(k²+t²))`, split at `t = 1`.  On `[1,∞)` the integrand is
  `1/(t√(1+t²)) − r₁` with `0 ≤ r₁ ≤ k²/(2t³)` (`inv_sub_inv_sqrt_le`), and
  `∫_1^∞ dt/(t√(1+t²)) = arsinh 1 = ln(1+√2)` (`integral_inv_mul_sqrt_Ioi`, antiderivative
  `−arsinh(1/t)` via `integral_Ioi_of_hasDerivAt_of_nonneg'`); on `[0,1]` it is
  `1/√(k²+t²) − φ + r₂` with `φ = t/(√(1+t²)(1+√(1+t²))) = (1 − 1/√(1+t²))/t` (`agmLogPhi`,
  antiderivative `ln(1+√(1+t²))`), `∫_0^1 dt/√(k²+t²) = arsinh(1/k)` (antiderivative
  `arsinh(t/k)`), and `r₂ = (1 − 1/√(1+t²))(1/t − 1/√(k²+t²))` (`agmLogRem`, defined as the
  difference so integrability is free) with `0 ≤ r₂ ≤ t/2` on `[0,k]`, `≤ k²/(4t)` on `[k,1]`, so
  `0 ≤ R₂ ≤ (k²/4)(1 − ln k)`.  Summing, `(π/2)/AGM(1,k) = ln(4/k) + R₀ − R₁ + R₂` with
  `R₀ = ln((1+√(1+k²))/2) ∈ [0, k²/4]`, giving `abs_pi_div_AGM_sub_log_le`:
  `|(π/2)/AGM(1,k) − ln(4/k)| ≤ (k²/4)(2 − ln k)` — sixteen times sharper than (4.73), whose
  textbook form is `abs_pi_div_AGM_sub_log_le_bz`; `abs_agmLog_sub_log_le`:
  `|agmLog x − ln x| ≤ (4/x²)(2 + ln(x/4))` for `x ≥ 4`; and (4.71) explicitly as
  `pi_div_AGM_eq_log_mul`: `(π/2)/AGM(1,k) = ln(4/k)(1 + ε)`, `|ε| ≤ k²/2` (uses `exp 1 < 3` for
  `ln 4 ≥ 1`).  Not formalized: the sharper `0.37k²(2.4 − ln k)` on `(0, 0.5]` (our bound gives
  `0.25k²(2 − ln k)` there, which is better anyway); (4.70) as an asymptotic statement about `K`;
  the Legendre relation (4.72); Brent–Salamin; Ex. 4.44.  Design note: this is the certified error
  term for an `AzBigExpFloat` AGM logarithm: with `x ≥ 2^{p/2+2}` the bound `(4/x²)(2 + ln(x/4))` is
  below `2^{−p}`, so the shift `ℓ` in `agmLog (2^ℓ x)` can be chosen from `p` alone (plus the AGM
  iteration bound `agm_log_iterations`).  Lean notes: `integral_Ioi_of_hasDerivAt_of_nonneg'`
  needs `(a := …)` when the `have` has no expected type, else `linarith` on `mem_Ici.mp hx` sees
  metavariables; `rw [Real.sqrt_mul (by positivity) _]` fails on the metavariable — ascribe
  `(by positivity : (0:ℝ) ≤ …)`; `Continuous.inv₀` with a `fun t => …` goal: give the `0 < …` fact
  via `show` first, `positivity` cannot see through the unreduced beta-redex; `continuous_id.pow 2`
  yields `fun x => id x ^ 2`; `Integrable.const_mul` (not dot notation on `IntegrableOn`) for
  `k²/2 · t^{−3}` on `Ioi 1`, with `Real.rpow_neg` + `Real.rpow_natCast` after `show (3:ℝ) = ((3:ℕ):ℝ)`;
  `field_simp` often closes the goal outright — a trailing `ring` then errors; `show … by field_simp`
  may leave `k² + 1 = 1 + k²` — append `; ring`.
* **Deferred-proof sweep (2026-10-17)** — the items marked "not formalized" in this session's
  chunks that are mathematical statements (not cost models or exercises) and need no later MCA
  section.  (a) §4.4.3: the modular splitting is the transposition of the classical one —
  `classical_split_eq_modular_transpose` (`RectangularSplitting.lean`, `Finset.sum_comm`).
  (b) §4.5: the two-sided Stirling bound's upper half `n! ≤ √(2πn)(n/e)^n e^{1/(12n)}` for `n ≥ 1`
  (`factorial_le_stirling_refined`, `StirlingRefinement.lean`): Mathlib's
  `Stirling.log_stirlingSeq_sdiff_hasSum` gives `log s_{n+1} − log s_{n+2} = ∑_k r^{k+1}/(2k+3)`
  with `r = 1/(2n+3)²`; bounding `1/(2k+3) ≤ 1/3` and summing the geometric series gives
  `1/(12(n+1)) − 1/(12(n+2))`, telescoping to `log s_{n+1} − log √π ≤ 1/(12(n+1))` via
  `le_of_tendsto` and `tendsto_stirlingSeq_sqrt_pi`.  (c) §4.5: (4.31)'s error is `Θ(1/N)` —
  `harmonic_sub_log_sub_gamma_ge`: `H_N − ln N − γ ≥ 1/(8(N+1))` for `N ≥ 3`
  (`AsymptoticExamples.lean`; `−ln(1 − x) ≥ x + x²/2 − x³/(1 − x)` from
  `Real.abs_log_sub_add_sum_range_le`, one step `≥ 1/(8m(m+1))`, telescoping, `le_of_tendsto_of_tendsto'`).
  (d) §4.4/§4.5: the error function as an integral — `erf_eq_integral` (`erf x = (2/√π)∫_0^x e^{−u²}`,
  from `integral_gaussian_Ioi` and `integral_Ioi_sub_Ioi'`), `erf_neg`, `erf_zero`; (4.22)
  `hasSum_erf_series` by `intervalIntegral.hasSum_integral_of_dominated_convergence` (bound
  `(x²)^j/j!`, `Real.summable_pow_div_factorial`); (4.23) `hasSum_erf_exp_series`: with
  `c_j = 2^j/(2j+1)‼` (`erfExpCoeff`, `c_{j+1}(2j+3) = 2c_j`) the series `S(x) = ∑ c_j x^{2j+1}`
  is differentiated term by term on a ball (`hasDerivAt_tsum_of_isPreconnected`, bound
  `c_j(2j+1)R^{2j}` summable by the ratio test), satisfies `S' = 1 + 2xS`, so
  `e^{−x²}S(x) − ∫_0^x e^{−u²}` has zero derivative (`is_const_of_deriv_eq_zero`) and vanishes at `0`
  (`ErrorFunctionSeries.lean`).  (e) §4.8.1: (4.70) to first order,
  `abs_ellipticK_sqrt_sub_log_le` (`|K(k') − ln(4/k)| ≤ (k²/4)(2 − ln k)`, `AGMLogBound.lean`); the
  second-order term `−k²/4 + (k²/4)ln(4/k)` of (4.70) is NOT formalized.  (f) §4.8.2: **the Legendre
  relation (4.72) PROVEN** (`LegendreRelation.lean`): `hasDerivAt_ellipticK`/`hasDerivAt_ellipticE`
  by `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` on the interval
  `Ioo (−m) m`, `m = (|k|+1)/2`, with constant bounds `m/√(1−m²)^3`, `m/√(1−m²)`; the identities
  `k ∂E/∂k = E − K` (`mul_ellipticE_deriv`, pointwise `√Δ − 1/√Δ = −k² sin²θ/√Δ`) and
  `k(1−k²) ∂K/∂k = E − (1−k²)K` (`ellipticK_deriv_identity`: `d/dθ [sin θ cos θ/√Δ] =
  (1 − 2sin²θ + k² sin⁴θ)/√Δ³` integrates to `0`, and `k²(1−k²) sin²θ/√Δ³ = √Δ − (1−k²)/√Δ − k² ·
  that derivative`); `legendreL k = E K' + E' K − K K'` has derivative `0` on `(0,1)`
  (`hasDerivAt_legendreL`: chain rule through `k' = √(1−k²)` with `dk'/dk = −k/k'`, then one
  `linear_combination` of the four identities with `k'² = 1 − k²`), is constant by
  `exists_hasDerivAt_eq_slope`, and tends to `π/2` at `0⁺`: `K(k) → π/2` (squeeze with
  `ellipticK_bounds`), `E(k') → 1` (`ellipticE_one`, `|E(k') − 1| ≤ (π/2)k` from
  `√A − √B ≤ √(A − B)` via `Real.abs_le_sqrt`), `K'(k)(E − K) → 0` (`|E − K| ≤ k²K ≤ πk²` and
  `K'(k) ≤ ln(4/k) + (k²/4)(2 − ln k)`, with `tendsto_log_mul_rpow_nhdsGT_zero` for `k² ln k → 0`);
  `tendsto_nhds_unique` finishes.  `legendre_relation_sqrt_half`: `2EK − K² = π/2` at `k = 1/√2`.
  Still not formalized from this session: the Brent–Salamin algorithm's `π` formula (needs `E` in
  terms of the AGM sequence — a Landen transformation for `E`), (4.26) (γ's integral
  representation is not in Mathlib), Euler–Maclaurin and everything resting on it ((4.32),
  (4.34)–(4.36) for `m ≥ 1`, (4.38)), the continued-fraction convergence (4.39)/(4.40), `Y_ν`,
  the analytic radii (4.56)/(4.57)/(4.61), and the `t`-form of (4.67).  Design note: the Legendre
  relation plus Gauss's theorem is the certified basis for a Brent–Salamin `π`; `erf_eq_integral`
  + (4.22)/(4.23) make the erf series branches of Algorithm 4.2 provable against the same `erf`
  as the asymptotic branch.  Lean notes: `HasDerivAt.mul` of a Pi-product `sin * cos` leaves
  `(sin * cos) θ` as an atom for `field_simp`/`ring` — state the product as a lambda; `set D := √…`
  before `field_simp` keeps the square root an atom (otherwise `ring_nf` inside the argument
  produces two spellings); find `linear_combination` cofactors by polynomial division in `D²` and
  `cos²` (the residual that `ring` prints is `P − combination`); `rw [h] at r` with `h : b² = 1 − k²`
  also rewrites inside an integral — `set` the integrals first; `HasDerivAt.comp` has `x` implicit
  here (`hK'.comp k hb'`), its result is `f ∘ g`, so finish with `simp only [Function.comp_apply]`
  and `rw [← hb]` to re-fold the `set` variable; `tendsto_one_div_add_atTop_nhds_zero_nat` needs
  `(𝕜 := ℝ)`; `tendsto_const_nhds.mul` is ambiguous between `Tendsto.mul` and the smul version —
  use `Tendsto.const_mul`/`const_sub`; `Ioo_mem_nhdsGT (h : a < b) : Ioo a b ∈ 𝓝[>] a`;
  `tendsto_log_mul_rpow_nhdsGT_zero` is in the root namespace; `Summable.sum_add_tsum_nat_add'`
  takes the summability of the *shifted* sequence (`(summable_nat_add_iff 1).mpr`); `erfExpCoeff 0`
  needs `norm_num [Nat.doubleFactorial]`; `Even.pow_nonneg (even_two_mul j)` where `positivity`
  fails on `R ^ (2 * j)`.
* **§4.8.4 Second AGM algorithm for the logarithm (2026-10-17).**  States: for large `x`, `q = 1/x`,
  compute `θ₂(q⁴)`, `θ₃(q⁴)` from (4.74)/(4.75) and `ln x = (π/4)/AGM(θ₂²(q⁴), θ₃²(q⁴))` (Sasaki–Kanada
  with `q ↦ q⁴`, avoiding `q^{1/4}`); trade-off between enlarging `x` (squaring / `2^ℓ`) and the
  series cost; stop when `O(q³⁶)` is negligible: `θ₂(q⁴) = 2q + 2q⁹ + 2q²⁵ + O(q⁴⁹)`,
  `θ₃(q⁴) = 1 + 2q⁴ + 2q¹⁶ + O(q³⁶)` (the pasted text reads `2q + q⁹ + q²⁵` and `1 + 2q⁴ + q¹⁶`;
  the exact series have coefficient 2 on every term, which is what is proven); so `x ≥ 2^{n/36}`
  (vs `2^{n/2}`), saving about four AGM iterations; implementation: `AGM(θ₂², θ₃²) =
  AGM(θ₂² + θ₃², 2θ₂θ₃)/2` skips the first square root, two non-scalar products suffice (Ex. 4.45),
  squares for products (§4.12); drawbacks: not self-correcting (full precision throughout, a `log n`
  factor lost against Newton/series), `exp` only via Newton on `ln` (§4.2.5, Ex. 4.6), trigonometric
  functions need complex AGM or Landen for incomplete integrals (larger constants); at best `O(1)`
  iterations saved.  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/SecondAGMLog.lean` (all
  proven): `nome_log` (`q = e^{−πs}` with `s = −ln q/π`), hence `sasaki_kanada'` for every
  `0 < q < 1` and `log_eq_pi_div_four_div_AGM` for `x > 1`; `theta2_pow_four` via
  `Real.pow_rpow_inv_natCast`; `theta2Int_eq_two_mul_tsum` by cancelling `q^{1/4}`; the generic
  tail lemma `tsum_pow_le_of_le` (`e n ≥ M + n ⇒ ∑ q^{e n} ≤ q^M/(1−q)`), `theta3_trunc`,
  `theta2Int_trunc` (split with `Summable.sum_add_tsum_nat_add'`), the concrete
  `theta3_pow_four_trunc`/`theta2_pow_four_trunc` with tails `2q³⁶/(1−q⁴)`, `2q⁴⁹/(1−q⁴)`;
  `inv_pow_le_of_two_rpow_le` (`x ≥ 2^{n/36} ⇒ q³⁶ ≤ 2^{−n}`) and the two `_error_le` bounds;
  `AGM_sq_sq` from `AGM_step` + `AGM_smul`; `sq_add_sq_eq_half_add`, `two_mul_mul_eq_half_sub`.
  Not formalized: the "about four iterations" comparison (heuristic; `agm_log_iterations` gives
  the first algorithm's count, the analogous count for `(θ₂², θ₃²)` would need the ratio
  `θ₂²/θ₃² ≈ 4q²`), the cost trade-off, the drawbacks (prose), Ex. 4.45 beyond its identities,
  §4.12.  Design note: this is the `AzBigExpFloat` `log` plan — argument expansion to `x ≥ 2^{p/36+c}`,
  three terms of each theta series (sparse, exact tails above certify the truncation), the AGM
  started from `(θ₂² + θ₃², 2θ₂θ₃)` without a square root, `π` from Brent–Salamin or a proven
  constant; the error budget is the two tails + the AGM bracket `b_j ≤ AGM ≤ a_j`.  Lean notes:
  `rw [one_div]` rewrites the *outer* `1 / (1/x)^4` first — compute `ln(1/(1/x)^4) = 4 ln x` in a
  separate `have`; `(q^4)^{1/4} = q` is `Real.pow_rpow_inv_natCast hq (by norm_num)` after
  `show (1/4:ℝ) = ((4:ℕ):ℝ)⁻¹`; ℕ inequalities like `(N+1)² + n ≤ (n+N+1)²` defeat `nlinarith` —
  expand with `ring` and use `Nat.le_mul_of_pos_right`; `norm_num [← pow_mul] at h` rearranges a
  conjunction of bounds into `a ≤ b ∧ b ≤ c + d` form — destructure and feed `linarith`.
* **§4.8.5 The complex AGM (2026-10-17).**  States: some asymptotically fastest algorithms need
  complex arithmetic for real results: `arctan x = ℑ ln(1 + ix)` (also `arcsin`, `arccos`),
  `cos x + i sin x = exp(ix)` with the complex `exp` by Newton from the complex `ln` (4.11); the
  AGM/`ln z` theory extends to `z ∉ (−∞, 0]` with the square root of positive real part; complex
  multiplication = 3 real (Karatsuba), complex squaring = 2 real; FFT domain (1 product = 3
  transforms): squaring `2M/3`, complex product `2M` (4 forward + 2 backward), complex square
  `4M/3` (2 + 2); Table 4.1 (real/complex: squaring 0.666/1.333, multiplication 1/2, reciprocal
  1.444/3.444, division 1.666/4.777, square root 1.333/5.333, AGM iteration 2/6.666, log via AGM
  `4 lg n`/`13.333 lg n`), details in §4.12.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ComplexAGM.lean` (all proven): `arctan_eq_im_log` via
  `Complex.log_im`, `Complex.tan_arg`, `Complex.abs_arg_lt_pi_div_two_iff`, `Real.arctan_tan`;
  `arcsin_eq_arctan'`/`arccos_eq_arctan` (Mathlib's `Real.arcsin_eq_arctan`,
  `arccos_eq_pi_div_two_sub_arcsin`); `exp_mul_I_eq` (`Complex.exp_mul_I`);
  `complex_mul_three_products`, `complex_sq_two_products` (`push_cast; ring_nf; rw [I_sq]; ring`);
  `fftCost f b = (f + b)/3` with `fftCost_real_sq/real_mul/complex_mul/complex_sq`.  Not
  formalized: convergence of the complex AGM and the complex `ln` (complex Gauss/Landen theory —
  a large project, only needed if trigonometric functions go through the AGM), the complex Newton
  `exp`, the §4.12 rows of Table 4.1 (reciprocal, division, square root, AGM iteration, log), the
  claim that complex arithmetic is "significantly slower" (cost model).  Design note: Azurite has
  no complex float type; the plan for `sin`/`cos`/`arctan` is real argument reduction + series
  (§4.3–§4.4), so the complex AGM is recorded, not planned.  Lean notes: `rw [← htan]` with
  `htan : tan (arg z) = x` rewrites every `x`, including inside `z` — use `conv_lhs => rw [← htan]`;
  `(1 + ↑x * I).re` is closed by `simp`; `Complex.tan_arg` is stated with `Real.tan`.
* **§4.9 Binary splitting, introduction (2026-10-17).**  States: AGM algorithms for `arctan`,
  `sin`, `cos` have a large constant in `O(M(n) log n)`, so `O((log n)^α M(n))` binary-splitting
  algorithms (`α ≥ 1` depending on the series' convergence and the multiplication algorithm) are
  competitive; the idea: for `x = p/q` with small `p, q`, `|x| ≤ 1/2`,
  `arctan(p/q) ≈ ∑_{j≤n/2} (−1)^j p^{2j+1}/((2j+1) q^{2j+1})` (the paste reads `q^{2k+1}`), an exact
  rational `P/Q` with `log|Q| = O(n log n)` (`exp`: `∼ n/ln n` terms, `log|Q| = O(n)`); divide and
  conquer `P/Q = (P₁Q₂ + P₂Q₁)/(Q₁Q₂)` recursively (useless with quadratic multiplication, the
  balanced products profit from fast multiplication); complexity (4.80)
  `∑_{k=1}^{⌈lg n⌉} 2^k M(2^{−k} n log n) = O((log n)^α M(n))`, `α = 2` in the FFT range, `α ≤ 2` in
  general (Ex. 4.47); precision `n` at the top levels saves a little, still `α = 2`; in practice
  the multiplication algorithm depends on the operand size.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/BinarySplitting.lean` (all proven): `arctanTerm`,
  `hasSum_arctanTerm` (Mathlib has `Real.hasSum_arctan` — the §4.4 note "arctan series not in
  Mathlib" is outdated), `abs_arctan_sub_sum_le` (tail `≤ |x|^{2N+1}/((2N+1)(1−x²))` via
  `norm_tsum_le_tsum_norm` + geometric series), `abs_arctan_sub_sum_le_two_pow` (`|x| ≤ 1/2`, `n/2+1`
  terms, error `≤ 2^{−n}`); `arctanDen q N = q^{2N+1}∏_{j<N}(2j+1)`, `arctanNum` (numerators
  `(−1)^j p^{2j+1} q^{2N−2j} ∏_{i≠j}(2i+1)`), `sum_arctanTerm_div_eq` (`Finset.mul_prod_erase`,
  `field_simp`), `log_arctanDen_le : log Q ≤ (2N+1) log q + N log(2N)` (so `O(n log n)` with
  `N ∼ n/2`), `log_factorial_mul_pow_le(')` for `exp` (`Nat.factorial_le_pow`); `div_add_div_eq`,
  `sum_div_eq_sum_mul_prod_erase_div`; the cost model `quasiLinearCost m = m logb 2 m` with
  `two_pow_mul_quasiLinearCost_div_le` (`2^k M(m/2^k) = m(lg m − k) ≤ M(m)`),
  `binary_splitting_cost_le` (each level `≤ 2 lg n · M(n)` since `lg(n lg n) ≤ 2 lg n` from
  `lg n ≤ n`, i.e. `Nat.lt_two_pow_self`), `clog_le_logb_add_one` (`Nat.pow_pred_clog_lt_self`),
  `binary_splitting_cost` (`≤ 4 (lg n)² M(n)`).  Not formalized: `α ≤ 2` for other multiplication
  models (Ex. 4.47), the top-level precision saving, size-dependent algorithm choice, and the
  recursive algorithm itself (theory first; the identities above are its correctness core).  Design
  note: binary splitting over `AzNat`/`AzInt` is the natural first `arctan`/`exp`-at-rationals
  engine for Azurite (exact integer arithmetic, one final division), and the constants `π` (Machin
  formulas) and `ln 2` fall out of it; the truncation theorems certify the number of terms.  Lean
  notes: `Finset.prod_le_prod` is the ordered-monoid version (one hypothesis) — for `ℝ` use
  `Finset.prod_le_prod₀ (h0) (h1)`; `a / b * c⁻¹ = a / (b * c)` is `rw [← div_eq_mul_inv, div_div]`
  (`ring` expands `(b*c)⁻¹` when `b*c` is a product of sums); `Real.log_pow` leaves `↑(2*N+1)` — `push_cast`
  afterwards; `Nat.lt_two_pow_self` is protected with implicit `n`.
* **§4.9 continued: repeated application, complexity, generalizations (2026-10-17).**  States: for
  `x ∈ (0, 1/4)` take `p/q ≤ x < (p+1)/q`; by (4.17) `tan(arctan x − arctan(p/q)) = (x − p/q)/(1 + px/q)`,
  so `arctan x = arctan(p/q) + arctan δ`, `δ = (qx − p)/(q + px)`, `|δ| < |x − p/q| < 1/q`, repeat on
  `δ`; with about `lg n` rationals `p_i/q_i`, `q_i = 2^{2^i}`, each `arctan(p_i/q_i)` costs
  `O((log n)^α M(n))`, total `O((log n)^{α+1} M(n))`; `0 ≤ p_i < 2^{2^{i−1}}` (`2^{i−1}` bits), value
  `O(2^{−2^{i−1}})`, size `O(2^i)`; `α + 1 ∈ {2, 3}`; small constants, useful to `≥ 10⁶` digits;
  generalization: Chudnovsky bit-burst for linear ODEs (§4.9.2).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ArctanBinarySplitting.lean` (all proven): `arctan_sub_arctan`
  (from `Real.arctan_add` at `−b`), `arctan_eq_arctan_rat_add`, `delta_nonneg_le`, `delta_lt_inv`
  (`δ ≤ x − p/q` since the denominator is `≥ q`; `<` would fail at `p = 0`, where `δ = x`); the
  iteration `bitBurstQ i = 2^{2^{i+1}}` (`Q₀ = 4` matches `x < 1/4`; `Q_{i+1} = Q_i²`),
  `bitBurstRem`/`bitBurstNum` (`p_i = ⌊Q_{i+1} r_i⌋`), `bitBurstRem_bounds` by induction with
  `Int.floor_le`/`Int.lt_floor_add_one`, `bitBurstNum_lt : p_i < Q_i` (the text's
  `p_i < 2^{2^{i−1}} = √q_i`), `bitBurstNum_div_lt`; `arctan_eq_sum_bitBurst` (induction on `L`),
  `arctan_le_self` (`Real.le_tan` at `arctan t`), `arctan_bitBurstRem_lt`,
  `abs_arctan_sub_sum_bitBurst_le` (`n ≤ 2^{L+1}` ⇒ `≤ 2^{−n}`) and `_clog_le` (`L = ⌈lg n⌉` via
  `Nat.le_pow_clog`); `repeated_binary_splitting_cost` (`⌈lg n⌉ · 4(lg n)² M(n) ≤ 8 (lg n)³ M(n)`,
  `α + 1 = 3` in the `m lg m` model).  Not formalized: `α + 1 = 2` for other models, the size
  `O(2^i)` as a bit count (follows from `p_i < Q_i`, `Q_{i+1} = 2^{2^{i+2}}`), the practicality
  remark, §4.9.2.  Design note: this is exactly the `AzBigExpFloat` `arctan` plan for `|x| < 1/4` — `⌈lg p⌉`
  exact binary splittings over `AzInt` with doubling denominators, each certified by
  `abs_arctan_sub_sum_le_two_pow`, plus the exact remainder recurrence; `|x| ≥ 1/4` reduces by
  `arctan x = π/4 + arctan((x−1)/(x+1))` or the halving of §4.3.  Lean notes: `Real.arctan_add`
  needs `x * y < 1` — subtraction is `arctan_add` at `−b` with `Real.arctan_neg`; `ring` proves
  `(a + -b)/(1 - a * -b) = (a - b)/(1 + a*b)` (it normalizes inside the inverse); a `noncomputable def`
  by structural recursion on `ℕ` with `Int.floor` casts works directly, `rfl` gives the unfolding
  lemmas; `Int.floor_nonneg : 0 ≤ ⌊a⌋ ↔ 0 ≤ a`.
* **§4.9.1 A binary splitting algorithm for sin, cos (2026-10-17).**  States: Brent [45, Thm 6.2]
  claims `O(M(n) log² n)` for `exp` and `sin` (proof only for `exp`, `sin` via complex `exp(ix)`);
  Algorithm 4.4 SinCos avoids complex numbers: for `0 < x < 1/2`, `x ≈ ∑_{i=0}^{k} p_i 2^{−2^{i+1}}`,
  `0 ≤ p_i < 2^{2^i}`, `k = ⌈lg n⌉ − 1`; `x_j = ∑_{i≥j}`, `x_{k+1} = 0`, `y_j = p_j 2^{−2^{j+1}}`;
  `(S_{k+1}, C_{k+1}) = (0, 1)`; for `j = k..0`: `sin y_j, cos y_j` by binary splitting,
  `S_j = sin y_j C_{j+1} + cos y_j S_{j+1}`, `C_j = cos y_j C_{j+1} − sin y_j S_{j+1}`; `x_j = y_j + x_{j+1}`
  justifies step 6 by the addition formulae; `y_j` small rational so the powers stay `≤ n` bits;
  same `O(M(n) log² n)` as Brent's `exp`; useful for `tan x` and plane rotations.  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/SinCosBinarySplitting.lean` (all proven): `floor_mul_pow_bounds`
  (`2^m⌊y⌋ ≤ ⌊2^m y⌋ < 2^m(⌊y⌋+1)`), the digits `sinCosDigit x i = ⌊x2^{2^{i+1}}⌋ − 2^{2^i}⌊x2^{2^i}⌋`
  with `sinCosDigit_nonneg/lt`, `sum_sinCosDigit_div` (telescoping `Finset.sum_range_sub`, `⌊2x⌋ = 0`),
  `sub_sum_sinCosDigit_bounds`/`_lt_two_pow` (`n ≤ 2^{k+1}` ⇒ `< 2^{−n}`); `tailSum`, `tailSum_eq_add`,
  `tailSum_top`, `sin_cos_add_step`; `sinCosProd` (the pair `(C_j, S_j)` as `C_j + iS_j`, a product of
  rotations), `sinCosProd_top` (`(0,1)`), `sinCosProd_re/_im` (step 6 exactly), `sinCosProd_exact`
  (`Complex.exp_sum`), `sinCosProd_exact_im/_re` (`S_j = sin x_j`, `C_j = cos x_j`);
  `norm_prod_sub_prod_le` (`‖∏a − ∏b‖ ≤ mε(1+ε)^m`, unimodular `b`, induction with
  `prod_range_succ`), `sinCos_error` (`ε`-accurate `sin y_i, cos y_i` ⇒ outputs within
  `2(k+1)ε(1+2ε)^{k+1}`: the text's "error `O(2^{−n})`" needs `ε = O(2^{−n}/lg n)`, i.e. `lg lg n`
  guard bits — the rotation structure keeps the error additive, a 1-norm argument would give
  `(√2)^k`); `pow_lt_two_pow_of_digit` (`p^N < 2^{2^j N}`).  Not formalized: the cost accounting
  `O(M(n) log² n)`, Brent's theorem, the remarks on `tan`/rotations.  The algorithm itself is
  implemented and proven since 2026-11-13: `sinCosPrecRound` (section "`sinCos`" below).
  Design note: the `AzBigExpFloat` `sin`/`cos` plan for `|x| < 1/2`: `sinCosDigit` blocks from the significand
  (they are literally bit slices of doubling length), exact binary splitting for each `sin y_j, cos y_j`
  over `AzInt` (certified by the §4.4 series bounds), the rotation recurrence in working precision
  `p + lg lg p + c`; `|x| ≥ 1/2` reduces by halving (§4.3) or mod `π/2`.  Lean notes: a floor divided by
  a power elaborates as integer division — ascribe `(⌊…⌋ : ℝ)`; `push_cast` turns `↑(Real.cos y)` into
  `Complex.cos ↑y`, breaking matches with `exp_mul_I_eq` — use `Complex.ofReal_sum` + `sum_mul` instead,
  and `simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]` for real/imaginary
  parts (the unused-simp-arg linter is a warning: keep only what fires); `div_add_div_same` does not
  exist — `← add_div`; `gcongr` leaves `‖a m − b m‖ ≤ ε` side goals in unpredictable order — build the
  `add_le_add (mul_le_mul …) …` term by hand.
* **§4.9.2 The bit-burst algorithm — holonomic functions (2026-10-17).**  States: the previous
  algorithms need functional equations (`tan`, `exp`, `sin` addition); the bit-burst algorithm does
  not and applies to holonomic (D-finite) functions: a linear homogeneous ODE with polynomial
  coefficients, equivalently a linear homogeneous recurrence with polynomial coefficients for the
  Taylor coefficients; closed under `+`, `×`, not `/`; `exp`, `ln`, `sin`, `cos` holonomic, `tan` not;
  hypergeometric (`u_{k+1}/u_k = R(k)`, §4.4) is the order-one case `u_{k+1}Q(k) − u_kP(k) = 0`; much
  more general (Ex. 4.48): hypergeometric term ratios have size `O(log k)`, holonomic ones can be much
  larger.  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/Holonomic.lean` (all proven): on `ℝ`,
  `IsHolonomic f := ∃ r a, (∃ i, a i ≠ 0) ∧ ∀ x, ∑_{i≤r} (a i).eval x · iteratedDeriv i f x = 0` and
  `IsPRecursive u` likewise; `isHolonomic_exp` (`−f + f′ = 0`), `isHolonomic_sin/cos` (`f + f″ = 0`),
  `isHolonomic_log` (`f′ + x f″ = 0` — true at `x = 0` too with Lean's `0⁻¹ = 0`, `Real.deriv_log'`,
  `deriv_inv'`); `RationalRatio.isPRecursive` (order `δ ≥ 1`, coefficients `−P` at `0`, `Q` at `δ`).
  Algebraic theory for a differential field extension `B/A` (Mathlib's `Differential`,
  `DifferentialAlgebra`, derivation `′`): `iterDeriv n b`, `deriv_smul_coeff` (`(c•x)′ = c′•x + c•x′`
  via `Derivation.leibniz` + `deriv_algebraMap`), `span_deriv_closed` (`Submodule.span_induction`),
  `derivSpan A b = span A {b^{(n)}}`, `IsDFinite A b := (derivSpan A b).FG`; **closure**
  `IsDFinite.add` (span of `(a+b)^{(n)}` ≤ `V ⊔ W`, `Submodule.FG.sup`) and `IsDFinite.mul` (≤ `V * W`,
  which is `′`-closed by `Submodule.mul_induction_on` + Leibniz, `Submodule.FG.mul`), with
  `fg_of_le_fg` (over a field via `fg_iff_finiteDimensional`); the ODE characterization:
  `IsDFinite.exists_relation` (`d + 1` derivatives in a `d`-dimensional space are dependent:
  `LinearIndependent.fintype_card_le_finrank`, `not_linearIndependent_iff`) and
  `isDFinite_of_relation` (induction on the order: if the top coefficient vanishes drop it via
  `Fin.sum_univ_castSucc`/`Fin.exists_castSucc_eq`, else `b^{(r)} ∈ span{b^{(i)} : i < r}` which is
  then `′`-closed, so every derivative lies in a span of finitely many).  Not formalized: ODE ⟺
  coefficient recurrence for power series (both notions defined; the bookkeeping is
  `ascPochhammer` index shifting), `tan` not holonomic, closure fails under division (example), the
  `O(log k)` ratio size, Ex. 4.48.  Design note: the D-finite closure theorems are the licence to
  build `AzBigExpFloat` evaluators compositionally (e.g. `exp·sin`, `erf` as holonomic) once a bit-burst
  evaluator exists; the concrete `IsHolonomic` examples give the ODEs an evaluator would consume.
  Lean notes: inside `theorem IsDFinite.mul`, `ha.mul hb` resolves to the theorem *being defined*
  (recursive reference) rather than `Submodule.FG.mul` — write the Mathlib name; `IsDFinite` unfolds
  to `FG` so `ha.sup hb` does find `Submodule.FG.sup`; `variable (A) in def …` for an explicit
  type argument inside a `variable {A}` section; the unused-section-variable linter wants
  `omit [Differential A] [DifferentialAlgebra A B] in` on purely linear-algebraic lemmas;
  `Fin.coe_castSucc` is deprecated for `Fin.val_castSucc`; `if_true`/`if_false` for `ite_true`/`ite_false`;
  `Submodule.span_induction` as `induction hx using Submodule.span_induction with | mem | zero | add | smul`.
* **§4.9.2 Theorem 4.2, the bit-burst algorithm (2026-10-17).**  States: `f` holonomic, no singularity
  on `[A,B] ∋ 0`, `f(0) = 0` ⇒ `f(x)` to `n` bits for `n`-bit `x ∈ (A,B)` in `O(M(n) log³ n)` (sharper:
  Ex. 4.49; `f(0)` may be any `n`-bit-computable value).  Proof: `0 ≤ x < 1`, `x = r₁ + ⋯ + r_k`
  with blocks of 1, 2, 4, … bits, `2^{k−1} ≤ n < 2^k`; `x_i = r₁ + ⋯ + r_i`, `f_i(t) = f(x_i + t)`,
  `f_i^* = f_i − f_i(0)`, telescoping `f(x) = ∑_{i<k} f_i^*(r_{i+1})`; `r_{i+1}` has a `2^i`-bit numerator
  and `0 ≤ r_{i+1} < 2^{1−2^i}`, so `n/2^i + O(log n)` terms; translate the ODE
  `∑ c_j(x_i + t) f_i^{(j)} = 0` (inhomogeneous `E = b` ⇒ `b′E − bF`), coefficient recurrence with
  `O(2^i)`-bit coefficients, `ℓ`-th coefficient size `O(ℓ(2^i + log ℓ)) = O(n log n)`; evaluate the
  partial sums `s_ℓ` via `u_ℓ = (s_ℓ − s_{ℓ−1})/r^ℓ`, order `d+1` recurrence, matrix form
  `S_ℓ = M_ℓ S_{ℓ−1}`, product (4.81) by binary splitting in `O(M(n) log² n)`; example `arctan`:
  `f′(1+t²) = 1`, `(1+x_i²)ℓu_ℓ + 2x_i(ℓ−1)u_{ℓ−1} + (ℓ−2)u_{ℓ−2} = 0`, the `v_ℓ = u_ℓ r^ℓ` and `s_ℓ` forms,
  3×3 matrices.  Formalized in `Azurite/Texts/BrentZimmermann/Chapter4/BitBurst.lean` (all proven; the
  cost claims are not): `blockNum x a b = ⌊x2^b⌋ − 2^{b−a}⌊x2^a⌋` with `0 ≤ · < 2^{b−a}`,
  `bitBlock = blockNum/2^b < 2^{−a}`, `bitBlock_eq_sub`; `burstBlock x i = bitBlock x (2^i−1) (2^{i+1}−1)`
  (`burstBlock_num_lt : < 2^{2^i}`, `burstBlock_lt : < 2·(1/2)^{2^i}`), `sum_burstBlock` (telescoping to
  the `2^k−1`-bit truncation), `sum_burstBlock_eq_self` (`x·2^n ∈ ℤ`, `n ≤ 2^k−1` ⇒ exact);
  `sum_shift_sub`, `eq_sum_shift_sub` (`Finset.sum_range_sub`); `iteratedDeriv_comp_const_add`
  (induction with `iteratedDeriv_succ'`, `deriv_comp_const_add`), `IsHolonomic.comp_const_add`
  (coefficients `c_j.comp (X + C x_i)`, `comp_X_add_C_ne_zero_iff`); `isHolonomic_of_inhomogeneous`
  (hypotheses: all `iteratedDeriv j f` differentiable, top coefficient `c_m ≠ 0`, `b ≠ 0`; the derivative
  of the relation by `HasDerivAt.sum` + `Polynomial.hasDerivAt`, uniqueness, new coefficients
  `b′c_j − b c_j′ − b c_{j−1}` built with `Fin.snoc`/`Fin.cons`, top coefficient `−b c_m`);
  `isHolonomic_arctan` (`(1+t²)f″ + 2tf′ = 0`); `arctan_shift_coeff_recurrence` for a formal power
  series `g` with `g′·(C(1+c²) + C(2c)X + X²) = 1` (coefficient `ℓ+1` of both sides;
  `PowerSeries.coeff_derivative`, `coeff_mul_X_pow'`), `arctan_v_recurrence` (`× r^{ℓ+2}`),
  `arctan_s_recurrence` (`s_{ℓ+1} = s_ℓ + v_{ℓ+1}`), `arctanStepMatrix` + `arctan_step_matrix_eq`
  (`S_{ℓ+3} = M_{ℓ+3} S_{ℓ+2}`), `matProd`/`vec_eq_matProd_mulVec` (4.81).  Not formalized: the
  `O(M(n) log³ n)`/`O(M(n) log² n)` costs, the term count `n/2^i + O(log n)` (needs coefficient bounds
  for the translated series), the size estimate `O(ℓ(2^i + log ℓ))`, the general ODE → recurrence
  translation (§4.12; done for the example), the "no singularities" hypothesis (our `IsHolonomic` on
  `ℝ` is global and the translated recurrence is a formal identity), Ex. 4.49, the algorithm.  Design
  note: for `AzBigExpFloat`, Theorem 4.2 is the blueprint for a *generic* evaluator — an ODE (as `IsHolonomic`
  data) + bit-burst blocks + exact `AzInt` matrix products; `arctan` is the worked instance and
  `arctan_step_matrix_eq` is the exact 3×3 step a Lean implementation would iterate.  Lean notes:
  `HasDerivAt.sum` yields `HasDerivAt (∑ i, A i) …` with a Pi-sum of functions — not syntactically
  `fun y => ∑ A i y`; convert with `congr_of_eventuallyEq` and `Finset.sum_apply` (explicit arguments,
  the mvars do not unify through the beta-redex); `Polynomial.hasDerivAt (p) (x)` takes `p` explicitly;
  `open scoped PowerSeries in` must precede the docstring; with both `Polynomial` and `PowerSeries`
  open, `C`/`X`/`coeff` are ambiguous — qualify; `if_pos`/`if_neg` are deprecated for
  `ite_eq_left`/`ite_eq_right`; `push_cast` normalizes `ℓ + 1 − 2` to `ℓ − 1` (a later `show` rewrite then
  fails); a `rw [show 2^k − 1 = n + (2^k−1−n) …]` also rewrites inside `2^k − 1 − n` — introduce `p` with
  `obtain ⟨p, hp⟩`; `conv_rhs => rw [hk]` to rewrite an exponent on one side only; `Matrix.dotProduct` is
  now `dotProduct`; `arctanStepMatrix c r ℓ.mulVec` parses as `ℓ.mulVec` — parenthesize.
* **§4.10 Contour integration (2026-10-17).**  States: with complex arithmetic available, `f`
  holomorphic on `|z| < R`, `R > 1`, `f = ∑ a_j z^j` (4.82), Cauchy `a_j = (2πi)⁻¹∮_{|z|=1} f(z)z^{−j−1}dz`
  (4.83), approximated by `S_{j,k} = (1/k)∑_{m<k} f(e^{2πim/k})e^{−2πijm/k}` (4.84); for `j < k`,
  `S_{j,k} − a_j = (2πi)⁻¹∮_{C'} f(z)/((z^k−1)z^{j+1}) = a_{j+k} + a_{j+2k} + ⋯` (4.85, Ex. 4.50), so
  `|S_{j,k} − a_j| = O((R−δ)^{−(j+k)})`; for `f = z/(e^z−1) + z/2` (4.86), `a_{2j} = B_{2j}/(2j)!`,
  `R = 2π`, (4.87) and `B_{2j}` with relative error `O((2π)^{−k})` from `k` evaluations; cancellation
  ⇒ `O(j)` guard digits (`j = O(n)`); time `O(jnM(n))`, space `O(n)` (vs `Θ(jn)` for §4.7.2's
  recurrence), useful when all `B_{2i}` are consumed on the fly as in (4.38).  Formalized in
  `Azurite/Texts/BrentZimmermann/Chapter4/ContourIntegration.lean` (all proven): `hasSum_cauchy_coeff`
  ((4.83) for `f` differentiable on the closed unit disc: `f z = ∑_j ((2πi)⁻¹∮ f w/w^{j+1}) z^j`,
  from `DifferentiableOn.hasFPowerSeriesOnBall`, `HasFPowerSeriesOnBall.hasSum`,
  `cauchyPowerSeries_apply`, `circleIntegral.integral_const_mul`); `aliasSum a j k` with
  `f(ζ^m) := ∑' a_l (ζ^m)^l` and the weight `ζ⁻¹^{jm}`; `sum_zpow_primitiveRoot`
  (`∑_{m<k}(ζ^d)^m = k·[k ∣ d]`, `IsPrimitiveRoot.zpow_eq_one_iff_dvd`, `geom_sum_eq`);
  `aliasSum_eq_tsum` (interchange `Summable.tsum_finsetSum`, orthogonality, reindexing by
  `Function.Injective.tsum_eq` with `m ↦ j + mk`, using `j < k` for the support), `aliasSum_sub_eq`
  (4.85), `norm_aliasSum_sub_le` (`‖a_l‖ ≤ Cr^l` ⇒ `‖S − a_j‖ ≤ Cr^{j+k}/(1−r^k)`);
  `bernoulliCoeff l := coeff l scaledBernoulliPowerSeries` (`bernoulliCoeff_eq : = B_l/l!` for
  `l ≠ 1` via `bernoulli_eq_zero_of_odd`), `norm_bernoulliCoeff_le` (`≤ (π²/3)(2π)^{−l}` from
  `abs_scaledBernoulli_le`), `bernoulli_aliasSum_sub_eq` (4.87), `two_mul_le_norm_scaledBernoulli`
  (`‖B_{2j}/(2j)!‖ ≥ 2(2π)^{−2j}`), `norm_bernoulli_aliasSum_sub_le` (relative error
  `≤ (π²/6)(2π)^{−k}/(1−(2π)^{−k})`).  Not formalized: the contour form of (4.85) (Ex. 4.50), the
  identification of `z/(e^z−1) + z/2` with its series on `|z| < 2π` (radius `2π`: the formal series
  is used), the guard-digit remark, time/space costs, other quadratures (§4.12).  Design note:
  Azurite has no complex floats; the aliasing identity is nonetheless usable with real arithmetic
  for the *even* Bernoulli coefficients (the `k`-point sums pair conjugate roots), but §4.7.2's exact
  rational recurrence (tangent numbers, `AzRat`) is the planned Bernoulli source — this section
  stays recorded.  Lean notes: `π` without `open Real` is auto-bound as a variable (`π : ℂ`
  appeared silently — autoImplicit); `((1:ℝ≥0):ℝ)` in `closedBall`/`C(0, ↑1)` must be normalized
  with `NNReal.coe_one` before `convert`; `HasFPowerSeriesOnBall.hasSum` wants `y ∈ Metric.eball 0 r`
  (`edist_dist`, `ENNReal.ofReal_lt_ofReal_iff`); in a product with a `zpow` factor the other `^`
  exponents get coerced to `ℤ` — write the negative power as `ζ⁻¹ ^ (j*m)` and convert inside the
  proof with `inv_zpow`, `← zpow_natCast`, `← zpow_mul`, `← zpow_add₀`; `Summable.tsum_finsetSum`
  is the `tsum`/finite-sum interchange (generated by `to_additive` from `Multipliable.tprod_finsetProd`
  — grep for the multiplicative name); `Function.Injective.tsum_eq (hg) (hf : support f ⊆ range g)`
  reindexes a sum over an arithmetic progression; `ring_nf` can normalize bound variables in two
  `tsum`s differently — prefer `ring` when the atoms already match.

## MCA Chapter 4 exercises

Answers to the exercises of Brent–Zimmermann Chapter 4, one bullet each (user instruction
2026-10-17: proofs and/or prose, so the answer can be looked up here).  Formal content lives in
`Azurite/Texts/BrentZimmermann/Chapter4/Exercises.lean`.

* **Exercise 4.1** (`ln A` for a formal power series `A = ∑ a_j x^j`, `a₀ = 1`, with error
  `O(xⁿ)` in time `O(M(n))`; hint `(ln A)′ = A′/A`; and whether the same holds for `n`-bit numbers
  with `x = 1/2`).  **Answer.**  Define `ln A := ∫ A′/A` (the formal integral of §4.2.4 applied to
  `A′ · A⁻¹`); it is the unique series with constant term `0` and derivative `A′/A`
  (`logSeries`, `derivative_logSeries`, `logSeries_unique`; sanity checks `logSeries_exp : ln(exp x)
  = x`, `logSeries_mul : ln(AB) = ln A + ln B`).  *Algorithm modulo `xⁿ`*: (1) `A′` — `O(n)`
  coefficient operations; (2) `B := 1/A mod xⁿ` by Newton's iteration `x_{j+1} = x_j + x_j(1 − x_j A)`
  (§4.2.4, `ringReciprocalSeq`, error of order `2^j`), doubling the precision `1, 2, 4, …, n`, each
  step one or two products at the current precision; (3) `C := A′B mod xⁿ` — one product `M(n)`;
  (4) `ln A := ∫ C` — `n` divisions by `j + 1`, `O(n)`.  Correctness of working modulo `xⁿ`
  throughout: `X_pow_dvd_logSeries_sub` — if `A ≡ B (mod x^{n+1})` then `ln A ≡ ln B (mod x^{n+1})`
  (the numerator `A′B − AB′` of `A′/A − B′/B` is divisible by `xⁿ`, and integration raises the
  order by one, `X_pow_dvd_integral`), so only `A mod xⁿ` matters and the truncated reciprocal
  and product lose nothing.  *Cost*: the "reasonable smoothness condition" is `M(2m) ≥ 2M(m)`
  (equivalently `M(m)/m` nondecreasing); then `∑_{k<L} M(2^k) ≤ M(2^L)` (`sum_cost_le`, by
  induction: `S_L + M(2^L) ≤ 2M(2^L) ≤ M(2^{L+1})`), so Newton costs `O(M(n))`, and the total is
  `O(M(n)) + O(n) = O(M(n))`.  (Alternative: Newton for `exp` applied to `ln`, §4.2.4/§4.2.5,
  same bound.)  *The numerical question*: **no** such transfer is known.  Substituting `x = 1/2`
  turns the series into a number and the coefficient-wise steps lose their meaning: the integration
  `c_j ↦ c_j/(j+1)` is not a ring operation on the number (carries mix the "coefficients"), and
  `A′` is likewise meaningless; what survives is only the identity `(ln y)′ = 1/y` as a real
  function.  For an `n`-bit real the best known bounds are `O(M(n) log n)`, via the AGM (§4.8.2,
  our `agmLog`/`log_eq_pi_div_four_div_AGM` + `agm_log_iterations`) or Newton on `exp` with the
  series/bit-burst evaluation (§4.4, §4.9.2); no `O(M(n))` algorithm for `ln` of a number is known,
  in contrast to the formal case, which is a genuine difference between power series and numbers.
* **Exercise 4.2** (Schönhage, Schost: `1/s(x) mod xⁿ` by an odd–even scheme, §1.3.5, and its
  complexity in the FFT range).  **Answer.**  *Identity*: `s(x)s(−x)` is an even series (the odd
  coefficients `∑_{i+k odd} a_i a_k (−1)^k` cancel in pairs `(i,k) ↔ (k,i)`, `coeff_odd_mul_rescale_neg_one`),
  so `s(x)s(−x) = t(x²)` with `t_j = [x^{2j}] s(x)s(−x)` (`oddEvenT`, `mul_rescale_neg_one_eq_expand`),
  `t₀ = a₀² ≠ 0`, and `1/s(x) = s(−x) · (1/t)(x²)` (`inv_eq_rescale_mul_expand_inv`).  *Algorithm*
  `OddEvenRecip(s, n)`: (1) if `n = 1` return `1/a₀`; (2) `t := ` even part of `s(x)s(−x) mod xⁿ`
  (`⌈n/2⌉` coefficients); (3) `u := OddEvenRecip(t, ⌈n/2⌉)`; (4) return `s(−x) · u(x²) mod xⁿ`.
  Correctness of the truncations: `u ≡ 1/t (mod x^m)` ⇒ `s(−x)u(x²) ≡ 1/s (mod x^{2m})`
  (`X_pow_dvd_inv_sub_oddEven`), so with `m = ⌈n/2⌉` the result is `1/s mod xⁿ`.  The scheme is
  the §1.3.5 odd–even trick (`s(x) = s_e(x²) + x s_o(x²)`) applied to division: it halves the
  *size* instead of doubling the *precision* as Newton does, and needs no starting approximation.
  *Complexity in the FFT model* (§4.8.5: one product of two `n`-term series = three transforms of
  length `2n`, each `M(n)/3`; a transform of half length costs `M(n)/6`): per level, one forward
  transform of `s` (`M(n)/3`; the transform of `s(−x)` is the same list of values permuted — `s(−ω^k)
  = s(ω^{k+n})` for a `2n`-th root of unity — so free), one pointwise product, one *half-length*
  inverse transform for the even part `t` (the even coefficients of a convolution come from the
  averages `(P_k + P_{k+n})/2`, `M(n)/6`), the recursive call, one half-length forward transform
  of `u(x²)` (its values at the `2n`-th roots repeat those of `u` at the `n`-th roots, `M(n)/6`),
  the pointwise product with the stored transform of `s(−x)`, and one full inverse transform
  (`M(n)/3`): `T(n) ≤ T(n/2) + M(n)`, hence `T(n) ≤ T(1) + 2M(n)` when `M(2m) ≥ 2M(m)`
  (`cost_recurrence_le` with `c = 1`); i.e. about `2M(n)`, the same order as Newton's reciprocal
  and without the self-correction requirement.  MCA's Table 4.1 lists `1.444 M(n)` for the
  reciprocal in the FFT range; the extra saving over our `2M(n)` (reusing transforms across levels,
  a cheaper bottom of the recursion, wrapped transforms) is the §4.12 material we do not have —
  what is recorded here is the scheme and the `≤ 2M(n)` analysis.  Formal content:
  `Exercises.lean`, section `Exercise42`.
* **Exercise 4.3** (`g(h(x)) = x`, `y_j = h(x_j)`: show that `x_{j+1} = x_j + ∑_{m=1}^{k−1} (y − y_j)^m
  g^{(m)}(y_j)/m!` is a `k`-th order iteration converging to `x = g(y)`; generalize (4.16)).
  **Answer.**  Since `g(h(x_j)) = x_j`, the right-hand side is the degree-`(k−1)` Taylor polynomial of
  `g` at `y_j`, evaluated at `y` (its constant term `g(y_j)` *is* `x_j`; `taylorInverseStep_eq_taylor`).
  Taylor's theorem with Lagrange remainder gives `g(y) − x_{j+1} = g^{(k)}(ξ)(y − y_j)^k/k!` for some
  `ξ` strictly between `y_j` and `y` (`taylorInverseStep_sub`, from Mathlib's
  `taylor_mean_remainder_lagrange_iteratedDeriv`), so with `|g^{(k)}| ≤ M` there,
  `|x − x_{j+1}| ≤ M|y − y_j|^k/k!` (`abs_sub_taylorInverseStep_le`; the degenerate case `y_j = y`
  gives `x_{j+1} = x_j = x`).  Since `y − y_j = h(x) − h(x_j)`, if `h` is Lipschitz with constant `L`
  (e.g. `|h′| ≤ L`), `|x − x_{j+1}| ≤ (M L^k/k!)\,|x − x_j|^k` (`taylorInverseStep_order`): the
  iteration has order `k`.  For `k = 2` this is Newton's method (`x_{j+1} = x_j + (y − y_j)g′(y_j)`,
  §4.2.5 with `g′(y_j) = 1/h′(x_j)`), for `k = 3` the cubic iteration of §4.2.6 whose error
  derivation is (4.16) — the exercise replaces the explicit expansion there by the general
  Lagrange remainder.  *Convergence* ("suitable conditions"): the smoothness of `g` near `y`, the
  Lipschitz bound on `h` near `x`, and a starting point close enough that `C|x₀ − x|^{k−1} ≤ 1/2`
  with `C = ML^k/k!`; then `e_{j+1} ≤ C e_j^k ≤ (1/2) e_j`, so `|x_j − x| ≤ |x₀ − x|/2^j → 0`
  (`iterate_le_of_order`, by induction; the iterates stay in the region where the bounds hold
  because the error is decreasing), and in fact `e_{j+1} ≤ C e_j^k` is the `k`-th order statement.
  Formal content: `Exercises.lean`, section `Exercise43`.
* **Exercise 4.4** (a Horner-like algorithm evaluating `∑_{j≤k} a_j x^j` in the *forward*
  direction, deciding dynamically where to stop; `|a_j|` monotonic decreasing, `|x| < 1/2`; hint
  `y = 1/x`).  **Answer.**  Horner's rule proper runs from the top coefficient down
  (`s ← s·x + a_j`) and so needs `k` in advance.  With `y = 1/x` run Horner in `y` from the bottom
  up: `T₀ = a₀`, `T_{j+1} = T_j·y + a_{j+1}`, so that `T_j = ∑_{i≤j} a_i y^{j−i}` and the partial sum
  is `S_j = ∑_{i≤j} a_i x^i = x^j T_j` (`forwardHorner`, `forwardHorner_eq_sum`,
  `sum_eq_pow_mul_forwardHorner`): one multiplication and one addition per coefficient, in the
  order the coefficients are produced.  *Stopping*: for decreasing `|a_i|` and `|x| < 1/2` the tail
  is dominated by a geometric series, `|∑_{i>j} a_i x^i| ≤ |a_{j+1}||x|^{j+1}/(1−|x|) ≤
  2|a_{j+1}||x|^{j+1} ≤ |a_j x^j|` — the tail never exceeds the last term added
  (`abs_tsum_sub_sum_le_two_mul`, `abs_tsum_sub_sum_le_term`).  Hence: maintain `z_j = ε|y|^j`
  (`z_{j+1} = z_j·|y|`, one more multiplication) and stop as soon as `|a_j| ≤ z_j`, which is exactly
  `|a_j x^j| ≤ ε` (`stop_criterion_iff`); return `x^j·T_j` (`x^j` by binary powering, `O(log j)`
  products, or carried along).  Then `|∑ a_i x^i − x^j T_j| ≤ ε` (`abs_tsum_sub_forwardHorner_le`).
  *Algorithm* `ForwardHorner(a, x, ε)`: `y ← 1/x; T ← a₀; z ← ε; j ← 0; while |a_j| > z: j ← j+1;
  T ← T·y + a_j; z ← z·|y|; return x^j·T`.  Remarks: (i) the test is on the *coefficient* against a
  growing threshold, so no power of `x` is formed in the loop; (ii) compared with the plain forward
  recurrence `t_j = t_{j−1}x`, `S += t_j` (§4.4, stop when `|t_j| < ε`) the cost per term is the
  same (two products, one addition), but all coefficients enter through additions to `T` whose
  magnitude grows like `|y|^j` — in floating point the relative error of `T_j` is `O(jε)` as in the
  §4.4 analysis (`roundedSum_sub_le`), and the final `x^j T_j` scales it back; (iii) for a finite
  sum (`a_j = 0` for `j > k`) the loop stops at `j ≤ k` automatically; (iv) the hypothesis
  `|x| < 1/2` is what makes "tail ≤ last term" true — for `1/2 ≤ |x| < 1` the same argument gives
  tail `≤ |a_j x^j|·|x|/(1−|x|)`, i.e. the test must be scaled by `(1−|x|)/|x|`.  Formal content:
  `Exercises.lean`, section `Exercise44`.
* **Exercise 4.5** (`n` bits of `exp x`, `x` of order `2^j`, by repeated doubling (§4.3.1) and the
  naive series: the best reduced argument `x/2^k` in terms of `n` and `j`, for `j ≥ 0` and `j < 0`).
  **Answer.**  Reduce by `k` halvings to `r = x/2^k` of size `2^{j−k} = 2^{−m}`, `m := k − j`; sum
  the series for `exp r` with `d` terms; square `k` times.  *Terms needed*: with `|r| ≤ 2^{−m}`,
  `|exp r − ∑_{i<d} r^i/i!| ≤ 3·2^{−md}/d! ≤ 2^{−n}` as soon as `m·d ≥ n + 2`
  (`exp_series_terms_of_small`, from `abs_exp_sub_sum_le`; the `1/d!` is a further gain, see below),
  so `d ≈ n/m`.  *Cost*: the naive evaluation costs one multiplication per term (`d`) and the
  doublings `k` squarings, all at precision `≈ n` (plus guard bits): `(d + k) M(n) ≈ (n/m + m + j)
  M(n)`.  Minimizing `n/m + m` over `m > 0`: `n/m + m ≥ 2√n` with equality at `m = √n`
  (`doubling_cost_ge`, `doubling_cost_sqrt`, AM–GM).  Hence the **optimal reduced argument is
  `|x|/2^k ≈ 2^{−√n}`**, i.e. `k = j + √n` (rounded), giving `d ≈ √n` terms, `k ≈ j + √n` squarings
  and total cost `≈ (2√n + j) M(n)` — the `O(√n M(n))` of §4.3.1.  *Case `j ≥ 0`*: `k = j + √n`
  doublings, of which the first `j` only bring `x` below `1` and the remaining `√n` are the real
  trade-off.  *Case `j < 0`*: `x` is already small; if `|j| < √n` the same choice `k = j + √n > 0`
  applies (fewer doublings, `√n − |j|`), and if `|j| ≥ √n` no reduction is needed at all (`k = 0`,
  `m = |j| ≥ √n`, `d ≤ n/|j| ≤ √n` terms): the reduced argument is `x` itself.  *Precision loss*:
  each squaring doubles the relative error (§4.3.2, `abs_squareSeq_sub_exp_le`: the final error is
  `≈ 2^k ε + ∑ 2^{k−1−i}θ_i`), so `k = O(√n + j)` guard bits are needed — `O(√n)` for `j = O(√n)`,
  negligible against `n`, but for very large `j` the guard bits `≈ j` and the `j` extra squarings
  dominate, which is why §4.3 reduces `x ≥ 1` by `ln 2` (or `exp(x) = exp(x − ⌊x/ln2⌋ ln 2) 2^{⌊·⌋}`)
  rather than by halving.  *Refinement with `d!`*: the exact condition `2^{−md}·3/d! ≤ 2^{−n}` is
  `md + log₂(d!/3) ≥ n`, i.e. `d(m + log₂ d − 1.44…) ≳ n`; with `d ≈ √n` this shifts the optimum to
  `m ≈ √n − (1/2)log₂ n`, a lower-order correction — the reduced argument stays `2^{−√n(1 + o(1))}`.
  Formal content: `Exercises.lean`, section `Exercise45`.
* **Exercise 4.6** (given `ln x` to `n` bits in time `T(n)` with `n ≪ M(n) = o(T(n))`, compute
  `exp x` to `n` bits in time `∼ T(n)`; smoothness of `T`, `M` assumed).  **Answer.**  Invert `ln`
  by the order-`k` iteration of Exercise 4.3 with `g = exp`, `h = ln` (target `exp x`, so "`y`" is
  `x` and `y_j = ln z_j`).  Because `exp^{(m)} = exp` and `exp(ln z_j) = z_j`, the step collapses to
  `z_{j+1} = z_j · ∑_{m<k} (x − ln z_j)^m/m!` (`expViaLogStep`, `expViaLogStep_eq_taylorInverseStep`):
  one evaluation of `ln` plus a truncated exponential series of the *small* number `x − ln z_j`,
  i.e. `O(k)` multiplications.  *Error*: with `ρ_j = |exp x − z_j|/exp x ≤ 1/2`, Exercise 4.3's
  bound (Lipschitz constant `2/exp x` for `ln` on `[exp x/2, 3exp x/2]`, `abs_log_sub_log_le`, and
  `|exp^{(k)}| ≤ (3/2)exp x` on the relevant interval) gives `ρ_{j+1} ≤ (3·2^{k−1}/k!) ρ_j^k`
  (`expViaLogStep_relative_error`): a `k`-th order iteration, so the precision is multiplied by
  about `k` per step (`−log₂ ρ_{j+1} ≥ k(−log₂ ρ_j) − log₂(3·2^{k−1}/k!)`, and `2^{k−1}/k! < 1` for
  `k ≥ 4`).  *Why Newton alone gives only `∼ 2T(n)`*: with `k = 2` the precisions `n, n/2, n/4, …`
  cost `∑ T(n/2^i) ≈ T(n)(1 + 1/2 + ⋯) = 2T(n)` when `T` is linear, and more precisely
  `≤ T(n)·k/(k−1)` for the factor-`k` schedule under the smoothness `k·T(m/k) ≤ T(m)`
  (`geometric_cost_le`; this holds when `T(m)/m` is nondecreasing).  *The `∼ T(n)` algorithm*: run
  the order-`k` iteration at precisions `n, n/k, n/k², …` down to a constant, starting from a
  double-precision `exp`; the `ln` evaluations cost `≤ T(n)·k/(k−1) = T(n)(1 + 1/(k−1))`, and the
  series steps cost `O(k) M(n_i)` each, in total `O(k M(n))` (same geometric sum).  Choose
  `k = k(n) → ∞` so slowly that `k·M(n) = o(T(n))` — possible because `M(n) = o(T(n))`, e.g.
  `k = ⌊(T(n)/M(n))^{1/2}⌋`; then the total is `T(n)(1 + 1/(k−1)) + o(T(n)) = T(n)(1 + o(1)) ∼ T(n)`.
  The hypothesis `n ≪ M(n)` makes the `O(n)`-bit bookkeeping (truncations, additions) negligible,
  and the smoothness conditions are those used above (`T(m)/m` nondecreasing, the same for `M`).
  Remark: this is exactly the §4.8.4 recipe "`exp` by Newton's method from the complex/real AGM
  logarithm" — with the AGM, `T(n) = O(M(n) log n)`, so `k ≈ √(log n)` already gives `∼ T(n)`.
  Formal content: `Exercises.lean`, section `Exercise46`.
* **Exercise 4.7** (`exp x = exp(x/2^k)^{2^k}`, `x` of order unity, `k` reduction steps: show that
  about `k` bits of precision are lost, so about `k` guard bits are needed).  **Answer.**  Write the
  computed value of the reduced exponential as `exp(x/2^k)(1 + ε)`, `|ε| ≲ 2^{−p}` at working
  precision `p` (series truncation + rounding).  Squaring is *exact* in relative error:
  `(e(1+ε))^2 = e^2(1+ε)^2`, so after `k` squarings the relative error is `(1+ε)^{2^k} − 1`.
  Bernoulli's inequality gives `(1+ε)^{2^k} − 1 ≥ 2^k ε` (`two_pow_mul_le_one_add_pow_sub_one`),
  and conversely `(1+ε)^{2^k} − 1 ≤ e^{2^k ε} − 1 ≤ 2·2^k ε` while `2^k ε ≤ 1`
  (`one_add_pow_sub_one_le_two_mul`): the relative error is multiplied by a factor between `2^k`
  and `2^{k+1}`, i.e. `log₂(1/error)` drops by at least `k` (`logb_one_add_pow_sub_one_ge`:
  `log₂((1+ε)^{2^k} − 1) ≥ k + log₂ ε`) and at most `k + 1` bits — "about `k` bits are lost".  The
  rounding of the squarings themselves adds the same amount: with relative perturbations `θ_i` at
  squaring `i`, §4.3.1's `abs_squareSeq_sub_exp_le` gives the final relative error
  `≤ 2(2^k|ε| + ∑_{i<k} 2^{k−1−i}|θ_i|) ≤ 2(2^k + 2^k − 1)·2^{−p} < 2^{k+2−p}` — the first squaring's
  rounding is amplified `2^{k−1}` times, the last one not at all, and the sum is again `≈ 2^k 2^{−p}`.
  Hence to deliver `n` correct bits one must work with `p ≈ n + k + O(1)` bits: about `k` guard
  bits (the `x` of order unity matters only in that `exp x` itself is of order unity, so relative
  and absolute error agree up to a constant; for `x ≈ 2^j` the same count holds for the relative
  error, cf. Exercise 4.5).  With the optimal `k ≈ √n` of Exercise 4.5 this is `O(√n)` guard bits —
  negligible against `n`, but not against the `O(lg n)` guard bits of the series itself (§4.4).
  Formal content: `Exercises.lean`, section `Exercise47`.
* **Exercise 4.8** (the loss of Exercise 4.7 is avoided with `expm1 x = exp x − 1 = ∑_{j≥1} x^j/j!`
  and its doubling formula `expm1(2x) = expm1 x (2 + expm1 x)`).  **Answer.**  Two effects.
  (1) *Cancellation at the start*: for the reduced argument `r = x/2^k` the series for `exp r` is
  `1 + r + ⋯`, and forming `exp r − 1` from a rounded `exp r` costs the `k` leading bits (absolute
  error `ρ exp r` on a quantity of size `r ≈ 2^{−k}`, §4.3.3's `expm1_of_exp_perturbed`); summing
  the series for `expm1 r` directly (no constant term) keeps the *relative* error at `2^{−p}`.
  (2) *No amplification by the doublings*: writing the computed value as `expm1 r (1 + ε)`, one
  step gives `expm1 (2r)(1 + ε′)` with `ε′ = ε(2(e+1) + eε)/(e+2)`, `e = expm1 r` (§4.3.3's
  `expm1_two_mul_perturbed`), and for `r ≥ 0`, `|ε| ≤ 1`: `|ε′| ≤ |ε|(1 + e)`
  (`abs_expm1_relError_step_le`; the §4.3.3 bound `2|ε| + ε²` is the crude version, the true factor
  is `1 + e/(e+2)·(…) ≈ 1 + e/2`).  Since `e_i = expm1(r 2^i) ≈ x/2^{k−i}` is tiny in the early steps
  and only `≈ expm1 x` at the end, the `k` factors multiply to
  `∏_{i<k}(1 + e_i) ≤ exp(∑ e_i) ≤ exp(x eˣ)` (`prod_one_add_le_exp_sum`, `sum_expm1_two_pow_le`,
  using `expm1 y ≤ y e^y` and `∑ r 2^i ≤ x`): for `x` of order unity a *constant* — e.g. `≤ e^e ≈ 15`
  for `x ≤ 1`, i.e. at most four bits — independent of `k`, against the `2^k` of Exercise 4.7
  (`expm1DoublingSeq_relError`: relative error after `k` exact doublings `≤ |ε| ∏(1 + e_i)`).  The
  reason is structural: squaring `e^x(1+ε)` doubles `ε` because the relative error of a square is
  twice that of its base, whereas `expm1(2y) = e(2 + e)` is *linear* in `e` to first order
  (`2e + e²`), so the relative error passes through essentially unchanged while `e ≪ 1`.  The
  rounding errors `θ_i` of the doubling steps are then also not amplified (each enters with factor
  `∏_{i'>i}(1 + e_{i'}) = O(1)`), so the working precision is `n + O(1)` bits instead of `n + k`.
  Finally `exp x = 1 + expm1 x` with a single addition.  (For `x < 0` use `expm1 x = −expm1(−x)/
  (1 + expm1(−x))`, or `exp x = 1/exp(−x)`, §4.4.)  Formal content: `Exercises.lean`, section
  `Exercise48`.
* **Exercise 4.9** (`log1p` reduction formula). **Answer.** For `x > −1` put `s = √(1+x) > 0`;
  then `x/(1+s) = (s² − 1)/(s + 1) = s − 1`, so `1 + x/(1+s) = s` and
  `2 log1p(x/(1+s)) = 2 ln s = ln s² = ln(1+x) = log1p x` (`log1p_reduction`,
  `div_one_add_sqrt_eq`). Why `log1p`: for tiny `x` (say `|x| < 2^{−n/2}`) the sum `1 + x` is
  rounded to `n` bits before `ln` sees it, so `ln(1+x) = x − x²/2 + …` carries only the bits of
  `x` that survived the rounding, a loss of `−log₂|x|` bits (`relError_sub_one`: perturbing
  `y = 1 + x` by relative `ε` perturbs `y − 1` by relative `ε·y/(y−1)`). Argument reduction for
  `ln` has the same defect: `ln y = 2 ln √y` drives `y → 1`, and anything that then forms
  `√y − 1` (series in `y − 1`, or the AGM input `4/√y`'s complement) cancels. With `log1p` the
  reduction `x ↦ x/(1 + √(1+x)) = √(1+x) − 1` is computed as a *division* with no subtraction:
  the new argument is ≈ `x/2` (`sqrt_sub_one_le_half`), is obtained to full relative precision,
  and the map does not amplify relative errors (`reduced_relError_le`, condition number
  `(1+s)/(2s) ≤ 1` for `x ≥ 0`). After `k` steps the argument is ≈ `x/2^k` and the
  reconstruction `2^k · log1p(r)` is an exact scaling, so (unlike Exercise 4.7's repeated
  squaring) nothing is lost on the way back. Cost: each `expm1` reduction is a halving (free),
  each `log1p` reduction needs a square root of an `n`-bit number, ≈ `O(M(n))`, so `k`
  reductions cost `O(k M(n))` versus `O(k n)`.
* **Exercise 4.10** (`sinh` from one `expm1`). **Answer.** Let `u = expm1 |x| ≥ 0`, so
  `e^{|x|} = 1 + u` and `e^{−|x|} = 1/(1+u)`. Then
  `sinh |x| = ((1+u) − 1/(1+u))/2 = u(2+u)/(2(1+u)) = (u + u/(1+u))/2`, and
  `sinh x = sign(x) · sinh |x|` (`sinh_eq_sinhExpm1`, `sinhExpm1_eq`, `sinh_eq_sign_mul_sinh_abs`).
  Cost beyond the one `expm1`: one division, two additions, one halving (and a sign flip).
  Stability: every intermediate quantity is nonnegative and the only subtraction, the `−1` hidden
  in `expm1`, is done inside `expm1` without cancellation, so for `|x|` small the result
  `≈ u ≈ |x|` keeps full relative precision; the map `u ↦ u(2+u)/(2(1+u))` has condition number
  `1 − u/((1+u)(2+u)) ≤ 1`, so relative errors in `u` are not amplified
  (`sinhExpm1_relError_le`). Taking `|x|` matters: for `x ≪ 0` we would have `u ≈ −1` and
  `1 + u = e^x` would be formed with cancellation. Compared with (4.20),
  `sinh x = (expm1 x − expm1(−x))/2`, which is also cancellation-free but needs two `expm1`
  evaluations, this uses one. `cosh x = 1 + u²/(2(1+u))` comes from the same `u`
  (`cosh_eq_expm1`).
* **Exercise 4.11** (White: `exp` via `sinh`). **Answer.** `cosh² − sinh² = 1` and `cosh > 0`
  give `cosh x = √(1 + sinh² x)`, so `exp x = sinh x + cosh x = sinh x + √(1 + sinh² x)`
  (`exp_eq_sinh_add_sqrt`). The odd part of the exponential series is
  `sinh x = ∑_{k≥0} x^{2k+1}/(2k+1)! = x ∑_k (x²)^k/(2k+1)!` (`hasSum_sinh_series`,
  `hasSum_sinh_series'`): a series in `x²` with the same convergence rate as the full series, so
  about half the terms (and half the multiplications, after one squaring) for the price of one
  square root, which is `O(M(n))`, i.e. a constant number of terms' worth of work. Negative
  arguments: for `x < 0`, `sinh x < 0` and `sinh x + √(1 + sinh² x) = 1/(|sinh x| + √(1 + sinh² x))`
  is a difference of nearly equal numbers (`sqrt_sub_eq_inv`), losing about `−2x/ln 2` bits for
  `x ≪ 0`; so compute with `|x|` and invert: `exp x = 1/(sinh |x| + √(1 + sinh² |x|))`
  (`exp_eq_inv_sinh_abs_add_sqrt`), where every term is nonnegative and the map
  `s ↦ s + √(1 + s²)` has relative condition number `s/√(1 + s²) ≤ 1`
  (`sinh_add_sqrt_relError_le`). Other functions: the same trick works whenever the even and odd
  parts `f_e, f_o` of `f` are related algebraically. `cos x = √(1 − sin² x)` on `[−π/2, π/2]`
  (Mathlib `Real.cos_eq_sqrt_one_sub_sin_sq`; use `cos x = 1 − 2 sin²(x/2)` to avoid the loss near
  `|x| = π/2`), so `exp(ix) = cos x + i sin x` needs only the `sin` series; likewise
  `exp x = (1 + tanh(x/2))/(1 − tanh(x/2))` (`exp_eq_tanh_half`) uses only the odd function
  `tanh`, whose (Bernoulli-number) series is however less convenient than `sinh`'s;
  `cosh x = 1 + 2 sinh²(x/2)` and `ln(1+x)`/`artanh` via `artanh y = ½ ln((1+y)/(1−y))`, whose
  series `∑ y^{2k+1}/(2k+1)` is again odd (§4.4.2's `(1+x)/(1−x)` reduction), are the same
  idea.
* **Exercise 4.12** (precise non-scalar counts for §4.4.3). **Answer.** Count non-scalar products
  by writing both algorithms in a small cost-counting monad (`Counted`: a value plus the numbers
  of general products and of squarings; scalar products and additions are free) and reading the
  cost off the computation. *Classical* (`d = jk`, `y = x^k`): the table `x², …, x^k` costs
  `k − 1` products, of which the `⌊k/2⌋` even powers are squarings and `⌈k/2⌉ − 1` are general
  products; the inner polynomials are scalar; Horner in `y` over the `j` inner values costs
  `j − 1` general products (the top coefficient is multiplied directly). Total `j + k − 2`
  (`classicalEvalC_total`, `classicalEvalC_mul`, `classicalEvalC_sq`). *Modular* (`y = x^j`):
  `y` by binary powering costs `⌊log₂ j⌋` squarings and `popcount(j) − 1` general products, i.e.
  `ℓ(j) = ⌊log₂ j⌋ + popcount(j) − 1` in all (`binPowC_sq`, `binPowC_mul`), never more than the
  `j − 1` of repeated multiplication (`log_add_digits_sum_le`) and at most `2⌊log₂ j⌋`
  (`digits_sum_le_log_add_one`); the table `y², …, y^{k−1}` costs `k − 2` (`⌊(k−1)/2⌋` squarings,
  `⌈(k−1)/2⌉ − 1` products); the row sums are scalar; Horner in `x` over the `j` rows costs `j − 1`.
  Total `j + k − 3 + ℓ(j)` (`modularEvalC_total`), i.e. `ℓ(j) − 1 = O(log d)` more than classical,
  which is the "almost the same" of §4.4.3; with naive powering of `x^j` it would be
  `2j + k − 4 = modularNonscalar j k` (`modularEvalC_total_le`). Example `d = 12 = 3·4`:
  classical `5` (`x³`; `x², x⁴` squarings; two Horner products), modular `6` (`x³`: one squaring,
  one product; `y², y³`: one squaring, one product; two Horner products) (`splitting_example`).
  Optimizing: classical is minimized at `j ≈ k ≈ √d`, giving `2√d − 2`; modular at the same
  balance gives `2√d − 3 + ℓ(√d) ≈ 2√d + log₂ d`. Both evaluations are proven to compute
  `polyEval a (jk) x` (`classicalEvalC_val`, `modularEvalC_val`).
* **Exercise 4.13** (large coefficients in rectangular splitting). **Answer.** For `exp`,
  `a_i = 1/i!` has `log₂ i! ≈ i log₂ i` bits, so the scalar products `a_{kℓ+m} · x^m` of §4.4.3
  are really `n`-bit by `O(d log d)`-bit products, not `O(n)` operations. Instead use the ratios
  `r_i = a_{i+1}/a_i` (for `exp`, `1/(i+1)`), which have `O(log d)` bits. Within a block of the
  classical splitting write `a_{kℓ+m} = a_{kℓ} ∏_{i<m} r_{kℓ+i}` and evaluate the inner
  polynomial by Horner's rule *in the ratio direction*, with the stored powers of `x` playing the
  role of the coefficients:
  `P_ℓ(x)/a_{kℓ} = x⁰ + r_{kℓ}(x¹ + r_{kℓ+1}(x² + ⋯ + r_{kℓ+k−2} x^{k−1}))`
  (`ratioHorner`, `ratioHorner_eq`, `innerPoly_eq_ratioHorner`). Each step is one multiplication
  by a small numerator, one division by a small denominator and one addition, all `O(n)`; no
  multiplication by `x` occurs, so nothing non-scalar is added. The outer Horner in `y = x^k`
  then needs `a_{k(ℓ+1)}/a_{kℓ} = ∏_{i<k} r_{kℓ+i}`, a product of `k` small ratios, applied either
  as one `O(k log d)`-bit scalar or as `k` small scalar steps (`O(kn)` per block, `O(dn)` in all):
  `P(x) = a_0 [U_0 + y R_0 (U_1 + y R_1 (U_2 + ⋯))]` (`scaledHornerC`). The complete scheme
  (`ratioEvalC`) is proven to compute `P(x)` whenever `a_{i+1} = r_i a_i` (`ratioEvalC_val`) and
  uses exactly the non-scalar products of the classical splitting (`ratioEvalC_mul`,
  `ratioEvalC_sq`), so the §4.4.3 cost model `O(√d M(n) + dn)` is restored with every scalar
  multiplier of `O(log d)` bits. The classical splitting is the right one for this: consecutive
  coefficients share a block, whereas in the modular splitting the row `S_ℓ = ∑_m a_{jm+ℓ} y^m`
  links coefficients `j` apart, whose ratios are `j`-fold products of `O(j log d)` bits. For
  integer-only arithmetic, clear the `k − 1` denominators of a block at once: the integer
  coefficients then have `O(k log d)` bits, the compromise of Smith's and Johansson's
  implementations. Design note for `AzBigExpFloat` `exp`: inner sums as `AzNat`-scaled `AzBigExpFloat`
  values with `AzNat` small-divisor steps; `a_0 = 1`.
* **Exercise 4.14** (explicit `c(d)`). **Answer.** A scalar product multiplies an `n`-bit number by
  a coefficient of `b` bits; with word size `w` it costs `(n/w) · ⌈b/w⌉` word products, so
  `c(d) = ⌈b/w⌉` with `b` the bit size of the largest multiplier (`wordsOf`). With the ratio
  scheme of Exercise 4.13 the multipliers are the numerators and denominators of the ratios, for
  `exp` the integers `i + 1 ≤ d`, of `size(d) = ⌊log₂ d⌋ + 1` bits (`ratio_multiplier_size`), so
  `c(d) = ⌈size(d)/w⌉` (`ratioScalarWords`), which is `1` whenever `d < 2^w`
  (`ratioScalarWords_eq_one`): `c(d) = 1` for every term count that fits a 64-bit word, and
  `O(log d)` in bit-operation terms. Divisions by the small denominators cost the same as the
  multiplications. For a general hypergeometric ratio `p(i)/q(i)` with `deg p, deg q ≤ δ` and
  `O(1)`-bit polynomial coefficients, `b = O(δ log d)`, so `c(d) = O(δ log d / w)`; with a block's
  `k − 1` denominators cleared at once, `b = O(k log d)` and `c(d) = O(√d log d / w)`. Without
  ratios, the coefficient `1/d!` of the exponential series has
  `(d/2) log₂(d/2 + 1) < size(d!) ≤ d (log₂ d + 1)` bits (`size_factorial_gt`,
  `size_factorial_le`), i.e. `c(d) = Θ(d log d / w)` (`naiveScalarWords`), turning the `O(dn)`
  scalar term of (4.24) into `O(d² n log d / w)`, which is the problem Exercise 4.13 removes.
* **Exercise 4.15** (the remainder (4.28) of (4.27)). **Answer.** Write
  `I_k(x) = ∫_x^∞ e^{−u}/u^{k+1} du` (`expTail k x`), so `E₁(x) = I_0(x)`. Integration by parts
  with `u ↦ u^{−(k+1)}` and `u ↦ −e^{−u}` gives
  `I_k(x) = [−e^{−u}/u^{k+1}]_x^∞ − (k+1) ∫_x^∞ e^{−u}/u^{k+2} du = e^{−x}/x^{k+1} − (k+1) I_{k+1}(x)`
  (`expTail_succ`; the boundary term at `∞` vanishes since `e^{−u}/u^{k+1} ≤ e^{−u}/x^{k+1} → 0`).
  Multiplying by `k!(−1)^k e^x`: `R_k(x) = k!(−1)^k/x^{k+1} + R_{k+1}(x)`, i.e. `R_k = t_{k+1} + R_{k+1}`
  with `t_{j} = (j−1)!(−1)^{j−1}/x^j` the `j`-th term of (4.27) (`asymptoticRemainder_succ`).
  Induction on `k`: for `k = 0`, `R_0 = e^x E₁(x)` is (4.27) with an empty sum; if
  `e^x E₁(x) = ∑_{j=1}^k t_j + R_k`, then the step gives `∑_{j=1}^{k+1} t_j + R_{k+1}`
  (`exp_mul_expIntegral_eq`, text indexing `exp_mul_expIntegral_eq_text`). The bound: `I_{k+1} > 0`
  (positive integrand on a set of infinite measure, `expTail_pos`), so the parts formula gives
  `I_k(x) < e^{−x}/x^{k+1}` (`expTail_lt`) and `|R_k(x)| = k! e^x I_k(x) < k!/x^{k+1}`
  (`abs_asymptoticRemainder_lt`), the strict inequality of (4.28); the sign of `R_k` is `(−1)^k`
  (`sign_asymptoticRemainder`), so the value lies strictly between consecutive partial sums
  (`between_partialSums`). All of this was already in `AsymptoticExpansion.lean` from the §4.5
  chunk except the text indexing and the strict `<`, added in `Exercises.lean`.
* **Exercise 4.16** (`Ei` and `E₁` via the entire function `Ein`). **Answer.** Define
  `Ein z = ∑_{j≥1} (−1)^{j−1} z^j/(j! j)`. The terms are dominated by `|z|^j/j!`, so the series
  converges for every complex `z` (`summable_EinTerm`), and differentiating termwise (justified on
  every disc by the summable bound `R^n/n!`, `hasDerivAt_tsum_of_isPreconnected`) gives
  `Ein'(z) = ∑_{n≥0} (−1)^n z^n/(n+1)! = (1 − e^{−z})/z` with `Ein'(0) = 1` (`hasDerivAt_Ein`,
  `hasSum_EinDerivTerm`): `Ein` is entire, and since `Ein(0) = 0` it is the integral
  `∫_0^z (1 − e^{−t})/t dt` of an entire integrand along any path (`EinR_eq_integral` proves the
  real case `x ≥ 0` directly: the integrand is bounded by `1` on `(0, x]`, both sides vanish at `0`
  and have the same derivative on `(0, ∞)`). `Ein` is real on the real axis (`Ein_ofReal`). Now set
  `E₁(z) := −γ − Log z + Ein z` (`E1Ein`) and `Ei(x) := γ + ln|x| − Ein(−x)` (`EiEin`). These are
  (4.26) and its `Ei` analogue read as definitions. Checks: `E₁'(z) = −1/z + (1 − e^{−z})/z = −e^{−z}/z`
  off the branch cut of `Log` (`hasDerivAt_E1Ein`), which is the derivative of `∫_z^∞ e^{−u}/u du`,
  and `E₁(x) → 0` as `x → +∞` fixes the constant `−γ` (that identification is (4.26), still not
  formalized); `Ei'(x) = 1/x + (1 − e^{x})/x = e^x/x` for every `x ≠ 0` (`hasDerivAt_EiEin`), the
  integrand of `∫_{−∞}^x e^t/t dt`. So `Ei` is the antiderivative of `e^x/x` on `(−∞, 0)` that
  vanishes at `−∞` (there it equals `−E₁(−x)`), continued through the pole at `0` by the same
  formula: the principal value `PV ∫_{−∞}^x e^t/t dt` for `x > 0` is exactly what the formula
  `γ + ln x − Ein(−x)` produces, because `ln|x|` is itself the principal-value primitive of `1/x`
  across `0`, and `e^t/t − 1/t = (e^t − 1)/t` is entire so needs no principal value. Hence neither
  `Ei` nor `E₁` needs a PV integral: all singular behaviour sits in `Log`/`ln|·|`, and the only
  branch cut of `E₁` is that of `Log`. For complex `z`, `Ei(z) = γ + Log z − Ein(−z)` likewise,
  with `Ei(z) = −E₁(−z) ∓ iπ` across the cut.
* **Exercise 4.17** (`1/x − 1/x² < e^x E₁(x) < 1/x`). **Answer.** Take `k = 1` in (4.27):
  `e^x E₁(x) = 1/x + R₁(x)` with `R₁(x) = −e^x ∫_x^∞ e^{−u}/u² du`. The integral is positive, so
  `R₁ < 0`, giving the upper bound; and `|R₁(x)| < 1!/x² = 1/x²` (Exercise 4.15, strict), giving
  the lower bound. Equivalently, `k = 2` gives `e^x E₁(x) = 1/x − 1/x² + R₂` with `R₂ > 0`. The
  two bounds are the partial sums with one and two terms, between which the value lies
  (`between_partialSums`). Formalized as `exp_mul_expIntegral_bounds`.
* **Exercise 4.18** (`S(z) = e^z s(z)` for the binomial transform). **Answer.** Compare
  coefficients of `z^n`: in `e^z s(z) = (∑_k z^k/k!)(∑_j a_j z^j/j!)` the coefficient is
  `∑_{j+k=n} a_j/(j! k!) = (1/n!) ∑_{j≤n} (n!/(j!(n−j)!)) a_j = (1/n!) ∑_{j≤n} C(n,j) a_j = A_n/n!`,
  which is the coefficient of `S`. Formalized over any `ℚ`-algebra with Mathlib's
  `PowerSeries.exp` (`egf`, `binomialTransform`, `egf_binomialTransform`, via `coeff_mul` on the
  antidiagonal and `Nat.cast_choose`). Inverse: multiplying by `e^{−z}` (`exp_mul_exp_neg_eq_one`)
  gives `s(z) = e^{−z} S(z)` (`egf_eq_exp_neg_mul`), i.e. `a_n = ∑_{j≤n} (−1)^{n−j} C(n,j) A_j`.
  Used in Exercises 4.19–4.20 (series for `E₁`/`Ei` and related sums).
* **Exercise 4.19** (cancellation-free series `e^z Ein(z) = ∑_{j≥1} H_j z^j/j!`). **Answer.**
  `Ein` is the exponential generating function of `a_0 = 0`, `a_j = (−1)^{j−1}/j`. By Exercise
  4.18, `e^z Ein(z)` is the e.g.f. of the binomial transform `A_n = ∑_{j=1}^n C(n,j)(−1)^{j−1}/j`,
  and `A_n = H_n`: by induction, `A_{n+1} − A_n = ∑_{l≤n} C(n,l)(−1)^l/(l+1)` (Pascal's rule, the
  `C(n,n+1) = 0` term dropping out) `= (1/(n+1)) ∑_{l≤n} C(n+1,l+1)(−1)^l = (1/(n+1))(1 − (1−1)^{n+1})
  = 1/(n+1)` using `C(n,l)/(l+1) = C(n+1,l+1)/(n+1)` (`choose_div_succ_eq`,
  `sum_choose_alt_div_succ`, `sum_choose_alt_div_eq_harmonic`). Formally `exp · egf a = egf H`
  (`exp_mul_egf_ein`); analytically both series converge absolutely everywhere (`H_j ≤ j`,
  `harmonic_le_self`), so the Cauchy product gives `e^z Ein(z) = ∑_{j≥1} H_j z^j/j!` for every
  complex `z` (`hasSum_exp_mul_Ein`, via `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`
  and the coefficient identity `sum_antidiagonal_exp_EinTerm`). Why it helps: for `z = x ≫ 0` the
  terms `(−1)^{j−1} x^j/(j! j)` of `Ein` alternate and peak near `j ≈ x` at size `≈ e^x/x^{3/2}`,
  while `Ein(x) ≈ ln x + γ`, so about `x/ln 2` bits cancel, exactly as in the series for `e^{−x}`;
  the new series has positive terms, its sum `e^x Ein(x)` is of the size of its largest term, and
  `Ein(x) = e^{−x} ∑ H_j x^j/j!` is then obtained to full relative precision with one
  exponential. For `x < 0` the original series already has positive terms and the new one would
  cancel, so choose by sign. (For `E₁(x) = Ein(x) − γ − ln x` at large `x` the subtraction itself
  cancels; there (4.27) is the right tool, as §4.5 says; this series is for moderate `x`.)
* **Exercise 4.20** ((4.23) from (4.22)). **Answer.** Put `t = x²`. By (4.22),
  `erf(x) = (2/√π) x ∑_j (−1)^j t^j/(j!(2j+1))`, i.e. `(√π/2) erf(x)/x` is the exponential
  generating function of `a_j = (−1)^j/(2j+1)`. By Exercise 4.18, `e^t` times it is the e.g.f. of
  `A_n = ∑_{j≤n} C(n,j)(−1)^j/(2j+1)`. This is `∫_0^1 (1−u²)^n du`; in closed form, for the
  general sum `C_n(s) = ∑_j C(n,j)(−1)^j/(2j+s)` Pascal's rule gives `C_{n+1}(s) = C_n(s) − C_n(s+2)`
  (`altOddSum_succ`), and induction yields `C_n(s) = 2^n n!/(s(s+2)⋯(s+2n))` (`altOddSum_eq`),
  so `A_n = C_n(1) = 2^n n!/(1·3⋯(2n+1)) = 2^n n!/(2n+1)‼` (`altOddSum_one`,
  `prod_odd_eq_doubleFactorial`). Hence `e^{x²} (√π/2) erf(x)/x = ∑_n 2^n t^n/(2n+1)‼`, which is
  (4.23): `erf(x) = (2/√π) e^{−x²} ∑_n 2^n x^{2n+1}/(2n+1)‼` (`exp_mul_egf_erf` formally;
  analytically `erf_eq_exp_mul_erfExpSum'` by the Cauchy product of (4.22) with the series of
  `e^{x²}`, both absolutely convergent, coefficient identity `sum_antidiagonal_erf_exp`). This
  reproves `erf_eq_exp_mul_erfExpSum` of `ErrorFunctionSeries.lean`, which used the differential
  equation `S' = 1 + 2xS` instead. As in Exercise 4.19, (4.23) has positive terms for `x > 0`
  while (4.22) alternates and cancels about `x²/ln 2` bits for large `x`.
* **Exercise 4.21** (`Γ(x)` for real `x ≥ 1/2` with relative error `O(2^{−n})`). **Answer.**
  *Algorithm.* Working precision `p = n + O(log n)` bits.
  (1) Shift: pick the integer `δ = ⌈n ln 2/(2π)⌉ + c` (so `x' = x + δ ≳ 0.11 n`; `c` a small
  constant absorbing the `ln(2π²x')` term) and set `x' = x + δ`.
  (2) Stirling: `L = (x' − 1/2) ln x' − x' + ln(2π)/2 + ∑_{k=1}^{m−1} B_{2k}/(2k(2k−1)x'^{2k−1})`
  with `m ≈ πx'` (stop at the smallest term, whose size is `≈ e^{−2πx'} ≤ 2^{−n}`); the sum is a
  polynomial in `1/x'²` evaluated by Horner from the top, using the Bernoulli numbers `B_2, …,
  B_{2m}` (§4.7.2) to `p` bits.
  (3) Product: `P = ∏_{i<δ} (x + i)` by `δ − 1` multiplications (or a product tree).
  (4) `Γ(x) = e^L / P`.
  *Correctness.* Exactly, `Γ(x) = e^{L+R}/P` where `R = R_m(x')` is the remainder of (4.38)
  (`Gamma_eq_exp_stirling_div`, from `Γ(x+δ) = Γ(x) ∏(x+i)`). Dropping `R` with `|R| ≤ ε ≤ 1`
  gives relative error `≤ 2ε` (`Gamma_stirling_relError`, via `|e^{−R} − 1| ≤ 2|R|`); by the
  remainder bound of (4.38) (first omitted term, not formalized) `|R| ≤ |t_m(x')| ≈ e^{−2πx'}`,
  and the shift makes this `≤ 2^{−n−1}`. Rounding: each term of `L` is `O(1)` and the leading
  terms are `O(x' ln x') = O(n log n)`, so `p`-bit arithmetic gives absolute error `O(n log n ·
  2^{−p})` in `L`, hence the same relative error in `e^L`; the `δ` factors of `P` rounded to
  relative `η = 2^{−p}` give relative error `≤ e^{δη} − 1 ≈ δ 2^{−p}` (`abs_prod_one_add_sub_one_le`,
  two-sided via `(1−η)^δ ≥ 1 − δη` and `(1+η)^δ ≤ e^{δη}`); with `p = n + 2 log₂ n + O(1)` the
  total is `O(2^{−n})`. The shift is also necessary: no term of (4.38) at `x'` is below
  `e^{−2πx'}/(2π²x')` (`abs_stirlingTerm_ge`), so accuracy `2^{−n}` forces
  `2πx' + ln(2π²x') ≥ n ln 2` (`shift_necessary`), i.e. `δ ≥ n ln 2/(2π) − x − O(log n)`.
  `x ≥ 1/2` keeps `x > 0` so all factors `x + i` are positive and the logarithms are real; for
  `0 < x < 1/2` one could use the same formula, and for `x < 0` the reflection formula.
  *Complexity.* `m ≈ πx' ≈ (ln 2/2) n ≈ 0.35 n` Horner steps and `δ ≈ 0.11 n` product
  multiplications, each an `n`-bit multiplication: `O(n M(n))`, plus `O(M(n) log n)` for `ln x'`,
  `e^L` and `ln(2π)`. The Bernoulli numbers `B_2..B_{2m}` do not depend on `x`: they can be
  precomputed and cached, or computed by Algorithm TangentNumbers / the recurrence of §4.7.2 in
  `O(m²)` integer operations on `O(m log m)`-bit integers (`O(n³ log n)` naive bit cost, which
  then dominates; via the zeta values `B_{2k} = (−1)^{k+1} 2(2k)! ζ(2k)/(2π)^{2k}` for the large
  `k`, where `ζ(2k) = 1 + O(4^{−k})` needs `O(n/k)` terms, `O(n M(n) log n)`). Hence `Γ(x)` costs
  `O(n M(n)) = O(n^{2+ε})` once the Bernoulli numbers are available, not quasi-linear: unlike
  `exp`, `ln`, `π` (§4.8) no `O(M(n) log^{O(1)} n)` algorithm for `Γ` at general real `x` is known
  (it is known only for special arguments such as `Γ(1/4)`, through elliptic integrals and the
  AGM). The rectangular splitting of §4.4.3 does not help here: the coefficients
  `B_{2k}/(2k(2k−1))` are `O(k log k)`-bit rationals whose ratios are not small (they involve
  `ζ(2k+2)/ζ(2k)`), so the scalar products are full `n`-bit multiplications.
* **Exercise 4.22** (`1/Γ(z)` on `ℂ` with relative error `O(2^{−n})`). **Answer.**
  *Algorithm* (working precision `p = n + O(log(n + |z|))` bits). (0) If `Re z < 1/2`, use the
  reflection formula `1/Γ(z) = Γ(1 − z) sin(πz)/π` (`inv_Gamma_eq_Gamma_one_sub_mul_sin`): then
  `Re(1 − z) > 1/2`, `Γ(1 − z)` is computed by steps (1)–(3) below as `e^{L}`, and `sin(πz)` by
  the complex sine (for `|Im z|` large, `sin(πz) ≈ ∓ e^{π|Im z|}/(2i)`, computed from the
  exponential with relative precision; the exact zeros at integers come out exactly since
  `sin(πk)` is evaluated after reducing `z` modulo the integers, or simply because `z` integer is
  detected and `1/Γ(k) = 1/(k−1)!`). (1) Shift: `δ = max(0, ⌈c·n − Re z⌉)` with `c ≈ 0.17`, so that
  `z' = z + δ` has `Re z' ≥ 0` and `|z'| ≥ c n`; then `1/Γ(z) = (∏_{i<δ} (z + i)) · (1/Γ(z'))`,
  an identity between entire functions valid for every `z`, poles included: at `z = −k`, `k < δ`,
  the factor `z + k` is exactly `0` (`inv_Gamma_eq_prod_mul_inv_Gamma_add`, by induction from
  Mathlib's `1/Γ(s) = s/Γ(s+1)`). (2) `L = ln Γ(z')` by the complex Stirling series (4.38) with
  `m ≈ π|z'|` terms and the principal `Log z'`. (3) `1/Γ(z) = P · e^{−L}` with `P = ∏(z + i)`.
  *Correctness.* The exact identity is `1/Γ(z) = P e^{−L−R}` with `R` the complex remainder of
  (4.38); for `Re z' ≥ 0` the classical bound is `|R_m(z')| ≤ |t_m(z')| / cos^{2m}(arg z'/2)`
  (not formalized), and with `|arg z'| ≤ π/2` the factor `sec^{2m}(π/4) = 2^m` is beaten by the
  smallest term `≈ e^{−2π|z'|}` at `m ≈ π|z'|` (net `≈ e^{−(2π − π ln 2)|z'|} = e^{−4.1|z'|}`),
  hence the constant `c = ln 2/4.1 ≈ 0.17` in the shift. An error `ε ≤ 1` in `L` (remainder plus
  rounding) gives relative error `≤ 2ε` in `P e^{−L}` (`inv_Gamma_approx_relError`, via
  `‖e^w − 1‖ ≤ 2‖w‖`); `L` has size `O(|z'| ln|z'|)`, so `p` must carry `log₂(|z'| ln |z'|)` guard
  bits; the `δ` complex factors of `P` rounded to relative `η` give relative error
  `≤ e^{δη} − 1` (`norm_prod_one_add_sub_one_le`, from `‖∏(1+e_i) − 1‖ ≤ ∏(1+‖e_i‖) − 1`,
  `norm_prod_one_add_sub_one_le_prod`). Relative error is the right notion here because `1/Γ` is
  entire with zeros: near a zero `−k` the result is small but is `P e^{−L}` with `P` containing the
  exactly-rounded small factor `z + k`, so no cancellation occurs.
  *The warning.* `|Γ(z)|` is tiny for large `|Im z|`: exactly, `Γ(iy)Γ(−iy) = π/(y sinh(πy))`
  (`Gamma_I_mul_mul_Gamma_neg`, from `Γ(1 − iy) = −iy Γ(−iy)` and the reflection formula with
  `sin(iπy) = i sinh(πy)`), so `|Γ(iy)|² = π/(y sinh(πy))` (`norm_Gamma_I_mul_sq`, using
  `Γ(conj z) = conj Γ(z)`), which is `≤ 4π e^{−πy}/y` for `πy ≥ 1` (`norm_Gamma_I_mul_sq_le`):
  `2 ln|Γ(iy)| ≈ −π|y|`. Likewise `|Γ(1/2 + iy)|² = π/cosh(πy)` (`norm_Gamma_half_add_I_mul_sq`),
  and `|Γ(1 + iy)|² = πy/sinh(πy)`; these are the cases `x = 0, 1/2, 1` of the text's
  `|Γ(x+iy)|² ≈ 2π|y|^{2x−1} e^{−π|y|}`, which in general follows from Stirling
  (`Re ln Γ(x+iy) = (x − 1/2) ln|z| − y arg z − x + ln(2π)/2 + o(1)` with `arg z → ±π/2`). The
  consequence for the algorithm: `1/Γ(z)` is huge (`≈ e^{π|y|/2}`), so an absolute-error target is
  meaningless and a fixed-point or small-exponent format would overflow; in the logarithmic form
  `P e^{−L}` the size sits in `Re L ≈ −π|y|/2`, the exponential handles it exactly through the
  exponent, and the relative error is `2ε` as above. The complexity is as in Exercise 4.21,
  `O(n M(n))` with complex arithmetic (a constant factor `3`–`4`), plus the `O(M(n) log n)` of one
  complex `Log`, one `exp` and (for `Re z < 1/2`) one `sin`.
* **Exercise 4.23** (the convergent Stirling series (4.88) is no improvement). **Answer.**
  Write `t_k(z) = c_k/((z+1)⋯(z+k))`. *Size of the coefficients.* Since
  `∑_j |s(k,j)| x^j = x(x+1)⋯(x+k−1)` (`sum_stirling1_mul_pow`, from the three-term recurrence
  `|s(n+1,j+1)| = |s(n,j)| + n|s(n,j+1)|`), `∑_j |s(k,j)| = k!` (`sum_stirling1`), and as
  `j/((j+1)(j+2)) ≥ 1/(2(k+2))` for `1 ≤ j ≤ k`, `c_k ≥ k!/(4k(k+2))` (`stirlingC_ge`); in fact
  `1/((j+1)(j+2)) = ∫_0^1 x^j(1−x) dx` gives `c_k = (1/2k) ∫_0^1 x(1−x) (x(x+1)⋯(x+k−1))' dx
  ≈ (k−1)!/(2 ln k)`. So the `c_k` are as large as the Bernoulli numbers (`O(k log k)` bits) and
  the recurrence for the `|s(k,j)|`, `k ≤ K`, costs `O(K²)` additions of such integers, the same
  order as computing `B_2, …, B_{2K}`; nothing is gained on the coefficient side.
  *Rate of convergence.* `t_{k+1}/t_k = (c_{k+1}/c_k)/(z+k+1) ≈ k/(z+k+1)`: the terms shrink
  geometrically only while `k ≪ z` (about one bit per term up to `k ≈ z/2`, giving
  `t_{z/2} ≈ (2e)^{−z/2} ≈ e^{−0.85 z}`), and for `k ≳ z` they decay like `Γ(z+1)/(2k^{z+1} ln k)`,
  a power law. Rigorously, at an integer `z = N` and for `1 ≤ K ≤ N`,
  `t_K(N) ≥ (K!/(4K(K+2)))/(2N)^K ≥ (K/(2eN))^K/(4K(K+2)) ≥ e^{−2N}/(4K(K+2))`
  (`convergentTerm_ge`, using `K! ≥ (K/e)^K` and `K ln(2eN/K) ≤ 2N`, `pow_div_ge_exp_neg`),
  whereas the divergent series (4.38) at the same `N` reaches the floor `e^{−2πN}` with `⌈πN⌉`
  terms (`abs_stirlingTerm_ge`, §4.5); since `4N(N+2) < e^{4N} ≤ e^{(2π−2)N}`,
  `t_K(N) > e^{−2πN}` for every `K ≤ N` (`convergentTerm_gt_stirling_floor`): with as many terms
  as the argument, the convergent series has not even reached the accuracy the divergent one
  attains with `πN` terms. Pushing the general estimate: with `K ≤ aN` terms,
  `t_K(N) ≳ e^{−N(1 + ln(1+a))}/(4K(K+2))`, which stays above `e^{−2πN}` until
  `1 + ln(1+a) ≥ 2π`, i.e. `a ≈ e^{2π−1} − 1 ≈ 196`: matching the accuracy `2^{−n}` of
  Exercise 4.21 at the same shifted argument `z' ≈ 0.11n` would take `≈ 200 z' ≈ 22n` terms
  instead of `πz' ≈ 0.35n`; alternatively one can enlarge the shift so that `K ≈ z'/2` terms
  suffice (`e^{−0.85 z'} ≤ 2^{−n}`, `z' ≈ 0.8n`), which multiplies the shift and the product
  `∏(z+i)` by `7`. Either way the cost is a constant factor larger, with the same `O(n M(n))`
  order and the same kind of coefficients, so (4.88) is not an improvement; its only merit is
  that the truncation error is a genuine tail of a convergent series rather than an asymptotic
  remainder estimate. (The identity (4.88) itself is not formalized; only its terms are
  analysed.)
* **Exercise 4.24** (`E₁(x)` to high precision, four methods; **PLAN ONLY**, 2026-10-18, nothing
  implemented). Target: `AzBigExpFloat` `expIntegralPrecRound (x : AzBigExpFloat) (p) (mode) : AzBigExpFloat × Ordering`
  for `x > 0` with *relative* error `≤ 2^{−p}` (so absolute error `≈ 2^{−p} e^{−x}/x` for large `x`),
  in the Ziv `(value, Ordering)` style of the existing operations, with a dispatcher choosing among
  four kernels by `(x, p)`.
  *Prerequisites (missing today).* `AzBigExpFloat` has only algebraic constants (`√2`, `φ`, …): the
  kernels need `exp`, `ln` and the constant `γ` as `AzBigExpFloat` operations, none of which exist yet;
  `exp`/`ln` are the subject of §4.3–§4.4 (argument reduction + rectangular splitting with the
  ratio scheme of Ex. 4.13, or the AGM of §4.8), and `γ` needs its own algorithm (Brent–McMillan
  via Bessel functions, or the `E₁` relation itself at a convenient point) — plan them first; (b)
  and (d) only need `exp`.
  *(a) Power series (4.26).* `E₁(x) = −γ − ln x + ∑_{j≥1} (−1)^{j−1} x^j/(j! j)`. Alternating terms
  peaking near `j ≈ x` at size `≈ e^x/x^{3/2}` against a sum `≈ ln x + γ`: `≈ x/ln 2` bits cancel in
  the sum, and the final subtraction `Ein(x) − γ − ln x` (result `≈ e^{−x}/x`) cancels another
  `x/ln 2 + log₂ x` bits when relative precision is required, so work at `p' = p + 2x/ln 2 +
  O(log(p + x))` bits; terms until `x^j/(j! j) < 2^{−p'}`, `j ≈ e x + p'/log₂(p'/(ex))`, each a
  scalar step `t_j = t_{j−1} · x/j` (one `p'`-bit multiplication by `x` — non-scalar — and a small
  division) plus the running sum; `O((x + p/log p) M(p + 3x))`. Rectangular splitting (§4.4.3 with
  Ex. 4.13 ratios `r_j = −x·j/((j+1)²)`… the ratio `a_{j+1}/a_j = −j/((j+1)²)` is a small rational, so
  the ratio-Horner scheme applies and cuts the non-scalar count to `O(√d)`). Region: small `x`
  (`x ≲ 1`), where the extra precision is negligible and no `e^{−x}` is needed.
  *(c) Exercise 4.19.* `E₁(x) = e^{−x} ∑_{j≥1} H_j x^j/j! − γ − ln x`: positive terms, so no
  cancellation in the sum; `H_j` by `H_j = H_{j−1} + 1/j` in floating point (relative errors only
  add); still the final subtraction costs `x/ln 2 + log₂ x` extra bits for relative precision, so
  `p' = p + x/ln 2 + O(log)`, half of (a)'s surplus; terms until `H_j x^j/j! e^{−x} < 2^{−p'}`,
  `j ≈ e x + p'/log₂(p'/(ex))`; one `exp` of `−x`. Ratio `a_{j+1}/a_j = H_{j+1}/((j+1) H_j)` is not a
  small rational, so plain Horner/forward summation, `O((x + p/log p) M(p + 1.5x))`. Region:
  `1 ≲ x ≲ c₁ p` (expected `c₁ ≈ 0.1`), always preferable to (a) except for tiny `x`.
  *(b) Asymptotic expansion (4.27).* `e^x E₁(x) = ∑_{j<k} (−1)^j j!/x^{j+1} + R_k`,
  `|R_k| < k!/x^{k+1}` (`abs_asymptoticRemainder_lt`), terms decreasing while `j < x`, smallest
  `≈ √(2π/x) e^{−x}` (4.30): relative precision `2^{−p}` attainable iff `x > p ln 2 + ½ log₂(2πx) +
  O(1)` (`abs_asymptoticRemainder_self_le`, `shift_necessary`-style). Terms by `t_j = t_{j−1} · j · x⁻¹`
  with `x⁻¹` precomputed: one `p`-bit multiplication each, no cancellation (alternating with
  decreasing terms, sum `≈ t_0`), stop at the first `j` with `t_j < 2^{−p} t_0`, i.e. `k ≈ x` near the
  threshold and `k ≈ p ln 2/ln(x/(p ln 2))` far above it; certified bracket from
  `between_partialSums` (value strictly between consecutive partial sums). Cost `O(k M(p))`, plus one
  `exp(−x)`. Region: `x > ln 2 · p` (plus the `½ log₂ x` margin); below it the method cannot reach
  the precision and is skipped.
  *(d) Continued fraction (4.39).* `e^x E₁(x) = 1/x+ 1/1+ 1/x+ 2/1+ 2/x+ 3/1+ ⋯` (`eulerNum`,
  `eulerDen`; all `a_j, b_j > 0`). Convergence of the `k`-th approximant like `exp(−4√(kx))`
  (Stieltjes fraction), so `k ≈ (p ln 2)²/(16x) ≈ 0.03 p²/x` terms: `0.3p` at `x = 0.1p`, `0.04p` at
  `x = 0.7p`. Evaluation exactly as §4.6 prescribes: a *forward* pass at low precision (64-bit
  `Float` or a 64-bit `AzBigExpFloat`) with the continuants `P_j, Q_j` and the difference recurrence (4.46)
  `D_j = −a_j Q_{j−2} D_{j−1}/Q_j` to find the first `k` with `|D_k| < 2^{−p−2}|f_k|`, then the
  *backward* recurrence (4.43) `R_k = 1, R_{k−1} = b_k, R_j = b_{j+1}R_{j+1} + a_{j+2}R_{j+2}` at
  `p + ⌈log₂ k⌉ + 2` bits (all quantities positive, relative error `O(k 2^{−p'})`), value
  `a₁R₁/R₀`; evaluate `f_{k−1}` and `f_k` both (or `f_k, f_{k+1}`), return the midpoint with the
  rigorous bound `|f_k − f_{k−1}|/2` from Theorem 4.1 (`abs_sub_midpoint_lt`, which needs the
  limit to be `e^x E₁(x)`: unproven, see below). Cost `O(k M(p))` with `k ≈ 0.03p²/x`, plus one
  `exp(−x)`. Region: `c₁ p < x < ln 2 · p`, `c₁ ≈ 0.1` (where `0.03p²/x` drops below the `≈ 0.3p`
  terms of (c)).
  *Empirical determination.* Harness in `benchmarks/` (reuse the tuner's single comma-separated
  config argument): for `p ∈ {64, 128, 256, 512, 1024, 4096, 16384}` and `x = 2^{e}`, `e ∈ [−10, 16]`
  in quarter steps, time each applicable kernel (skip (b) below its threshold; cap (d) at
  `k ≤ 10p`), compare against a cross-check (two methods agreeing to `p` bits), and record the two
  crossovers `x_{ac}(p)` ((a) vs (c), expected `≈ 1` and nearly independent of `p`), `x_{cd}(p)`
  ((c) vs (d), expected `≈ c₁ p` with `c₁ ≈ 0.1`; check the predicted scaling `x_{cd} ∝ p`) and
  `x_{db}(p)` ((d) vs (b), expected `= p ln 2 + O(log p)`: (b) wins as soon as it is applicable since
  `k ≈ x` terms beat `0.03p²/x ≈ 0.04p` only for `x ≲ 0.2p`… so measure whether (d) stays faster
  slightly above the (b) threshold). Store the fitted thresholds as named constants in the
  dispatcher, with the `p`-dependence explicit. Follow the benchmarking rules (quiet machine, go-ahead
  first, keep the old binary for A/B).
  *Proof status for a later certified implementation.* (b): fully proven bounds, certifiable now.
  (d): the bracket theorems are proven but convergence of (4.39) to `e^x E₁` is not (Stieltjes
  theory, not in Mathlib) — a conditional statement is available. (a)/(c): `hasSum_exp_mul_Ein` is
  proven, but (4.26) `E₁ = Ein − γ − ln x` with Mathlib's `γ` is not — implement after (4.26) or
  state the spec relative to `Ein`. Suggested order: `exp`/`ln` first; then (b) with proofs, (d),
  then `γ` and (a)/(c).
* **Exercise 4.25** (prove the backward recurrence (4.43)). **Answer.** Let
  `T_j = a_j/b_j+ a_{j+1}/b_{j+1}+ ⋯ a_k/b_k` be the tail fraction (`tailFrac`), so
  `T_j = a_j/(b_j + T_{j+1})` and `T_{k+1} = 0`. Claim: `R_{j−1} = (b_j + T_{j+1}) R_j` for
  `1 ≤ j ≤ k` (`backR_pred`). Backward induction on `j`: for `j = k`, `R_{k−1} = b_k = (b_k + 0) R_k`
  by the initial values; for `j < k`, (4.43) gives `R_{j−1} = b_j R_j + a_{j+1} R_{j+1}` and the
  induction hypothesis `R_j = (b_{j+1} + T_{j+2}) R_{j+1}` gives
  `a_{j+1} R_{j+1} = a_{j+1} R_j/(b_{j+1} + T_{j+2}) = T_{j+1} R_j`, hence
  `R_{j−1} = (b_j + T_{j+1}) R_j`. Since all `R_j > 0` (`backR_pos`, for positive `a_j, b_j`) this is
  the text's invariant `R_j/R_{j−1} = 1/(b_j + T_{j+1}) = 1/b_j+ a_{j+1}/b_{j+1}+ ⋯ a_k/b_k`
  (`backR_div`), and at `j = 1`: `R_1/R_0 = 1/(b_1 + T_2)`, so `a_1 R_1/R_0 = a_1/(b_1 + T_2) = T_1 = y`
  (`approximant_eq_backR`, restated with `b₀ = 0` as `finiteFrac_eq_backR`; `k = 2` check
  `finiteFrac_two_eq`). Positivity is only used to keep denominators nonzero; the identity holds
  whenever no `b_j + T_{j+1}` vanishes. All of this was formalized in the §4.6 chunk
  (`ContinuedFractionEval.lean`); the exercise adds only the restatements.
* **Exercise 4.26** (prove the forward recurrence (4.44)). **Answer.** Following the hint, let
  `y_k(x) = a₁/b₁+ ⋯ a_{k−1}/b_{k−1}+ a_k/(b_k + x)` (`tailFracX a b k x 1`; the general
  `tailFracX a b k x j` starts at index `j` and returns `x` when `j > k`). Peeling the innermost
  level, `y_{k+1}(x) = y_k(a_{k+1}/(b_{k+1} + x))` (`tailFracX_succ`, by recursion on the start
  index). Claim: `b₀ + y_k(x) = (P_k + P_{k−1}x)/(Q_k + Q_{k−1}x)` for `k ≥ 1`, with `P, Q` the
  continuants of (4.44), `P₀ = b₀, P₁ = b₁b₀ + a₁, Q₀ = 1, Q₁ = b₁`, `P_j = b_jP_{j−1} + a_jP_{j−2}`
  (Mathlib's `nums`/`dens`; the text's `P₀ = 0, P₁ = a₁` is the case `b₀ = 0`). Induction on `k`:
  `k = 1`: `b₀ + a₁/(b₁ + x) = (b₁b₀ + a₁ + b₀x)/(b₁ + x)`. Step: `b₀ + y_{k+1}(x) = b₀ + y_k(x')`
  with `x' = a_{k+1}/(b_{k+1} + x)`, `= (P_k + P_{k−1}x')/(Q_k + Q_{k−1}x')` by the hypothesis,
  and multiplying numerator and denominator by `b_{k+1} + x`:
  `= (P_k(b_{k+1} + x) + a_{k+1}P_{k−1})/(Q_k(b_{k+1} + x) + a_{k+1}Q_{k−1}) = (P_{k+1} + P_kx)/(Q_{k+1} + Q_kx)`
  by the recurrence (`tailFracX_eq_nums_dens`; positivity of `a_j, b_j` and `x ≥ 0` keeps all
  denominators nonzero). At `x = 0`, `y_k(0) = a₁/b₁+ ⋯ a_k/b_k` (`tailFracX_zero`), so
  `f_k = b₀ + y_k(0) = P_k/Q_k` (`approximant_eq_nums_div_dens`), which is (4.44) — an
  independent proof of `approximant_eq_convs` (previously imported from Mathlib's
  `convs_eq_convs'`). The same identity with `x = a_{k+1}/b_{k+1}+ ⋯` explains why the
  continuants can be extended one step at a time: the fraction is a Möbius transformation
  `x ↦ (P_k + P_{k−1}x)/(Q_k + Q_{k−1}x)` of its tail.
* **Exercise 4.27** (matrix form of the forward recurrence). **Answer.** Let
  `M_j = [[b_j, 1], [a_j, 0]]` and `N_k = [[Q_k, Q_{k−1}], [P_k, P_{k−1}]]` with the text's initial
  values `P₀ = 0, P₁ = a₁, Q₀ = 1, Q₁ = b₁` (Mathlib's continuants with `b₀ = 0`). Then
  `N_k M_{k+1} = [[Q_k b_{k+1} + Q_{k−1} a_{k+1}, Q_k], [P_k b_{k+1} + P_{k−1} a_{k+1}, P_k]] = N_{k+1}`
  by (4.44), and `N_1 = M_1`, so by induction `M_1 M_2 ⋯ M_k = N_k` for `k ≥ 1` (`cfProd_eq`). For
  `k = 0` the empty product is the identity, which is `N_0` once `P_{−1} := 1`, `Q_{−1} := 0`
  (`cfProd_zero`); these values are exactly what the recurrence needs to start, since then
  `P₁ = b₁P₀ + a₁P_{−1} = a₁` and `Q₁ = b₁Q₀ + a₁Q_{−1} = b₁`. Hence `f_k = P_k/Q_k` is the ratio of
  the two first-column entries of the product (`approximant_eq_cfProd`). *Remark (parallelism).*
  Matrix multiplication is associative, so the product over any segment of indices can be formed
  independently and the segments combined afterwards: `∏_{(i, i+m+n]} = ∏_{(i, i+m]} · ∏_{(i+m, i+m+n]}`
  (`cfProdRange_add`). With `p` processors each forms the product of `k/p` consecutive `M_j` and
  the `p` partial products are multiplied in a tree of depth `log₂ p`; with exact integer or
  rational `a_j, b_j` this is also the binary-splitting evaluation of §4.9 (the entries of a
  segment product of length `n` have `O(n log n)` bits, and the tree costs `O(M(k log k) log k)`
  instead of the `k` sequential full-precision operations of (4.44)); the final division `P_k/Q_k`
  is done once. Order matters: the `M_j` do not commute, so the segment products must be
  multiplied in index order.
* **Exercise 4.28** (`det [[Q_k, Q_{k−1}], [P_k, P_{k−1}]] = (−1)^k a_1 ⋯ a_k`). **Answer.** By
  Exercise 4.27 the matrix is `M_1 M_2 ⋯ M_k` with `M_j = [[b_j, 1], [a_j, 0]]`, and
  `det M_j = b_j · 0 − 1 · a_j = −a_j` (`det_cfStep`); the determinant is multiplicative, so
  `det (M_1 ⋯ M_k) = ∏_{j≤k} (−a_j) = (−1)^k a_1 ⋯ a_k` (`det_cfProdRange`, `det_cfProd`), i.e.
  `Q_k P_{k−1} − P_k Q_{k−1} = (−1)^k a_1 ⋯ a_k` (`det_continuants`; for `k = 0` with the convention
  of Exercise 4.27 the determinant of the identity is `1`, the empty product). Equivalently, by
  induction straight from (4.44): `Δ_k := P_k Q_{k−1} − P_{k−1} Q_k` satisfies `Δ_{k+1} = −a_{k+1} Δ_k`
  (`det_succ` in `ContinuedFractionEval.lean`), `Δ_1 = a_1`. Consequence: the difference of
  consecutive approximants is `f_k − f_{k−1} = Δ_k/(Q_k Q_{k−1}) = (−1)^{k−1} a_1 ⋯ a_k/(Q_k Q_{k−1})`,
  which is (4.45)–(4.46) (`diff_eq_det_div`, `diff_succ`): the sign alternates and the magnitude
  is computed without cancellation, the basis of the stopping rule and of Theorem 4.1.
* **Exercise 4.29** (prove (4.46)). **Answer.** `D_j = f_j − f_{j−1} = P_j/Q_j − P_{j−1}/Q_{j−1}
  = Δ_j/(Q_j Q_{j−1})` with `Δ_j = P_j Q_{j−1} − P_{j−1} Q_j` (`diff_eq_det_div`), and `D_1 = f_1 − f_0
  = a_1/b_1` (`diff_one`). By Exercise 4.28 (or directly from (4.44), `det_succ`),
  `Δ_j = −a_j Δ_{j−1}`, so `D_j/D_{j−1} = (Δ_j/Δ_{j−1}) · (Q_{j−1}Q_{j−2})/(Q_j Q_{j−1}) = −a_j Q_{j−2}/Q_j`,
  which is (4.46): `D_j = −a_j Q_{j−2} D_{j−1}/Q_j` (`diff_succ`). Equivalently, the closed form
  `D_k = (−1)^{k−1} a_1 a_2 ⋯ a_k/(Q_k Q_{k−1})` (`diff_eq_prod_div`) and the ratio of two
  consecutive closed forms (`diff_succ'`). Division by `Q_j` is harmless since `Q_j > 0` for
  positive coefficients (`dens_pos`). Why (4.46) matters: computing `D_j` as `P_j/Q_j − P_{j−1}/Q_{j−1}`
  subtracts two nearly equal numbers and loses `≈ log₂(|f|/|D_j|)` bits, whereas (4.46) builds
  `D_j` multiplicatively from positive quantities with a known sign `(−1)^{j−1}`, so the stopping
  test `|D_j| < ε` of §4.6 is reliable at low working precision.
* **Exercise 4.30** (prove Theorem 4.1). **Answer.** With `a_j, b_j > 0`: (i) `Q_j > 0` for all
  `j` (induction with (4.44), `dens_pos`); (ii) `D_1 = a_1/b_1 > 0` and, by (4.46),
  `D_j = −a_j Q_{j−2} D_{j−1}/Q_j`, so `D_j` has sign `(−1)^{j−1}` (`sign_diff`) and
  `|D_j| < |D_{j−1}|` because `Q_j = b_j Q_{j−1} + a_j Q_{j−2} > a_j Q_{j−2}` (`abs_diff_succ_lt`);
  (iii) hence `f_{2k+2} − f_{2k} = D_{2k+2} + D_{2k+1} > 0` since the positive `D_{2k+1}` dominates
  the negative `D_{2k+2}` (`approximant_even_lt_succ`), and symmetrically
  `f_{2k+3} − f_{2k+1} = D_{2k+3} + D_{2k+2} < 0` (`approximant_odd_succ_lt`): `(f_{2k})` is strictly
  increasing and `(f_{2k+1})` strictly decreasing (`approximant_even_strictMono`,
  `approximant_odd_strictAnti`); (iv) `f_{2k} < f_{2k+1}` (`D_{2k+1} > 0`), and comparing through
  `n = max(k, m)`, `f_{2k} ≤ f_{2n} < f_{2n+1} ≤ f_{2m+1}`: every even approximant is below every
  odd one (`approximant_even_lt_odd`); (v) if the fraction converges to `f`, the even
  subsequence increases to `f` and the odd one decreases to `f`, so `f_{2k} < f < f_{2m+1}`
  strictly (a strictly monotone sequence never attains its limit: `approximant_even_lt`,
  `lt_approximant_odd`); (vi) therefore `f` lies strictly between any two consecutive
  approximants `f_{m−1}, f_m` (one even, one odd; `approximant_between_consecutive`), and a point
  strictly inside an interval is within half its length of the midpoint:
  `|f − (f_{m−1} + f_m)/2| < |f_m − f_{m−1}|/2` (`abs_sub_midpoint_lt`). Packaged as `theorem_4_1`.
  The hypothesis that the fraction converges (`HasContFracValue`) is genuinely needed for (v)–(vi)
  and is proven here only in the sense of Mathlib's general theory (for (4.39)/(4.40) it is the
  unformalized Stieltjes result); (i)–(iv) are unconditional. Use: the midpoint of two consecutive
  backward-recurrence evaluations gives a certified error bound, the `(value, Ordering)` bracket of
  the `AzBigExpFloat` design.
* **Exercise 4.31** (the continued fraction (4.40) for `erfc`/`erf`). **Answer.** (4.40) is
  `erfc x = (e^{−x²}/√π) · 1/x+ (1/2)/x+ (2/2)/x+ (3/2)/x+ ⋯`, with `a₁ = 1`, `a_j = (j−1)/2`,
  `b_j = x`: positive coefficients for `x > 0` (`erfcCF_pos`), so Theorem 4.1 applies and
  consecutive approximants bracket the value. *How fast does it converge?* By (4.45)–(4.46),
  `|D_{k+1}| = a₁⋯a_{k+1}/(Q_{k+1}Q_k)` with `a₁⋯a_{k+1} = k!/2^k` (`erfcCF_prod_num`) and
  `Q_j = x Q_{j−1} + a_j Q_{j−2} ≥ x^j` (`erfcCF_dens_ge`), so `|D_{k+1}| ≤ k!/(2^k x^{2k+1})`
  (`erfcCF_abs_diff_le`). Compare with the asymptotic series (4.37), whose `k`-th normalized term
  is `(2k)!/(k! 4^k x^{2k}) · (1/x)`: since `(k!)² 2^k ≤ (2k)!` (`factorial_sq_mul_two_pow_le_factorial`),
  `|D_{k+1}| ≤ t_k` (`erfcCF_abs_diff_le_erfcTermMag`) — for `k ≪ x²` the fraction converges at
  least as fast as the asymptotic series, in fact with an extra factor `≈ 2^{−k}` (its steps are
  `≈ k!/2^k` against `(2k−1)‼/2^k`), and each backward-recurrence step `R_j = x R_{j+1} + a_{j+2} R_{j+2}`
  costs the same as a series term (one full multiplication by `x`, one small scalar). For
  `k ≳ x²` the asymptotic terms start to grow and (4.37) stalls at accuracy `≈ e^{−x²}`, whereas
  the fraction's steps keep shrinking (`abs_diff_succ_lt`), with the Stieltjes-type rate
  `|D_k| ≈ exp(−2√2 x√k)` for `k ≫ x²`, i.e. `k ≈ (m ln 2)²/(8x²)` terms for `m` bits.
  *Comparison with Algorithm Erf (4.2).* To get `erf x` to `n` bits one needs `erfc x` to
  `m = n − λ` bits, `λ ≈ x²/ln 2`; the asymptotic branch is usable iff `(m + ½) ln 2 < x²`, i.e.
  `x ≳ √(n ln 2/2) ≈ 0.59√n`, and just above that threshold it needs its full `≈ x² ≈ 0.35 n`
  terms; below it Algorithm Erf falls back to the series (4.22)/(4.23), which need `≈ e x²`
  terms (plus `≈ x²/ln 2` guard bits for (4.22) and for `erfc` itself). The fraction at the same
  `x` needs about `(m ln 2)²/(8x²) ≈ 0.06 n²/x² · (m/n)²` terms: at the threshold `x² ≈ 0.35n`,
  `m ≈ n/2`, this is `≈ 0.04n` terms against `0.35n` for the asymptotic series and `≈ 0.95n` for
  (4.23); somewhat below the threshold, say `x² ≈ 0.2n`, it is `≈ 0.15n` against `≈ 0.55n` series
  terms with extra precision, and the asymptotic branch is unavailable. So **yes**: there is a
  region, roughly `0.3√n ≲ x ≲ 0.6√n` (shrinking towards `x ≈ 1` as the series take over for
  small `x`, where `k ≈ 0.06 n²/x²` explodes), in which (4.40) beats every branch of Algorithm Erf,
  and above the threshold it remains at least as good as the asymptotic branch per term (the
  asymptotic branch keeps a small constant-factor edge only because its stopping index is known
  in advance and it needs no final division/bracket). For `erfc` itself (relative precision), the
  picture is the same with `m = n`: the asymptotic branch needs `x > √(n ln 2)` and the fraction
  fills the gap `√(n ln 2)/3 ≲ x ≲ √(n ln 2)` where the series would need `Ω(x²)` terms *and*
  `x²/ln 2` extra bits to beat the cancellation in `1 − erf`. Caveat: convergence of (4.40) to
  `erfc` (and the rate) is the unformalized Stieltjes theory; what is proven is the term-by-term
  comparison with (4.37) and the monotone shrinking of the steps.
* **Exercise 4.32** (evaluating (4.41) in `O(M(k) log k)` for bounded integer coefficients).
  **Answer.** By Exercise 4.27, `[[Q_k, Q_{k−1}], [P_k, P_{k−1}]] = M_1 M_2 ⋯ M_k` with
  `M_j = [[b_j, 1], [a_j, 0]]`, and `f_k = P_k/Q_k`. If `|a_j|, |b_j| ≤ B` are integers, every
  product of `n` consecutive `M_j` has integer entries bounded by `(2B)^n` (`cfStep_entry_le`,
  `cfProdRange_entry_le`: each multiplication by an `M_j` at most doubles the entry bound and
  multiplies it by `B`), so a segment product of length `n` has entries of at most
  `n log₂(2B) = O(n)` bits. Evaluate the product by binary splitting (`cfProdRange_add`): split
  the index range in half, form the two halves recursively, multiply the two `2×2` matrices.
  At depth `ℓ` of the recursion there are `2^ℓ` products of matrices with `O(k/2^ℓ)`-bit entries,
  each costing `8` integer multiplications of that size (`4` with Strassen, or `7`; the constant is
  irrelevant). In the quasi-linear model `M(m) = m lg m` the level costs `2^ℓ · 8M(ck/2^ℓ) ≤ 8M(ck)`
  (`two_pow_mul_quasiLinearCost_div_le`, `c = log₂(2B)`), so the `⌈lg k⌉` levels cost at most
  `8 ⌈lg k⌉ M(ck) = O(M(k) log k)` (`splitting_levels_cost_le`); in general the bound holds for any
  `M` with `M(2m) ≥ 2M(m)` (`sum_cost_le`, Exercise 4.1), the usual binary-splitting argument of
  §4.9. The leaves cost `O(k)` in all. Finally one division `P_k/Q_k` of `O(k)`-bit integers,
  `O(M(k))`, gives `f_k` exactly as a rational, or to any precision `n ≤ O(k)` bits by one
  floating-point division. Total `O(M(k) log k)`, against the `O(k M(k))` of the sequential forward
  or backward recurrence at `k`-bit precision (or `O(k M(n))` at a fixed working precision `n`).
  Rational coefficients with bounded numerators and denominators: clear the denominator of each
  `M_j` (multiply `M_j` by `d_j = lcm` of its two denominators, which scales `P_k, Q_k` by the same
  `∏ d_j` and leaves `f_k = P_k/Q_k` unchanged), giving integer matrices with entries `≤ B'` and the
  same analysis. For (4.39)/(4.40) the coefficients are not bounded (`a_j ≈ j/2`), but they have
  `O(log k)` bits, so the entries have `O(k log k)` bits and the cost is `O(M(k log k) log k)` — the
  same conclusion up to the logarithmic factor, as for the series in §4.9; with `x` an `n`-bit
  number (not a small rational) the entries of `M_j` carry `n` bits and the method reverts to
  `O(M(n) k)`-type costs, which is why §4.6 evaluates (4.39) by the backward recurrence instead.
* **Exercise 4.33** (normalizing Miller's algorithm by (4.54) or by (4.89)). **Answer.** Miller's
  backward recurrence produces `y_ν = c J_ν(x)(1 + ε_ν)` for `0 ≤ ν ≤ N` with `|ε_ν| ≤ ε` (the
  relative errors from the start-up defect and the rounding of the recurrence), and `c` is fixed
  from a normalization sum. *(4.54)* `J₀ + 2∑_{ν≥1} J_{2ν} = 1` (proven: `besselJ_even_sum`) gives
  `c ≈ y₀ + 2∑ y_{2ν}`, a linear sum whose terms, for `2ν < x`, are of size `≈ √(2/(πx))` and of
  *alternating, irregular signs* (the `J_{2ν}(x)` oscillate for `ν < x`), while the sum is `1`:
  the absolute error is `≤ ε ∑|t_ν|` (`abs_sum_perturbed_sub_le`), amplified by
  `κ₁ = ∑|t_ν|/|∑ t_ν| = ∑|t_ν|`. By Cauchy–Schwarz (`sum_abs_le_sqrt_card_mul_sum_sq`) and the
  identity (4.89) itself, `∑_{2ν≤N}|2J_{2ν}| ≤ √(2N ∑ 2J_{2ν}²)·… ≤ √(2(N+1))`, so `κ₁ ≤ √(2N) ≈ √x`
  (the terms beyond `ν ≈ x` are negligible): (4.54) loses at most `½ log₂ x + 1` bits, not more.
  *(4.89)* `J₀² + 2∑_{ν≥1} J_ν² = 1` gives `c² ≈ y₀² + 2∑ y_ν²`, a sum of *nonnegative* terms, whose
  relative error is `≤ 2ε + ε²` with no amplification at all (`abs_sum_sq_perturbed_sub_le`); the
  sign of `c` is not lost, because the recurrence is started with `y_N = 1 > 0` at `N > x`, where
  `J_N(x) > 0` (the first zero `j_{N,1}` exceeds `N`), so `c > 0`. Its tail also decays faster
  (`J_ν²` against `J_{2ν}`), though both sums are dominated by `ν ≲ x` and the start index `N`
  must anyway exceed `x` by `O(n^{…})` for the recurrence itself. *Costs.* (4.54) uses only the
  even indices, `N/2` additions and no multiplications; (4.89) needs `N` squarings, each a full
  `p`-bit multiplication, i.e. about as much work again as the recurrence (`y_{ν−1} = (2ν/x)y_ν −
  y_{ν+1}`: one multiplication by the precomputed `1/x` and a scalar multiplication per step).
  *Verdict.* Numerically (4.89) is preferable — positive terms, no cancellation, relative error
  `2ε + O(ε²)`, a bound that needs no knowledge of the sign pattern of the `J_{2ν}` — and it is
  the right choice at fixed (machine) precision or when a rigorous, assumption-free error bound is
  wanted. In arbitrary precision, however, (4.54)'s loss is provably at most `≈ ½ log₂ x` bits,
  which `⌈½ log₂ x⌉ + 2` guard bits absorb at negligible cost, while (4.89) roughly doubles the
  multiplication count; so for high-precision Bessel evaluation (4.54) with guard bits is the
  cheaper normalization, and (4.89) is the safer one. (4.89) itself follows from the generating
  function `e^{(x/2)(t − 1/t)} = ∑ J_ν t^ν` multiplied by its value at `1/t`: the constant term of
  the product is `∑_ν J_ν(x)² = 1`, i.e. `J₀² + 2∑_{ν≥1} J_ν² = 1` as `J_{−ν} = (−1)^ν J_ν`; this
  two-sided Cauchy product is not formalized (only `t = ±1`, i.e. (4.54), is).
* **Exercise 4.34** (the model recurrence `f_{ν−1} + f_{ν+1} = 2K f_ν`). **Answer.** `λ^ν` solves
  the recurrence iff `λ^{ν−1}(λ² − 2Kλ + 1) = 0`, i.e. iff `λ` is a root of `x² − 2Kx + 1`
  (`isConstRecSol_pow`). Solutions form a vector space (`IsConstRecSol.add`, `.smul`), and a
  solution is determined by `f₀, f₁` (two-step induction, `IsConstRecSol.eq_of_init`). For distinct
  roots `λ ≠ μ` the system `A + B = f₀`, `Aλ + Bμ = f₁` has the unique solution
  `A = (f₁ − μf₀)/(λ − μ)`, `B = (λf₀ − f₁)/(λ − μ)`, and `Aλ^ν + Bμ^ν` agrees with `f` at `0, 1`,
  hence everywhere (`IsConstRecSol.exists_eq_comb`). Vieta: `λμ = 1` and `λ + μ = 2K` in both
  cases; the discriminant is `4(K² − 1)`, nonzero as `K ≠ 1` (for `K = 1` the double root `1` gives
  the solutions `A + Bν`, excluded here). *Case `K > 1`:* `λ, μ = K ± √(K² − 1)` are real,
  `λμ = 1`, `λ > 1 > μ > 0` (`roots_of_one_lt`): one solution grows and the other decays
  geometrically. *Case `0 < K < 1`:* `λ, μ = K ± i√(1 − K²)` are complex conjugates with
  `|λ|² = K² + (1 − K²) = 1` (`roots_of_lt_one`): `λ = e^{±iθ}`, `cos θ = K`, and every real solution
  is `C cos(νθ + φ)`, bounded and oscillatory. *Insight for (4.53).* Near `ν ≈ Kx` the Bessel
  recurrence `f_{ν−1} + f_{ν+1} = (2ν/x) f_ν` has the slowly varying coefficient `2K`, so locally
  it behaves like the model: for `ν < x` (`K < 1`) both `J_ν` and `Y_ν` oscillate with comparable
  amplitude (`≈ √(2/(πx))`) and neither direction of the recurrence is unstable; for `ν > x`
  (`K > 1`) the solutions split into a geometrically decaying one (`J_ν ≈ μ^ν` direction) and a
  growing one (`Y_ν ≈ λ^ν`), so the forward recurrence loses `J_ν` to rounding (any admixture of
  `Y` is amplified by `λ ≈ 2K` per step) while the backward recurrence damps it — exactly the
  mechanism behind Miller's algorithm and the growth rates (4.55) (`λ = K + √(K² − 1) ≈ 2K` for
  large `K`, matching `Y_ν ~ (2ν/(ex))^ν` after accounting for the varying `K`).
* **Exercise 4.35** (rounding errors in the Bernoulli recurrences (4.59) and (4.60)). **Answer.**
  Write (4.59) as a convolution: `∑_{j≤k} C_j T_{k−j} = r_k` with `T_m = 1/(2m+1)!` (the
  coefficients of `sinh x/x`) and `r_k = 1/(2(2k)!)`. Computing `C_k = r_k − ∑_{j<k} C_j T_{k−j}` in
  precision `n`, the computed values `C̃_k` satisfy the same recurrence with perturbed right
  sides `r_k + ρ_k`, `|ρ_k| ≲ (k+1) 2^{−n} max_j |C̃_j T_{k−j}|` (each of the `k+1` terms rounded
  once; the terms are `O(|C_k|)` since `T_m ≤ 1/6` for `m ≥ 1`). The errors `e_k = C̃_k − C_k` then
  satisfy `∑_{j≤k} e_j T_{k−j} = ρ_k`, a linear recurrence whose solution is the convolution
  `e_k = ∑_{j≤k} ρ_j κ_{k−j}` with `κ` the convolution inverse of `T`: `κ(x²) · sinh x/x = 1`, i.e.
  `κ` has generating function `x/sinh x` (`error_propagation`, proven in `ℚ⟦X⟧` with `X` standing
  for `x²`: `mk e · mk T = mk ρ`, `mk κ · mk T = 1`, so `mk e = mk ρ · mk κ`). Explicitly
  `x/sinh x = x/tanh(x/2) − x/tanh x = 2S(x) − S(2x)`, so `κ_k = (2 − 4^k) C_k` (`bernoulliKernel`,
  `kernel_mul_sinh`: `(2S(x) − S(2x))(e^x − e^{−x}) = 2x`, obtained by rescaling (4.57) by `2`,
  multiplying through by `e^x` and cancelling `e^x` in the domain `ℚ⟦X⟧`; the coefficient of
  `x^{2k+1}` gives `∑_{j≤k} κ_j T_{k−j} = [k = 0]`, `kernel_conv_eq`). *(a)* The solution decays like
  `|C_k| ≍ (2π)^{−2k}` (`2/(2π)^{2k} ≤ |C_k| ≤ (π²/3)/(2π)^{2k}`, `abs_scaledBernoulli_ge/le`, from
  `1 ≤ ζ(2k) ≤ π²/6`), but the kernel only like `|κ_k| = (4^k − 2)|C_k| ≍ π^{−2k}`
  (`abs_bernoulliKernel_eq`): the radius of convergence of the propagation operator `x/sinh x` is
  `π`, that of the solution `2π`. Hence the rounding error `ρ_0 ≈ 2^{−n}` made at the first step
  (and the error of any early step `j`, `≈ 2^{−n}(2π)^{−2j}`) arrives in `C_k` as
  `ρ_0 κ_k`, whose size relative to `C_k` is `(4^k − 2)·6/π² ≈ 0.6 · 4^k` at least
  (`kernel_amplification_ge`): the relative error of `C_k` is of order `4^k 2^{−n}`, growing by two
  bits per step; summing over `j`, `∑_j 2^{−n}(2π)^{−2j} π^{−2(k−j)} (2π)^{2k} = 2^{−n} 4^k ∑_j 4^{−j}
  ≈ (4/3) 4^k 2^{−n}`, dominated by the first steps. *(b)* (4.60) reads, after multiplying by `4^k`,
  `∑_{j≤k} D_j T_{k−j} = 1/(2k)!` with `D_j = 4^j C_j`: the *same* convolution and the same kernel
  `κ`, but now for the sequence `D_k ≍ π^{−2k}` which decays exactly as fast as `κ`. A rounding
  error at step `j`, `|ρ_j| ≲ (j+1) 2^{−n} |D_j|`, reaches `D_k` as `ρ_j κ_{k−j}` with
  `|κ_{k−j}| |D_j| ≤ 4^{k−j}|C_{k−j}| 4^j |C_j| ≤ (π²/3)² 4^k/(2π)^{2k} ≤ (π⁴/18) |D_k|`
  (`abs_bernoulliKernel_le`, `kernel_amplification_le`): relative amplification `≤ π⁴/18 ≈ 5.4`,
  a constant. Summing the `k` steps, each contributing `O(j 2^{−n})`, the relative error of
  `D_k = 4^k C_k` (and of `C_k`, an exact power of two away) is `O(k² 2^{−n})`. In the
  generating-function picture: (4.59) inverts `sinh x/x` (radius `π`) to produce a series of
  radius `2π`, so noise at radius `π` is magnified by `(2π/π)^{2k} = 4^k`; (4.60) inverts
  `sinh(x/2)/(x/2)` (radius `2π`), the same radius as the solution, so the noise is only
  amplified polynomially — the general principle for choosing a numerically stable recurrence.
* **Exercise 4.36** ((4.57) from (4.56), and (4.62)). **Answer.** *(4.57).* Let
  `f(x) = x/(e^x − 1) + x/2`. Then `f(−x) = −x/(e^{−x} − 1) − x/2 = x e^x/(e^x − 1) − x/2`, and
  `f(−x) − f(x) = x(e^x − 1)/(e^x − 1) − x = 0`: `f` is even (`div_exp_sub_one_add_half_even`). By
  (4.56), `f(x) = ∑_k B_k x^k/k! + x/2 = 1 + (B_1 + 1/2) x + ∑_{k≥2} B_k x^k/k!`; evenness forces
  the odd coefficients to vanish, so `B_1 = −1/2` and `B_{2j+1} = 0` for `j ≥ 1`
  (`bernoulli_odd_eq_zero'`, Mathlib's `bernoulli_eq_zero_of_odd`), and what remains is
  `f(x) = ∑_k B_{2k} x^{2k}/(2k)! = ∑_k C_k x^{2k}`, which is (4.57) (`scaledBernoulliPowerSeries_eq`:
  the series `S = B(x) + x/2` has coefficient `C_k` at `x^{2k}` and `0` at `x^{2k+1}`). The closed
  form: `x/(e^x − 1) + x/2 = (x/2)(e^x + 1)/(e^x − 1) = (x/2)/tanh(x/2)` since
  `tanh(x/2) = (e^x − 1)/(e^x + 1)` (`div_exp_sub_one_add_half`, `tanh_half_eq`). *(4.62).* From
  (4.57), `x/tanh x = ∑ C_k (2x)^{2k} = ∑ 4^k C_k x^{2k}`, so
  `tanh x = 1/tanh x − 2/tanh(2x)` … more directly `tanh x = coth x − 2 coth 2x` gives
  `x tanh x = ∑_k (4^k − 16^k) C_k x^{2k}`, i.e. `tanh x = ∑_{k≥1} (4^k − 16^k) C_k x^{2k−1}`
  (`X_mul_tanhSeries`, `coeff_tanhSeries_odd`), and `tan x = tanh(ix)/i` flips the sign of every
  other coefficient: `tan x = ∑_{k≥1} (−1)^{k−1}(16^k − 4^k) C_k x^{2k−1}`. Comparing with (4.61),
  `T_k/(2k−1)! = (−1)^{k−1}(16^k − 4^k) B_{2k}/(2k)!`, hence
  `T_k = (−1)^{k−1} 4^k (4^k − 1) B_{2k}/(2k) = (−1)^{k−1} 2^{2k}(2^{2k} − 1) B_{2k}/(2k)`, which is
  (4.62) (`tangentNumber_eq_bernoulli'`, the text's indexing of `tangentNumber_eq_bernoulli`). In
  `TangentNumbers.lean` the step `tan x = tanh(ix)/i` is replaced by a formal argument: the
  sign-twisted series satisfies the same ODE `y' = 1 + y²` with `y(0) = 0` as the series of
  Taylor coefficients of `tan`, and such a solution is unique (`eq_of_derivative_eq_one_add_sq`).
* **Exercise 4.37** (bit sizes of `T_k` and of `B_{2k}`). **Answer.** *(a)* From (4.62) and
  `|B_{2k}| = 2(2k)! ζ(2k)/(2π)^{2k}` (`abs_bernoulli_two_mul_eq`),
  `|T_k| = 4^k(4^k − 1)|B_{2k}|/(2k) = 2(4^k − 1)(2k−1)! ζ(2k)/π^{2k}` (`abs_tangentNumber_eq`), and
  as `1 ≤ ζ(2k) ≤ π²/6`, `4^k/2 ≤ 4^k − 1` and `4^k ≤ π^{2k}`:
  `(4/π²)^k (2k−1)! ≤ |T_k| ≤ (π²/3)(2k−1)!` (`abs_tangentNumber_bounds`). Stirling in the form
  `m ln m − m ≤ ln m! ≤ m ln m − m + 1 + ½ ln m` (`log_factorial_bounds`, from
  `√(2πm)(m/e)^m ≤ m! ≤ e√m (m/e)^m`) with `m = 2k` and `(2k−1)! = (2k)!/(2k)` gives
  `2k ln k − 4k − ln(2k) ≤ ln|T_k| ≤ 2k ln k + 3` (`log_abs_tangentNumber_bounds`; the constants
  come from `−2 ≤ ln(4/π²)` and `ln(π²/3) ≤ 2`). Dividing by `2k ln k`, both sides tend to `1`:
  the number of bits `lg|T_k| ∼ 2k lg k`, i.e. `T_k` has about as many bits as `(2k)!` — the
  factor `(4/π²)^k ≈ 2^{−1.3k}` only shifts the count by `O(k)`. *(b)* Write `B_{2k} = N/D` in
  lowest terms. The denominator is small: `D ∣ 4^k(4^k − 1)` (`bernoulli_den_dvd`, from (4.62) with
  `T_k ∈ ℤ`; by von Staudt–Clausen `D = ∏_{(p−1)∣2k} p` is in fact much smaller still), so
  `ln D ≤ 4k ln 2` (`log_bernoulli_den_le`), `O(k)` bits. The numerator carries the size:
  `|N| = |B_{2k}| D`, so `ln|N| = ln|B_{2k}| + ln D` with `ln|B_{2k}| = ln 2 + ln(2k)! + ln ζ(2k)
  − 2k ln(2π) = 2k ln k − 2k(1 + ln π) + O(ln k)`; altogether
  `2k ln k − 8k ≤ ln|N| + ln D ≤ 2k ln k + 6k + 3` (`log_bernoulli_num_den_bounds`). Hence the
  exact rational `B_{2k}` also needs `∼ 2k lg k` bits, essentially all in the numerator, and the
  same holds for the scaled `C_k = B_{2k}/(2k)!`'s *denominator* (`(2k)! D/gcd`, `∼ 2k lg k` bits)
  while its numerator is tiny — which is why §4.7.2 prefers the integer tangent numbers (one
  `∼ 2k lg k`-bit integer, computed by an integer-only recurrence) to rational Bernoulli numbers
  (a `∼ 2k lg k`-bit numerator plus a denominator needing a gcd), and why either representation
  of `B_2, …, B_{2m}` costs `Θ(m² log m)` bits in total.
* **Exercise 4.38** (correctness of Algorithm TangentNumbers from (4.63)). **Answer.** The
  algorithm is the recurrence (4.63) `p_{n,j} = (j−1) p_{n−1,j−1} + (j+1) p_{n−1,j+1}` run on the
  nonzero coefficients only, stored diagonally in one array. Since `p_{n,j} = 0` when `n + j` is
  even, `P_n` has only the coefficients `p_{n,j}` with `j ≡ n + 1 (mod 2)`, and the ones we want are
  `T_j = p_{2j−1,0}`. *Invariant.* Before pass `k` (`k = 2, …, m`) the array holds
  `T_1, …, T_{k−1}` in positions `1, …, k−1` and `A_j = p_{j+k−3, j−k+2}` in positions
  `j = k, …, m` (the coefficients on the diagonal `n − j = 2k − 5`); initially (`k = 2`)
  `A_j = p_{j−1, j} = (j−1)!` by `p_{n,n+1} = n!` (`coeff_tanDerivPoly_top`), which is the first
  loop `T_1 = 1`, `T_k = (k−1) T_{k−1}`. Pass `k` runs `j = k, …, m` in increasing order and sets
  `A_j ← (j−k) A_{j−1} + (j−k+2) A_j`; when position `j` is reached, `A_{j−1}` has already been
  replaced by `p_{j+k−3, j−k}` (for `j = k` this is `T_{k−1} = p_{2k−3,0}`, untouched) while `A_j`
  still holds `p_{j+k−3, j−k+2}`, so by (4.63) with `n = j+k−2` and index `j−k+1`:
  `(j−k) p_{j+k−3, j−k} + (j−k+2) p_{j+k−3, j−k+2} = p_{j+k−2, j−k+1}` (`tangentStep_eq_coeff`).
  After the pass the array holds `p_{j+k−2, j−k+1}` in positions `j ≥ k`, i.e. the diagonal
  `n − j = 2k − 3`, which is the invariant for `k + 1`; and position `k` now holds
  `p_{2k−2, 1} = p_{2k−1, 0} = T_k` by the `j = 0` case of (4.63) (`p_{n+1,0} = p_{n,1}`,
  `coeff_tanDerivPoly_succ_zero`), so it is finished and never touched again (`tangentPass_spec`,
  `tangentOuter_spec`). After pass `m` all positions hold `T_1, …, T_m`
  (`tangentNumbersModel_eq`, `algorithm_tangentNumbers_correct`). Each pass therefore advances the
  stored diagonal by one `n`-step for all `j` at once, using the in-place order of evaluation to
  supply the already-updated left neighbour, which is why the inner loop must run upwards in
  `j`. All quantities are nonnegative integers (`coeff_tanDerivPoly_nonneg`), so there is no
  cancellation and the algorithm is also usable in floating point with the stated relative
  accuracy. Cost: `∑_{k=2}^m (m − k + 1) ≈ m²/2` updates on integers of up to `∼ 2m lg m` bits
  (Exercise 4.37).
* **Exercise 4.39** (Algorithm TangentNumbers costs `O(m³ log m)`). **Answer.** The algorithm
  performs `∑_{k=2}^{m} (m − k + 1) = m(m−1)/2 ≈ m²/2` updates `T_j ← (j−k)T_{j−1} + (j−k+2)T_j`,
  each two multiplications of an array entry by a small integer (`< 2m`) and one addition, hence
  `O(log T)` bit operations by the exercise's assumption, where `T` is the size of the entries
  involved. Those entries are the intermediate coefficients `p_{n,i}` with `n = j + k − 3 ≤ 2m − 3`
  (Exercise 4.38), and they are bounded by the final sizes: `p_{n,i} ≤ P_n(1) = ∑_i p_{n,i}`
  (nonnegative coefficients, `coeff_tanDerivPoly_le_eval_one`), and `P_{n+1}(1) = P_n'(1)·2 ≤
  2(n+1)P_n(1)` because `P_n'(1) = ∑ i p_{n,i} ≤ (n+1)P_n(1)` (`deg P_n = n+1`), so
  `P_n(1) ≤ 2^n (n+1)!` (`eval_one_tanDerivPoly_le`). With Exercise 4.37's `size((n+1)!) ≤
  (n+1)(lg(n+1) + 1)` this gives every entry at most `n + (n+1)(lg(n+1) + 1) ≤ 2m(lg(2m) + 2)`
  bits (`size_coeff_tanDerivPoly_le`), i.e. `O(m log m)` — the same order as the final `T_m`
  (`∼ 2m lg m` bits, Exercise 4.37), as expected since `P_n(1) = (d/dx)^n tan(x)|_{x=π/4} ≈ n!(4/π)^n`
  and `T_j = p_{2j−1,0}` is the largest-order entry. Summing, the bit cost is at most
  `m² · 2m(lg(2m) + 2) = O(m³ log m)` (`tangentAlgorithmBits`, `tangentAlgorithmBits_le`). It is
  also `Ω(m³ log m)`: the last `≈ m²/8` updates (`j, k ≥ m/2`) act on entries of `Θ(m log m)` bits
  (`p_{n,i} ≥ p_{n,0}`-type lower bounds from `T_k ≥ (2k−1)!(4/π²)^k`), so the bound is tight; the
  output itself has `∑_j 2j lg j ≈ m² lg m` bits, and the factor `m` is the number of passes
  each entry goes through. (Faster: Exercise 4.47 / §4.12 mention `O(m² log^{2+ε} m)` methods via
  the zeta values or `B_{2k}` modulo primes; our `AzNat` implementation would use this `O(m³ log m)`
  algorithm since `m` is small, `≈ 0.35 n` for `Γ` at `n` bits, Exercise 4.21.)
* **Exercise 4.40** (Algorithm SecantNumbers). **Answer.** With `s = sec x`, `t = tan x`:
  `Ds = st`, `Dt = 1 + t²`, so `Dⁿ sec x = Q_n(tan x) sec x` with `Q_0 = 1` and
  `Q_{n+1} = t Q_n + (1 + t²) Q_n'` (`secDerivPoly`, `iteratedDeriv_sec`, proven like
  `iteratedDeriv_tan` with the product rule and `D(1/cos) = sin/cos²`), hence
  `S_k = D^{2k} sec(0) = Q_{2k}(0) = q_{2k,0}` (`secantNumber`, `iteratedDeriv_sec_zero`), the
  secant (Euler) numbers `1, 1, 5, 61, 1385, …`. Coefficients: `q_{n+1,j} = j q_{n,j−1} + (j+1) q_{n,j+1}`
  (the `t Q_n` term contributes `q_{n,j−1}`, `Q_n'` contributes `(j+1) q_{n,j+1}`, `t² Q_n'`
  contributes `(j−1) q_{n,j−1}`; `coeff_secDerivPoly_succ`, `_succ_zero`), nonnegative, `q_{n,j} = 0`
  for `j > n` and `q_{n,n} = n!` (`coeff_secDerivPoly_top`), `q_{n,j} = 0` for `n + j` odd. Compared
  with the tangent recurrence `p_{n+1,j} = (j−1) p_{n,j−1} + (j+1) p_{n,j+1}`, the first coefficient
  is `j` instead of `j−1`, which is exactly the difference between the two algorithms' inner
  updates (`(j−k) S_{j−1} + (j−k+1) S_j` against `(j−k) T_{j−1} + (j−k+2) T_j`). *Verification.*
  Invariant before pass `k` (`k = 1, …, m`): positions `j < k` hold `S_j`, position `j ≥ k` holds
  `q_{j+k−1, j−k+1}`, the diagonal `n − j = 2k − 2`. Initially (`k = 1`) `A_j = j! = q_{j,j}`, which
  is the first loop `S_0 = 1`, `S_k = k S_{k−1}`. Pass `k` runs `j = k+1, …, m` upwards and sets
  `A_j ← (j−k) A_{j−1} + (j−k+1) A_j`, where `A_{j−1}` already holds `q_{j+k−1, j−k−1}` (for
  `j = k+1` this is the untouched `A_k = q_{2k−1,1} = q_{2k,0} = S_k`) and `A_j` still holds
  `q_{j+k−1, j−k+1}`, so the update is the recurrence at `n = j+k−1`, index `j−k`:
  `(j−k) q_{n, j−k−1} + (j−k+1) q_{n, j−k+1} = q_{n+1, j−k}` (`secantStep_eq_coeff`). After the pass
  position `j ≥ k+1` holds `q_{j+k, j−k}`, the diagonal `n − j = 2k`, i.e. the invariant for
  `k + 1`, and position `k` holds `q_{2k−1,1} = q_{2k,0} = S_k` without needing an update — which
  is why the inner loop starts at `j = k+1`, one later than in Algorithm TangentNumbers
  (`secantPass_spec`, `secantOuter_spec`). After pass `m`, positions `0, …, m` hold `S_0, …, S_m`
  (`secantNumbersModel_eq`; `secantNumbersModel_three` checks `1, 1, 5, 61` by `decide`). As for
  the tangent numbers, everything is a nonnegative integer, `S_k ∼ 2(2k)!(2/π)^{2k+1}` has
  `∼ 2k lg k` bits (poles of `sec` at `±π/2`), and the algorithm costs `O(m³ log m)`.
* **Exercise 4.41** (Harvey: Bernoulli numbers by a power-series reciprocal in
  `O(n² (log n)^{2+ε})`). **Answer.** *Identity.* `x/(e^x − 1) = 1/E(x)` with
  `E(x) = (e^x − 1)/x = ∑_{k≥0} x^k/(k+1)!`, so `∑ B_k x^k/k! = E(x)^{−1}`
  (`bernoulliPowerSeries_mul_recipSeries`, from Mathlib's `B(x)(e^x − 1) = x` by cancelling `x`).
  *Algorithm.* Let `R(x) = ∑_{k≤n} r_k x^k` be `E^{−1} mod x^{n+1}`, `r_k = B_k/k!`.
  (1) Compute `R` by Newton's iteration for the reciprocal, `R_0 = 1`,
  `R_{j+1} = R_j (2 − E R_j) mod x^{2^{j+1}}`: if `R_j ≡ E^{−1} mod x^{2^j}` then
  `1 − E R_{j+1} = (1 − E R_j)²` is divisible by `x^{2^{j+1}}` (`newton_reciprocal_step`,
  `newton_reciprocal_step_dvd`), so `⌈lg(n+1)⌉` steps give `R`, and since each `R_j` is the exact
  truncation of `E^{−1}`, every intermediate coefficient is a true `r_k`. (2) Do the arithmetic on
  integers: the coefficients of `E` are `1/(k+1)!`, i.e. `E_int := (n+1)!·E mod x^{n+1} ∈ ℤ[x]` with
  coefficients `(n+1)!/(k+1)! = (k+2)⋯(n+1)` of `O(n log n)` bits; the coefficients of `R` have
  `den(B_k/k!) ∣ k!·den B_k` with `den B_k ∣ 4^k(4^k − 1)` (Ex. 4.37) — in fact
  `(B_k/k!)·k!·den B_k = num B_k` (`scaled_coeff_eq_num`) — so with `L := n!·4^n·(4^n − 1)` (or
  simply `L := n!(n+1)!`, as `den B_k` is squarefree with primes `≤ k+1`) the series
  `S := L·R mod x^{n+1}` is in `ℤ[x]` with coefficients `|s_k| ≤ L` of `O(n log n)` bits. The
  Newton step in scaled form is `S_{j+1} = (2 L S_j − E_int S_j²) / ((n+1)!·L)` truncated to
  `2^{j+1}` terms, where the division is exact (the result is the integer `L R_{j+1}`); it costs
  two polynomial products of length `≤ 2^{j+1} ≤ 2n` with `O(n log n)`-bit coefficients plus
  `O(n)` exact divisions of `O(n log n)`-bit integers. (3) Recover `B_k = k!·s_k/L`, `n` exact
  divisions. *Cost.* A product of two polynomials of length `≤ 2n` with `b = O(n log n)`-bit
  coefficients is one integer multiplication of `O(n·b) = O(n² log n)` bits by Kronecker
  substitution (pack the coefficients at `2b + lg n` bits), i.e. `M(n² log n)`; the Newton steps
  have geometrically growing lengths so their total is `O(M(n² log n))`; the `O(n)` exact
  divisions and the final `k!·s_k/L` cost `O(n M(n log n)) = O(n² log n · polylog)`, dominated. With
  `M(m) = O(m log m · 2^{O(log* m)})` (or `m log m log log m`), `M(n² log n) = O(n² log n · log(n² log n)
  · loglog) = O(n² (log n)^{2+ε})`; in the quasi-linear model exactly `M(n² lg n) ≤ 3 n² (lg n)²`
  (`quasiLinearCost_sq_log_le`, using `lg(n² lg n) = 2 lg n + lg lg n ≤ 3 lg n`). This beats the
  `O(n³ log n)` of the recurrences (4.58)–(4.60) and Algorithm TangentNumbers (Ex. 4.39) and is
  quasi-optimal, since the output `B_0, …, B_n` itself has `Θ(n² log n)` bits (Ex. 4.37). *Remarks.*
  (i) Numerically the scaled Newton iteration is exact integer arithmetic, so there is no stability
  issue, unlike (4.59). (ii) Only the even `B_{2k}` are nonzero (`B_1 = −1/2`), so one may instead
  invert `∑ x^k/(2k+1)!` (the series `sinh(√x)/√x`) in the variable `x²`, halving the lengths, which
  is (4.60)'s generating function `(x/2)/tanh(x/2)` in disguise. (iii) The same reciprocal gives
  the tangent numbers through (4.62), or directly from `tan = sin/cos` by one series division.
  (iv) Harvey's own multimodular algorithm computes a single `B_n` in `O(n² (log n)^{2+ε})` with
  `O(n log n)` space by working modulo many word-size primes with the `(4.59)`-type sum over
  `ℤ/p` and CRT; the power-series version above computes all of `B_0, …, B_n` in the same time.
* **Exercise 4.42** (Algorithm SeriesExponential; Stirling's series for `n!`). **Answer.**
  *(a)* Let `A = ∑_{k≥1} a_k x^k` and let `B = ∑ b_k x^k` be the output. The recurrence
  `k b_k = ∑_{j=1}^k j a_j b_{k−j}` is exactly the coefficient of `x^{k−1}` in `B' = A' B`
  (`derivative_mk_seriesExp`): `(k b_k) = [x^{k−1}](A'B) = ∑_{j} (j a_j)(b_{k−j})`. Together with
  `b_0 = 1` this is the ODE `B' = A'B`, `B(0) = 1`, whose unique formal solution is `exp A`
  — indeed `(log B)' = B'/B = A'` and `log B` has zero constant term, so `log B = A` in the sense
  of Exercise 4.1 (`logSeries_mk_seriesExp`, from `logSeries_unique`). Since `b_k` involves only
  `a_1, …, a_k`, the first `m+1` output coefficients depend only on `a_1, …, a_m`, so
  `B = exp(A) + O(x^{m+1})`. Cost: `∑_k k = O(m²)` multiplications (or `O(M(m))` by a Newton
  iteration for the exponential, Exercise 4.1 / §4.2.3, when `m` is large). Numerically the
  algorithm is the same forward recurrence as for the reciprocal and inherits its stability only
  when the coefficients do not alternate wildly; here (b) the `a_j` alternate and grow, so the
  `b_k` suffer the same `4^k`-type amplification as (4.59) if computed in floating point —
  compute them exactly as rationals.
  *(b)* From (4.38), `ln Γ(z) = (z − ½) ln z − z + ½ ln(2π) + ∑_{k≥1} B_{2k}/(2k(2k−1)) z^{−(2k−1)}`,
  so `Γ(z) = √(2π) z^{z−½} e^{−z} exp(A(1/z))` with `A(x) = ∑_{k≥1} a_{2k−1} x^{2k−1}`,
  `a_{2k−1} = B_{2k}/(2k(2k−1))`, `a_{2k} = 0` (`stirlingLogCoeff`; `stirlingTerm_eq_stirlingLogCoeff`
  identifies the terms of (4.38) with `a_j/x^j`), and `n! = n Γ(n) = (n/e)^n √(2πn) exp(A(1/n))`.
  Hence the `b_k` of `n! ∼ (n/e)^n √(2πn) ∑ b_k/n^k` are produced by SeriesExponential applied to
  `a_1 = 1/12, a_2 = 0, a_3 = −1/360, a_4 = 0, a_5 = 1/1260, …` (`stirlingCoeff`):
  `b_0 = 1`, `b_1 = 1/12`, `b_2 = 1/288`, `b_3 = −139/51840`, `b_4 = −571/2488320`, …
  (`stirlingCoeff_zero/one/two/three`), the classical Stirling coefficients. The Bernoulli inputs
  come from §4.7.2 (tangent numbers and (4.62)) or Exercise 4.41, and the `O(m²)` rational
  operations of the exponential are negligible next to computing them; as an asymptotic series
  the result is again divergent, with the same `k ≈ πn` optimal truncation and `≈ e^{−2πn}`
  accuracy floor as (4.38), because `exp` of the asymptotic series is the asymptotic series of
  `exp` (`b_k ∼ (−1)^{…}(2k−2)!/(2π)^{2k} ·` const, from the nearest singularities).
  *(c)* Not for high precision. (i) The series `∑ b_k/x^k` is no more accurate than (4.38): its
  attainable precision is still `≈ 2πx` bits at the same number of terms, so the argument shift
  `x ↦ x + δ` of Exercise 4.21 is needed anyway, and the shift is natural for `ln Γ` (a sum of
  `δ` logarithms, or one product `∏(x+i)` followed by one `ln`) but not for `Γ` directly. (ii) What
  it saves is one `exp` evaluation, `O(M(n) log n)`, which is negligible next to the
  `O(n M(n))` of the `≈ 0.35n` series terms (Exercise 4.21); in exchange the `b_k` are harder to
  obtain than the `B_{2k}` (one more `O(m²)` pass over `O(m log m)`-bit rationals, with
  denominators `12, 288, 51840, 2488320, …` growing like `(2k)!·2^{O(k)}`), they have no closed
  form or integer recurrence like (4.62)/(4.63), and the series in `1/x` has all powers (odd and
  even), twice as many terms as (4.38) for the same accuracy. (iii) Error control is worse: in
  the `ln Γ` form the remainder bound of (4.38) (first omitted term, same sign) translates
  directly into a relative error of `Γ` (Exercise 4.21), while the exponentiated series has no
  such simple remainder estimate. (iv) The exponentiated form offers nothing for the
  cancellation-free evaluation of `1/Γ` or for complex `z` (Exercise 4.22). Where it *is* useful:
  fixed low precision (double/quad), where a handful of precomputed `b_k` evaluate `Γ` or `n!`
  with one Horner scheme and no `exp`/`ln` call (the classical Stirling formula with correction
  terms), and for exact combinatorial asymptotics of `n!` where the rational `b_k` are wanted as
  such. For `AzBigExpFloat` the `ln Γ` route of Exercise 4.21 stays the plan.
* **Exercise 4.43** (second-order AGM logarithm, `x ≥ 2^{n/4}`). **Answer.** *Expansion.* Write
  `L = ln(4/k)`, `K = K(k)`, `K' = K(k') = (π/2)/AGM(1,k)` (4.68). From (4.69)
  `K = (π/2)(1 + k²/4) + ε₁`, `|ε₁| ≤ A k⁴`, and (4.70) `K' = (2/π) L K − k²/4 + ε₂`,
  `|ε₂| ≤ B k⁴`: `K' = L(1 + k²/4) − k²/4 + (2/π)Lε₁ + ε₂`, and solving for `L` to second order,
  `L = (1 − k²/4) K' + k²/4 + E`, exactly `E = (L − 1)k⁴/16 − (1 − k²/4)((2/π)Lε₁ + ε₂)`, so
  `|E| ≤ k⁴((1/16 + 2A/π) L + 1/16 + B) = O(k⁴ ln(4/k))` (`second_order_deduction`). The proven
  (4.69) bound `(π/2)(1 + k²/4) ≤ K ≤ (π/2)(1 + k²/4 + 3k⁴/8)` (`ellipticK_bounds`, `k² ≤ 1/2`) gives
  `A = 3π/16`, hence `|E| ≤ k⁴((7/16) L + 1/16 + B)` (`second_order_expansion`); the second-order
  constant `B` of (4.70) is not proven (only the first order is, `abs_ellipticK_sqrt_sub_log_le`),
  so it enters as a hypothesis; the classical expansion `K' = (2/π)K ln(4/k) − k²/4 − 21k⁴/128 − …`
  gives `B ≈ 21/128`. *Effective bound ("any means").* Numerically, with double-precision AGM:

  | `k` | `E/k⁴` | `−(5/64) ln(4/k) + 13/128` |
  |---|---|---|
  | `1/2` | `−0.0767` | `−0.061` |
  | `1/8` | `−0.1714` | `−0.169` |
  | `1/32` | `−0.2777` | `−0.278` |
  | `1/128` | `−0.3858` | `−0.386` |
  | `1/256` | `−0.4400` | `−0.440` |

  so `E = −(5/64) k⁴ ln(4/k) + (13/128) k⁴ + O(k⁶ ln k)`, in agreement with the series
  (`−k⁴/16 + Lk⁴/16 − (9/64)Lk⁴ + 21k⁴/128 = (−5L/64 + 13/128)k⁴` from `ε₁ ≈ (9π/128)k⁴`,
  `ε₂ ≈ −21k⁴/128`), and the effective bound `|E| ≤ (5/64) k⁴ ln(4/k)` holds for `0 < k ≤ 1/2`
  (the two terms have opposite signs and `13/128 < (5/64) ln 8`). *Algorithm.* With `k = 4/x`:
  `ln x = (1 − 4/x²)·(π/2)/AGM(1, 4/x) + 4/x² + E`, `|E| ≤ (5/64)(4/x)⁴ ln x = 20 ln x/x⁴`
  (`agmLog2`, `abs_agmLog2_sub_log_le` with `c₁ = 5/64`, `c₂ = 0`, for `x ≥ 8`); the correction costs
  one extra multiplication and two cheap operations on top of the first-order formula (4.71), and
  the AGM itself is unchanged. For `n` bits one needs `20 ln x / x⁴ ≤ 2^{−n}`, i.e.
  `x⁴ ≥ 20 (ln x) 2^n` (`agmLog2_precision`: `256(c₁ ln x + c₂)2^n ≤ x⁴`), which holds as soon as
  `x ≥ 2^{n/4} (20 ln x)^{1/4}`, e.g. `x ≥ 2^{n/4 + 2}` for all `x ≤ 2^{2^{8}}`: **`x ≳ 2^{n/4}`**
  instead of the `x ≳ 2^{n/2}` of (4.71). So: scale `x ← 2^ℓ x` (or square `ℓ` times) only up to
  `2^{n/4}` rather than `2^{n/2}`, run the AGM with `k = 4/x ≥ 2^{2−n/4}` (`≈ lg(n/4) + lg n`
  iterations instead of `lg(n/2) + lg n`, one fewer, by `agm_log_iterations`), and finish with
  the second-order correction; the saving is one AGM iteration and half the shift, i.e. a few
  percent — the real gain of the next step, the exact theta formula of §4.8.3/§4.8.4
  (`sasaki_kanada`), is that *no* truncation error remains and `k` can be `O(1)`, which is why
  that is the planned `AzBigExpFloat` route. (In the same way (4.69)/(4.70) to order `k^{2m}` would give
  `x ≥ 2^{n/(2m)}`, at the price of the full expansions of `K` and `K'`.)
* **Exercise 4.44** (`π` and `ln 2` from (4.71)). **Answer.** (4.71) in its proven form is
  `|(π/2)/AGM(1,k) − ln(4/k)| ≤ (k²/4)(2 − ln k)` for `0 < k ≤ 1` (`abs_pi_div_AGM_sub_log_le`,
  (4.73)). Two evaluations of the *same* kind do not separate `π` from `ln 2`: at `x = 2^m` and
  `x = 2^{2m}` both sides are proportional to `(2/π) ln 2`, and the ratio is exactly `2`. One of
  the two logarithms must be known exactly, and the natural choice is `ln e^j = j`: `e^j` for an
  integer `j` is cheap (the exponential series by binary splitting, §4.9, `O(M(n) log² n)`, or
  `e` once and `j` squarings/multiplications). *`π`.* Turn (4.71) around: `π ≈ 2 ln(4/k)·AGM(1,k)`
  with `|2 ln(4/k) AGM(1,k) − π| ≤ 2 AGM(1,k)·(k²/4)(2 − ln k) ≤ (k²/2)(2 − ln k)` (as `AGM(1,k) ≤ 1`,
  `abs_two_mul_log_mul_AGM_sub_pi`); with `k = 4e^{−j}`, i.e. `x = e^j`, this is
  `|2j · AGM(1, 4e^{−j}) − π| ≤ 8 e^{−2j}(j + 2 − ln 4)` (`abs_pi_approx_exp`), so `j ≈ (n ln 2)/2 +
  ½ lg j ≈ 0.35n` gives `π` to `n` bits with one AGM of `≈ 2 lg n` iterations (`agm_log_iterations`)
  and one exponential; the error of `e^j` enters linearly (a relative error `δ` in `e^j` is an
  absolute error `δ` in the "known" logarithm, hence `≤ 2δ` in `π`). *`ln 2`.* With `π` in hand,
  (4.71) at `x = 2^m` gives `|(π/2)/(m·AGM(1, 2^{2−m})) − ln 2| ≤ 4^{2−m}(2 + (m − 2) ln 2)/(4m)`
  (`abs_log_two_approx`), so `m ≈ n/2 + 2` suffices; an approximate `π̃` with `|π̃ − π| ≤ δ`
  adds `δ/(2m·AGM(1, 2^{2−m}))` (`abs_log_two_approx_of_pi`), and since
  `AGM(1,k) ≥ (π/2)/(ln(4/k) + (k²/4)(2 − ln k))` (`pi_div_two_div_le_AGM`) this is
  `≈ δ·(m ln 2)/(π m) = 0.22 δ`: no loss. Both constants therefore cost two AGMs plus one
  exponential, `O(M(n) log n)` each (the exponential by binary splitting is `O(M(n) log² n)` but
  with a small constant), the same order as Brent–Salamin for `π` (which needs no exponential and
  no truncation error, via the Legendre relation (4.72), `legendre_relation`) — the exercise's
  method is mainly of interest because the AGM logarithm code then provides its own constants.
  Alternatives: `ln 2` directly from `x = 2^m` once `π` is known by any means; or `π` from
  `ln 2` by the same formula if `ln 2` is known (e.g. from the series `∑ 1/(k 2^k)` or
  Machin-like formulas, §4.9); the second-order formula of Exercise 4.43 halves the required `j`
  and `m`. For `AzBigExpFloat` the plan is Brent–Salamin for `π` (proven Legendre relation) and the
  exact theta-function logarithm (§4.8.3) for `ln 2`, with these (4.71)-based formulas as
  cross-checks.
* **Exercise 4.45** ((A) or (B) for `2θ₂θ₃` and `θ₂² + θ₃²`). **Answer.** Both methods are
  algebraically correct (`methodA_eq`, `methodB_eq`: `(θ₂+θ₃)² − 2θ₂θ₃ = θ₂² + θ₃²`,
  `((θ₂+θ₃)² ± (θ₂−θ₃)²)/2`), and both use two non-scalar products — (A) one squaring and one
  general product, (B) two squarings, so (B) is marginally cheaper (a squaring is `≈ 2/3` of a
  product). Numerically they differ sharply. In the second AGM algorithm (§4.8.4) `q` is small
  (`q = 1/x`, or `q^4` after the `q ↦ q^4` trick, down to `2^{−n/36}`), so `θ₃(q) = 1 + 2q + ⋯ ≈ 1`
  while `θ₂(q) = 2q^{1/4}(1 + q² + ⋯) ≪ 1` (`one_le_theta3`, `theta2_le_two_rpow_div`:
  `θ₂ ≤ 2q^{1/4}/(1 − q)`). *(A).* `2v = 2θ₂θ₃` is a product of positive numbers, exact to relative
  precision; `u − 2v = θ₂² + θ₃²` subtracts `2θ₂θ₃ ≤ θ₂² + θ₃²` from `u = θ₂² + θ₃² + 2θ₂θ₃ ≤ 2(θ₂² +
  θ₃²)`, so relative errors `ε` in `u, v` give an absolute error `≤ 3ε(θ₂² + θ₃²)`
  (`methodA_relError_le`): at most `lg 3 < 2` bits lost, and in the regime `θ₂ ≪ θ₃` essentially
  none. *(B).* `(u + w)/2 = θ₂² + θ₃²` is a sum of positive terms, fine; but
  `(u − w)/2 = 2θ₂θ₃` is the difference of two nearly equal squares `u ≈ w ≈ θ₃²`: with relative
  errors `±ε` the absolute error is `ε(θ₂² + θ₃²)` exactly (`methodB_amplification`), a relative
  error `ε(θ₂² + θ₃²)/(2θ₂θ₃) ≥ ε θ₃/(2θ₂) ≥ ε(1 − q)/(4q^{1/4})`, i.e. a loss of
  `¼ lg(1/q) − 2` bits — for `q ≈ 2^{−n/36}` that is `n/144` bits, and for the unshifted
  `q = 1/x ≈ 2^{−n}` a quarter of the precision. Since `2θ₂θ₃` is precisely the geometric mean
  `b₁` of the AGM started at `(θ₃², θ₂²)` (the pair `((θ₂²+θ₃²)/2, θ₂θ₃)` is the first AGM step done
  without a square root, which is the point of the remark), and the AGM then converges
  quadratically from these values, an error in `b₁` is carried through to `ln(1/q) =
  π/AGM(θ₂², θ₃²)` undamped. **Method (A) is preferable**; its one extra general product (instead
  of a squaring) costs `≈ M(n)/3`, far less than the `¼ lg(1/q)` guard bits (B) would need, and the
  `AzBigExpFloat` implementation of `sasaki_kanada'` should compute `v = θ₂θ₃` directly and
  `θ₂² + θ₃² = u − 2v` (or, equally well, `θ₂² + θ₃²` directly as two squarings plus `v`, three
  non-scalar products, if the `≤ 2`-bit loss of (A) is to be avoided too).
* **Exercise 4.46** (improving the constants of Table 4.1). **Answer.** Table 4.1 counts, in the
  FFT model where a real product is three transforms of cost `M(n)/3` each (`fftCost`): real
  squaring `2/3`, product `1`, reciprocal `13/9 ≈ 1.444`, division `5/3 ≈ 1.666`, square root
  `4/3 ≈ 1.333`, AGM iteration `2`, `ln` via AGM `4 lg n`; complex squaring `4/3`, product `2`,
  reciprocal `31/9 ≈ 3.444`, division `43/9 ≈ 4.777`, square root `16/3 ≈ 5.333`, AGM iteration
  `20/3 ≈ 6.666`, `ln` via AGM `(40/3) lg n`. *Real column.* The reciprocal and square-root
  constants are Harvey's (2011: `1.444` from Bernstein's `1.5`, `1.333` from `1.833`) and the
  division `5/3 = 13/9 + 2/9` (one extra wrapped product) follows; improving them further is a
  research question (they rest on which transforms a Newton step can share), and we do not
  attempt it here. The entries that *can* be sharpened by bookkeeping are the ones below the
  line, but note first how the complex column was obtained: through `|z|² = a² + b²`. Complex
  reciprocal: `a² + b²` with the transforms of `a, b` shared (`2 + 1` transforms, cost `1`), a real
  reciprocal `r` (`13/9`), then `a r` and `b r` from the stored transforms and one transform of
  `r` (`1 + 2`, cost `1`): total `31/9` (`complex_reciprocal_via_norm`); complex division
  `= reciprocal + complex product = 31/9 + 2 = 43/9 ... ` with the shared transforms; complex square
  root through `x = √((|z| + a)/2)`, `y = b/(2x)`: `|z|²` (`1`) + three square roots or two plus a
  division (`4/3 + 4/3 + 5/3`) `= 16/3` (`complex_sqrt_via_norm`); AGM iteration = complex product
  + complex square root `= 2 + 16/3 − 2/3` (sharing) `≈ 20/3`; `ln z` = `2 lg n` iterations
  `= (40/3) lg n`. *Improvement: do Newton over `ℂ` directly.* In the transform model a complex
  product costs exactly twice a real one (`4 + 2` against `2 + 1` transforms,
  `fftCost_complex_mul_eq_two_mul`) and a complex squaring exactly twice a real squaring (`2 + 2`
  against `1 + 1`, `fftCost_complex_sq_eq_two_mul`; both via `(a+b)(a−b) + 2abi`). A Newton
  iteration is a fixed pattern of products, squarings and additions with the same transform
  reuse in `ℂ` as in `ℝ` (the complex transform of `a + ib` is the pair of real transforms of
  `a` and `b`), so every real Newton constant doubles and nothing else changes: complex reciprocal
  `2 · 13/9 = 26/9 ≈ 2.889` (against `3.444`, `complex_reciprocal_improved`), complex division
  `2 · 5/3 = 10/3 ≈ 3.333` (against `4.777`, `complex_division_improved`), complex square root
  `2 · 4/3 = 8/3 ≈ 2.667` (against `5.333`, exactly half, `complex_sqrt_improved`), complex AGM
  iteration `2 · 2 = 4` (against `6.666`, `complex_agm_iteration_improved`), and `ln z` via the
  complex AGM `4 · 2 lg n = 8 lg n` (against `13.333 lg n`, `complex_log_improved`), i.e. the
  complex column becomes exactly twice the real column throughout, and the complex square root
  and AGM-based logarithm run in `60 %` of the table's time. (The complex Newton iterations
  converge for the principal branch, `z ∉ (−∞, 0]`, from the standard starting values, and the
  square root of positive real part is what the complex AGM needs, §4.8.5.) Further small gains:
  the `|z|²` route for the reciprocal can reuse the transforms of `a, b` in the final products
  *and* in `a² + b²`, already counted; a complex squaring inside Newton can use the three-real-
  product form when transforms cannot be cached; and for `arctan x = ℑ ln(1 + ix)` only the
  imaginary part of the result is needed, which saves the last backward transform (`1/3`). None
  of this changes the asymptotic `O(M(n) log n)`; the point of the table is the constant factor,
  and the doubling principle is the clean statement: `complex = 2 × real` once one stops going
  through `|z|²`.
* **Exercise 4.47** (justify (4.80); bound `α` when `M(n) = Θ(n^c)`, `c ∈ (1,2]`) — section
  `Exercise447` of `Exercises.lean`. **Answer.** Binary splitting of a sum of `n` terms whose
  partial products have `O(n lg n)`-bit numerators/denominators (`log_arctanDen_le`) is a tree of
  depth `⌈lg n⌉`; level `k` performs `2^k` products of `≈ n lg n/2^k`-bit numbers, so the total
  cost is `∑_{k=1}^{⌈lg n⌉} 2^k M(n lg n/2^k)`, which is (4.80). For quasi-linear `M` each level
  costs at most `2 lg n · M(n)` and there are `≤ lg n + 1` levels, giving `≤ 4 (lg n)² M(n)`,
  i.e. `α = 2` (`binary_splitting_cost`, already in `BinarySplitting.lean`). For
  `M(m) = m^c` with `1 < c ≤ 2` the level cost is `2^k (N/2^k)^c = N^c (2^(1−c))^k`
  (`two_pow_mul_div_rpow`), a geometric series with ratio `2^(1−c) < 1`, so the whole sum is
  `≤ N^c · 2^(1−c)/(1 − 2^(1−c))` for every depth (`binary_splitting_cost_pow`, via Mathlib's
  `geom_sum_Ico_le_of_lt_one`); with `N = n lg n` this is `(lg n)^c · n^c · 2^(1−c)/(1 − 2^(1−c))
  = O((lg n)^c M(n))` (`binary_splitting_cost_pow_eq`). Hence `α = c`, and `α ≤ 2` since
  `(lg n)^c ≤ (lg n)²` for `n ≥ 2` (`rpow_logb_le_sq`); the top level dominates (the
  constant is `2^(1−c)/(1 − 2^(1−c))`, e.g. `1` for Karatsuba-free `c = 2`, `≈ 1.4` for `c = lg 3`).
  Not formalized: `Θ` rather than exact `n^c`, and the `⌈lg n⌉`-level tree shape itself (the
  bound holds for any depth `L`).
* **Exercise 4.48** (Salvy: is `exp(x²) + x/(1 − x²)` holonomic?) — section `Exercise448` of
  `Exercises.lean`. **Answer.** Yes. A function is holonomic (D-finite) when it satisfies a
  linear ODE with polynomial coefficients (`IsHolonomicOn`, on an open set, leading coefficient
  nonzero). Both summands are: `f = exp(x²)` satisfies `f' − 2x f = 0` (`exp_sq_ode`) and the
  rational `g = x/(1 − x²)` satisfies `x(1 − x²) g' − (1 + x²) g = 0` (`ratPart_ode`), and
  holonomic functions form a vector space (the derivatives of `f + g` lie in the `ℝ(x)`-span of
  `f, …, f^{(r−1)}, g, …, g^{(s−1)}`, so `r + s + 1` of them are dependent). Concretely, with
  `f'' = (2 + 4x²) f`, `g' = (1 + x²)/(1 − x²)²`, `g'' = 2x(3 + x²)/(1 − x²)³`, eliminating gives
  the order-2 annihilator `(1−x²)(1−x²+2x⁴) h'' − 2x(2+x²+3x⁴−2x⁶) h' + 2(2x⁶+3x⁴+4x²−1) h = 0`
  on `{x | x² ≠ 1}` (`salvyFun_ode`, packaged as `salvyFun_isHolonomicOn` with
  `iteratedDeriv`; `deriv_deriv_salvyFun` uses eventual equality on the open set
  `isOpen_sq_ne_one`). The point of the exercise: the Taylor coefficients are `1/m!` at even
  index `2m` and `1` at odd index — two interleaved sequences with no hypergeometric ratio
  `u_{k+1}/u_k` — yet they satisfy a linear recurrence with polynomial coefficients (read off the
  ODE), so the function is in the §4.9.2 binary-splitting class even though no §4.9.1 ratio form
  exists. Not formalized: the general closure of holonomic functions under addition and the
  coefficient recurrence.
* **Exercise 4.49** (van der Hoeven, Mezzarobba: improve Theorem 4.2 to `O(M(n) log² n)`) —
  section `Exercise449` of `Exercises.lean`. **Answer.** Theorem 4.2's proof charges each of the
  `⌈lg n⌉ + 1` bit-burst steps the full (4.80) cost `O(M(n) log² n)`, using the uniform size
  estimate `O(ℓ(2^i + log ℓ)) = O(n log n)` bits at the root of every product tree. The
  improvement is a sharper per-step accounting. Step `i` sums `N_i ≈ n/2^i` terms (precisely
  `(n + O(log n))/(2^i − O(1)) + 1`, since `|r_{i+1}| < 2^{1−2^i}` and the translated Taylor
  coefficients grow at most geometrically with a polynomial factor), and its recurrence
  coefficients have `2^i + O(log N_i)` bits, so the root of the tree has `S_i = N_i(2^i + lg N_i)
  = O(n + (n/2^i) lg n)` bits (`burstStepSize n i = n + n lg n/2^i`), and the binary splitting
  costs `≤ (lg n + 1) M(S_i)` (`binary_splitting_levels_le`, from
  `two_pow_mul_quasiLinearCost_div_le`). Only the first `lg lg n` steps have `S_i ≫ n`, and
  their sizes halve: with `M(a + b) ≤ 4(M(a) + M(b))` for `a ≥ 2, b ≥ 1`
  (`quasiLinearCost_add_le`: `a + b ≤ 2 max`, `M(2m) ≤ 4M(m)`), `M(m/2^i) ≤ M(m)/2^i`
  (`quasiLinearCost_div_two_pow_le`) and `M(n lg n) ≤ 2 lg n M(n)`
  (`quasiLinearCost_natCast_mul_logb_le`), `∑_{i≤L} M(S_i) ≤ (4(L+1) + 16 lg n) M(n)` when
  `2^L ≤ n lg n` (`sum_quasiLinearCost_burstStepSize_le`, via Mathlib's `sum_geometric_two_le`),
  hence the total `∑_{i≤⌈lg n⌉} (lg n + 1) M(S_i) ≤ 56 (lg n)² M(n)` for `n ≥ 4`
  (`bit_burst_cost`), i.e. `O(M(n) log² n)`. (The first step, the plain Taylor series at `0`, is
  exactly (4.80) and is the dominant one; the last steps have `2^i`-bit coefficients but only
  `O(1 + log n/2^i)` terms each.) Not formalized: the term count `N_i` and the coefficient-size
  estimate themselves (recorded as the cost model), and the exact cost of the initial-value
  multiplications (`O(M(n))` per step, absorbed).
* **Exercise 4.50** (partial fractions for `1/(z^k − 1)`; `S_{j,k}` as a contour integral;
  deduce (4.85)) — section `Exercise450` of `Exercises.lean`. **Answer.** With `w = e^(2πi/k)`
  and `z^k ≠ 1`: `z^k − 1 = (z − w^m) ∑_{i<k} z^i w^(m(k−1−i))` for every `m`, so
  `∑_m w^m/(z − w^m) = (1/(z^k − 1)) ∑_{i<k} z^i ∑_m (w^(k−i))^m`, and by orthogonality of the
  roots of unity only `i = 0` survives, giving `k/(z^k − 1)` (`sum_primitiveRoot_div_eq`, via
  Mathlib's `geom_sum₂_mul` and the module's `sum_zpow_primitiveRoot`). For `f` holomorphic on
  `|z| ≤ R` with `R > 1` (the contour `C'` of §4.10 is `|z| = R`, inside the disc of analyticity
  and enclosing the `k`-th roots of unity) and `j < k`, write `z^(k−j−1)/(z^k − 1) · f(z) = (1/k)
  ∑_m w^m · z^(k−j−1) f(z)/(z − w^m)`; Cauchy's formula gives `(2πi)⁻¹ ∮ z^(k−j−1) f(z)/(z − w^m)
  dz = w^(m(k−j−1)) f(w^m)` (Mathlib `DifferentiableOn.circleIntegral_sub_inv_smul`), and
  `w^m · w^(m(k−j−1)) = w^(−jm)` since `w^(mk) = 1`, so `S_{j,k} = (1/k) ∑_m f(w^m) w^(−jm) =
  (2πi)⁻¹ ∮_{C'} z^(k−j−1)/(z^k − 1) f(z) dz` (`aliasSumFun_eq_circleIntegral`; `aliasSumFun` is
  (4.84) for a function and `aliasSum_eq_aliasSumFun` relates it to the series form of
  `ContourIntegration.lean`). Equivalently: the residues of `z^(k−j−1) f(z)/(z^k − 1)` at the
  simple poles `w^m` are `w^(m(k−j−1)) f(w^m)/(k w^(m(k−1))) = w^(−jm) f(w^m)/k`. Subtracting
  (4.83) `a_j = (2πi)⁻¹ ∮_{C'} f(z) z^(−j−1) dz` (`cauchyCoeff`; `hasSum_cauchyCoeff` shows these
  are the Taylor coefficients, generalizing the module's `hasSum_cauchy_coeff` to radius `R`):
  `z^(k−j−1)/(z^k − 1) − z^(−j−1) = z^(−j−1)/(z^k − 1)`, so `S_{j,k} − a_j = (2πi)⁻¹ ∮_{C'}
  f(z)/(z^(j+1)(z^k − 1)) dz` (`aliasSumFun_sub_cauchyCoeff`). On `|z| = R > 1`, `1/(z^k − 1) =
  ∑_{l≥1} z^(−lk)` uniformly, and dominated convergence (bound `R·max|f|·(R^(−k))^l`,
  `intervalIntegral.hasSum_integral_of_dominated_convergence`) exchanges sum and integral
  (`hasSum_circleIntegral_div_pow`), giving (4.85) `S_{j,k} − a_j = ∑_{l≥1} a_{j+lk}`
  (`aliasSumFun_sub_cauchyCoeff_eq_tsum`): `k` sample points cannot distinguish `a_j` from
  `a_{j+k}, a_{j+2k}, …` (aliasing). Everything is formalized; `R` is any radius in `(1, R_f)`.
* **Exercise 4.51** (`S_{2j,k}` with about `k/4` evaluations of `f` for even `k`, `k/2` for odd
  `k`; improved error for odd `k`) — section `Exercise451` of `Exercises.lean`. **Answer.** The
  function `f(z) = z/(e^z − 1) + z/2` of (4.86) is even and has real Taylor coefficients, so
  `f(conj z) = conj f(z)` and `f(−z) = f(z)`. With `w = e^(2πi/k)`: `conj w = w⁻¹`
  (`conj_exp_two_pi_div`), so `f(w^(k−m)) = conj f(w^m)` and every sample value `f(w^m)`,
  `m < k`, is `f(w^r)` or `conj f(w^r)` for some `r ≤ k/2` (`sample_reduce_conj`; this uses only
  the conjugation symmetry and holds for every `k`): about `k/2` evaluations, the rest by
  conjugation, and `S_{2j,k} = (1/k)(f(1) + 2 ∑_{0<m<k/2} Re(f(w^m) w^(−2jm)))` for odd `k`. For
  even `k`, `w^(k/2) = −1` (`exp_two_pi_div_pow_half`) so `f(w^(m+k/2)) = f(−w^m) = f(w^m)`
  halves the range to `m < k/2`, and then conjugation `f(w^(k/2−m)) = conj f(w^(k/2+m))
  = conj f(w^m)` folds `[0, k/2)` onto `[0, k/4]`: every sample is `f(w^r)` or `conj f(w^r)`
  with `r ≤ k/4` (`sample_reduce_even`), about `k/4` evaluations (the values at `m = 0, k/2`
  and, for `4 ∣ k`, `m = k/4` are real). Improved error for odd `k`: by (4.87),
  `S_{2j,k} − B_{2j}/(2j)! = ∑_{l≥1} a_{2j+lk}`, and for odd `k` the index `2j + lk` is odd
  exactly when `l` is odd, where `a_{2j+lk} = 0` (`bernoulliCoeff_odd`); the surviving terms
  `l = 2i` are `∑_{i≥1} a_{2j+i·2k}`, i.e. `S_{2j,k} = S_{2j,2k}` (`bernoulli_aliasSum_odd`,
  by Mathlib's `tsum_even_add_odd`; conceptually the `2k`-th roots of unity are the `k`-th roots
  and their negatives, on which the even `f` takes the same values). Hence the error is
  `O((2π)^(−2k))`: `‖S_{2j,k} − B_{2j}/(2j)!‖ ≤ (π²/6)(2π)^(−2k)/(1 − (2π)^(−2k)) ·
  ‖B_{2j}/(2j)!‖` (`norm_bernoulli_aliasSum_sub_le_odd`). So an odd `k` with about `k/2`
  evaluations gives the accuracy of `2k` points, which is as good per evaluation as the even
  case (`k/4` evaluations for `(2π)^(−k)`). `bernoulliCoeff_conj` records that the coefficients
  are real. Not formalized: the explicit real-part form of the sum (a direct rewrite of
  `sample_reduce_conj`), and the symmetries of the analytic function `f` itself (the module works
  with the coefficient series, where they are `bernoulliCoeff_odd`/`bernoulliCoeff_conj`).

## Brent–Salamin for `π` (started 2026-10-18)

Plan (six items, see the session of 2026-10-18): (1) Gauss's formula for `E` along the AGM;
(2) Salamin's formula `π = 4 AGM(1, 1/√2)²/(1 − ∑_{j≥1} 2^(j+1) c_j²)` (algebra from (1),
`legendre_relation_sqrt_half`, `one_div_AGM_one`); (3) the iterate `π_N` and an explicit error
bound in terms of the computed gap `a_N − b_N`; (4) directed-rounding enclosure lemmas for
`AzBigExpFloat` add/sub/mul/sqrt; (5) correct rounding via the Ziv bracket; (6) termination via
`Nat.find` + `irrational_pi` (no effective irrationality measure is available).

* **Item 1 DONE (2026-10-18): Gauss's formula for `E` via the AGM** — `EllipticEAGM.lean`.
  **Statement.** For `0 < b ≤ a`, with `(a_j, b_j)` the AGM iteration and `c_j² = a_j² − b_j²`,
  `J(a, b) := ∫_0^{π/2} √(a² cos²θ + b² sin²θ) dθ = (a² − ∑_{j≥0} 2^(j−1) c_j²) · π/(2 AGM(a, b))`
  (`agmJ_eq_tsum`); for `0 < k < 1`, `E(k) = (1 − ∑_{j≥0} 2^(j−1) c_j²) K(k)` with the AGM
  started at `(1, √(1 − k²))` (`ellipticE_eq_AGM_sum`). **Proof route** (no new change of
  variables): one-parameter `f(x) = I(1, x) = π/(2 AGM(1, x))` (`agmK`, `agmK_eq_pi_div_AGM`)
  and `g(x) = J(1, x)` (`agmE`); on `(0, 1)` they are `K(√(1−x²))`, `E(√(1−x²))`
  (`agmK_eq_ellipticK`, `agmE_eq_ellipticE`), and `ellipticK_deriv_identity` becomes
  `g(x) = x² f(x) − (1 − x²) x f'(x)` with `f` differentiable there (`agmE_eq_sub_deriv`, chain
  rule through `√(1 − x²)` + `hasDerivAt_ellipticK`). Landen for `f`: `f(x) = (2/(1+x))
  f(2√x/(1+x))` from `AGM_step` + `AGM_smul` (`agmK_landen`, `landenMap`). Differentiating the
  Landen identity (`HasDerivAt.congr_of_eventuallyEq` on `Ioi 0`) and substituting both
  expressions for `g` gives `g(x) = (1+x) g(ℓ(x)) − x f(x)` (`agmE_landen`; after `x = s²` the
  final step is `field_simp; ring`). Scaling `J(a, b) = a g(b/a)` (`agmJ_eq_mul_agmE`) gives the
  Landen step `J(a, b) = 2 J((a+b)/2, √(ab)) − ab·π/(2 AGM(a, b))` (`agmJ_landen`; `a = b`
  separately via `agmJ_self`). Telescoping: `E_n := J(a_n, b_n) − a_n² π/(2 AGM)` satisfies
  `E_n = 2E_{n+1} − (c_n²/2) π/(2 AGM)` (`agmDeficit_succ`, using `a_n b_n = 2a_{n+1}² − a_n² +
  c_n²/2` and `AGM_agmSeq`), so `E_0 = 2^n E_n − (∑_{j<n} 2^(j−1) c_j²) π/(2 AGM)`
  (`agmDeficit_zero_eq`). Limit: `−(π/2)(1 + a_1/b_1)(a_n − b_n) ≤ E_n ≤ 0` (`agmDeficit_bounds`
  from `(π/2) b_n ≤ J(a_n,b_n) ≤ (π/2) a_n`, `agmJ_bounds`, and `b_n ≤ AGM ≤ a_n`), and
  `2^n (a_n − b_n) → 0`: once `a_m − b_m ≤ 2 b_1` (some `m ≥ 1`, `exists_agm_gap_le` via
  `agm_gap_le_half_pow`) the quadratic bound `agm_gap_succ_le_sq` gives a factor `1/4` per step
  (`agm_gap_succ_le_quarter`, `agm_gap_add_le`), so `2^(m+k) g_{m+k} ≤ 2^m g_m (1/2)^k`
  (`two_pow_mul_agm_gap_le`), whence `tendsto_two_pow_mul_agm_gap`, `summable_two_pow_mul_agm_gap`
  and `summable_agm_c_sq` (`c_j² ≤ 2a (a_j − b_j)`). `tendsto_nhds_unique` on the two limits of
  `2^n E_n − S_n I` finishes `agmJ_eq_tsum`. Lean notes: `Continuous.intervalIntegrable` needs
  the measure fixed by an expected type (else `IsLocallyFiniteMeasure ?μ` is stuck); after `rw`
  with `π/(2AGM) = agmK x / a`, `ring` cannot cancel `a * a⁻¹` — rewrite the whole product
  `a b (π/(2AGM)) = b agmK x` instead; `nlinarith` failed on a goal that is linear in the product
  atoms after one explicit `calc … = _ := by ring` restatement of the hint — restate hints in the
  goal's monomials and use `linarith`; `set C := …` then `linarith` needs `rw [hC]` or the
  equation in context. Not formalized: `J(a, b)` for `b > a` (symmetry), `f'` at `x ≥ 1` (unused).
* **Item 2 DONE (2026-10-18): Salamin's formula** — `BrentSalamin.lean`. **Statement.**
  `π = 4 AGM(1, 1/√2)² / (1 − ∑_{j≥1} 2^(j+1) c_j²)` with `c_j² = a_j² − b_j²` along the AGM
  started at `(1, 1/√2)` (`salamin_formula`; the series is `salaminSum := ∑_{j≥0} 2^(j+2)
  c_{j+1}²`, summable by `summable_salaminSum`). **Proof.** `k = k' = 1/√2`
  (`sqrt_one_sub_salaminB0_sq`), so `ellipticE_eq_AGM_sum` gives `E = (1 − S)K` with `S = ∑_{j≥0}
  2^(j−1) c_j²`; splitting off `j = 0` (`Summable.tsum_eq_zero_add`, `c_0² = 1/2`) and
  reindexing (`tsum_div_const`) gives `S = 1/4 + T/4`, `T = salaminSum`; the Legendre relation
  `2EK − K² = π/2` (`legendre_relation_sqrt_half`) becomes `K²(1 − T)/2 = π/2`, and Gauss's
  theorem `K = π/(2 AGM)` (`ellipticK_salaminB0` from `one_div_AGM_one`) turns it into
  `π(1 − T) = 4 AGM²` (`salamin_identity`, a `linear_combination (1/4) * hL` after
  `field_simp`); `1 − T = 4AGM²/π > 0` (`salamin_denominator_pos`) and `eq_div_iff` finish. Also
  `agmCsq_succ`: `c_{j+1}² = ((a_j − b_j)/2)²`, the cancellation-free form the algorithm uses.
  Sanity values: `AGM(1, 1/√2) ≈ 0.847213`, `4AGM² ≈ 2.87103`, `T ≈ 0.08611`, `c_1² ≈ 0.021447`.
* **Item 3 DONE (2026-10-18): the iterate and its error bound** — `BrentSalamin.lean`.
  **Definitions.** `salaminS N = 1/2 − ∑_{j<N} 2^(j+1) c_{j+1}²` (= `1/2 − ∑_{j=1}^{N} 2^j c_j²`;
  `salaminS_zero`, `salaminS_succ`: `s_{N+1} = s_N − 2^(N+1)((a_N − b_N)/2)²`, the recurrence
  the algorithm runs), `salaminApprox N = 2 a_{N+1}²/s_N`, `salaminTail N = ∑_{i≥0} 2^(i+N+1)
  c_{i+N+1}²`. **Facts.** `s_N = (1 − T)/2 + r_N` (`salaminS_eq`, via
  `Summable.sum_add_tsum_nat_add'` with explicit `f`/`k` — implicit higher-order unification
  timed out); `s_∞ = (1 − T)/2 > 1/3` (`salaminS_limit_gt`: `AGM² ≥ b_1² = b₀ > 2/3` and `π < 4`
  on `salamin_identity`); `π = 2 AGM²/s_∞` (`pi_eq_div_salaminS_limit`); `s_N > 1/3`
  (`salaminS_gt`). Start-specific bounds: `b₀ > 2/3` (`salaminB0_gt`), `a_n ≤ 1`
  (`salamin_agmA_le_one`), `b_n > 2/3` (`salamin_agmB_gt`), `a_n − b_n ≤ 2 b_1` for `n ≥ 1`
  (`salamin_gap_le_two_mul`: the quarter-decay regime from the first step). **Tail bound**
  (`salaminTail_le`, `N ≥ 1`): `c_{i+N+1}² = ((a_{i+N} − b_{i+N})/2)²` and `g_{i+N} ≤ g_N/4^i`
  (`agm_gap_add_le`) give terms `≤ 2^(N−1) g_N² (1/8)^i`, summing to `(4/7) 2^N g_N²`
  (`Summable.tsum_le_tsum`, `tsum_geometric_of_lt_one`). **Error.** Upper: `π_N − π ≤
  2(a_{N+1}² − AGM²)/s_N` (as `s_N ≥ s_∞`), and `a_{N+1}² − AGM² ≤ 2 g_{N+1} ≤ g_N²/(4 b_N) ≤
  (3/8) g_N²` (`agm_gap_succ_le_sq`, `b_N > 2/3`), so `π_N − π ≤ (9/4) g_N²`
  (`salaminApprox_sub_pi_le`). Lower: `π_N − π ≥ 2AGM²/s_N − 2AGM²/s_∞ = −π r_N/s_N ≥ −(48/7)
  2^N g_N²` (`le_salaminApprox_sub_pi`; `π < 4`, `1/s_N < 3`). Combined:
  `|π_N − π| ≤ 7 · 2^N (a_N − b_N)²` for `N ≥ 1` (`abs_salaminApprox_sub_pi_le`) — self-validating:
  the bound is computable from the iterate's own gap; `π_N → π` (`tendsto_salaminApprox`, via
  `tendsto_two_pow_mul_agm_gap` and `squeeze_zero'`). Sanity (60-digit decimal): `N = 1`: `g_1 ≈ 1.27e−2`, `|π_1 − π| ≈ 1.01e−3`, bound
  `7·2·g_1² ≈ 2.24e−3`; `N = 2`: `g_2 ≈ 2.36e−5`, error `≈ 7.4e−9`, bound `≈ 1.56e−8`; `N = 3`:
  `g_3 ≈ 8.2e−11`, error `≈ 1.8e−19`, bound `≈ 3.8e−19`; `N = 4`: `g_4 ≈ 1.0e−21`, error
  `≈ 5.5e−41`, bound `≈ 1.1e−40` — the bound is within a factor `2.1–2.2` of the true error at
  every step; each step squares the gap, so `N ≈ lg p` steps for `p` bits.
  Lean notes: `∞` is not an identifier character (`hs∞` fails to parse); `rw [← lemma]` where the
  lemma's LHS is `salaminB0` rewrites inside `AGM 1 salaminB0` too — rewrite at the hypothesis
  instead; `field_simp` on `2M²/(u + r) − 2M²/u` needs `u`, `u + r` as atoms (`set u`) with their
  `≠ 0` facts in context. Implementation plan for `AzBigExpFloat` (items 4–6): run the recurrence with
  Floor/Ceiling enclosures `[a⁻, a⁺]`, `[b⁻, b⁺]`, `[s⁻, s⁺]`; `π_N ∈ [2(a⁻)²/s⁺, 2(a⁺)²/s⁻]`
  (monotone in each), widen by `7·2^N (a⁺ − b⁻)²`; stop when the gap bound is below the target;
  then Ziv bracket + `Nat.find` termination from `irrational_pi`.
* **Items 4–6 DONE (2026-10-18) — the `AzBigExpFloat` implementation of `π`; see the section
  "`π` for `AzBigExpFloat`" below. The original plan, for the record:**
  (4) Directed-rounding enclosure lemmas: for `mode = Floor`/`Ceiling`, `addPrecRound`,
  `subPrecRound`, `mulPrecRound`/`sqrPrecRound`, `sqrtPrecRound` return a float below/above the
  exact value (none exist yet; the `Equiv/*.lean` `liftVal` specs + `roundVal` monotonicity are
  the raw material). Then an enclosure loop for the recurrence of `BrentSalamin.lean`: `[a⁻,
  a⁺]`, `[b⁻, b⁺]`, `[s⁻, s⁺]` with `a' = (a + b)/2`, `b' = √(ab)`, `s' = s − 2^(n+1)((a − b)/2)²`
  (lower `s'` uses upper `(a⁺ − b⁻)`), started from `a = 1`, `b ∈ [sqrt2Over2 Floor, Ceiling]`,
  `s = 1/2`; `π_N ∈ [2(a⁻)²/s⁺, 2(a⁺)²/s⁻]` (monotone in each argument), widened by the proven
  `7·2^N (a⁺ − b⁻)²` (`abs_salaminApprox_sub_pi_le`, with `a_N − b_N ≤ a⁺ − b⁻`); stop when the
  widening is below `2^(−w)`; the loop terminates since the gap halves per step
  (`agm_gap_le_half_pow`) — fuel `w + O(1)` or `N = ⌈lg w⌉ + 2`.
  (5) Correct rounding as for `phi`: feed the bracket to `roundingPossible`/`zivLoop`
  (`Ziv.lean`), `piPrecRound p mode : AzBigExpFloat × Ordering`, `pi p`, and the spec theorem
  `piPrecRound p mode = liftVal₀ Real.pi p mode` in `Equiv/Constants.lean` style; tests in
  `AzBigExpFloat/Tests/` via parse(toString) and a known-digits check.
  (6) Termination: no effective irrationality measure for `π` is available, so instead of an
  explicit `2p + 6` bound (as `phiApprox_possible`) use `Nat.find` on the decidable predicate
  "`roundingPossible` at working precision `w` is `some`", with existence from `irrational_pi`
  (Mathlib `Mathlib/Analysis/Real/Pi/Irrational.lean`) + bracket width `→ 0` + a generalization
  of `roundingPossible_isSome_of_no_boundary` ("a non-boundary real with a shrinking bracket
  eventually rounds"). `Nat.find` is computable, so `piPrecRound` stays total without fuel.

## Airy functions `Ai`, `Bi` (plan started 2026-10-18)

> **Superseded 2026-12-16** by "Planned: the functions of DLMF Chapter 9" at the end of this file.
> Since this note was written the DLMF Chapter 9 formalization has closed T4–T6 (and much more):
> every asymptotic region now has a proven, explicit remainder bound. The series-region design
> below is unchanged and is reused there.

**Goal.** `Ai`, `Bi` (and, almost for free, `Ai′`, `Bi′`) for every real `AzBigExpFloat` argument,
correctly rounded in every mode, with proven error bounds; then a port to Malachite. MPFR has only
`mpfr_ai` (Taylor series only, documented as slow/incomplete for large `|x|`) and no `Bi`, `Ai′`,
`Bi′`; covering the four functions on the whole line is the "strictly better" target.

**Facts (DLMF §9).** `Ai = c₁ f − c₂ g`, `Bi = √3(c₁ f + c₂ g)` with the series `f`, `g` of
`Azurite/Theory/Airy/Series.lean`; `ζ = (2/3)|x|^(3/2)`, `u_k = (2k+1)(2k+3)⋯(6k−1)/(216^k k!)`.
Large `x > 0` (9.7.5–9.7.8): `Ai(x) ~ e^(−ζ)/(2√π x^(1/4)) ∑ (−1)^k u_k ζ^(−k)`,
`Bi(x) ~ e^(ζ)/(√π x^(1/4)) ∑ u_k ζ^(−k)`; large `x < 0` (9.7.9–9.7.11): `Ai(−x) ~ (1/(√π x^(1/4)))
[sin(ζ+π/4) ∑(−1)^k u_{2k} ζ^(−2k) − cos(ζ+π/4) ∑(−1)^k u_{2k+1} ζ^(−2k−1)]`, `Bi(−x)` with
`cos`/`sin` swapped and `+`. Integral representations behind the rigorous remainders: for `x > 0`,
`Ai(x) = (1/π)√(x/3) K_{1/3}(ζ)`, `Bi(x) = √(x/3)(I_{−1/3}(ζ) + I_{1/3}(ζ))`, and termwise
`√(x/3) I_{−1/3}(ζ) = √3 c₁ f(x)`, `√(x/3) I_{1/3}(ζ) = √3 c₂ g(x)` (Gauss's multiplication
`(3k)! = 27^k k! (1/3)_k (2/3)_k`), with the Laplace-type integrals `I_ν(z) = (z/2)^ν/(√π Γ(ν+½))
∫_{−1}^{1} (1−t²)^(ν−½) e^(zt) dt` and `K_ν(z) = √π (z/2)^ν/Γ(ν+½) ∫_1^∞ e^(−zt) (t²−1)^(ν−½) dt`
(valid for `ν = ±1/3 > −1/2`).

**Strategy by region** (`x = m·2^e` exact dyadic, target precision `p`, rounding mode `mode`).

* *Series region* `|x| ≤ X_a(p)`, `X_a(p) := ((3/4) p ln 2)^(2/3)` (≈ 10 at `p = 64`, ≈ 65 at
  `p = 1000`, ≈ 6500 at `p = 10⁶`): choose `K ≥ |x|^(3/2)` (`halving_of_le`) large enough that the
  tail bound `2|t_K|`, `2|u_K|` (`abs_f_sub_sum_le`, `abs_g_sub_sum_le`) is below `2^(−w)` times
  the magnitude of the sum; compute `∑_{k<K} t_k` and `∑_{k<K} u_k` **exactly** as rationals by
  binary splitting (`sum_fTerm_div_eq`: `fPartialNum/fPartialDen` with `fPartialDen = q^(3K) d_K`;
  product trees over `AzNat`/`AzInt` as in `Algorithm/BalancedProduct`; MCA §4.9.1) — no rounding
  error and no internal cancellation at all, cost `O(M(K (lg K + 3|e|)) lg K)`; round each to `w`
  bits (one rounding, `AzRat → AzBigExpFloat` exists), multiply by the constants `c₁`, `c₂` at `w` bits,
  and combine with `sumPrecRound`/a bracket. The only cancellation is between `c₁ f` and `c₂ g` for
  `Ai` at `x > 0` (both ≈ `e^ζ`, `Ai ≈ e^(−ζ)`): relative error `2^(−w) e^(2ζ)`, so the working
  precision is `w = p + 64 + guard(x)` with `guard(x) = ⌈2ζ lg e⌉ = ⌈(4/3) x^(3/2) · 1.4427⌉` for
  `Ai`, `x > 0` (a heuristic for the first attempt; correctness comes from the bracket and Ziv's
  loop, which doubles `w` on failure); `guard = 0` for `Bi` at `x ≥ 0` (all terms positive) and
  `O(1)` for `x < 0` (where `f`, `g`, `Ai`, `Bi` all have amplitude `≍ |x|^(−1/4)`; near zeros of
  `Ai(−x)`, `Bi(−x)` Ziv raises `w`, as for any function). The number of terms is `K ≍ max(|x|^(3/2),
  p/lg p)`, so with `|x| ≤ X_a(p)` the cost is quasi-linear in `p`.
* *Asymptotic region* `x ≥ X_a(p)`: truncate the expansions at `n ≈ ζ` (optimal truncation,
  remainder `≍ e^(−2ζ) ≤ 2^(−p)`), `Ai` from 9.7.5 with remainder `≤` first neglected term,
  `Bi` from 9.7.7 with remainder `≤ 2 ×` first neglected term `+ O(e^(−2ζ))` (theory items T4,
  T5 below); evaluate `∑ u_k ζ^(−k)` by Horner (or rectangular splitting, MCA §4.4.3, since the
  `u_k` are rationals: `O(√n M(w) + n w)`), needs `e^(±ζ)` (`exp`), `x^(1/4) = √√x` (have),
  `√π` (have `sqrt`, `π` from Brent–Salamin). Cost `O(n M(w))`, `n ≤ p/2`.
* *Asymptotic region* `x ≤ −X_a(p)`: 9.7.9–9.7.11 with `sin`, `cos` of `ζ + π/4` and the
  remainder bounds of theory item T6 (the hardest piece); **interim fallback**: the series region
  works for every `x` (cost `O(|x|^(3/2))` terms, like MPFR's `mpfr_ai`, but with `Bi` and with
  proven bounds).
* `Ai′`, `Bi′`: the same with the derivative series `fD`, `gD` (`fDTerm_succ`, `gDTerm_succ` give
  the exact rational partial sums and tail bounds by the same argument) and 9.7.6/9.7.8.
* Correct rounding: Ziv bracket `[lo, hi]` → `roundingPossible`, doubling `w`. No irrationality or
  non-dyadicity theorem for `Ai(x)`, `Bi(x)` at dyadic `x` is available (not even for `Ai(0) = c₁`),
  so termination cannot be proven; the implementation takes fuel and returns `NaN`/`none` on
  exhaustion, with the specification "`some r ⇒ r` is the correctly rounded value" (MPFR's loop
  simply never terminates on an exact case; Malachite can expose the fallible form).

**Dependencies on other `AzBigExpFloat` functions.** Have: `+ − × ÷ √ 1/√`, `AzRat → AzBigExpFloat` rounding,
`sumPrecRound`, `productPrecRound`, Ziv (`Ziv.lean`), `AzNat`/`AzInt`/`AzRat` big arithmetic and
`BalancedProduct`. Needed: (1) the constants `c₁ = 3^(−2/3)/Γ(2/3)`, `c₂ = 3^(−1/3)/Γ(1/3)` —
i.e. `Γ(1/3)` (then `Γ(2/3) = 2π/(√3 Γ(1/3))`), `3^(±1/3)` (a cube root: `rootN`/`cbrt` for
`AzBigExpFloat` by Newton, new), and `π` (Brent–Salamin items 4–6). `Γ(1/3)` options: (a) the generic
`Γ` algorithm (Stirling + argument shift, theory Ex. 4.21; needs `exp`, `log`) — the natural
default once `exp`/`log` exist; (b) Borwein–Zucker (1992): `Γ(1/3) = 2^(7/9) 3^(−1/12) π^(2/3)
K(k₃)^(1/3)` with `K(k₃) = π/(2 AGM(1, cos(π/12)))`, `cos(π/12) = (√6 + √2)/4` — only `√`, AGM,
`π`, cube roots, quasi-linear; its proof (singular values of `K`) is deep and not planned;
(c) bootstrap from the asymptotic region: with T4/T5 and `exp`, `c₁ = (Bi(x₀)/√3 + Ai(x₀))/(2
f(x₀))`, `c₂ = (Bi(x₀)/√3 − Ai(x₀))/(2 g(x₀))` at `x₀ = X_a(p)` (no cancellation; `f(x₀)`,
`g(x₀)` by exact binary splitting) — no separate `Γ` code, and `Γ(1/3)` comes out as a by-product.
(2) `exp` — for the asymptotic regions only. (3) `sin`, `cos` — for `x ≤ −X_a(p)` only. So the
series method on the whole line is unblocked as soon as `Γ(1/3)` (and `π`, cube root) exist; the
large-`|x|` acceleration additionally needs `exp` (and `sin`/`cos` for `x < 0`).

**Theory status.** DONE (2026-10-18, `Azurite/Theory/Airy/Series.lean`, all proven): the series,
`d_k ≥ (2k)!`, growth bounds, truncation with the halving criterion, exact rational partial sums,
termwise derivatives, `f″ = xf`, `g″ = xg`, `W(f,g) = 1`, `c₁ c₂ = 1/(2√3π)`, `Ai`, `Bi`, `Ai′`,
`Bi′`, `Ai″ = x Ai`, `Bi″ = x Bi`, `W(Ai,Bi) = 1/π`. TODO: **T3** the Bessel representations —
`I_{±1/3}` Laplace integral `=` series (termwise integration, Beta integrals `∫_{−1}^1 t^(2k)
(1−t²)^(ν−½) dt = B(k+½, ν+½)`, Gauss's multiplication formula), hence `Bi(x) = √(x/3)(I_{−1/3} +
I_{1/3})(ζ)` for `x > 0`; **T4** `Bi` asymptotics with remainder: Laplace's method on
`∫_{−1}^1 (1−t²)^(ν−½) e^(zt) dt` (`t = 1 − u/z`, binomial series of `(1 − u/(2z))^(ν−½)` whose
coefficients `|C(ν−½, k)|` decrease since `−1 < ν−½ < 0`, so the remainder on `u ≤ z` is at most
twice the first neglected term; the `[−1, 0]` part is `O(e^(−z))` relative), giving `Bi(x) =
e^ζ/(√π x^(1/4)) (∑_{k<n} u_k ζ^(−k) + R_n)`, `|R_n| ≤ 2 u_n ζ^(−n) + C e^(−2ζ)`; **T5** `Ai`
asymptotics: `G(x) := (1/π)√(x/3) K_{1/3}(ζ)` via the `∫_1^∞ e^(−zt)(t²−1)^(−1/6) dt` form;
`G″ = xG` (differentiation under the integral), `G = W(G,g) f − W(G,f) g` with constant Wronskians
(the uniqueness-free "Wronskian trick": `d/dx W(G,f) = G f″ − G″ f = 0`), `W(G,g) = lim_{0⁺} G = c₁`
and `W(G,f) = −lim_{0⁺} G′ = c₂` from the `ζ → 0` behaviour of the Laplace integrals (`t = s/ζ`,
`ζ^(2/3) ∫ → Γ(2/3)`, and `G′ = −(x/(π√3)) K_{2/3}(ζ)` by integration by parts; the constants match
through Legendre's duplication `Γ(1/3)Γ(5/6) = 2^(1/3)√π Γ(2/3)` and reflection), hence `Ai = G`
on `x > 0`, and then the binomial expansion of `(1 + u/(2z))^(−1/6)` (alternating, decreasing
derivatives) gives `Ai(x) = e^(−ζ)/(2√π x^(1/4)) (∑_{k<n} (−1)^k u_k ζ^(−k) + R_n)`, `|R_n| ≤
u_n ζ^(−n)` (remainder bounded by the first neglected term); **T6** `x < 0`: rigorous remainders
for the oscillatory expansions (Hankel/Poisson integral analysis; alternatively `Ai² + Bi²` has the
Laplace integral `(1/π^(3/2)) ∫_0^∞ e^(xt − t³/12) t^(−½) dt` with a Watson's-lemma remainder,
which bounds the modulus but not the phase) — deferred, series fallback meanwhile; **T7** `Ai′`,
`Bi′` truncation lemmas for `fD`, `gD` (routine); **T8** implementation proofs: the binary-splitting
recurrences equal `fPartialNum/Den`, the enclosure of the roundings, the Ziv specification.

**Comparison with MPFR.** `mpfr_ai`: Taylor series (two variants), no asymptotics, no `Bi`/`Ai′`/
`Bi′`, documented as slow and incomplete for large `|x|`. This plan: four functions, exact
binary-splitting series with proven tails everywhere, asymptotic acceleration for `x ≥ X_a(p)`
(and later `x ≤ −X_a(p)`), correct rounding with proven brackets.

## The constant `ln 2` for `AzBigExpFloat` (started 2026-10-18)

**Algorithm chosen.** Machin-like `atanh` formula summed by exact binary splitting:
`ln 2 = 18 atanh(1/26) − 2 atanh(1/4801) + 8 atanh(1/8749)`, `atanh(1/q) = ∑ 1/((2k+1) q^(2k+1))`
(about `0.19` terms per bit; `2 atanh(1/3)` needs `0.32`; `∑ 1/(k 2^k)` needs `1.44`). Rejected:
the AGM route (needs `π` and a `p/2`-bit argument because of the `O(k² |ln k|)` error (4.73)),
Newton on `exp` (needs `exp`). Every partial sum is an exact rational and the tail is bracketed
exactly, so there is no floating-point error analysis: `ln 2 ∈ [lo, hi]` with rational `lo`, `hi`,
then `AzRat → AzBigExpFloat` rounding and `roundingPossible`. Termination of the rounding loop is not
provable from Mathlib alone (no transcendence of `e` there); **resolved 2026-10-18**: Hermite's
theorem is now proven in `Azurite/Theory/Transcendental/Exp.lean` (`transcendental_exp_one`, from Mathlib's
`LindemannWeierstrass.exp_polynomial_approx`), giving `irrational_log_two`, so `ln2PrecRound` can
use the `Nat.find` termination argument planned for `π` (existence from irrationality + shrinking
brackets) instead of fuel.

* **Step 1 DONE (2026-10-18): theory** — `Ln2BinarySplitting.lean`. `atanhTerm`, `atanhInv`;
  `hasSum_atanhTerm`/`atanhInv_eq` from `Real.hasSum_log_one_add_inv` with `a = (q−1)/2`
  (`2a + 1 = q`, `1 + a⁻¹ = (q+1)/(q−1)`); `atanhTerm_add_le`: `t_{N+i} ≤ t_N/4^i` for `q ≥ 2`
  (`4^i ≤ q^(2i)`, `2N+1 ≤ 2(N+i)+1`, `gcongr`); `sum_le_atanhInv` (positive terms,
  `Summable.sum_le_tsum`), `atanhInv_sub_sum_le` (`≤ (4/3) t_N`, geometric tail via
  `tsum_geometric_of_lt_one`), `atanhTerm_le : t_N ≤ (1/q)^(2N+1)`; `oddProd N = ∏_{j<N}(2j+1)`,
  `atanhDen q N = q^(2N+1) oddProd N`, `atanhNum q N = ∑_{k<N} q^(2(N−k)) (oddProd N/(2k+1))`,
  `sum_atanhTerm_eq_div` (`Nat.cast_div` with `dvd_oddProd`); `log_two_eq_machin`
  (`norm_num` proves `(27/25)^9 (8750/8748)^4/(4802/4800) = 2`, then `Real.log_div/mul/pow`),
  `log_two_eq_atanh`, `log_two_mem_Icc` (two-sided bracket for arbitrary `N₁ N₂ N₃`),
  `log_two_bracket_width = (4/3)(18 t₁ + 2 t₂ + 8 t₃)`. Choosing `N`: width `≤ 2^(−w)` once
  `(1/q)^(2N+1) ≤ 2^(−w−6)` for each `q` (since `(4/3)·28 < 2^6`), i.e. `(2N+1)⌊lg q⌋ ≥ w + 6`
  with `⌊lg 26⌋ = 4`, `⌊lg 4801⌋ = 12`, `⌊lg 8749⌋ = 13`. Lean notes: `Finset.sum_div` needs
  `Mathlib.Algebra.BigOperators.Field`, `Nat.cast_div` needs `Mathlib.Data.Nat.Cast.Field` (not
  pulled in by `Log.Deriv`).
* **Step 2 DONE (2026-10-18): binary-splitting evaluator** — `Azurite/AzNat/AtanhSplit.lean` +
  `Equiv/AtanhSplit.lean` + `Tests/AtanhSplit.lean`. Normalization: the state `(T, B, Q)` of the
  range `[l, l+n)` represents `∑_{k<n} 1/((2(l+k)+1) q^(2(k+1))) = T/(B·Q)` with
  `B = ∏_{k<n}(2(l+k)+1)`, `Q = (q²)^n` (every term carries its own `q²`, so the leaf is
  `(1, 2l+1, q²)` and the merge is `(T₁B₂Q₂ + B₁T₂, B₁B₂, Q₁Q₂)` — the second range's terms carry
  the extra `1/Q₁`); the full sum is `∑_{k<N} 1/((2k+1)q^(2k+1)) = q·T(0,N)/(B·Q)` (`atanhNumDen`).
  Recursion by fuel (`atanhSplitFuel`, `fuel = n` in `atanhSplit`) with the sequential `atanhSeq`
  as fallback, as in `BalancedProduct`. Proofs: `Spec q l n x` (the three facts above, the third
  over `ℝ`), `spec_atanhLeaf`, `spec_splitMerge` (`prod_range_add`, `sum_range_add`, `pow_add`,
  then `field_simp`), `spec_atanhSeq`, `spec_atanhSplitFuel` (induction on fuel, `Nat.add_sub_cancel'`
  for `m + (n − m)`), `atanhNumDen_eq : num/den = ∑_{k<N} atanhTerm q k`, `atanhNumDen_den_pos`.
  Tests: `#guard` on `toString` against an independent Python model of the recursion (itself checked
  against the exact rational sum), plus tree-shape independence (fuel `0`, `1`, `2` vs full). Lean
  notes: `ofNat : Nat → AzNat` lives in `AzNat/Equiv/Basic.lean` but is computable and is what
  implementation files use; `toNat_ofNat` is already simp; `#guard` with `toString` avoids needing
  `DecidableEq` on state triples.
* **Step 3 DONE (2026-10-18): `ln2PrecRound p mode`** — `AzBigExpFloat/Ln2Bracket.lean`,
  `AzBigExpFloat/Ln2.lean` (+ `Equiv/Ln2Bracket.lean`, `Equiv/Ln2.lean`, `Tests/Ln2.lean`) and the
  new **certified Ziv loop** `zivLoopCertified` in `AzBigExpFloat/Ziv.lean`. Design: the working precision
  `w` only sets the term counts `log2N_q w = (w+6)/(2⌊lg q⌋) + 1`; the bracket `ln2Bracket w =
  (lo, hi)` is exact rational arithmetic on the three `atanhRat` sums (one binary splitting each per
  level) with the tails `(4/3) t_N` added where they enlarge the bracket — one approximation per
  level, the `Roundable` pair being the two ends of its error interval (true Ziv); `hi − lo ≤
  2^(−w)` (`ln2Bracket_width`), `lo < ln 2 ≤ hi` (`ln2Bracket_mem`, `lo_lt_log_two`). Termination
  without fuel: `zivLoopCertified approx p mode w₀ h` doubles `w` from `w₀` until `roundingPossible`
  answers, with the certificate `h : ∃ f, isSome at w₀·2^f` and the well-founded measure
  `Nat.find h − f` (the `where go` helper takes `h` explicitly — a `where`-local does not capture
  outer variables used only in `termination_by`); spec `zivLoopCertified_eq` (induction on the
  measure; `go.eq_def` + `split`). The certificate `ln2Approx_isSome_exists`: `ln 2` is not a
  boundary (`boundary_repr` gives `M·2^k`, rational; `irrational_log_two`), `adjacent_boundaries`
  gives the distance `D = min(ln 2 − bm, bp − ln 2) > 0`, `exists_pow_lt_of_lt_one` a level with
  `2^(−w) < D`, then `no_boundary_of_dist` + `roundingPossible_isSome_of_no_boundary`. Spec:
  `ln2PrecRound_eq_liftVal₀ (p) [NeZero p] (mode)` (`p = 0` returns `(nan, .eq)` since 2026-10-25; it was `(zero, .lt)` before). Tests
  (`#guard`, compiled evaluation — `Nat.find`/WF recursion is fine there, but not for `decide`):
  `p = 1, 2, 3` by hand, `p = 53` (`6243314768165359/2^53`, below `ln 2`), `p = 100`
  (`878668439483319573618263538048/2^100`, below), `toString (ln2 53) = "0.6931471805599453"`.
  Lean notes: `dif_neg` deprecated — `split_ifs with hp` instead; casts `((26:ℕ):ℝ)` vs the literal
  `(26:ℝ)` are different `linarith` atoms — `simp only [Nat.cast_ofNat]`; the generic lemma
  `atanhTerm_le_half_pow` takes `2^b ≤ q` and `(2N+1) b ≥ w + 6`. Reuse: `ln 3`, `ln 5`, `ln 10`
  by their own Machin-like formulas with the same bracket/loop; `π` (Brent–Salamin items 4–6) with
  `zivLoopCertified` and `irrational_pi`.
* **Step 4 DONE (2026-10-19): float bracket, no `AzRat`.** Benchmarking `ln` showed `ln2Bracket`
  at 887 ms of 1082 at 20000 bits — not the series (6 ms) but the `AzRat` reductions (GCDs of the
  50000-bit fractions; a GCD pathology fixed the same day brought it to 236 ms, still dominant).
  Now `ln2Fractions w` forms the two exact ends as *unreduced* fractions over a common denominator
  (`AzInt` numerator `18 n₁ (d₂E₂) d₃ + 8 n₃ d₁ (d₂E₂) − 2 (n₂E₂ + 4d₂) d₁ d₃` over
  `d₁ (d₂E₂) d₃`, `E_i = atanhTailDen = 3(2N+1)q^(2N+1)` so the tail `(4/3) t_N = 4/E_i`; the
  upper end likewise) and `ln2Bracket w = (⌊lo⌋_w, ⌈hi⌉_w)` divides each once with directed
  rounding (`divFloor_abs`/`divCeiling_abs`, new signed lemmas — no positivity needed).
  `ln2Bracket_spec`: `lv ≤ ln 2 ≤ hv`, `hv − lv ≤ 8·2^(−w)` (exact width `u` plus `2·lo·u +
  2·hi·u` with `lo ≤ 1`, `hi ≤ 2`), `lv ≥ 1/5` for `w ≥ 2`; strictness from `exists_rat_of_toVal`
  (moved here from `Equiv/LnBracket`) + `irrational_log_two`; the certificate is the generic
  `exists_isSome_of_irrational` with `C = 8` (the ad-hoc `adjacent_boundaries` proof is gone).
  `log2EBracket = (⌊1/hi⌋_w, ⌈1/lo⌉_w)` for `w ≥ 2` (width `≤ 80·2^(−w)`, threshold certificate
  `W₀ = 2`). In `lnBracket` the term `ℓ ln 2` is now `|ℓ|` times the float ends (`mulFloor/
  Ceiling_err` on `ofAzNat ℓ.abs`), negated when `ℓ < 0` (`ln_L_spec`: width `≤ 12|ℓ|u`;
  `ln_final_bounds` adjusted). Timings (ms): `ln2Bracket` at 1000/5000/20000 bits 1.85/19/236 →
  0.29/4.6/57; `ln2` 2.1/20/250 → 0.29/5.9/59; `ln` 4.0/37/429 → 1.7/14/145. Breakdown at
  20000 bits: splittings 6 ms, products of the fractions 29 ms, the two divisions 23 ms; at
  100000 bits 97 / 394 / 480 ms — the divisions acted on the full ≈ 950000-bit operands.
  **Truncation DONE (same day):** `ln2Bracket` first rounds the numerator down and the
  denominator up to `w + 8` bits (`setPrecRound … .Floor/.Ceiling`, new `setPrecFloor_err`/
  `setPrecCeiling_err` in `Equiv/DirectedRounding`; the other way for the upper end), then
  divides: each division is `O(M(w))`.  Proof: `n'/d' ≤ N/D` by `div_le_div₀`, and
  `lo (1 − 4u') ≤ n'/d'` from `(1 − 4u')(1 + 2u') ≤ 1 − 2u'` (`u' = 2^(−w−8) = u/256`), likewise
  `n''/d'' ≤ hi (1 + 5u')` from `(1 + 5u')(1 − 2u') ≥ 1 + 2u'` for `u' ≤ 1/10`; the total width
  `≤ u + 14u' + 6.2u ≤ 8u` keeps the stated bound, and `lv ≥ 0.437/2 ≥ 1/5` for `w ≥ 2`.
  Positivity of the numerators needs `w ≥ 1` (`lo ≥ ln 2 − 1/2 > 0`), which `[NeZero w]` gives.
  Timings: the two divisions 23 → 1.1 ms at 20000 bits, 480 → 20 ms at 100000; `ln2Bracket`
  57 → 36 ms, `ln2` 59 → 36 ms, `ln` 145 → 125 ms at 20000 bits (`ln2Bracket` now ≈ 30 % of
  `ln`, the AGM 42 %).
* **Trimming the products DONE (same day).** The common-denominator combination (exact products
  of 50000–170000-bit numbers, 35 of the bracket's 36 ms at 20000 bits, 493 of 513 at 100000) is
  gone: each series fraction `n/d` becomes a float pair on its own (`seriesBracket`: `n`, `d`
  rounded to `k = w + 8` bits — down/up for the lower end, up/down for the upper — and one
  directed division each; `seriesBracket_spec`: `S (1 − 6·2^(−k)) ≤ lv ≤ S ≤ hv ≤ S (1 + 8·2^(−k))`
  for `k ≥ 4`), the tail bounds `(4/3) t_N ≤ (4/3)·2^(−w−6)` are replaced by the single float
  `2^(−w−5)` (`toVal_tail`; width cost `28·2^(−w−5) < 2^(−w)`), and the Machin combination
  `18 S₁ − 2 (S₂ + t) + 8 S₃` / `18 (S₁ + t) − 2 S₂ + 8 (S₃ + t)` is evaluated on floats at `k`
  bits, every operation rounded away from `ln 2` (the subtracted parts the other way); the ends
  keep precision `k`.  Proof budget: with `S₁ ≤ 1/25`, `S₂ ≤ 1/4800`, `S₃ ≤ 1/8748`
  (`sum_atanhTerm_le`, from `sum_le_atanhInv`, `atanhInv_eq` and `log x ≤ x − 1`) all
  magnitudes are `≤ 2`, so each rounding costs `≤ 4·2^(−k)` (`FloorOf.ge_of_le`/`CeilOf.le_of_le`
  with the bound `2`) and the series errors `≤ 2^(−k)` each; total width
  `≤ 2^(−w) + 28·2^(−w−5) + 208·2^(−w−8) < 2·2^(−w)`, far inside the stated `8·2^(−w)`.  Six
  divisions at `k` bits instead of ≈ 12 products and 2 divisions.  Timings (ms): `ln2Bracket` at
  1000/5000/20000/100000 bits 0.27/3.6/36/513 → 0.16/1.2/10.5/143 (the splittings alone are
  0.08/0.65/6.7/100); `ln2` 36 → 9.9 and `ln` 125 → 99 at 20000 bits (`ln2Bracket` now 10 % of
  `ln`, the AGM 55 %).  Lean notes: `simp only [ln2Bracket]` on the goal timed out (huge unfolded
  term with many `set` variables) — `refine ⟨lo, hi, hlo', hhi', …⟩` unifies by `rfl`; the
  theorem needs `maxHeartbeats 400000` (≈ 60 `linarith` calls in a 100-hypothesis context);
  `unfold f g at h₁ h₂` fails when one hypothesis lacks `g` — unfold per hypothesis. Lean notes: casts `atanhTerm (↑26) k` vs `atanhTerm 26 k` need
  `push_cast at` before `rw [← h]`; hypotheses obtained after `set u := (1/2)^w` keep the literal
  `(1/2)^w` — `rw [← hu] at` them, or `linarith` treats `2·x·(1/2)^w` and `2·x·u` as unrelated
  monomials; `haveI` on a `Prop` is a lint warning (`have`).

## Transcendence of `e` (DONE 2026-10-18)

`Azurite/Theory/Transcendental/Exp.lean`. Mathlib (pinned version) contains only the analytic part of the
Lindemann–Weierstrass project, but that part ends with the public Hermite approximation lemma
`LindemannWeierstrass.exp_polynomial_approx (f : ℤ[X]) (hf : f.eval 0 ≠ 0) : ∃ c, ∀ p >
|f(0)|, p.Prime → ∃ nₚ, ¬p ∣ nₚ ∧ ∃ gₚ, deg gₚ ≤ p deg f − 1 ∧ ∀ r ∈ f.aroots ℂ, ‖nₚ e^r − p gₚ(r)‖
≤ c^p/(p−1)!`. Hermite's theorem from it (≈ 150 lines): `rootsPoly n = ∏_{k<n}(X − (k+1))`
(`mem_aroots_rootsPoly`); `aeval_exp_one_ne_zero`: for `Q ∈ ℤ[X]` with `Q(0) ≠ 0` and `Q(e) = 0`,
cast the relation to `ℂ` (`aeval_eq_sum_range`, `Complex.exp_nat_mul`), split off `k = 0`
(`sum_range_succ'`), take the prime `p ≥ max(N, |f(0)|+1, |Q(0)|+1)` (`Nat.exists_infinite_primes`)
where `N` comes from `A c^p/(p−1)! → 0` (`FloorSemiring.tendsto_pow_div_factorial_atTop` composed
with `tendsto_sub_atTop_nat 1`, `A = ∑ ‖a_k‖`), form `E = a₀nₚ + p ∑ a_{k+1} gₚ(k+1) ∈ ℤ`
(`aeval_algebraMap_apply_eq_algebraMap_eval` makes `gₚ(k+1)` an integer), show `(E : ℂ) = ∑ a_{k+1}
(p gₚ(k+1) − nₚ e^{k+1})` by `linear_combination nₚ * relation` after splitting the sum
(`mul_sum`, `sum_sub_distrib`), bound `‖E‖ ≤ A c^p/(p−1)! < 1`, so `E = 0` (`Int.abs_lt_one_iff`)
and `p ∣ a₀ nₚ` (`Nat.prime_iff_prime_int`, `Prime.dvd_or_dvd`), contradicting `p ∤ nₚ` and
`p > |a₀|` (`Int.natAbs_dvd_natAbs`, `Nat.le_of_dvd`). `transcendental_exp_one_int` strips the
power of `X` (`exists_eq_pow_rootMultiplicity_mul_and_not_dvd`, `X_dvd_iff`, `e ≠ 0`);
`transcendental_exp_one` over `ℚ` via `IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ`;
`transcendental_exp_nat` (`IsAlgebraic.of_pow`), `transcendental_exp_rat` (`q.den`-th power to
`e^{num}`, sign via `Int.natCast_natAbs` + `IsAlgebraic.inv_iff`); `irrational_exp_one`,
`irrational_exp_rat`, `irrational_log_rat` (`Real.log_eq_zero` for `q ≠ 0`, then `exp (log r) = r`
algebraic, `isAlgebraic_algebraMap`), `irrational_log_two`. Uses: termination of `ln2PrecRound`
(and of any `ln r` constant for rational `r`) via `Nat.find`. Lean notes: `mem_aroots` needs
`Module.IsTorsionFree ℤ ℂ` (found by inference); the bound `hbound` is on `nₚ • exp r − p • aeval r gₚ`
with `zsmul`/`nsmul` — convert with `zsmul_eq_mul`, `nsmul_eq_mul`, `← norm_neg, neg_sub`.

## The AGM for `AzBigExpFloat` (DONE 2026-10-18)

`Azurite/AzBigExpFloat/Agm.lean` (+ `Equiv/Agm.lean`, `Tests/Agm.lean`). **Question answered:** is there
a theorem that `AGM(a, b)` of distinct positive dyadic (or rational) numbers is irrational, which
would make Ziv's loop provably terminating? Yes, a deep one: `AGM(1, k') = π/(2K(k))` with
`K(k) = (π/2)·₂F₁(1/2,1/2;1;k²)`, so `AGM(a, b)` for algebraic `a ≠ b` is algebraic iff a period of
an elliptic curve over `ℚ̄` is an algebraic multiple of `π`; for non-CM curves this contradicts
the `ℚ̄`-linear independence of the periods and `2πi` (Wüstholz's analytic subgroup theorem, 1989;
Masser), and for CM curves Chudnovsky (1976) proved `ω` and `π` algebraically independent — so the
AGM of two distinct positive algebraic numbers is transcendental (Schneider 1937 already gave the
transcendence of `K(k)` itself). Nothing of this is in Mathlib and it is far beyond reach, so the
implementation uses fuel: **"correctly rounded or `NaN`"** (`agmPrecRound_eq_or`), `NaN` only
when four doublings of the working precision (`agmFuel p = zivFuel (16(p + 64))`) all fail —
which the theorem says never happens for distinct inputs; `AGM(x, x) = x` is handled exactly
(`setPrecRound`), since there the loop could not terminate (`x` may be a boundary).
**2026-12-02: the case needed is now formal** — `Azurite.Schneider.irrational_AGM` (the AGM of two
distinct positive rationals is irrational; `docs/schneider_plan.md`) — and `agmPrecRound`,
`agmRatPrecRound`, `agmFloatRatPrecRound` are correctly rounded unconditionally
(`agmPrecRound_eq_liftVal₂` etc., `Equiv/Agm.lean`): the loop is `zivLoopBacked`; the bracket is
in `AzBigExpFloat/AgmBracket.lean` (proofs `Equiv/AgmBracket.lean`); the variants with explicit fuel,
their `ZivSpec`s and the `…_eq_or` statements are gone.
**Algorithm.** Interval iteration: `AgmBounds = (aLo, aHi, bLo, bHi)`, `agmStep w` computes
`aLo' = ⌊(aLo + bLo)/2⌋_w`, `aHi' = ⌈(aHi + bHi)/2⌉_w` (the halving is an exact shift),
`bLo' = ⌊√⌊aLo·bLo⌋_w⌋_w`, `bHi' = ⌈√⌈aHi·bHi⌉_w⌉_w`; since the step is monotone in both
arguments, `aLo ≤ a_n ≤ aHi`, `bLo ≤ b_n ≤ bHi` exactly (`Encloses`, `encloses_agmStep`; the
lower bounds stay `≥ 0` because `0` is a float, `roundVal_floor_spec`); after `≥ 1` step
`bLo ≤ b_m < AGM ≤ a_m ≤ aHi` (`agmB_le_AGM`, `AGM_le_agmA`, strictness `agmB_lt_AGM` new in
`AGM.lean`), the two ends re-rounded at `p`/`p+1` are the Ziv `Roundable` pair (`rounds_setPrecRound`);
`agmConverged` stops the iteration once `aHi − bLo ≤ aHi·2^(8−w)` (speed only — any number of
steps is a valid bracket), fuel `w + |e_x| + |e_y| + 2` steps. (First version compared with half an
ulp, `aHi >>> (w+1)`, which the rounding noise alone — the bounds drift apart by about `2` ulps
per step, converging to a bracket about `8` ulps wide — never satisfies, so the loop always ran its
full step fuel: correct but slow; fixed the same day.) **Fuel exhaustion likelihood.** An attempt
at working precision `w` fails iff the bracket, of relative width `≈ 2^(8−w)`, contains a
`(p+1)`-bit boundary (relative spacing `≈ 2^(−p−1)`): for a value with "random" low-order bits
the probability is `≈ 2^(9+p−w)`, i.e. `≈ 2^(−55)` at `w = p + 64`; the failures are nested
(each is "the AGM is within `c·2^(−w)` of a boundary"), so the fuel runs out only when the AGM
is within `≈ 2^(8−16(p+64))` of a boundary — probability `≈ 2^(−15p−1015)`, `< 2^(−1800)` already
at `p = 53`. The transcendence theorem forbids exact hits; an astronomically close miss would be
a Diophantine coincidence no known result excludes (no effective irrationality measure), but
nothing suggests it. Raising `agmFuel` costs nothing unless the extra levels are used. Cost: `O(lg w + lg|e_x − e_y|)` steps,
each two adds, two muls, two sqrts at precision `w` (the interval approach doubles the work of a
plain iteration but needs no rounding-error analysis). **Proofs.** `Spec.agm` and nine special-value
lemmas (`agm_coe_coe`, `agm_of_neg_left/right`, `agm_zero_of_nonneg_ne_top`, `agm_zero_top`,
`agm_top_of_pos`, …), `roundVal_floor_spec`/`roundVal_ceiling_spec` (from `roundVal_coe`,
`val_roundFloor_floatSet`, `isGreatest_roundFloor`/`isLeast_roundCeiling`, `precisionSet_exists_real`),
`addFloor_spec` … `sqrtCeiling_spec` (one `rw` chain each through `*_eq_liftVal₂`/`Spec.*_coe_coe`),
`toVal_half`, `encloses_init/agmStep/agmIter`, `agmApprox_spec`, `zivLoop_eq_of_ne_nan` (new, in
`Equiv/Ziv.lean`), and the 16-case `agmPrecRound_eq_or` (`cases x <;> cases y`, `simp` with the
special-value lemmas and `finiteVal_true_pos_ereal`/`finiteVal_false_neg_ereal`; the finite–finite
case splits on `eqIEEE` via `eqIEEE_iff`). Tests: `AGM(1,2)`, `AGM(24,6)` (Gauss), homogeneity
`AGM(1,1/2)`, `AGM(3,1/8)` at 53 and 100 bits with 80-digit references, `AGM(x,x)`, all special
values. Lean notes: `roundFloor`/`isGreatest_roundFloor` need `open RoundingTarget`;
`finiteVal_true_pos'` already exists (`RoundScaled.lean`) — pick distinct names; conditional simp
lemmas (`agm_top_of_pos (h)`) are best passed instantiated; `if_pos`/`if_neg` deprecated —
`simp only [heq, ↓reduceIte]`; `split at hne` on a shared `match` also splits the goal.
* **Variants (2026-10-18): `agmRatPrecRound q₁ q₂` and `agmFloatRatPrecRound x q`.** The engine
  was generalized to `agmApproxFrom s₀ fuel w` (any initial enclosure `Encloses a b 0 s₀`,
  `agmApproxFrom_spec`); a rational is seeded by `ratBounds q w = ((ofAzRatRound q w .Floor).1,
  (… .Ceiling).1)` with `ratBounds_spec` (floor `≤ q ≤` ceiling, floor `≥ 0` when `q ≥ 0`, from
  `ofAzRatRound_eq_roundVal` + `roundVal_floor/ceiling_spec`). Rational–rational: negatives →
  `NaN`, zero → `0`, `q₁ = q₂` (structural, `DecidableEq`; = value equality by `toRat_injective`)
  → `ofAzRatRound q₁ p mode`, else Ziv; spec `agmRatPrecRound_eq_or` against `liftVal₀ (Spec.agm
  q₁ q₂)`. Float–rational: the special values as for floats; the exact case `x = q` cannot use
  `toAzRat?` (it materializes `x`, infeasible for huge exponents) and is detected instead by
  `(subRatPrecRound x q 1 .Floor).1.isZero` — the proven correctly rounded `x − q` (its Ziv loop
  has an explicit fuel certificate) at one bit is zero iff `x − q = 0` (`subRat_isZero_iff`,
  via `eq_zero_of_roundFloor_eq_zero`: no underflow, so a nonzero real never rounds to zero);
  spec `agmFloatRatPrecRound_eq_or` against `roundVal p mode (x.toVal.bind fun a => Spec.agm a q)`.
  Order facts for `AzRat`: `q < 0 ↔ (toRat q : ℝ) < 0` (`azRat_lt_zero_iff`, the `LT` instance is
  `cmp q r = .lt` + `cmp_eq_compare`), `q = 0 ↔ toRat q = 0`. Tests: the same reference values
  through all three entry points (`AGM(1,2)`, `AGM(3,1/8)`), consistency of rational vs mixed on
  the non-dyadic `AGM(1, 1/3)`, exactness of equal arguments (`3/4` is a 2-bit float: `.eq`; `7/4`
  rounds), special values. Lean notes: `hz : q ≠ 0` does not `rw` with an iff (`Ne` is not
  unfolded) — use `fun h => hz (iff.mpr h)`; `subst hz` on `q = 0` simplifies `if 0 < 0` with the
  hypothesis `¬ 0 < 0`; lemmas used by a later section must be defined before it (moved the
  `finiteVal_*_ereal` sign lemmas).
* **`log₂ e = 1/ln 2` DONE (2026-10-18)** — `log2EPrecRound`/`log2E` in `Ln2.lean`. The reciprocal of
  the exact `ln 2` bracket is an exact bracket: `log2EBracket w = (1/hi, 1/lo)` (`AzRat` division),
  `1/hi ≤ 1/ln 2 ≤ 1/lo` (`log2EBracket_mem`, `inv_anti₀`), width `(hi − lo)/(lo·hi) ≤ 8·(1/2)^w`
  (`log2EBracket_width`: `lo ≥ ln 2 − 1/2 > 0.19` for `w ≥ 1` via `Real.log_two_gt_d9`,
  `hi > 0.69`, so `1/(lo·hi) < 8`), certificate from `irrational_log_two.inv`. The Ziv certificate
  argument is now generic: `exists_isSome_of_irrational` in `Equiv/Ziv.lean` (irrational `v`,
  brackets of width `≤ C (1/2)^w` ⇒ `∃ f`, via `adjacent_boundaries` + `no_boundary_of_dist`) with
  `not_mem_floatSet_of_irrational`; new constants of this shape need only `Rounds`, containment,
  a width bound and an irrationality proof. Tests at 1, 2, 3, 53, 100 bits
  (`6497320848556798/2^52` below, `914416617264592211221101407495/2^99` above),
  `toString (log2E 53) = "1.4426950408889634"`. Spec also stated as `Real.logb 2 (Real.exp 1)`.
  Naming: `log2E` — base-2 logarithm of `e` (the `ln`/`log2` convention).

## Gauss's constant `G = 1/AGM(1, √2)` for `AzBigExpFloat` (DONE 2026-10-18)

`G = 0.83462684167407318628142973279904680899399301349034700244982737010368…`
`= Γ(1/4)²/(2π)^(3/2) = √2 K(1/√2)/π = ϖ/π` (lemniscate constant over `π`).

* **Irrationality.** No proof simpler than the general AGM one: `G = Γ(1/4)²/(2π)^(3/2)`, so
  irrationality of `G` is Chudnovsky's (1976) algebraic independence of `π` and `Γ(1/4)` — the CM
  case (`k = 1/√2`, `τ = i`) of the periods argument in `reference_agm_transcendence`. Nothing in
  Mathlib; even the irrationality of `Γ(1/4)` alone is not elementary. Hence **fuel**.
* **Implementation** (`AzBigExpFloat/GaussConstant.lean`). `gaussApprox w`: seed `⟨one, one, ⌊√2⌋_w,
  ⌈√2⌉_w⟩` (`sqrt2PrecRound w .Floor/.Ceiling`), one forced `agmStep` then `agmIter w (w + 4)`,
  bracket `lo = ⌊1/aHi⌋_w`, `hi = ⌈1/bLo⌉_w` (`divPrecRound one · w .Floor/.Ceiling`), Roundables
  by `setPrecRound`. `gaussConstantPrecRound p mode = zivLoop gaussApprox p mode (agmFuel p)
  (p + zivGuardBits)`; `gaussConstant p` nearest. Cost: one AGM at each Ziv level (≈ lg w steps,
  each an add, a mul and a sqrt at precision `w`) plus one division.
* **Proofs** (`Equiv/GaussConstant.lean`). (Historical: the disjunction below was replaced on
  2026-11-19 by `gaussConstantPrecRound_eq_liftVal₀`, without the `NaN` alternative; the weak
  form was removed on 2026-12-03.) `gaussConstantPrecRound_eq_or : … = liftVal₀
  (1/AGM(1, √2)) p mode ∨ … = (nan, .eq)` via `zivLoop_eq_of_ne_nan` and `gaussApprox_spec`
  (`lv ≤ G ≤ hv`, `lv < G` strictly so `lv = G → hv = G` holds vacuously). Two ingredients
  beyond `Equiv/Agm`: (a) `LowerGeOne` — both lower bounds stay `≥ 1` under `agmStep`
  (`⌊(a+b)/2⌋ ≥ 1` since `2 ∈ floatSet w`, `⌊√⌊ab⌋⌋ ≥ 1` since `1 ∈ floatSet w`; generic
  `roundVal_floor_ge`: rounding down a real `≥ c` with `c` a float stays `≥ c`), so `bLo > 0` and
  `1/bLo` is a finite upper bound; (b) `AGM_lt_agmA` (new in `Chapter4/AGM.lean`): `AGM a b <
  a_n` for `a ≠ b`, `n ≥ 1`, from `a_{n+1} = (a_n + b_n)/2 < a_n`. Also `gaussConstant_eq_ellipticK`
  (`AGM_smul`, `AGM_comm`, `one_div_AGM_one`, `sqrt_one_sub_salaminB0_sq`).
* **Tests** (`Tests/GaussConstant.lean`): precisions 1, 2, 3, 53, 100 with all four comparison
  outcomes (`G·2^53 = 7517650266313539.927…` so nearest rounds up at 53 and is `.gt`;
  `G·2^100 = …728.083…` so nearest rounds down at 100 and is `.lt`); `toString (gaussConstant 53) =
  "0.8346268416740732"`.
* **Fuel.** Same analysis as the AGM: exhaustion only if `G` is within `≈ 2^(−16(p+64))` of a
  rounding boundary at precision `p`, probability `≈ 2^(−15p−1015)` per call.

## `π` for `AzBigExpFloat` (DONE 2026-10-18, fuel-free)

Files: `AzBigExpFloat/PiBracket.lean`, `AzBigExpFloat/Pi.lean`, `AzBigExpFloat/Equiv/DirectedRounding.lean`,
`AzBigExpFloat/Equiv/PiBracket.lean`, `AzBigExpFloat/Equiv/Pi.lean`, `AzBigExpFloat/Tests/Pi.lean`; theory added
to `Chapter4/BrentSalamin.lean` and `AzBigExpFloat/Equiv/Ziv.lean`.

* **Fuel.** None. The AGM needed fuel because the *target value* might be a rounding boundary
  (not formalizable); `π` is irrational (`irrational_pi`), so once the bracket width tends to
  zero the certified loop terminates: `piPrecRound` is total and `piPrecRound_eq_liftVal₀` is
  unconditional. The price is a quantitative width analysis of the interval iteration, which the
  fuel version of the AGM skipped.
* **Steps.** `piSteps w = ⌊lg w⌋ + 1`. Theory (`BrentSalamin.lean`): `a₁ − b₁ ≤ 1/64`
  (`salamin_gap_one_le`, from `0.7071 < 1/√2 < 0.70711`), so by `agm_gap_le`
  `a_n − b_n ≤ 8·2^(−8·2^(n−1))` (`salamin_gap_le_pow`), and `|π_N − π| ≤ 7·2^N (a_N − b_N)² ≤
  2^(9+N−8·2^N) ≤ 2^(−w)` when `w + N + 9 ≤ 8·2^N` (`abs_salaminApprox_sub_pi_le_pow`), which
  `piSteps` satisfies (`piSteps_spec`, from `w < 2^(⌊lg w⌋+1)` and `⌊lg w⌋ < w`).
* **Algorithm** (`PiBracket.lean`). Enclosures `[a⁻, a⁺]`, `[b⁻, b⁺]`, `[s⁻, s⁺]` at precision
  `w`; `a' = ⌊a⁻+b⁻⌋/2, ⌈a⁺+b⁺⌉/2`; `b' = ⌊√⌊a⁻b⁻⌋⌋, ⌈√⌈a⁺b⁺⌉⌉`; `d = max(⌊a⁻−b⁺⌋, 0), ⌈a⁺−b⁻⌉`
  (the clamp matters once the AGM has converged below the enclosure width);
  `t = ⌊d⁻²⌋·2^(n−1), ⌈d⁺²⌉·2^(n−1)` (exact shifts; `2^(n+1)((a−b)/2)² = 2^(n−1)(a−b)²`);
  `s' = ⌊s⁻ − t⁺⌋, ⌈s⁺ − t⁻⌉`. Seed `a₀ = 1` exactly, `b₀ = ⌊1/√2⌋_w, ⌈1/√2⌉_w`
  (`sqrt2Over2PrecRound`), `s₀ = 1/2` exactly. Then `a_{N+1}` by one more mean,
  `n = 2a² ∈ [2⌊a⁻²⌋, 2⌈a⁺²⌉]`, `π_N ∈ [⌊n⁻/s⁺⌋, ⌈n⁺/s⁻⌉]`, widened by `2^(1−w)` on both sides
  (`powerOf2 (1 − w)`; `2^(1−w) > 2^(−w)` makes the lower end *strictly* below `π`, as
  `zivLoopCertified_eq` needs). Cost: `⌊lg w⌋ + 1` steps of one mul, one sqrt, one square, three
  add/sub at precision `w`, then a division — the standard Brent–Salamin cost, twice (two ends).
* **Width analysis** (`Equiv/PiBracket.lean`, for `w ≥ 64`; Ziv starts at `p + 64`). Generic
  tool (`Equiv/DirectedRounding.lean`): rounding `x ≥ 0` down/up at precision `w` moves it by at
  most `2x·2^(−w)` (`roundVal_floor_err`/`roundVal_ceiling_err`, from `truncError_spec`:
  `ulp = 2^(e−w) ≤ 2·|y|·2^(−w)`), lifted to every operation (`addFloor_err`, …). Invariant
  `PiEncloses w n`: with `W_n = (a⁺−a⁻)+(b⁺−b⁻)` and `u = 2^(−w)`, `W_n ≤ 2^(2n+4) u` and
  `s⁺−s⁻ ≤ 2^(3n+7) u`. Step: `W' ≤ 2.5 W + 21u` (mean: `W/2 + 5u`; geometric mean:
  `√m⁺ − √m⁻ ≤ (m⁺−m⁻)/(3/5)` since `m⁻ ≥ (29/48)² − 2u ≥ 9/25`, giving `2W + 16u`);
  `d⁺ − d⁻ ≤ 2W + 4u` in both clamp cases (if `a⁻ − b⁺ < 0` then `a − b < W`);
  `e⁺ − e⁻ ≤ 4W + 12u`; `t⁺ − t⁻ ≤ 2^(n−1)(4W + 12u) ≤ 2^(3n+6) u`; `s` adds `t`-width plus `4u`.
  All true values stay in `[2/3, 1]` (`salamin_facts`), `s_n ∈ (1/3, 1/2]`, so the ends are
  bounded and the lower ends positive once `2^(3N+16) u ≤ 1/16`, which holds for `w ≥ 64` via
  `2^N ≤ 2w` and `w³·2^30 ≤ 2^w` (`cube_mul_le_two_pow`). Final bracket width
  `≤ 2^(3N+16) u ≤ piEps w = 2^19 w³ 2^(−w) → 0` (`tendsto_piEps`, Mathlib's
  `tendsto_pow_const_mul_const_pow_of_abs_lt_one`).
* **Ziv.** Two generalizations in `Equiv/Ziv.lean`: `exists_isSome_of_irrational_threshold`
  (bracket valid only for `w ≥ W₀`, width `ε w → 0` instead of `C (1/2)^w`) and
  `zivLoopCertified_eq_threshold` (bracket valid only for `w ≥ w₀`; the loop never looks below
  `w₀`; the old `zivLoopCertified_eq` is now a corollary).
* **Tests** (`Tests/Pi.lean`): precisions 1, 2, 3, 53, 100 with the exact comparisons (`π·2^51 =
  7074237752028440.4506…` so nearest at 53 bits rounds down, `.lt`; `π·2^98 = …488.8396…` so
  nearest at 100 bits rounds down, `.lt`), `toString (pi 53) = "3.141592653589793"`, and 200 bits.
* **Proof-engineering notes.** The step lemma was split into three building blocks
  (`mean_step`, `geo_step`, `diffsq_step`) with small contexts: `nlinarith` in a 40-hypothesis
  context timed out. Products of hypotheses are formed explicitly with `mul_le_mul`; the big
  linear steps use `linarith only [...]`. `mul_le_one₀` is deprecated (lint warning) — a local
  `mul_le_one_of` replaces it.

## The lemniscate constant `ϖ` for `AzBigExpFloat` (DONE 2026-10-19)

`ϖ = 2.62205755429211981046483958989111941368275495143162316281682170380079058707041425023…`

* **Definition** (`Chapter4/Lemniscate.lean`): `lemniscate = 2 ∫₀¹ dt/√(1 − t⁴)` (the integrand
  is `(√(1 − t⁴))⁻¹`, zero at `t = 1` by Lean's conventions). Integrability by comparison with
  `(1 − t)^(−1/2)` (`intervalIntegrable_rpow'` + `comp_sub_left`, `mono_fun'`). The
  substitution `t = cos φ` uses Mathlib's `integral_comp_mul_deriv'''` (continuity of the
  integrand only on the image of the *open* interval, integrability on the closed one): since
  `1 − cos⁴φ = sin²φ (1 + cos²φ)`, `g(cos φ) sin φ = 1/√(1 + cos²φ) = (1/√2)/√(1 − sin²φ/2)` on
  `(0, π/2]`, so `∫₀¹ g = K(1/√2)/√2` and `ϖ = √2 K(1/√2)` (`lemniscate_eq_sqrt_two_mul_ellipticK`);
  with `ellipticK_salaminB0` and `AGM(1, √2) = √2 AGM(1, 1/√2)`: `ϖ = π/AGM(1, √2) = π · G`.
* **Algorithm** (`AzBigExpFloat/Lemniscate.lean`), as requested: `ϖ = π · G`. `piApprox` and
  `gaussApprox` were split into the float pairs `piBracket w`/`gaussBracket w` plus the
  `setPrecRound` wrappers; `lemniscateBracket w = (⌊π⁻ G⁻⌋_w, ⌈π⁺ G⁺⌉_w)`. Two AGMs per Ziv
  level (one for `π`, one for `G`). Fuel `agmFuel p` (irrationality of `ϖ` is Schneider's
  theorem, unavailable); spec `lemniscateConstantPrecRound_eq_or`.
* **Proof** (`Equiv/Lemniscate.lean`): `piBracket_spec` (now also `0 ≤ lv`) and
  `gaussBracket_spec` (now with `0 ≤ lv`, `lv < G`) give `π⁻ G⁻ < π G ≤ π⁺ G⁺`; the strictness
  (`lv = ϖ → hv = ϖ` vacuous) comes from `π⁻ < π` and `G⁻ < G` with `G⁻ ≥ 0`. New Ziv lemma
  `zivLoop_eq_of_ne_nan_threshold` (bracket valid only for `w ≥ w₀`, as `piBracket_spec` needs
  `w ≥ 64`).
* **Alternative not taken**: one AGM via `ϖ_N = √2 a_{N+1}/s_N` from the Brent–Salamin
  quantities (`ϖ = √2 M'/s_∞`, error `≤ 9·2^N (a_N − b_N)²`); would halve the cost.
* **Tests** (`Tests/Lemniscate.lean`): precisions 1, 2, 3, 53, 100 with exact comparisons
  (`ϖ·2^51 = 5904348712226992.4357…`, `ϖ·2^98 = …072.3447…`), `toString … 53 =
  "2.6220575542921196"`.

## `ln` for `AzBigExpFloat` (DONE 2026-10-19, fuel-free, AGM)

Files: `AzBigExpFloat/LnBracket.lean`, `AzBigExpFloat/Ln.lean`, `AzBigExpFloat/Equiv/LnBracket.lean`,
`AzBigExpFloat/Equiv/Ln.lean`, `AzBigExpFloat/Tests/Ln.lean`.

* **Method.** MCA §4.8.2 (`abs_pi_div_AGM_sub_log_le`): for `0 < k ≤ 1`,
  `|π/(2 AGM(1, k)) − ln(4/k)| ≤ (k²/4)(2 − ln k)`. At working precision `w` let
  `h = lnH w = ⌊w/4⌋ + 2`; scale `x = m·2^e` (`m ∈ [1/2, 1)`) to `y = x·2^ℓ`,
  `ℓ = 2h + 2 − e`, so `y ∈ [2^(2h+1), 2^(2h+2))` and `k = 4/y ∈ [2^(−2h), 2^(1−2h)]`
  (`ln_scale`); the error is then `≤ (2h + 2) 2^(−4h) ≤ 2^(size(2h+2) − 4h)` (`agmLog_bounds`,
  an exact power of two `eps` added on both sides). `ln x = π/(2 AGM(1, k)) − ℓ ln 2`.
  Rejected alternative: series + repeated square roots (slower at every precision here).
* **Fuel.** None: `ln x` is irrational for every float `x ≠ 1` (`irrational_log_rat`, since float
  values are rational — `exists_rat_of_toVal`), and the width tends to zero, so
  `zivLoopCertified` (threshold form, start `p + 64`) terminates; `x = 1` is caught by `eqIEEE`
  and returns `(zero, .eq)`; `lnPrecRound_eq_liftVal` is unconditional for `p ≠ 0`.
* **Algorithm** (`LnBracket.lean`). `kLo/kHi = ⌊4/y⌋_w, ⌈4/y⌉_w` (`4 = one <<< 2`, exact);
  the interval AGM `agmStep` of `Agm.lean` iterated `lnSteps w = 2⌈lg 2h⌉ + 3` times from
  `⟨1, 1, kLo, kHi⟩` (`agmIterN`); `qLo = ⌊(π⁻/2)/a⁺⌋`, `qHi = ⌈(π⁺/2)/b⁻⌉` with `piBracket w`;
  `LLo/LHi = ⌊min(ℓ·l₁, ℓ·l₂)⌋, ⌈max(ℓ·l₁, ℓ·l₂)⌉` with the rational `ln2Bracket w` (the `min/max`
  handle the sign of `ℓ`); result `(⌊⌊qLo − eps⌋ − LHi⌋, ⌈⌈qHi + eps⌉ − LLo⌉)`. Cost:
  `lnSteps w ≈ 2 lg w` AGM steps (one mul, one sqrt, two add/sub at precision `w`, twice for
  the two ends) plus `piBracket w` (`lg w` Brent–Salamin steps), `ln2Bracket w`
  (binary splitting) and three divisions.
* **Width analysis** (`Equiv/LnBracket.lean`, `w ≥ 64`, `u = 2^(−w)`). The AGM is
  homogeneous, so the natural invariant is *relative*: `RelEncloses a b n δ s` says the ends of
  `s` enclose `a_n, b_n` within factors `1 ∓ δ`; one `agmStep` adds `8u` (`relEncloses_agmStep`:
  the mean rounds within `1 ± 2u`, the square root of a product within `(1 ± 2u)(1 ± u)`, with
  `√(1−t) ≥ 1−t`, `√(1+2t) ≤ 1+t`), so after `S` steps `δ = 8uS` (`relEncloses_agmIterN`).
  The exact gap after `S = lnSteps w` steps is `≤ 8·2^(−5h)` (`agm_log_gap`:
  `agm_log_iterations` gives `≤ 8·2^(−2h)` at `2⌈lg 2h⌉ + 1` steps, then two quadratic
  steps `gap' ≤ gap²/(8b)` with `b ≥ 1/(2h+3)`). With `AGM ∈ [1/(2h+3), 1]` the quotient
  width is `≤ (piEps w + 2(a⁺ − b⁻))·(3W)²`, `W = w + |e| + 8`; `|ℓ| ≤ W`, so the `ℓ ln 2`
  term has width `≤ 5|ℓ|u` (`ln_L_spec`); all magnitudes are `≤ 17W`, so the four outer
  roundings add `≤ 108 W u`; total `≤ lnEps e w = 2^40 W^5 u` (`ln_final_bounds`, a pure
  real lemma with ~30 hypotheses — kept separate from `lnBracket_spec` whose context holds the
  float terms; `tendsto_lnEps` via `tendsto_pow_const_mul_const_pow_of_abs_lt_one` after
  expanding `(w + c)^5`).
* **Proof-engineering notes.** `set` on a real expression *after* unfolding `lnBracket` in the
  goal (huge float terms) caused whnf timeouts — the `set`s go before the unfolding, and the
  goal is rewritten back to the `set` variables (`rw [← hh_def, hS_eq, ← hℓ, ← heps]`) so the
  final `refine` is syntactic. The implementation must use the exact term the value lemma
  states (`one <<< 2`, not `powerOf2 2`): otherwise unification unfolds float arithmetic.
  `nlinarith` was replaced by explicit `mul_le_mul_of_nonneg_*` products + `linarith` in the
  step lemma; `ln_final_bounds` needs `maxHeartbeats 800000` (many `linarith` calls in a
  60-hypothesis context).
* **Tests** (`Tests/Ln.lean`): special values, `ln 2 = ln2` at 53/200 bits in three modes,
  `ln 10`, `ln 3`, `ln ½`, `ln 1.5`, `ln 10^±12`, `ln 2^100` at 53 bits, floor/ceiling tags,
  `ln 10` and `ln 3` at 200 bits.
* **Timings (2026-10-19, `az_float_ln`, ms per call, median of 3 over `ln 10, ln 3, ln ½, ln 1.5`;
  bracket pieces at `w = P + 64`).**

  | bits | `ln` | `lnBracket` | AGM only | `piBracket` | `ln2Bracket` | `sqrt` | `pi` | `ln2` |
  |---:|---:|---:|---:|---:|---:|---:|---:|---:|
  | 53 | 0.54 | 0.56 | 0.19 | 0.12 | 0.14 | 0.002 | 0.13 | 0.14 |
  | 200 | 1.20 | 1.18 | 0.32 | 0.20 | 0.49 | 0.006 | 0.20 | 0.51 |
  | 1000 | 6.3 | 6.3 | 0.81 | 0.52 | 3.7 | 0.012 | 0.52 | 3.7 |
  | 5000 | 88 | 88 | 5.7 | 3.6 | 59 | 0.069 | 3.7 | 60 |
  | 20000 | 1077 | 1082 | 52 | 33 | 887 | 0.53 | 33 | 905 |

  After the GCD fix below (same day): `ln` 0.57 / 1.0 / 4.0 / 37 / 429 ms at 53 / 200 / 1000 /
  5000 / 20000 bits; `ln2Bracket` 0.15 / 0.34 / 1.8 / 19 / 236 ms; `ln2` 250 ms at 20000 bits.

  The Ziv loop succeeds at the first level (`ln ≈ lnBracket`). **Fix found by the benchmark:**
  `lnApprox`, `piApprox`, `gaussApprox`, `lemniscateApprox` built the bracket *inside* the two
  `Roundable` closures, and `roundingPossible` calls them three times (`l (p+1)`, `h (p+1)`,
  `h p`), so every bracket was computed three times (`ln` and `pi` were 3× `lnBracket`/`piBracket`);
  the bracket is now a `let` outside the closures (as `ln2Approx` already did). The proofs were
  unaffected.
* **Where the time goes.** Above 1000 bits `ln2Bracket` dominates (887 of 1082 ms at 20000 bits):
  not the binary splitting (6 ms for the three series) but the `AzRat` reductions — each GCD of
  the ≈ 51000-bit numerator/denominator takes 190 ms (`az_float_ln2_breakdown`), and the bracket
  does about five of them (`ofAzNatPair` ×3, the `+`/`−`/`·` of the combination). The GCD
  dispatch is the culprit: the *quadratic middle layer* (`halfBinaryGcdQuadraticThreshold =
  65536` bits, tuned on random operands with a planted common factor of a third of the size)
  takes 190 ms on these operands where the forced recursion (`gcdHalfBinaryWith 64 0`) takes
  15 ms (11.4 vs 1.6 ms at 11600 bits); on the `az_nat_gcd` random operands the quadratic layer is
  still slightly faster (25.7 vs 28.5 ms at 50000 bits, 1.5 vs 3.0 ms at 12000).
  **(a) FIXED 2026-10-19** (`docs/gcd_plan.md`): the word base case stalled on a low window
  divisible by `2^62` (the `ln 2` denominators carry `2^(2N)`) and the round fell back to the
  binary GCD; the quadratic round now strips the powers of two and re-pairs, the 51000-bit GCD is
  12.5 ms, and the threshold (re-tuned on planted-factor and coprime operands) stays at 65536
  bits.  `ln` at 20000 bits: 1077 → 429 ms; `ln2Bracket` 887 → 236 ms — the remaining `ln 2`
  cost is the `AzRat` combination of the three fractions (GCDs of 100k–400k-bit numbers).
  **(b) DONE 2026-10-19**: the float bracket of `ln 2` (ledger of the `ln 2` section, Step 4) —
  `ln` at 20000 bits 429 → 145 ms (`ln2Bracket` 236 → 57 ms, now comparable to the AGM's 52 ms),
  at 5000 bits 37 → 14 ms, at 1000 bits 4.0 → 1.7 ms.

* **Point-valued AGM with an a priori error bound (2026-11-08).**  The AGM of `lnBracket` ran as
  an *interval* iteration (`agmStep`: `aLo, aHi, bLo, bHi`, 2 additions + 2 products + 2 square
  roots per step).  It now runs on a **single pair with every operation rounded down**
  (`agmStepLo`/`agmIterLoN` in `Agm.lean`, half the work), from `(1, ⌊k⌋_w)` (one directed
  division instead of two).  Error analysis (`Equiv/LnBracket.lean`): `RelLower a b n δ s` says
  `A_n(1 − δ) ≤ a ≤ A_n`, `B_n(1 − δ) ≤ b ≤ B_n`; one rounded-down step adds `8 · 2^(−w)` to `δ`
  (`relLower_agmStepLo` — exactly the lower halves of the former `relEncloses_agmStep`, since
  `(a + b)/2` and `√(ab)` are monotone and homogeneous of degree 1, so relative errors compose
  multiplicatively and `(1 − δ)(1 − 2u)² ≥ 1 − δ − 8u`), hence `δ_S = (2 + 8S) 2^(−w)` after `S`
  steps (`relLower_agmIterLoN`).  The bracket is `[b_S, ⌈a_S + δ_S⌉_w]` with `δ_S` the exact float
  `lnAgmDelta w S = (8S + 2) · 2^(−w)`: `b_S ≤ B_S ≤ AGM ≤ A_S ≤ a_S + δ_S A_S ≤ a_S + δ_S`
  (`A_S ≤ 1`), width `≤ (A_S − B_S) + 2δ_S + 3u ≤ 8 · 2^(−5h) + 3δ_S` (`lnAgm_spec`,
  `ln_agm_widen`); `ln_final_bounds` takes the width with the constant `3` instead of `2`
  (`300 W u` instead of `200`, absorbed by the `2^40` slack), so `lnEps` and everything
  downstream (`lnRat`, `lnP1`, `ln 10`, the `log` family) are unchanged.  The interval lemmas
  `RelEncloses`/`relEncloses_*` were removed; `agmIterN` is kept for the benchmark
  (`az_float_ln` now has columns `agm` (new) and `agmIv` (interval)).  **Timings (2026-11-08,
  quiet machine, ms per call, median of 3 over `ln 10, ln 3, ln ½, ln 1.5`; "old" = the
  2026-10-19 binary run the same day, "new" = this change; `agmIv` is the interval AGM timed
  inside the new binary):**

  | bits | `ln` old | `ln` new | AGM old | AGM new (`agmIv`) | `piBracket` | `ln2Bracket` |
  |---:|---:|---:|---:|---:|---:|---:|
  | 53 | 0.418 | 0.305 | 0.219 | 0.109 (0.218) | 0.140 | 0.029 |
  | 200 | 0.595 | 0.438 | 0.327 | 0.165 (0.329) | 0.206 | 0.044 |
  | 1000 | 1.59 | 1.14 | 0.845 | 0.420 (0.837) | 0.528 | 0.151 |
  | 5000 | 10.8 | 7.8 | 5.88 | 2.88 (5.71) | 3.59 | 1.12 |
  | 20000 | 97.2 | 69.3 | 52.7 | 26.5 (52.0) | 33.1 | 9.6 |

  The AGM halves exactly as predicted; `ln` is `1.37–1.40×` faster at every precision.  (The
  `ln2Bracket` figure is `9.6` ms at 20000 bits, not the `57` quoted above — that number predates
  the GCD and float-bracket fixes.)  The remaining budget at 20000 bits is `π` `33` + AGM `26.5` +
  `ln 2` `9.6` ms: Brent–Salamin `π` is now the largest piece, and the same rounded-down device
  applies to it (`a, b, s` on single floats; the `(a − b)²` term is absolutely small).
  Not done: `agmApprox` (the general `agm` function, adaptive stopping on `Encloses`) and
  Brent–Salamin `π` still use interval iterations.  Benchmark modules `AzBigExpFloatToString`,
  `AzNatGcd`, `AzRatProfile`, `AzBigExpFloatLn` needed `: Array Nat` ascriptions on their
  `let bitsList := match cfg[…]` (the toolchain now infers `Std.Rio ℕ` from the `for` loop; the
  gate does not build the `benchmark` executable, so this had gone unnoticed).  Side effect: the kernel-checked endpoint data
  of `½ ln 10` in `Texts/DLMF/Chapter4/Section45Numerics.lean` (`e45HalfLn10_data`) changed in its
  lower end and was recomputed — a `decide +kernel` on stale data reports "failed to reduce",
  not "false".

* **Point-valued Brent–Salamin `π` (2026-11-08).**  `piBracket` ran the Brent–Salamin
  iteration on intervals (`PiBounds`: six floats, `a`/`b`/`s` each bracketed, `clampNonneg` on
  the lower ends).  It now runs on a **single triple `PiPt = ⟨a, b, s⟩` with every operation
  rounded down** (`piStep`/`piIter`/`piInit` in `PiBracket.lean`: `a ← ⌊a + b⌋/2`,
  `b ← ⌊√⌊ab⌋⌋`, `s ← ⌊s − ⌊(⌊a − b⌋)²⌋ · 2^(n−1)⌋`), followed by one point quotient
  `q = ⌊2⌊(⌊a + b⌋/2)²⌋ / s⌋` and the **a priori absolute slack**
  `piErr w = 2^(3N + 13 − w)` (`N = piSteps w`): `piBracketAt w = (⌊q − e⌋, ⌈q + e⌉)`.  The
  analysis is *absolute*, not relative, because `s` is a difference (`Equiv/PiBracket.lean`):
  with `W` the current error of `a` and `b`, `mean_step` adds `3u`, `geo_step` quadruples
  (`|√m − √(ab)| ≤ 3/2 |m − ab|` on `ab ≥ 1/3`, needs `16u ≤ W ≤ 1/16`), `diffsq_step` gives
  `|e − (a − b)²| ≤ 2W + 4u` with `0 ≤ e ≤ 1/2`; the invariant `PiPoint w n p` is
  `|a − a_n|, |b − b_n| ≤ 2^(2n+4) u` and `|s − s_n| ≤ 2^(3n+7) u` (`piPoint_init`,
  `piPoint_step`, `piPoint_iter`).  The final quotient has `|q − π_N| ≤ 27 V`
  (`V = 2^(3N+7) u`), so `E = 64 V = piErr w` and the raw bracket width is
  `≤ 2E + 36u ≤ 2^(3N+16) u` (`piBracketAt_spec`).  The old `PiBounds`, its lemmas and
  `toVal_powerOf2_one_sub` were removed; `clampNonneg` stays (used by `Interval.lean`).
  **The a priori bound is a real loss of `3N + 16 ≈ 3 lg w` bits**, and this bit: the interval
  iteration tracked the actual, much smaller, rounding error, so the old `piBracket w` was a few
  ulps wide while the raw point bracket is `2^(3N+16)` ulps wide.  Inside `lnBracket` the
  relative error of `π` is multiplied by `ln y ≈ w ln 2 / 2 ≈ 2^13` at 20000 bits, so the `ln`
  bracket at `w = p + 64` became `≈ 2^(3N + 16 + 13 − 64) ≈ 2^9` ulps wide and Ziv's loop needed
  a **second pass** (first measurement: `piBracket` `33.1 → 16.7` ms and `lnBracket` `69 → 53`
  ms at 20000 bits as predicted, but `ln` `69 → 221` ms, `7.8 → 14.4` at 5000; `pi p` itself,
  with `≈ 2^(−5)` ulps of slack, still rounded in one pass).  Fix: `piBracket w` runs the
  iteration at the working precision `piWork w = w + 3 piSteps w + 16` (`piBracket w =
  piBracketAt (piWork w)`); since `3N + 16 < w` for `w ≥ 64` (`three_mul_add_lt_two_pow`,
  `piWork_le_two_mul`), `piSteps (piWork w) ≤ N + 1` (`piSteps_piWork_le`) and the width is
  `≤ 2^(3(N+1)+16) 2^(−w−3N−16) = 2^(3−w)` (`piBracket_spec_width`), i.e. **eight ulps**, tighter
  than the interval version ever was; `piBracket_spec` with `piEps w` follows and nothing
  downstream changes.  The extra `≈ 3 lg w + 16` bits cost `0.3 %` at 20000 bits and `≈ 30 %`
  of the `π` time at 53 bits (`w = 117 → 154`, one more step), still far below the interval
  version.  Kernel-checked endpoint data that depends on `π` was recomputed with `#eval`
  (twice — after the point iteration and again after `piWork`) in
  `Texts/DLMF/Chapter2/Section11Numerics.lean` (`s11Q1/Q2/Q3/S3/I10_data`),
  `Texts/DLMF/Chapter3/Section12.lean` (`pi128_data`; the 20-decimal claim `dlmf_3_12_1` was moved from
  `Encl.pi 96` to `Encl.pi 128` when the raw bracket was too wide, and left there),
  `Texts/DLMF/Chapter3/Section5GaussHermiteTables.lean` (the rational bounds `hermPiL`/`hermPiU` =
  the ends of `Encl.pi 128`, now at `piWork 128 = 168` bits) and
  `Texts/DLMF/Chapter4/Section45Numerics.lean` (`e45HalfPi_data`, `e45HalfLn10_data`); all dependent
  decimal claims go through.  `lnBaseFloatBracket_spec` (`Equiv/LogBaseFloatBracket.lean`) hit
  the 200k-heartbeat limit after the change and got `set_option maxHeartbeats 400000`.
  **Lesson:** with a priori error bounds, check the *actual* bracket width against the Ziv
  guard (`64` bits) and against every kernel-checked decimal claim — a slack of `c lg w` bits is
  cheap to absorb by raising the internal working precision, and expensive if it triggers a
  second Ziv pass (`3×` the cost).  **Timings (2026-11-08, quiet machine, ms per call, median
  of 3 over `ln 10, ln 3, ln ½, ln 1.5`; "AGM" = the point-AGM binary of the same morning,
  "Oct 19" = the 2026-10-19 binary run the same day):**

  | bits | `ln` Oct 19 | `ln` AGM | `ln` now | `piBracket` AGM | `piBracket` now | `pi` now |
  |---:|---:|---:|---:|---:|---:|---:|
  | 53 | 0.418 | 0.305 | 0.247 | 0.140 | 0.082 | 0.085 |
  | 200 | 0.595 | 0.438 | 0.345 | 0.206 | 0.116 | 0.118 |
  | 1000 | 1.59 | 1.14 | 0.895 | 0.528 | 0.280 | 0.284 |
  | 5000 | 10.8 | 7.8 | 5.88 | 3.59 | 1.79 | 1.80 |
  | 20000 | 97.2 | 69.3 | 52.9 | 33.1 | 16.6 | 16.2 |

  `ln = lnBracket` at every precision again (one Ziv pass); `ln` is `1.69–1.84×` faster than on
  Oct 19, `π` `1.7–2.0×`.  Budget at 20000 bits: AGM `25.7` + `π` `16.6` + `ln 2` `9.7` ms —
  the AGM is now the largest piece again, so the series path / Sasaki–Kanada / a tighter AGM
  step count are next on the arithmetic side, and caching the constants on the API side.

* **Precomputed constants for `ln` (`LnConsts`, 2026-11-08).**  The brackets of `π` and `ln 2`
  are about half the cost of one `ln` (`16.6 + 9.7` of `52.9` ms at 20000 bits, `0.11` of
  `0.25` at 53), and they depend only on the working precision.  `lnBracket` was refactored into
  `lnBracketCore pb lb x e w` with the two brackets as parameters (`lnBracket x e w =
  lnBracketCore (piBracket w) (ln2Bracket w) x e w`, by `rfl`); the structure `LnConsts`
  (`W`, `pi`, `ln2`, and the proof fields `pi_eq : pi = piBracket W`, `ln2_eq : ln2 =
  ln2Bracket W`, erased at runtime) is built once by `LnConsts.make W` /
  `LnConsts.forPrecision p = make (p + zivGuardBits)`; `lnBracketWith c x e w` uses `c` when
  `w ≤ c.W` and falls back to `lnBracket` otherwise (the later Ziv levels — a finer bracket than
  `w` is harmless: the directed divisions and products round it to `w`).  `lnPrecRoundWith c`,
  `lnWith c` run the same certified Ziv loop on `lnApproxWith c`.  Proofs: the fitness
  predicates `PiBracketFor w pb` / `Ln2BracketFor w lb` capture exactly what `lnBracketCore_spec`
  needs (the former `lnBracket_spec`, now with `hpb`/`hlb` hypotheses in place of
  `piBracket_spec hw` and `ln2Bracket_spec w`, and `ln_L_spec` likewise generalized); they hold
  for `piBracket w`/`ln2Bracket w` and are inherited from any finer `W ≥ w` (`PiBracketFor.of_le`
  needs `piEps_antitone`: `(w + 1)³ ≤ 2 w³` from `w = 4`; `Ln2BracketFor.of_le` is just
  `(1/2)^W ≤ (1/2)^w`).  `lnBracket_spec` and `lnBracketWith_spec` are one-line instances,
  `lnApproxWith_spec`, `lnApproxWith_isSome_exists`, `lnPrecRoundWith_eq_liftVal` copies of
  their originals, and `lnPrecRoundWith_eq_lnPrecRound` / `lnWith_eq_ln` follow from both being
  `liftVal Spec.log` (the `p = 0` case by cases).  The `log` family (`logBase*`, `log2`, `log10`,
  `lnRat`, `lnP1`) still computes its own constants; the same device applies there when wanted.
  Tests in `Tests/Ln.lean` (agreement with `ln`, too-coarse constants ignored, finer constants
  accepted); benchmark column `lnWith` in `az_float_ln`.  **Timings (2026-11-08, quiet
  machine, ms per call, median of 3 over `ln 10, ln 3, ln ½, ln 1.5`; `c = LnConsts.forPrecision
  P` built once outside the timing):**

  | bits | `ln` | `lnWith c` | ratio | AGM alone |
  |---:|---:|---:|---:|---:|
  | 53 | 0.247 | 0.119 | 2.08 | 0.108 |
  | 200 | 0.345 | 0.188 | 1.84 | 0.164 |
  | 1000 | 0.910 | 0.457 | 1.99 | 0.422 |
  | 5000 | 5.97 | 3.03 | 1.97 | 2.89 |
  | 20000 | 53.9 | 27.0 | 2.00 | 25.9 |

  `lnWith` is within `5 %` of the bare AGM at every precision: with the constants in hand, `ln`
  *is* the AGM.  Against the 2026-10-19 binary, `ln 10` at 20000 bits went `97.2 → 27.0` ms
  (`3.6×`) and at 53 bits `0.418 → 0.119` (`3.5×`) over the three steps of this arc.

* **The series path for low precision (2026-11-08, TIMED and TUNED).**  Below
  `lnSeriesThreshold` (`2048` bits of working precision, i.e. `p ≤ 1984`) the bracket
  of `ln x` is computed by DLMF's own recipe (4.45.1–4.45.2 and 4.6.4) instead of the AGM
  (`lnSeriesBracket` in `LnBracket.lean`; the AGM body is now `lnAgmBracket`, and
  `lnBracketCore`/`lnBracket` dispatch — `lnBracket_eq_core`; `LnConsts.make` computes the
  bracket of `π` only above the threshold, `pi_eq` is conditional):
  `x = m₀ 2^ℓ` with `m₀ ∈ [1, 2)`, `ℓ = e − 1` (an exact shift); `k = lnSeriesK w = ⌊lg w⌋ − 1`
  rounded-down square roots (`lnSeriesBracketK k` has `k` as a parameter, proven for any
  `2^k ≤ w`; `lnSeriesBracket` fixes it), each clamped at `1` (`lnSqrtIter`; the clamp is a no-op on the
  value, `√y ≥ 1`, and saves a lemma); `t = ⌊⌊y − 1⌋/⌈y + 1⌉⌋_w`; `J = lnSeriesTerms k w =
  ⌊(w+1)/(2(k+1))⌋ + 1` terms of `Σ t^(2j+1)/(2j+1)` with one rounded-down product, one
  rounded-down division by the small integer `2j + 1` and one rounded-down addition per term
  (`lnSeriesLoop`, structural recursion on `J`); `A = 2^(k+1) s` (exact shift),
  `E = (20J + 18) 2^(k−w)` (exact float); `± ℓ ln 2` from the bracket of `ln 2` exactly as in the
  AGM path.  **Error analysis** (`Equiv/LnBracket.lean`, all a priori, nothing adaptive):
  `lnSqrtIter_spec` — with `L = ln m₀`, after `i` roots `1 ≤ y`, `L/2^i − 6u ≤ ln y ≤ L/2^i`
  (one rounded-down root halves the error and adds `−ln(1 − 2u) ≤ 3u`, so the slack stays
  below `6u`); the computed `t` satisfies `t(1 − 8u) ≤ t_c ≤ t`; `log_atanh_series_bounds`
  (DLMF 4.6.4 from `Real.hasSum_log_sub_log_of_abs_lt_one`): `2 S_J ≤ ln((1+t)/(1−t)) ≤ 2 S_J +
  (8/3) t^(2J+1)` for `t ≤ 1/2`; `t ≤ ln y / 2 ≤ 2^(−k−1)` (first term of the series), so with
  `(k+1)(2J+1) ≥ w+1` (`lnSeriesTerms_spec`) the tail is `≤ (4/3) u`; `lnSeriesLoop_spec` —
  relative invariants `t^(2j+1)(1 − (8 + 20j)u) ≤ p_j ≤ t^(2j+1)` and
  `S_j(1 − (10 + 20j)u) ≤ s_j ≤ S_j` (every rounded-down operation multiplies by `≥ 1 − 2u`,
  `t²` carries `1 − 18u`, and `(1−a)(1−b) ≥ 1 − a − b`); altogether `A ≤ L ≤ A + 2^k((10 + 20J)u
  + (4/3)u + 6u) ≤ A + E`; `lnSeries_final_bounds` turns the `O(W²)u` slacks (`2^k ≤ w`, `J ≤ w`,
  `W = w + |e| + 8`) into `lnEps e w = 2^40 W^5 u`, so `lnSeriesBracket_spec` has the same
  conclusion as `lnAgmBracket_spec` and everything downstream (`lnBracket_spec`,
  `lnBracketWith_spec`, the Ziv certificates, `lnRat`, `lnP1`, the `log` family) is untouched.
  Cost model: `k` square roots (each a Newton `rsqrt`, `≈ 2–3` products) plus `J ≈ w/(2(k+1))`
  terms at `≈ 1.3` products, against `(2⌈lg(w/2 + 4)⌉ + 3)` AGM steps at `≈ 4` products
  (`sqrt + mul + 2 add`): at `w = 117` roughly `3 + 15·1.3 ≈ 23` versus `≈ 90`, at `w = 1064`
  roughly `130` versus `92` — the crossover was expected near `w ≈ 500–700`; `lnSeriesK`,
  `lnSeriesTerms` and `lnSeriesThreshold` are the knobs (`az_float_ln` has the columns `serBr`
  and `agmBr`, both paths with precomputed constants; `az_float_ln_series` sweeps `k`).
  **Tuning (2026-11-08, quiet machine, ms per call, 4 inputs, both paths with the constants
  precomputed; `k₀ = ⌊lg w⌋ − 3` was the first guess):**

  | `p` | `w` | `k₀` | `k₀−1` | `k₀` | `k₀+1` | `k₀+2` | `k₀+3` | AGM path |
  |---:|---:|---:|---:|---:|---:|---:|---:|---:|
  | 53 | 117 | 3 | 0.055 | 0.053 | 0.053 | 0.055 | 0.060 | 0.117 |
  | 200 | 264 | 5 | 0.093 | 0.092 | 0.091 | 0.092 | 0.094 | 0.175 |
  | 400 | 464 | 5 | 0.169 | 0.155 | 0.151 | 0.148 | 0.148 | 0.230 |
  | 1000 | 1064 | 7 | 0.417 | 0.394 | 0.372 | 0.363 | 0.354 | 0.448 |
  | 1500 | 1564 | 7 | 0.788 | 0.728 | 0.674 | 0.648 | 0.623 | 0.624 |
  | 2000 | 2064 | 8 | 1.204 | 1.103 | 1.046 | 0.987 | 0.967 | 0.887 |
  | 3000 | 3064 | 8 | 2.671 | 2.442 | 2.274 | 2.138 | 2.030 | 1.409 |

  The square roots are cheaper than the cost model assumed (the Newton `rsqrt` at these sizes
  is close to one product): more of them pay until `k = ⌊lg w⌋ − 1` (`k₀ + 2`), which is within
  `4 %` of the best column everywhere and the best from `w ≈ 1000` on; `lnSeriesK` was set to
  it.  With that `k` the series path meets the AGM path at `w ≈ 1550` when the constants are
  precomputed (`lnWith`) and at `w ≈ 2500` when they are not (`ln` also pays `π`, which the
  series path never needs); `lnSeriesThreshold = 2048` splits the difference (at `p = 2000`
  the uncached `ln` loses `≈ 35 %` to the AGM dispatch, at `p = 1500` the cached `lnWith`
  loses `≈ 4 %` to the series dispatch).  **Timings after tuning (`az_float_ln`):**

  | bits | `ln` Oct 19 | `ln` before series | `ln` now | `lnWith` now | series/AGM bracket |
  |---:|---:|---:|---:|---:|---:|
  | 53 | 0.418 | 0.247 | 0.084 | 0.055 | 0.053 / 0.112 |
  | 200 | 0.595 | 0.345 | 0.138 | 0.092 | 0.091 / 0.173 |
  | 1000 | 1.59 | 0.910 | 0.538 | 0.361 | 0.356 / 0.447 |
  | 1500 | — | — | 0.893 | 0.646 | 0.643 / 0.617 |
  | 2000 | — | — | 1.81 | 0.894 | 0.994 / 0.883 |
  | 5000 | 10.8 | 5.97 | 5.88 | 3.00 | (6.28) / 2.99 |
  | 20000 | 97.2 | 53.9 | 52.7 | 26.5 | (160) / 26.4 |

  `ln` at 53 bits is `5.0×` faster than on Oct 19 (`4.3×` at 200, `3.0×` at 1000), `lnWith`
  `7.6×`.  The `e45HalfLn10_data` kernel datum was recomputed once more (the first
  `k` changed its endpoints).  Not done: adaptive
  stopping of the series (a priori `J` is pessimistic for `x` near `1`), the symmetric range
  `m₀ ∈ [1/√2, √2)` (halves `t` for free), and the `ln 2`-free variant for small `|e|`.  Also
  moved `maxOf`/`minOf` (+ `toVal_maxOf`/`toVal_minOf`) from `LogBaseFloatBracket` to
  `Compare`/`Equiv/Compare` for the clamp.  The only kernel-checked datum on `lnBracket` below
  the threshold, `e45HalfLn10_data` (`Texts/DLMF/Chapter4/Section45Numerics.lean`), was recomputed.

* **`π` by Machin's formula and binary splitting (2026-11-08).**  `piBracket w` is now
  `piMachinBracket w`: `π = 16 arctan(1/5) − 4 arctan(1/239)` (Mathlib's
  `Real.four_mul_arctan_inv_5_sub_arctan_inv_239`), each `arctan(1/q)` summed exactly by the
  binary-splitting engine of `ln 2` — the alternating series is taken in **pairs** of terms,
  `atanPair q j = 1/((4j+1) q^(4j+1)) − 1/((4j+3) q^(4j+3)) = ((4j+3) q² − (4j+1)) /
  ((4j+1)(4j+3) q^(4j+3)) > 0`, so the positive-term engine applies with the leaf
  `((4j+3) q² − (4j+1), (4j+1)(4j+3), q⁴)` (`AzNat.atanLeaf`, `atanNumDen`); the engine was made
  generic in the leaf (`seqOf`, `splitFuelOf`, `splitOf`; `SplitSeries`/`SpecOf` in the proofs,
  the `atanh` definitions are now instances).  Theory in `Chapter4/PiBinarySplitting.lean`: the
  alternating-series bounds `∑_{j<N} atanPair ≤ arctan(1/q) ≤ ∑_{j<N} atanPair + atanTerm q (2N)`
  (`Antitone.alternating_series_le_tendsto` and `tendsto_le_alternating_series` on
  `Real.hasSum_arctan`), `atanTerm q (2N) ≤ 2^(−w−5)` for `(4N+1) b ≥ w + 5`, `2^b ≤ q`
  (`N₅ = ⌊(w+5)/8⌋ + 1`, `N₂₃₉ = ⌊(w+5)/28⌋ + 1`; the `239` series in fact reaches `2^(−w−13)`,
  which gives the strict lower end).  Float bracket exactly as `ln2Bracket`: two
  `seriesBracket`s at `w + 8` bits (`seriesBracket_spec` generalized to any exact fraction,
  `seriesBracket_spec_of`), the tails `2^(−w−5)` added on the appropriate side, `16·` and `4·`
  as exact shifts, one directed subtraction per end; `piMachinBracket_spec` gives
  `0 ≤ lo < π ≤ hi` with width `≤ 8 · 2^(−w)` (in fact `≈ 1 · 2^(−w)`), so `piBracket_spec`
  (`piEps`) and everything downstream are unchanged.  Brent–Salamin stays as `piAgmBracket`
  (benchmark column `piAgm`).  **Timings (2026-11-08, ms per call):**

  | bits | Brent–Salamin (`piAgm`) | Machin (`piBracket` now) | ratio |
  |---:|---:|---:|---:|
  | 53 | 0.082 | 0.018 | 4.6 |
  | 200 | 0.115 | 0.032 | 3.6 |
  | 1000 | 0.281 | 0.128 | 2.2 |
  | 5000 | 1.83 | 1.21 | 1.5 |
  | 20000 | 16.3 | 12.6 | 1.3 |

  Only `pi128_data` (`Texts/DLMF/Chapter3/Section12.lean`) and the Hermite table bounds
  `hermPiL`/`hermPiU` changed among the kernel-checked data (the 64-bit enclosures of
  `Section11Numerics`/`Section45Numerics` came out identical).  Not done: Størmer's four-term
  formula (fewer terms, more series — binary splitting favours few series), and sharing the
  `arctan(1/q)` engine with the trigonometric functions.

* **`LnConsts` for the rest of the natural-log family (2026-11-08).**  `lnRat`, `lnP1`, `log2`,
  `log2Rat`, `log2P1` now have `…PrecRoundWith c`/`…With c` variants sharing one `LnConsts`
  (`LnConsts.forPrecision p`).  Plumbing: `LnConsts.ln2At c w` (the bracket of `ln 2` from `c`
  when `w ≤ c.W`), `lnFloorBracketBy L` (the floor bracket over any `ln` bracket function; the
  old `lnFloorBracket` is the instance at `lnBracket`, `lnFloorBracketWith c` at
  `lnBracketWith c`), `log2QuotientsWith` (the `ln 2` bracket as a parameter).  Proofs: the
  predicate `LnBracketFn L` (the conclusion of `lnBracket_spec`) makes `lnFloorBracketBy_spec`
  generic; `log2QuotientsWith_spec` takes `Ln2BracketFor`; the five Ziv drivers were refactored
  into `…PrecRoundCore A hA` (the loop over any bracket function `A` with its Ziv certificate
  `hA`), with ONE correctness proof each (`…PrecRoundCore_eq[_liftVal]`, hypothesis: the
  conclusion of `…Approx_spec` for `A`) and the plain and `With` drivers as instances — so the
  `With` equalities (`…PrecRoundWith_eq_…PrecRound`, `…With_eq_…`) are one-liners and future
  variants cost nothing.  Caveat: `lnP1`/`log2P1` start Ziv at `p + 64 + leadingZeroBits e`, so
  for small `|x|` the constants only help if built with a correspondingly larger `W`.  Not done:
  the `logBase` family (natural, float and rational bases), which would want a `LogBaseConsts`
  holding the bracket of `ln b` as well; untimed (the gains follow `lnWith`'s: the constants are
  about half of each call).

* **Adaptive stopping and skipped square roots in the series path (2026-11-08).**  Two
  refinements for arguments close to `1` (the `lnP1`/`log1p` regime), both with the same `E`:
  (1) `lnSeriesLoop` keeps its a priori fuel `J` but **stops** as soon as the computed power
  `p_j` drops below `τ = 2^(−w−3)`: under the proven relative invariant
  `t^(2j+1)(1 − (8 + 20j)u) ≤ p_j` the exact power is `≤ 2 p_j < 2τ`, so the tail is
  `≤ (16/3) τ = (2/3) u`, inside the `2u` the slack `E` already reserves for it; the loop lemma
  now returns the stopping index `jf ≤ J` with `jf = J ∨ p_jf < τ` and the invariants at `jf`,
  and the main proof takes the series bounds at `jf` (`lnSeriesLoop_spec`).  (2) The exponent of
  `m₀ − 1` (an exact float) tells how many leading zero bits `t` already has:
  `c₀ = lnSeriesLead (m₀ − 1)` (`lnSeriesLead_spec`: `m₀ − 1 ≤ 2^(−c₀−1)` unless `c₀ = 0`, one
  bit kept for the rounding of `m₀ − 1`), each square root being worth one bit, only
  `kr = k − min k c₀` roots are taken and the term count is `J = lnSeriesTerms (kr + c₀) w`
  (`t ≤ 2^(−kr−c₀−1)` from `ln m₀ ≤ m₀ − 1 ≤ 2^(−c₀)`); the amplification `2^kr` in `E` and `A`
  is the actual one.  **Timings (2026-11-08, ms per call, `ln (1 + 10^(−d))`):**

  | bits | `d = 1` | `d = 3` | `d = 6` | `d = 12` | before (any `d`) |
  |---:|---:|---:|---:|---:|---:|
  | 53 | 0.091 | 0.064 | 0.057 | 0.056 | 0.087 |
  | 200 | 0.156 | 0.108 | 0.093 | 0.083 | ≈ 0.14 |
  | 1000 | 0.638 | 0.502 | 0.362 | 0.286 | ≈ 0.62 |

  (`az_float_lnp1`.)  The remaining floor for tiny `x` at 53 bits is `ln 2` (`0.03` ms; the
  Ziv loop starts at `p + 64 + leadingZeroBits e` bits for `lnP1`, so `w` grows with `−lg x`)
  plus the fixed overhead; `ln` of ordinary arguments is unchanged (the first `lnSeriesLoop` term
  is never below `τ` there).  The `e45HalfLn10_data` endpoints did not move.

* **`LogBaseConsts` for the `log_b` family (2026-11-08).**  `logBase`, `logBaseRat`,
  `logBaseP1` (natural base `b : UInt64`) and `logBasePow2`, `logBasePow2Rat`, `logBasePow2P1`
  (base `2^k`) have `…PrecRoundWith`/`…With` variants.  `LogBaseConsts` holds the base, an
  `LnConsts` (the brackets of `π` and `ln 2`, which also serve the power-of-two path) and the
  bracket of `ln b` at the same precision (`lnB_eq : lnB = lnBaseBracket base ln.W`, erased);
  `LogBaseConsts.make b W`, `LogBaseConsts.forPrecision b p`; `lnBAt` falls back to a fresh
  bracket at the later Ziv levels.  The power-of-two family takes a bare `LnConsts`.  Proofs: the
  fitness predicate `LnBaseBracketFor b w cd` (the conclusion of `lnBaseBracket_spec`) is
  inherited from finer precisions through **`lnEps_antitone`** (`(X+1)^5 ≤ 2 X^5` for
  `X = w + |e| + 8 ≥ 8`, the `lnEps` analogue of `piEps_antitone`); the six drivers were
  refactored into `…PrecRoundCore` like the natural-log family — the natural-base cores also take
  the power-of-two driver `P2` they delegate to for `b = 2^k`, with its correctness as a
  hypothesis `hP2` — and each has one correctness proof, the plain and `With` drivers being
  instances (`…With_eq_…` one-liners; the `With` drivers take the base from `cb`, so the
  equalities read `logBasePrecRoundWith cb x p mode = logBasePrecRound x cb.base p mode`).  The
  float-base and rational-base variants (`logBaseFloat*`, `logBaseRat{Base,Float,Rat}*`) were
  left alone — they would want a bracket of `ln b` for a float or rational base, i.e. a third
  constants structure, for a rarer use.  Untimed: the gain is the `ln2 + π` (power-of-two path)
  or `ln b` (one more `ln` run, so about half of each call) share of every call.

* **Sasaki–Kanada (§4.8.4) — analysed and skipped (2026-11-08).**  The second AGM algorithm
  `ln x = (π/4)/AGM(θ₂²(q⁴), θ₃²(q⁴))`, `q = 1/x`, `x ≥ 2^(w/36)` (theory complete in
  `SecondAGMLog.lean`) would start the AGM from the ratio `≈ 4q² ≈ 2^(−w/18)` instead of
  `4/y ≈ 2^(−w/2)`.  Counting with the proven step bounds at `w = 20064`: approach phase
  `2⌈lg 2h⌉ + 1` drops from `29` (`h ≈ w/4`) to `23` (`h' ≈ w/36`), but the quadratic phase from a
  gap of `2^(−2h') ≈ 2^(−1117)` needs `5` squarings to pass `2^(−w)` instead of `2`, so `28` AGM
  steps instead of `31`; the start-up costs `q = 1/y` (a division) and `q², q⁴, q⁸, q⁹, q¹⁶, q²⁵,
  θ₂², θ₃²` (about eight products) against the `k = 4/y` division of the first algorithm.  With an
  AGM step at `≈ 0.83` ms and a product at `≈ 0.15–0.2` ms (20000 bits), the net gain is
  `≈ 0.5–1` ms of `25.7` ms — about `3 %` of the AGM path, which only runs above
  `lnSeriesThreshold = 2048`.  MCA's own assessment ("at best `O(1)` iterations saved") agrees.
  The implementation would need directed-rounding evaluation of the two θ series with two-sided
  bounds, the inexact-start argument (`AGM(θ²_hi) ≤ (1 + ε) AGM(θ²_lo)` by homogeneity) and a new
  quadratic-phase iteration lemma (`+5` steps from the `(θ₂², θ₃²)` start) — about the size of the
  Machin-`π` job for a `3 %` return, so it was not done.  Should the AGM path ever matter again, the
  per-step cost (`sqrt` ≈ `0.54` ms of the `0.83` ms step at 20000 bits) is the place to look, not
  the step count.

## `ln` of a rational for `AzBigExpFloat` (DONE 2026-10-19, fuel-free)

Files: `AzBigExpFloat/LnRat.lean`, `AzBigExpFloat/Equiv/LnRat.lean`, `AzBigExpFloat/Tests/LnRat.lean`; the bracket
`lnRatApprox` and its proofs live in `AzBigExpFloat/LnBracket.lean` / `Equiv/LnBracket.lean`.

* **Design.** One AGM run, not two: `ln q` for `q = n/d > 0` is bracketed by `ln` of the single
  float `x = ⌊q⌋_w` (`ofAzRatRound q w .Floor`, one division) through `lnBracket x e w`, the
  upper end widened by the exact float `2^(2−w)`: `0 ≤ ln q − ln x = ln (q/x) ≤ q/x − 1 ≤
  2·2^(−w)/(1 − 2·2^(−w)) ≤ 4·2^(−w)`.  (`ln n − ln d` or `ln ⌊q⌋ / ln ⌈q⌉` would double the
  AGM work.)  The float is matched as `x@(finite true e _ _ _)` so that the exponent `e` is the one
  `lnBracket_spec` wants (`eq_finite_true_of_toVal_pos`: a float of positive value has this form).
* **Width.** `lnEps e w` depends on the exponent `e` of `⌊q⌋_w`, which depends on `w`; the Ziv
  certificate needs a width `ε w` depending on `q` only.  From `2^(e−1) ≤ x ≤ q` and
  `q/2 ≤ x < 2^e`: `(e − 1) ln 2 ≤ ln q < (e + 1) ln 2`, so `|e| ≤ |ln q|/ln 2 + 1 ≤ 2|ln q| + 1 ≤
  E := ⌊2|ln q|⌋₊ + 2`, and `lnEps` is monotone in `|e|` (`lnEps_mono`).  The widened end adds
  `4u + 2|hv + 4u| u` with `|hv| ≤ |ln q| + lnEps E w + 4u`; `lnRatEps E |ln q| w` collects
  this and tends to `0` (`tendsto_lnRatEps`, products of limits).  Strictness from
  `irrational_log_rat` on `q` itself.
* **Driver.** `lnRatPrecRound`: `num = 0 ↦ (−∞, .eq)`; `sign = false ↦ (NaN, .eq)`;
  `num = den ↦ (zero, .eq)` (the fraction is reduced, so this is `q = 1`;
  `toRat_eq_one_of_num_eq_den`/`toRat_ne_one_of_num_ne_den`); `p = 0 ↦ (NaN, .eq)`; otherwise
  `zivLoopCertified (lnRatApprox q) p mode (p + 64)` with the certificate from
  `toRat_pos_of_sign`.  Spec `lnRatPrecRound_eq … = roundVal p mode (Spec.log q)` (`Spec.log`
  from `Equiv/Ln`).  Cost: `lnBracket` at `w = p + 64` plus one `AzRat → AzBigExpFloat` division.
* **Tests.** Special values; agreement with `ln2` (53/200 bits) and with the float `ln` on
  representable inputs (`10`, `3/2`, `1/2`, also the `Floor` pair); `ln (1/3)`, `ln (22/7)`,
  `ln (3/2)`, `ln (123456789/1000)`, `ln 10^(−12)` at 53 bits; floor/ceiling tags; `ln (1/3)`,
  `ln (22/7)`, `ln (123456789/1000)` at 200 bits against independent 80-digit expansions.
* **Lean notes.** `(2 : AzInt).toInt = 2` is not `rfl` (the `OfNat` instance) — use
  `((2 : ℕ) : AzInt)` and `AzInt.toInt_natCast`; a cast fact about a `set` variable must be
  stated *before* the `set` (`exact_mod_cast` does not see through the local definition);
  `Rat.cast_zero` was not needed after `rw [toRat_eq_zero_iff]` (the coercion chain simplifies
  with `EReal.coe_zero` alone).

## `ln (1 + x)` for `AzBigExpFloat` (DONE 2026-10-19, fuel-free; MCA `log1p`)

Files: `AzBigExpFloat/LnP1.lean`, `AzBigExpFloat/Equiv/LnP1.lean`, `AzBigExpFloat/Tests/LnP1.lean`; the bracket
`lnP1Approx` and the generic `lnFloorApprox` live in `AzBigExpFloat/LnBracket.lean` / `Equiv/LnBracket.lean`.

* **Method vs MCA.** MCA §4.4.2 / Exercise 4.9 evaluate `log1p` by the reduction
  `log1p(x) = 2 log1p(x/(1 + √(1 + x)))` and a power series, `O(√n M(n))`; the AGM logarithm is
  `O(log n · M(n))`, so `ln (1 + x)` is `ln` of the float `y = ⌊1 + x⌋_w` with the upper end
  widened by `2^(2−w) ≥ ln ((1 + x)/y)` — the `lnRat` construction with `ofAzRatRound q w .Floor`
  replaced by `addPrecRound one x w .Floor`.  Refactor: `lnFloorApprox y w` is the common
  bracket and `lnFloorApprox_spec` the common proof (`y ≤ q ≤ y (1 + 2u)`, `ln q` irrational);
  `lnRatApprox_spec` and `lnP1Approx_spec` are two-line corollaries.
* **Why `log1p` at all.** For `|x| < 1` with exponent `e ≤ 0`, `1 + x` at precision `w` keeps
  only `w + e` bits of `x`, and `ln (1 + x) ≈ x` needs them all: the Ziv loop therefore starts at
  `w₀ = p + 64 + leadingZeroBits e` (`−e`, through `toUInt64`) instead of `p + 64`, so the first
  level determines the rounding (the plain `ln` of a float near `1` would double `w` several
  times to reach the same point).  The certificate is indifferent to `w₀`
  (`exists_isSome_of_irrational_threshold` takes any `w₀ > 0`), and `zivLoopCertified_eq_threshold`
  needs the enclosure only for `w ≥ w₀ ≥ 64`.
* **Driver.** `nan ↦ nan`, `+∞ ↦ +∞`, `−∞ ↦ nan`, `0 ↦ 0` exactly, positive `x` → the loop; negative
  `x = finite false e …`: if `e.sign ∧ e.abs ≠ 0` (exponent `≥ 1`, so `x ≤ −1`:
  `finiteVal_false_le_neg_one`) then `x = −1` (by `eqIEEE x (−one)`, `toVal_neg_one`) gives
  `(−∞, .eq)` and `x < −1` gives `(nan, .eq)`; otherwise `−1 < x < 0`
  (`finiteVal_false_gt_neg_one`, from `|x| < 2^e ≤ 1`) → the loop.  Spec
  `lnP1PrecRound_eq_liftVal : … = liftVal (fun a => Spec.log (a + 1)) x p mode` (`⊤ + 1 = ⊤`,
  `⊥ + 1 = ⊥` by `EReal.top_add_coe`/`EReal.bot_add`).
* **Tests.** Special values; agreement with `ln` on exactly representable `1 + x` (`x = 3, −1/2, 1,
  7`, also the `Floor` pair); `ln (1 ± 2^(−30))` at 53 and 200 bits, `ln (1 + 2^(−100))` at 53
  bits (rounds to `2^(−100)` from above) and 300 bits, against independent 110-digit expansions.
* **Lean notes.** `rw [add_comm]` on a goal containing `zivLoopCertified … (p + 64 + E) h` fails
  (the certificate `h` depends on the start precision — "motive is not type correct"): rewrite
  the specific real sum, `add_comm (finiteVal …) 1`.  A `match` arm `y@(finite true e _ _ _)` is
  reduced in proofs by `subst` of the constructor equation followed by `simp only [lnFloorApprox]`.

## `log₂` for `AzBigExpFloat` (DONE 2026-10-19, fuel-free)

Files: `AzBigExpFloat/Log2Bracket.lean`, `AzBigExpFloat/Log2.lean`, `AzBigExpFloat/Equiv/Log2Bracket.lean`,
`AzBigExpFloat/Equiv/Log2.lean`, `AzBigExpFloat/Tests/Log2.lean`.

* **Exact powers of two first.** The significand `m` of `x = finite true e q m hv` is a power
  of two (`AzNat.isPowerOfTwo`, `isPowerOfTwo_iff`) iff `x = 2^(e−1)` (`finiteVal_true_of_isPowerOfTwo`:
  `m = 2^k`, `m.size = k + 1` by `Nat.size_pow`), and then `log₂ x = e − 1` is returned as
  `setPrecRound (ofAzInt (e − 1)) p mode` — exact with `.eq` when `e − 1` fits `p` bits, correctly
  rounded otherwise (`log₂ 2^100` at 3 bits is `96, .lt`).
* **Irrationality for the rest.** `log₂ n` is irrational for odd `n ≠ 1`
  (`irrational_logb_two_of_odd`): `log₂ n = p/q` gives `2^(p/q) = n` (`Real.rpow_logb`), hence
  `n^q = 2^p` (`rpow_natCast`, `rpow_mul`, `rpow_intCast`; `(r : ℝ) · r.den = r.num` from
  `Rat.cast_def`); for `p ≥ 0` parity (`Nat.even_pow`; `p = 0` forces `n = 1`), for `p < 0`
  `2^p < 1 ≤ n^q`.  A float value is `(2^k n) 2^j` with `n` odd (`Nat.exists_eq_two_pow_mul_odd`),
  `n ≠ 1` unless the significand is a power of two, and `log₂ (n 2^j) = log₂ n + j`
  (`Real.logb_mul`, `logb_two_zpow`) is irrational by `Irrational.add_intCast`.
* **The bracket.** `ln x / ln 2` from `lnBracket` (`[a, b]`) and `ln2Bracket` (`[c, d]`,
  `c ≥ 1/5`): since the sign of `ln x` is unknown, the lower end is `⌊a/d⌋` for `a ≥ 0` and
  `⌊a/c⌋` for `a < 0` (`isNegative`, `toVal_sign_of_isNegative`), symmetrically above
  (`log2Lower_spec`, `log2Upper_spec`).  Width: `Q − q ≤ (b − a)/c + (|a| + |b|)(1/c − 1/d)` with
  `1/c − 1/d = (d − c)/(cd) ≤ 8u/((1/5)(0.69)) ≤ 60u`, plus the two roundings `2 (|·|/c) u ≤
  10 (|ln x| + ε) u`; `log2Eps e A w = 5 lnEps e w + 140 (A + lnEps e w) u`.  The exponent `e` of
  `x` is fixed, so no exponent bound is needed (unlike `lnRat`).  Cost: one `lnBracket` plus the
  `ln 2` bracket and two divisions.
* **Spec.** `Spec.log2` as `Spec.log` with `Real.logb 2`; `log2PrecRound_eq_liftVal`.
  `log₂ 0 = −∞`, negatives and `−∞` `NaN`, `+∞ ↦ +∞`.
* **Tests.** Special values; exact powers (`1, 2, 8, 1/4, 2^(−30), 2^100` at 53 bits, `2^100` at
  3 bits in three modes); `log₂ 10, 3, 1/3, 3/2, 10^6, 5` at 53 bits (the input `F "1/3" 53` is the
  double below `1/3`, so its logarithm ends in `…563`, not `…56`); floor/ceiling tags; `log₂ 10`
  and `log₂ 3` at 200 bits *against 80-digit rational references rounded to 200 bits* (sharper
  than a decimal string: the shortest round-trip string of a 200-bit float can differ from the
  correctly rounded expansion in its last digit, as `log₂ 10` showed — `…757` vs `…7563`).
* **Lean notes.** `le_or_lt` is gone (`le_or_gt`); the implicit `v` of
  `exists_isSome_of_irrational_threshold` must be fixed by a `have hirr` before `exact`, or the
  `rw [Real.log_div_log]` inside its argument sees a metavariable.

## `log₂` of a rational for `AzBigExpFloat` (DONE 2026-10-19, fuel-free)

Files: `AzRat/Pow2.lean` (+ `Equiv`, `Tests`), `AzBigExpFloat/Log2Rat.lean`, `AzBigExpFloat/Equiv/Log2Rat.lean`,
`AzBigExpFloat/Tests/Log2Rat.lean`; brackets and proofs in `AzBigExpFloat/Log2Bracket.lean` /
`Equiv/Log2Bracket.lean` (refactored: `log2Quotients` is the shared quotient step, `lnFloorBracket`
the shared float-level `ln` bracket of `⌊q⌋_w`).

* **Power-of-two test for `AzRat`** (new, `AzRat.isPowerOfTwo`): positive with numerator and
  denominator powers of two (`AzNat.isPowerOfTwo`); since the fraction is reduced one of them is
  `1`, so `q = 2^k` with `k = powerOfTwoExponent q = size num − size den`
  (`toRat_of_isPowerOfTwo`, from `Nat.size_pow`).  The exact branch returns
  `setPrecRound (ofAzInt k)`.
* **Irrationality.** `log₂ q` for a positive rational that is not a power of two: with
  `num = 2^a n`, `den = 2^b d` (`n, d` odd, coprime since `num, den` are), `log₂ q = log₂ (n/d) +
  (a − b)`, and `log₂ (n/d) = p/q'` would give `n^q' = 2^p d^q'`: for `p > 0` the right side is
  even and the left odd, for `p < 0` symmetrically (`n^q' 2^(−p) = d^q'`), and for `p = 0`
  `n^q' = d^q'` forces `n = d` (`Nat.pow_left_injective`), hence `n = d = 1` by coprimality
  (`Nat.coprime_self`) — but then `num, den` were powers of two (`irrational_logb_two_of_odd_div`,
  `irrational_logb_two_div`, `irrational_logb_two_toRat`).
* **Bracket.** `log2Quotients (lnFloorBracket ⌊q⌋_w w) w`: one AGM run and three divisions
  (`4/y` inside `lnBracket`, two for the quotient) plus the `ln 2` bracket.  Width
  `log2RatEps E |ln q| w = 5 lnRatEps E |ln q| w + 140 (|ln q| + lnRatEps …) 2^(−w)` with
  `E = ⌊2 |ln q|⌋ + 2` (`log2Quotients_spec` applied to `lnFloorBracket_spec`).
* **Spec.** `log2RatPrecRound_eq … = roundVal p mode (Spec.log2 q)`.
* **Tests.** `AzRat.isPowerOfTwo` on `1, 2, 8, 1/8, 2^100` (true) and `0, −8, −1/8, 3, 6, 3/4, 1/6`
  (false) with the exponents through `toInt64`; `log2Rat`: special values, exact powers
  (`1, 8, 1/8, 2^(−100)`, `2^100` at 3 bits), agreement with `log2` on representable inputs,
  `log₂ (1/3), (22/7), (3/2), (10^6/7)` at 53 bits (here `1/3` is exact, so `…56`), tags, and
  `log₂ 10`, `log₂ (1/3)` at 200 bits against 80-digit rational references.
* **Lean note.** `AzRat.toRat_eq_zero_iff` is stated over the *real* cast
  `((toRat q : ℚ) : ℝ) = 0`, not the rational — rewrite the real-valued hypothesis.

## `log₂ (1 + x)` for `AzBigExpFloat` (DONE 2026-10-19, fuel-free; C23 `log2P1`)

Files: `AzBigExpFloat/Log2P1.lean`, `AzBigExpFloat/Equiv/Log2P1.lean`, `AzBigExpFloat/Tests/Log2P1.lean`; the
bracket `log2P1Approx`, the exactness test `onePlusPow2Exponent?` and their proofs in
`AzBigExpFloat/Log2Bracket.lean` / `Equiv/Log2Bracket.lean`.

* **Exact case `1 + x = 2^k`** (`x = 2^k − 1`: `1, 3, 7, …, −1/2, −3/4, …`).  Computable test
  without forming the sum exactly: `sLo = ⌊1 + x⌋_w₀`, `sHi = ⌈1 + x⌉_w₀` at the starting precision;
  if `eqIEEE sLo sHi` the sum is exact (`lo ≤ 1 + x ≤ hi = lo`), and if the significand of `sLo` is
  a power of two the sum is `2^(e−1)` — return `e − 1` (`onePlusPow2Exponent?_some`).  Conversely a
  power of two `2^j` lies in `floatSet w` for every `w ≥ 1` (`mem_floatSet_mul_zpow` with `k = 1`),
  so both roundings return it (`val_round_of_mem`), `eqIEEE` holds and the significand is a power
  of two (`isPowerOfTwo_of_finiteVal_eq_zpow`); hence `none` means `1 + x ≠ 2^j` for all `j`
  (`onePlusPow2Exponent?_none`).
* **Irrationality for the loop.** `irrational_logb_two_of_rat`: a positive rational `v = r` with
  `v ≠ 2^j` for all `j` has irrational `log₂ v` — `r = N/D` reduced (`Rat.reduced`, `Rat.num_pos`,
  `Nat.cast_natAbs`), not both powers of two, then `irrational_logb_two_div`.  Applied to
  `1 + x = 1 + r_x` (`exists_rat_of_toVal`).
* **Bracket.** `log2Quotients (lnFloorBracket ⌊1 + x⌋_w w) w`: the `lnP1` bracket divided by the
  `ln 2` bracket; width `log2RatEps E |ln (1 + x)| w` (`log2P1Approx_spec` from
  `lnFloorBracket_spec` and `log2Quotients_spec`).  The Ziv loop starts at
  `p + 64 + leadingZeroBits e` as `lnP1` does, for the same reason (small `|x|`).
* **Driver and spec.** As `lnP1PrecRound` (sign/exponent tests `finiteVal_false_le_neg_one`,
  `finiteVal_false_gt_neg_one`, `eqIEEE x (−one)`), with `match h : onePlusPow2Exponent? x w₀ with`
  before the loop; the certificate uses `h` through `irrational_logb_two_one_add_of_none`.  The
  common finite case is `log2P1_finite_eq` (`split` on the `match`, `rename_i`), so the main
  theorem handles only the special values.  New `addFloor_abs` in `Equiv/DirectedRounding`.
* **Tests.** Special values; exact `x = 1, 3, 7, −1/2, −3/4, −7/8` and `2^100 − 1` at 110 bits;
  agreement with `log2` on `1 + x = 10, 3, 3/4`; `log₂ (3/2)`, `log₂ (1 + 2^(−30))` at 53 bits
  with tags; `log₂ 3`, `log₂ 10` at 200 bits via `x = 2, 9` against the rational references.
* **Lean notes.** `rcases h : e with … | ⟨a, b, c, d, e⟩` — constructor fields need the anonymous-
  constructor brackets, and `rcases h : e` already substitutes `e` in the context (no `rw [h]` later).

## Reciprocal (DONE 2026-10-19, thin wrapper)

`AzBigExpFloat/Recip.lean`, `Equiv/Recip.lean`, `Tests/Recip.lean`: `recipPrecRound y p mode =
divPrecRound one y p mode`, `recip y`; spec `recipPrecRound_eq_liftVal` (`liftVal (fun a =>
Spec.div 1 a)`) is the division spec with `toVal_one'`.  Assessment of a dedicated routine: the
integer division takes the Newton path for a `2n`-by-`n` quotient only from 32768 limbs, so a
reciprocal built on `approxReciprocal` (`A X < β^(2n) < A (X + 2)`) plus one exact remainder
product and a one-unit fix could be dispatched from a few thousand limbs and skip the Barrett
multiplication by the dividend — an estimated 1.3–2× there, nothing at small precision; not done
because divisions are a negligible share of the transcendental functions' cost (1.1 of 99 ms in
`ln` at 20000 bits).

## Correctly rounded `Float` functions through `AzBigExpFloat` (DONE 2026-10-19)

Malachite's `malachite-float` offers primitive-float versions of its `Float` functions
(`primitive_float_sum`, say) that compute in a `Float` at `MANTISSA_WIDTH + 1` bits in
round-to-nearest, keep the ternary, re-round into the subnormal range with the ternary
(`subnormalize_assign`), send results above the largest finite value to `∞`, and convert.  The
same recipe on `AzBigExpFloat`:

* `AzNat/ShiftRightNearestTernary.lean` (+ `Equiv/`, `Tests/`): `shiftRightNearestTernary n o sh`,
  nearest right shift with an exact tie resolved by the ternary `o` (`.lt`: the true value is
  above the stored one, round up; `.gt`: down; `.eq`: to even); `AzInt` version swaps the ternary
  for negatives.  Spec `NearestTernary (n / 2^sh) q o`.
* `Rounding/IntNearest.lean`: `round intSet .Nearest` is a nearest integer
  (`abs_toInt_round_nearest_sub_le`), ties to even (`toInt_round_nearest_half`), and
  `toInt_round_nearest_of_ternary`: if `X` is a nearest point to `w` among a grid containing the
  integers and the half-integers, and `R` is `NearestTernary X R (compare X w)`, then `R` is the
  nearest integer to `w`.  This is why one 53-bit rounding plus the ternary suffices below
  `2^-1022`: the 53-bit grid contains the subnormal grid (multiples of `2^-1074`) and its midpoints.
* `AzBigExpFloat/Float64Emulate.lean`: `toUnpackedTernary` (= `toUnpacked … .Nearest` with the subnormal
  shift replaced by `shiftRightNearestTernary`), `emulateFinish : AzBigExpFloat × Ordering → Float`,
  wrappers `emulate`/`emulate₂`/`emulateRat`/`emulateList`.  Emulated functions live next to the
  operations they wrap: `sumFloat64 : List Float → Float` in `AzBigExpFloat/Sum.lean`, its spec
  `toVal_sumFloat64` in `Equiv/Sum.lean`, its tests in `Tests/Sum.lean`.
  Likewise `productFloat64` / `toVal_productFloat64` in `Product.lean` / `Equiv/Product.lean` /
  `Tests/Product.lean` (2026-10-19); tests include intermediate over/underflow that the exact
  product ignores (`[1e200, 1e200, 1e-300] = 1e100`) and the `maxF · (1 + 2^-53) → ∞` threshold.
* `Equiv/Float64Emulate.lean`: `roundBinary64 v : EReal` (IEEE nearest-even to binary64),
  `roundBinary64Val`, and `toVal_emulateFinish_roundVal (w : Option EReal) :
  (emulateFinish (roundVal 53 .Nearest w)).toModel.unpack.toVal = roundBinary64Val w`.  Since
  every proven operation equals a `roundVal`/`liftVal`, every emulated function is correctly
  rounded with no further work (`toVal_emulate` etc.).  Proof
  structure: `toUnpackedTernary_finite` packages the result as `finishUnpacked s r t .Nearest` with
  `NearestTernary (x / 2^t) r o`; the input has precision 53 (`ofEReal_spec`), so in the normal
  range `x / 2^t` is the signed core significand (exact, `eq_of_nearestTernary_intCast`), with
  `toVal_finishUnpacked_overflow` for `e ≥ 1025`; in the subnormal range `t = −1074` and
  `toInt_round_nearest_of_ternary` applies with `B = 2^52`, the closeness hypotheses coming from
  the 53-bit scale `σ = 2^(⌊log₂|v|⌋ − 52) ≤ 2^-1075` (every `n · 2^-1075` is an integer multiple
  of `σ`).

Limitations: an exact zero result is `+0.0` (`AzBigExpFloat` has a single zero, so `−0.0` sums are not
reproduced); only round-to-nearest is emulated (as in Malachite).  Tests
(`Tests/Float64Emulate.lean`) include the double-rounding witness
`a = (1 + 2^-52) 2^-1000`, `b = (1 − 2^-53) 2^-75`: `a·b = 2^-1075 (1 + 2^-53 − 2^-105)` rounds at 53
bits to exactly `2^-1075` (ternary `.lt`), which `toFloat64` alone sends to `0` and
`emulate₂ mulPrecRound` correctly to `2^-1074`; sums with cancellation (`[1e16, 1, 1]`,
`[1e100, 1, −1e100]`), overflow at the exact IEEE threshold (`maxF + 2^970 → ∞`, `+ 2^969 → maxF`),
`ln 2` to the correctly rounded double, and the special values.

## Fused multiply-add and multiply-subtract (DONE 2026-10-20)

`AzBigExpFloat/AddMul.lean`, `Equiv/AddMul.lean`, `Tests/AddMul.lean`.  `addMulPrecRound x y z p mode`
is `x + y·z` rounded once and `subMulPrecRound` is `x − y·z`: the product is formed exactly by
`exactMul y z = (mulPrecRound y z (q_y + q_z) .Floor).1` and then one `addPrecRound`/`subPrecRound`
rounds.  `toVal_exactMul` proves the product exact on every input: for finite operands
`finiteVal_eq_int_mul_prec` writes each as `k_i · 2^(e_i − q_i)` with `|k_i| < 2^(q_i)`, so the
product is `k₁k₂ · 2^(…)` with `|k₁k₂| < 2^(q₁+q₂)` and `mem_floatSet_mul_zpow` puts it in
`floatSet (q₁+q₂)`, where rounding is the identity (`toVal_fst_roundVal`: `roundVal` returns a
float of the given value when it is `NaN`, an infinity, or a real in `floatSet p`); the special
values are `Spec.mul`'s.  Specs: `liftVal₃`, `Spec.addMul a b c = (Spec.mul b c).bind (Spec.add a)`,
`addMulPrecRound_eq_liftVal₃`, `subMulPrecRound_eq_liftVal₃` (both one-line consequences of
`toVal_exactMul` and the add/sub specs via `Option.bind_assoc`).  Default-precision `addMul`/`subMul`
use the largest operand precision.  `Float` versions `addMulFloat64`/`subMulFloat64` (IEEE `fma`)
through the new `emulate₃`/`toVal_emulate₃`.  Tests: the classic fused witness
`x = −(1 + 2^-51)`, `y = z = 1 + 2^-52` gives `2^-104` exactly (separate operations give `0`), the
rounding tags at 3 bits, `0·∞` and `∞ − ∞` to `NaN`, and `+0.0` for an exact zero `Float` result.

## Fused multiply-add and multiply-subtract with a rational factor (DONE 2026-10-20)

`AzBigExpFloat/AddMulRat.lean`, `Equiv/AddMulRat.lean`, `Tests/AddMulRat.lean`.  For floats `x`, `y`
and a rational `z`, `addMulRatPrecRound x y z p mode = x + y·z` rounded once, `subMulRatPrecRound`
likewise for `x − y·z`.  Both are instances of `fusedMulRat opF opR`: a finite `y` is converted
exactly to a rational (`toAzRat?`), the product `y·z` is exact in `AzRat`, and the float–rational
operation `opR` (`addRatPrecRound`/`subRatPrecRound`, Ziv loops already proven) performs the single
rounding; an infinite `y` becomes `infinity (s == z.sign)` (`NaN` when `z = 0`) and the float–float
operation `opF` (`addPrecRound`/`subPrecRound`) handles it.  `fusedMulRat_eq` proves the shape
correctly rounded from the two operation specs (`toVal_of_toAzRat?`, `sign_eq_decide_pos`,
`Spec.mul_inf_coe`), giving `addMulRatPrecRound_eq_liftVal₂`/`subMulRatPrecRound_eq_liftVal₂` with
`Spec.addMul a b ↑z`/`Spec.subMul`.  `Float` versions `addMulRatFloat64`/`subMulRatFloat64` through
the new wrapper `emulate₂Rat` (two `Float`s and an `AzRat`) with `toVal_emulate₂Rat`.  Tests: agreement with `addRatPrecRound` for `y = 1`, exact results, the
one-rounding witness `−1 + (1 + 2^-52)(1 + 2^-52) = 2^-51 + 2^-104` (tag `.lt`, where a rounded
product would be exact), rounding tags at 3 bits, special values.

## Sums and differences of two products (DONE 2026-10-20)

`AzBigExpFloat/MulAddMul.lean`, `Equiv/MulAddMul.lean`, `Tests/MulAddMul.lean`.
`mulAddMulPrecRound x y z w p mode = x·y + z·w` rounded once and `mulSubMulPrecRound` for
`x·y − z·w`: both products exact (`exactMul`), then one `addPrecRound`/`subPrecRound`.  Specs
`liftVal₄`, `Spec.mulAddMul`/`Spec.mulSubMul`, `mulAddMulPrecRound_eq_liftVal₄`/
`mulSubMulPrecRound_eq_liftVal₄`; the only work beyond `toVal_exactMul` is `bind_products`, which
commutes the bind of the first (closed) product past the binds of `z` and `w` by cases.  `Float`
versions `mulAddMulFloat64`/`mulSubMulFloat64` through the new `emulate₄`/`toVal_emulate₄`.
Tests: the witness `x = y = 1 + 2^-52`, `z = 1 + 2^-51`, `w = 1` with `x·y − z·w = 2^-104` exactly
(separate roundings give `0`), rounding tags at 3 bits, `0·∞`/`∞ − ∞` to `NaN`, intermediate
overflow `(10^200)^2 − (10^200)^2 = 0`, and `+0.0` for an exact zero `Float` result.

## A product plus or minus a product with a rational factor (DONE 2026-10-20)

`AzBigExpFloat/MulAddMulRat.lean`, `Equiv/MulAddMulRat.lean`, `Tests/MulAddMulRat.lean`.  For floats
`x`, `y`, `z` and a rational `w`, `mulAddMulRatPrecRound x y z w p mode = x·y + z·w` rounded once
and `mulSubMulRatPrecRound` for `x·y − z·w`: `exactMul x y` then `addMulRatPrecRound`/
`subMulRatPrecRound` (which forms `z·w` exactly in `AzRat` and rounds once).  Specs
`mulAddMulRatPrecRound_eq_liftVal₃`/`mulSubMulRatPrecRound_eq_liftVal₃` with `Spec.mulAddMul a b c ↑w`,
from `toVal_exactMul`, the `AddMulRat` specs and `bind_product_left` (the closed product bind
commutes past the bind of `z`).  `Float` versions `mulAddMulRatFloat64`/`mulSubMulRatFloat64`
through the new `emulate₃Rat`/`toVal_emulate₃Rat`.  Tests: the witness `x = y = 1 + 2^-52`,
`z = −1`, `w = 1 + 2^-51` with `x·y + z·w = 2^-104` exactly, agreement with `addRatPrecRound` when
`z = 1`, rounding tags at 3 bits, special values, `+0.0` for an exact zero `Float` result.

## Rounding to an integer (DONE 2026-10-20)

`Rounding/IntPrecision.lean`, `AzBigExpFloat/RoundToInteger.lean`, `Equiv/RoundToInteger.lean`,
`Tests/RoundToInteger.lean`.  `roundToIntegerPrecRound x p mode : AzBigExpFloat × Ordering × Bool`
rounds `x` in `mode` to an integer representable at precision `p` in a single step (`10.5` to
nearest at 2 bits is `12`, the nearer of the 2-bit integers `8` and `12`), returning the comparison
with `x` and whether `x` was an integer (the information of `mpfr_rint`'s ternary: `(.eq, true)`
unchanged, `(.lt/.gt, true)` an integer rounded to fit, `(.lt/.gt, false)` a non-integer,
`(.eq, false)` impossible); `NaN`, `±∞`, zero unchanged with `.eq`, only zero an integer.
Specification: the new rounding target `intPrecisionSet p` (integers of `precisionSet 2 p`),
whose floor/ceiling are the integer ones below `2^(p−1)` and the `p`-bit ones from there on, and
whose tiebreak `ipTiebreak` is `precTiebreak`'s parity rule at the local scale floored at `1`
(so ties below `2^(p−1)` go to the even integer, as in `intSet`, and above to the even
coordinate, as in `precisionSet`; `precTiebreak` itself is *not* ties-to-even on integers below
the scale).  Characterizations `val_round_intPrecision_small` (`= round intSet mode x`) and
`val_round_intPrecision_large` (`= round (precisionSet 2 p) mode x`), proved by matching floors,
ceilings and tiebreaks (`ipTiebreak_consecutive`/`intTiebreak_consecutive` on a tie between
consecutive integers).  Implementation: exponent `≥ p` or `x` already an integer →
`setPrecRound x p mode` (every `p`-bit value near `x` is an integer) with `isInteger`
(`isMultipleOfPow2` on the fractional bits); otherwise `|x| < 2^(p−1)` and the integer rounding is
`AzInt.shiftRightRound` of the core significand, placed at precision `p` exactly.
`roundToIntegerPrecRound_spec` ties the three components to `round (intPrecisionSet p) mode v`,
`compare`, and `∃ n : ℤ, v = n`.  Wrappers `roundToIntegerPrec`, `roundToIntegerRound`,
`roundToInteger`.  Tests: the 2-bit examples (`10 → 8` as `(.lt, true)` on a tie, `10.5 → 12`),
all five modes on `±29/4`, ties to even on `±5/2`, `7/2`, `±1/2` (to `zero`), the boundary
`7.5 → 8` at 3 bits, `2^100 + 3/4` at 200 and 5 bits.

## Rounding to an integer, then to a precision (DONE 2026-10-20)

`roundToIntegerThenPrecRound x irm p rm : AzBigExpFloat × Ordering` (Malachite's
`round_to_integer_then_prec_round`, MPFR's `mpfr_rint_*`): the exact integer rounding of `x` in
`irm`, then that integer correctly rounded to `p` bits in `rm`, with the comparison against the
exact integer; with both modes `Nearest`, `10.5 → 10 → 8` at 2 bits, where the single rounding
gives `12`.  Implementation: `setPrecRound (roundToIntegerPrecRound x q irm).1 p rm` with `q` the
float's own precision — at its own precision the single-step rounding is exactly the integer
rounding (`toVal_roundToIntegerPrecRound_self`: below `2^(q−1)` by the small characterization,
above it `x` is already an integer of `precisionSet 2 q`, so both roundings are the identity).
Spec `roundToIntegerThenPrecRound_eq_liftE : = liftE (Spec.rint irm) x p rm` with
`Spec.rint irm v = (round intSet irm v).val` (`±∞` pass through); the specials go through the
final rounding only.  `roundToIntegerThenPrec` (nearest).  Tests contrast the two forms on `10.5`
at 2 bits and cover the modes, small values, and integers passing through.

## Remainder (DONE 2026-10-20)

`AzBigExpFloat/Rem.lean`, `Equiv/Rem.lean`, `Tests/Rem.lean` (Malachite's `rem_prec_round`, C's
`fmod`).  `remPrecRound x y p mode = setPrecRound (remExact x y) p mode`: the exact remainder
`x − y·trunc(x/y)` is a float, formed exactly.  With `|x| = X·2^a`, `|y| = Y·2^b`: `|x| < |y|`
(`absLt`) gives `x`; `b ≤ a` gives `sign x · ((X·2^(a−b)) mod Y) · 2^b` with the shift never
formed — `AzNat.shiftLeftMod a k n = ((a mod n)(2^k mod n)) mod n` through `AzZMod.pow`, so a
huge exponent gap (`2^1000000 mod 7`) costs `O(log k)` modular multiplications; `a < b` gives
`sign x · (X mod (Y·2^(b−a))) · 2^a`, the shift bounded by `|y| ≤ |x|`.  Specification
`Spec.rem a b = a − b·trunc(a/b)` with `trunc = round intSet .Down` (`toInt_round_down`), `NaN`
for infinite `a` or `b = 0`, `a` for infinite `b`; `remPrecRound_eq_liftVal₂`.  Proof core:
`rem_scaled` (the integer identity `X − Y·(X/Y) = X mod Y` scaled by `2^c` with signs, through
`toInt_round_down_sign_div`: truncation of `±X/Y` is `±(X/Y)` in ℕ), `AzNat.toNat_shiftLeftMod`
(via `toZMod_pow`/`ZMod.val_natCast`), `toInt_round_down_of_abs_lt_one`.  `%` instance at the
larger precision, nearest.  No signed zero: an exact zero remainder is `zero`.  Tests: signs
(`−7 mod 3 = −1`, `7 mod −3 = 1`), `2^1000000 mod 7 = 2`, `(2^100 + 2^50) mod 3 = 2`, the tie
`37/16 mod 1 = 5/16` at 2 bits, infinite divisors, the specials.

## Base-2 logarithms of naturals and rationals (DONE 2026-10-20)

`AzNat.floorLogBase2`/`ceilingLogBase2 : AzNat → Option ℕ` (`none` for `0`; `size − 1`, and `size`
unless a power of two; specs `floorLogBase2_eq = some (Nat.log 2 n)`, `ceilingLogBase2_eq =
some (Nat.clog 2 n)` via `size_bounds`), `AzNat.checkedLogBase2 n : Option ℕ` (`AzNat/LogBase2.lean`,
`some k` iff `n = 2^k`, from `isPowerOfTwo` and `size`; `checkedLogBase2_eq_some_iff`/`_none_iff`), the power-of-two-base
versions `floorLogBasePowerOf2`/`ceilingLogBasePowerOf2`/`checkedLogBasePowerOf2 n k` (base `2^k`,
`none` for `k = 0`; exponents divided by `k`, via Mathlib's `Nat.log_pow_left`/`clog_pow_left`) and
`AzRat.checkedLogBase2 q : Option AzInt` (`AzRat/LogBase2.lean`, `some k` iff `q = 2^k`, from
`isPowerOfTwo` and `powerOfTwoExponent`; specs in `AzRat/Equiv/LogBase2.lean`, with
`toRat_of_isPowerOfTwo` moved there from `Equiv/Log2Bracket` and the new converse
`isPowerOfTwo_of_toRat_eq_zpow`).  `log2RatPrecRound` now matches on `q.checkedLogBase2` for its
exact branch (same computation as before; `checkedLogBase2_eq_some`,
`isPowerOfTwo_eq_false_of_checkedLogBase2_eq_none` bridge the proof).  `log2PrecRound` on floats
keeps `isPowerOfTwo` on the significand: a power-of-two float is `1000…0 · 2^(e − p)` whatever
its precision, so a checked log of the significand would always be `p − 1` and carries nothing
beyond the Boolean test; the exponent `e − 1` is the answer.

## Logarithms of naturals in a general base (DONE 2026-10-20)

`AzNat/LogBase.lean`, `Equiv/LogBase.lean`, `Tests/LogBase.lean`: `floorLogBase b n`,
`ceilingLogBase b n`, `checkedLogBase b n : Option ℕ` (`none` for `b ≤ 1` or `n = 0`).  The
floor is `floorLogSearch`, a binary search on the exponent maintaining `b^lo ≤ n < b^hi` (one
`b.pow mid ≤ n` comparison per step), seeded as suggested by a `Float` estimate: `approxLog2 m` is
`log₂` of the top 64 bits plus the bits below (`estimateLogBase b n = ⌊approxLog2 n / approxLog2
b⌋`), the bracket `[e − 1, e + 2)` around it is checked with two power comparisons and used when
valid, else the always-valid `[0, size n)`.  Correctness is independent of the estimate:
`floorLogSearch_eq` holds for any valid bracket, `floorLogBase_eq : = some (Nat.log b n)`,
`ceilingLogBase_eq : = some (Nat.clog b n)` (floor plus one unless `b^floor = n`),
`checkedLogBase_eq_some_iff : = some e ↔ n = b^e`.  Tests: bases 10, 3, 2, 7, 1000, `2^100 ± 1`
around powers and at `10^300`.

## Rational ceiling and checked logarithms in a general base (DONE 2026-10-20)

`AzRat.ceilingLogBaseAbs b q : ℤ` and `AzRat.checkedLogBaseAbs b q : Option ℤ` (`AzRat/LogBase.lean`,
`b : UInt64 ≥ 2`): the existing `floorLogBaseAbs` plus one exact comparison `cmpPowAbs b e q` of
`b^e` with `|q|`.  Specs `ceilingLogBaseAbs_eq : = Int.clog b |toRat q|` (for `q ≠ 0`; `0` for
`q = 0`, the convention of the existing floor) and `checkedLogBaseAbs_eq_some_iff : = some e ↔
|toRat q| = b^e`, from `floorLogBaseAbs_eq`, `cmpPowAbs_eq`, `Int.le_zpow_iff_clog_le`/
`zpow_lt_iff_lt_clog`/`clog_zpow`.  Tests `AzRat/Tests/LogBase.lean` (bases 10, 3, 2; fractions,
negatives, the powers `3^±20`, `10^18 + 1`).  Note: `floorLogBaseAbs`/`ceilingLogBaseAbs` keep the
`ℤ`-with-`0`-at-zero convention of the pre-existing floor (used by `toSci`), unlike the new `AzNat`
functions, which return `Option`.

## Rational bases for the rational logarithms (DONE 2026-10-20)

`AzRat.floorLogBaseRatAbs`/`ceilingLogBaseRatAbs`/`checkedLogBaseRatAbs b q : Option ℤ` for a
rational base `b` (`none` unless `0 < b`, `b ≠ 1`, `q ≠ 0`).  For `b > 1`: `cmpPowRatAbs b e q`
compares `b^e` with `|q|` by cross-multiplication (`num_b^n · den_q` vs `den_b^n · num_q`, reciprocal
for `e < 0`); `floorLogSearchRat` is the binary search on the exponent; the bracket is the
`Float` estimate `estimateLogBaseRat` (from `AzNat.approxLog2` of the four numerators and
denominators) verified by two comparisons, else the doubling brackets `bracketHi`/`bracketLo` from
`1` with fuel `size (den b) + size (num q) + size (den q)` — enough because Bernoulli gives
`b^(2^F) ≥ 1 + 2^F/den b > max (num q, den q)` (`lt_pow_two_pow`), so the last doubling is always a
valid bracket.  A base in `(0, 1)` goes through its reciprocal: `⌊log_b x⌋ = −⌈log_{1/b} x⌉`
(`Real.logb_inv_base`).  Specs `floorLogBaseRatAbs_eq : = some ⌊logb b |q|⌋`,
`ceilingLogBaseRatAbs_eq`, `checkedLogBaseRatAbs_eq_some_iff : = some e ↔ |q| = b^e` (real
`Real.logb`, via `floor_logb_eq`/`ceil_logb_eq` from `Real.logb_le_logb`/`logb_lt_logb_iff` and
`logb_zpow'`).  Tests: bases `3/2`, `2/3`, `1001/1000` (exponent 13822 for `10^6`), `1/10`, and
agreement with the `UInt64` versions; `2^1000` in base `3/2` gives 1709.

## Rational logarithms in power-of-two bases (DONE 2026-10-20)

`AzRat.floorLogBasePowerOf2Abs`/`ceilingLogBasePowerOf2Abs`/`checkedLogBasePowerOf2Abs q k :
Option ℤ` (base `2^k`; `none` for `q = 0` or `k = 0`): the base-2 exponents `floorLogBase2Abs`/
`ceilingLogBase2Abs` floor- and ceiling-divided by `k`, and for the checked version the exponent
`size num − size den` when numerator and denominator are powers of two (on `|q|`, so the sign is
ignored) and `k` divides it.  Specs `floorLogBasePowerOf2Abs_eq : = some (Int.log (2 ^ k) |q|)` and
`ceilingLogBasePowerOf2Abs_eq : = some (Int.clog (2 ^ k) |q|)` through `int_log_two_pow`
(`Int.log (2^k) r = Int.log 2 r / k`) and `int_clog_two_pow` (`Int.clog (2^k) r = −((−Int.clog 2 r)
/ k)`), both by the `zpow`/`log` characterizations and `Int.emod_add_ediv`;
`checkedLogBasePowerOf2Abs_eq_some_iff : = some e ↔ |q| = (2^k)^e` through `abs_toRat_eq_zpow_iff`.
Tests: bases 16, 8, 1024 on integers, fractions and negatives, `2^100 = 1024^10`.  This completes
the non-`AzBigExpFloat` logarithm plan (1–5).

## `log_{2^k}` for `AzBigExpFloat` (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBasePow2Bracket.lean`, `LogBasePow2.lean`, `Equiv/…`, `Tests/LogBasePow2.lean`.
`logBasePow2PrecRound x k p mode` for `k : AzInt` (possibly negative; `k = 0`, base `1`, gives
`NaN`): `log₂ x / k`.  Exact branch: a power-of-two significand is `2^(e−1)`, so the value is the
rational `(e − 1)/k` and `ofAzRatRound (AzRat.ofAzInts (e − 1) k)` rounds it once; otherwise
`log₂ x / k` is irrational (`irrational_logb_two_finiteVal`, `Irrational.div_intCast`) and the
certified Ziv loop runs on `logBasePow2Approx`: the `log₂ x` bracket (`log2Quotients (lnBracket x)`)
divided by the exact float `|k|` with `divPrecRound … .Floor/.Ceiling`, ends negated and swapped
for `k < 0`.  The width bound `logBasePow2Eps e A w = log2Eps e A w + 4 (2A + log2Eps e A w) 2^-w`
(with `A = |ln x|`, `|log₂ x| ≤ 2 |ln x|` from `log 2 > 1/2`) reuses `log2Lower_spec`/`log2Upper_spec`
with the constant divisor bracket `(|k|, |k|)`, so no new division error lemma was needed.
Specials: `±∞` and `0` map to `±∞`/`∓∞` by the sign of `k` (`Spec.logBasePow2 k a = (log2 a).map
(· * ↑(k⁻¹))`, with `EReal.top_mul_coe_of_pos/neg`).  Tests: exact cases (`log₁₆ 8 = 3/4`,
`log₈ 2 = 1/3` rounded with tag), `k = ±1` against `log2PrecRound`, `log₁₆ 10` at 150 bits against
a 57-digit reference, `log_{2^1000} 10` at 100 bits.

## `log_{2^k}` of a rational for `AzBigExpFloat` (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBasePow2Rat.lean`, `Equiv/LogBasePow2Rat.lean`, `Tests/LogBasePow2Rat.lean`:
`logBasePow2RatPrecRound q k p mode = log₂ q / k` for `q : AzRat`, `k : AzInt ≠ 0`.  Exact branch:
`AzRat.checkedLogBase2 q = some j` gives the rational `j/k` through `ofAzRatRound (AzRat.ofAzInts
j k)`; otherwise the Ziv loop on `logBasePow2RatApprox q k w`.  The bracket machinery was
refactored for this: `divBracketByInt B k w` (in `LogBasePow2Bracket.lean`) divides any bracket
`B` of a value `L` by `|k|` with directed rounding (negating and swapping for `k < 0`), and
`divBracketByInt_spec` proves the bracket of `L / k` with width `ε + 4 (|L| + ε) 2^-w` once and for
all; `logBasePow2Approx` (float) and `logBasePow2RatApprox` (rational, from `log2Quotients
(lnFloorBracket ⌊q⌋_w)`) are instances with widths `logBasePow2Eps`/`logBasePow2RatEps`.  Spec
`logBasePow2RatPrecRound_eq : = roundVal p mode (Spec.logBasePow2 k.toInt (toRat q))`; `q = 0`
gives `∓∞` by the sign of `k`, `q < 0` and `k = 0` give `NaN`.  Tests: exact `j/k` cases in
every direction, `k = ±1` against `log2RatPrecRound`, `log₁₆ 10` and `log₁₆ (1/10)` at 150 bits,
`log₈ (7/3)` at 60 bits (reference from `Decimal.ln`), `log_{2^1000} 10`.

## `log_b` for `AzBigExpFloat`, natural base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseBracket.lean`, `LogBaseExact.lean`, `LogBase.lean`, `Equiv/…`, `Tests/LogBase.lean`.
`logBasePrecRound x b p mode` for a 64-bit base `b : UInt64` (`b < 2` gives `NaN`): `ln x / ln b`.
A power-of-two base `b = 2^k` (`AzNat.checkedLogBase2`) delegates to `logBasePow2PrecRound x k`
(spec bridge `Spec.logBase_two_pow`).  Exact branch otherwise: `log_b x` is rational exactly when
`x` is a positive integer `c^r` with `c` the primitive root of `b = c^s` (`s ≤ 63` maximal, found by
`AzNat.isPow` tests downward in `maxPowExp`/`maxRootBase`), and the value `r/s` is rounded once by
`ofAzRatRound` (`logBaseExact?`, `logBaseExact?_some`).  Irrationality for `none`
(`irrational_of_logBaseExact?_none`): a rational `n/d` gives `x^d = b^n`
(`pow_eq_zpow_of_log_div_log`, via `exp`/`log`); for a non-integer float `x = o · 2^j` with `o` odd
and `j < 0`, `o^d · 2^(jd) = b^n` makes `b^n` divisible by an odd `o^d > 1` while also forcing `b`
to be a power of two, contradiction (`odd_pow_eq_two_pow`); for an integer `N`, `N^d = c^(sn)` and
`Nat.exists_eq_pow_of_pow_eq_pow` give `N = y^(sn/g)`, `c = y^(d/g)` with `g = gcd(sn, d)`, and
maximality of `s` (`maxRootBase_not_pow`, using `b < 2^64`) forces `d/g = 1`, so `N` is a power
of `c` after all, contradicting `AzNat.checkedLogBase = none`.  Ziv branch: `logBaseApprox` is
`quotientBracket (lnBracket x) (lnBaseBracket b)`, the `ln x` bracket divided by the `ln b` bracket
with directed rounding (lower end of the divisor clamped at `1/2` by `clampHalf`, so positivity
holds at every working precision); `quotientBracket_spec` generalizes `log2Quotients_spec` to an
arbitrary divisor bracket, width `2ε + 8 (|L| + ε) (δ + 2^-w)`, and `logBaseEps` tends to `0`.
Tests: specials and bases `0`/`1`, exact cases (`log₁₀ 1000 = 3`, `log₃₆ 6 = 1/2`, `log₉ 27 = 3/2`,
`log₂₇ 3 = 1/3` rounded with tag, `log₁₀ 1000` at 1 bit), power-of-two bases against
`logBasePow2PrecRound` (including `2^63`), `log₁₀ 2` and `log₃ (7/4)` at 150 bits against 60-digit
references (`Decimal.ln`), the base `2^64 − 1`.

## `log_b` of a rational for `AzBigExpFloat`, natural base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseRat.lean`, `Equiv/LogBaseRat.lean`, `Tests/LogBaseRat.lean`, with the rational
pieces added to `LogBaseBracket.lean`/`LogBaseExact.lean` and their `Equiv/` files.
`logBaseRatPrecRound q b p mode = ln q / ln b` for `q : AzRat`, `b : UInt64 ≥ 2` (`b < 2` and
`q < 0` give `NaN`, `q = 0` gives `−∞`); a power-of-two base delegates to
`logBasePow2RatPrecRound`.  Exact branch: `log_b q` is rational exactly when `q = c^r` for the
primitive root `c` of `b = c^s` and an integer `r` (negative allowed, unlike the float case where
non-integers are never exact for a non-power-of-two base); `logBaseExactRat? q b` reuses
`AzRat.checkedLogBaseAbs` with the base `c` (which fits in 64 bits, `maxRootBase_lt_size`) and
returns `r/s` through `AzRat.ofAzInts`.  Irrationality for `none` (`irrational_log_div_log_of_rat`,
over Mathlib's `ℚ`): a rational `n/d` gives `q^d = b^n`; with `q = N/D` reduced, `n ≥ 0` gives
`N^d = b^n D^d`, so `D^d ∣ N^d` and coprimality (`Nat.Coprime.pow`, `Nat.Coprime.eq_one_of_dvd`)
force `D = 1`, while `n < 0` gives `N^d b^(−n) = D^d` and `N = 1`; the remaining `N^d = b^n`
(resp. `D^d = b^(−n)`) is the integer core `exists_eq_pow_maxRoot_of_pow_eq_pow`, extracted from
the float proof, so the power is `c^k` and `q = c^(±k)`.  No power-of-two restriction on `b` is
needed here.  Ziv branch: `logBaseRatApprox q b w = quotientBracket (lnFloorBracket
(ofAzRatRound q w .Floor).1 w) (lnBaseBracket b w) w`, width `logBaseRatEps` from `lnRatEps` and
`lnEps`.  Tests: specials, exact cases in both directions (`log₁₀ (1/1000) = −3`,
`log₃₆ (1/6) = −1/2`, `log₉ (1/27) = −3/2`, `log₂₇ (1/9) = −2/3` rounded with tag), power-of-two
bases against `logBasePow2RatPrecRound`, floats against `logBasePrecRound`, `log₁₀ 2`,
`log₁₀ (1/3)` and `log₃ (7/4)` at 150 bits against 60-digit references, the base `2^64 − 1`.

## `log_b (1 + x)` for `AzBigExpFloat`, natural base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseP1.lean`, `Equiv/LogBaseP1.lean`, `Tests/LogBaseP1.lean`, with the pieces added to
`LogBaseBracket.lean`/`LogBaseExact.lean` and their `Equiv/` files.  `logBaseP1PrecRound x b p
mode = ln (1 + x) / ln b` for `b : UInt64 ≥ 2`, the natural-base analogue of `log2P1`; the finite
case `x > −1` is the proof-carrying `logBaseP1Finite s e hv hgt b hb p mode` (shared by both
signs), started at `p + 64 + leadingZeroBits e` like `lnP1`.  Exact cases: for `b = 2^k`
(`AzNat.checkedLogBase2`) the existing `onePlusPow2Exponent?` detects `1 + x = 2^j` and the value
is `j/k` (`ofAzRatRound (AzRat.ofAzInts j k)`); otherwise `logBaseP1Exact? x b` tests
`isInteger` first (so non-integers cost nothing), converts the positive integer `x` to `N` and
runs `AzNat.checkedLogBase c (N + 1)` for the primitive root `c`, value `r/s`.  Irrationality:
an integer `x > −1` is a positive integer (`toAzRat?_of_nat`, extracted from the float proof) and
`irrational_log_div_log_of_int` applies to `N + 1`; a non-integer `x > −1` has `1 + x = u / 2^t`
with `u` odd and `t ≥ 1` (`one_add_finiteVal_eq_odd_div_two_pow`, from `finiteVal_eq_odd_mul_zpow`
and `Nat.Even.sub_odd` for the negative sign), and `1 + x = c^r` is impossible: `r ≥ 0` makes `u`
even, `r < 0` makes `c^(−r)` divide `2^t`, so `c` and `b` are powers of two
(`irrational_log_div_log_one_add_of_not_int`, through the `ℚ`-level
`irrational_log_div_log_of_rat`); for `b = 2^k`, `irrational_logb_two_one_add_of_none` divided by
`k` (`log_div_log_two_pow`).  Ziv branch: `logBaseP1Approx x b w = quotientBracket (lnFloorBracket
(addPrecRound one x w .Floor).1 w) (lnBaseBracket b w) w`, width `logBaseRatEps` (reused).  Spec
`= liftVal (fun a => Spec.logBase b (a + 1))`, special values as `log2P1`.  Tests: specials,
exact cases (`log₁₀ (1 + 999) = 3`, `log₃₆ (1 + 5) = 1/2`, `log₂₇ (1 + 2) = 1/3` with tag,
`log₁₀ (1 + (10^20 − 1)) = 20`), power-of-two bases (`log₈ (1 − 7/8) = −1`, `log₁₆ (1 + 3) = 1/2`,
`log₁₀₂₄ (1 + (2^100 − 1)) = 10`), agreement with `log2P1PrecRound` and with `logBasePrecRound`
on the exact `1 + x`, `log₁₀ (1 + 2^(−30))` at 100 bits against a 58-digit reference.

## `log_{2^k} (1 + x)` for `AzBigExpFloat` (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBasePow2P1.lean`, `Equiv/LogBasePow2P1.lean`, `Tests/LogBasePow2P1.lean`, with
`logBasePow2P1Approx` and its spec added to `LogBasePow2Bracket.lean`/`Equiv/`.
`logBasePow2P1PrecRound x k p mode = log₂ (1 + x) / k` for `k : AzInt ≠ 0`, the base-`2^k`
analogue of `log2P1`, with the proof-carrying finite core `logBasePow2P1Finite s e hv hgt k hk p
mode` (`hgt : −1 < x`) started at `p + 64 + leadingZeroBits e`.  Exact branch: the existing
`onePlusPow2Exponent?` detects `1 + x = 2^j` and `ofAzRatRound (AzRat.ofAzInts j k)` rounds
`j/k` once; otherwise `irrational_logb_two_one_add_of_none` divided by `k`
(`Irrational.div_intCast`) certifies the Ziv loop on `logBasePow2P1Approx x k w = divBracketByInt
(log2Quotients (lnFloorBracket (addPrecRound one x w .Floor).1 w) w) k w`, width
`logBasePow2RatEps` (reused: the `lnP1` bracket has the rational width bound `lnRatEps`).  Spec
`= liftVal (fun a => Spec.logBasePow2 k.toInt (a + 1))`; `+∞ ↦ ±∞` and `−1 ↦ ∓∞` by the sign of
`k`, `0 ↦ 0`, `NaN` below `−1`.  Tests: specials with both signs of `k`, exact cases
(`log₈ (1 + 7) = 1`, `log₁₆ (1 + 3) = 1/2`, `log₄ (1 − 1/2) = −1/2`, `log_{1/8} (1 − 7/8) = 1`,
`log₈ (1 + 1) = 1/3` with tag, `log₁₀₂₄ (1 + (2^100 − 1)) = 10`), `k = 1` against
`log2P1PrecRound`, agreement with `logBasePow2PrecRound` on the exact `1 + x` (including
`k = −4`, `k = 1000` and `x = −3/8`), `log₁₆ (1 + 9)` at 150 bits.

## Base-10 logarithms (DONE 2026-10-25)

`AzBigExpFloat/Log10.lean`, `Equiv/Log10.lean`, `Tests/Log10.lean`: `log10PrecRound`/`log10`,
`log10RatPrecRound`/`log10Rat` and `log10P1PrecRound`/`log10P1` are the natural-base functions
at the base `10`; `Spec.log10 = Spec.logBase 10` and the three correctness theorems are the
general ones instantiated (`toNat_ten : (10 : UInt64).toNat = 10` by `decide`).  Tests: exact
powers of ten in all three, `log₁₀ 2`, `log₁₀ (1/2)` and `log₁₀ (1 + 2^(−30))` against the
references, and agreement with the base-`10` calls of the general functions.

## `log_b x` for a float base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseFloatBracket.lean`, `LogBaseFloat.lean`, `Equiv/…`, `Tests/LogBaseFloat.lean`,
with the exactness machinery in `LogBaseExact.lean`/`Equiv/`.  `logBaseFloatPrecRound x b p mode`
is Malachite's `log_base_float_base` (user-pasted special cases; without `−0` the zero cases
collapse, and `log_b ∞` for `b = 0` is `NaN` as the more specific rule says).  Spec
`Spec.logBaseFloat a b` is a table of `if`s; the main theorem is `= liftVal₂ Spec.logBaseFloat`
by `cases x`, `cases b`.  **Exactness.** `x = o · 2^i`, `b = s · 2^j` with odd parts from
`trailingZeros`/`>>>` (`oddPart`, `dyadicExp`; `finiteVal_eq_oddPart`).  `log_b x = n/d`
(reduced) gives `x^d = b^n`, which separates (`pow_eq_zpow_sep`, by `odd_mul_two_zpow_inj`: odd
times a power of two is unique) into `o^d = s^n` and `i d = j n` (or `o = s = 1` for `n < 0`).
If `j = 0` then `i = 0` and `b = s` is an odd integer: `o` must be a power of the primitive root
of `s`, found by `maxRootBaseBounded s s.size` (the 64-bit `maxRootBase` is now the bounded
version at `63`; the lemmas take any bound `t` with `b < 2^(t+1)`).  If `j ≠ 0` then `n/d = i/j`,
so `AzRat.ofAzInts i j` is the only candidate: `r.sign` true needs `s = c^e` and `o = c^a` for a
common `c` (`isPow` and equal `rootInt`s), `r.sign` false needs `o = s = 1`; completeness uses
`Rat.num_div_eq_of_coprime`/`den_div_eq_of_coprime` to identify the reduced fraction.
**Bracket.** `ln b` may be negative or tiny, so `lnBaseFloatBracket` clamps the `lnBracket` ends
by the exact-sign bounds `⌊⌊b − 1⌋ / b⌋ ≤ (b − 1)/b ≤ ln b` (`b > 1`) and
`ln b ≤ b − 1 ≤ −⌊1 − b⌋` (`b < 1`), computed with directed rounding; the clamped end is at least
`lnKappa b` (`(b − 1)/(4b)` or `(1 − b)/2`) in absolute value at every `w ≥ 64`, so no threshold
is needed in the Ziv loop.  `divBracketByPosBracket` shifts the divisor bracket by `normShift`
(`2^(−e)` for exponent `e ≤ 0`) to `[1/2, ∞)`, reuses `quotientBracket_spec`, and shifts the
quotient back; width `divEps (1/c) |L| ε δ w = (1 + 1/c)(2ε + 8(|L| + ε)((1 + 1/c)δ + 2^−w))`, and
`logBaseFloatEps` is it with `K = 1/lnKappa b`.  For `b < 1` the negated bracket is divided and
the result negated and swapped.  Tests: the full special-case table, exact cases with power-of-two,
odd-integer and fractional bases (`log₄ 8 = 3/2`, `log₉ 27 = 3/2`, `log_{3/2} (27/8) = 3`,
`log_{1/4} (1/8) = 3/2`), agreement with `logBasePrecRound`/`logBasePow2PrecRound`/`log2PrecRound`,
`log₃ 7` and `log_{3/2} 2` at 150 bits, and the bases `1 ± 2^(−20)` at 100 bits (values
`±726817.…`, 75-digit references).

## `log_b (1 + x)` for a float base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseFloatP1.lean`, `Equiv/LogBaseFloatP1.lean`, `Tests/LogBaseFloatP1.lean`, with
`onePlusDyadic` in `LogBaseExact.lean`/`Equiv/` and `logBaseFloatP1Approx` in
`LogBaseFloatBracket.lean`/`Equiv/`.  `logBaseFloatP1PrecRound x b p mode = ln (1 + x) / ln b`.
The exactness test needs the odd part and dyadic exponent of `1 + x`, computed from those of `x`
without a big rational (`onePlusDyadic s i o`: `x = ±o · 2^i`; for `x ≥ 0`, `i ≥ 0` the integer
`o · 2^i + 1`, else `u = 2^t ± o` with `t = −i` and `1 + x = u / 2^t`; `onePlusDyadic_spec` by
`oddPart_spec`, with `o < 2^t` from `x > −1` for the minus sign), then `logBaseFloatExact?` and
its two lemmas apply verbatim (`1 + x ≠ 1` since `x ≠ 0`).  The bracket machinery was refactored:
`logBaseFloatQuot X b eb w` divides any bracket `X` by the clamped `ln b` bracket (sign dispatch,
negate and swap for `b < 1`), with `logBaseFloatQuot_spec` the former `logBaseFloatApprox_spec`
body; `logBaseFloatApprox` (`lnBracket`) and `logBaseFloatP1Approx` (`lnFloorBracket` of the
floor-rounded `1 + x`) are instances with widths `logBaseFloatEps`/`logBaseFloatP1Eps`.
Special values reuse `logBaseFloatPrecRound` at `∞`, `one` and `zero` for `x = ∞`, `x = 0` and
`x = −1`, so the spec `fun a bv => Spec.logBaseFloat (a + 1) bv` is matched through
`logBaseFloatPrecRound_eq_liftVal₂` with `⊤ + 1 = ⊤`, `0 + 1 = 1`, `−1 + 1 = 0`; the finite
`x > −1` case is `logBaseFloatP1Pos` (dispatch on `b`, `b = 1` gives `infinity s`) and
`logBaseFloatP1Finite` (exact or Ziv at `p + 64 + leadingZeroBits e`).  Tests: the special-value
table at `1 + x`, exact cases (`log₄ (1 + 7) = 3/2`, `log₉ (1 + 26) = 3/2`,
`log_{3/2} (1 + 19/8) = 3`, `log_{3/4} (1 − 7/16) = 2`, `log_{1/4} (1 − 7/8) = 3/2`), agreement
with `logBaseP1PrecRound`, `logBasePow2P1PrecRound` and `logBaseFloatPrecRound` on the exact
`1 + x`, `log₃ (1 + 6)`, `log_{3/2} (1 + 1)`, the base `1 + 2^(−20)` and the tiny argument
`2^(−30)` at base `10` against the existing references.

## `log_b q` for a rational `q` and a float base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseRatFloat.lean`, `Equiv/LogBaseRatFloat.lean`, `Tests/LogBaseRatFloat.lean`, with
`ratDyadicExp`/`logBaseRatFloatExact?` in `LogBaseExact.lean`/`Equiv/` and
`logBaseRatFloatApprox` in `LogBaseFloatBracket.lean`/`Equiv/`.  Malachite's
`log_base_rational_float_base`: `logBaseRatFloatPrecRound q b p mode = ln q / ln b`.  Exactness:
`q = (n/d) · 2^i` with `n`, `d` the odd parts of the reduced numerator and denominator
(`toRat_eq_oddParts`); `q^e = b^a` separates into odd parts and 2-exponents as in the float case,
and the odd-part equation `n^e = s^a d^e` (or `n^e s^(−a) = d^e`) with coprime `n`, `d` forces
`d = 1` (or `n = 1`), so the only rational cases are the float cases on `n · 2^i` and on
`d · 2^(−i)` (negated, `Real.log_inv`); `logBaseRatFloatExact?` dispatches on `d = 1` / `n = 1`
and returns `none` otherwise, with `irrational_of_logBaseRatFloatExact?_none` proving the
`n, d > 1` case directly through `odd_mul_two_zpow_inj` and `Nat.Coprime.eq_one_of_dvd`.  The
bracket `logBaseRatFloatApprox` is `logBaseFloatQuot` of the rational `ln` bracket
(`lnFloorBracket` of `⌊q⌋_w`), width `logBaseFloatP1Eps` (reused), Ziv from `p + 64`.  Special
values: `q = 0` and `q = 1` delegate to `logBaseFloatPrecRound` at `zero` and `one`
(`toRat_eq_one_iff : toRat q = 1 ↔ q.num = 1 ∧ q.den = 1`), `q < 0` is `NaN`, `b = 1` gives
`±∞` by `q.den < q.num` (`one_lt_toRat_iff`).  Tests: specials, exact cases including odd
denominators (`log₉ (1/27) = −3/2`, `log_{3/2} (4/9) = −2`, `log_{9/4} (2/3) = −1/2`,
`log₃ (1/243) = −5`) and never-exact `n, d > 1` cases, agreement with the natural,
power-of-two and float-argument versions, `log₃ 7`, `log₃ (1/7)`, `log_{3/2} 2`, `log₁₀ (1/3)`
and the base `1 + 2^(−20)` at 100–150 bits.

## `log_b x` for a rational base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseRatBase.lean`, `Equiv/LogBaseRatBase.lean`, `Tests/LogBaseRatBase.lean`, with
`logBaseRatBaseExact?` in `LogBaseExact.lean`/`Equiv/` and the bracket pieces in
`LogBaseFloatBracket.lean`/`Equiv/`.  Malachite's `log_base_rational_base`:
`logBaseRatBasePrecRound x b p mode = ln x / ln b`.  Exactness mirrors the rational-argument
case with the roles swapped: `b = (n/d) · 2^j`, and `x^e = b^a` separates into `o^e d^a = n^a`
(`a ≥ 0`) or `o^e n^(−a) = d^(−a)` (`a < 0`), so coprime `n, d > 1` leave only `a = 0`, i.e.
`x = 1` (excluded); the rational cases are the float cases on the bases `n · 2^j` (`d = 1`) and
`d · 2^(−j)` negated (`n = 1`).  **Bracket.** The quotient's sign dispatch was factored into
`logBaseQuotCore`/`logBaseQuotWith X B pos w` with the generic specs
`logBaseQuotCore_spec`/`logBaseQuotWith_spec` (a bracket `(c, d)` of `M` with `κ ≤ c` when
`pos`, `d ≤ −κ` otherwise); `logBaseFloatQuot` is the instance with `lnBaseFloatBracket` and
`decide (eb ≥ 1)`.  For a rational base, `lnRatBaseBracket b w` clamps the rational `ln`
bracket (`lnFloorBracket` of `⌊b⌋_w`) by `⌊⌊b − 1⌋_w / ⌈b⌉_w⌋_w ≤ (b − 1)/b ≤ ln b` for `b > 1`
(`b.den < b.num`) and `ln b ≤ b − 1 ≤ −⌊1 − b⌋_w` for `b < 1`, all rational roundings by
`ofAzRatRound`; the clamped end is at least `lnRatKappa b` (`(b − 1)/(6b)`, from
`⌈b⌉ ≤ 3b/2` and the floor errors, or `(1 − b)/2`).  `logBaseRatBaseApprox` divides the `ln x`
bracket by it, width `logBaseRatBaseEps ex Eb K A Ab w = divEps K A (lnEps ex w) (lnRatEps Eb Ab
w) w`.  Special values: `b = 0`/`b = 1` delegate to `logBaseFloatPrecRound x zero/one`, `b < 0`
is `NaN`, `x = ∞`/`x = 0` give `±∞` by `b.den < b.num` (`one_lt_toRat_iff`, with
`Spec.logBaseFloat_top_left`/`zero_left` and `b ≠ 1`), `x = 1` gives `0`.  Tests: specials with
the bases `0`, `1`, `2`, `2/3`; exact cases with odd denominators (`log_{1/3} 27 = −3`,
`log_{2/3} (9/4) = −2`, `log_{4/9} (3/2) = −1/2`, `log_{1/10} 1000 = −3`) and never-exact
`n, d > 1` bases; agreement with the natural, power-of-two and float-base versions; `log₃ 7`,
`log_{1/3} 7`, `log_{3/2} 2`, `log_{2/3} 2` at 150 bits and the base `1 + 2^(−20)` at 100 bits.

## `log_b (1 + x)` for a rational base (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseRatBaseP1.lean`, `Equiv/LogBaseRatBaseP1.lean`, `Tests/LogBaseRatBaseP1.lean`,
with the exactness forms in `Equiv/LogBaseExact` and `logBaseRatBaseP1Approx` in
`LogBaseFloatBracket`/`Equiv/`.  Pure recombination: `onePlusDyadic` (from the float-base P1
arc) gives the odd part and dyadic exponent of `1 + x`, `logBaseRatBaseExact?` decides
exactness, and the Ziv branch divides the `lnP1` bracket by `lnRatBaseBracket` through
`logBaseQuotWith` (width `logBaseRatBaseP1Eps E Eb K A Ab w = divEps K A (lnRatEps E A w)
(lnRatEps Eb Ab w) w`), started at `p + 64 + leadingZeroBits e`.  Special values: `b = 0`/`b = 1`
delegate to `logBaseFloatP1PrecRound x zero/one`; for `b > 0`, `b ≠ 1`: `x = ∞` gives `±∞`
and `x = −1` gives `∓∞` by `b.den < b.num`, `x = 0` gives `0`, below `−1` is `NaN`.  Spec
`= roundVal p mode (x.toVal.bind fun a => Spec.logBaseFloat (a + 1) (toRat b))`.  Tests:
specials, exact cases with odd-denominator bases (`log_{1/3} (1 + 26) = −3`,
`log_{2/3} (1 + 19/8) = −3`, `log_{4/9} (1 + 1/2) = −1/2`), agreement with the natural,
power-of-two and float-base `log_b (1 + x)` and with `logBaseRatBasePrecRound` on the exact
`1 + x`, `log₃ (1 + 6)`, `log_{3/2} (1 + 1)`, `log_{2/3} (1 + 1)`, the base `1 + 2^(−20)` and
the tiny argument `2^(−30)` at the bases `10` and `1/10`.

## `log_b q` for rationals `q` and `b` (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/LogBaseRatRat.lean`, `Equiv/LogBaseRatRat.lean`, `Tests/LogBaseRatRat.lean`, with the
exactness machinery in `LogBaseExact.lean`/`Equiv/` and `logBaseRatRatApprox` in
`LogBaseFloatBracket.lean`/`Equiv/`.  The last member of the family:
`logBaseRatRatPrecRound q b p mode = ln q / ln b` for `q, b : AzRat`.  **Exactness.** With
`q = (n₁/d₁) · 2^i`, `b = (n₂/d₂) · 2^j` (odd coprime pairs), `q^e = b^a` separates
(`pow_eq_zpow_sep_rat`, via `odd_mul_two_zpow_inj` and `Nat.Coprime.dvd_of_dvd_mul_left/right`
with `Nat.dvd_antisymm`) into `n₁^e = n₂^a ∧ d₁^e = d₂^a` for `a ≥ 0`, crosswise
`n₁^e = d₂^(−a) ∧ d₁^e = n₂^(−a)` for `a < 0`, and `i e = j a`.  So when all four odd parts
exceed `1`, `log_b q` is rational iff `log_{n₂} n₁ = log_{d₂} d₁` (both found by
`logOddExact? = logBaseFloatExact? 0 _ 0 _`, the odd-integer-base case through
`maxRootBaseBounded`) or crosswise with the value negated, and the common value `v` satisfies the
2-adic condition `dyadicOK i j v` (`i = 0` when `j = 0`, `v = ofAzInts i j` otherwise, compared
with `DecidableEq AzRat`); `logBaseRatRatExact?` tries the positive pair first and the crosswise
pair (`logBaseRatRatNeg?`) when the positive one is missing or 2-adically inconsistent, and
reduces to `logBaseRatFloatExact?`/`logBaseRatBaseExact?` when `d₂`, `n₂`, `d₁` or `n₁` is `1`.
Completeness (`irrational_of_logBaseRatRatExact?_none`): a rational `n/d` gives the pair
equations, `logOddExact?_eq_some_of_rat` turns each into a found value, `AzRat.toRat_injective`
identifies them and the 2-adic condition holds, so the search would have succeeded.
**Bracket.** `logBaseRatRatApprox` = `logBaseQuotWith` of the rational `ln q` bracket by
`lnRatBaseBracket b`, width `logBaseRatBaseP1Eps` (both brackets rational), Ziv from `p + 64`.
Special values: `b = 0`/`b = 1` delegate to `logBaseRatFloatPrecRound q zero/one`, negatives are
`NaN`, `q = 0` gives `∓∞` by `b.den < b.num`, `q = 1` gives `0`.  Tests: specials; exact cases in
every branch (`log_{3/2} (8/27) = −3`, `log_{9/4} (27/8) = 3/2`, `log_{25/9} (125/27) = 3/2`,
crosswise `log_{25/9} (27/125) = −3/2`, with 2-exponents `log_{50/9} (2500/81) = 2` and
`log_{50/9} (81/2500) = −2`, `log_{125/27} (25/9) = 2/3` rounded) and the never-exact
`log_{50/9} (250/27)` (odd parts disagree); agreement with all other versions; `log₃ 7`,
`log_{1/3} (1/7)`, `log_{3/2} 2`, `log_{2/3} (1/2)`, `log₁₀ (1/3)`, `log_{1/10} 3` and the base
`1 + 2^(−20)`.

## `exp` for `AzBigExpFloat` (DONE 2026-10-25, fuel-free)

`AzNat/ExpSplit.lean` + `Equiv/` + `Tests/`, `AzBigExpFloat/ExpBracket.lean` + `Equiv/`,
`AzBigExpFloat/ExpApprox.lean` + `Equiv/`, `AzBigExpFloat/Exp.lean` + `Equiv/Exp.lean` + `Tests/Exp.lean`.
**Strategy** (user approved; MCA §4.3.1 argument reduction + §4.9 bit-burst): `x = k ln 2 + r`
with `k = ⌊⌊x / ln 2⌋⌋` (`divPrecRound x (ln2Bracket W).1 W .Floor` truncated by
`truncToAzInt`, itself `floorScaled x 0`: shifts of the significand) at
`W = expWork e w = w + 16 + max(e, 0)`; `|k − x/ln 2| < 1.01` (the `ln 2` bracket has width
`8·2^(−W)`, lower end `≥ 1/5`, and `|x| < 2^e`), so `|r| ≤ 0.71 < 3/4`; the bracket of `r` is
`x ∓ [⌊|k| lo₂⌋, ⌈|k| hi₂⌉]` by the sign of `k`, width `≤ 2^(−w−10)` (`expReduce_spec`, the
numeric part in `reduce_bounds` with `δ ≤ 1/10000` — `1/1000` was too loose for the `3/4`
margin).  **Small argument** `0 ≤ rl ≤ rh ≤ 3/4`: `M = floorScaled rl (2^K)`, `K = expK w =
size (w + 8)` (so `2^K > w + 8`), `expDyadicBracket M K w` on `t = M/2^(2^K)` — chunks of `2^i`
bits at scale `2^(−2^(i+1))`, each `exp (p/2^s)` with `p/2^s ≤ 2^(−2^i)` summed exactly by
`AzNat.expNumDen` with `expTermCount` terms (tail `≤ 2^(−w−1)` from `n! ≥ (n/2)^(n/2)`,
`Real.exp_bound`), bracketed by `natQuotBracket` (= `seriesBracket`: directed division, no GCD),
shifted and widened by the tail; the chunk brackets multiplied with directed rounding
(`(1 ± 8u)^(K+1)`, `u = 2^(−w)`); the upper end times `⌈1 + 2⌈rh − t⌉⌉` since `exp d ≤ 1 + 2d`
(`Real.abs_exp_sub_one_sub_id_le`).  **Signs** (`expSignedBracket`): `rl ≥ 0` directly; `rh ≤ 0`
through `exp (−r)` and `⌊1/hi⌋`, `⌈1/lo⌉` (`divFloor_err`/`divCeiling_err` with `one`;
`one_div_ge_of_le`, `one_div_le_of_ge`); straddling `0` (width `≤ 2^(−w−10)`) through
`⌊1 + rl⌋ ≤ exp r ≤ ⌈1 + 2 rh⌉`.  Uniform result: relative errors `40 (K + 1) u` either side.
**Shift** by `k` exact (`toVal_shiftLeft_of_toVal`, `2^k = exp (k ln 2)` by
`Real.rpow_def_of_pos`), width `≤ expEps x w = exp x · 80 (w + 9) · 2^(−w)` (`tendsto_expEps`).
**Ziv**: `exp x` is irrational for every finite `x` (`irrational_exp_rat` on the rational value,
`x ≠ 0` by `finiteVal_ne_zero`), strict enclosure from `lv ≤ exp x` and `lv` rational
(`exists_rat_of_toVal`, `Irrational.ne_rat`); `expApprox_isSome_exists`; `expPrecRound` from
`p + 64`.  Special values: `exp NaN = NaN`, `exp ∞ = ∞`, `exp (−∞) = 0`, `exp 0 = setPrecRound one
p mode` (`= 1` exactly, at precision `p`; `(nan, .eq)` for `p = 0`).
**Proof notes.** The per-declaration heartbeat budget (not any single step) ran out in the long
real-arithmetic proofs: `set_option maxHeartbeats 1000000 in` on `expReduce_spec`,
`expSmallBracket_spec`, `expSignedBracket_spec`.  Avoid `set` for abbreviations in goals that
mention `expReduce x (expWork e w)` (defeq abstraction is slow) — use `obtain ⟨u, hu⟩ : ∃ u, u =
… := ⟨_, rfl⟩` and `generalize`.  `rw [hkr0]` with `hkr0 : kr = −|kr|` rewrites inside `|kr|`
too — use `rw [neg_mul_eq_neg_mul, ← hkr0]`.  `ring_nf` under `|·|` is slow: `sub_add_sub_cancel`.
`CeilOf`/`FloorOf` are defs — rewrite `(1/2)^(w+8)` only after `.le`/`.ge`.  Products like
`(1 − u/1024)(1 − 9(K+1)u) ≥ 1 − 10(K+1)u` go through `nlinarith` given the monomial facts
`0 ≤ K u`, `0 ≤ K u u`, `K u u ≤ K u`, `u u ≤ u` stated once.  Tests: references from a 90-digit
`decimal` evaluation in Python (the `R digits zeros` helper; the zero count is the number of
digits minus the integer digits — the first draft was off by `10`); `exp 0` and tiny arguments
compare with `F "1" 53`, not `one` (precision `1`); `e^(7/3)` with a 100-bit argument is tested
at 60 bits only (the argument is not exact).

## `exp` of a rational (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/ExpRat.lean`, `Equiv/ExpRat.lean`, `Tests/ExpRat.lean`; the bracket `expRatBracket`/
`expRatApprox` in `ExpApprox.lean`/`Equiv/` (next to `expBracketAt`, `expBracket` at the float's
own exponent, `(one, one)` at zero).  Same recipe as `lnRat`: one float `y = ⌊q⌋_W` below `q`
(`ofAzRatRound q W .Floor`) at `W = w + 16 + size (num q)`, so `q − y ≤ 2|q| 2^(−W) ≤ 2^(−w−15)`
(`abs_toRat_lt`), one run of `expBracket` at `y`, and the upper end widened by the exact factor
`1 + 2^(−w−14) ≥ exp (q − y)` (`exp d ≤ 1 + 2d`) as `⌈hi + (hi >>> (w + 14))⌉_{w+8}` — no second
`exp`.  Width `≤ expRatEps q w = 2 expEps q w` (`hi ≤ 3 exp y` from `40 (w + 9) 2^(−w) ≤ 1`).
Irrationality `irrational_exp_toRat` (`q.num ≠ 0`); `exp 0 = setPrecRound one p mode`; `p = 0`
first.  Tests: specials, agreement with the float `exp` on dyadic rationals, `e^(1/3)`,
`e^(22/7)`, `e^(−7/3)`, `e^(−1/5)` at 150 bits in several modes, `e^(123456.789)` (a 53617-digit
reference, exponent `≈ 2^178104`; the reduction works at `W ≈ w + 43` bits) and `exp (ln q)`.

## `exp x − 1` for `AzBigExpFloat` (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/ExpM1.lean`, `Equiv/ExpM1.lean`, `Tests/ExpM1.lean`; `expM1Comp`/`expM1Bracket`/
`expM1Approx` in `ExpApprox.lean`/`Equiv/`.  **Cancellation.** `exp x − 1 ≈ x` for small `x`,
so a bracket of `exp x` of width `≈ 2^(−w)` loses `−e` bits for an argument of exponent
`e ≤ 0`; `expM1Bracket` runs `expBracket` at `w + c`, `c = expM1Comp e = max(−e, 0)`, and
subtracts `one` with `subFloor_abs`/`subCeiling_abs` (the ends may be negative).  Width
`≤ 2D + |exp x − 1| 2^(−w)`, `D = exp x · 80 (w + c + 9) 2^(−w)` — the eps function
`expM1Eps x c w` carries `|exp x − 1|` and `|x|` as constants, which is fine for `tendsto`.
**Tiny arguments** (`w ≤ c`, i.e. `|x| < 2^e ≤ 2^(−w)`): no series, no `ln 2`: the bracket is
`[x, ⌈x + |x| <<< e⌉_{w+8}]` from `x ≤ exp x − 1 ≤ x + x² ≤ x + |x| 2^e`
(`Real.add_one_le_exp`, `Real.abs_exp_sub_one_sub_id_le`), width `≤ 2|x| 2^(−w)`; the lower end
is `x` itself (strict since `exp x − 1` is irrational).  At `53` bits `exp (±2^(−200)) − 1`
rounds to the argument from below in one Ziv level; `2^(−200)` at `300` bits (`w = 364 > c =
200`) takes the compensated path.  Irrationality: `(irrational_exp_finiteVal …).sub_intCast 1`.
Special values: `NaN`, `+∞ ↦ +∞`, `−∞ ↦ setPrecRound (−one) p mode` (= `−1` at precision `p`),
`0 ↦ (zero, .eq)` (no precision check needed).  Proof note: `rw [toVal_abs, hx, Option.map_some,
← EReal.coe_neg]; congr 1` proves `x.abs.toVal = some |xv|` (the `max`/`abs` forms are defeq);
`abs_of_nonneg (by linarith)` picks the first `|·|` in the goal — give the term explicitly.
Tests: specials; `e − 1`, `1/e − 1`, `exp (±2^(−30)) − 1`, `exp (1/1024) − 1`,
`exp (±100) − 1`, `exp (±2^(−200)) − 1` at 150/300 bits in several modes (200-digit decimal
references); tiny path at 53 bits with the `.lt` orderings; agreement with `exp x − 1` at a
higher precision; `expM1 (lnP1 x) ≈ x` (for a non-dyadic `x` compare with the 53-bit argument
re-rounded, not with the exact rational).

## `exp q − 1` for a rational `q` (DONE 2026-10-25, fuel-free)

`AzBigExpFloat/ExpM1Rat.lean`, `Equiv/ExpM1Rat.lean`, `Tests/ExpM1Rat.lean`; `expM1RatBracket`/
`expM1RatApprox` in `ExpApprox.lean`/`Equiv/`.  `expM1Bracket` at `y = ⌊q⌋_W` below `q`
(`W = w + 16 + size (num q)`) with the exponent `e = ⌊log₂ |q|⌋ + 2` of `q` itself
(`AzRat.floorLogBaseAbs 2 q`, `|y| ≤ 2|q| < 2^e`), so the cancellation compensation
`max(−e, 0)` and the tiny path are driven by `q`; the upper end is widened by
`corr = E <<< (e − (W − 2))` with `E = ⌈hi + 1⌉ ≥ exp y`: `exp q − 1 ≤ (exp y − 1) + 2(q − y) exp y`
and `2 (q − y) ≤ 4|q| 2^(−W) < 2^(e + 2 − W)`.  The correction is proportional to `|q|`
(`2^(e+2−W) ≤ 16 |q| 2^(−W)`), so no cancellation is reintroduced — unlike a correction by the
absolute bound `2^(−w−14)` of `expRat`, which would lose `−e` bits.  Width
`≤ expM1RatEps q c w = 3 (2 exp q · 80 (w + c + 9) + |exp q − 1| + exp q + 4|q|) 2^(−w)` via
the real-arithmetic lemma `expM1Rat_width` (`hi' − lo ≤ 2 Dy + (exp y + |exp y − 1|) u`) and
`expM1Eps_le` (`expM1Eps y c w` in terms of `q`).  Gotchas: `q − y ≤ |q|` needs the relative
form `q − y ≤ 2|q| 2^(−W)` (the absolute `u/32768` is not below `|q|` for tiny `q`);
`abs_of_nonneg (by linarith)` must name its term; a Python `'\\n'` inside a quoted heredoc is
a literal backslash-n.  Tests: specials, agreement with `expM1` on dyadic rationals (incl.
`2^(−200)` at 53 bits), `exp (±1/3) − 1`, `exp (22/7) − 1`, `exp (−7/3) − 1`,
`exp (±1/(3·10^30)) − 1` at 150 bits (200-digit decimal references), agreement with
`expRat q − 1` at a higher precision, directed modes, `expM1 (ln q) ≈ q − 1`.

## Constants `e`, `ln 10`, `log₁₀ e`, `log₂ 10`, `log₁₀ 2` (DONE 2026-10-25, fuel-free)

User request: the missing Malachite constants.  `AzBigExpFloat/Ln10Bracket.lean` + `Equiv/`,
`AzBigExpFloat/ExpConstants.lean` + `Equiv/` + `Tests/`.  Names: `e`, `ln10`, `log10E`, `log2Ten`,
`log10Two` (with `…PrecRound p mode`).  `e = expPrecRound one p mode` (correct by
`expPrecRound_eq_liftVal`).  `ln10Bracket w = lnFloorBracket tenF w` with the lower end raised to
`2` (`maxOf b.1 two`): the proven `lnRatEps` width is far too loose at `w ≈ 64` to show the lower
end positive, which `divBracketByPosBracket_spec` needs (`0 < c`); `2 < ln 10` from
`exp 2 = (exp 1)² < 2.72² < 10`.  The three quotients reuse `divBracketByPosBracket` (one, one),
`ln10Bracket`, `ln2Bracket` (lower end `≥ 1/5`), widths `divEps K A ε δ w` with `K` relaxed to
`1/2` or `5` by `divEps_mono` (`K` is implicit — the spec must be called with `(X := …) (B := …)
(L := …) (M := …) (ε := …) (δ := …)`, and `|1|` must be rewritten to `1` before `divEps_mono`
unifies); generic `tendsto_divEps` and `rounds_of_bracket` added.  Irrationality:
`irrational_log_rat` for `ln 10`, `irrational_log_div_log_of_rat (ofNat 2) … 10` for `log₂ 10`
(`maxRootBase (ofNat 2) = 2` from `Nat.le_self_pow`; `10 ≠ 2^r` by `r ≤ 3`/`r ≥ 4` with
`zpow_le_zpow_right₀`; careful: `rw [h1 : 2 = s^k]` also rewrites the `2` inside `ofNat 2`),
`.inv` for the reciprocals.  Tests: the correctly rounded values at 1, 2, 53, 100 bits in
nearest/floor/ceiling (exact rationals from an 80-digit decimal evaluation), precision `0`,
agreement with `exp`, `lnRat`, `ln`, `logBase`, `log2`, and the 53-bit decimal strings.

## Constants `τ`, `π/2`, `π/3`, `π/4`, `π/6`, `π/8` (DONE 2026-10-25, fuel-free)

User request.  `AzBigExpFloat/PiDiv3Bracket.lean` + `Equiv/`, `AzBigExpFloat/PiConstants.lean` + `Equiv/` +
`Tests/`.  `τ`, `π/2`, `π/4`, `π/8` are exact shifts of `piPrecRound p mode` (both the float and
the comparison): `shift_liftVal₀` from `roundVal_mul_two_zpow` (the float set is scale-invariant),
with the shifts written as `<<< AzInt.ofInt k` so that `AzInt.toInt_ofInt` gives the exponent
directly.  `π/3` divides the `π` bracket by `3` with `divBracketByInt` (its spec needs `(w := w)`
pinned, otherwise the `NeZero` instance is stuck) and runs the Ziv loop; `π/6` is the exact
shift of `π/3`.  Irrationality: `irrational_pi.div_natCast`.  Tests: correctly rounded values at
1, 2, 3, 53, 100 bits in nearest/floor/ceiling (exact rationals from a 100-digit `π`),
precision `0`, the shift relations, 53-bit decimal strings (the 53-bit `π/3` is
`1.0471975511965979`, one ulp above the double `math.pi/3`: dividing the rounded `π` by `3`
is not the correctly rounded `π/3`).

## Constants `1/π`, `2/π` (DONE 2026-10-25, fuel-free)

User request.  `AzBigExpFloat/OneDivPiBracket.lean` + `Equiv/`; drivers `oneDivPiPrecRound`/`oneDivPi`,
`twoDivPiPrecRound`/`twoDivPi` in `PiConstants.lean` (+ `Equiv/`, `Tests/`).  `1/π` is the
reciprocal of the `π` bracket by `divBracketByPosBracket (one, one) …`, the lower end first
raised to `2` by `maxOf` (`piBracket_spec` only gives `0 ≤ lo`; `Real.pi_gt_three`); `2/π` is
the exact shift of `1/π` (`shift_liftVal₀`, `inv_mul_eq_div`).  The generic `tendsto_divEps` and
`rounds_of_bracket` moved from `Equiv/Ln10Bracket` to `Equiv/LogBaseFloatBracket` (next to
`divEps`) so that bracket files need not import the `ln` machinery.  Tests: correctly rounded
values at 1, 2, 3, 53, 100 bits in nearest/floor/ceiling, precision `0`, the shift relation,
53-bit decimal strings.

## Constants `√π`, `1/√π`, `2/√π`, `1/√τ` (DONE 2026-10-25, fuel-free)

User request (and the user's suggestion to use `rsqrt`).  `AzBigExpFloat/SqrtPiBracket.lean` +
`Equiv/`; drivers `sqrtPi`, `oneDivSqrtPi`, `twoDivSqrtPi`, `oneDivSqrtTau` (+ `…PrecRound`) in
`PiConstants.lean` (+ `Equiv/`, `Tests/`).  **No fuel needed**: a rational `√π` would make
`π = (√π)²` rational (`irrational_sqrt_of_irrational`), likewise `√(2π)`; the reciprocals by
`.inv`.  No transcendence of `π` is used.  **Brackets**: generic `sqrtBracket` (square roots of
the ends with `sqrtFloor_err`/`sqrtCeiling_err`) and `rsqrtBracket` (reciprocal square roots of
the swapped ends with the new `rsqrtFloor_err`/`rsqrtCeiling_err`, derived from
`rsqrtPrecRound_eq_liftVal` + `Spec.rsqrt_coe`), both for a bracket with lower end `≥ 2`
(`piBracket2` = the `π` bracket clamped at `2`): widths `(hi − lo)/2 + 4 hi 2^(−w)` and
`(hi − lo)/4 + 4 · 2^(−w)` (`sqrt_facts`: `7/5 ≤ √lo`, `√hi − √lo ≤ (hi − lo)/2` from
`(√hi − √lo)(√hi + √lo − 2) ≥ 0`, `√lo √hi ≥ 2`).  `1/√π = rsqrtBracket (piBracket2 w)`,
`1/√τ = rsqrtBracket` of the bracket shifted by one bit, `2/√π` = shift of `1/√π`.  Gotchas:
`√lo ≥ 1` is not enough for `⌊√lo⌋ ≥ 1` (use `7/5 ≤ √lo`); `rsqrtBracket_spec` on a shifted
bracket needs `(B := …) (lo := …) (hi := …) (M := …)` pinned; `field_simp` closes
`a⁻¹ − b⁻¹ = (b − a)(a⁻¹ b⁻¹)` without `ring`.  Tests: correctly rounded values at 1, 2, 3, 53,
100 bits in nearest/floor/ceiling (110-digit decimal square roots), precision `0`, the shift
relation, 53-bit decimal strings.

## Precision `0` convention for constants, and the `PiConstants` rename (2026-10-25)

User: precision `0` was never meant to be valid.  It is outside every specification
(`roundVal p mode` needs `[NeZero p]`, so all `…_eq_liftVal`/`…_eq_liftVal₀` theorems assume
`p ≠ 0`); the drivers only need a total answer.  The functions of an argument always returned
`(nan, .eq)`, while the constants `pi`, `ln2`, `log2E` (and, following them, all constants added
today) returned `(zero, .lt)`.  Now every constant returns `(nan, .eq)` too; no proof changes.
`PiMultiples.lean` (+ `Equiv/`, `Tests/`) renamed to `PiConstants.lean`, since it holds the
reciprocals and square roots of `π` as well.

## Pending irrationality proofs (ledger, 2026-10-25)

> **Resolved since (2026-11-19).**  `e^π`, `e^(π √163)`, `2^√2` — the Gelfond–Schneider theorem
> for a quadratic exponent and rational values is proven (`Theory/Transcendental/GelfondSchneider.lean`,
> about 1000 lines, not the 5–8k estimated below: the three constants only need a quadratic
> integer exponent and rational values, so the algebraic number theory reduces to the norm of
> `ℤ[β]`).  Gauss's constant, the lemniscate constant, `Γ(1/4)`, `Γ(1/3)` — irrational by
> Chudnovsky's theorem (`Azurite/Chudnovsky`).  All seven Ziv loops have termination
> certificates and unconditional specifications; see "The specification of the fuel-bound
> functions, second round" at the end of the Γ arc.  **Still open**: the general AGM (the
> transcendence of `AGM(a, b)` for distinct positive algebraic arguments) and Euler's `γ`
> (irrationality is an open problem).

A `…PrecRound` is fuel-free (`zivLoopCertified`, specification `= liftVal …`) only when its
value is proven irrational, since a rounding boundary at precision `p` is a dyadic rational.
The remaining fuel-based loops, with specification "correctly rounded or `NaN`":

- **`e^π`** (`gelfondPrecRound`, `AzBigExpFloat/Gelfond.lean`): needs Gelfond's theorem (1929) or
  Gelfond–Schneider.  Not in Mathlib; Lindemann–Weierstrass does not apply since `π` is not
  algebraic.  Estimate: the general theorem is comparable to the Lindemann formalization
  (5–8k lines: Siegel's lemma is in Mathlib; missing are the size/house of algebraic numbers
  with the Liouville-type lower bound, a Schwarz-lemma estimate for functions with many zeros,
  and the nonvanishing of the auxiliary exponential polynomial); Gelfond's special case for
  `e^π` (interpolation at the Gaussian integers, `e^{π(a+bi)} = ±e^{πa}`) is 3–4k lines but
  shares the hard parts.  A multi-week arc.
- **`e^(π √163)`** (`ramanujanPrecRound`, `AzBigExpFloat/Ramanujan.lean`): the same theorem
  (Gelfond–Schneider).  `Theory/Transcendental/Ramanujan.lean` proves it is not an integer, which is
  weaker than irrationality.
- **`2^√2`** (`gelfondSchneiderPrecRound`, `AzBigExpFloat/GelfondSchneider.lean`, 2026-10-26): the
  Gelfond–Schneider theorem itself (`α = 2`, `β = √2`); the same missing formalization.
- **AGM values** (`agmPrecRound`, `agmRatPrecRound`, `agmFloatRatPrecRound`), hence
  **Gauss's constant** and the **lemniscate constant**: need the transcendence of `AGM(a, b)`
  for distinct algebraic `a, b` (Masser–Wüstholz period transcendence; Chudnovsky in the CM
  case; Schneider's `K(k)` or Wolfart's hypergeometric values as weaker forms).  Far out of
  reach; a long-term theory arc.

When a theorem lands, the swap is local: `zivLoop … fuel` →
`zivLoopCertified` with an `…Approx_isSome_exists` certificate from
`exists_isSome_of_irrational_threshold`, and `…_eq_or` → `…_eq_liftVal₀`; brackets and width
functions are unchanged.

## Gelfond's constant `e^π` (DONE 2026-10-25, fuel-based)

User request.  `AzBigExpFloat/Gelfond.lean`, `Equiv/Gelfond.lean`, `Tests/Gelfond.lean`.
`gelfondBracket w`: `expBracketAt` at the lower end `lo` of `piBracket w` (a strict lower end,
since `lo < π`), upper end `b + ⌈b · (2 ⌈hi − lo⌉)⌉` from `exp π ≤ exp lo · (1 + 2 (π − lo))`
(`exp_le_exp_mul_one_add`, `π − lo ≤ piEps w ≤ 1/16` by `piEps_le`).  The loop is `zivLoop` with
fuel `gelfondFuel p = zivFuel (16 (p + 64))` (as the AGM), specification
`gelfondPrecRound_eq_or`: correctly rounded or `(nan, .eq)`.  No width bound was proven (not
needed for the fuel version); it would be `expEps π w + O(exp π · piEps w)` when a certificate
becomes available (Gelfond's theorem — see the pending-irrationality ledger above).  Tests:
1, 2, 3, 53, 100 bits in nearest/floor/ceiling (120-digit reference), precision `0`, agreement
with `exp (pi 300)` at 100 bits, the 53-bit decimal string.

## `phi` on the certified Ziv loop (2026-10-25)

User: the bespoke `phi` is not faster than computing `(1 + √5)/2` — it *is* that computation
(one `sqrtPrecRound` of `5` per level, `truncError` for the next float up, exact halving, one
`addPrecRound` at the target precision per end); only the termination proof was bespoke
(`phiApprox_possible`: an explicit distance `≥ 2^(−2p−4)` to every boundary, with `zivLoop` and
fuel).  Replaced by `zivLoopCertified` with `phiApprox_isSome_exists` from
`exists_isSome_of_irrational_threshold`, `irrational_phi` (`irrational_sqrt5.ratCast_add` and
`.div_natCast`) and the width `2^(1 − w)` (`phiApprox_encloses`); the driver moved to
`AzBigExpFloat/Phi.lean` (+ `Equiv/Phi.lean`) since it needs the certificate from `Equiv/Constants`;
`(nan, .eq)` at precision `0`.  `phiApprox` and its spec stay in `Constants`.

## Ramanujan's constant `e^(π √163)` (DONE 2026-10-25, fuel-based) and its near-integrality

User request.  `AzBigExpFloat/Ramanujan.lean`, `Equiv/Ramanujan.lean`, `Tests/Ramanujan.lean`.
`expOfBracket X w` factored out of `Gelfond.lean` (the exponential of a bracket of width `≤ 1`,
`expOfBracket_spec`); `piSqrt163Bracket w` multiplies the `π` bracket by `sqrtBracket` at the
exact float `163` with directed rounding (width `≤ 1` from `piEps_le`, `√163 < 13`,
`π < 3.15` — `π < 4` is too weak once the bracket width is added); `ramanujanBracket =
expOfBracket (piSqrt163Bracket w) w`; `zivLoop` with fuel, spec `ramanujanPrecRound_eq_or`
(irrationality = Gelfond–Schneider, pending).  The constant is `640320³ + 744 − 7.5·10^(−13)`,
so the Ziv loop's first level fails below precision about 100 and the loop doubles; tests at
60 bits check that the nearest value is the integer itself, from above.

**Near-integrality (user request), `Theory/Transcendental/Ramanujan.lean`**: certified enclosure
`N − 10^(−12) < e^(π √163) < N`, `N = 262537412640768744`, hence `ramanujan_not_integer`,
`floor_ramanujan`, `ramanujan_near_integer`.  Recipe (reusable for other constants):
(1) `π` to 35 digits with Mathlib's `pi_lower_bound [...]`/`pi_upper_bound [...]`: witnesses
`r_i = ⌈√(2 + r_{i−1})⌉` (resp. `⌊…⌋`) at 80 digits for 60 iterations (error `1/4^n`), written
as `k/10^80` so that lines stay under 100 columns; the final checks `r_n ≤ 2 − (a/2^(n+1))²`
and `2 − ((a − 4^(−n))/2^(n+1))² ≤ r_n` need the witness precision `P` with
`2π (π − a)/4^(n+1) ≥ 1.34 · 10^(−P)` (Python cross-checks everything with `Fraction` before
emitting); the tactics take seconds.  (2) `√163` by `Real.lt_sqrt`/`Real.sqrt_lt'`.
(3) `x = π√163 ∈ (64 yₗ, 64 yᵤ)` with 45-digit `y ≤ 1`; `exp (64 y) = exp y ^ 64`
(`Real.exp_nat_mul`); `exp y` enclosed by `Real.sum_le_exp_of_nonneg` and `Real.exp_bound'`
with 40 terms, the sums evaluated by `norm_num [Finset.sum_range_succ, Nat.factorial]`, rounded
to 45 digits (`expLo`, `expHi`) before `pow_le_pow_left₀ … 64`; the final comparisons by
`norm_num` (64th powers of 46-digit rationals are fine).  Name the rationals as
`noncomputable def`s and `unfold` them in the `norm_num` calls.  Gotcha: Python `Fraction`
reduces denominators — emit explicit integer numerators over `10^k`, never `.numerator`.
No transcendence shortcut exists for "not an integer"; the "why" (the `j`-invariant) is not
formalized.

## Proofs that compute: kernel evaluation of Azurite (2026-10-26)

User: Azurite's purpose is to enable such proofs without trusting GMP's multi-limb algorithms;
kernel-checking limb code only exercises the kernel's `Nat` on `≤ 2`-word operands, while
`norm_num` certificates over 4000-digit rationals (the first `Theory/Transcendental/Ramanujan`) do
not.  **Measurements** (`decide +kernel`; plain `decide` stops at `Nat.beq` in `Meta.whnf`):
2-limb add and 2/4/8/16-limb mul, 4/8-limb div: 2–6 s each including imports; `piBracket 80`:
20 s, `piBracket 200`: 22 s; `sqrtPrecRound two 100`: 8 s; `expBracket one 200`: 10 s; the AGM
and Gauss brackets at 84 bits: 4–5 s.  **Blockers**: (1) `zivLoopCertified` (well-founded
recursion) cannot reduce — for concrete evaluation the fuel `zivLoop` + `…_eq_or` is exactly as
good (the kernel also decides the result is not `NaN`); (2) the structural `DecidableEq AzBigExpFloat`
in `roundingPossible` between the two bracket ends: `> 300 s` even at 21 bits (while
`partialCompare` on the same ends takes 6 s and equality of cheap equal floats is fine) — the
derived `isTrue` branches carry `Eq.rec` casts whose reduction makes the kernel unify the two
unevaluated computations symbolically.  **Fixed**: `roundingPossible` now compares the two
`(p + 1)`-bit floors with the Boolean `eqIEEE` (proofs via `eqIEEE_iff`); afterwards
`gaussConstantPrecRound 20`: 4 s (was `> 900 s`), a fuel `π` loop at 20 bits: 7 s.  Rule for
kernel-evaluable code: never decide `=` between computed structures; use Bool comparisons
(`eqIEEE`, `partialCompare`, `Nat`/`Bool` projections).  **Result**:
`Theory/Transcendental/Ramanujan.lean` rewritten to evaluate `ramanujanPrecRound 110` in both modes in
the kernel (≈ 4 min each) and derive the enclosure from the specification — the `π`-digit
certificates and the big `norm_num` sums are gone.  Also: run `lake env lean` only from the
project root (running from elsewhere made elan download a stray toolchain, since deleted).

## Continuation notes: proofs by kernel evaluation (2026-10-26)

Where to pick this up:
1. **Helpers**: `ratData r` + `toVal_of_ratData` (now local to `Theory/Transcendental/Ramanujan`) belong
   in `AzBigExpFloat/Equiv/`, with a lemma pair "`ratData (f p .Floor) = some (true, n, d)` and
   `f p .Floor = roundVal p .Floor (some x)` give `n/d ≤ x`" (and the ceiling twin), so that a
   concrete enclosure is three lines: two `decide +kernel`, one `linarith`.
2. **Certified loops in the kernel**: `zivLoopCertified` cannot reduce.  Either prove
   `zivLoop approx p mode fuel w₀ ≠ (nan, .eq) → zivLoop … = zivLoopCertified … h` (both equal
   `roundVal p mode (some v)` by the two correctness theorems — a two-line lemma once stated with
   the bracket hypothesis), and evaluate the fuel loop in proofs, or give every certified driver a
   `…PrecRoundFuel` twin.  The former needs no new definitions.
3. **Kernel-facing rules** (found the hard way): no well-founded recursion on the evaluation path;
   never decide `=` between computed structures (`eqIEEE`/`partialCompare`/`Nat` projections
   instead); `decide +kernel`, not `decide`; `set_option maxRecDepth`.  Audit the remaining
   drivers for `DecidableEq`-on-computed-values uses (grep `if .* = .* then` in `AzBigExpFloat/`).
4. **Timings on a quiet machine**: the 54 s vs 8 min spread for the two 110-bit roundings was
   machine load; measure cost per bit (`w = 100 … 1000`) for `piBracket`, `expBracket`,
   `sqrtPrecRound`, `divPrecRound` to know what precision a proof can afford.
5. **Reflection as a tactic**: the pattern reify → soundness theorem → `decide +kernel` is the
   skeleton of any Azurite-powered tactic (see the QE note below).

## Towards a quantifier-elimination tactic (vision note, 2026-10-26)

User question: once polynomial arithmetic is beefed up, BPR is finished and QE is implemented,
can a tactic prove formulas about polynomials by executing Azurite's QE?  Assessment: yes in
principle, as **proof by reflection**: (a) a deep embedding of first-order formulas over ordered
fields (the `AzFormula/` layer), (b) a semantics `eval φ ρ : Prop` over `ℝ` (or any RCF),
(c) an executable `qe : Formula → Formula` (BPR Ch. 11 cylindrical decomposition or the Ch. 13/14
algorithms, structural recursion only), (d) the soundness theorem `eval (qe φ) ρ ↔ eval φ ρ`
(this is the formalization target of the BPR arc; the abstract Tarski–Seidenberg/QE theorems of
Ch. 2 are done, the executable versions are the remaining work), (e) a tactic that reifies the
goal (`Qq`-style, as `linarith`/`polyrith` do), rewrites by soundness and closes the
quantifier-free result by `decide +kernel`.  Requirements that this investigation established:
the whole executable path must be kernel-reducible (fuel/structural recursion, Bool tests, no
`DecidableEq` on computed polynomials — compare coefficient lists by `Nat`/`Int` projections).
Risks: QE is doubly exponential (CAD) or singly exponential in the number of variables with
large constants (BPR's algorithms are designed for complexity bounds, not practice); in the
kernel expect `10²–10³×` slower than compiled, so the tactic will handle small instances
(univariate and bivariate, low degree, few quantifier alternations) — which is what a tactic is
typically asked for.  `native_decide` could be a user-selectable fast path for larger instances
at the cost of the trust goal.  Precedents: Coq's `micromega` (certificates), Isabelle's
reflective QE for linear arithmetic (Ferrante–Rackoff, Nipkow), Cohen–Mahboubi's formalized but
non-executable Tarski QE in Coq; none executes a full real QE in a kernel at useful sizes, so this
would be new.  Cheaper companions worth having first: a Positivstellensatz/sum-of-squares
certificate checker for universal positivity goals, and root isolation (Sturm/Descartes, already
in the signed-subresultant arc) for univariate existence/counting goals.
User (2026-10-26): the doubly-exponential bound is the worst case only; the planned QE will be
an elaborate algorithm dispatching to much better special cases (linear, convex, semidefinite
programming) and probably novel optimization techniques.  Design implication for the
reflective tactic: one semantics `eval`, one soundness interface per sub-procedure
(`eval (proc φ) ρ ↔ eval φ ρ`, or a certificate checker `check c φ = true → eval φ ρ` for the
optimization-based cases, where the certificate may be found by untrusted compiled search and
only checked in the kernel), composed by a dispatcher whose own soundness is trivial.


## `2^x` for `AzBigExpFloat` (DONE 2026-10-26, fuel-free)

User: continue matching Malachite's exp/pow functions.  `AzBigExpFloat/Pow2Bracket.lean` + `Equiv/`,
`AzBigExpFloat/Pow2.lean` + `Equiv/` + `Tests/`.  `2^x = exp (x ln 2)`: `ln2MulBracket x e w` = `|x|`
times the ends of `ln2Bracket` at `expWork e w = w + 16 + max(e, 0)` (`mulFloor_err`/
`mulCeiling_err` on the nonnegative products, ends swapped and negated for `x < 0`), width
`≤ 12 |x| 2^(−W) ≤ 2^(−w)` (the `E · (1/2)^emax = 1` trick of `expReduce_spec`; the lower end
of the `ln 2` bracket `≥ 1/5` and `(1/2)^W ≤ 1/64` give `0 ≤ lo₂`, `hi₂ ≤ 1`); then
`expOfBracket`, now in `ExpApprox` with the new width bound `expOfBracket_spec_width`
(`expOfBracketEps v δ w = expEps v w + exp v (24 δ + 2^(−w)/4)`, from `b ≤ 3 exp lo`,
`corr ≤ 8 δ b`, `hi' ≤ (b + corr)(1 + 2^(−w)/128)`).  **Exact case**: `isInteger x` →
`setPrecRound (powerOf2 (truncToAzInt x)) p mode` (`truncToAzInt_of_isInteger`:
`|k − n| < 1` for integers forces `k = n`, `Int.abs_lt_one_iff`).  **Irrationality**
(`irrational_two_rpow_of_dyadic`): for `x = N/2^J` not an integer, `f = fract x ∈ (0, 1)` with
`f = (N % 2^J)/2^J` (`Int.fract_div_intCast_eq_div_intCast_mod`), `(2^f)^(2^J) = 2^(N % 2^J)`
an integer and `1 < 2^f < 2`, so `2^f` is irrational by `irrational_nrt_of_notint_nrt`, and
`2^x = (2^⌊x⌋ : ℚ) · 2^f` (`Real.rpow_add`, `rpow_intCast`, `Rat.cast_zpow`, `.ratCast_mul`);
`exists_dyadic_of_finiteVal` gives `N`, `J = size m + |e|`.  Spec `Spec.pow2`
(`rpow`), `pow2PrecRound_eq_liftVal`.  Tests: specials, exact powers at precision 1 (`2^100`,
`2^(−100)`), `2^(1/2)` against `sqrt2PrecRound` in three modes, seven dyadic arguments at 150
bits against 120-digit references, directed modes, agreement with `exp (x · ln2 300)`.

## `2^q` for a rational `q` (DONE 2026-10-26, fuel-free)

User: the `AzRat → AzBigExpFloat` variant of `2^x`.  `AzBigExpFloat/Pow2Rat.lean` + `Equiv/` + `Tests/`,
with the bracket in `Pow2Bracket`: `ln2MulRatBracket q w` = the floats below and above `|q|`
(`ofAzRatRound q.abs W .Floor/.Ceiling`, relative error `≤ 2 · 2^(−W)`) times the ends of
`ln2Bracket W` at `W = w + 16 + size (num q)`, ends swapped and negated for `sign q = false`
(then `num q ≠ 0` by `zero_sign`, so `q < 0`).  Width `b hi − a lo = b (hi − lo) + (b − a) lo
≤ 2 |q| · 8 δ + 4 |q| δ ≤ 20 |q| 2^(−W) ≤ 2^(−w)` by `|q| < 2^(size (num q))` (`abs_toRat_lt`)
and the `2^s · (1/2)^s = 1` trick.  Then `expOfBracket` as for `2^x`, so the same `pow2Eps`.
**Exact case**: `den q = 1` → `setPrecRound (powerOf2 (AzInt.mkNorm (sign q) (num q))) p mode`
(`toInt_mkNorm`, `toRat_cast_eq` with the denominator `1`, `Real.rpow_intCast`).
**Irrationality**: `irrational_two_rpow_of_dyadic` generalized to `irrational_two_rpow_of_rat`
(`x · D = N`, `0 < D`, same proof with `D` for `2^J`; the dyadic lemma is now its instance),
and `irrational_two_rpow_toRat`: a rational `2^q` with `den q ≠ 1` would make `q` an integer
(`Rat.den_intCast`, `(toRat q).den = (den q).toNat` by `rfl`).  Spec `pow2RatPrecRound_eq`
(`= roundVal p mode (Spec.pow2 (toRat q))`, `p ≠ 0`; `(nan, .eq)` at `p = 0`).  Tests: exact
powers (`2^0`, `2^10`, `2^(−3)` at precision 1, `2^(±100)`), agreement with `pow2PrecRound` on
dyadics and with `sqrt2PrecRound` at `1/2`, `2^(1/3)`, `2^(10/3)`, `2^(−1/3)`, `2^(1/10)`,
`2^(22/7)`, `2^(123.456)` at 150 bits against 120-digit references, directed modes.

## `2^x − 1` for `AzBigExpFloat` (DONE 2026-10-26, fuel-free)

User: `x ↦ 2^x − 1`.  `AzBigExpFloat/Pow2M1.lean` + `Equiv/` + `Tests/`, bracket in `Pow2Bracket`.
`expM1OfBracket X e w` is the `exp v − 1` analogue of `expOfBracket`: `expM1Bracket` at the lower
end `lo` of a bracket `[lo, hi]` of `v` (with `|lo| < 2^e`, so its own tiny path and compensation
`max(−e, 0)` apply) gives `[a, b] ∋ exp lo − 1`; the upper end is `b + ⌈E · 2d⌉` with
`E = ⌈b + 1⌉ ≥ exp lo` and `d = ⌈hi − lo⌉`, since `exp v − 1 ≤ (exp lo − 1) + 2 exp lo (v − lo)`.
`pow2M1Bracket x e w = expM1OfBracket (ln2MulBracket x e (w + max(−e, 0))) e w`: the bracket of
`x ln 2` is computed at the compensated precision so that its width `δ ≤ 2^(−w−c) ≤ 2^(−64) 2^e`
(`half_pow_comp_le`) is a `2^(−w)` fraction of `|x ln 2|` (`2^e ≤ 2 |x|`,
`two_zpow_le_two_mul_abs_finiteVal`); this gives `|lo| < 2^e` and `|lo| ≤ 2 |x ln 2|`, the
hypotheses of `expM1Bracket_spec` and `expM1Eps_le`.  Width (`expM1OfBracket_width`, pure real
arithmetic): `≤ 2 D + (33 exp lo + |exp lo − 1|) u` with `D = expM1Eps lo c w`, `u = 2^(−w)`,
hence `≤ expM1RatEps (x ln 2) c w` (the existing `3 ×` bound of the rational `exp q − 1`), reused
as `pow2M1Eps`.  **Exact case**: `isInteger x` → `subPrecRound (powerOf2 (truncToAzInt x)) one`
(`subPrecRound_eq_liftVal₂`, `Spec.sub` unfolded to `Spec.add_coe_coe`).  **Irrationality**:
`irrational_two_rpow_sub_one_finiteVal` from the dyadic `2^x` lemma and `.sub_intCast 1`.  Spec
`Spec.pow2M1`, `pow2M1PrecRound_eq_liftVal`.  Tests: specials, exact `2^n − 1` (precision 1,
`2^100 − 1` at 150 and 10 bits, `2^(−100) − 1` rounding to `−1` from above), `√2 − 1`, eleven
arguments at 150 bits against 200-digit references including `±2^(−30)` and `±2^(−200)` (the
tiny path: `2^(±2^(−200)) − 1 ≈ ±ln 2 · 2^(−200)`, checked against `tiny × ln2`), directed modes.

## `2^q − 1` for a rational `q` (DONE 2026-10-26, fuel-free)

User: the `AzRat → AzBigExpFloat` variant of `2^x − 1`.  `AzBigExpFloat/Pow2M1Rat.lean` + `Equiv/` +
`Tests/`, bracket in `Pow2Bracket`.  The float proof was first factored into the generic
`expM1OfBracket_spec`: for any bracket `X` of `x ln 2` of width `≤ 2^(−w−c)`, `c = expM1Comp e`,
with `2^(e−1) ≤ |x| < 2^e`, `expM1OfBracket X e w` encloses `exp (x ln 2) − 1` with width
`≤ expM1RatEps (x ln 2) c w`; `pow2M1Bracket_spec` is now five lines.  The rational bracket
`pow2M1RatBracket q w = expM1OfBracket (ln2MulRatBracket q (w + c)) e w` at the exponent
`e = pow2M1RatExp q = ⌊log₂ |q|⌋ + 1` (`AzRat.floorLogBaseAbs`; `pow2M1RatExp_bounds` from
`Int.zpow_log_le_self`/`Int.lt_zpow_succ_log_self`), so the same generic lemma applies with
`ln2MulRatBracket_spec`.  Driver: `num q = 0 → (zero, .eq)`; `den q = 1 →
subPrecRound (powerOf2 (AzInt.mkNorm (sign q) (num q))) one` (`toInt_mkNorm`); otherwise the
certified loop (`irrational_two_rpow_sub_one_toRat` from `irrational_two_rpow_toRat`).  Spec
`pow2M1RatPrecRound_eq` (`= roundVal p mode (Spec.pow2M1 (toRat q))`, `p ≠ 0`).  Tests: zero,
exact `2^n − 1`, agreement with `pow2M1PrecRound` on six dyadics, ten non-dyadic arguments at 150
bits against 200-digit references including `±10^(−6)` and `±10^(−60)` (the compensation at
`e = −199`), directed modes.

## The Gelfond–Schneider constant `2^√2` (DONE 2026-10-26, fuel-based)

User: add `2^√2`.  `AzBigExpFloat/GelfondSchneider.lean` + `Equiv/` + `Tests/`.  `sqrt2Ln2Bracket w`
= `[⌊√2⌋_w · lo₂, ⌈√2⌉_w · hi₂]` with `[lo₂, hi₂] = ln2Bracket w` (`sqrtFloor_err`/
`sqrtCeiling_err` at `two`, `mulFloor_err`/`mulCeiling_err`), and `gelfondSchneiderBracket =
expOfBracket` of it, as for `e^π`.  The fuel-based pattern needs only a strict enclosure of
width `≤ 1` (`expOfBracket_spec`): the lower end is strict because the float below `√2` is a
rational (`exists_rat_of_toVal`) and `√2` is irrational (`irrational_sqrt_two`); the width bound
uses `7/5 < √2 < 3/2`, `ln 2` within `10^(−9)`, and `2^(−w) ≤ 10^(−18)`, giving ends in
`[0.88, 1.13]`.  Spec `gelfondSchneiderPrecRound_eq_or` (`= liftVal₀ (some (2^√2))` or
`(nan, .eq)`) through `two_rpow_eq_exp` and `zivLoop_eq_of_ne_nan_threshold`.  Irrationality
pending: the Gelfond–Schneider theorem itself (ledger entry added).  Tests: 1, 2, 3, 53, 100
bits in three modes against a 130-digit evaluation, agreement with `pow2 (sqrt2 300)`, decimal
string.

## `u^x` for a natural base `u` (DONE 2026-10-26, fuel-free)

User: `(u, x) ↦ u^x` for a `UInt64` base and a float exponent.  `AzBigExpFloat/PowBaseBracket.lean`
+ `Equiv/`, `AzBigExpFloat/PowBase.lean` + `Equiv/` + `Tests/`.  `u^x = exp (x ln u)`:
`lnBaseMulBracket x e u w` = `|x|` times the ends of `lnBaseBracket u` (the `ln b` bracket of
the log family, lower end `≥ 1/2`) at `expWork e w = w + 16 + max(e, 0)` bits, signs by
swapping and negating (`absMulBracket`, `mulBracketSigned`), then `expOfBracket`.
**Width**: `|x| (d − c) ≤ |x| lnEps eb W ≤ lnEps (|eb| + 16 + max(e, 0)) w / 2^16` — the
polynomial of `lnEps` at `W` equals the one at `w` with the enlarged exponent argument and the
`|x| ≤ 2^max(e, 0)` factor cancels against `(1/2)^max(e, 0)` (the `E · (1/2)^emax = 1` trick);
the roundings add `≤ 2^(−w)` (`ln u < 45` for 64-bit `u`).  `expOfBracket_spec_width` needs the
bracket width `≤ 1`, and `lnEps` grows polynomially in the exponents, so the Ziv loop starts at
`powBaseStart e u p = p + 64 + powBaseW₀ e u`, `powBaseW₀ = 128 + max(e, 0) + |eb|`:
`mulLnEps_le_one` from `2^46 w^5 ≤ 2^w` for `w ≥ 128` (`two_pow_46_mul_pow5_le`, induction).
**Exact detection** (`powBaseExact?`): with `u = r^s` (`maxRootBase`, `r` primitive),
`u^x = r^(s x)`; `s x` is computed exactly in `AzRat` (`toAzRat?` of `x` times `s`), and an
integer `n` gives `r^n` (`AzNat.pow`, one `setPrecRound`, or `divPrecRound one (r^|n|)` for
`n < 0`).  **Irrationality** otherwise (`irrational_rpow_of_rat_of_not_pow`): for `y = N/D` not
an integer, `f = fract y ∈ (0, 1)`, `(r^f)^D = r^N'` with `N' = N mod D ∈ (0, D)`; if `r^f` were
an integer `M` then `M^D = r^N'`, and dividing the exponents by their gcd gives
`M^D' = r^N''` with coprime `D' ≥ 2`, so `r` is a `D'`-th power
(`Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow`), contradicting `maxRootBase_not_pow`;
hence `r^f` is irrational (`irrational_nrt_of_notint_nrt`) and so is `r^y = r^⌊y⌋ · r^f`.  The
dyadic `s x` comes from `exists_dyadic_of_finiteVal`.  **Spec** `Spec.powBase u`: `0^a = +∞`
for `a < 0` (Mathlib's `rpow` has `0^a = 0` there), `0^0 = 1`, `1^a = 1`, `1^(±∞) = 1`
(MPFR, changed 2026-11-10; was undefined), `u^(±∞)` by continuity; `Spec.powBaseOpt` adds
`1^NaN = 1`; `powBasePrecRound_eq` (`roundVal p mode (Spec.powBaseOpt u x)`), and
`powBasePrecRound_eq_liftVal` for `u ≠ 1`.  Tests: specials, nine exact rational
powers (`4^(3/2) = 8`, `16^(−3/4) = 1/8`, `3^(±40)` at 20 bits, …), agreement with `2^x` and
`√u` (`u = 3`, `2^64 − 1`), eleven irrational powers at 150 bits against 200-digit references
(`3^(201/2)`, `6^(−201/4)`, `(2^64 − 1)^(1/4)`, …), directed modes.

## `u^q` for a natural base and a rational `q` (DONE 2026-10-26, fuel-free)

User: the `AzRat`-exponent variant of `u^x`.  `AzBigExpFloat/PowBaseRat.lean` + `Equiv/` + `Tests/`,
brackets in `PowBaseBracket`.  `lnBaseMulRatBracket q u w` = the floats `a ≤ |q| ≤ b` at
`W = w + 16 + size (num q)` bits (`ofAzRatRound q.abs`, relative error `≤ 2^(1−W)`) times the
ends `c ≤ ln u ≤ d` of `lnBaseBracket u W`, directed products, swapped and negated for
`q < 0`; then `expOfBracket`.  Width: `b d − a c = b (d − c) + (b − a) c ≤ 2|q| lnEps eb W +
180 |q| 2^(−W)`, the roundings `≤ 2 b d 2^(−W) + 2 a c 2^(−W)` with `d ≤ 45 + lnEps eb W`; the
`|q| < 2^size` factor cancels against `(1/2)^size` as in the float version, so the bound is the
same `mulLnEps (size (num q)) eb w` and `powBaseRatW₀ q u = 128 + size (num q) + |eb|` starts
the loop where it is below `1`.  **Exact detection** (`powBaseRatExact?`): `s q` in `AzRat`
with `den = 1` gives `r^n`; this covers `q = 0` (`r^0 = 1`) and the integers, so the driver has
no separate zero case for `u ≥ 2`.  **Irrationality**: `irrational_rpow_of_rat_of_not_pow` at
`D = den (s q)`, `N = ±num (s q)` (`toRat_cast_eq`), non-integer from `den ≠ 1`
(`Rat.den_intCast`).  Driver specials: `0^q = 0` for `q > 0`, `+∞` for `q < 0`, `0^0 = 1`,
`1^q = 1`.  Spec `powBaseRatPrecRound_eq` (`= roundVal p mode (Spec.powBase u (toRat q))`).
Tests: specials, exact powers (`8^(−2/3) = 1/4`, `27^(4/3) = 81`, `1000^(±1/3)`, `1024^(1/10)`,
`1024^(1/11)` not exact, `3^(±40)` at 20 bits), agreement with `powBasePrecRound` on dyadics and
with `pow2RatPrecRound` for `u = 2`, nine irrational powers at 150 bits against 200-digit
references (`(2^64 − 1)^(1/7)`, `6^(301/3)`, `10^(−401/6)`, …), directed modes.

## `u^x − 1` for a natural base `u` (DONE 2026-10-26, fuel-free)

User: `(u, x) ↦ u^x − 1`, `u : UInt64`, `x : AzBigExpFloat`.  `AzBigExpFloat/PowBaseM1.lean` + `Equiv/` +
`Tests/`, bracket in `PowBaseBracket`.  Design: `expM1OfBracket` on the bracket of `x ln u`.
Two obstacles versus `2^x − 1`: (1) `expM1OfBracket_spec` was specific to `x ln 2` (it derived
`|lo| < 2^e` and `|lo| ≤ 2|v|` from `ln 2 < 1`), and `ln u < 45` can exceed `2^e`; (2) its
bracket width had to be `≤ 2^(−w−c)`, while `lnBaseMulBracket` only gives `mulLnEps` (the
polynomial `lnEps`).  **Refactor**: `expM1OfBracket_width` now takes any `δ ≤ 1/64` (width
`≤ 2D + 32 exp lo · δ + |exp lo − 1| u`), and the generic `expM1OfBracket_spec_of_bounds` takes
the two bounds on `lo` and a width `δ ≤ 1/64` as hypotheses, giving width
`(2/3) expM1RatEps v c w + (|exp v − 1| + exp v) 2^(−w) + 32 exp v · δ` (`expM1RatEps_slack`
absorbs the middle term into the first); the old `expM1OfBracket_spec` is now a corollary, so
`pow2M1`/`pow2M1Rat` are unchanged.  **`u^x − 1`**: the exponent of `x ln u` is `e + 6`
(`powBaseM1Exp`, `45 < 64`); the `x ln u` bracket is computed at `w + max(−e − 6, 0)` bits; its
width is `≤ 2^e / 4` from `136 + |e| + |eb|` bits (`mulLnEps_comp_le`: `(1/2)^c ≤ 64 · 2^e`,
`c + max(e, 0) ≤ |e|`, `2^53 w^5 + 2^8 ≤ 2^w`), which gives `|lo| < 64 · 2^e` and
`|lo| ≤ 2|v|` (`|v| ≥ 0.69 |x| ≥ 2^e / 4`); the loop starts at `powBaseM1Start`.  The start
precisions of `powBase`/`powBaseRat` moved from `128` to `136` (`two_pow_54_mul_pow5_le`,
`mulLnEps_le_inv256`).  Eps `powBaseM1Eps e eb c v w = expM1RatEps v c w + 32 exp v ·
mulLnEps e eb (w + c)` (`tendsto` through `Filter.tendsto_add_atTop_nat`).  **Exact case**:
`r^n − 1` by `subPrecRound (ofAzNat (r^n)) one`, or `divPrecRound (ofAzInt (1 − r^|n|))
(ofAzNat (r^|n|))` for `n < 0`.  Spec `Spec.powBaseM1 u = (Spec.powBase u ·).map (· − 1)`,
`Spec.powBaseM1Opt` (`1^NaN − 1 = 0`), `powBaseM1PrecRound_eq`, and
`powBaseM1PrecRound_eq_liftVal` for `u ≠ 1`.  Tests: specials, seven exact values, agreement with
`pow2M1PrecRound` and with `u^x` at higher precision, eight irrational values at 150 bits
against 200-digit references, the small arguments `10^(±2^(−30)) − 1`, `10^(1/1024) − 1` and
the tiny `10^(±2^(−200)) − 1 ≈ ±ln 10 · 2^(−200)` (checked against `tiny × ln10Bracket`),
directed modes.

## `u^q − 1` for a natural base and a rational `q` (DONE 2026-10-26, fuel-free)

User: the `AzRat`-exponent variant of `u^x − 1`.  `AzBigExpFloat/PowBaseM1Rat.lean` + `Equiv/` +
`Tests/`, bracket in `PowBaseBracket`.  `powBaseM1RatBracket q u w = expM1OfBracket
(lnBaseMulRatBracket q u (w + c)) e' w` with `e' = pow2M1RatExp q + 6` (`2^(e−1) ≤ |q| < 2^e`
for `e = pow2M1RatExp q`, `pow2M1RatExp_bounds`) and `c = expM1Comp e'`.  The width lemma
`mulLnEps_comp_le` was generalized to `mulLnEps_comp_le_of E e eb w B`: the width argument `E`
(here `size (num q)`) and the compensation exponent `e` are separate, with a bound
`B ≥ c + max(E, 0)` and the precision `136 + B + |eb|`; the float version is the instance
`E = e`, `B = |e|` (`expM1Comp_powBaseM1Exp_le`), the rational one `B = |e| + size (num q)`
(`c ≤ |e|`), so `powBaseM1RatW₀ q u = 136 + |e| + size (num q) + |eb|`.  The rest of the
proof is the float one with `lnBaseMulRatBracket_spec`.  Driver: `u = 0` by the sign of `q`
(`negOneRound`), `u = 1` and `q = 0` give `0`, exact powers through `powBaseRatExact?`, else
the certified loop (`irrational_sub_one_of_powBaseRatExact?_none`).  Spec
`powBaseM1RatPrecRound_eq` (`= roundVal p mode (Spec.powBaseM1 u (toRat q))`).  Tests:
specials, exact values (`8^(−2/3) − 1 = −3/4`, `27^(4/3) − 1 = 80`, `1024^(±…/10) − 1`,
`3^(±40) − 1` at 20 bits), agreement with `powBaseM1PrecRound` on dyadics and with
`pow2M1RatPrecRound` for `u = 2`, seven irrational values at 150 bits against 200-digit
references, the small `10^(±10^(−6)) − 1` and tiny `10^(±10^(−60)) − 1`, directed modes.

## `pow10` family and the `exp2 → pow2` rename (DONE 2026-10-26)

User: `pow10`, `pow10Rat`, `pow10M1`, `pow10M1Rat` as the `u = 10` special cases of the
`powBase*` functions, and the `exp2*` functions renamed `pow2*` for consistency.
`AzBigExpFloat/Pow10.lean` + `Equiv/` + `Tests/`: thin wrappers (`pow10PrecRound x p mode =
powBasePrecRound 10 x p mode`, …) whose specifications are the base-`10` instances of the
general ones (`(10 : UInt64).toNat = 10` by `rfl`).  Tests: agreement with the general
functions, exact powers of ten, `10^(1/2) = √10`, `10^(1/3)` and `10^(1/3) − 1` at 150 bits,
specials.  **Rename**: the files `Exp2*.lean` (`Exp2`, `Exp2Bracket`, `Exp2Rat`, `Exp2M1`,
`Exp2M1Rat`, with `Equiv/` and `Tests/`) are now `Pow2*.lean`, and every `exp2…` identifier
(`pow2PrecRound`, `pow2`, `pow2Rat…`, `pow2M1…`, `pow2M1Rat…`, `pow2Bracket`, `pow2Approx`,
`pow2Eps`, `Spec.pow2`, `Spec.pow2M1`, their lemmas) is `pow2…`; the ledger sections above
keep their original titles (`2^x`, …) but the identifiers in them were renamed too.

## `x^n` for an `AzInt` exponent (DONE 2026-10-26)

User: raise an `AzBigExpFloat` to an `AzInt` power.  `AzBigExpFloat/PowInt.lean` + `Equiv/` + `Tests/`.
A finite `x = ±m 2^(e − size m)` (`finiteVal`) has the exact dyadic power
`x^n = (±1)^n m^n 2^((e − size m) n)`, so no Ziv loop: for `n = k ≥ 0` the exact floats `±m^k`
(`ofAzNat (m.pow k)`, negated for `s = false` and odd `k`: `AzNat.isOdd`) and `powerOf2 t`,
`t = (e − size m) · k` in `AzInt`, are multiplied with one rounding (`mulPrecRound`); for
`n < 0` the exact `±2^(−t)` is divided by `m^k` (`divPrecRound`), one rounding.  Proof:
`finiteVal_pow` (`mul_pow`, `zpow_mul`), `sign_pow_eq` (`Odd.neg_one_pow`/`Even.neg_one_pow`),
`abs_isOdd_iff`, the `liftVal₂` specs of `mulPrecRound`/`divPrecRound` with
`Spec.mul_coe_coe`/`Spec.div_coe_coe`, and `σ⁻¹ = σ` for the sign.  Gotcha: `rw [ite_eq_right
(fun h => …)]` with an inferred condition rewrote the *first* `ite` in the goal (the Boolean
`if n.sign` of the definition, under `let`s), silently taking its else branch — pin the
condition with `(c := …)` whenever the proof term does not fix it.  Spec `Spec.powInt n`:
`a^0 = 1`, `0^n = +∞` for `n < 0` (Mathlib's `zpow` gives `0`), `(±∞)^n` by sign and parity,
`NaN` propagates (so `NaN^0 = NaN`); `powIntPrecRound_eq_liftVal`.  Tests: specials, exact
dyadic powers (`(3/2)^10`, `2^(±100)`, `(−1/2)^(−3) = −8`, `3^40` at 20 bits), inexact ones
(`(±3/2)^(−3) = ±8/27`, the 53-bit `x ≈ 1/3` to the powers `5` and `−7` against exact
rationals), directed modes and comparison results.

## Cube root (DONE 2026-10-26)

User: cube root for `AzBigExpFloat` (towards the Airy functions, which need `∛`).  `AzBigExpFloat/Cbrt.lean`
+ `Equiv/` + `Tests/`, plus `Equiv/NegRound.lean`.  **Algorithm**: the cube-root analogue of
`sqrtCore` (MCA §3.5, FPSqrt), no Ziv loop: `x = n · 2^(e − q)`, `e − q = t + 3w` with
`t = 3p − q − δ`, `δ = (−e) mod 3` (`AzInt` `%`, `Int.emod`), so `M = n · 2^t ∈ [2^(3p−3), 2^(3p))`
and `c = ⌊∛⌊M⌋⌋` (`AzNat.rootInt M 3`) has `p` bits; exact iff `c³ = ⌊M⌋` and no bits were
shifted out; the midpoint test is `n · 2^(t+3)` vs `(2c + 1)³` (`compareScaled`);
`roundFromFloor`, `normalizeCarry` at exponent `w + p`, `w = (e − 3p + δ) / 3` (exact).
**Negative inputs**: `∛(−x) = −∛x`; the core runs on the magnitude with the *negated mode*
(`RoundingMode.neg`, `Floor ↔ Ceiling`) and the result is negated with the comparison swapped.
This needed the float-level `roundVal_neg` (new `Equiv/NegRound.lean`): `roundVal p mode (−v)
= (−(roundVal p (−mode) v).1, (…).2.swap)`, from `RoundingTarget.round_neg` on the symmetric
`floatSet p` (already an instance of `SymmetricRoundingTarget`), `precision?_neg`,
`toVal_injective`; `compare_neg_neg_ereal`.  Reusable for every odd function.  **Real cube
root**: Mathlib has none; `realCbrt x = x^(1/3)` for `x ≥ 0`, `−(−x)^(1/3)` otherwise
(`Real.rpow_inv_natCast_pow`, `Real.pow_rpow_inv_natCast`), with `realCbrt_pow_three`,
`realCbrt_neg`, `realCbrt_eq_of_pow_three` (uniqueness of the nonnegative root).  **Proof**
`cbrtCore_eq` mirrors `sqrtCore_eq` with cubes: `c ≤ y < c + 1` from `c³ ≤ ⌊M⌋ < (c+1)³`
(`pow_le_pow_iff_left₀`, `pow_lt_pow_iff_left₀`), exactness via `pow_left_inj₀`, the midpoint
via `pow_lt_pow_left₀`, `y · 2^w = ∛(finiteVal)` by uniqueness.  Spec `Spec.cbrt` (`±∞` fixed),
`cbrtPrecRound_eq_liftVal`.  Tests: exact cubes (`∛(27/8)`, `∛(−8)`, `∛(2^303) = 2^101`,
`∛10^21`), `∛2` in all modes at 2, 3 and 53 bits, ties at precision 1 (`3/2 → 2`, `5/2 → 2`),
agreement with `10^(1/3)`/`7^(1/3)`/`12345^(1/3)` from the `powBaseRat` family at 150 bits,
the symmetry with `Floor`/`Ceiling` exchanged, specials.

## Cube root of a rational (DONE 2026-10-26)

User: `∛q` for `q : AzRat`, returning an `AzBigExpFloat`.  `AzBigExpFloat/CbrtRat.lean` + `Equiv/` +
`Tests/`, the cube-root analogue of `sqrtRatCore`: `e = ⌊log₂ (n / d)⌋` (`floorLog2_bounds`),
`h = ⌊e / 3⌋` (`AzInt` `/`, floor division by a positive divisor), `k = p − 1 − h`; the shift
`3k` goes to `n` or `d` by the sign of `k`, so `A / D = (n / d) 2^(3k) ∈ [2^(3p−3), 2^(3p))`
(`3h ≤ e < 3h + 3`); `c = ⌊∛⌊A / D⌋⌋` by `AzNat.rootInt (A / D) 3` (the floor of the cube root
of the integer quotient is the floor of the cube root of the fraction: `c³ ≤ ⌊A/D⌋ ≤ A/D <
⌊A/D⌋ + 1 ≤ (c + 1)³`), exactness `c³ · D = A` and the midpoint `8A` vs `(2c + 1)³ · D` by
`AzNat.compareProduct` (no division of the products), then `roundFromFloor_normalizeCarry_eq`
with exponent `h + 1 = p − k`, and `∛(n/d) = y · 2^(−k)` by `realCbrt_eq_of_pow_three`.
Negative `q` as for `cbrt` (`roundVal_neg`, `realCbrt_neg`); `q = 0 ↦ 0`.  Spec
`cbrtRatPrecRound_eq` (`= roundVal p mode (Spec.cbrt (toRat q))`).  The proof was written in
one pass from `sqrtRatCore_eq` and `cbrtCore_eq`.  Tests: exact cubes (`∛(−1/27) = −1/3`,
`∛(1000/343) = 10/7`, `∛10^21`, `∛10^(−21)`), agreement with the float `cbrt` on dyadics and
with `10^(±1/3)`, `7^(±1/3)` from the `powBaseRat` family at 150 bits, `∛(±1/3)` in the
directed modes, ties at precision 1, the symmetry with `Floor`/`Ceiling` exchanged, zero and
precision `0`.

## The constant `∛2` (DONE 2026-10-26)

User: `∛2` as an `AzBigExpFloat` constant.  `cbrt2PrecRound p mode = cbrtPrecRound two p mode` and
`cbrt2 p` in `AzBigExpFloat/Constants.lean` (next to `sqrt2`), spec `cbrt2PrecRound_eq_liftVal₀`
(`= liftVal₀ (some (realCbrt 2))`) in `Equiv/Constants.lean`, tests in `Tests/Constants.lean`
(1, 2, 3 and 53 bits in the three modes, the hexadecimal and decimal strings at 53 bits,
precision `0`, agreement with `cbrt (F "2" 100)`).  No Ziv loop and no irrationality proof are
needed: the cube root is rounded directly.

## Interval evaluation for numerical claims (DONE 2026-11-02)

User (2026-11-02): DLMF numerical claims are to be computed with `AzBigExpFloat` and the decimal
values replicated (least significant digits may differ); defer when `AzBigExpFloat` cannot do it
yet.  `AzBigExpFloat/Interval.lean`: `Encl = AzBigExpFloat × AzBigExpFloat` with directed-rounded `add`, `sub`,
`subNonneg`, `mul`, `div`, `pow`, `widen`, `neg`, exact `nat`, `pi` (Brent–Salamin
`piBracket`, structural) and `exp` (`expBracketAt`, lower end clamped); `valData` and
`toDecimalPlaces` (fixed point, trailing zeros, no exponent notation).
`Equiv/Interval.lean`: `IsEncl`/`IsEncl0`/`IsEnclPos` and one soundness lemma per operation,
`IsEncl.bounds`.  The certified `piPrecRound`/`expPrecRound` are not kernel-reducible
(well-founded Ziv loop); the brackets are, and are enough for enclosures.  First use: DLMF
§2.11(i) (`Texts/DLMF/Chapter2/Section11Numerics.lean`), all enclosures at 64 bits, kernel time
about a minute for the whole file.  Not yet: enclosures of signed products/quotients (only
nonnegative factors and positive divisors), `ln`, roots, special functions.

## Euler's constant `γ` (DONE 2026-11-09, fuel-based; faster partial sum 2026-11-17)

User request ("implement Euler's gamma constant … a relatively efficient, provable algorithm").
Files: `Theory/Transcendental/EulerGamma.lean` (theory), `AzInt/SignedSplit.lean` + `Equiv` + `Tests`
(signed binary splitting), `AzBigExpFloat/EulerGamma.lean`, `Equiv/EulerGamma.lean`,
`Tests/EulerGamma.lean`, `Benchmark/AzBigExpFloatEulerGamma.lean` (`az_float_euler_gamma`).

* **Choice of algorithm.**  Three candidates were weighed against what Mathlib can prove.
  Brent–McMillan (1980; `γ = A(n)/B(n) − ln n`, `A = ∑ H_k (n^k/k!)²`, `B = ∑ (n^k/k!)² = I₀(2n)`,
  error `O(e^(−4n))`, `≈ 2.07 w` terms of two series) is the fastest known method but its error
  bound is the asymptotics of the modified Bessel functions `I₀`, `K₀` — no Bessel theory in
  Mathlib.  Euler–Maclaurin on `H_m − ln m` needs the remainder theory (absent).  **Sweeney's
  exponential-integral method** (1963), `γ = ∑_{k≥0} (−1)^k n^(k+1)/((k+1)(k+1)!) − ln n − E₁(n)`
  with `0 ≤ E₁(n) ≤ e^(−n)/n`, follows from Mathlib's
  `eulerMascheroniConstant_eq_neg_integral_log` (`γ = −∫₀^∞ ln t e^(−t) dt`) by splitting the
  integral at `n`: integration by parts on `(n, ∞)`, the exponential series and
  `∫₀^n t^k ln t dt` on `(0, n]` (dominated convergence).  Cost: `N = 4n + w + 8 ≈ 3.8 w` terms
  of alternating sign with `|t_k| ≤ e^n/(k+1)` peaking at `k ≈ n`, hence cancellation of about
  `n log₂ e ≈ w` bits — the exact binary splitting absorbs it (no precision loss, the fraction
  is exact), plus one `ln n` of a small integer at `≈ w` bits.  Asymptotically `O(M(w) log² w)`
  like Brent–McMillan, about twice the terms.  **Revisit** Brent–McMillan when the DLMF arc
  reaches Chapter 10 (Bessel functions) — the user's note (2026-11-08).
* **Signed splitting engine** (`AzInt/SignedSplit.lean`): the general `P, Q, B, T` form with
  `T : AzInt`, generic in the leaf as `AzNat/AtanhSplit.lean`, specialized to `b = q` (true for
  Sweeney: both are `k + 1`), so `B = Q` and the state is `(P, Q, T)` representing `T/Q²`; merge
  `(P₁P₂, Q₁Q₂, Q₂²T₁ + Q₁P₁T₂)` — two products, one squaring and two `AzNat × AzInt` products
  instead of five products and two mixed products; `SignedSeries`/`SignedSpecOf` spec,
  `sweeneyNumDen_eq` (`sweeneyNumDen n N = (T, Q²)`).  The first version (2026-11-09, same day)
  carried `B` separately; dropping it was worth about 15 % of the splitting.  (`AzNat/ExpSplit.lean`
  is the unsigned `P, B, T` special case with `q = 2^s`.)
* **Bracket** (`eulerGammaBracket w`): `n = ⌊7(w+5)/10⌋ + 1` (so `(w+5) ln 2 ≤ n`, hence
  `E₁(n) ≤ e^(−n) ≤ 2^(−w−5)`, via `Real.log_two_lt_d9`), `N = 37q − 1` terms with
  `q = ⌈n/10⌉` (`eulerGammaQ`), i.e. `N ≈ 3.7 n ≈ 2.6 w` (tail `≤ 2·2^(−16q) ≤ 2^(−w−8)`,
  `abs_tsum_sweeneyTerm_sub_sum_le_of_le`: the tail is at most twice the first omitted term
  from `2n ≤ N + 2` on, `|t_N| ≤ n^(N+1)/(N+1)! ≤ (e n/(N+1))^(N+1)` from Mathlib's
  `Real.pow_div_factorial_le_exp` at `x = N + 1` (`pow_div_factorial_le_exp_mul_div_pow`), and
  `(10e/37)^37 ≤ 2^(−16)` by `norm_num` from `e ≤ 2.72`; the multiple-of-37 shape keeps the
  exponent a natural number — no `rpow`).  The first version used the cruder `e^n ≤ 4^n`, hence
  `N = 4n + w + 8 ≈ 3.8 w` (`abs_tsum_sweeneyTerm_sub_sum_le`, kept), 30 % more terms.  Floats of `k = w + 12 + ⌊lg n⌋` bits (`seriesBracket`'s
  relative `8·2^(−k)` on `S ≤ ln n + 2 < 2^(⌊lg n⌋+1)` is below `2^(−w−8)`), `ln n` from
  `lnBracketOf (ofAzNat n) k` (a new wrapper of `lnBracket` with the float's own exponent, spec
  `lnBracketOf_spec`), ends `⌊⌊S_lo − L_hi⌋ − 2^(−w−4)⌋` and `⌈⌈S_hi + 2^(−w−4)⌉ − L_lo⌉` (the
  lower end strictly below `γ` since `2^(−w−5) + 2^(−w−8) < 2^(−w−4)`).  The partial sum is
  positive (`S ≥ γ + ln n − 2^(−w−8) > 0`, `one_half_lt_eulerMascheroniConstant`), so
  `T.natAbs` feeds `seriesBracket`.  Measured widths `1.07·10^(−36)` at `w = 117` (`p = 53`) and
  `2.0·10^(−321)` at `w = 1064`: the first Ziv level always suffices in practice.
* **Loop:** `zivLoop` with fuel `eulerGammaFuel p = zivFuel (16 (p + 64))`, specification
  `eulerGammaPrecRound_eq_or` (correctly rounded or `(nan, .eq)`); the certificate would need
  `Irrational γ`, an open problem (pending-irrationality ledger).  No width bound proven (not
  needed for the fuel version; `lnEps` would dominate it).
* **Tests:** 1, 2, 3, 53, 100 bits in nearest/floor/ceiling against an independent 150-digit
  Brent–McMillan evaluation (Python `Decimal`), precision `0`, decimal strings at 53/200/400
  bits (agree with the published expansion).
* **Timings (2026-11-09, `az_float_euler_gamma`, ms per call, pieces at `w = P + 64`).**
  First version (`N = 4n + w + 8`, four-component state):

  | bits | `n` | `N` | `eulerGamma` | splitting | `seriesBracket` | `lnBracketOf` | `pi` | `ln 3/2` |
  |---|---|---|---|---|---|---|---|---|
  | 53 | 86 | 469 | 0.384 | 0.273 | 0.010 | 0.095 | 0.020 | 0.089 |
  | 200 | 189 | 1028 | 1.19 | 1.07 | 0.020 | 0.166 | 0.032 | 0.147 |
  | 1000 | 749 | 4068 | 12.1 | 11.4 | 0.099 | 0.636 | 0.136 | 0.597 |
  | 5000 | 3549 | 19268 | 178 | 173 | 0.70 | 5.28 | 1.18 | 5.42 |
  | 20000 | 14049 | 76268 | 1661 | 1583 | 3.47 | 48.6 | 12.9 | 49.0 |

  After the sharper tail bound (`N = 37⌈n/10⌉ − 1`) and the `B = Q` fusion, same day:

  | bits | `n` | `N` | `eulerGamma` | splitting | `seriesBracket` | `lnBracketOf` | `pi` | `ln 3/2` |
  |---|---|---|---|---|---|---|---|---|
  | 53 | 86 | 332 | 0.309 | 0.183 | 0.009 | 0.102 | 0.021 | 0.095 |
  | 200 | 189 | 702 | 0.716 | 0.516 | 0.016 | 0.162 | 0.033 | 0.157 |
  | 1000 | 749 | 2774 | 5.96 | 5.04 | 0.064 | 0.605 | 0.136 | 0.606 |
  | 5000 | 3549 | 13134 | 85.3 | 89.8 | 0.53 | 5.43 | 1.16 | 5.37 |
  | 20000 | 14049 | 51984 | 807 | 752 | 2.72 | 49.6 | 12.5 | 49.3 |

  `eulerGamma` is 1.24× faster at 53 bits, 1.66× at 200, 2.0× at 1000 and 2.1× at 5000 and
  20000 bits (the splitting 2.1×: 32 % fewer terms with proportionally smaller operands, and one
  big product less per merge).  The splitting is still 59 % of the call at 53 bits and ≈ 93 %
  from 1000 bits on; `ln n` is the rest.  What is left: the term count is now within 5 % of
  what the exact term sizes allow for Sweeney's series, so further gains need either
  Brent–McMillan (Bessel theory) or a faster splitting kernel (the root-level products are
  megabit-sized at 20000 bits; the `P` component is not needed at the root).
* **2026-11-17: the partial sum by a truncated backward recurrence (2.1–3.9× overall).**
  Report (Malachite's checker): `γ` "is just slow", no specific suggestion.  Diagnosis: the
  exact fraction `T/Q²` of the partial sum has about `N log₂ N` bits — 8000 bits for a 117-bit
  working precision, over a megabit at 20000 bits — and all of it went through the splitting
  tree.  Eight ideas were weighed; what was built, after timing prototypes of each:
  * **The recurrence** (`AzInt/SweeneyHorner.lean`): `Z_N = 0`,
    `Z_k = (n/(k+1))((−1)^k/(k+1) + Z_{k+1})`, `S = Z₀`; with `Z = ν/δ` a step is the integer
    matrix `[[n(k+1), ±n], [0, (k+1)²]]`, no division.  (Division by a limb costs about
    15 ns per limb here against 4–6 ns for a single-limb product, so every division-based
    variant lost.)  `ν/δ` is homogeneous, so both are cut back to `V = w + 16 + ⌊13n/9⌋ +
    2⌊lg n⌋` bits by whole limbs after a block; the `13n/9 > n log₂ e` bits are the
    cancellation of the series.
  * **Machine-word blocks**: the matrices of consecutive indices are multiplied in machine
    arithmetic while the entries stay below `2^63` (2–5 terms), then applied with three
    single-limb products.  The signed entry is a difference of two naturals and the fit test
    reads bit lengths (`Nat.log2`) before multiplying: Lean's `Int` leaves its scalar
    representation at 32 bits and a `Nat` product that overflows allocates, and either cost
    more than the long arithmetic at 53 bits (measured: 226 ns per term, 5 ns after).
  * **Long blocks** above `V = 1024` bits (`sweeneyHornerLoop₂`): word blocks are first
    collected into a block of `max 256 (V/16)` bits, because a product by an `m`-limb number
    costs about 2.4 ns per limb product for large `m` against 6 ns for `m = 1`.  Measured
    optimum `V/8` to `V/20`; 2.9× at 20000 bits over word blocks alone.
  * **The error is a radius, not a theorem**: the state `(nm, dn, rn)` stands for every `Z`
    with `|Z·dn − nm| ≤ rn`; a block multiplies `rn` by its upper left entry, a truncation adds
    `2 + 2^j ≥ 2 + |Z|` (`j` from bit lengths).  `sweeneyHornerEncl_spec` holds for every
    `V ≥ 1` and every block size; nothing about the width is proven, and since the loop for
    `γ` has fuel, nothing needs to be.  Measured: the bracket is `2^(−w−2)` wide at every
    precision tried up to 10016 bits.
  * **Guard bits**: the loop starts at `max (p + 16) 64` instead of `p + 64` (the `64` is the
    threshold of the tail bound).
  * **`ln n`**: `n = 2^j` when the power of two above `eulerGammaN w` is within `7/5`
    (`w ≤ 192`) or `9/8` of it, and then `ln n = j ln 2` (`lnNatBracket`, 0.03 ms against
    0.08 ms at 53 bits).  A larger `n` costs about quadratically in the recurrence, hence the
    thresholds (measured at eleven precisions).  The floats got `2⌊lg w⌋` more bits: the
    general `lnBracket` loses a few bits beyond 2048 bits, which showed once the guard
    bits were cut.
  * **Tried and not adopted.**  (a) The positive series `γ = e^(−n) ∑ H_k n^k/k! − ln n −
    E₁(n)` (no cancellation, 0.72× the terms): as a fixed-point loop with divisions it took
    0.089 / 2.4 / 42 / 627 ms at `w = 117 / 1064 / 5064 / 20064` against 0.083 / 1.3 / 16 /
    196 ms for the recurrence above; a division-free word-block version would need a 3×3
    block and comes out at about the same number of limb products (it works at `w` bits
    instead of `2w`, with nine products per two steps instead of three), plus a new identity
    to prove.  Not built.  (b) Exact blocks by the splitting tree combined by Horner's rule in
    floats (the first form of the truncation idea): 240 ms at 20000 bits, dominated by the
    float products; superseded.  (c) Skipping `P` on the right spine of the tree: moot, there
    is no tree.  (d) A stored bracket and (e) Brent–McMillan: declined by the user (the
    latter waits for DLMF Chapter 10).
  * **Timings** (`az_float_euler_gamma`, ms, same machine and session; `recur` and `ln n`
    are the pieces of one bracket, `split` the former exact splitting at the new `n`, `N`):

    | bits | `n` | `N` | `V` | before | after | `recur` | `ln n` | `split` | gain |
    |---|---|---|---|---|---|---|---|---|---|
    | 24 | 64 | 258 | 184 | 0.21 | 0.095 | 0.055 | 0.030 | 0.136 | 2.2× |
    | 53 | 64 | 258 | 189 | 0.30 | 0.097 | 0.056 | 0.031 | 0.136 | 3.1× |
    | 113 | 128 | 480 | 343 | 0.385 | 0.181 | 0.126 | 0.038 | 0.299 | 2.1× |
    | 200 | 155 | 591 | 469 | 0.69 | 0.331 | 0.167 | 0.142 | 0.402 | 2.1× |
    | 500 | 365 | 1368 | 1075 | 2.0 | 0.752 | 0.450 | 0.283 | 1.449 | 2.7× |
    | 1000 | 715 | 2663 | 2082 | 5.65 | 1.845 | 1.233 | 0.556 | 4.638 | 3.1× |
    | 2000 | 1415 | 5253 | 4095 | 17.6 | 5.21 | 3.62 | 1.54 | 15.9 | 3.4× |
    | 5000 | 3515 | 13023 | 10131 | 83 | 21.2 | 15.8 | 5.32 | 80.1 | 3.9× |
    | 20000 | 14015 | 51873 | 40301 | 785 | 247 | 194 | 48.6 | 729 | 3.2× |

    What is left: `ln n` is 20–45 % of the call (a cheap `ln` of `7`-smooth integers from
    four `atanh` series would let `n` stay near the least one); at 53 bits about 0.6 µs per
    block of four terms is allocation overhead; at high precision the recurrence is
    `O(w² log w)` limb products, so the splitting tree would win again somewhere beyond
    `10^5` bits (not measured).
  * **The splitting engine is gone** (user, 2026-11-17: with a correctness proof no oracle is
    needed): `AzInt/SignedSplit.lean`, its `Equiv` and `Tests` were deleted; the two facts the
    new proof used (`ratio`/`partial` of an index range and their additivity) moved to
    `AzInt/Equiv/SweeneyHorner.lean` as `sweeneyRatio`, `sweeneyPartial`.  The paragraphs above
    on the signed splitting describe the 2026-11-09 version.
  * **`ln n` from four `atanh` series (same day, user request).**  `AzBigExpFloat/LnSmooth.lean`:
    for `n = 2^a 3^b 5^c 7^d`, `ln n` is an integer combination of `atanh(1/x)`,
    `x = 251, 449, 4801, 8749` (`(x+1)/(x−1)` built from `2, 3, 5, 7`; the exponent matrix has
    determinant `±1`, inverse rows `(72, 27, −19, 31)`, `(114, 43, −30, 49)`,
    `(167, 63, −44, 72)`, `(202, 76, −53, 87)`), at 16–26 bits per term — about the cost of
    `ln 2`.  `eulerGammaArg w = nextSmooth (eulerGammaN w)`: the least such integer, at most
    about `1 %` above the least admissible argument, replacing the power-of-two rule and its
    thresholds.  `lnSmoothBracket_spec` proves validity only (`smooth_log_eq` by
    `linear_combination` from the four values).  `eulerGammaBracket` became
    `eulerGammaBracketAt w n` at that argument (the proof with the search inlined timed out
    in `whnf`).  Timings after (ms): 53 bits 0.103 (`recur` 0.044, `ln n` 0.041), 200: 0.256,
    1000: 1.48 (`ln n` 0.19, was 0.56), 5000: 16.7, 20000: 212 (`ln n` 10.6, was 48.6) — 3×,
    2.7×, 3.8×, 5×, 3.7× against the 2026-11-09 version.  At 53 bits the four series cost
    slightly more than `j ln 2` did (0.041 against 0.030 ms) and the smaller `n` gives it back.
    The recurrence is now 80–94 % of the call above 300 bits.
  * **Kernel**: `eulerGamma72_data` re-evaluated for the new bracket (`n = 54`, floats of 101
    bits; both ends moved inward).  Tests: `AzInt/Tests/SweeneyHorner.lean` (small exact
    sums, overlap and width across loops and block sizes, too few bits),
    `Tests/EulerGamma.lean` (parameters, `lnNatBracket`, nested and narrow brackets across
    the path boundaries, 2000 bits against 400).
* **DLMF 3.12.4 / 4.4.19:** the 20 decimals `0.57721 56649 01532 86060` certified in the kernel
  from the enclosure `eulerGammaBracket 72` (`eulerGamma72_data`, `valData` of both ends, about
  8 minutes of kernel time; `eulerGammaBracket_spec` + `toVal_of_valData`), lifting the former
  "first five decimals" deferral.  The Ziv-loop route (`eulerGammaPrecRound 80` rounded down and
  up, `eulerGammaPrecRound_eq_or` + `le_of_floor_data`) was started too but is several times
  slower in the kernel (`w = 144`: `n = 105`, `572` terms, `162`-bit floats) and was abandoned.

## `x^y` for floats (DONE 2026-11-09, fuel-free)

User request ("a function that raises an AzBigExpFloat to an AzBigExpFloat power … follows IEEE 754", with
Malachite's table of special values).  Files: `AzBigExpFloat/PowBracket.lean` + `Equiv/`,
`AzBigExpFloat/Pow.lean` + `Equiv/` + `Tests/`; `Equiv/Ziv.lean` extended.

* **Design.**  `x^y = exp (y ln x)`: `lnMulBracket` is `y` times `lnBracket x` at
  `W = expWork ey w` with the products rounded outward whatever the signs (`mulBracketAny`:
  `roundVal_floor_abs`/`roundVal_ceiling_abs`, no nonnegativity assumptions, so the bracket of
  `ln x` may be negative or straddle `0`), then `expOfBracket`.  The width bound is the
  natural-base `mulLnEps ey ex w` (the `|y| < 2^ey` against `max(ey, 0)` cancellation as in
  `lnBaseMulBracket_spec`, and `|ln x| ≤ |ex| + 1` in place of `ln u < 45`), so `powW₀ ey ex =
  136 + max(ey, 0) + |ex|` and `powBaseEps` are reused.
* **Exact cases.**  Integer `y = n`: `powIntPrecRound` when `|n| (size m' − 1) ≤ p + 1` for the
  odd part `m'` of `x`'s significand — then the exact power has at most `2(p + 1)` bits and may
  be a `p`-bit float or a midpoint, which Ziv's loop could never resolve — and otherwise the
  bracket, because the power's odd part `m'^|n|` has more than `p + 1` bits (`n > 0`) or the
  power is not dyadic (`n < 0`): never a rounding boundary (`not_mem_floatSet_of_odd_mul`,
  `not_mem_floatSet_of_div_odd`, via the uniqueness of odd parts `odd_mul_two_pow_inj`).  This
  keeps `3^(10^11)` at 34 ms where the natural-base `powBase` (which computes `r^n` exactly in
  `powBaseExact?`) takes 12 s already for `3^(10^6)` and does not finish for `3^(10^9)` — a
  known weakness of `powBase` to fix the same way.  Non-integer `y = N/2^J`, `x = m 2^t > 0`
  (`m`, `N` odd): `x^y` is rational iff `2^J ∣ t` and `m = u^(2^J)` (`powExact?`: `splitOdd`,
  `oddPow2Root` by `J` square roots, impossible once `J ≥ size m` for `m ≥ 3`), and then
  `x^y = (u 2^(t/2^J))^N` is an integer power of the float `z = u 2^(t/2^J)`; otherwise
  `irrational_dyadic_rpow`: a rational `x^y` would make `M = m 2^(t + 2^J k)` a `2^J`-th power
  (`irrational_natCast_rpow_div_of_not_pow` from `irrational_nrt_of_notint_nrt` and
  `Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow`, the base scaled to a natural number,
  `N < 0` through `irrational_inv_iff`).
* **Ziv without strictness.**  The loop lemmas required `lv = v → hv = v` of every bracket,
  which irrational values give for free but rational ones (the non-cheap integer powers) do not;
  the condition was only used to exclude `v` itself being a boundary, so
  `roundingPossible_eq'`/`zivLoopCertified_eq_threshold'` take `v ∉ floatSet (p+1)` instead and
  `exists_isSome_of_not_mem_threshold` is the general certificate (the irrational versions are
  corollaries; the old statements are kept as wrappers).
* **Spec** `Spec.pow` on `Option EReal` (so that `NaN^0 = 1` and `1^NaN = 1`, as Malachite):
  `powPrecRound_eq : powPrecRound x y p mode = roundVal p mode (Spec.pow x.toVal y.toVal)`.
  Malachite's `−0.0` results (`(−∞)^(negative odd integer)`, `(−0)^…`) are `0` here (no negative
  zero).
* **Tests:** the whole special-value table, exact dyadic powers (`4^(3/2)`, `(9/4)^(3/2)`,
  `16^(−3/4)`, `2^(±100)` at 1 bit), bracket-path integer powers (`3^40`, `(−3)^41`, `3^(−40)` at
  20 bits against `powIntPrecRound` and exact references), `2^(1/2)` against `√2`, `(3/2)^(5/4)`,
  `10^(−1/8)`, `(123456789/1024)^(77/64)`, `3^(7/4)` against `powBase`, `(1/3)^(1/3)` at 200
  bits (80-digit references), directed modes.  TIMED in the tuning pass below.
* **The natural-base powers fixed the same way (user request, 2026-11-09).**  `powBase` and
  `powBaseRat` now compute the exact case `u^x = r^n` through `natPowOrZiv r n` (`powIntOrZiv`
  on the exact float `ofAzNat r`), so `3^(10^9)` at 10 bits takes 48 ms (before: the exact
  `3^(10^6)` took 12 s and `3^(10^9)` did not finish).  For `powBaseM1`/`powBaseM1Rat` the
  result is `r^n − 1`, whose odd part is not simply `m'^n`: the test is `natPowM1Cheap`
  (`|n| (size m' − 1) ≤ p + 3 + 2 size r + size |n|`) and the non-boundary proof
  (`not_mem_floatSet_natPow_sub_one`) uses **lifting the exponent** — `v₂(r^a − 1) + 3 ≤ 2 size
  r + size a` for odd `r ≥ 3` (`padicValNat_two_pow_sub_one_le`, from Mathlib's
  `padicValNat.pow_two_sub_pow` applied to `r^(2a) − 1 = (r^a − 1)(r^a + 1)` with `r^a + 1`
  even) — so the odd part of `r^a − 1` still has more than `p + 1` bits; `r` even gives an odd
  `r^a − 1`, and `n < 0` gives `−(r^a − 1) 2^(−ca)/m'^a` with `gcd(r^a − 1, m'^a) = 1`
  (`not_mem_floatSet_of_div_odd_coprime`), not dyadic.  Timings at 10 bits: `3^(10^9)` 48 ms
  (`powBase`), 32 (`powBaseRat`), 35 (`powBaseM1`), 37 (`powBaseM1Rat`); `10^(10^6)` at 53 bits
  35 ms.

## `q^y` for a rational base (DONE 2026-11-09, fuel-free)

User request ("a function that raises an AzRat to an AzBigExpFloat power, returning an AzBigExpFloat and an
Ordering").  Files: `AzBigExpFloat/RatPowBracket.lean` + `Equiv/`, `AzBigExpFloat/RatPow.lean` + `Equiv/` +
`Tests/`.  The structure of `x^y` (above) with the base `q = ±a/b` in lowest terms:

* **Bracket.**  `exp (y ln q)` with the bracket of `ln q` from the float `⌊q⌋_W` below `q`
  (`lnFloorBracket`, the rational-logarithm bracket of `lnRat`), times `y` by the new generic
  `mulBracketAny_spec`; the `lnRatEps` width is bounded by `mulLnEps ey (ratPowE q) w` with the
  computable `ratPowE q = 2 (size num + size den) + 2 ≥ ⌊2 |ln q|⌋ + 2` (`|ln (a/b)| ≤ size a
  + size b`), so `ratPowW₀ ey q = 136 + max(ey, 0) + ratPowE q` and `powBaseEps` are reused.
* **Integer exponents** `n`: cheap iff both `a^n` and `b^n` pass `powIntCheap`; then one
  correctly rounded division of the exact floats `a'^|n| 2^(c_a|n| − c_b|n|)` and `b'^|n|`
  (odd parts `a'`, `b'`; the powers of two go into the exponent, so `2^(10^9)` costs nothing);
  otherwise the result is not a boundary — an odd denominator part `≥ 3` makes it non-dyadic
  (`not_mem_floatSet_of_div_odd_coprime`, coprimality from `gcd(a, b) = 1`), and a denominator
  that is a power of two leaves an odd numerator part of more than `p + 1` bits.
* **Non-integer exponents** `N/2^J`, `q > 0`: `q^y` is rational iff `a` and `b` are both
  `2^J`-th powers (`natPow2Root?`: `oddPow2Root` of the odd part and `2^J ∣` the power-of-two
  exponent), and then `q^y = (u/v)^N`, an integer power of the rational `u/v`; otherwise
  `irrational_div_rpow_of_not_pow` — `a/b = a b^(2^J−1) / (b^(2^J))`, the numerator a `2^J`-th
  power only if `a` and `b` are (`exists_eq_pow_of_mul_eq_pow` twice and the coprime-exponent
  lemma), then `irrational_natCast_rpow_div_of_not_pow`.
* **Spec** `Spec.pow (some q) y.toVal` (the specification of `x^y`): `ratPowPrecRound_eq`.
* **Tests:** the special-value table, exact and rational powers (`(4/9)^(1/2) = 2/3` rounded,
  `(9/4)^(3/2) = 27/8`, `(16/81)^(3/4) = 8/27` rounded, `(−2/3)^3`), bracket-path integer
  powers at 20 bits, `(2/3)^(5/4)`, `(22/7)^(−7/8)`, `(1/3)^(1/3)` (within `1/30` ulp of a
  rounding boundary at 53 bits — the 80-digit reference needed the float exponent, not `1/3`),
  `10^(1/2)`, 200-bit `(1/3)^(1/3)`, agreement with `pow` on float bases, `(2/3)^(10^9)` at 10
  bits through the bracket.  TIMED in the tuning pass below.

## `x^q` for a rational exponent (DONE 2026-11-09, fuel-free)

User request ("a function that raises an AzBigExpFloat to an AzRat power, returning an AzBigExpFloat and an
Ordering").  Files: `AzBigExpFloat/PowRatBracket.lean` + `Equiv/`, `AzBigExpFloat/PowRat.lean` + `Equiv/` +
`Tests/`.  The structure of `x^y` with the exponent `q = ±num/den` in lowest terms.

* **Bracket.**  Instead of multiplying `ln x` by a rational with sign cases (as the natural-base
  `lnBaseMulRatBracket` does for a positive logarithm), the rational enters through the float
  `y = ⌊q⌋_W` below it: the bracket is `lnMulBracket x ex y eq w` — the float-exponent bracket
  with its `lnMulBracket_spec` reused verbatim, `eq = ratExpBound q = size num − size den + 2 >
  lg |y|` — widened on both sides by the slack `2^(eq + size(|ex| + 1) + 1 − W)`, which covers
  `|q − y| |ln x| ≤ 2 |q| 2^(−W) (|ex| + 1)`.  Width `powRatEps = 2 mulLnEps + 2^(size(|ex|+1))
  2^(−w)`, below `1` from `powRatW₀ = powW₀ eq ex + size(|ex| + 1) + 1`.
* **Integer exponents** (`den = 1`): `powIntOrZiv` with `n = ±num`, as `pow`.
* **Non-integer exponents**, `x = m 2^t > 0`, `den ≥ 2`: `x^q` rational iff `den ∣ t` and `m` is a
  `den`-th power — `oddRootD` uses the existing `AzNat.rootInt` (MCA Algorithm 1.14) and
  `rootIntNat_pow_eq_iff`, after the shortcuts `m = 1` and `den ≥ size m` — and then
  `x^q = (u 2^(t/den))^(±num)`, an integer power of a float; otherwise
  `irrational_dyadic_rpow_gen`, the `2^J` lemma of `pow` generalized to any `D ≥ 2` coprime to
  `N` (the same odd-part uniqueness argument).
* **Spec** `Spec.pow x.toVal (some q)`: `powRatPrecRound_eq`.
* **Tests:** the special-value table (`(−∞)^q` by `den = 1 ∧ num odd`), exact powers
  (`8^(1/3)`, `(27/8)^(2/3)`, `1024^(−7/10) = 1/128`, `(1/4)^(−1/2)`), bracket-path integer
  powers, `(3/2)^(1/3)`, `2^(1/3)` against `cbrt`, `10^(2/7)`, `(5/4)^(−5/3)`, `3^(22/7)`,
  `7^(−401/6)` (90-digit references), agreement with `pow2Rat` and `powBaseRat`, 200-bit `∛2`.
  TIMED in the tuning pass below.

## `q^r` for rationals `q` and `r` (DONE 2026-11-09, fuel-free)

User request ("Last pow function for now: AzRat ^ AzRat, returning an AzBigExpFloat and an Ordering").
Files: `AzBigExpFloat/RatPowRatBracket.lean` + `Equiv/`, `AzBigExpFloat/RatPowRat.lean` + `Equiv/` +
`Tests/`.  The two rational pieces above combined, with `q = ±a/b` and `r = ±N/D` in lowest
terms:

* **Bracket.**  `exp (r ln q)`: the bracket of `⌊r⌋_W ln q` is the rational-base
  `lnRatMulBracket q ⌊r⌋_W er w` with its spec reused verbatim (`er = ratExpBound r`, any float
  `y` with `|y| < 2^er` is allowed, and `|⌊r⌋_W| ≤ |r| (1 + 2^(1−W)) < 2^er`), widened by the
  slack `ratPowRatSlack r q W = 2^(er + size(size a + size b) + 1 − W)` covering
  `|r − ⌊r⌋_W| |ln q| ≤ 2 |r| 2^(−W) (size a + size b)` (`abs_log_div_le`).  Width
  `ratPowRatEps = 2 mulLnEps er (ratPowE q) w + 2^(size(size a + size b)) 2^(−w)`, below `1` from
  `ratPowRatW₀ r q = ratPowW₀ er q + size(size a + size b) + 1`.
* **Integer exponents** (`D = 1`): `ratPowIntOrZiv` with `n = ±N` and the sign
  `(−1)^n` for `q < 0`, as `q^y`.
* **Non-integer exponents** (`D ≥ 2`), `q > 0`: `q^r` is rational iff `a` and `b` are both
  `D`-th powers — `natRootD? m D` is `oddRootD` of the odd part of `m` plus `D ∣` the power-of-two
  exponent (the general-`D` version of `natPow2Root?`) — and then `q^r = (u/v)^(±N)`, an integer
  power of the rational `u/v`; otherwise `irrational_div_rpow_of_not_pow_gen`, the `2^J` lemma of
  `q^y` generalized to any `D ≥ 2` coprime to `N` (the same `a/b = a b^(D−1) / b^D` argument
  with `Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow` for `b^(D−1) = e^D ⇒ b = f^D`).
* **Spec** `Spec.pow (some q) (some r)`: `ratPowRatPrecRound_eq`.  Small AzRat helpers
  `coe_toRat_ne_zero_of_num_ne_zero`, `coe_toRat_eq_zero_of_num_eq_zero`,
  `sign_true_iff_toRat_pos` factor the sign/zero case analysis that the two earlier drivers
  repeated inline.
* **Tests:** the special-value table (`0^0 = 1`, `0^r`, `1^r`, `(−1)^n`, negative bases with
  non-integer exponents, `p = 0`), exact powers (`8^(1/3)`, `(27/8)^(2/3)`, `(32/243)^(3/5) =
  8/27` rounded, `(1/8)^(−2/3) = 4`, `1024^(−7/10)`, `(−3/2)^3`, `2^100` at 1 bit), bracket-path
  integer powers (`3^40`, `(−3)^41` at 20 bits, `(1 + 10^−6)^(10^6)`), `(1/3)^(1/3)`,
  `(2/3)^(5/7)`, `(10/3)^(−7/3)`, `(22/7)^(355/113)`, `7^(−401/6)` in the three modes (150-digit
  `Decimal` references), agreement with `ratPowPrecRound` and `powRatPrecRound` on exact float
  arguments, 200-bit `(1/3)^(1/3)`.  TIMED in the tuning pass below (0.24 ms at 53 bits; an
  interpreter probe through `lake env lean` had suggested 27 ms — file-level `def`s are
  re-evaluated in the interpreter, so such probes are meaningless for compiled timings).

## Tuning pass over the `pow` family (DONE 2026-11-09)

User request ("please do the tuning pass over the pow family"), machine quiet.  New benchmarks
`Benchmark/AzBigExpFloatPow.lean`: `az_float_pow` (the five drivers on irrational inputs, the pieces
of one bracket, `exp`/`ln` for reference), `az_float_pow_width` (bits lost by each piece,
absolute/relative), `az_float_pow_first` (start precision and first-attempt success of the eight
Ziv loops on nine input pairs at 1/2/10/53/200/1000 bits).

* **Diagnosis.**  The final `pow` bracket loses only 4–5 bits *relative* at any working
  precision (the `ln` bracket loses 12–27 bits absolute at `W = w + 16 + max(ey, 0)`, which the
  `+16` and the exponent term absorb), exactly like the `exp` bracket.  But the loops started at
  `p + 64 + W₀` with `W₀ = 136 + max(ey, 0) + |eb|` — the proven-width margin *added* to the
  guard bits — so a 53-bit power ran its `ln` and `exp` at 254–270 bits where `exp` alone runs
  at 117.  Separately, `powBaseExact?` spent 0.28 ms (of 0.70) in `maxRootBase`, which tested all
  62 exponents `s ∈ [2, 63]` with `AzNat.isPow` even for `u = 3`.
* **Changes.**  (1) All eight start precisions are `max (p + zivGuardBits) W₀`: the spec needs
  `W₀ ≤ w` at every level, not `W₀` extra bits (`powStart`, `ratPowStart`, `powRatStart`,
  `ratPowRatStart`, `powBaseStart`, `powBaseRatStart`, `powBaseM1Start`, `powBaseM1RatStart`;
  the driver proofs' `omega` handles `max`).  (2) The margin `136` is `88`: `2^54 w^5 ≤ 2^w`
  already from `w = 88` (`two_pow_54_mul_pow5_le`, induction with the `64·n^k ≤ n^(k+1)` steps),
  and the `mulLnEps_le_inv256`/`mulLnEps_comp_le_of` bounds need only `24 ≤ 88`; `W₀` now binds
  only below `p ≈ 24`.  (3) `maxRootBase b = maxRootBaseBounded b (min 63 (size b − 1))`: an
  exponent `s ≥ size b` cannot work (`2^s ≤ c^s = b < 2^(size b)`, `not_exists_pow_eq_of_size_le`),
  so `maxRootBase_spec`/`_not_pow` keep their statements through `lt_two_pow_maxRootBase_bound`.
* **First attempts.**  Every irrational case in `az_float_pow_first` rounds at the first level
  at all six precisions (1 to 1000 bits).  The only first-level failures are inputs whose
  `P`-bit roundings make the power exact (`(10^6)^(1/3) = 100`, `(1/4)^(−128) = 2^256`,
  `(3/2 → 2)^(…)`), which the drivers route to the exact paths and never to the loop.
* **Timings (`az_float_pow`, ms per call, median of 3, old binary vs new, A/B alternately).**

  | bits | `pow` | `ratPow` | `powRat` | `ratPowRat` | `powBase` | `exp` | `ln` |
  |---:|---:|---:|---:|---:|---:|---:|---:|
  | 53 | 0.410 → 0.213 | 0.430 → 0.215 | 0.396 → 0.217 | 0.433 → 0.243 | 0.704 → 0.229 | 0.128 | 0.084 |
  | 200 | 0.544 → 0.361 | 0.553 → 0.382 | 0.534 → 0.380 | 0.571 → 0.398 | 0.906 → 0.441 | 0.227 | 0.145 |
  | 1000 | 1.513 → 1.308 | 1.548 → 1.325 | 1.584 → 1.322 | 1.620 → 1.406 | 2.289 → 1.747 | 0.762 | 0.569 |
  | 5000 | 11.23 → 10.53 | 11.65 → 10.56 | 11.24 → 10.43 | 11.68 → 11.00 | 15.89 → 14.94 | 5.35 | 5.31 |

  A power now costs `exp + ln` plus a few percent (the `ln` at `w + 16 + max(ey, 0)` bits); the
  remaining `powBase` excess at high precision is `lnBaseBracket` (the base-`u` logarithm through
  `ln2`/`ln u` brackets) rather than the loop.  No further structural slack is visible: at 5000
  bits `lnBr + expBr = 10.3` of `10.5` ms.
* **Not done.**  `ln2Bracket W` is computed twice per level (inside `lnBracket` and inside
  `expReduce`); at 1 % of the total it is not worth a cache.  The `+16` of `expWork` and the
  `zivGuardBits = 64` are shared with `exp` and were left alone.

## The real Lambert `W` function (DONE 2026-11-09, fuel-free)

User request ("implement both real branches of the Lambert W function! Review DLMF and do
additional research if needed").  DLMF §4.13 was already formalized (`Texts/DLMF/Chapter4/Section13*`:
the branches `lambertW0`, `lambertWm1` on the real line, 4.13.1–4.13.4, the series, the
branch-point and asymptotic expansions); the numerics are new.  Files:
`Theory/Transcendental/LambertW.lean` (analysis), `AzBigExpFloat/LambertWBracket.lean` + `Equiv/`,
`AzBigExpFloat/LambertW.lean` + `Equiv/` + `Tests/`.

* **The problem.**  `W` has no argument reduction and no series that converges fast on the whole
  domain, so the natural method is a root finder for `w e^w = x`.  A verified root finder with a
  *proof of convergence* (Newton/Halley with rounding) would be long; a bisection is trivially
  convergent but costs `O(w)` exponentials.  The design separates the two concerns:
* **Verified bracket around an unverified candidate.**  Halley's iteration (one `exp` per step,
  precisions `64 + ℓ, 128 + ℓ, …, W + ℓ` with the loss margin `ℓ = 2 compBits + 16` — about `2`
  exponentials at full precision; seeds: `Float`
  when it can represent the problem, the branch-point series `−1 ± p − p²/3 + 11p³/72 − 43p⁴/540`
  when `q = 1 + ex < 2^(−40)`, else the lower end of the a priori interval) gives a candidate `n`
  that is never trusted.  From a rigorous enclosure `F` of `n eⁿ` (`mulBracketAny` of
  `expBracketAt`), `δ ≥ |x − n eⁿ|`, and a lower bound `D ≤ |(1 + t) eᵗ|` on an interval
  `I ∋ W, n` (`dist(−1, I) · derivLowerExp`, where `derivLowerExp = ⌊eⁿ⌋ (1 + a − n) ≤ eᵃ` reuses
  the candidate's exponential and `eᵗ ≥ 1 + t`, falling back to `eᵃ` at 64 bits when `a ≤ n − 1`),
  the mean value theorem gives
  `|W − n| ≤ δ / D` (`mul_abs_sub_le_abs_sub_mul_exp_W0/_Wm1`, via
  `Convex.mul_sub_le_image_sub_of_le_deriv`).  Three rounds, each shrinking `I` and so improving
  `D`, give an essentially optimal bracket (the first round may lose `lg(1/(1+a₀))` or
  `lg|ln y|` bits, the second recovers them).  One full-precision `exp` for the verification: a
  Lambert `W` costs about `3` exponentials plus the bracket of `e` for `x < 0`.
  *First version* (tripling schedule `64, 192, 576, …, W`, three 64-bit exponentials for `D`,
  `q` always re-enclosed): the candidate fell short of the working precision at 5000 bits (each
  Halley step loses a constant, and `2 compBits` near the branch point, so tripling is not
  saturated and the last step cannot recover; `lg|x − n eⁿ|` was `−3332` for `W = 5102`) and the
  bisection fallback ran — 480 s per call.  The doubling schedule with the loss margin fixes it
  (all probed cases saturate: `lg|x − n eⁿ|` at the width of the exponential bracket).
* **Provable convergence by a fallback.**  The Ziv certificate needs `width → 0` at every level.
  If the mean-value bracket is not narrower than the target `max(|a₀|, |b₀|) 2^(−w−1)`, the
  level falls back to `3W + 8` steps of bisection on the dyadic grid `2^e ℤ` (exact integer
  midpoints, regrid when `B − A ≤ 1`, each step shrinks by `3/4`: `gridBisectStep_spec`), the
  side of a grid point decided by a **certified search** over precisions `64 · 2^k`
  (`sideOf`: `m eᵐ ≠ x` since the roots are irrational and `m` is dyadic, so some precision
  decides; `findSome` runs the search with the erased certificate).  The fallback never runs in
  practice (all first attempts succeed in the tests), but it makes `lambertEps → 0` a theorem
  without any analysis of Halley's iteration.
* **A priori enclosures** (needed for `D` and the grid): `x/(1+x) ≤ W₀ ≤ x` (`x < 3`),
  `ln x − ln ln x ≤ W₀ ≤ ln x` (`x ≥ 3 > e`), `−1 + √(2q/e) ≤ W₀ ≤ −1 + √(2q)` (from `s²/2 ≤
  (s−1)eˢ + 1 ≤ e s²/2` on `[0, 1]`, the function being `∫₀ˢ t eᵗ`), `W₋₁ ≤ −1 − √(2q)`,
  `−1 − √(2eq) ≤ W₋₁` for `q ≤ 1/4` (from `e⁻ᵗt²/2 ≤ 1 − (1+t)e⁻ᵗ ≤ t²/2`, and `1 − 2/e > 1/4`
  to keep `t ≤ 1`), and `L − 1 ≤ W₋₁ ≤ L` with `L = ln y − ln(−ln y)` (`y = −x`; `g(L) ≤ x ≤
  g(L − 1)` by direct computation, the latter from `1 + ln v ≤ v ≤ (e − 1) v`).  The crude
  `2 ln y` was rejected: its `e^a` loses a factor `y`.
* **Domain and the branch point.**  `q = 1 + ex` from the bracket of `e`: the certified search
  `qEncl` decides `q < 0` (`NaN`) or `0 < lo ≤ q ≤ hi` (`exists_qAt_isSome`, since
  `1 + e r ≠ 0` for rational `r`), `qTight` recomputes the enclosure at `128 + 2 compBits` bits,
  and `compBits ≈ −lg(q)/2 + 2` extra working bits compensate the derivative `≈ √(2q)/e` near
  `−e⁻¹` (`lambertWork w = max (w + 10 + compBits) 64`).  The a priori ends are computed at
  `64 + 2 compBits` bits so that `−1 + √(2q/e)` does not collapse onto `−1` (if it did, the
  rounds would be skipped and the fallback would run — still correct).
* **Irrationality.**  `W e^W = x` rational with `W` rational nonzero gives `e^W = x/W` rational,
  against `irrational_exp_rat` (`Theory/Transcendental/Exp.lean`); `−e⁻¹` is irrational, so a float
  never sits on the domain boundary.  Hence both drivers are fuel-free.
* **Spec.**  `Spec.lambertW0`: `+∞ ↦ +∞`, `NaN` below `−e⁻¹` and at `−∞`, else `W₀`;
  `Spec.lambertWm1`: `0 ↦ −∞`, `NaN` at `±∞`, below `−e⁻¹` and for `x > 0`.
  `lambertW0PrecRound_eq`, `lambertWm1PrecRound_eq`.
* **Tests:** special values (including the 53-bit float nearest `−e⁻¹`, which lies *below* it
  and is `NaN`), 13 positive and 11 negative arguments for `W₀`, 12 for `W₋₁`, in the three modes
  with 120-digit references at the exact float arguments; the float one ulp above the nearest
  float to `−e⁻¹` (`q ≈ 1.17·10⁻¹⁶`, both branches, 53 and 200 bits); 200-bit `Ω = W₀(1)` and
  `W₋₁(−1/4)`.
* **Timings (2026-11-09, `az_float_lambert`, ms per call, median of 3; `Benchmark/AzBigExpFloatLambert.lean`).**
  `bp` is the float one ulp above the 53-bit float nearest `−e⁻¹` (`compBits = 28`).

  | bits | `W₀ 1/2` | `W₀ 1` | `W₀ 10¹⁰` | `W₀ −0.1` | `W₀ bp` | `W₋₁ −0.1` | `W₋₁ −2^−100` | `W₋₁ bp` | `exp` | `ln` |
  |---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
  | 53 | 0.441 | 0.430 | 0.765 | 0.678 | 1.228 | 0.975 | 0.930 | 1.219 | 0.124 | 0.066 |
  | 200 | 1.030 | 1.030 | 1.424 | 1.186 | 1.648 | 1.638 | 1.552 | 1.678 | 0.213 | 0.095 |
  | 1000 | 3.075 | 3.134 | 3.600 | 3.172 | 3.706 | 3.675 | 3.550 | 3.693 | 0.675 | 0.269 |
  | 5000 | 17.75 | 17.66 | 17.87 | 17.46 | 18.05 | 18.16 | 17.95 | 18.39 | 5.01 | 5.70 |

  About `3.5` exponentials at high precision (Halley `≈ 2`, the verification `1`, the rest the
  `e` bracket, the a priori logarithms and the Ziv bookkeeping); at 53 bits the fixed costs
  (the bracket of `e` for `x < 0`, two 64-bit logarithms for `x ≥ 3`, the `Float` seed) show,
  and the branch-point cases pay `compBits = 28` extra bits in every operation.  Before the
  schedule fix the 5000-bit `bp` and `−2^(−100)` cases took 480 s (fallback); the first fixed
  version (doubling from 64) cost 21 ms at 5000 bits, the retuned start `W / 2^k` 17.7 ms.
* **Rational arguments (2026-11-09, user request).**  `lambertW0RatPrecRound`,
  `lambertWm1RatPrecRound` (and `lambertW0Rat`, `lambertWm1Rat`): the pipeline was generalized
  to a target given by an *enclosure function* `xAt : Nat → AzBigExpFloat × AzBigExpFloat` (precision ↦
  floats below and above `x`, within `4|x| 2^(−P)`): `floatAt x = fun _ => (x, x)`,
  `ratAt q` = the `Floor`/`Ceiling` roundings.  The mean-value `δ` takes the enclosure's width
  (`mvtDelta`), the side test decides when the enclosures of `m eᵐ` and `x` are disjoint (both
  shrink, so the certificate still holds), `qBounds` uses `1 + d x₁ ≤ 1 + e x ≤ 1 + c x₂`, and
  the a priori enclosures read `x₁`/`x₂` (`ln x₁ − ln ln x₂` for large `x`; `ln(−x₂) ≤ ln(−x)`
  for `W₋₁`).  The three Ziv loops `lambertW0Pos`/`lambertW0Neg`/`lambertWm1Neg` are written
  once over `xAt` and a bundled proposition (`PosTarget`/`NegTarget`: the real target exists, is
  rational, enclosed, of the right sign — a Prop, so the loops stay computable) and proven once
  (`lambertW0Pos_eq`, …); the four drivers are instances.  Tests `Tests/LambertWRat.lean`:
  exact rationals in the three modes (120-digit references), `−3678794411/10¹⁰` just above
  `−e⁻¹` (`q ≈ 1.9·10⁻¹⁰`), `−3678794412/10¹⁰` below it (`NaN`), agreement with the float
  versions on exact arguments, 200 bits.
* **Reusable pattern.**  For an inverse function without a series: *verified bracket around an
  unverified candidate* (mean value theorem with an interval derivative bound) + *trivially
  convergent fallback* (grid bisection with certified comparisons) + *certified searches* for
  the finitely many decisions that need arbitrary precision.  The proofs never mention the
  numerical method that does the actual work.

## Irrationality of `cos q`, `sin q` (DONE 2026-11-09)

User request, as the groundwork for a fuel-free `cos`: "Let's do the necessary work for cos
irrationality first."  `Theory/Transcendental/Cos.lean`: `irrational_cos_rat`, `irrational_sin_rat`
(and `irrational_cos_int`).  Mathlib has no Lindemann–Weierstrass beyond the analytic lemma
`exp_polynomial_approx` (Hermite's approximation: for `f ∈ ℤ[X]`, `f(0) ≠ 0`, every large
prime `p` has `nₚ`, `gₚ ∈ ℤ[X]` with `|nₚ e^r − p gₚ(r)| ≤ c^p/(p−1)!` at the roots `r` of `f`),
which the repo had used for `e` (`Theory/Transcendental/Exp.lean`).  The same lemma at the conjugate
pair `±in` (`f = X² + n²`, roots algebraic integers) gives `cos n`: summing the two
approximations, `gₚ(in) + gₚ(−in)` is an integer (even powers only), `e^{in} + e^{−in} = 2 cos n`,
and a rational `cos n = c/d` makes `2c nₚ − p d m` an integer of modulus `< 1`, hence `0`,
hence `p ∣ 2c nₚ`, `p ∤ nₚ`, so `p ∣ 2c` — impossible for `p > 2|c|` when `c ≠ 0`; `c = 0`
is excluded by `cos 2n = −1`.  Rational arguments reduce to integers by Chebyshev
(`cos (num q) = T_{den q}(cos q)`, `T ∈ ℤ[X]`), and `sin q` by `cos 2q = 1 − 2 sin² q`.
(~190 lines; no new analysis — the Mathlib lemma does the work.)  Used at once by the
fuel-free `cos` below.

## `cos` for floats (DONE 2026-11-09, fuel-free)

User request: "implement cosine for AzBigExpFloat! Use DLMF, Brent–Zimmerman, or anything else you
need as a reference. Note that we have a rem function that we can use for argument reduction."
`AzBigExpFloat/CosBracket.lean`, `AzBigExpFloat/Cos.lean`, `Equiv/CosBracket.lean`, `Equiv/Cos.lean`,
`Tests/Cos.lean`: `cosPrecRound x p mode` (correctly rounded, exact comparison), `cos x`
(nearest at the precision of `x`); `Spec.cos : EReal → Option EReal` (`NaN` at `±∞`,
`cos 0 = 1`); `cosPrecRound_eq_liftVal`.

**Bracket** (`cosBracket x ex w`, working precision `W = cosWork ex w = w + 12 + max(ex, 0)`):

* *Reduction with `remExact`.*  `[lo, hi]` = `piBracket W`, `y = 2 lo` (a float), so
  `r' = remExact |x| y = |x| − k y` is exact, `k = ⌊|x| / y⌋ ≥ 0`, `0 ≤ r' < y`.  The true
  reduction `r = |x| − 2kπ = r' − 2k(π − lo)` lies in `[r' − E, r']` with the 64-bit ceiling
  `E = ⌈|x| ⌈hi − lo⌉⌉ ≥ 2k(π − lo)` (from `k ≤ |x| / (2 lo)` and `lo ≥ 1`), and
  `cos x = cos |x| = cos r` (`Real.cos_abs`, `Real.cos_add_int_mul_two_pi`).  Working at
  `W ≥ w + 12 + ex` makes `E ≤ 32 |x| 2^(−W) ≤ 2^(−w−7)`: the reduction costs exactly the bits
  of the exponent, as it must (no fancy Payne–Hanek — `π` at `W` bits is one Machin bracket).
* *Series at `m = r'/8 ∈ [0, π/4)`.*  The alternating Taylor series in interval arithmetic
  (`Encl`, all ends directed), `cosTerms W = W/4 + 2` terms beyond the first, tail bounded by
  the last term (the terms decrease for `|m| ≤ 1`: `Antitone.alternating_series_le_tendsto`
  and `tendsto_le_alternating_series` on `Real.hasSum_cos`), then
  `cosTerm m N ≤ 1/(2N)! ≤ 2^(1−2N) ≤ 2^(−W/2)`.
* *Lipschitz widening* by `E/8` (`Real.abs_cos_sub_cos_le`) to enclose `cos (r/8)`, then three
  double-angle steps `cos 2θ = 2 cos² θ − 1` (`cosDouble`): the first two on nonnegative
  enclosures (`θ ∈ (−2^(−10), π/2)`, lower end clamped by `enclClamp0`), the last through
  `|cos (r/2)|` (`enclAbs`), since `2|c|² − 1 = 2c² − 1`.

**Proof structure** (`Equiv/CosBracket.lean`, ~770 lines, compiled with a handful of
fixes).  Width-tracking enclosure predicates `IsEnclW a x δ`, `IsEncl0W a x δ` (nonnegative
lower end) with one lemma per interval operation: `IsEncl0W.mul` (values `≤ 1`, widths `≤ 1`:
`δ + ε + δε + 16u`, `u = 2^(−W)`), `IsEncl0W.div_nat` (`(δ + 8u)/n`), `IsEnclW.sub0`/`add0`
(`δ + ε + 8(M+1)u` for magnitudes `≤ M`), `IsEnclW.widen0`, `enclClamp0_spec`, `enclAbs_spec`,
`cosDouble_spec` (`6δ + 80u` for `δ ≤ 1/8`).  Loop invariant `cosSeriesLoop_spec`: the term
enclosure has width `≤ 80u` (contraction `(112u + 1280u² + 8u)/2 ≤ 80u`), the partial sum
`≤ 112 i u`, `pos = true ↔ Even i`; `cosSeries_spec` has width
`cosSeriesEps W = 112 W u + 2·2^(−W/2) + 184u`.  `cosBracket_spec` (for any `x` with
`|x| < 2^ex`, `w ≥ 64`): width `cosEps ex w = cosEpsW ex (cosWork ex w)`,
`cosEpsW ex W = 216 (cosSeriesEps W + 8·2^ex u + 24u) + 3440u` — `≈ 2^(−w−3)` in practice
(probe: widths within a bit of `2^(−w)` for `cos 1/2`, `cos 100`, `cos 10¹²`, `cos 2^(−100)`,
`cos 1` at 264 bits).  `tendsto_cosEps` via `tendsto_self_mul_const_pow_of_lt_one` and
`Tendsto.comp` with `W/2 → ∞`; the certificate `cosApprox_isSome_exists` from
`exists_isSome_of_irrational_threshold` + `irrational_cos_rat` (float values are rationals,
`exists_rat_of_toVal`).  Ziv start `p + zivGuardBits`, threshold 64.

**Gotchas.**  `rw [← hu] at hlof` fails on `FloorOf W x r` (the `2^(−W)` is inside the
definition) — rewrite after taking `.ge`/`.le`.  `pow_le_pow_of_le_one (by norm_num) …`
leaves the bound as a metavariable when the target is `≤ 1/2`-style — prove such numeric
facts with `norm_num` directly.  Width lemmas with a magnitude parameter `M` need `(M := 2)`
when the first magnitude hypothesis is a composed term.  `Real.abs_cos_le_one` is already
`|cos x| ≤ 1` (no `abs_le.mp`).

Tests: 240-digit Python references (Machin `π`, exact reduction with `Decimal`, Taylor series)
at the exact float arguments (`22/7`, `−7/5` as their 53-bit floats), rounded with exact
rationals; `cos` of the 53-bit float nearest `π` is `−1` (`.lt`), `cos 2^(−100) = 1` (`.gt`);
200-bit `cos 1`, `cos 100` by `toString`.  UNTIMED; the cost is one `piBracket W` + a
`W/4`-term interval series + a few products (`O(W)` operations of `W` bits — a binary-splitting
or `exp`-style chunked series would be the next step if timing matters).  Not done: `sin`,
`tan`, `sincos`.

**Rational argument** (user request 2026-11-09, DONE same day): `cosRatPrecRound q p mode`,
`cosRat q p` (`AzBigExpFloat/CosRat.lean`, `CosRatBracket.lean`, Equivs, `Tests/CosRat.lean`).
`cosRatBracket q w`: with `eq = ratExpBound q` (`|q| < 2^(eq−1)`, so the floor float also has
`|⌊q⌋_W| < 2^eq`) and `W = cosWork eq w`, the float bracket `cosBracket ⌊q⌋_W eq w` widened
(`Encl.widen`) by the 64-bit ceiling of `⌈q⌉_W − ⌊q⌋_W ≥ |q − ⌊q⌋_W|` (Lipschitz); width
`cosRatEps q w = cosEps eq w + 8·2^eq 2^(−W) + 24·2^(−W)`.  `cos 0 = 1` exactly; otherwise the
certificate is `irrational_cos_rat` at `q.toRat ≠ 0` (`coe_toRat_ne_zero_of_num_ne_zero`).
`cosRatPrecRound_eq : = roundVal p mode (Spec.cos q)`.  ~40 lines of definitions, ~120 of
proof; the widen lemma `IsEnclW.widen0` from the float proof did all the work.  Test note:
`cos (−7/5)` at the exact rational and at the 53-bit float nearest `−7/5` differ in the last
place (`…6023` vs `…6027`) — a good discriminating test for rational-argument variants.

## `cos (2π x / u)` with an integer period (DONE 2026-11-09, fuel-free)

User request, after Malachite's `cos_with_period_prec_round(x, u, prec, rm)` ("computes
`cos(2πx/u)`; this allows for easily using degrees or other integer subdivisions of the circle.
You'll need to account for more rational outputs").  `AzBigExpFloat/CosWithPeriod.lean`,
`CosWithPeriodBracket.lean`, Equivs, `Tests/CosWithPeriod.lean`, and the analytic core
`Theory/Transcendental/Niven.lean`: `cosWithPeriodPrecRound x u p mode` (`u : UInt64`; `u = 0`, `NaN`,
`±∞` give `NaN`; `x = 0` gives `1`), `cosWithPeriod x u`; `Spec.cosWithPeriod : EReal → ℕ →
Option EReal`; `cosWithPeriodPrecRound_eq`.

**Exact reduction.**  `x = ±m 2^E` (`E = e − size m`), so `x/u = ±m 2^E/u` and
`periodFrac m E u = frac(m 2^E / u)` is computed as a reduced `AzRat` (`ofAzNats`):
`((m mod u)(2^E mod u) mod u)/u` for `E ≥ 0` (`powTwoMod`, square-and-multiply; since
2026-11-10, see below), `(m mod u 2^(−E)) / (u 2^(−E))` for `E < 0`
(`periodFrac_spec`: `m 2^E / u = k + r`, `0 ≤ r < 1`).  `cos (2π x/u) = cos (2π r)` by
evenness and periodicity.

**The rational outputs — Niven's theorem.**  `cos (2πr)` for rational `r` is rational exactly
when the reduced denominator of `r` is `1, 2, 3, 4, 6` (values `1, −1, −1/2, 0, 1/2`).  Proof in
`Theory/Transcendental/Niven.lean`, from first principles with Mathlib's integral-closure API:
`2 cos (2πr) = e^{2πir} + e^{−2πir}` is a sum of roots of unity (roots of `X^den − 1`), hence an
algebraic integer (`isIntegral_two_cos_two_pi_mul_rat`); a rational algebraic integer is an
integer (`IsIntegrallyClosed ℤ` from `GCDMonoid.toIsIntegrallyClosed`, through
`isIntegral_algebraMap_iff` for `ℚ → ℝ` and `ℝ → ℂ`), of modulus `≤ 2`, so a rational
`cos (2πr)` is in `{−1, −1/2, 0, 1/2, 1}` (`cos_two_pi_mul_rat_mem_of_rat`); each value forces
the denominator (`Real.cos_eq_one_iff`, `cos_eq_zero_iff`, `cos_eq_cos_iff` at `π/3`, `2π/3`,
with `Rat.den_div_eq_of_coprime` and explicit Bézout witnesses `⟨u, v⟩` for `IsCoprime`), giving
`irrational_cos_two_pi_mul_rat` (den `∉ {1,2,3,4,6}`); conversely `cos_two_pi_mul_rat_of_den_eq_*`
give the five values (numerator residues by `omega` from `¬ p ∣ num` for the primes `p ∣ den`).
~230 lines.  The driver tests the AzNat denominator against `AzNat.ofNat 1, 2, 4, 3, 6`
(`DecidableEq AzNat`) and returns `setPrecRound` of `one`, `−one`, `zero`, `∓ one <<< −1`;
otherwise the Ziv loop on `cosPeriodApprox r` is certified by the irrationality.

**Bracket** (`cosPeriodBracket r w`, `W = cosWork 3 w`): `t = ⌊2 ⌊r⌋_W · lo⌋_W` with `lo` the
lower end of `piBracket W` satisfies `0 ≤ 2πr − t ≤ 48·2^(−W)` (three nonnegative pieces:
`2r(π − lo)`, `2 lo (r − ⌊r⌋_W)`, the product rounding), `|t| < 8`, so `cosBracket t 3 w`
widened by the exact float `2^(6−W)` encloses `cos (2πr)` (Lipschitz; `IsEnclW.widen0` again);
width `cosPeriodEps w = cosEps 3 w + 152·2^(−W)`.  Everything downstream of the float `cos` was
reused unchanged.

**Gotchas.**  Projecting `.2.2.1` out of an `∃`-lemma inside a `def` is rejected by the kernel
("invalid projection") — obtain the components in a `by` block for the proof argument instead.
`Int.toInt`-style model functions are fine in code for exponents, but `E = e − size m` was
kept as an `AzInt` (`sign`/`abs` dispatch) so the shift amounts are `AzNat.toNat` of small
numbers only.  `pow_le_pow_of_le_one (by norm_num) …` and `den_eq_of_coprime_den (by norm_num)`
leave metavariables when the numeral is determined by a later argument — put the determining
hypothesis first or name the implicit arguments.  `norm_num` on an `EReal` coercion goal pushes
casts the wrong way; prove the real identity first.  `toVal_half` already exists (`u >>> 1`);
the new one is `toVal_one_half`.

Tests: degrees (`u = 360`) and turns, all five exact values (and at 7 bits), the 53-bit float
nearest `1/3` of a turn (whose cosine is one ulp off `−1/2`: the exact-denominator test must
see the float, not the intended rational), `2^(−100)` and `1/(2^64 − 1)` turns (round to `1`),
`(10^15 + 1)°`, directed modes, 200-bit `cos (2π/7)` and `cos 1°`.  UNTIMED.  Not done: `sin`
with a period, the rational-`x` variant (would be `periodFrac` on `num/(den u)`).

## `cos (2π q / u)` for a rational `q` (DONE 2026-11-10, fuel-free)

User request: "a variant of cosWithPeriod that takes an AzRat" (`u` stays a `UInt64`).
`AzBigExpFloat/CosRatWithPeriod.lean`, `Equiv/CosRatWithPeriod.lean`, `Tests/CosRatWithPeriod.lean`:
`cosRatWithPeriodPrecRound q u p mode`, `cosRatWithPeriod q u p`;
`cosRatWithPeriodPrecRound_eq : = roundVal p mode (Spec.cosWithPeriod q u)`.  Only the
reduction is new: `periodFracRat q u = (n mod d u)/(d u)` for `q = ±n/d` (reduced by
`ofAzNats`; `periodFracRat_spec`: `|q|/u = k + r`, `0 ≤ r < 1`).  Everything else is the float
variant's machinery unchanged: the Niven denominators `1, 2, 4, 3, 6`, `cosPeriodApprox r`
with its certificate, and `cosTiny?` at `ratExpBound q + 2` (`|2πq/u| < 8|q| < 2^(eq+2)`)
before the reduction.  New exact cases no float reaches: `1/3` and `1/6` of a turn.
(~60 lines of definitions, ~100 of proof.)  Gotcha: a `have` between the `match` and the `let`
in the definition needs `dsimp only` before `split_ifs` in the proof.

## `cos (π x)` (DONE 2026-11-10)

User request: "the equivalent of Malachite's cos_pi(_prec_round), which computes cos(pi x).
This is just a special case of the with-period functions.  Also include a variant that takes
AzRat."  `AzBigExpFloat/CosPi.lean`: `cosPiPrecRound x p mode := cosWithPeriodPrecRound x 2 p mode`,
`cosPi x`, `cosPiRatPrecRound q p mode := cosRatWithPeriodPrecRound q 2 p mode`,
`cosPiRat q p`.  `Equiv/CosPi.lean`: `Spec.cosPi` (`NaN` at `±∞`),
`Spec.cosWithPeriod_two : cosWithPeriod a 2 = cosPi a`, `cosPiPrecRound_eq_liftVal`,
`cosPiRatPrecRound_eq`.  Exact at integers (`±1`), half-integers (`0`) and, for rationals,
thirds (`±1/2`).  Tests include `cos (π ⌊1/3⌋₅₃) = 1/2` with `.lt` and an 80-bit argument near
`10²⁰`.

## Tiny arguments of `lnP1` and the `log_b (1 + x)` family (DONE 2026-11-10)

Report from the Malachite side: `lnP1 (2^(−2^30))` ran for over six minutes — every `…P1`
driver started its Ziv loop at `p + 64 + leadingZeroBits e` bits (`≈ 2^30`), since the bracket
is `ln ⌊1 + x⌋_w`.  Fix, from `x − 2x² ≤ ln (1 + x) ≤ x` for `x ≥ −1/2`
(`sub_two_mul_sq_le_log_one_add`, from `1 − 1/y ≤ ln y`):

* **`lnP1`** (`lnP1Tiny?`, tried before the loop in `lnP1PrecRoundCore`, so the `With` variant
  has it too): for `e ≤ −(w + 8)`, `w = max p q + 64` (`q` the precision of `x`), the value
  `−ln (1 + x)` lies in `(−x, −x + 2x²]`; one `roundingPossible` test on
  `[−x, ⌈−x + 2|x| 2^e⌉_{w+8}]` in the negated mode, result negated (`roundVal_neg`,
  `roundingPossible_eq'`).  The negation is the point: the Ziv test is for `(l, h]`, and in
  `[x − 2x², x)` the exact end `x` — usually a `p`-bit float, a boundary — would sit at the
  closed side and the test would never pass.  The test cannot fail here (`x` has at most `w`
  bits, so no `(p+1)`-bit float lies within one `(w+8)`-bit ulp above `−x`), but nothing
  relies on that: `none` falls through to the loop.
* **`log2P1`, `logBaseP1`, `logBasePow2P1`, `logBaseFloatP1`, `logBaseRatBaseP1`** (and the
  `With` variants): the shared float bracket is now `lnP1BracketOf F x w`, which for
  `e ≤ −(w + 8)` is `[⌊x − 2|x| 2^e⌋_{w+8}, x]` (no logarithm) and `F ⌊1 + x⌋_w` otherwise;
  `lnP1BracketOf_spec` has the same conclusion as `lnFloorBracket_spec` (the tiny width is
  `≤ 4·2^(−w) ≤ lnRatEps`), so each downstream proof changed by one line.  The start precision
  is `lnP1Start e p` = `p + 64` when `e ≤ −(p + 72)`, else the old value.  These values are
  irrational multiples, so the plain bracket has no boundary problem.

All six at `x = 2^(−2^30)`, `p = 53`: immediate (the whole probe file, 12 evaluations, 2.6 s of
interpreter including imports).  Tests added to the six `Tests/…P1` files.  Residual: if the
tiny bracket of a `log_b` relative fails at every level up to `−e` (relative gap to a boundary
below `2^e`; probability `≈ 2^(−64)` per level) the loop reaches the old precision.

**The same fix for `cos`** (user: "Please make the same fix for cos", DONE 2026-11-10):
`cos x ∈ [1 − x²/2, 1)` has the boundary `1` at the closed side, so the loop needed
`w ≈ 2|e|`.  `cosTiny? e p mode` (`AzBigExpFloat/CosBracket.lean`): for `|v| < 2^e`,
`e ≤ −(p + 72)`, one `roundingPossible` test on `[−1, ⌈−1 + 2^(2e)⌉_{p+72}]` in the negated
mode, negated — nothing is computed from the argument.  `cosTiny?_eq` holds for any `|v| < 2^e`
with an irrational cosine, so the three drivers share it: `cosPrecRound` at the exponent of
`x`; `cosRatPrecRound` at `ratExpBound q` (no rational-to-float rounding at all);
`cosWithPeriodPrecRound` at `e + 3` (`|2πx/u| < 8·2^e`), BEFORE `periodFrac` (which would
build a `|e|`-bit denominator), with irrationality from the new
`irrational_cos_two_pi_mul_rat_of_small` (`0 < r < 1/6` forces `den r > 6`).
`expM1` already has a tiny bracket with the exact end at the open side.

## Huge powers of two in `log₂ (1 + x)` and the power-of-two-base family (DONE 2026-11-10)

Second report from the Malachite side: `log2P1PrecRound (2^(2^30 − 98)) 52` hangs.  Their
analysis was right: for `x = 2^K`, `log₂ (1 + x) = K + ε` with `ε = log₂ (1 + 2^(−K))`, and `K`
is a rounding boundary, so the Ziv loop needs about `K` bits to see the side.  (Only `x = 2^K`
exactly: any other float within `q` bits has `1 + x` at relative distance `≥ 2^(−q)` from a
power of two.)  Fix `log2P1Pow2Fast? x k p mode` (`AzBigExpFloat/Log2Bracket.lean`): for
`x = 2^K` (`isPowerOfTwo` on the significand), the value `(K + ε)/k` with
`0 < ε ≤ 2^(1−K)` (`logb_two_one_add_zpow`) is rounded by one `roundingPossible` test on
`(K/k, ⌈⌈K/k⌉ + 2^(1−K)⌉_{p+72}]` — the lower end is the EXACT quotient as a `Roundable`
(`divPrecRound (ofAzInt K) (ofAzInt k)`), at the open side; for `k < 0` the negated value in the
negated mode.  The correctness lemma needs no irrationality (strict lower end,
`roundingPossible_eq'` with `Or.inl`).  When `K/k` is a boundary the test passes (the ceiling is
exact); when it is not, the test may fail and the Ziv loop resolves it at `p + 64` as before.
Wired into `log2P1` (`k = 1`), `logBasePow2P1`, `logBaseP1` for `b = 2^k`, and — BEFORE their
exactness tests — `logBaseFloatP1` (`b = 2^(eb−1)`) and `logBaseRatBaseP1`
(`AzRat.checkedLogBase2 b`).  All at `x = 2^(2^30 − 98)`: 1–3 ms.

**Huge integer `x`, base not a power of two** (user: "Let's implement that shortcut as well",
DONE 2026-11-10).  The exactness tests ended in `AzNat.checkedLogBase c (x + 1)`, which computes
powers of `c` of the size of `x + 1` (`≈ 2^30` bits).  The shortcut went into `checkedLogBase`
itself, so every caller benefits and no driver changed:
`notPowGuard b n := 2 size b + size (size n) < v₂(n − 1) + 3` (one subtraction and a
trailing-zero count), sound by `not_eq_pow_of_twoAdic_gt` — if `n = b^e` then
`v₂(b^e − 1) + 3 ≤ 2 size b + size e` (the lifting-the-exponent lemma
`padicValNat_two_pow_sub_one_le`, MOVED from `AzBigExpFloat/Equiv/PowBracket` to the new
`AzNat/Equiv/TwoAdicPow.lean`) and `e < size n`; even `b` and `e = 0` have `v₂ = 0`.
`checkedLogBase := if notPowGuard then none else checkedLogBaseCore`; the two `iff` specs are
unchanged in statement, so nothing downstream needed re-proving (the plan's worry about the
`…Exact?_none ⇒ irrational` lemmas did not materialize).  Timings at `x = 2^(2^30 − 98)` and
`3·2^(2^30)`, 52 bits, in the INTERPRETER: `logBaseP1 x 10`, `logBaseFloatP1 x 3`,
`logBaseRatBaseP1 x 3`: ≈ 4 s (was: no return in 40 s; the time is the interpreted
trailing-zero scan over 16 M limbs and the materialization of `x + 1` — compiled code will be far
faster, UNMEASURED); bases with an even part (`6`, `3/4`, `3/2`, `1/10`): 0.15–0.2 s.  Not
done: avoiding the `|e|`-bit integer altogether (a guard on `(i, o)` before `onePlusDyadic` /
`toAzRat?`).

## Lambert `W` on extreme arguments (DONE 2026-11-10)

User: "Do you anticipate any potential issues with evaluating either branch of Lambert W on
extreme inputs?" — probed, two problems found and fixed (interpreter timings, 53 bits;
`W₀(1)` = 27 ms):

1. **Tiny arguments of `W₀`** (`2^(−2000)`: 14 s; `2^(−4000)`: 60 s; `2^(−2^30)`: never).
   `W₀ x = x − x² + ⋯` sits just below the float `x`, at the closed side of the Ziv test, as
   for `lnP1`.  Fix `lambertW0Tiny? nx nxHi e w p mode` (`LambertWBracket.lean`): `−W₀ x ∈
   (−x, −x + 4x²]` from the new `lambertW0_tiny_bounds` (`x − 4x² ≤ W₀ x < x` for
   `0 < |x| ≤ 1/8`; from `W e^W = x`, `1 + W ≤ e^W`, and `x/(1+x) ≤ W₀ x ≤ x` for `x ≥ 0`),
   one negated `roundingPossible` test with `−x` given by a `Roundable` — `setPrecRound (−x)`
   for floats (`w = max p q + 64`), `ofAzRatRound (−q)` for rationals (`e = ratExpBound q`) —
   so one lemma `lambertW0Tiny?_eq` serves both drivers and needs no irrationality.
   Now 2–5 ms at every exponent.
2. **Arguments outside the `Float` range where `|W|` is large** — huge `x` for `W₀`, `x → 0⁻`
   for `W₋₁` (`2^(±2^30)`, `2^(±2^62)`: 11–14 s).  PROFILE: every stage was fast, but the
   mean-value bracket did not shrink (width `2^5` against a target `2^(−88)`), so the bisection
   fallback ran.  Cause: `seedFloat` returns `none` when `toFloat64 x` overflows or underflows,
   and the fallback seed was the MIDPOINT of the a priori interval (width `≈ ln ln x`); Halley's
   iteration on `w e^w = x` moves only about `2` per step while `|w e^w − x|` is not small
   against `|x|`, and `halleyRefine` has only `log₂(W/64) + 1` steps.  Fix `logSeed`: solve
   `w + ln |w| = ln |x|` (the same equation in logarithms) by four Newton steps from
   `l − ln |l|`, at `64 + exponent(l)` bits (a 64-bit seed for `|w| ≈ 2^62` has absolute error
   `≈ 1/4`, again too coarse — found by the second probe); for a tiny argument of `W₀` the seed
   is `x`.  The candidate is unverified by design, so NO proof changed.  Now ≈ 0.1 s (3–4× an
   ordinary call).  The tiny rational case (`1/(3·2^20000)`: 27 s) was a third cause, see below.

**Found on the way: `exp` itself stalls on tiny arguments** (fixed in the next section; this
was what made the tiny rational Lambert case slow — Halley's `expPrecRound` at
`w ≈ 2^(−20001)`).

## Extreme arguments of the `exp` and `pow` families (DONE 2026-11-10)

User: "Yes, please investigate the other functions next."  Survey script (scratch
`survey.sh`): every driver in its own process with a time limit, at `2^(−K)` for growing `K`,
then the log/root/pow drivers at `2^(±2^30)`.  Four classes of stall found and fixed
(interpreter, 53 bits):

1. **Value `1 ± tiny`** — `exp`, `expRat`, `pow2`, `pow2Rat`, `powBase`, `powBaseRat` (hence
   `pow10*`), `pow`, `ratPow`, `powRat`, `ratPowRat` at a tiny exponent (`2^(−3000)`: 0.9–2 s
   each, quadratic growth).  One helper `expNearOne? pos E p mode` (`ExpApprox.lean`): for a
   real `v ≠ 0` of known sign with `|v| < 2^E`, `E ≤ −(p + 72)`: `exp v ∈ (1, 1 + 2^(E+1)]` or
   `−exp v ∈ (−1, −1 + 2^(E+1)]`, one `roundingPossible` test, nothing computed from `v`.
   `expNearOne?_eq` (no irrationality: strict end); `expNearOne?_rpow_eq` for `B^y` (`B > 0`,
   `B ≠ 1`, `|ln B| ≤ N`, `|y| < 2^Ey`, signs as Booleans, exponent bound
   `nearOneExp Ey N = Ey + size N`); `expNearOne?_natBase_eq` (`N = 64`).  Bounds on `|ln B|`
   already existed (`abs_log_finiteVal_le`, `abs_log_div_le`).  New early helpers:
   `ratTinyExp q` with `abs_toRat_lt_ratTinyExp`, `toRat_sign_iff`, `finiteVal_sign_iff`,
   `abs_toInt_cast`, `abs_mul_log_nat_lt`; `lt_eq_true_iff`/`le_eq_true_iff` moved to
   `Equiv/Compare`.  Placed BEFORE the exactness tests (`powExact?` iterates `J` square roots
   for `y = N/2^J`; `powBaseExact?` was 0.5 s at `2^(−100000)`).  Now 0–6 ms at every exponent.
2. **`b^x − 1` at a tiny `x`** — `pow2M1`, `pow2M1Rat`, `powBaseM1`, `powBaseM1Rat` (the
   brackets compute `x ln b` to an ABSOLUTE accuracy: precision `w + |e|`, or a Ziv start above
   `|e|`).  `expM1Tiny?` (`ExpM1Tiny.lean`): `v < exp v − 1 ≤ v + v²` with `v = x λ` bracketed by
   outward products of floats around `x` with the bracket of `λ = ln b` at `p + 72` bits;
   `expM1TinyRat?` for a rational `x`.  No irrationality needed.  5–10 ms (floats),
   0.6 s for a rational with a `10^5`-bit denominator (linear in the input).
3. **`x^y` with a huge or tiny base** (`(3·2^(2^30))^(1/3)`: no return).  The Ziv start
   `powW₀ ey eb = 88 + max(ey, 0) + |eb|` was LINEAR in the exponent of the base, an artefact of
   the proof that the width bound `mulLnEps` is below `1`; the bound is polynomial in `|eb|`,
   so `powW₀ := max(ey, 0) + min(88 + |eb|, 110 + 6 size(|eb| + 24))` with the new
   `mulLnEps_le_inv256_of_size` (`2^59 w^5 2^(5a) ≤ 2^w` from `w ≥ 110 + 6a`).  The `min` keeps
   the old start for ordinary bases (the first version, without it, raised it from 117 to 140
   bits at `p = 53`).  35 ms.
4. **`log_b` of a huge integer, base not a power of two** (`log₁₀ (2^(2^30))`): the integer
   exactness test again; `x` itself (not `x + 1`) is `m 2^t`, where the lifting-the-exponent
   guard says nothing.  Second guard `AzNat.valuationGuard b n`: if `n = b^e` then
   `v₂(n) = e v₂(b)` and `(size b − 1) e < size n ≤ size b · e + 1`
   (`not_eq_pow_of_valuation`).  ≈ 3.8 s interpreted (two trailing-zero scans of 16 M limbs and
   the materialization), compiled UNMEASURED.

Checked and fine: `ln`, `log2`, `lnP1`, `sqrt`, `cbrt` at `2^(±2^30)`; `exp`, `expM1`, `pow2` at
`±2^40` (12–17 ms).  INHERENT, not addressed: `exp x`, `b^x` for `|x| ≈ 2^E` need about `E`
extra bits of `ln 2` (the result's exponent is `x / ln 2`), so `exp (2^(2^30))` is out of reach
with an unbounded exponent range.

Tests: every driver has guards at `2^(−2^30)` (floats) or `1/(3·2^1000)` (rationals) in the
three modes and both signs; the `−1` variants are cross-checked against the ordinary path at
`2^(−100)` rescaled; the huge-base powers against `√3`, `∛3` rescaled.

## The Dottie number (DONE 2026-11-10, fuel-free)

User request: "implement the Dottie number, following the patterns established by the other
constants."  `d = 0.739085…`, the solution of `cos x = x`.  `Theory/Transcendental/Dottie.lean`,
`AzBigExpFloat/DottieBracket.lean`, `AzBigExpFloat/Dottie.lean`, Equivs, `Tests/Dottie.lean`:
`dottiePrecRound p mode`, `dottie p`; `dottiePrecRound_eq_liftVal₀` against the real
`Azurite.dottieNumber` (`exists_cos_eq_self` by the intermediate value theorem on `[0, 1]`,
`eq_dottie_of_cos_eq` for uniqueness).

* **Irrationality for free**: a rational `d ≠ 0` would make `cos d = d` rational, against
  `irrational_cos_rat` — so the loop is certified without fuel.
* **Verification by the residual**: `|n − d| ≤ |n − cos n|` for `n ∈ [0, 1]`
  (`abs_sub_dottie_le`: `cos` decreases there, so `n − d` and `d − cos n` have the same sign —
  no derivative needed).  `dottieMvt n W = [n − δ, n + δ]` with `δ ≥ |n − cos n|` from
  `cosBracket n`; width `≤ 4 |n − d| + 2 cosEps + 40·2^(−W)`.
* **Candidate (unverified)**: Newton on `x − cos x` with `sin x = √(1 − cos² x)`, from the
  `Float` seed, precisions `P + 16`, `P = 64, 128, …` while `P < W`, then `W + 16`.
  FIRST VERSION used Lambert's cubic schedule test (`W ≤ 2P`) and a start of 45: the last
  step fell short (width `2^(−214)` at `w = 264`, `2^(−757)` at `w = 1064`) — for a QUADRATIC
  iteration the last step must start from `≥ W/2 + 16` bits, i.e. the test is `W ≤ P` and the
  entry invariant `a ≥ P/2 + 16` (so `P₀ = 64` for a 53-bit seed).  Now `2^(−w−6)`.
* **Provable convergence** (needed for the certificate, never run): if the bracket around the
  candidate is wider than `2^(−w)`, `8W` steps of `x ← ⌊cos x⌋` clamped into `[0, 1]`
  (`dottieIter`), contracting by `9/10` (`abs_cos_sub_dottie_le`, from
  `cos x − cos d = −2 sin((x+d)/2) sin((x−d)/2)` and `sin 1 ≤ 9/10` by `Real.sin_bound`),
  so `(9/10)^(8W) ≤ 2^(−W)`.  Far simpler than Lambert's grid bisection with certified sides:
  a contraction with an explicit constant needs no sign decisions at all.

All five files compiled on the first build.  Interpreter: the bracket takes 46 ms at 53 bits,
0.14 s at 264, 1.6 s at 1064 (dominated by `cos`, which is `O(W)` interval steps — UNTIMED
compiled).  Tests: 1–64 bits in three modes against a 160-digit Newton reference, 300-bit
decimal, the fallback bracket containing the candidate's, `cos d = d` at 200 bits.

## `sin` for floats (DONE 2026-11-10, fuel-free), and the series precision of `cos`

User request: "implement sine for AzBigExpFloat.  Take extreme inputs into account."
`AzBigExpFloat/SinBracket.lean`, `AzBigExpFloat/Sin.lean`, Equivs, `Tests/Sin.lean`: `sinPrecRound x p mode`,
`sin x`; `Spec.sin`; `sinPrecRound_eq_liftVal`.  `sin NaN = sin (±∞) = NaN`, `sin 0 = 0`.

* **Bracket by the cosine machinery at a shifted centre.**  The tail of `cosBracket` was
  factored out as `cosTail s E V` (series of `cos (s/8)`, Lipschitz widening by `E/8`, three
  doublings) with `cosTail_spec`: it encloses `cos t` for every `t` within `E` of the float
  `s`, given `|s| ≤ 8` and `t/8, t/4 ∈ [−π/2, π/2]`.  Then `sin |x| = sin r = cos (r − π/2)`
  for the true reduction `r`, and `t = r − π/2` lies within
  `E₂ = E + ⌈hi − lo⌉ + 2^(4−V)` below `s = ⌈r' − lo/2⌉_V`.  No sine series, no signed interval
  products.  Oddness: `sinApprox neg` negates and swaps the ends for `x < 0`
  (`sin_eq_of_neg_iff`, `finiteVal_neg_iff`).  Certificate from `irrational_sin_rat`.
* **Tiny arguments** (`sinTiny?`, `e ≤ −(max p q + 72)`): `−sin |x| ∈ (−|x|, −|x| + |x|³]`
  (`Real.sin_lt`, `Real.sin_gt_sub_cube`), one `roundingPossible` test with `−|x|` at the open
  side; for `x > 0` in the negated mode with the result negated, for `x < 0` directly.
  2 ms at `2^(−2^30)`.
* **Huge arguments — found by probing, and it was `cos`'s problem too.**  `sin`/`cos` of
  `2^1000`: 0.6 s; of `2^4000`: 15 s.  The whole bracket ran at the reduction precision
  `W = w + 12 + e`, so the series had `(w + e)/4` terms of `w + e` bits.  Only `π` and the exact
  remainder need `W`: the remainder is now rounded to the SERIES precision `V = w + 12`
  (`s = ⌈r'⌉_V` for `cos`), the rounding error `16·2^(−V)` joining the slack, and `cosTail`
  runs at `V`.  The width bounds became exponent-free (`cosEps _ w = cosEpsW (w + 12)`,
  `2^e 2^(−W) ≤ 2^(−V)` absorbs the reduction error); the signature `cosEps ex w` was kept, so
  `cosRat`, `cosWithPeriod`, `cosPi` and the Dottie number needed no change.  Now 40 ms at
  `2^1000`, 0.28 s at `2^4000`.  At `2^100000`: 64 s in the interpreter, of which the profile
  shows the `π` bracket is essentially all (8.2 s of 8.7 at `2^30000`) — inherent: `sin x`
  needs `x mod 2π`.  Compiled `π` is far faster (12.6 ms at 20000 bits); UNMEASURED here.
* **Near a multiple of `π`** (`sin` of the 53-bit float nearest `π`, `≈ 1.2·10^(−16)`): the
  loop resolves it in 15 ms (the result is small, so the absolute bracket needs about 53 more
  bits; bounded by the precision of `x` plus its exponent).

Gotchas: `sinBracket_spec` and the rewritten `cosBracket_spec` need
`set_option maxHeartbeats 800000`; `2lo < 8` for `|s/8| ≤ 1` needs `Real.pi_lt_d2`, not
`π ≤ 4`; the smallness `E₂ ≤ 1/128` needs `2^(−w−12) ≤ 2^(−20)`, not `≤ 1/4096`.
Not done: `tan`, a combined `sinCos`.

## `sin q` for a rational `q` (DONE 2026-11-10, fuel-free)

`AzBigExpFloat/SinRatBracket.lean`, `SinRat.lean`, `Equiv/SinRatBracket.lean`, `Equiv/SinRat.lean`,
`Tests/SinRat.lean`: `sinRatPrecRound q p mode`, `sinRat q p`;
`sinRatPrecRound_eq : = roundVal p mode (Spec.sin q)`.

* Bracket: `eq = ratExpBound q`, `W = cosWork eq w`, floats `⌊q⌋_W ≤ q ≤ ⌈q⌉_W`, centre `c` the
  one nearer zero (same sign as `q`, so no case split on the sign of the centre);
  `sinBracket c eq w` encloses `sin |c|` and `|sin |q| − sin |c|| ≤ |q − c| ≤ E` with
  `E = ⌈⌈q⌉_W − ⌊q⌋_W⌉₆₄` widens it (`IsEnclW.widen0`); width
  `sinRatEps q w = sinEps eq w + (8·2^eq + 24)·2^(−W)`.  `sinRatApprox` negates and swaps the
  ends for `q < 0` (`sin_toRat_eq`).
* Tiny path (`|q| < 2^e`, `e ≤ −(p + 72)`): `sinTinyCore?` tests
  `−sin |q| ∈ (−|q|, ⌈⌈−|q|⌉ + 2^(3e)⌉]` with `−|q|` as the rounding procedure of the rational
  `negAbsRat q` at the open end; one `roundingPossible` call, no `π`, no series.
* Totality: `irrational_sin_rat` (every nonzero rational), certified Ziv loop.
* Timings (interpreter, 53 bits): `1/3` 22 ms, `884279719003555/2^48` (near `π`) 20 ms,
  `3·2^1000/7` 55 ms.  Tiny `q = 1/(3·2^k)` (construction included): 37 ms at `k = 10^5`,
  0.24 s at `k = 10^6` after the fixes below (before: 0.67 s at `k = 10^5`, no answer at
  `10^6`).

## Rationals with one huge side: `ofAzRatRound` and `AzNat.gcd` (FIXED 2026-11-10)

Two superlinear costs on a rational with a huge denominator (or numerator) and a short other
side, both outside `AzBigExpFloat`:

* `AzRat.scaledRound` formed `b^s` by `AzNat.pow` (`2^s` by squarings: 0.28 s at `s = 10^5`,
  1.9 s at `4·10^5`).  Now `AzRat.mulBasePow n b s`: `n <<< (k s)` when `b = 2^k`, the product
  otherwise (`toNat_mulBasePow`).  `ofAzRatRound` and `toSci` in bases `2, 4, 8, 16, 32` gain.
* `AzNat.gcd` on unbalanced operands: both the binary and the half-binary GCD gain a bounded
  number of bits per step, so `gcd 1 (3·2^100000)` took 15.6 s — and every `AzRat` constructor
  that reduces a fraction runs it (this, not the rounding, was most of the cost first blamed on
  `ofAzRatRound`: the timing included the construction of the test rational).  Now
  `gcdUnbalanced`: while one operand is more than `unbalancedGcdGap = 64` bits longer than the
  other (nonzero) one, replace it by its remainder (at most `unbalancedGcdSteps = 8` times, a
  structural fuel so the definition still evaluates in the kernel), then `gcdBalanced` (the
  old dispatch).  `toNat_gcdUnbalanced` by `Nat.gcd_rec`.

Timings (interpreter; `d = 3·2^k`; construct the rational and round to 125 bits):

| `k` | `coprime 1 d` | `1/d` | `d/7` |
|---|---|---|---|
| `10^5` | 5 ms (was 15.6 s) | 25 ms | 22 ms |
| `4·10^5` | 19 ms | 73 ms | 85 ms |
| `1.6·10^6` | 84 ms | 290 ms | 342 ms |
| `6.4·10^6` | 293 ms | 1.16 s | 1.36 s |

Not changed: `AzNat.pow` itself (the `npow` of the semiring instance, definitionally
`slidingWindowPow`) still squares its way to `2^s`; a power-of-two base test there would help
other callers.  Both sides huge and coprime: the half-binary GCD, inherently superlinear.

## `sin (2π x / u)` (DONE 2026-11-10, fuel-free)

`AzBigExpFloat/SinWithPeriodBracket.lean`, `SinWithPeriod.lean`, Equivs, `Tests/SinWithPeriod.lean`,
`Theory/Transcendental/NivenSin.lean`: `sinWithPeriodPrecRound x (u : UInt64) p mode`,
`sinWithPeriod x u`, `Spec.sinWithPeriod`,
`sinWithPeriodPrecRound_eq : = roundVal p mode (x.toVal.bind (Spec.sinWithPeriod · u))`.

* Reduction as for the cosine: `r = periodFrac m E u ∈ [0, 1)` of `|x|/u`, and
  `sin (2π x / u) = ± sin (2πr)` with the sign of `x`.
* Niven for the sine (`irrational_sin_two_pi_mul_rat`): `sin (2πr) = cos (2π(r − 1/4))`, and
  the denominator of `r − 1/4` is in `{1, 2, 3, 4, 6}` only when that of `r` is in
  `{1, 2, 4, 12}` (`4s ∈ ℤ ⇒ 4r ∈ ℤ`; `6s ∈ ℤ ⇒ 12r ∈ ℤ`, and `6r ∈ ℤ` would make `3/2` an
  integer).  Exact values: `0` (`1`, `2`), `±1` (`4`, numerator `1` or `3`), `±1/2` (`12`,
  numerators `1, 5` or `7, 11`); the driver reads the sign off the numerator
  (`signedPow2 (s == decide …)`).
* Bracket: `sinBracket` at `t = ⌊2⌊r⌋_W·lo⌋_W ≥ 0`, widened by `2^(6−W)`; width
  `sinPeriodEps w = sinEps 3 w + 152·2^(−W)`.
* Tiny path, before any reduction (`r` would have a `2^|E|`-sized denominator):
  `y = 2π m 2^E / u < 2^e'` with `e' = e + 3`, tested when `p + 72 ≤ 2|e'|`.  Floats
  `ylo ≤ y ≤ yhi` from `⌊m/u⌋_W`, `⌈m/u⌉_W` and the `π` bracket at `W = p + 72`, shifted by
  `E + 1`; `ylo − yhi·2^(2e') < sin y < yhi`; one `roundingPossible` (the value is irrational:
  `0 < |x|/u < 1/12`).  Unlike `cosTiny?`, both ends are inexact, so the test can fail (then the
  general path runs); probability about `2^(−60)`.
* Timings (interpreter, 53 bits): `45°` 17 ms, the float next above `180°` 15 ms,
  `2^(−2^30)°` 4 ms, `2^(−60)/(2^64 − 1)` 44 ms, `(3·2^100000)°` 19 ms.
* Gotcha: `split_ifs` on the driver also splits the sign factor `if (!s) = true …` in the goal —
  `generalize` it first and `subst` afterwards.

## `sin (2π q / u)` for a rational `q` (DONE 2026-11-10, fuel-free)

`AzBigExpFloat/SinRatWithPeriod.lean`, `Equiv/SinRatWithPeriod.lean`, `Tests/SinRatWithPeriod.lean`:
`sinRatWithPeriodPrecRound (q : AzRat) (u : UInt64) p mode`, `sinRatWithPeriod q u p`,
`sinRatWithPeriodPrecRound_eq : = roundVal p mode (Spec.sinWithPeriod q u)`.  No new machinery:
`periodFracRat q u`, the exact values and `sinPeriodApprox (!q.sign)` as for the float variant;
the tiny path is `sinPeriodTiny? (!q.sign) (num q) (den q · u) 0 (ratExpBound q + 2)` (the
float tiny bracket with shift `0`).  `q = 0` gives `0` at every precision.

## `sin (π x)` (DONE 2026-11-10)

`AzBigExpFloat/SinPi.lean`, `Equiv/SinPi.lean`, `Tests/SinPi.lean`: `sinPiPrecRound`/`sinPi` (float)
and `sinPiRatPrecRound`/`sinPiRat` (`AzRat`) are the period-`2` instances of
`sinWithPeriodPrecRound` and `sinRatWithPeriodPrecRound`; `Spec.sinPi`, `Spec.sinWithPeriod_two`,
`sinPiPrecRound_eq_liftVal`, `sinPiRatPrecRound_eq`.  Exact values: `0` at the integers, `±1`
at the half-integers, `±1/2` at the rational odd sixths.

## `sinCos`: sine and cosine together (DONE 2026-11-13, fuel-free, TIMED)

User request: "there's a way to compute sine and cosine simultaneously that's faster than
computing them separately.  Brent–Zimmermann discusses this.  Could you implement sinCos, which
takes an AzBigExpFloat and returns two AzBigExpFloats and two corresponding Orderings?"
`AzInt/SinCosSplit.lean`, `AzBigExpFloat/ZivPair.lean`, `AzBigExpFloat/SinCosBracket.lean`,
`AzBigExpFloat/SinCos.lean`, Equivs, `Tests/SinCos.lean`:
`sinCosPrecRound x p mode : (AzBigExpFloat × Ordering) × (AzBigExpFloat × Ordering)`,
`sinCos x : AzBigExpFloat × AzBigExpFloat`; `sinCosPrecRound_eq : sinCosPrecRound x p mode =
(sinPrecRound x p mode, cosPrecRound x p mode)` (every `p`), `sinCosPrecRound_eq_liftVal`.

* **MCA Algorithm 4.4 (SinCos, §4.9.1)** after the reduction of `cosBracket`
  (`r' = remExact |x| (2 lo)`, true reduction in `[r' − E, r']`):
  `θ = ⌊r' 2^(T−3)⌋ / 2^T ≤ r'/8 < π/4` with `T = V + 4` fraction bits (`V = w + 12`); the bits
  of `θ` are cut into blocks of `g, 2g, 4g, …` bits (`sinCosCut T i = min(g (2^i − 1), T)`,
  `g = sinCosBlockBase = 4`), block `i` being `y_i = d_i / 2^(c_{i+1}) < 2^(−c_i)`; MCA's blocks
  are the case `g = 1` shifted by one bit (`x < 1/2`).  `sin y_i`, `cos y_i` by binary splitting,
  then the rotation `S ← sin y · C + cos y · S`, `C ← cos y · C − sin y · S` from the lowest block
  up in interval arithmetic at `V` bits (all angles in `[0, π/4)`, so every enclosure is
  nonnegative and `Encl.mul` applies; zero blocks are skipped).  Three double-angle steps take
  `θ` to `8θ`, and the Lipschitz widening by `E₂ ≥ E + 2^(3−T)` covers the true reduction.
* **Binary splitting** (`AzInt.altSplit`): both series have the ratio
  `−y²/((2k+1+o)(2k+2+o))` (`o = 0` cosine, `o = 1` for `sin y / y`); states `(P, B, T)` with
  `P = (−d²)^n` and `T` signed (`AzInt`), the power of two of the denominator kept as a shift as
  in `AzNat/ExpSplit`.  The partial sum through index `N` is `1 + T/(B 2^(sN))` and the term of
  index `N` is `P/(B 2^(sN))`, which bounds the tail (alternating series, `y ≤ 1`).
* **One division per function and block** (`enclFraction`): numerator and denominator are
  truncated to `V + 8` bits (floor/ceiling), one floor division gives `q ≤ a/D ≤ q(1 + 2^(−V−5))`,
  the tail `|P|/D` comes from a 64-bit quotient, and the enclosure is
  `[q − t, q + q 2^(−V−5) + t]`.  (The first version divided the exact `≈ 3V`-bit integers twice
  per function.)
* **Number of terms** (`sinCosTerms c V`): the first `N` with `∑_{n<N} (2c + ⌊lg((2n+1)(2n+2))⌋)
  ≥ V`, which certifies `y^(2N)/(2N)! ≤ 2^(−V)` for `y ≤ 2^(−c)` (`cosTerm_sinCosTerms_le`);
  at `V = 129`: 18, 10, 5, 3, 2, 1 terms for the six blocks.
* **Joint Ziv loop** (`zivLoopCertified₂`, `roundingPossible₂`): one evaluation of the joint
  bracket per level; the certificate needs a level where *both* roundings are possible, hence
  `eventually_isSome_of_not_mem_threshold` (rounding possible at every large level) for each
  value.  Tiny arguments (either `sinTiny?` or `cosTiny?` answers), zero and the special values
  are delegated to `sinPrecRound`/`cosPrecRound`.
* **Width** (`sinCosBracket_spec`): `sinCosEpsW V = 85248 (V + 4) 2^(−V) + 4658 · 2^(−V)`; the
  factor `V` is the crude doubling bound of the rotation recurrence (`2^K ≤ 2T` for `K` blocks);
  the true growth is a constant (the product of `cos y_i + sin y_i`).  At `w = 117` the computed
  brackets were 3 to 70 times narrower than those of `sinBracket`/`cosBracket` on the six
  arguments tried (`1`, `3`, `5`, `1/1024`, `100`, `−1000`).

Lean notes: facts obtained after a `set x := e` are stated with `e`, and `linarith` does not
identify the two — `generalize e = x at *` (after collecting the facts that need the literal
`e`) or an opaque `obtain ⟨ε, hε⟩ : ∃ ε, ε = …` instead; `nlinarith` with a long context timed
out at `whnf` where `linarith` with one explicit product closed the goal; `Nat.cast_div_le`
needs its implicit arguments named.

**Timings (2026-11-13, `az_float_sin_cos`, quiet machine, ms per call, median of 3 alternating
passes over distinct arguments near `x`; `Benchmark/AzBigExpFloatSinCos.lean`).**

| bits | `x` | `sin` | `cos` | `sin` + `cos` | `sinCos` | ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 53 | 5/7 | 0.188 | 0.184 | 0.372 | 0.150 | 2.5 |
| 53 | 3 | 0.187 | 0.188 | 0.376 | 0.124 | 3.0 |
| 53 | 1000 | 0.191 | 0.192 | 0.384 | 0.202 | 1.9 |
| 113 | 5/7 | 0.277 | 0.276 | 0.554 | 0.201 | 2.8 |
| 200 | 5/7 | 0.422 | 0.418 | 0.841 | 0.267 | 3.2 |
| 500 | 5/7 | 0.917 | 0.915 | 1.832 | 0.441 | 4.1 |
| 1000 | 5/7 | 2.998 | 2.967 | 5.966 | 0.860 | 6.9 |
| 2000 | 5/7 | 10.67 | 10.63 | 21.30 | 1.897 | 11 |
| 5000 | 5/7 | 88.7 | 87.8 | 176.5 | 7.32 | 24 |
| 20000 | 5/7 | 2896 | 2937 | 5833 | 73.1 | 80 |
| 20000 | 3 | 2901 | 2893 | 5794 | 43.6 | 133 |

(`x = 3` is 1.2–1.7 times faster than `5/7` for `sinCos` at every size and `x = 1000` about the
same as `5/7` except at 53 bits; the row `2000`/`1000` was 3 times slower for all three
functions, presumably a second Ziv level for one of the two arguments.)  The `sin`, `cos`
columns are the **old series method**.  `sinCos` is faster than
a **single** `sin` or `cos` at every precision measured, from 1.0–1.5 times at 53 bits to 40–65
times at 20000 bits.

**`sin` and `cos` on the same machinery (2026-11-13, user request; NOT re-timed — the machine was
busy).**  `cosBracket`, `sinBracket`, `cosApprox`, `sinApprox` are now defined in
`SinCosBracket.lean` as the components of `sinCosBracket` computed alone (`sinCosReduce` +
`sinCosTailCos`/`sinCosTailSin`, which skip the doublings the other component needs;
`cosBracket_eq`, `sinBracket_eq` by `rfl`), with `cosBracket_spec`, `sinBracket_spec`,
`cosEps`, `sinEps` (= `sinCosEps`), `tendsto_*`, `*_le_one`, `*Approx_spec`,
`*Approx_isSome_exists` under their old names and statements.  Hence `cosPrecRound`,
`sinPrecRound` and every client of the two brackets — the rational (`cosRat`, `sinRat`),
with-period, `π x` families and the Dottie number — changed method with no change to their
files beyond imports, and no proof broke.  The old series brackets (`cosSeries`, `cosTail`, the
series `cosBracket`/`sinBracket` and their proofs, ≈ 650 lines) were deleted on 2026-11-13 after
the re-timing below (user request); `CosBracket.lean`/`SinBracket.lean` keep the shared tools
(`cosWork`, `enclClamp0`, `enclAbs`, `cosDouble`, `cosTiny?`, `sinTiny?`, the `IsEnclW` toolkit).

**Re-timed 2026-11-13 (`az_float_sin_cos`, quiet machine, same protocol; `sin`, `cos` now on the
new machinery).**

| bits | `x` | `sin` | `cos` | `sin` + `cos` | `sinCos` | ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 53 | 5/7 | 0.161 | 0.160 | 0.322 | 0.167 | 1.92 |
| 53 | 3 | 0.130 | 0.126 | 0.256 | 0.134 | 1.90 |
| 53 | 1000 | 0.207 | 0.207 | 0.415 | 0.222 | 1.86 |
| 113 | 5/7 | 0.213 | 0.211 | 0.425 | 0.219 | 1.93 |
| 200 | 5/7 | 0.285 | 0.282 | 0.568 | 0.292 | 1.94 |
| 500 | 5/7 | 0.456 | 0.453 | 0.910 | 0.464 | 1.95 |
| 1000 | 5/7 | 0.896 | 0.884 | 1.780 | 0.905 | 1.96 |
| 2000 | 5/7 | 2.034 | 1.988 | 4.022 | 2.058 | 1.95 |
| 5000 | 5/7 | 7.85 | 7.65 | 15.51 | 7.94 | 1.95 |
| 20000 | 5/7 | 81.9 | 82.1 | 164.1 | 84.8 | 1.93 |
| 20000 | 3 | 48.3 | 46.9 | 95.2 | 49.0 | 1.94 |

`sin` alone is 1–4 % and `cos` alone 2–6 % below `sinCos` (the skipped doublings), so `sinCos`
costs half of the two calls at every size.  Against the series method of the first table:
`sin`/`cos` 1.15 times faster at 53 bits, 1.5 at 200, 2 at 500, 3.3 at 1000, 5 at 2000, 11 at
5000, 35 at 20000 (60 at `x = 3`).  The `sinCos` column of this run is 5–15 % above the first
run (run-to-run variation; the `2000`/`1000` outlier of the first run did not recur: 2.2 ms).  Remaining tuning questions:
`sinCosBlockBase`; a joint splitting of the two series (shared `P`); `cos y_i = √(1 − sin² y_i)`
for the small blocks.  `tan` (not done) is the natural client.
Tests: `Tests/SinCos` (reference values of `Tests/Sin` and `Tests/Cos`, agreement with the
separate functions over all octants, both signs, several modes and precisions up to 2000 bits).

## `sinCosRat`: sine and cosine of a rational together (DONE 2026-11-13, fuel-free, TIMED 2026-11-17)

User request: "Please implement sinCosRat."  `AzBigExpFloat/SinCosRatBracket.lean`,
`AzBigExpFloat/SinCosRat.lean`, Equivs, `Tests/SinCosRat.lean`:
`sinCosRatPrecRound q p mode : (AzBigExpFloat × Ordering) × (AzBigExpFloat × Ordering)`,
`sinCosRat q p : AzBigExpFloat × AzBigExpFloat`; `sinCosRatPrecRound_eq : sinCosRatPrecRound q p mode =
(sinRatPrecRound q p mode, cosRatPrecRound q p mode)` (every `p`),
`sinCosRatPrecRound_eq_roundVal`, `sinCosRat_eq`.

* `sinCosRatBracket q w`: one `sinCosBracket c eq w` at the float `c` next to `q` on the side of
  zero (`⌊q⌋_W` for `q > 0`, `⌈q⌉_W` for `q < 0`; `eq = ratExpBound q`, `W = cosWork eq w`), both
  components widened by `E ≥ ⌈q⌉_W − ⌊q⌋_W` (Lipschitz).
* **No new analysis**: `cosRatBracket` was moved from the centre `⌊q⌋_W` to the centre `c` of
  `sinRatBracket` (its spec re-proved with the centre lemma of the sine), after which the two
  components of `sinCosRatBracket` *are* `sinRatBracket q w` and `cosRatBracket q w` by `rfl`
  (through `sinBracket_eq`/`cosBracket_eq`), likewise `sinCosRatApprox` and
  `sinRatApprox`/`cosRatApprox`; the joint certificate is `exists_isSome₂_of_irrational_threshold`
  on the two existing specs.
* Joint loop `zivLoopCertified₂`; `q = 0`, `p = 0` and tiny `q` (either `sinTinyRat?` or
  `cosTiny?` answers) are delegated to the separate functions.

NOT timed.  Expected from the float table: about half of `sinRat` + `cosRat` (the two
`ofAzRatRound` conversions are shared as well).  Tests: reference values of `Tests/SinRat` and
`Tests/CosRat`, agreement with the separate functions over all octants, both signs, several modes,
precisions up to 2000 bits, a 50-digit denominator, tiny rationals.

## `sinCosWithPeriod`: `sin (2π x / u)` and `cos (2π x / u)` together (DONE 2026-11-13, TIMED 2026-11-17)

User request: "please implement sinCosWithPeriod next."  `AzBigExpFloat/SinCosWithPeriodBracket.lean`,
`AzBigExpFloat/SinCosWithPeriod.lean`, Equivs, `Tests/SinCosWithPeriod.lean`:
`sinCosWithPeriodPrecRound x u p mode : (AzBigExpFloat × Ordering) × (AzBigExpFloat × Ordering)`,
`sinCosWithPeriod x u : AzBigExpFloat × AzBigExpFloat`; `sinCosWithPeriodPrecRound_eq` (= the pair of
`sinWithPeriodPrecRound` and `cosWithPeriodPrecRound`, every `p`),
`sinCosWithPeriodPrecRound_eq_roundVal`, `sinCosWithPeriod_eq`.

* `sinPeriodBracket` and `cosPeriodBracket` already shared the centre `t = ⌊2 ⌊r⌋_W · lo⌋_W` and
  the slack `2^(6−W)`, so `sinCosPeriodBracket r w` (one `sinCosBracket t 3 w`, both components
  widened) has them as components by `rfl`; the same for `sinCosPeriodApprox neg`.
* The joint loop runs when the reduced denominator of `r = periodFrac m E u` is none of
  `1, 2, 3, 4, 6, 12`: the union of Niven's exceptional denominators for the cosine
  (`1, 2, 3, 4, 6`) and the sine (`1, 2, 4, 12`).  On those six denominators at least one value
  is rational and exact, and the pair is delegated to the separate functions (as are `u = 0`,
  the special values, `p = 0` and tiny arguments) — one of the two then still runs its own loop
  for `3`, `6`, `12`.
* **Proof without redoing the reduction**: the equality is shown at the level of the loops —
  `zivLoopCertified₂_sinCosPeriodApprox`: the joint loop equals the pair of the two separate
  `zivLoopCertified`s, all three being the roundings of `± sin (2πr)`, `cos (2πr)` — and the
  separate functions are unfolded to their loop branch by `simp only` with `dite_eq_right` for
  the tiny tests and the denominators.  The long reduction argument of
  `sinWithPeriodPrecRound_eq` is not repeated.

NOT timed.  Tests: exact values in degrees, `45°`, `1°` at 200 bits, agreement with the separate
functions over every whole degree of two turns, both signs, periods `1`, `7`, `360`, `400`,
`2^64 − 1`, several modes and precisions, tiny and huge (`3·2^(2^20)`) arguments.

## `sinCosRatWithPeriod` (DONE 2026-11-13, TIMED 2026-11-17)

User request: "Please implement sinCosRatWithPeriod."  `AzBigExpFloat/SinCosRatWithPeriod.lean`, Equiv,
`Tests/SinCosRatWithPeriod.lean`: `sinCosRatWithPeriodPrecRound q u p mode`,
`sinCosRatWithPeriod q u p`; `sinCosRatWithPeriodPrecRound_eq` (= the pair of
`sinRatWithPeriodPrecRound` and `cosRatWithPeriodPrecRound`, every `p`), `_eq_roundVal`,
`sinCosRatWithPeriod_eq`.  No new bracket: the reduction `periodFracRat q u` feeds the
`sinCosPeriodApprox` of `sinCosWithPeriod`, and the proof is the same two steps
(`zivLoopCertified₂_sinCosPeriodApprox` + unfolding the separate functions to their loop branch).
Delegated: `u = 0`, `q = 0`, `p = 0`, tiny `q`, the denominators `1, 2, 3, 4, 6, 12`.  Lean note:
after `split` on the two tiny tests the goal still has `have`/`let` binders — `dsimp only` before
`split_ifs`.  NOT timed.  Tests: exact values, `45°`, `1/3°` against the float function at `1`
with period `1080` (200 bits), agreement with the separate functions over every third of a
degree of a turn, both signs, several periods, modes, precisions, huge and tiny rationals.

## `sinCosPi`, `sinCosPiRat` (DONE 2026-11-13, TIMED 2026-11-17)

User request: "Let's do sinCosPi next."  `AzBigExpFloat/SinCosPi.lean`, Equiv, `Tests/SinCosPi.lean`:
`sinCosPiPrecRound x p mode`, `sinCosPi x` (float) and `sinCosPiRatPrecRound q p mode`,
`sinCosPiRat q p` (`AzRat`), the period-`2` instances of `sinCosWithPeriodPrecRound` and
`sinCosRatWithPeriodPrecRound`; `sinCosPiPrecRound_eq`, `sinCosPiRatPrecRound_eq` (= the pairs of
the `sinPi`/`cosPi` functions, every `p`, one-line corollaries), `sinCosPiPrecRound_eq_liftVal`,
`sinCosPiRatPrecRound_eq_roundVal`, `sinCosPi_eq`, `sinCosPiRat_eq`.  Delegated cases: for a
float the integers and half-integers (both values exact), for a rational also the thirds and
sixths.  With this the joint family is complete: `sinCos`, `sinCosRat`, `sinCosWithPeriod`,
`sinCosRatWithPeriod`, `sinCosPi`, `sinCosPiRat`.  NOT timed.

## `tan` for floats (DONE 2026-11-13, fuel-free, TIMED 2026-11-14)

User request: "Please implement tan for AzBigExpFloat next!  Look over Brent–Zimmermann and DLMF for
how to write an efficient implementation.  Maybe it's as simple as calling sinCos and dividing in
a Ziv loop."  `AzBigExpFloat/TanBracket.lean`, `AzBigExpFloat/Tan.lean`, Equivs, `Tests/Tan.lean`:
`tanPrecRound x p mode`, `tan x`; `Spec.tan`; `tanPrecRound_eq_liftVal`.

* **Method: it is that simple.**  MCA has no direct method for `tan`: its Taylor coefficients are
  the tangent numbers (§4.7.2, no term ratio, so no binary splitting: §4.4), the series has
  radius `π/2`, and §4.9.1 names `tan` as the client of the simultaneous `sin`/`cos`; the
  alternative it lists is Newton on `arctan` (§4.2.5/§4.8.5), which needs an `arctan` we do not
  have and costs several of them.  DLMF §4.19–§4.21 offer nothing cheaper (the Bernoulli-number
  series 4.19.3, the addition and half-angle formulae; the continued fraction 4.25.1
  `tan z = z/(1 − z²/(3 − z²/(5 − …)))` converges linearly, `O(w)` terms, like the old series).
  So `tanBracket` = `sinCosBracket` + one interval division: cost `sin` + 2 divisions
  (4 in the first version).
* **Poles.**  A float is never a pole (`cos x` irrational), but at a given working precision the
  bracket `[cl, ch]` of `cos x` may contain `0`, and then there is no finite enclosure of the
  quotient.  `tanBracket` returns the placeholder `[−1, 1]` in that case, which
  `roundingPossible` rejects at every precision (`⌊−1⌋ ≠ ⌊1⌋`,
  `roundingPossible_none_of_neg_one_one`), and the loop goes on.  New Ziv theorem
  `zivLoopCertified_eq_or_none` (`Equiv/ZivPair.lean`): the certified loop is correct when every
  bracket is an enclosure **or is rejected**.  Reusable for any function with poles (`cot`,
  `sec`, `csc`, `Γ`).
* **Quotient** (`enclDivSignedPos`): `[sl, sh] / [b₁, b₂]` with `[b₁, b₂] = enclAbs [cl, ch]`,
  `b₁ > 0`: first version lower end `min(⌊sl/b₁⌋, ⌊sl/b₂⌋)`, upper end
  `max(⌈sh/b₁⌉, ⌈sh/b₂⌉)` (four divisions, no sign analysis of the sine, which straddles `0`
  next to a multiple of `π`); since 2026-11-14 two divisions, the divisor of each end chosen by
  its sign (see the timings); negated when `ch < 0`.  Width `(δ + 2ε/m + 8·2^(−V))/m` for a lower bound `m ≤ b₁` (`enclDivSignedPos_spec`).
* **Certificate.**  With `c = |cos x| > 0`: once `sinCosEps ex w ≤ c/2` the bracket is not the
  placeholder and its width is `tanEps c ex w → 0` (`tanBracket_width`, `m = c/2`); the threshold
  comes from `tendsto_sinCosEps` (it exists, it is not computed).  `irrational_tan_rat` from the
  cosine: `cos 2q = 2/(1 + tan² q) − 1` (`Real.inv_one_add_tan_sq`).
* **Tiny arguments** (`tanTiny?`, `e ≤ −(max p q + 72)`): `|x| < tan |x| ≤ |x| + |x|³`
  (`Real.lt_tan`; `sin a ≤ a`, `cos a ≥ 1 − a²/2`), one `roundingPossible` test with the exact end
  `|x|` at the open side — the mirror image of `sinTiny?` (there the exact end is the upper one,
  hence the negation for `x > 0`; here for `x < 0`).
* Special values: `tan NaN = tan (±∞) = NaN`, `tan 0 = 0`; `p = 0` gives `NaN` for `x ≠ 0`.

**Timings (2026-11-14, `az_float_tan`, quiet machine, ms per call, median of 3 alternating
passes; `Benchmark/AzBigExpFloatTan.lean`).**  `tan4`/`tan2` are fuel-driven replicas of the loop
(local to the benchmark file, no proofs) with the library quotient (four divisions) and with
`enclDivSignedPos2` (two divisions, the divisor of each end chosen by the sign of the end); both
returned the same results as `tanPrecRound` on every argument.

| bits | `x` | `sin` | `tan` | `tan4` | `tan2` | `tan2`/`tan4` |
|---:|---:|---:|---:|---:|---:|---:|
| 53 | 5/7 | 0.148 | 0.158 | 0.157 | 0.154 | 97.5 % |
| 113 | 5/7 | 0.192 | 0.205 | 0.206 | 0.202 | 98.3 % |
| 200 | 5/7 | 0.260 | 0.279 | 0.280 | 0.299 | 106.6 % |
| 500 | 5/7 | 0.424 | 0.448 | 0.453 | 0.439 | 96.9 % |
| 1000 | 5/7 | 0.842 | 0.881 | 0.881 | 0.861 | 97.6 % |
| 2000 | 5/7 | 1.893 | 1.997 | 1.989 | 1.952 | 98.1 % |
| 5000 | 5/7 | 7.14 | 7.51 | 7.49 | 7.37 | 98.4 % |
| 20000 | 5/7 | 72.4 | 76.4 | 76.5 | 74.9 | 97.8 % |

Over the 24 rows (also `x = 3`, `1000`): `tan` is 2–11 % above `sin` (typically 5–6 %), and the
two-division quotient is at 92.9–106.6 % of the four-division one, median 98 %, below 100 % in 21
rows: a gain of about 2 %, i.e. it removes roughly a third of the overhead of `tan` over `sin`,
close to the run-to-run noise of a single row.  **Adopted 2026-11-14** (user decision):
`enclDivSignedPos` is now the two-division version (`enclDivSignedPos_spec` re-proved by the
sign cases, same statement); the four-division one survives as `enclDivSignedPos4` in the
benchmark file, where the columns keep their meaning (`tan` = `tan2` = library; not re-run
after the switch).  The larger cost near a pole is the extra Ziv levels, not the quotient.
Not done: `tanRat`, `tanWithPeriod`, `tanPi`, `cot`/`sec`/`csc`.  Tests: special values, `tan 1` to 59 digits, the 53-bit
float nearest `π/2` (`16331239353195370`, the classical example) and nearest `π`, a sweep over
all octants, signs, modes and precisions against the rounded quotient of `sin` and `cos` at
`p + 300` bits, tiny arguments (`±2^(−2^30)`), `2^1000`.

## `tanRat`: the tangent of a rational (DONE 2026-11-14, fuel-free, TIMED 2026-11-17)

User request: "Let's move on to tanRat."  `AzBigExpFloat/TanRatBracket.lean`, `AzBigExpFloat/TanRat.lean`,
Equivs, `Tests/TanRat.lean`: `tanRatPrecRound q p mode`, `tanRat q p`;
`tanRatPrecRound_eq : tanRatPrecRound q p mode = roundVal p mode (Spec.tan q)`.

* **Refactoring of the float tangent first.**  The quotient step was factored out of `tanBracket`
  as `tanOfSinCos b V` (enclosures of a sine and a cosine in, enclosure of the quotient or the
  rejected placeholder out) with the generic `tanOfSinCos_spec`, `tanOfSinCos_width`,
  `tanOfSinCos_valid_or_none`, and the negate-and-swap wrapper as `negSwapApprox` with
  `negSwapApprox_of_isEnclW`.  `tanBracket x ex w = tanOfSinCos (sinCosBracket x ex w) (w + 12)`;
  the float theorems are now short corollaries.
* `tanRatBracket q w = tanOfSinCos (sinCosRatBracket q w) (w + 12)`: `tan` is not Lipschitz, so
  the rational is not handled by widening a float tangent (as `sinRat`/`cosRat` do) but by
  dividing the already widened sine and cosine brackets of `sinCosRatBracket` (widths
  `sinRatEps`, `cosRatEps`).  The certificate is the float one with those widths
  (`tanRatEps`, threshold from `tendsto_cosRatEps`).
* Tiny `q` (`tanTinyCore?`, `tanTinyRat?`): `tan |q| ∈ (|q|, |q| + |q|³]` with `|q|` (`AzRat.abs`)
  given by its rounding procedure — the mirror image of `sinTinyCore?`.
* `tan 0 = 0`; `p = 0` gives `NaN` for `q ≠ 0`.

NOT timed.  Tests: agreement with the float `tan` at representable arguments, `tan (1/3)` to 59
digits against an exact-rational Taylor evaluation, `22/7`, `355/113`, `11/7` (next to the pole),
a sweep against the rounded quotient of `sinCosRat` at `p + 300` bits, a 50-digit denominator,
`10³⁰`, tiny rationals.  Not done: `tanWithPeriod`, `tanRatWithPeriod`, `tanPi`, `cot`/`sec`/`csc`.

## `tanWithPeriod`, `tanRatWithPeriod`, `tanPi`, `tanPiRat` (DONE 2026-11-14, TIMED 2026-11-17)

User decision on the poles: "We should follow the behavior of IEEE 754's tanPi."
`Theory/Transcendental/NivenTan.lean`, `AzBigExpFloat/TanWithPeriodBracket.lean`, `AzBigExpFloat/TanWithPeriod.lean`,
`AzBigExpFloat/TanRatWithPeriod.lean`, `AzBigExpFloat/TanPi.lean`, Equivs, three test files:
`tanWithPeriodPrecRound x u p mode`, `tanWithPeriod x u`; `tanRatWithPeriodPrecRound q u p mode`,
`tanRatWithPeriod q u p`; `tanPiPrecRound`, `tanPi`, `tanPiRatPrecRound`, `tanPiRat`;
`tanWithPeriodPrecRound_eq`, `tanRatWithPeriodPrecRound_eq`, `tanPiPrecRound_eq_liftVal`,
`tanPiRatPrecRound_eq`.

* **Poles.**  IEEE 754-2019 §9.2: `tanPi (n + 1/2)` is `+∞` for an even integer `n` and `−∞` for
  an odd one (and `tanPi` is odd).  Equivalently: at a pole the result is the infinity with the
  sign of the sine.  That is the specification `Spec.tanPole θ` (`tan θ` where `cos θ ≠ 0`, else
  `⊤`/`⊥` by the sign of `sin θ`), with `tanPole_pi_mul_int_add_half` stating IEEE's rule
  literally; `Spec.tanWithPeriod a u = tanPole (2π a / u)`, `Spec.tanPi a = tanPole (π a)`.  The
  infinities are returned exactly (`.eq`).  AzBigExpFloat has no signed zero, so the zeros of the
  tangent are the unsigned `0` (IEEE: `±0` by the parity of `n`); no exception flags.
* **Niven for the tangent** (`irrational_tan_two_pi_mul_rat`): `tan (2πr)` is irrational unless
  the reduced denominator of `r` is `1, 2` (value `0`), `8` (`±1`) or `4` (pole).  Proof from
  the cosine: a rational `t = tan (2πr)` makes `cos (4πr) = 2/(1 + t²) − 1` rational, hence in
  `{−1, −1/2, 0, 1/2, 1}`; `−1` is impossible, `±1/2` force `t² = 3` or `1/3` (`rat_sq_ne_three`
  from `Nat.Prime.irrational_sqrt`), `0` and `1` put the denominator of `r` among the divisors
  of `8`.
* **`tanPeriodCore neg r`** (after the exact reduction to `r ∈ [0, 1)`, shared by the float and
  the rational function): denominators `1, 2` → `0`; `4` → `infinity (neg != (num = 1))`; `8` →
  `±1` by the numerator (`1, 5` positive); otherwise `zivLoopCertified` on
  `tanPeriodApprox neg r = negSwapApprox neg (tanOfSinCos (sinCosPeriodBracket r w) (w + 12))`,
  correct by `zivLoopCertified_eq_or_none`.  `tanPeriodCore_eq`: it is the rounding of
  `± tanPole (2πr)`.  The float and rational theorems then only need the reduction
  `Spec.tanPole_two_pi_div_bool` (oddness and `2π`-periodicity of `tanPole`) and the tiny path.
* Tiny arguments (`tanPeriodTiny?`): the floats `ylo ≤ y ≤ yhi` of `sinPeriodTinyBracket` and
  `y < tan y ≤ y + y·2^(2e')`; irrationality from `irrational_tan_two_pi_mul_rat_of_small`
  (`0 < r < 1/8`).
* `tanPi`/`tanPiRat`: the period-`2` instances; `Spec.tanWithPeriod_two`.

Lean notes: `split_ifs` also splits the `if neg` of the right-hand side — peel the `dite`s of the
definition one at a time with `by_cases` + `dite_eq_left/right`; `simp` rewrites `AzNat.ofNat 1`
to `1` and then no longer matches a hypothesis about `AzNat.ofNat 1` — state the sign
bookkeeping for an arbitrary decidable `P` (`negIf_top_bot`, `signedPow2_zero_val_bne`).

NOT timed.  Tests: exact values and poles in degrees and turns with both signs, every whole
degree of two turns and every third of a degree against the rounded quotient of the joint
`sin`/`cos` at `p + 300` bits, one ulp on either side of `90°`, `tan 1°` to 59 digits (Machin
`π` + exact-rational Taylor reference), tiny and huge arguments; `tanPi` at integers,
half-integers (also `≈ 10²⁰`), quarters.  With this the tangent family matches the sine and
cosine families.  Not done: `cot`/`sec`/`csc`.

## `sec` for floats (DONE 2026-11-14, fuel-free, TIMED 2026-11-17)

User request: "Let's implement sec for AzBigExpFloat."  `AzBigExpFloat/SecBracket.lean`, `AzBigExpFloat/Sec.lean`,
Equivs, `Tests/Sec.lean`: `secPrecRound x p mode`, `sec x`; `Spec.sec` (`1 / cos`);
`secPrecRound_eq_liftVal`.

* `secBracket x ex w = tanOfSinCos (Encl.exact one, cosBracket x ex w) (w + 12)`: the quotient
  step of the tangent with the exact numerator `1` and the bracket of the cosine **alone**
  (`cosBracket`, which skips the sine doublings), so two directed divisions (`1 ≥ 0`: lower end
  `⌊1/b₂⌋`, upper end `⌈1/b₁⌉`), the sign of the cosine, and the rejected placeholder while the
  cosine bracket contains `0` all come from `tanOfSinCos_spec` with `δ₁ = 0`.  Even function: no
  sign handling (`negSwapApprox false`).
* Certificate: `irrational_sec_of_toVal` (`Irrational.inv` of the cosine), width
  `secEps c ex w` once `cosEps ex w ≤ c/2`, `zivLoopCertified_eq_or_none`.
* Tiny arguments (`secTiny?`): `sec x ∈ (1, 1 + 2^(2e)]` from `1 − x²/2 ≤ cos x ≤ 1`, the exact
  end `1` at the open side — `cosTiny?` without its negation.
* `sec NaN = sec (±∞) = NaN`, `sec 0 = 1`, `p = 0` gives `NaN`.

NOT timed (expected: `cos` + 2 divisions).  Tests: special values, `sec 1` to 59 digits
(exact-rational reference), the floats nearest `π/2` (`16331239353195370`, as for `tan`) and
`π`, a sweep against the rounded reciprocal of `cos` at `p + 300` bits, tiny arguments,
`2^1000`.  The variants `secRat`, `secWithPeriod`, `secPi` followed (next section).

## `secWithPeriod`, `secRatWithPeriod`, `secRat`, `secPi`, `secPiRat` (DONE 2026-11-14, TIMED 2026-11-17)

User decision (Malachite's documented behaviour for the secant with a period): `u = 0` → `NaN`;
`x = 0` → `1`; `x/u` an even multiple of `1/2` → exactly `1`, an odd multiple → exactly `−1`;
an odd multiple of `1/4` is a pole and the result is **exactly `+∞`** ("the cosine is `+0.0` at
every such point, and the secant is its reciprocal"); an odd multiple of `1/8` → `±√2`.
`AzBigExpFloat/SecWithPeriodBracket.lean`, `AzBigExpFloat/SecWithPeriod.lean`, Equivs,
`Tests/SecWithPeriod.lean`.

* Specification `Spec.secPole θ` = `1 / cos θ`, `⊤` where `cos θ = 0` (it depends on `cos θ`
  only: `secPole_congr`, so the reduction is that of the cosine, with no sign — unlike
  `tanPole`, whose pole sign is that of the sine, IEEE's `tanPi`).  `Spec.secWithPeriod`,
  `Spec.secPi`.  This matches AzBigExpFloat's own `cosWithPeriod`, which returns the unsigned `zero`
  at those points.
* `secPeriodCore r` (shared by the float and the rational function) by the reduced denominator
  of the exact reduction (Niven for the cosine): `1` → `1`, `2` → `−1`, `4` → `(infinity true,
  .eq)`, `3` → `−2`, `6` → `2` (the last two are exact values the Malachite text does not list
  but which follow from `cos = ∓1/2`), otherwise the loop on
  `secPeriodApprox r = tanOfSinCos (Encl.exact one, cosPeriodBracket r w) (w + 12)`.  The odd
  eighths are ordinary irrational values (`±√2`), computed by the loop.
* Generic lemmas `reciprocal_valid_or_none`, `reciprocal_isSome_exists` for the reciprocal of any
  family of cosine brackets with widths tending to zero; `secPeriodApprox_*` and `secRatApprox_*`
  are instances.
* Also `secRatPrecRound`/`secRat` (`sec q`, no period: `tanOfSinCos` over `cosRatBracket`,
  `secTiny?` at `ratExpBound q`; `secRatPrecRound_eq = roundVal p mode (Spec.sec q)`), and the
  period-`2` instances `secPi`, `secPiRat`.

NOT timed.  Tests: all the listed special cases with both signs and several modes, `√2` to 59
digits at `45°`, every whole degree of two turns and every third of a degree against the rounded
reciprocal of the cosine at `p + 300` bits, tiny and huge arguments, `secRat` against the float
`sec`, `secPi` at integers and half-integers (also `≈ 10²⁰`).  (Test note: for a tiny argument the
reciprocal-of-rounded-cosine reference is itself wrong — the 353-bit cosine rounds to exactly
`1` — so those cases are checked directly.)  Not done: `csc`, `cot`.

## The cosecant family (DONE 2026-11-14, fuel-free, TIMED 2026-11-17)

User request with Malachite's special values for the cosecant with a period: `u = 0` → `NaN`;
`x = 0` → `∞`; `x/u` a multiple of `1/2` is a pole and the result is exactly `±∞` **with the
sign of `x`** ("the sine is a zero carrying that sign, and the cosecant is its reciprocal, which
keeps the function odd"); reduced denominator `4` → exactly `±1`, `12` → exactly `±2`.
`AzBigExpFloat/CscBracket.lean`, `AzBigExpFloat/Csc.lean`, Equivs, `Tests/Csc.lean`: `cscPrecRound`/`csc`,
`cscRatPrecRound`/`cscRat`, `cscWithPeriodPrecRound`/`cscWithPeriod`,
`cscRatWithPeriodPrecRound`/`cscRatWithPeriod`, `cscPiPrecRound`/`cscPi`,
`cscPiRatPrecRound`/`cscPiRat`, each with its correct-rounding theorem.

* **Specification** `Spec.cscSigned a θ` = `1 / sin θ`, and where `sin θ = 0` the infinity `⊥`
  for `a < 0`, `⊤` otherwise (so `+∞` at `a = 0`: AzBigExpFloat's zero is unsigned, Malachite's
  `f(0, u, p, m) = ∞`).  `Spec.csc a = cscSigned a a`, `Spec.cscWithPeriod a u =
  cscSigned a (2π a / u)`, `Spec.cscPi a = cscSigned a (π a)`.  After the reduction:
  `Spec.cscCore neg θ` (`cscSigned_two_pi_div`, `cscSigned_self`).
* **Brackets**: the reciprocal of a sine bracket by `tanOfSinCos (Encl.exact one, ·)` —
  `sinBracket` (float), `sinRatBracket` (rational), `sinPeriodBracket` (after `periodFrac`) —
  with the generic `reciprocalNeg_valid_or_none` / `reciprocalNeg_isSome_exists` (signed version
  of the secant's lemmas).
* **`cscPeriodCore neg r`** by the reduced denominator (Niven for the sine): `1, 2` →
  `(infinity (!neg), .eq)`; `4` → `±1`; `12` → `±2`; otherwise the loop.
* **Tiny arguments are essential here** (`csc x ≈ 1/x` is huge and the absolute sine bracket
  would need `|e|` extra bits): `cscTinyCore?` with floats `alo ≤ a ≤ ahi`:
  `csc a ∈ (1/a, 1/a + a]` (`csc_bounds_of_small`, from `a − a³/6 < sin a < a`), bracket
  `[⌊1/ahi⌋, ⌈⌈1/alo⌉ + ahi⌉]` at `p + 72` bits, decided when `2|e| ≥ p + 72`.  Float:
  `alo = ahi = |x|`; rational: floor and ceiling of `|q|`; with a period: `periodTinyArg`
  (`ylo ≤ 2π m 2^E / u ≤ yhi`, the lower one positive).
* **Bug found by the first test run** (before the proofs could not see it — it was a
  performance bug, not a correctness one): the tiny test was first made on the negated, swapped
  bracket for `x < 0`; for `x = −2^k` the end `−1/|x|` is exact and then sits at the *closed* end
  of the half-open test of `roundingPossible`, which rejects it, and the function fell through to
  the Ziv loop with `e = −2^30` (a hang).  Now the test is always made on the positive value in
  the negated mode and the result negated (as `sinTiny?`/`tanTiny?` do).  Lesson: a tiny path
  whose bracket has an **exact** end must put that end at the open side for both signs.
* Special values: `csc NaN = csc (±∞) = NaN`; `csc 0 = +∞` at every precision; `p = 0` → `NaN`
  for a nonzero argument.

NOT timed.  Tests: special values, `csc 1` to 59 digits (exact-rational reference), sweeps
against the rounded reciprocal of the sine at `p + 300` bits (float, rational, with period, every
whole degree and every third of a degree), `±2^(−2^30)` (results `±2^(2^30)`), poles with both
signs, the denominators `4` and `12`, `cscPi` at integers and half-integers.  Pole conventions now
in the library: `tan` — IEEE `tanPi` (sign of the sine); `sec` — always `+∞`; `csc` — the sign of
the argument.

## The cotangent family (DONE 2026-11-14, fuel-free, TIMED 2026-11-17)

User request "let's do cot", **without a Malachite specification of the special values**: the
pole convention below is our own choice and should be confirmed.  `AzBigExpFloat/CotBracket.lean`,
`AzBigExpFloat/Cot.lean`, Equivs, `Tests/Cot.lean`: `cotPrecRound`/`cot`, `cotRatPrecRound`/`cotRat`,
`cotWithPeriodPrecRound`/`cotWithPeriod`, `cotRatWithPeriodPrecRound`/`cotRatWithPeriod`,
`cotPiPrecRound`/`cotPi`, `cotPiRatPrecRound`/`cotPiRat`, each with its correct-rounding theorem.

* **Convention**: `cot = cos / sin` with the zero of the sine carrying the sign of the argument
  (as for `csc`), so a pole is the infinity with the sign of `x` times the sign of the cosine
  there.  This is the reciprocal of the signed zeros of IEEE 754 `tanPi` and keeps the function
  odd: `cotPi 0 = +∞`, `cotPi 1 = −∞`, `cotPi 2 = +∞`, `cotPi (−1) = +∞`.  `cot 0 = +∞`
  (unsigned zero).  `u = 0` → `NaN`.
* **Specification** `Spec.cotSigned a θ`, `Spec.cot a = cotSigned a a`, `Spec.cotWithPeriod`,
  `Spec.cotPi`; after the reduction `Spec.cotCore neg θ`.
* **Brackets**: `tanOfSinCos` on the *swapped* `sinCosBracket` (one evaluation gives numerator
  and denominator), likewise rational and with a period; `quotient_isSome_exists` is the generic
  Ziv certificate of a quotient bracket.
* **`cotPeriodCore neg r`** by the reduced denominator (Niven for the tangent): `1` →
  `(infinity (!neg), .eq)`; `2` → `(infinity neg, .eq)`; `4` → `(zero, .eq)`; `8` → `±1`;
  otherwise the loop.
* **Tiny arguments** (essential, as for `csc`): `1/a − a < cot a < 1/a`
  (`cot_bounds_of_small`), tested on `−cot a ∈ [−⌈1/alo⌉, −⌊⌊1/ahi⌋ − ahi⌋]` so that the exact
  end `−1/|x|` of a power of two is at the open side for both signs (the lesson of the cosecant).

NOT timed.  Tests: special values, `cot 1` to 57 digits (exact-rational reference), sweeps
against the rounded quotient `cos / sin` of `sinCos*` at `p + 300` bits (float, rational, with
period, every whole degree and every third of a degree), `±2^(−2^30)`, poles with both signs,
the denominators `4` and `8`, `cotPi` at integers, half- and quarter-integers.  Pole conventions
in the library: `tan` — IEEE `tanPi`; `sec` — always `+∞`; `csc` — the sign of the argument;
`cot` — the sign of the argument times the sign of the cosine.  The six trigonometric functions
are complete.

## Catalan's constant `G` (DONE 2026-11-15, fuel-free, TIMED 2026-11-15)

User request ("let's implement Catalan's constant", with OpenAI's 2026 irrationality proof).
Files: `Theory/Transcendental/Catalan.lean` (theory), `Theory/Transcendental/CatalanIrrational.lean` (bridge),
`Theory/CatalanIrrational/` (vendored proof, 489 files), `AzNat/HypSplit.lean` + `Equiv` + `Tests`,
`AzBigExpFloat/CatalanBracket.lean` + `Equiv`, `AzBigExpFloat/Catalan.lean` + `Equiv` + `Tests`.

* **Formula.**  The defining series `∑ (−1)^j/(2j+1)²` converges like `1/j`.  Ramanujan's
  `G = (π/8) ln(2 + √3) + (3/8) ∑ 1/((2k+1)² C(2k,k))` (ratio `→ 1/4`, 2 bits per term) is proved
  from first principles in `Theory/Transcendental/Catalan.lean` (log-tangent integral, triplication of
  the tangent, Wallis' integrals — see the file header).  Candidates not taken: the
  Lupaş/Pilehrood–Guillera series (also `≈ 2`–`3` bits per term, purely rational, but their
  proofs are Wilf–Zeilberger certificates that would have to be found first).
* **The logarithm as a series.**  `ln(2 + √3) = 2 artanh(1/√3) = 2√3 ∑ 1/((2k+1) 3^{k+1})`, so
  `G = √3 · π · (A/4) + 3S/8` with two rational series and no call to `ln`: at low precision the
  second splitting (`≈ 0.67 w` tiny terms) is cheaper than a logarithm, and the bracket is a
  product of three positive enclosures.  **Revisit when timing**: at very high precision one
  AGM logarithm (`lnBracketOf` of `2 + √3`, with a widening for the inexact argument) should
  beat the second splitting.
* **Engine** (`AzNat/HypSplit.lean`): the `(P, Q, T)` form for `∑ ∏_{j≤k} p(j)/q(j)`, generic
  in the leaf, merge `(P₁P₂, Q₁Q₂, T₁Q₂ + P₁T₂)`; `p(k) = k(2k−1)`, `q(k) = 2(2k+1)²` for `S`.
  `A` uses the existing `(T, B, Q)` engine with leaf `(1, 2l+1, 3)`.  The constant factors `3/8`
  and `1/4` are folded into the exact fractions.
* **Bracket** (`catalanBracket w`): `N_S = ⌊(w+10)/2⌋ + 1` (`4^N ≥ 2^(w+11)`, tail of `3S/8`
  `≤ 2^(−w−12)`), `N_A = 2(⌊(w+10)/3⌋ + 1)` (`9^m ≥ 8^m`, tail of `√3πA/4` `≤ 2^(−w−11)`), floats of
  `w + 16` bits; lower end all rounded down (truncated positive series are lower bounds, no tail
  term), upper end all rounded up plus `2^(−w−10)`.  `catalanBracket_spec`: enclosure and width
  `≤ 2^(−w)` (absolute error tracking through the products, `mulFloor_sub_le`/`mulCeil_sub_le`:
  lower end within `22u + 2^(−w−11) + 2^(−w−12)`, upper within `52u + 2^(−w−10)`, `u = 2^(−w−16)`).
* **Loop:** `zivLoopCertified` — the certificate is `irrational_catalanConstant`, the theorem of
  an OpenAI model (September 2026; Lean formalization in <https://github.com/openai/math>,
  `lean/OAI/NumberTheory/Catalan/`).  A Lake dependency on that repository was not an option
  (≈ 54 000 files, ≈ 30 patched dependencies, Lean 4.34.1, another Mathlib commit), so the
  import closure of the theorem is **vendored** in `Azurite/Theory/CatalanIrrational/` (489 of the 981
  upstream Catalan files, 7 `ZetaFive` files, and the 10-file weak PNT that upstream adapted
  from PrimeNumberTheoremAnd), with attribution headers; it needs only Mathlib, has no `sorry`,
  no `native_decide`, and passes the 3-axiom check.  It compiled on Lean 4.35.0 after replacing
  two deprecated lemma names.  Cost: 6.8 MB of source, first build ≈ 40 min at `-j 4`
  (≈ 150 CPU-minutes; the slowest files are the `Determinants/Fixed*` certificates, up to 200 s).
* **Tests:** 1, 2, 3, 53, 100 bits in nearest/floor/ceiling against an independent 2000-bit
  evaluation (Python integers; Ramanujan's formula and Broadhurst's BBP-type formula agree to
  2057 bits), precision `0`, decimal strings at 53/200/400 bits; the splitting fractions.
* **Not done:** timings (ask first); the `ln`-based variant for high precision.

## Future: Olver's algorithm for recurrence-defined families (PLANNED, 2026-11-04)

Candidate method for functions defined by a three-term recurrence whose wanted solution is
recessive (minimal): `Jₙ(x)`, `Iₙ(x)`, spherical Bessel functions, Legendre `Qₙ`, Anger–Weber and
Struve functions, and Clenshaw-type Chebyshev-series solutions of ODEs. Not a replacement for
binary splitting of convergent series (`exp`, `ln`, `Γ`, …); it pays off for whole columns
`w₀, …, w_M` (`O(N)` work) and where a direct series cancels badly (e.g. `Jₙ(x)` for large `x`).

The formal groundwork exists (DLMF §3.6(v) and Olver (1967a), `Azurite/Texts/DLMF/Chapter3/`):

* `Section6Olver`: `pₙ`, `eₙ` (3.6.8), back substitution 3.6.10; `olverW_eq` — with `pₙ`, `eₙ`
  exact, the computed values are exactly `wₙ − (w_N/p_N) pₙ`, so the only error is truncation.
* `Section6OlverError`: truncation error `pₙ ∑_{s≥N} eₛ/(pₛp_{s+1})` (`olver_5_01`), the step
  `N → N + 1` (`olver_4_10`, predicts the change before back substitution), rounding propagation
  (`olver_7_01`, `olver_7_02`, `olver_backsub_propagation`).
* `Section6OlverGeneral`: general normalization `∑ mᵣwᵣ = k` (`olver_9_04`, `olver_9_10`), Theorem 2
  (convergence), strict bounds `olver_10_07` (`ρ`-bounds `IsRhoBound`, tail series `E_N`).

Sketch of a certified implementation (`olverEnclosure`):

1. Run the forward elimination (`pₙ`, `eₙ`) in exact `AzInt`/`AzRat` or in dyadic enclosures with
   outward rounding (cf. the Table 3.5.20 evaluator `rdDown`/`rdUp`); `pₙ` grows fast, so exact
   rationals get large — prefer dyadic balls.
2. Choose `N` by 3.6.9 / Olver (4.11)–(4.12) / (9.15) as a first guess; certify with the strict
   bound (10.07) (or (5.01) plus a tail bound).
3. Back substitution in ball arithmetic; propagation factor `pᵣ/pₛ` (§7) keeps it stable except
   for ill-posed normalizations (`|f₀|` small; (7.02)) — absorbed by the Ziv loop raising the
   working precision.
4. Ziv loop: raise `N` and/or precision until the enclosure decides the rounding; Theorem 2
   gives termination.

Open per-family obligations: a certified bound for the tail `E_N` (e.g. eventual monotone or
geometric decay of `eₛ/(pₛp_{s+1})` or of `(1 + ρ)` products), the `ρ`-bounds from the
coefficients, and nonvanishing of `pₙ` (`p₂, …, p_N ≠ 0`, Olver §4).

First prototype: `Jₙ(x)` for rational `x`, `n = 0, …, M`, with Olver's Example 3 normalization
`J₀ + 2J₂ + 2J₄ + ⋯ = 1` (the §9 general-normalization case). The recursions are structural pair
recursions, so the same code can run under `decide +kernel` for DLMF numerics.

## `1^x = 1` for every float exponent (MPFR convention, 2026-11-10)

User request: match MPFR, where `1^y = 1` even for `y = NaN` or `±∞`.  Audit of the functions
with an `AzBigExpFloat` exponent: `powPrecRound` (`x^y`) and `ratPowPrecRound` (`q^y`) already did this
(`1^NaN = 1`, `(±1)^(±∞) = 1`; `Spec.pow_one_left`).  Changed: `powBasePrecRound` (`u^x`) and
`powBaseM1PrecRound` (`u^x − 1`) for `u = 1` now give `1` and `0` at `x = NaN, ±∞` (they gave
`NaN`).  `pow2`, `pow10` and their `M1` variants have bases `≠ 1` and are unchanged.  The
`p = 0` convention is kept: `1` at precision `0` is `NaN`, `0` is exact.  Specs:
`Spec.powBase u (±∞) = 1` for `u = 1`; `Spec.powBaseOpt`/`Spec.powBaseM1Opt` on `Option EReal`
(`NaN` = `none`); the main theorems are now `powBasePrecRound_eq`/`powBaseM1PrecRound_eq`, and the
`liftVal` forms take `u ≠ 1` (`pow10` passes `by decide`).

## `powIntPrecRound` for huge `|n|` (FIXED 2026-11-10)

Malachite oracle report: `powIntPrecRound` formed the exact `m^|n|`, about `|n| bits(m)` bits (up
to `~10⁹`), so in-range powers with a huge exponent took over 10 s each
(`0xd37634d.effc4816e65732919e1337bdf6#131 ^ 1247529` at 19 bits, `(−0x2.c68E+15#13) ^
12805738` at 31, `0x4.000000000000001fc0003ffffffffffffff00007E-10#163 ^ 2096128` at 163).
`powPrecRound` already avoided this for integer float exponents (`powIntOrZiv`); the
`AzInt`-exponent entry point did not.  Fix: the exact function is now `powIntExactPrecRound`
(`PowInt.lean`, spec `powIntExactPrecRound_eq_liftVal`), and the public `powIntPrecRound`/`powInt`
live in `Pow.lean`: the special values through the exact function, a finite `x` and `n ≠ 0`
through `powIntOrZiv` — the exact power when `|n| (size m' − 1) ≤ p + 1` (`powIntCheap`), else
the certified Ziv loop on `exp (n ln |x|)` (never a rounding boundary,
`not_mem_floatSet_of_not_cheap`).  Spec unchanged in form: `powIntPrecRound_eq_liftVal`, now in
`Equiv/Pow.lean`.  The bracket uses `ln`/`exp` at about `p + size |n| + guard` bits rather than
MPFR's repeated squaring with directed rounding; the three reported cases take about 20 ms each
in the interpreter (not benchmarked).  Tests (`Tests/PowInt`): the three cases and the Ziv path
against `powIntExactPrecRound` (`3^100000` at 10 bits, `(−3)^(±10001)` at 30 bits, directed).

## `(−1)^y` for a huge integer float `y` (FIXED 2026-11-10)

Malachite oracle report: `powPrecRound (−1) y` with `y = 2^(2^30)` (`0x4.0E+268435455#1`, from the
exhaustive tests) took over 60 s: the integer path converted `y` to a `2^30`-bit `AzInt`
(`truncToAzInt`) and powered `1` by squaring over all its bits.  Fixes:
* `isOddInteger y` (`Pow.lean`): `y = ±m' 2^t` with `m'` odd is an odd integer iff `t = e − size m
  + tz(m) = 0`, read off the exponent and the trailing zeros (`isOddInteger_iff`).  Used by
  `negOnePow y` (`±1` rounded, `negOnePow_eq`), by `powIntOfFloat` (the integer-`y` branch of
  `powPrecRound`: `negOnePow` when `|x| = 1`, i.e. `x = −1` there, else `powIntOrZiv` at
  `truncToAzInt y`; `powIntOfFloat_eq`), by `ratPowPrecRound` for `q = −1`, and for the
  `(−∞)^y` sign in place of `isInteger y && odd (truncToAzInt y)`.
* `powOdd o k` (`PowInt.lean`, `powOdd_eq`): `o^k` for the odd part `o` of a significand, `o`
  itself when `o = 1` without converting `k` to a `Nat`; used by `powIntExactPrecRound` and the
  exact branch of `ratPowIntOrZiv`, so `powIntPrecRound (−1) n` and `(±2^j)^n` never power
  over the bits of `n` (`(−1)^(2^(2^20) + 1)` in 9 ms in the interpreter).
Measured (interpreter, not benchmarked): `(−1)^y`, `(−∞)^y`, `ratPow (−1) y` at `y = 2^(2^30)` in
0–7 ms.  Inherent and unchanged: `(±2^j)^y` for such `y` has a `2^30`-bit result exponent.
Tests: `Tests/Pow`, `Tests/RatPow`, `Tests/PowInt`.

## `cos`/`sin` with a period for a huge float `x` (FIXED 2026-11-10)

Reported from the Malachite oracle: `cosWithPeriodPrecRound x u` for `x = m 2^E` with `E ≈ 2^28`
took ≈ 200 ms per call, all of it in `periodFrac`, which shifted `m` out to `m 2^E` (`2^28` bits)
before reducing mod the 64-bit `u`.  Now the `E ≥ 0` numerator is `((m mod u)(2^E mod u)) mod u`,
the same number (so `ofAzNats` gives the same reduced rational and the Niven denominator tests
are unchanged), with `powTwoMod u n = 2^n mod u` by square-and-multiply over the bits of `n`
(`powTwoModAux`, structural fuel `n`, recursion depth `log₂ n`; intermediate values below
`2u²`, i.e. under 129 bits).  `powTwoMod_toNat` and the new `periodFrac_spec` proof
(`Nat.mul_mod`) are in `Equiv/CosWithPeriodBracket.lean`.  The fix covers `sinWithPeriod`,
`cosPi`, `sinPi` (all go through `periodFrac`).  The `E < 0` branch is unchanged: a tiny `x`
is caught by `cosTiny?`/`sinPeriodTiny?` first, so `|E|` stays near the precision there;
`periodFracRat` only reduces the input's own numerator.  Interpreter smoke timing (not
benchmarked): `cos` and `sin` of `3·2^(2^28)` with period `u` ∈ {3, 7, 360, 2^64 − 1} together
26–52 ms per `u`, at 53 bits.  Tests: `Tests/CosWithPeriod.lean`, `Tests/SinWithPeriod.lean`
(huge `x` against the equivalent small residue).

**Timings (2026-11-15, `az_float_catalan`, ms per call, median of 3 passes;
`Benchmark/AzBigExpFloatCatalan.lean`).**  Pieces of one bracket at `w = P + 64`: `splitS`/`splitA`
the two binary splittings, `serBr` the two `seriesBracket`s, `sqrt3` the two roundings of `√3`,
`piBr` = `piBracket`; `pi P` and `eulerGamma P` for reference.

| bits | `G` | `splitS` | `splitA` | `serBr` | `sqrt3` | `piBr` | `pi` | `γ` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 53 | 0.088 | 0.016 | 0.022 | 0.009 | 0.010 | 0.019 | 0.018 | 0.267 |
| 200 | 0.162 | 0.042 | 0.051 | 0.013 | 0.012 | 0.029 | 0.029 | 0.639 |
| 1000 | 0.808 | 0.320 | 0.274 | 0.050 | 0.027 | 0.119 | 0.120 | 5.66 |
| 5000 | 10.77 | 5.59 | 3.45 | 0.348 | 0.158 | 1.13 | 1.13 | 82.1 |
| 20000 | 117.1 | 65.1 | 36.1 | 2.74 | 1.10 | 12.5 | 12.4 | 777.6 |

One bracket suffices at every size.  `G` costs 5–9 × `π` and is 3–7 × faster than `γ`.  The two
splittings are 77 % (1000 bits) to 86 % (20000 bits) of the time, `S` (ratios with `(2k+1)²` and
the central binomial) nearly twice `A` at 20000 bits; at 53 bits the pieces sum to 0.076 of the
0.088 ms.  Candidates if it ever matters: a faster-converging formula for `G` (fewer, cheaper
terms), removing common factors in the splitting of `S`.

## Arctangent `atan` (DONE 2026-11-15, fuel-free, TIMED 2026-11-15)

First of the inverse trigonometric functions (user request; `asin`, `acos`, `atan2` to follow on
the same core).  Own algorithm from first principles — no new series, no new splitting engine:
the arctangent is obtained from the existing sine/cosine machinery by a **certified Newton-like
iteration of order three** on `tan y = t`.

* **Step** (`atanStep`): for `0 ≤ t ≤ 1` and a fixed-point `0 ≤ y ≤ arctan t`,
  `arctan t = y + arctan δ` with `δ = tan (arctan t − y) = (t cos y − sin y)/(cos y + t sin y)`
  (`arctan_sub_eq_arctan_div`) and `δ − δ³/3 ≤ arctan δ ≤ δ`.  `sin y`, `cos y` are the
  enclosures of `sinCosFix` (MCA Alg. 4.4); the result `[y + δ_lo − δ_hi³/3, y + δ_hi]` is an
  enclosure whatever `y` is, and has width `δ³/3 + 2^(−K−40)`.
* **Levels** (`atanLoop`): level `K` (width `≤ (3/4) 2^(−K)`, `atanLoop_spec`) takes `y` from the
  lower end of level `⌈K/3⌉` truncated to `⌈K/3⌉ + 3` bits and works at `K + lg K + 64` bits;
  levels `K ≤ 1` are `[t − t³/3, t]`.  Structural recursion on fuel `K` (kernel-friendly).  The
  cost is dominated by one `sinCosFix` at the top precision with a third of the argument bits.
* **Reduction** (`atanBracket`): `|x| < 1` → `K = w + 8 − ex` (relative accuracy); `|x| ≥ 1` →
  `π/2 − arctan (1/|x|)`, the loop at the floor of the reciprocal, the upper end widened by the
  width of the reciprocal (`arctan_sub_arctan_le`).  Width `≤ 2^(−w)` (`atanBracket_spec`).
* **Function** (`atanPrecRound`, `atan`): `zivLoopCertified`, total by `irrational_arctan_rat`
  (from `irrational_tan_rat`); tiny arguments by `atanTiny?` = the `sinTiny?` test
  (`sinTiny?_eq_of`, now generic in an odd `f` with `a − a³ ≤ f a < a`); `±∞ ↦ ±π/2` through
  `piDiv2PrecRound`.  `atanPrecRound_eq_liftVal` (axioms: the three standard ones).

For the wrappers: `atanLoop t K K` takes an exact float `t ∈ [0, 1]`; an inexact argument is
handled as in the `|x| ≥ 1` branch (lower end + Lipschitz widening).  Plan: `asin x = arctan
(x/√(1 − x²))` and `acos x = 2 arctan √((1 − x)/(1 + x))` (not `π/2 − asin`), then `atan2`.
Possible later optimisations: order five (`+ δ⁵/5`), skipping the low levels for small `t`
(the base already gives `3 |lg t|` bits).  Tests: `Tests/Atan.lean` (independent 1400-bit
Python reference).
**Timings (2026-11-15, `az_float_atan`, ms per call, median of 3 alternating passes;
`Benchmark/AzBigExpFloatAtan.lean`).**  `brkt` = one `atanBracket` at `w = P + 64`; `low` = the levels
of `atanLoop` below the top one (`|x| < 1` only).

| bits | x | `sin` | `ln` | `atan` | `brkt` | `low` | atan/sin | atan/ln |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 53 | 1/1000 | 0.101 | 0.067 | 0.191 | 0.189 | 0.087 | 1.88 | 2.84 |
| 53 | 5/7 | 0.136 | 0.080 | 0.384 | 0.415 | 0.252 | 2.81 | 4.77 |
| 53 | 3 | 0.114 | 0.082 | 0.404 | 0.415 | – | 3.53 | 4.88 |
| 53 | 1000 | 0.212 | 0.093 | 0.264 | 0.234 | – | 1.24 | 2.83 |
| 200 | 5/7 | 0.257 | 0.146 | 0.594 | 0.592 | 0.372 | 2.30 | 4.06 |
| 200 | 3 | 0.208 | 0.142 | 0.613 | 0.622 | – | 2.93 | 4.29 |
| 1000 | 1/1000 | 0.600 | 0.551 | 1.031 | 1.055 | 0.401 | 1.71 | 1.86 |
| 1000 | 5/7 | 0.786 | 0.542 | 1.308 | 1.346 | 0.664 | 1.66 | 2.41 |
| 1000 | 3 | 0.613 | 0.579 | 1.417 | 1.426 | – | 2.31 | 2.44 |
| 1000 | 1000 | 0.855 | 0.601 | 1.040 | 1.023 | – | 1.21 | 1.72 |
| 5000 | 5/7 | 7.50 | 5.44 | 7.83 | 7.48 | 2.12 | 1.04 | 1.44 |
| 5000 | 3 | 4.20 | 5.18 | 8.43 | 8.45 | – | 2.00 | 1.62 |
| 20000 | 1/1000 | 61.0 | 49.2 | 54.6 | 54.0 | 10.1 | 0.89 | 1.11 |
| 20000 | 5/7 | 72.0 | 50.1 | 63.7 | 64.5 | 12.3 | 0.88 | 1.27 |
| 20000 | 3 | 46.6 | 56.1 | 82.5 | 83.0 | – | 1.76 | 1.47 |
| 20000 | 1000 | 75.3 | 49.3 | 70.3 | 71.5 | – | 0.93 | 1.42 |

One bracket suffices everywhere (`atan` = `brkt`).  At large precision `atan` costs about one
`sin` (0.9–1.05 × for `|x| < 1`) and 1.1–1.5 × `ln`; the lower levels are under 20 % there, and
`|x| ≥ 1` pays `piBracket` (13 ms at 20000 bits) and two divisions on top.  At small precision
it is 2–3.5 × `sin` and 3–5 × `ln`, and the lower levels are 45–65 % of a bracket (0.25 of
0.38 ms at 53 bits for `5/7`): each of the ≈ 4 levels below the top works at
`K + lg K + 64` bits, so the 64 guard bits and the per-level overhead dominate.  Candidates:
fewer, cheaper low levels (a `UInt64`/table seed of ≈ 20 bits, smaller guard at the low
levels), order five, and the skipping of levels for small `t`.

**Tuning of 2026-11-15 (small precision; supersedes the description of the step and the levels
above).**  Two changes, both proven, `atanPrecRound_eq_liftVal` unchanged:

* **Machine-word seed.**  `atanSeedFix` computes `arctan t` in 62-bit fixed point with `UInt64`
  arithmetic (Euler's series `(t/D) ∑ (2·4·…·2n)/(3·5·…·(2n+1)) z^n`, `D = 1 + t²`,
  `z = t²/D ≤ 1/2`; `1/D` by one machine division and two Newton steps), minus `256` units:
  measured `210`–`335` units of `2^(−62)` below `arctan t`.  It is **unverified**:
  `atanStepAt` returns a flag (the lower end of the enclosure of `t cos y − sin y` is not
  negative, which certifies `y ≤ arctan t`), `atanSeeded?` measures the width of the result,
  and the proven recursion is the fallback (reached in practice only when the seed is `0`,
  `t < 2^(−54)`).  `atanStepAt_spec`, `atanSeeded?_spec`.
* **Order five.**  The upper end uses `arctan δ ≤ δ − δ³/3 + δ⁵/5`
  (`arctan_le_sub_cube_add_fifth`): the width of a step is `δ⁵/5 + 2^(−K−40)`, a level takes
  `y` from level `⌈K/5⌉`, and one step from the seed gives `K ≤ 256`.

So `K ≤ 256` costs one step (53 and 113 bits), `K ≤ 1280` two.  Timings (`az_float_atan`, ms
per call, same machine and session as the table above):

| bits | x | `sin` | `ln` | `atan` before | `atan` after | gain | after/sin | after/ln |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 53 | 1/1000 | 0.108 | 0.073 | 0.191 | 0.130 | 1.5 | 1.20 | 1.77 |
| 53 | 5/7 | 0.143 | 0.084 | 0.384 | 0.167 | 2.3 | 1.16 | 1.98 |
| 53 | 3 | 0.116 | 0.084 | 0.404 | 0.198 | 2.0 | 1.71 | 2.34 |
| 53 | 1000 | 0.191 | 0.086 | 0.264 | 0.158 | 1.7 | 0.82 | 1.83 |
| 113 | 5/7 | 0.190 | 0.113 | 0.449 | 0.186 | 2.4 | 0.97 | 1.64 |
| 113 | 3 | 0.156 | 0.113 | 0.467 | 0.224 | 2.1 | 1.43 | 1.98 |
| 200 | 5/7 | 0.263 | 0.146 | 0.594 | 0.339 | 1.75 | 1.29 | 2.31 |
| 500 | 5/7 | 0.421 | 0.282 | 0.866 | 0.515 | 1.7 | 1.22 | 1.82 |
| 1000 | 5/7 | 0.836 | 0.578 | 1.308 | 0.829 | 1.6 | 0.99 | 1.43 |
| 1000 | 3 | 0.611 | 0.575 | 1.417 | 0.998 | 1.4 | 1.63 | 1.73 |
| 5000 | 5/7 | 7.10 | 5.20 | 7.83 | 5.76 | 1.36 | 0.81 | 1.10 |
| 20000 | 5/7 | 71.9 | 48.9 | 63.7 | 52.8 | 1.21 | 0.73 | 1.07 |
| 20000 | 3 | 42.5 | 49.0 | 82.5 | 66.1 | 1.25 | 1.55 | 1.34 |

With the first tuning step alone (seed, order three) 53 bits were the same and 113 bits took
0.33 ms (`5/7`).  Remaining: 200 bits falls just above the one-step range (`K = 272`); `|x| ≥ 1`
pays `piBracket` and two divisions (0.03–0.06 ms at small precision); the base could serve
levels `K ≤ 3 |lg t|` for small `t`.

## Arctangent of a rational `atanRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`atanRatPrecRound q p mode`, `atanRat q p` (`AzBigExpFloat/AtanRat.lean`), `atanRatPrecRound_eq`
(`Equiv/AtanRat.lean`): `arctan q` of an `AzRat`, correctly rounded, never through the float
nearest `q`.

* `atanWiden r_lo r_hi K V`: `atanLoop` at the float `r_lo`, upper end plus `r_hi − r_lo`
  (`arctan` is `1`-Lipschitz); `atanWiden_spec`: width `≤ (3/4) 2^(−K) + 14·2^(−V)`.
* `atanRatBracket`: `|q| ≤ 1` (`num ≤ den`) → the widening at `⌊|q|⌋_V`, `⌈|q|⌉_V`,
  `K = atanWork (ratExpBound q) w` (relative accuracy), `V = K + 64`; `|q| > 1` →
  `π/2 − arctan (1/|q|)` with the **rational** reciprocal (a swap of numerator and
  denominator), `K = w + 8`.  Width `≤ 2^(−w)` (`atanRatBracket_spec`).
* `zivLoopCertified` on `atanRatApprox`, total by `irrational_arctan_rat`; tiny arguments by
  `atanTinyRat?` = `sinTinyRat?`, whose proof is now generic (`sinTinyCore?_eq_of`,
  `sinTinyRat?_eq_of`: any odd `f` with `a − a³ ≤ f a < a`).

Tests: `Tests/AtanRat.lean` (1400-bit reference; `1/3` exact against the float nearest `1/3`:
same 53-bit significand, opposite side).  NOT timed; expected `atan` plus two rational
roundings.

## Arctangent with a period `atanWithPeriod` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`atanWithPeriodPrecRound x u p mode = arctan (x) u / (2π)` (`u : UInt64`), after the Malachite
specification supplied by the user (special cases: `NaN`; `±∞ ↦ ±u/4`; `0 ↦ 0`; `u = 0 ↦ 0`;
`±1 ↦ ±u/8`; no negative zero here).  `atanWithPeriodPrecRound_eq` against
`Spec.atanWithPeriod`.

* **Exactness**: `arctan (q) U / (2π)` is irrational for rational `q ∉ {0, ±1}`, `U ≠ 0`
  (`irrational_arctan_rat_mul_div_two_pi`): a rational value `v` gives `q = tan (2πr)`,
  `r = v/U`, `|r| < 1/4`, and Niven's theorem for the tangent leaves the denominators
  `1, 2, 4, 8`, of which only `r ∈ {0, ±1/8}` fit.  So `±u/4`, `±u/8` are returned through
  `setPrecRound` of the exact float (`turnFraction`), `x = ±1` detected by `eqIEEE |x| 1`.
* **Bracket**: `atanAbsEncl` (the clamped `atanBracket`, or `[|x| − |x| 2^(2e), |x|]` for a tiny
  argument — the loop never works at a precision growing with `−e`) then `atanPeriodScale`
  (interval division by `piBracket (w + 64)`, times the exact `u/2`); width `≤ 3U 2^(−w)`.
  `atanPeriodScale_spec` takes any nonnegative enclosure of an angle `≤ 2`: reusable for the
  rational variant and for `asin`/`acos` with a period.

Tests: `Tests/AtanWithPeriod.lean` (1400-bit reference; `2^(−2^30)` runs instantly).  NOT
timed; expected `atan` plus one interval division and `piBracket`.

## `atanRatWithPeriod`, `atanPi`, `atanPiRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The arctangent family is complete: `atan`, `atanRat`, `atanWithPeriod`, `atanRatWithPeriod`,
`atanPi`, `atanPiRat`.

* `atanRatWithPeriodPrecRound q u p mode = arctan (q) u / (2π)` for an `AzRat` `q`
  (`atanRatWithPeriodPrecRound_eq`): `0` at `q = 0` and for `u = 0`, `±u/8` at `q = ±1`
  (`num = den`, `abs_toRat_eq_one_iff`), otherwise the Ziv loop on `atanRatPeriodApprox` =
  `atanPeriodApproxOf (!q.sign) (atanRatAbsEncl q w) u (w + 64)`.  `atanRatAbsEncl` is the
  clamped `atanRatBracket`, or `[⌊|q|⌋ − ⌊|q|⌋ 2^(2e), ⌈|q|⌉]` for a tiny `q`
  (`e = ratExpBound q`, `2e ≤ −(w + 8)`).  `atanPeriodApproxOf_spec` is the generic statement
  for any nonnegative enclosure of an angle `≤ 2` of width `2^(−w)`.
* `atanPiPrecRound x p mode = arctan (x) / π` and `atanPiRatPrecRound q p mode`: the period-`2`
  instances (`Spec.atanWithPeriod_two`); `atanPiPrecRound_eq_liftVal`, `atanPiRatPrecRound_eq`
  against `Spec.atanPi` (`±1/2` at `±∞`).

Tests: `Tests/AtanRatWithPeriod.lean`, `Tests/AtanPi.lean` (1400-bit reference).  NOT timed.

## `atan2` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`atan2PrecRound y x p mode`, `atan2 y x` (`AzBigExpFloat/Atan2.lean`), after the Malachite
specification supplied by the user, without negative zero (a zero argument behaves as `+0`):
`atan2 (0, x) = 0` for `x ≥ 0`, `π` for `x < 0`.  `atan2PrecRound_eq_liftVal₂` against
`Spec.atan2`, which is `Complex.arg (x + iy)` for real arguments and the IEEE table at the
infinities.

* **Reduction**: `± φ` with the sign of `y`, `φ = atan2 (|y|, x)`; with `A = arctan r`,
  `r = min/max ∈ (0, 1]`: `φ = A`, `π/2 − A`, `π − A`, `π/2 + A` by octant (`atan2Bracket`,
  `piShiftEncl`).  Only `φ = A` needs relative accuracy (`atanQuotRel`: level
  `atanWork (ey − ex + 1) w`, or `[q − q 2^(2e), q']` for a tiny quotient).
* **Bridge**: `arg_eq_atan2Abs` (from `Complex.tan_arg`, `abs_arg_lt_pi_div_two_iff` and the
  two `arg_neg_eq_arg_±_pi` lemmas).  **Irrationality**: `tan (arg z) = y/x` is rational and
  `arg z ≠ 0`, so `irrational_tan_rat` applies (`irrational_arg_of_rat`).
* **Constants**: `π`, `π/2`, `π/4` from `PiConstants`; `3π/4` is new
  (`piThreeQuartersPrecRound`, a Ziv loop on `π/2 + π/4`); signs by `signedRound` (negated
  mode).
* **GOTCHA (cost a debugging round)**: `roundingPossible l h` decides a value in `(l, h]` by
  comparing the `(p+1)`-bit floors of the ends.  An enclosure whose **upper** end is exactly a
  float of the target precision (here `q` itself for a tiny float quotient, `arctan q < q`) is
  never separated — the certified loop then doubles `w` until the tiny branch is left
  (`w ≈ 2^31`), i.e. hangs in practice although termination is proven.  Fix: the loop runs on
  the negative angle `−φ` (exact end below), in the negated mode for `y > 0`, the result
  negated.  The same orientation trick is in `sinTinyCore?`.  Check this whenever an end of a
  bracket can be exact.

Tests: `Tests/Atan2.lean` (the whole special table, eight octants, directed modes, extreme
ratios `2^(±2^30)` in every octant).  NOT timed; expected `atan` plus one division (and
`piBracket` off the first octant pair).

## `atan2Rat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`atan2RatPrecRound y x p mode`, `atan2Rat y x p` for `AzRat` arguments
(`atan2RatPrecRound_eq` against `Spec.atan2`, i.e. `Complex.arg (x + iy)`).  `y = 0 ↦ 0`
(`x ≥ 0`) or `π` (`x < 0`); `x = 0 ↦ ±π/2`.  Otherwise `t = |y|/|x|` is formed as a rational
and `atan2RatBracket t x.sign w` is `atanRatAbsEncl` of `t` (or of the rational `1/t` when
`t > 1`) with the `piShiftEncl` of the octant — no float division, relative accuracy and the
tiny path inherited from `atanRatAbsEncl`.  The loop runs on the negative angle as in `atan2`
(a dyadic tiny `t` is an exact end).  Irrationality: `irrational_atan2Abs_of_rat`.

Tests: `Tests/Atan2Rat.lean` (eight octants, non-float rationals, agreement with `atan2` and
`atanRat`, homogeneity, exact tiny quotients `2^(−200)`, `2^(−5000)` with both signs).  NOT
timed.

## `atan2WithPeriod` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17) and a fix of `atanWithPeriod`

`atan2WithPeriodPrecRound y x u p mode = atan2 (y, x) u / (2π)` after the Malachite table
supplied by the user (no negative zero).  `Spec.atan2WithPeriod = Spec.atan2 · u/(2π)`, so the
table (`±u/8`, `±3u/8`, `±u/4`, `0`, `±u/2`) is a consequence of the one of `atan2`.

* **Rational values**: the axes, the infinities, the diagonals `|y| = |x|` (`eqIEEE` of the
  absolute values) and `u = 0`; returned as `setPrecRound` of the exact float (`turnFracN`).
  Everything else is irrational: `irrational_arg_mul_div_two_pi` (a rational fraction `r` of a
  turn with rational tangent has denominator `1, 2, 4, 8` by Niven; `|r| ≤ 1/2` and the reduced
  numerators leave the axes, where the tangent is `0` in Lean's convention, and the diagonals).
* **Bracket**: `ψ = S`, `u/4 − S`, `u/2 − S`, `u/4 + S` by octant, `S = arctan (r) u/(2π)`
  (`atanPeriodScale` of `atanQuot`/`atanQuotRel`), the quarter and half turns **exact** floats
  (`turnShift`).  Width `≤ 4U 2^(−w)`.
* **Values next to a rational one** (the second appearance of the exact-end problem): for a very
  unequal pair, `ψ` is within `2^(−|ey − ex|)` of the float `u/4` or `u/2`, and at any feasible
  precision one end of the enclosure *is* that float.  `atan2PeriodOrient` chooses the sign of
  the value the loop runs on so that this end is the lower one (`c − S`: negative; `c + S`:
  positive), and the driver negates back in the negated mode.

**`atanWithPeriod` fixed.**  The float `atanWithPeriodPrecRound` of earlier today evaluated
`arctan (x) / (2π) · u` directly; for a huge `x` the value is within `2^(−e)` of the float
`±u/4` and the Ziv loop needed `w ≈ e` bits (`2^1000`: fine; `2^(2^30)`: a hang, although every
proof held).  It now delegates the general case to `atan2WithPeriodPrecRound x 1 u`
(`arg (1 + ix) = arctan x`), and so does `atanPi`; `atanAbsEncl`, `atanPeriodApprox` and their
lemmas were deleted.  Tests with `2^(2^30)` added to `Tests/AtanWithPeriod.lean`,
`Tests/AtanPi.lean`.

**OPEN (same defect, rational variants):** `atanRatWithPeriodPrecRound` and `atanPiRat` still
evaluate `arctan (q) u / (2π)` directly, so a huge rational `q` costs a working precision of
about `lg q` bits (correct, only slow).  The fix is the rational counterpart of this section
(`atan2RatWithPeriod`: `u/4 − arctan (1/q) u/(2π)` with the orientation), then delegation.

Tests: `Tests/Atan2WithPeriod.lean`.  NOT timed.

## `atan2RatWithPeriod`, `atan2Pi`, `atan2PiRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The `atan2` family is complete: `atan2`, `atan2Rat`, `atan2WithPeriod`, `atan2RatWithPeriod`,
`atan2Pi`, `atan2PiRat`.

* `atan2RatWithPeriodPrecRound y x u p mode` (`atan2RatWithPeriodPrecRound_eq` against
  `Spec.atan2WithPeriod`): the rational values of the float function (`|y| = |x|` detected by
  `num = den` of the quotient `|y|/|x|`), otherwise the Ziv loop on `atan2RatPeriodApprox` in
  the orientation `atan2RatPeriodOrient`; bracket = `atanPeriodScale` of `atanRatAbsEncl` of
  the quotient or its reciprocal, shifted by the exact `u/4`, `u/2`.
* `atan2PiPrecRound`, `atan2PiRatPrecRound`: the period-`2` instances
  (`Spec.atan2WithPeriod_two`).
* **The open item of the previous section is closed**: `atanRatWithPeriodPrecRound` (hence
  `atanPiRat`) now delegates its general case to `atan2RatWithPeriodPrecRound q 1 u`, so a huge
  rational `q` costs nothing extra; `atanPeriodApproxOf`, `atanRatPeriodApprox` and their
  lemmas were deleted.  All four with-period arctangents now go through the `atan2` brackets.

Tests: `Tests/Atan2RatWithPeriod.lean`, `Tests/Atan2Pi.lean`; huge-argument cases added for
`atanRatWithPeriod` and `atanPiRat`.  NOT timed.

## Arcsine `asin` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`asinPrecRound x p mode`, `asin x` (`AzBigExpFloat/Asin.lean`), `asinPrecRound_eq_liftVal` against
`Spec.asin`.  Special values as in the Malachite table (supplied by the user after the fact,
and identical to what was implemented): `NaN` for `NaN`, `±∞` and `|x| > 1`; `±π/2` at `±1`;
`0` at `0` (no negative zero here).

* **Reduction** (changed from the earlier plan `arctan (x/√(1 − x²))`, which needs a case
  distinction at `1/√2` between `x/√` and `√/x` that cannot be decided against an inexact
  square root): the half-angle identity `arcsin a = 2 arctan t`, `t = a/(1 + √(1 − a²))`
  (`arcsin_eq_two_arctan`), `t ∈ (0, 1)` for every `a ∈ (0, 1)`.  No `π`, no cases.
* **Argument** (`asinSqrt`, `asinArg`): `1 − a` and `1 + a` correctly rounded (so `1 − a` is
  relatively accurate next to `1`), product, square root (relative error analysis:
  `α³ s ≤ s_lo`, `s_hi ≤ β³ s` with `α, β = 1 ∓ 2ε`), then `1 + √` and the quotient (absolute
  analysis); width `≤ 32·2^(−P)`.  The square-root step must be relative: `√` is not Lipschitz
  at `0`.
* **Bracket**: `atanWiden` at level `K = atanWork ex w`, `V = K + 64`, argument at `V + 8`
  bits, doubled exactly.  Tiny arguments: `asinTiny?` = `tanTiny?`, whose proof is now generic
  (`tanTiny?_eq_of`); the bounds `a < arcsin a ≤ a + a³` hold for `a ≤ 1/2` only, and the test
  only passes below `2^(−72)`, so the lemma is applied to a function patched above `1/2`.
* **Irrationality**: `irrational_arcsin_rat` from `irrational_sin_rat`.
* Exactness check (the `roundingPossible` gotcha): `arcsin a > a`, so the exact end `a` of the
  tiny enclosure is the lower one; no orientation trick needed (tested at `±2^(−2^30)`).

Next: `acos` (`acos x = 2 arctan √((1 − x)/(1 + x))`, same building blocks; `acos x` for `x`
next to `1` is small and needs the relative accuracy of `1 − x`).  Tests: `Tests/Asin.lean`
(independent reference through `arctan (x/√(1 − x²))`).  NOT timed.

## Arcsine of a rational `asinRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`asinRatPrecRound q p mode`, `asinRat q p` (`asinRatPrecRound_eq` against `Spec.asin`): `0` at
`0`, `±π/2` at `±1` (`num = den`), `NaN` for `|q| > 1` (`¬ num ≤ den`).

* `asinRatBracket`: the half-angle identity with `1 − q²` an **exact rational**; `√` by the two
  directed `sqrtRatPrecRound` (correctly rounded, relative error `2ε` — no error analysis of
  the radicand), `|q|` by its two directed roundings, then `asinArgOf` and the doubled
  `atanWiden` (`asinDouble_spec`).  The float file was refactored for this: `asinArgOf` +
  `asinArgOf_spec` (inexact numerator allowed, width `40ε`), `asinDouble_spec`.
* Tiny arguments: `asinTinyRat?` = `tanTinyRat?`, through the generic `tanTinyCore?_eq_of`,
  `tanTinyRat?_eq_of` and the patched function `asinPatch` (shared with the float version).

Tests: `Tests/AsinRat.lean` (incl. the rational `1 − 2^(−200)`, `1/(3·2^1000)`, `2^(−5000)`).
NOT timed.

## `asinWithPeriod`, `asinRatWithPeriod`, `asinPi`, `asinPiRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The arcsine family of six is complete (`asin`, `asinRat`, and these four).  After the Malachite
table for `asinWithPeriod` supplied by the user (no negative zero here).

* **Rational values** of `arcsin (x) u / (2π)`: `0` (`x = 0` or `u = 0`), `±u/4` at `±1`
  (`turnFraction`), `±u/12` at `±1/2`.  The twelfth is a rational for **every** `u` — the
  table's "when `u` is a multiple of 3" is about being a float — so it is returned as the
  correctly rounded rational `ofAzRatRound (±u/12)` (`turnTwelfth`), exact when it fits.
  `NaN` for `|x| > 1` is tested before `u = 0`, as the table asks.
* **Irrationality** elsewhere: `irrational_arcsin_rat_mul_div_two_pi` (Niven for the sine:
  denominators `1, 2, 4, 12`; `|r| ≤ 1/4` and the reduced numerators leave `r ∈ {0, ±1/4,
  ±1/12}`).
* **Bracket**: `atanPeriodScale` of `asinAbsEncl` / `asinRatAbsEncl` (the arcsine bracket, or
  the tiny enclosure `[a, a + a 2^(2e)]`).  No exact constant and no orientation are needed:
  next to `±1` the distance to the quarter turn is `≈ √(2(1 − |x|))`, bounded below through the
  precision of the argument, and the tiny enclosure is scaled by the irrational `1/π`.
* The bracket lemmas of `asin`/`asinRat` now export `0 ≤ lo` (needed by `IsEncl0W`).
* `asinPi`, `asinPiRat`: period-`2` instances (`±1/6` at `±1/2`).
* `|q| = 1/2` for a rational is detected as `num = den` of `|q| + |q|` (no appeal to
  reducedness).

Tests: `Tests/AsinWithPeriod.lean`, `Tests/AsinRatWithPeriod.lean`, `Tests/AsinPi.lean`.  NOT
timed.  Next: `acos` and its variants.

## Arccosine `acos` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`acosPrecRound x p mode`, `acos x` (`AzBigExpFloat/Acos.lean`), `acosPrecRound_eq_liftVal` against
`Spec.acos`.  Special values after the Malachite table supplied by the user: `NaN` for `NaN`,
`±∞`, `|x| > 1`; `acos 1 = 0` exactly; `acos 0 = π/2` and `acos (−1) = π` correctly rounded.

* **Reduction**: `arccos a = 2 arctan √((1 − a)/(1 + a))` for `0 < a < 1`
  (`arccos_eq_two_arctan`, argument in `(0, 1)`); `arccos (−a) = π − arccos a`
  (`piShiftEncl`).  As planned at the start of the arc — **not** `π/2 − asin`, which loses all
  relative accuracy next to `1`, where `arccos a ≈ √(2 (1 − a))` is small.
* **Argument** (`acosQuot`, `acosArg`): the correctly rounded `1 − a`, `1 + a`, their quotient
  and its square root, all with relative errors (`(1 − 6ε) Q ≤ q_lo`, `q_hi ≤ (1 + 8ε) Q`, then
  `(1 − 6ε) T ≤ √q_lo`, `√q_hi ≤ (1 + 8ε) T` because `c ≥ c²` resp. `c ≤ c²`); width `≤ 40ε`.
* **Level** (`acosWork`): `w + 8` plus half the number of leading zero bits of `1 − a` (from a
  64-bit rounding) for `x > 0`; `w + 8` for `x < 0`.  Only a heuristic for the proof (which
  needs `K ≥ w + 8`), it gives the small result its relative accuracy.
* **Irrationality**: `irrational_arccos_rat` (every rational in `[−1, 1)`, including `0`), from
  `irrational_cos_rat`.
* No tiny path: `arccos x` for a tiny `x` is next to the irrational `π/2`; nothing grows with
  the exponent (tested at `±2^(−2^30)`).
* `atanDouble_spec` is the generic doubled-`atanWiden` lemma (the arcsine has its own older
  copy `asinDouble_spec`).

Tests: `Tests/Acos.lean` (independent reference `π/2 − arctan (x/√(1 − x²))`; `1 − 2^(−190)` at
200 bits, a result of size `2^(−94)`).  NOT timed.

## `acosRat`, `acosWithPeriod`, `acosRatWithPeriod`, `acosPi`, `acosPiRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The arccosine family of six is complete, and with it the inverse trigonometric arc: 24
functions (`atan` ×6, `atan2` ×6, `asin` ×6, `acos` ×6).

* **`acosRat`**: `(1 − |q|)/(1 + |q|)` as an exact rational, `√` by the two directed
  `sqrtRatPrecRound`, `atanDouble_spec`; level `w + 8` plus half the leading zeros of the
  rational for `q > 0`.
* **`acosWithPeriod`** after the Malachite table (no negative zero): rational values `u/4`
  (`x = 0`), `0` (`x = 1` or `u = 0`), `u/2` (`x = −1`), `u/6` (`x = 1/2`), `u/3`
  (`x = −1/2`) — all through `turnRatio`, the correctly rounded rational `n u / d` (the sixth
  and the third are rational for every `u`, floats when `u` is a multiple of `3`).  `NaN` for
  `|x| > 1` before `u = 0`.  Irrational elsewhere:
  `irrational_arccos_rat_mul_div_two_pi`, one line from `cos_two_pi_mul_rat_mem_of_rat`
  (Niven for the cosine).
* **Bracket** (`acosPeriodOf`, generic over thunks so that only one enclosure is computed):
  `a ≤ 1/2`: `u/4 ∓ S_s` with `S_s = arcsin (a) u/(2π)` (`asinAbsEncl`, tiny path included);
  `a > 1/2`: `S_c = arccos (a) u/(2π)` (relative accuracy next to `1`) or `u/2 − S_c`.  The
  choice of the form is free for the proof (`arccos = π/2 − arcsin` always); it is made so
  that the scaled piece is the small one.  Exact `u/4`, `u/2`; orientation
  `acosPeriodOrientOf = xpos || !small` (positive only for `u/4 + S_s`); `orient_roundVal`
  undoes it.  A tiny `x` (value within `2^(−|e|)` of `u/4`) costs nothing extra — tested at
  `±2^(−2^30)` in all three modes.
* **`acosRatWithPeriod`**: the rational instance (`ratAbsLeHalf`, `asinRatAbsEncl`,
  `acosRatBracket false`).  **`acosPi`, `acosPiRat`**: period-`2` instances.
* `eq_signed_of_abs_eq` moved to `Equiv/AsinBracket.lean` (shared).

Tests: `Tests/AcosRat.lean`, `Tests/AcosWithPeriod.lean`, `Tests/AcosRatWithPeriod.lean`,
`Tests/AcosPi.lean`.  NOT timed.

**Inverse trig arc: open items.**  Nothing is timed except `atan` itself.  `asinDouble_spec`
duplicates `atanDouble_spec`; `negSwapApprox` (TanBracket) duplicates `enclApprox`.

## Inverse reciprocal trigonometric arc: `asec` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The user wants the inverse reciprocal functions (`asec`, then presumably `acsc`, `acot` and
their variants): there is no MPFR counterpart, so these matter.  Malachite tables are supplied
per function.

`asecPrecRound x p mode`, `asec x` (`AzBigExpFloat/Asec.lean`), `asecPrecRound_eq_liftVal` against
`Spec.asec` (`arccos (1/a)`).  Special values after the table: `NaN` for `NaN` and `|x| < 1`
(including `0`); `π/2` at `±∞`; `0` at `1` (exact); `π` at `−1`.

* **Reduction**: `arcsec a = 2 arctan √((a − 1)/(a + 1))` for `a > 1`
  (`arccos_inv_eq_two_arctan`), `arcsec (−a) = π − arcsec a`.  **No reciprocal is formed**: a
  rounded `1/x` would destroy the relative accuracy next to `1`, where the result is
  `≈ √(2 (x − 1))`.
* The arccosine file was refactored for this: `diffQuot x y`, `diffQuotSqrt x y` enclose
  `(x − y)/(x + y)` and its root for floats `0 < y < x`; `acos` is `(1, a)`, `asec` is
  `(a, 1)`.  `asecBracket` is then word for word `acosBracket`.
* Irrationality from `irrational_arccos_rat` at the rational `1/x`.
* No special path for huge `x` (next to the irrational `π/2`; tested at `±2^(2^30)`).

For the variants: `asec (x) u/(2π)` has the rational values of `acos` at `1/x ∈ {1, −1, 1/2,
−1/2}`, i.e. `x ∈ {1, −1, 2, −2}`, plus `u/4` at `±∞`; a huge `x` is exponentially close to
`u/4` (use `u/4 ∓ arcsin (1/|x|) u/(2π)` with exact `u/4` and the orientation, as in
`acosPeriodOf`).

Tests: `Tests/Asec.lean` (reference `arccos (1/x)`; `1 + 2^(−190)` at 200 bits).  NOT timed.

## `asecRat`, `asecWithPeriod`, `asecRatWithPeriod`, `asecPi`, `asecPiRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The arcsecant family of six is complete.

* **Rationals** (`asecRat`, `asecRatWithPeriod`, in `AsecRat.lean`): the reciprocal of a
  rational is an exact rational, so these are `acosRat`/`acosRatWithPeriod` at `q⁻¹` for
  `den ≤ num` (`one_le_abs_toRat_iff`) and `NaN` otherwise — two-line definitions and proofs.
* **`asecWithPeriod`** (float) after the Malachite table: `NaN` for `|x| < 1` before `u = 0`;
  `u/4` at `±∞`; `0` at `1` or for `u = 0`; `u/2` at `−1`; `u/6` at `2`, `u/3` at `−2`
  (`turnRatio`).  Irrational elsewhere (`irrational_arccos_rat_mul_div_two_pi` at `1/x`).
* **Bracket**: `acosPeriodOf` at `a = 1/|x|`, with `asecBracket false x` for `arccos (1/|x|)`
  and, for the "small" form (`|x| ≥ 2`), `asecComplement`: `π/2 − arccos (1/|x|)` clamped at
  `0`, an enclosure of `arcsin (1/|x|)` with **absolute** accuracy only.  That is enough: the
  small form exists to put the exact float `u/4` into the enclosure, and for a huge `x` the
  enclosure `u/4 ∓ [0, tiny]` has `u/4` as an end, which the orientation makes the lower one.
  (No relatively accurate `arcsin (1/x)` — i.e. `acsc` — is needed for this.)
* **`asecPi`, `asecPiRat`**: period-`2` instances.

Tests: `Tests/AsecRat.lean` (both rational functions), `Tests/AsecWithPeriod.lean`,
`Tests/AsecPi.lean`; huge arguments `±2^(2^30)` in all three modes.  NOT timed.

## Arccosecant `acsc` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`acscPrecRound x p mode`, `acsc x` (`AzBigExpFloat/Acsc.lean`), `acscPrecRound_eq_liftVal` against
`Spec.acsc` (`arcsin (1/a)`).  Special values after the Malachite table: `NaN` for `NaN` and
`|x| < 1` (including `0`); `0` at `±∞` (no negative zero in `AzBigExpFloat`); `±π/2` at `±1`.

* **Reduction**: `arccsc a = 2 arctan (1/(a + √(a² − 1)))` for `a > 1`
  (`arcsin_inv_eq_two_arctan`), argument in `(0, 1)` for every `a`.  The root is
  `(a + 1) √((a − 1)/(a + 1))` with `diffQuotSqrt a 1` of the arccosine file; then a sum
  without cancellation and one division (`acscArg`, relative accuracy).
* **Relative accuracy for large `x`** (result `≈ 1/x`): the arctangent level is `w + 8 + en`
  (`en` the exponent) — but only while `2 en < w + 16`.  Beyond that
  `1/a < arccsc a ≤ (1/a)(1 + 1/a²)` and `1/a² ≤ 2^(−w−14)`, so the enclosure is two directed
  divisions and a factor (`acscTinyEncl`).  Hence the working precision is at most about
  `3w/2` for every exponent, and `2^(2^30)` costs nothing.
* **Powers of two** (`x = 2^k`): the value `2^(−k) (1 + 2^(−2k)/6 + …)` is exponentially close
  to a float.  The lower end of `acscTinyEncl` is then **exactly** `2^(−k)`; by the exact-end
  rule the loop must see it as the lower end, so the loop always runs on `arccsc |x|` and
  `x < 0` negates mode and result (`orient_roundVal`, `acsc_abs_eq`).  This is also exactly
  the oddness `f(−x, m) = −f(x, −m)` of the table.
* Irrationality from `irrational_arcsin_rat` at `1/x`.
* Proof note: the real arithmetic of `acscArg_spec` was split into `acscArg_sum` and
  `acscArg_quot` (one declaration ran out of heartbeats).

For the variants: `arccsc (x) u/(2π)` is rational at `x ∈ {±1, ±2}` (`±u/4`, `±u/12`) and `0`
at `±∞`; rational variants are the `asin` functions at `q⁻¹`.

Tests: `Tests/Acsc.lean` (reference `arcsin (1/x)`; huge powers of two in three modes and both
signs; huge non-powers against the rounded reciprocal).  NOT timed.

## `acscRat`, `acscWithPeriod`, `acscRatWithPeriod`, `acscPi`, `acscPiRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The arccosecant family of six is complete.

* **Rationals** (`AcscRat.lean`): `asinRat`/`asinRatWithPeriod` at the exact reciprocal `q⁻¹`
  for `den ≤ num`, `NaN` otherwise.
* **`acscWithPeriod`** (float) after the Malachite table: `NaN` for `|x| < 1` before `u = 0`;
  `0` at `±∞` and for `u = 0` (no negative zero); `±u/4` at `±1` (`turnFraction`); `±u/12` at
  `±2` (`turnTwelfth`, the correctly rounded rational for every `u`).  Irrational elsewhere
  (`irrational_arcsin_rat_mul_div_two_pi` at `1/x`).
* **Bracket**: `atanPeriodScale` of `acscBracket` — nothing else.  Unlike `asecWithPeriod`
  there is no exact constant and no orientation: the only rational value a huge `x`
  approaches is `0`, and there the value is `u/(2πx)` with relative accuracy (the tiny
  enclosure of `acscBracket`), an irrational multiple of a float.  The loop runs on the signed
  value with `enclApprox neg`.
* **`acscPi`, `acscPiRat`**: period-`2` instances.

Tests: `Tests/AcscRat.lean`, `Tests/AcscWithPeriod.lean`, `Tests/AcscPi.lean`; huge arguments
`±2^(2^30)`, `±3·2^(2^30)` against the rounded `360/(2π)`, `1/π` mantissas.  NOT timed.

## Arccotangent `acot` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`acotPrecRound x p mode`, `acot x` (`AzBigExpFloat/Acot.lean`), `acotPrecRound_eq_liftVal` against
`Spec.acot`.  After the Malachite table this is the **odd** arccotangent `arctan (1/x)` with
range `(−π/2, π/2]`, not the continuous branch.  Special values: `NaN`; `0` at `±∞`; `π/2` at
`0` — `AzBigExpFloat` has one zero, so the table's `−0.0 ↦ −π/2` has no counterpart; `±π/4` at `±1`
from the general path.

* `|x| < 1`: `π/2 − arctan |x|` with `atanLoop` at level `w + 8` (absolute accuracy; a tiny `x`
  is free).
* `|x| ≥ 1`: `atanWiden` of the directed quotients `1/|x|` at level `w + 8 + e`, while
  `2e < w + 16`; beyond, `acotTinyEncl`: `(1/a)(1 − 1/a²) ≤ arctan (1/a) ≤ 1/a`.
* **Powers of two**: the value is exponentially close to the float `1/x` from **below**, so the
  exact end of the enclosure is the upper one; the loop therefore runs on `−arccot |x|`
  (`acotApprox = enclApprox true`), with negated mode and result for `x > 0` (the mirror image
  of `acsc`).
* Irrationality from `irrational_arctan_rat` at `1/x`.

(A first attempt to build this on `atan2 (1, x)` was dropped because of probe timeouts that
looked like a hang of `atan2PrecRound` for a tiny quotient.  That was a **false alarm**: the
same calls return at once when re-run — `atanQuotRel` has a tiny path and the loop is already
oriented — and `Tests/Atan2.lean` covers `2^(±2^30)`.  Nothing to fix in `atan2`.)

For the variants: `arccot (x) u/(2π)` is rational at `x = ±1` (`±u/8`), `0` (`u/4`), `±∞`
(`0`); rational variants are the `atan` functions at `q⁻¹` (and `π/2`, `u/4` at `q = 0`).

Tests: `Tests/Acot.lean` (reference `arctan (1/x)`; huge powers of two in three modes and both
signs; huge non-powers against the rounded reciprocal; tiny arguments).  NOT timed.

## Arccotangent variants (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

The five variants of the odd arccotangent, after the Malachite table for `acot_with_period`
(`NaN`; `±∞ ↦ ±0.0`; `u = 0 ↦ ±0.0`; `±0.0 ↦ ±u/4`; `±1 ↦ ±u/8`; odd).  With one zero:
`0 ↦ +u/4` (also `0` for `u = 0`), `±∞ ↦ 0`.

* `acotWithPeriodPrecRound` (`AzBigExpFloat/AcotWithPeriod.lean`): a finite `x ≠ 0` is
  `atan2WithPeriodPrecRound (±1) |x| u`, since `arctan (1/x) = arg (|x| ± i)`.  That function
  already has everything needed: `u = 0`, the exact eighth turn at `|x| = 1`, the exact quarter
  turn for a tiny `x` (value within `|x| u` of `±u/4`), relative accuracy for a huge `x`.  No
  new bracket; `acotWithPeriodPrecRound_eq` against `Spec.acotWithPeriod`.
* `acotRatPrecRound`, `acotRatWithPeriodPrecRound` (`AzBigExpFloat/AcotRat.lean`): the `atan`
  rational functions at `q⁻¹`; `π/2`, `u/4` at `q = 0`.
* `acotPi`, `acotPiRat` (`AzBigExpFloat/AcotPi.lean`): period `2`.

Tests: `Tests/AcotWithPeriod.lean`, `Tests/AcotRat.lean`, `Tests/AcotPi.lean` (tiny and huge
arguments down to `2^(−2^30)` and up to `3·2^(2^30)`).  The acot family of six is complete; the
plain `acot` could equally be `atan2 (±1, |x|)`, but keeps its own bracket.  NOT timed.

## Hyperbolic sine `sinh` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

Start of the hyperbolic arc (user request; no special-case table given: `NaN ↦ NaN`,
`±∞ ↦ ±∞`, `0 ↦ 0`, odd).  `sinhPrecRound x p mode`, `sinh x` (`AzBigExpFloat/Sinh.lean`),
`sinhPrecRound_eq_liftVal` against `Spec.sinh`.

* **Formula**: with `u = exp |x| − 1`, `sinh |x| = (u + u/(1 + u))/2` — positive terms,
  increasing in `u`, no cancellation for any size of `x`.  `sinhOfExpM1` evaluates it with
  outward rounding (one division) on `expM1Bracket`, which already has relative accuracy for a
  small argument.  This step is reusable: `cosh x − 1 = u²/(2(1 + u))`,
  `tanh |x| = v/(2 + v)` with `v = exp (2|x|) − 1`.
* **Tiny arguments**: `|x| < sinh |x| ≤ |x| + |x|³` on `(0, 1]` (`sinh_tiny_bounds`, from
  `Real.exp_bound`), the hypotheses of `tanTiny?_eq_of`, so `tanTiny?` is reused as is.
* **Irrationality**: `irrational_sinh_rat` (`Theory/Transcendental/Sinh.lean`): a rational `sinh q`
  would make `e^q` quadratic over `ℚ`, against `transcendental_exp_rat`.
  `isAlgebraic_of_quadratic` serves `cosh` (`y² − 2ry + 1`) the same way.
* **Huge arguments** cost what `exp` costs; nothing overflows (AzInt exponent).

Tests: `Tests/Sinh.lean` (reference: 6000-bit fixed-point exponential in
`scratchpad/sinh_ref.py`, which also has `cosh_fp`, `tanh_fp`).  NOT timed.

## `sinhRat` (DONE 2026-11-15, fuel-free, TIMED 2026-11-17)

`sinhRatPrecRound q p mode`, `sinhRat q p` (`AzBigExpFloat/SinhRat.lean`), `sinhRatPrecRound_eq`
against `Spec.sinh`.  The same step `sinhOfExpM1` on `expM1RatBracket |q|` (relative accuracy
for a small `q`), `tanTinyRat?` for tiny arguments (via `tanTinyRat?_eq_of`), certificate from
`irrational_sinh_rat`.  For this the width proof of the float bracket was factored into
`sinhOfExpM1_width` / `sinhWidth` / `tendsto_sinhWidth`, generic in the enclosure of
`e^a − 1`.  Tests: `Tests/SinhRat.lean` (reference `scratchpad/sinhrat_ref.py`).  NOT timed.

## Hyperbolic cosine `cosh`, `coshRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`coshPrecRound`/`cosh` (`AzBigExpFloat/Cosh.lean`), `coshRatPrecRound`/`coshRat`
(`AzBigExpFloat/CoshRat.lean`); `coshPrecRound_eq_liftVal`, `coshRatPrecRound_eq` against `Spec.cosh`
(`±∞ ↦ +∞`, `cosh 0 = 1` exactly, even; obvious conventions, no table).

* **Formula**: `cosh x = (E + 1/E)/2`, `E = exp |x| ≥ 1`, increasing in `E`; `coshOfExp` on
  `expBracket |x|` / `expRatBracket |q|` with outward rounding (the lower end raised to `1`
  first).  One generic width lemma `coshOfExp_width` (`coshWidth`, `tendsto_coshWidth`) serves
  both.
* **Tiny arguments**: the value is exponentially close to the float `1`, from above.
  `1 < cosh x ≤ exp (x²/2)` (Mathlib `cosh_le_exp_half_sq`), so `cosh x = exp v` with
  `0 < v < 2^(2e−1)` and the existing `expNearOne? true (2e − 1)` with `expNearOne?_eq` applies
  verbatim (`v = ln cosh x`): no new test, no new rounding proof.
* **Irrationality**: `irrational_cosh_rat` next to `irrational_sinh_rat`
  (`y² − 2ry + 1`).

Tests: `Tests/Cosh.lean`, `Tests/CoshRat.lean` (incl. the near-midpoint `cosh 2^(−26)`;
generator `scratchpad/gen_cosh.py`, reference `cosh_ref.py`).  NOT timed.  Next presumably
`tanh` (`v/(2 + v)`, `v = exp (2|x|) − 1`; value next to `±1` for a large `x` — exact end `1`
is then the **upper** end, so run the loop on `−tanh |x|`; `tanh q` irrational via
`y²(1 − r) = 1 + r`).

## Hyperbolic tangent `tanh`, `tanhRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`tanhPrecRound`/`tanh` (`AzBigExpFloat/Tanh.lean`), `tanhRatPrecRound`/`tanhRat`
(`AzBigExpFloat/TanhRat.lean`); `tanhPrecRound_eq_liftVal`, `tanhRatPrecRound_eq` against `Spec.tanh`
(`±∞ ↦ ±1` exactly, `0 ↦ 0`, odd; obvious conventions, no table).

* **Formula**: `tanh |x| = v/(2 + v)`, `v = exp (2|x|) − 1`, increasing in `v`;
  `tanhOfExpM1` on `expM1Bracket (2|x|) (e + 1)` / `expM1RatBracket (2|q|)`, one division per
  end; `tanhOfExpM1_width` (`tanhWidth E w = E + 12·2^(−w)`) serves both.
* **Tiny arguments**: `|x| − |x|³ ≤ tanh |x| < |x|` (`sub_cube_le_tanh`, `tanh_lt_self`), the
  hypotheses of `sinTiny?_eq_of` / `sinTinyRat?_eq_of`: the sine tests are reused as they are.
* **Large arguments** (`tanhNearOne?`): the value is within `4 e^(−2|x|)` of the float `±1`,
  inside.  Not planned at first as a loop on `−tanh |x|`: instead `tanh a = exp v`,
  `v = ln tanh a < 0`, `|v| ≤ 1/tanh a − 1 = 2/(e^(2a) − 1) < 2^(2 − M)` for a natural
  `1 ≤ M ≤ 2a` (`log_tanh_bound`), so `expNearOne? false` at the exponent `2 − M` rounds it
  without computing anything (same trick as `cosh`).  `M = min (2^e) 2^62` for a float of
  exponent `e`, `min ⌊2 num/den⌋ 2^62` for a rational.  It answers from `2^e ≥ p + 74`; below,
  the loop needs at most a few `p` bits.  So `tanh (2^(2^30))` is free.
* **Irrationality**: `irrational_tanh_rat`: `e^(2q) = (1 + tanh q)/(1 − tanh q)` and
  `irrational_exp_rat`.

Tests: `Tests/Tanh.lean`, `Tests/TanhRat.lean` (transition `18 … 40`; generator
`scratchpad/gen_tanh.py`, reference `tanh_ref.py`).  NOT timed.  `sinh`, `cosh`, `tanh` and
their rational versions are done.

## Hyperbolic secant `sech` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`sechPrecRound`/`sech` (`AzBigExpFloat/Sech.lean`), `sechPrecRound_eq_liftVal` against `Spec.sech`
(`(cosh a)⁻¹`).  Malachite table: `NaN`; `±∞ ↦ 0.0`; `±0.0 ↦ 1.0` — as implemented.

* **Bracket**: `sechOfCosh`, the outward reciprocal of `coshBracket` (lower end raised to `1`);
  `sechOfCosh_spec` is generic in the enclosure of `C ≥ 1`, so a rational version only needs
  `coshRatBracket`.  Relative accuracy is inherited, so a large `x` (`≈ 2 e^(−|x|)`) is fine.
* **Tiny arguments**: `sech x = exp (−ln cosh x)`, `|ln cosh x| ≤ x²/2`: `expNearOne? false` at
  `coshTinyExp e` (`sechNearOne?_eq`), the mirror image of `cosh`.
* **Irrationality**: `(irrational_cosh_rat …).inv`.

Tests: `Tests/Sech.lean` (generator `scratchpad/gen_sech.py`, which now has reusable
`load`/`split`/`hdr`/`pre`; reference `sech_ref.py`).  NOT timed.

`sechRat` (DONE 2026-11-16, same day, on request): `sechRatPrecRound`/`sechRat`
(`AzBigExpFloat/SechRat.lean`) = `sechOfCosh` on `coshRatBracket`, tiny path at `coshRatTinyExp q`
(`sechRatTiny_eq`), `sechRatPrecRound_eq` in `Equiv/Sech.lean`.  Tests: `Tests/SechRat.lean`
(generator `scratchpad/gen_sechrat.py`).  NOT timed.

## Hyperbolic cosecant `csch`, `cschRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`cschPrecRound`/`csch` (`AzBigExpFloat/Csch.lean`), `cschRatPrecRound`/`cschRat`
(`AzBigExpFloat/CschRat.lean`); `cschPrecRound_eq_liftVal`, `cschRatPrecRound_eq` against
`Spec.csch`.  Malachite table: `NaN`; `∞ ↦ 0.0`, `−∞ ↦ −0.0`; `0.0 ↦ ∞`, `−0.0 ↦ −∞`.  With
one zero: `±∞ ↦ 0`, `0 ↦ +∞` (as `csc 0`).

* **Bracket**: `cschOfSinh s lb W`, the outward reciprocal of the `sinh` bracket; the lower end
  is raised to a float lower bound `lb > 0` of `sinh a` (`a` itself for a float, `⌊|q|⌋` for a
  rational, since `sinh a > a`), which gives positivity without a lemma about the `expm1`
  bracket.  Width `δ/c² + 4·2^(−w)/c` (`cschWidth`).
* **Tiny arguments**: `1/a − a ≤ csch a < 1/a` (`csch_bounds_of_small`, from
  `sinh a ≤ a + a³`).  For a power of two the float `1/a` is the **upper** end, so
  `cschTinyCore?` tests `−csch a ∈ (−1/a, −1/a + a]` (the mirror image of `cscTinyCore?`,
  where `csc a > 1/a`).  Condition `2|e| ≥ p + 72`.
* **Irrationality**: `(irrational_sinh_rat …).inv`.

Tests: `Tests/Csch.lean`, `Tests/CschRat.lean` (generator `scratchpad/gen_csch.py`, reference
`csch_ref.py`).  NOT timed.  Remaining hyperbolic: `coth` (`= (2 + v)/v`, `v = e^(2|x|) − 1`;
near `±1` outside for a large `x`, `≈ 1/x + x/3` for a tiny one).

## Hyperbolic cotangent `coth`, `cothRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`cothPrecRound`/`coth` (`AzBigExpFloat/Coth.lean`), `cothRatPrecRound`/`cothRat`
(`AzBigExpFloat/CothRat.lean`); `cothPrecRound_eq_liftVal`, `cothRatPrecRound_eq` against
`Spec.coth`.  Malachite table: `NaN`; `±∞ ↦ ±1.0`; `0.0 ↦ ∞`, `−0.0 ↦ −∞`.  With one zero:
`0 ↦ +∞`.

* **Formula**: `coth |x| = 1 + 2/v`, `v = exp (2|x|) − 1`, decreasing in `v`, no cancellation;
  `cothOfExpM1 v lb W` with a float lower bound `lb > 0` of `v` (`2a` for a float since
  `e^t − 1 ≥ t`, `⌊2|q|⌋` for a rational).  Width `2δ/c² + (4 + 20/c) 2^(−w)` (`cothWidth`).
* **Tiny arguments**: `1/a < coth a ≤ 1/a + a` (`coth_bounds_of_small`; the upper bound from
  `e^t ≥ 1 + t + t²/2`), exactly the cosecant's enclosure, so `cscTiny?` / `cscTinyRat?` are
  reused; `cscTinyCore?_eq` was generalised to `cscTinyCore?_eq_of` (any irrational `v` with
  those bounds) in `Equiv/CscBracket.lean`.
* **Large arguments** (`cothNearOne?`): `coth a = exp (−ln tanh a)`, same bound
  `log_tanh_bound` as `tanh`, `expNearOne? true`.
* **Irrationality**: `(irrational_tanh_rat …).inv`.

Tests: `Tests/Coth.lean`, `Tests/CothRat.lean` (generator `scratchpad/gen_coth.py`, reference
`coth_ref.py`).  NOT timed.

**All six hyperbolic functions with their rational versions are done** (`sinh`, `cosh`,
`tanh`, `sech`, `csch`, `coth`); none is timed.  Not done: inverse hyperbolic functions
(`asinh`, `acosh`, `atanh`, …), joint `sinhCosh`.

## Joint `sinhCosh`, `sinhCoshRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`sinhCoshPrecRound`/`sinhCosh` (`AzBigExpFloat/SinhCosh.lean`), `sinhCoshRatPrecRound`/`sinhCoshRat`
(`AzBigExpFloat/SinhCoshRat.lean`), on the pattern of `sinCos`: proven **equal** to the pair of the
separate functions (`sinhCoshPrecRound_eq`, `sinhCoshRatPrecRound_eq`, for every `p`), hence
correctly rounded.

* One enclosure `u` of `exp |x| − 1` (`expM1Bracket`, resp. `expM1RatBracket`) serves both:
  `sinhOfExpM1 u` (so the `sinh` component is `sinhApprox` by `rfl`), and `coshOfExp` on
  `E = 1 + u` rounded outwards (`expOfExpM1`).  Joint loop `zivLoopCertified₂`, certificate
  `exists_isSome₂_of_irrational_threshold`.
* When the tiny-argument test of `sinh` (`tanTiny?`) or of `cosh` (`expNearOne?`) answers, and
  at `0`, `NaN`, `±∞`, `p = 0`, the separate functions are called.
* **Expected gain** (not measured): the separate calls evaluate two exponentials
  (`expM1Bracket` and `expBracket`) plus four divisions; the joint one evaluates one
  exponential plus four divisions and two additions — about half the cost wherever the
  exponential dominates.  A further saving (sharing `1/(1 + u)` between the two) was not
  pursued.

Tests: `Tests/SinhCosh.lean`, `Tests/SinhCoshRat.lean` (against the separate functions).
NOT timed — timing it against `sinh` + `cosh` is the natural first benchmark of this arc.

## Inverse hyperbolic sine `asinh`, `asinhRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

Start of the inverse hyperbolic functions.  `asinhPrecRound`/`asinh` (`AzBigExpFloat/Asinh.lean`),
`asinhRatPrecRound`/`asinhRat` (`AzBigExpFloat/AsinhRat.lean`); `asinhPrecRound_eq_liftVal`,
`asinhRatPrecRound_eq` against `Spec.asinh` (`Real.arsinh`).  Malachite table: `NaN`;
`±∞ ↦ ±∞`; `±0.0 ↦ ±0.0` — as implemented (one zero).

* **Formula**: `asinh a = ln (a + √(a² + 1))`, `a = |x|`: no cancellation inside the logarithm
  argument `V ≥ 1`.  `asinhArg` rounds the four operations down at `w + 8` bits
  (`V (1 − 8·2^(−W)) ≤ y ≤ V`, `asinhArg_bounds`), and the existing `lnFloorBracket y w` does
  the rest (`ln y`, upper end widened for `V/y`): no new logarithm code and no new width
  analysis (`lnRatEps`).
* **Small arguments**: the logarithm is accurate absolutely and `asinh a ≈ a`, so the loop
  starts at `p + 64 + leadingZeroBits e`, like `lnP1`.  **Tiny** ones: `a − a³ ≤ asinh a < a`
  (`sub_cube_le_arsinh`, `arsinh_lt_self`, from `sinh_tiny_bounds`), so `sinTiny?` /
  `sinTinyRat?`.  (A `log1p`-style reduction `ln (1 + a + a²/(1 + √(1 + a²)))` would avoid the
  extra bits in the middle range; not done.)
* **Irrationality**: `irrational_arsinh_rat`: `sinh (asinh q) = q`.
* Huge arguments cost one logarithm (`asinh 2^(2^30)` tested against `ln (2x)`).

Tests: `Tests/Asinh.lean`, `Tests/AsinhRat.lean` (generator `scratchpad/gen_asinh.py`;
reference `asinh_ref.py` with `ln_fp`, `sqrt_fp` for the other inverse functions).  NOT timed.
Next presumably `acosh` (`ln (x + √(x² − 1))`, `x ≥ 1`; near `1` the value is `≈ √(2(x − 1))`,
needs `x − 1` exactly and a `log1p` form) and `atanh` (`(1/2) ln ((1 + x)/(1 − x))`, `|x| < 1`).

## Inverse hyperbolic cosine `acosh`, `acoshRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`acoshPrecRound`/`acosh` (`AzBigExpFloat/Acosh.lean`), `acoshRatPrecRound`/`acoshRat`
(`AzBigExpFloat/AcoshRat.lean`); `acoshPrecRound_eq_liftVal`, `acoshRatPrecRound_eq` against
`Spec.acosh` (`Real.arcosh`).  Malachite table: `NaN`; `∞ ↦ ∞`; `−∞ ↦ NaN`; `±0.0 ↦ NaN`;
`1 ↦ 0.0`; `x < 1 ↦ NaN` — as implemented.

* **Formula**: `acosh x = ln (x + √((x − 1)(x + 1)))`.  The product form keeps relative
  accuracy next to `1`: for a float the rounded-down `x − 1`, `x + 1`; for a rational the
  roundings of the exact rationals `q − 1`, `q + 1` (so `1 + 2^(−5000)` is fine).  `acoshArg`
  (three operations rounded down, relative `8·2^(−W)`), then `lnFloorBracket` as for `asinh`;
  the proofs are the `asinh` ones with one more factor.
* **Next to 1**: value `≈ √(2 (x − 1))`, logarithm accurate absolutely ⇒ the loop starts with
  `acoshExtra` = half the leading zero bits of `x − 1` more.  No tiny path is needed: the
  closeness to a float is bounded by the precision of `x` (`acosh (1 + 2^(−2k−1))` is within a
  relative `2^(−2k−1)/12` of `2^(−k)`; tested at `k = 25` and, for a rational, `k = 2500`).
* **Irrationality**: `irrational_arcosh_rat` (`q > 1`): `cosh (acosh q) = q`.

Tests: `Tests/Acosh.lean`, `Tests/AcoshRat.lean` (generator `scratchpad/gen_acosh.py`,
reference `acosh_ref.py`).  NOT timed.  Next presumably `atanh`
(`(1/2) ln ((1 + x)/(1 − x))`, `|x| < 1`, `±∞` at `±1`; tiny `x`: `x < atanh x ≤ x + x³`, the
`tanTiny?` bounds; near `±1` large values, no closeness issue).

## Inverse hyperbolic tangent `atanh`, `atanhRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`atanhPrecRound`/`atanh` (`AzBigExpFloat/Atanh.lean`), `atanhRatPrecRound`/`atanhRat`
(`AzBigExpFloat/AtanhRat.lean`); `atanhPrecRound_eq_liftVal`, `atanhRatPrecRound_eq` against
`Spec.atanh` (`Real.artanh`).  Malachite table: `NaN`; `±∞ ↦ NaN`; `±0.0 ↦ ±0.0`;
`±1 ↦ ±∞`; `|x| > 1 ↦ NaN` — as implemented (one zero).

* **Formula**: `atanh a = (1/2) ln ((1 + a)/(1 − a))`, `a = |x|`.  `atanhArg` = the quotient
  rounded down of `⌊1 + a⌋` and `⌈1 − a⌉` (relative `6·2^(−W)`); for a rational the exact
  `1 ± |q|` are rounded, so `1 − 2^(−5000)` is fine.  Half of `lnFloorBracket`.
* **Small arguments**: start `p + 64 + leadingZeroBits e` (as `asinh`).  **Tiny**:
  `a < atanh a ≤ a + a³` holds on `(0, 1/4]` only (`artanh_tiny_bounds`, from Mathlib's
  `abs_log_sub_add_sum_range_le` with three terms), while `tanTiny?_eq_of` wants it on
  `(0, 1]`: it is applied to `atanhTinyFn` (`atanh` on `[−1/4, 1/4]`, `x + x³` outside), which
  coincides with `atanh` whenever the test answers (`2^e ≤ 1/4`).
* **Irrationality**: `irrational_artanh_rat`: `tanh (atanh q) = q`.
* Mathlib has no oddness lemma for `artanh` (`Real.artanh_neg` is about the sign):
  `artanh_neg'`.

Tests: `Tests/Atanh.lean`, `Tests/AtanhRat.lean` (generator `scratchpad/gen_atanh.py`,
reference `atanh_ref.py`).  NOT timed.  `asinh`, `acosh`, `atanh` done; remaining inverse
hyperbolic: `asech`, `acsch`, `acoth` (reciprocal arguments: `acosh (1/x)`, `asinh (1/x)`,
`atanh (1/x)`; with rationals the reciprocal is exact).

## Inverse hyperbolic secant `asech`, `asechRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`asechPrecRound`/`asech` (`AzBigExpFloat/Asech.lean`), `asechRatPrecRound`/`asechRat`
(`AzBigExpFloat/AsechRat.lean`); `asechPrecRound_eq_liftVal`, `asechRatPrecRound_eq` against
`Spec.asech` (`= Spec.acosh (1/a)` for a finite `a ≠ 0`).  Malachite table: `NaN`;
`±∞ ↦ NaN`; `±0.0 ↦ ∞`; `1 ↦ 0.0`; `x < 0` or `x > 1 ↦ NaN` — as implemented.

* **Float**: `asech x = ln ((1 + √((1 − x)(1 + x)))/x)` (`arcosh_inv_eq_log`), built directly
  (the reciprocal of a float is not a float): `asechArg`, six operations rounded down, relative
  `10·2^(−W)`; then `lnFloorBracket`.  Start with `acoshExtra` of `⌊1 − x⌋`.  Tiny `x`:
  `≈ ln (2/x)`, an ordinary logarithm (tested at `2^(−2^30)`).
* **Rational**: `acoshRatPrecRound q⁻¹` (exact reciprocal), `+∞` at `0`.
* Irrationality from `irrational_arcosh_rat` at `1/x`.

Tests: `Tests/Asech.lean`, `Tests/AsechRat.lean` (generator `scratchpad/gen_asech.py`,
reference `asech_ref.py`).  NOT timed.  Remaining: `acsch` (`asinh (1/x)`; odd; `0 ↦ +∞`
presumably; tiny `x`: `ln (2/|x|)`; huge `x`: `≈ 1/x`, needs a tiny path like `acot`) and
`acoth` (`atanh (1/x)`, `|x| > 1`; huge `x`: `≈ 1/x` likewise).

## Inverse hyperbolic cosecant `acsch`, `acschRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`acschPrecRound`/`acsch` (`AzBigExpFloat/Acsch.lean`), `acschRatPrecRound`/`acschRat`
(`AzBigExpFloat/AcschRat.lean`); `acschPrecRound_eq_liftVal`, `acschRatPrecRound_eq` against
`Spec.acsch` (`arsinh (1/a)`).  Malachite table: `NaN`; `∞ ↦ 0.0`, `−∞ ↦ −0.0`; `0.0 ↦ ∞`,
`−0.0 ↦ −∞`.  With one zero: `±∞ ↦ 0`, `0 ↦ +∞` (as `csch 0`, `csc 0`).

* **Float**: `acsch a = ln ((1 + √(1 + a²))/a)` (`arsinh_inv_eq_log`), `acschArg` (five
  operations rounded down, relative `8·2^(−W)`), `lnFloorBracket`.
* **Huge arguments**: value `≈ 1/a`, and for a power of two exponentially close to the float
  `1/a` from below.  `y − y³ ≤ asinh y ≤ y` are the bounds `acot` uses, so `acotTinyEncl` is
  reused (its spec generalised to `acotTinyEncl_spec_of`), inside the loop from `2e ≥ w + 16`,
  and the loop runs on `−acsch |x|` exactly like `acot`.  Start `p + 64 + min e (p + 96)`
  (`acschExtra`): the cap keeps the working precision independent of a huge exponent.
* **Rational**: `asinhRatPrecRound q⁻¹` (its `sinTinyRat?` path covers a huge `q`), `+∞` at 0.

Tests: `Tests/Acsch.lean`, `Tests/AcschRat.lean` (generator `scratchpad/gen_acsch.py`,
reference `acsch_ref.py`).  NOT timed.  Remaining: `acoth` (`atanh (1/x)`, `|x| > 1`;
`(1/2) ln ((x + 1)/(x − 1))`; huge `x`: `≈ 1/x` from **above** (`y < atanh y ≤ y + y³`), so
the exact end `1/x` is the lower one: no negation, a mirrored tiny enclosure
`[1/a, (1/a)(1 + 2^(−w−14))]` — `acscTinyEncl` of the acsc family has exactly this shape).

## Inverse hyperbolic cotangent `acoth`, `acothRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`acothPrecRound`/`acoth` (`AzBigExpFloat/Acoth.lean`), `acothRatPrecRound`/`acothRat`
(`AzBigExpFloat/AcothRat.lean`); `acothPrecRound_eq_liftVal`, `acothRatPrecRound_eq` against
`Spec.acoth` (`= Spec.atanh (1/a)` for a finite `a ≠ 0`).  Malachite table: `NaN`;
`∞ ↦ 0.0`, `−∞ ↦ −0.0`; `±1 ↦ ±∞`; `|x| < 1 ↦ NaN` incl. `±0.0`.  With one zero:
`±∞ ↦ 0`.

* **Float**: `acoth a = (1/2) ln ((a + 1)/(a − 1))` (`artanh_inv_eq_half_log`):
  `atanhArg ⌊a + 1⌋ ⌈a − 1⌉`, `atanhOfArg` — the `atanh` pieces, with the generic
  `quotFloor_bounds`.
* **Huge arguments**: value `≈ 1/a` from **above** (`y ≤ atanh y ≤ y + y³`, the arcsine's
  bounds), so `acscTinyEncl` (exact lower end `1/a`) is reused — its spec generalised to
  `acscTinyEncl_spec_of` — and the loop runs on `acoth |x|` with `orient_roundVal (!s)`, the
  mirror image of `acsch`.  Start extra `acschExtra`.
* **Rational**: `atanhRatPrecRound q⁻¹`, `NaN` at `0`.

Tests: `Tests/Acoth.lean`, `Tests/AcothRat.lean` (generator `scratchpad/gen_acoth.py`,
reference `acoth_ref.py`).  NOT timed.

**The hyperbolic arc is complete**: `sinh`, `cosh`, `tanh`, `sech`, `csch`, `coth`, joint
`sinhCosh`, and the inverses `asinh`, `acosh`, `atanh`, `asech`, `acsch`, `acoth`, each with
its rational version (26 functions), all proven, timed 2026-11-17 (see "Timings of the elementary families").  Possible follow-ups: timings
(first `sinhCosh` vs `sinh` + `cosh`); a `log1p`-style reduction for the small-argument range
of `asinh`/`atanh` (now `leadingZeroBits` extra bits); sharing `1/(1 + u)` in `sinhCosh`.

## Performance fixes suggested by stress-testing (2026-11-16)

Suggestions relayed by the user from the Malachite agent's stress tests.

### 1. `logBaseExact?` / `logBaseP1Exact?`: no materialisation (DONE, TIMED 2026-11-17)

The exactness test of `log_b x` (natural base, not a power of two) and of `log_b (1 + x)`
converted the float to a rational first (`toAzRat?`): `e` bits for an exponent `e`, so
`2^(±2^40)` was out of reach although the answer is "irrational" at a glance.  (The earlier
2-adic guard in `AzNat.checkedLogBase` only avoided computing a *power* of that size.)

* `logBaseExactSkip x c`, `logBaseP1ExactSkip x c` (`AzBigExpFloat/LogBaseExact.lean`) decide from
  the exponent and the significand alone: a non-integer is never a power; an integer
  `x = core · 2^(e − q)`, `e > q`, has `v₂ = v₂(core) + e − q` and bit length `e`, so
  `AzNat`'s valuation test (for `x`) and the lifting-the-exponent test (for `1 + x`, whose bit
  length is also `e` since `x` is even) are evaluated symbolically, with the same pure lemmas
  `not_eq_pow_of_valuation`, `not_eq_pow_of_twoAdic_gt`.  When they do not exclude a power the
  exponent is at most about `q log₂ c / log₂ (odd part of c)`, resp. `q + 2 size c + size e`,
  and the old conversion (`logBaseExactCore?`, `logBaseP1ExactCore?`) is cheap.
* The four interface theorems (`logBaseExact?_some`, `irrational_of_logBaseExact?_none` and
  the `P1` pair) keep their statements; consumers are untouched.
* Tests: `2^(±2^50)`, `3·2^(±2^50)` in `Tests/LogBase.lean`, `Tests/LogBaseP1.lean`, and exact
  powers with `e > q` (`10^22`, `81·2^4 = 6^4`, `1 + 8 = 3^2`, `1 + 80 = 3^4`).
* **Same pattern, not fixed**: `onePlusDyadic` (float-base and rational-base `1 + x` variants)
  builds `o · 2^i + 1` for a huge `i`.

### 2. Float-base and rational-base logarithms: `rootInt` with a huge index (DONE, measured)

Report: slow growth of memory with the exponent (≈ 240 s to 3 GB), conjectured to be a working
precision growing with the exponent.  **Not the precision**: `lnBracket` already works as
`ln m + e ln 2` and takes ≈ 5 ms whatever the exponent.  The cost was in the exactness test
`logBaseFloatExact?`: with `x = o · 2^i`, `b = s · 2^j`, `j ≠ 0`, it asks whether `o` is a
perfect `a`-th power for `a ≈ |i|`, and `AzNat.rootInt o a` started Newton's iteration from
`2^⌈size/a⌉ = 2` by computing `2^(a − 1)` — an `a`-bit number for a 2-bit `o`.

* Fix in `AzNat.rootInt`: for `k ≥ size m` the root is `1` (`0` for `m = 0`), returned at
  once (`toNat_rootInt` re-proved through `eq_of_pow_le_of_lt_pow`).  Every caller benefits
  (`isPow`, `logBaseFloatExact?` and the rational-base tests built on it, `cbrt`, `powRat`).
* Interpreter timings of `logBaseFloatExact?` alone, before: 0.13 s (`i = 2^16`), 3.4 s
  (`2^20`), 8.1 s (`2^21`); after: 0 ms up to `2^60`.  Full `logBaseFloatPrecRound`,
  `logBaseRatBasePrecRound` at `x = 3·2^(±2^60)`, also with a base `5·2^(2^57)`: ≈ 10 ms.
* Tests: `AzNat/Tests/RootInt.lean` (index `2^60`), `Tests/LogBaseFloat.lean`,
  `Tests/LogBaseRatBase.lean` (`2^(±2^60)`, exact cases with huge exponents).
* The `onePlusDyadic` leftover is item 3.

### 3. Float-base and rational-base `log_b (1 + x)`: `onePlusDyadic` (DONE, measured)

`onePlusDyadic` built `o · 2^i + 1` (huge `x`) or `2^t ± o` (tiny `x`, `t = −i`) in full, an
`|i|`-bit number, only for the exactness test to reject it.  `onePlusSkip s i o j sb`
(`AzBigExpFloat/LogBaseExact.lean`) is a cheap sufficient test for "`logBaseFloatExact?` answers
`none`", run first by the new `logBaseFloatP1Exact?` / `logBaseRatBaseP1Exact?`:

* `i ≥ 1`: `1 + x` is an odd integer `> 1`; base exponent `j ≠ 0` ⇒ none; `j = 0` ⇒ the
  lifting-the-exponent bound `2 size sb + size (size o + i) < i + 3` on the primitive root.
* `i ≤ −64`, `size o < t`: `1 + x = u / 2^t`, `u = 2^t ± o` odd `≥ 2`.  `j = 0` or `i / j < 0`
  ⇒ none; otherwise `u` would be `c^a` (`c` the exact `e`-th root of `sb`, `a / e = i / j`), and
  `c^a mod 2^64` (`upow64`, binary powering in `UInt64`) is compared with `u ≡ ±o`.  Only a
  residue match falls back to the full construction, so genuine exact values are kept.
* Proof (`Equiv/LogBaseExact.lean`): `onePlusSkip_spec` (skip ⇒ the old test is `none`),
  hence `logBaseFloatP1Exact?_eq`, `logBaseRatBaseP1Exact?_eq` (**equal** to the old tests on
  `onePlusDyadic`), and the four interface theorems restated on the new functions; helpers
  `toNat_upow64`, `onePlusDyadic_int`, `onePlusDyadic_frac`, `logBaseFloatExact?_int_none`.
* Interpreter timings at `x = ±3·2^(±2^k)`, `k = 10 … 60`, bases `10`, `3`, `3/4`, `10/3`,
  `5·2^(±2^(k−3))`: 5–23 ms per call, independent of `k`.
* Tests: `Tests/LogBaseFloatP1.lean`, `Tests/LogBaseRatBaseP1.lean` (`2^(±2^60)`, exact values
  `1 + x = b, b², b³` for `b = 1 ± 2^(−64)` passing through the residue comparison, `upow64`,
  `onePlusSkip`).
* The case first left open — an odd base about as large as `√x` or larger — is item 4.

### 4. Odd integer bases of many bits (DONE, measured)

Three separate things were wrong when the base `b = sb` is an odd integer of `S` bits.

* **The skip of item 3 was too weak.**  Its bound used `2 size sb`; the sharp lifting-the-exponent
  statement needs only valuations: `v₂(c^r − 1) + 2 ≤ v₂(c − 1) + v₂(c + 1) + size r`
  (`padicValNat_two_pow_sub_one_le_add`), and `c² − 1 ∣ sb² − 1` for `sb = c^s`
  (`not_eq_pow_of_twoAdic_gt_of_pow`, `AzNat/Equiv/TwoAdicPow.lean`).  `onePlusSkip` now tests
  `v₂(sb − 1) + v₂(sb + 1) + size (size (1 + x)) < i + 2`, independent of the size of `sb`.
  What remains is `sb ≡ ±1` modulo about `2^i`: then `sb` has at least about `i` bits and
  `1 + x` is no longer than the inputs.
* **The search for the primitive root** (`maxRootBaseBounded s s.size`) ran a root test for
  every exponent up to `S`: 0.44 s at `S = 500`, 6 s at `S = 1500` (interpreter), also in the
  plain float-base and rational-base logarithms of two odd integers.  Replaced, in
  `logBaseFloatExact?` (`j = 0`), by `mulDepExps`: the Euclidean algorithm on the exponents of
  a multiplicative relation — if `y ≤ x` are dependent then `y ∣ x` and `x / y`, `y` are
  dependent; a whole power `y^e ≤ x` is divided out at once — with `mulDepExps_some`
  (`x = g^p`, `y = g^q`) and `mulDepExps_isSome` (every relation `x^b = y^a` is found;
  `dep_step`).  No root at all: 1 ms at `S = 500`, 1–320 ms at `S = 8000`.
* **`AzNat.rootInt` with a large index and a large root**: from the guess `2^⌈b/k⌉` Newton's
  iteration contracts by `1 − 1/k` per step until the relative error is below about `1/k` —
  about `k ln 2` steps when `k ∤ b`.  `rootInt.start` refines the guess by `size k` bisection
  steps first (`k ≥ 8`, `k ∤ b`; `refine_bound`, `start_bound`; `toNat_rootInt` unchanged).
  20030-bit `m`: `k = 100` 1.6 s → 0.38 s, `k = 400` 6.4 s → 0.30 s, `k = 1000` 16.5 s →
  0.35 s; `k ≤ 8` unchanged.
* Tests: `AzNat/Tests/RootInt.lean`, `Tests/LogBaseFloat.lean` (`mulDepExps`, powers of
  `3`, `15`, a 17-digit base with 2000-bit floats).

### 5. Natural-base powers `u^x` with a huge exponent (DONE, measured)

Suggestion: decide exactness from the dyadic structure of `x`, and round `r^n` directly instead
of forming it.  The second half was already so (`natPowOrZiv`, `natPowM1Cheap`).  Measured
instead: `10^(3·2^1000)` took 360 ms where `exp (3·2^1000)` takes 24 ms, the same with or
without the exact branch.  Cause: the starting precision of Ziv's loop contained the exponent
`e` of `x` (`powBaseW₀ = 88 + max(e, 0) + |eb|`, likewise `powW₀`, the `− 1` and the rational
variants), on top of the `+ e` of `expWork` — the bracket of `x ln u` at `2e` bits and, worse,
the final exponential at `e` bits instead of `p + 64`.

* `lnMulW₀ n = min (88 + n) (110 + 6 size (n + 24))` (`ExpApprox.lean`): the width bound
  `mulLnEps` is a polynomial in `w + n` times `2^(−w)`, so the threshold is logarithmic
  (`mulLnEps_le_inv256_of_size'`, `mulLnEps_le_inv256_of_lnMulW₀`; compensated versions
  `mulLnEps_comp_le_of_size`, `mulLnEps_comp_le_of_lnMulW₀` for `u^x − 1`).  Used by
  `powBaseW₀`, `powBaseRatW₀`, `powBaseM1W₀`, `powBaseM1RatW₀` and as a third arm of `powW₀`
  (the exact branch `r^n` with a huge `n`, `x^y`, `powRat`).  Never larger than before.
* `powBaseExactSkip`: `x = ±o · 2^i` with `i < −6` cannot have `s x` integer for `s ≤ 63`
  (`powBaseExactSkip_spec`, `odd_mul_small_ne`), so such an `x` is not converted to a rational.
* Interpreter timings, 53 bits, `10^x`: `x = 3·2^1000` 360 → 111 ms, `3·2^3000` 2.35 → 0.63 s,
  `3·2^10000` > 35 s → 5.2 s; `10^x − 1`, the rational forms, `powInt` and `pow` the same
  (≈ 115 ms at `2^1000`).  What is left is `ln u` at `p + e` bits (≈ 75 %) and `ln 2` there,
  computed twice (in `ln u` and in the reduction of the exponential) — sharing it would save
  about 20 %; not done.  `pow2` needed nothing (integer `x` exact, otherwise `p + 64`).
* The rational-base powers and the shared `ln 2` followed as items 6 and 7.
* Tests: `Tests/PowBase.lean`, `PowBaseM1.lean`, `PowBaseRat.lean`, `PowBaseM1Rat.lean`,
  `PowInt.lean` at `x = ±3·2^200`, `(5·2^300 + 1)/2`, `2^1000`, `(7·2^400 + 1)/3` against
  references from 700-digit decimal arithmetic.

### 6. Rational-base powers: logarithmic starting precision (DONE, measured)

`ratPowW₀ ey q` was `88 + max(ey, 0) + ratPowE q`, linear in the exponent of `y` (and in the bit
lengths of `q`); `ratPowRatW₀` is built on it.  Now `ratPowW₀ ey q = lnMulW₀ (max(ey, 0) +
ratPowE q)` (`mulLnEps_le_inv256_of_ratPowW₀`, `ratPowW₀_ge`), never larger than before.
Interpreter timing, 53 bits, `(10/3)^x` at `x ≈ 7·2^999`: the bracket at the old starting
precision (1104 bits) 345 ms, at the new one (176 bits) 101 ms; `ratPowRat` the same.  Tests:
`Tests/RatPow.lean`, `RatPowRat.lean`, `PowRat.lean` at `y = ±3·2^200` and `(7·2^200 + 1)/3`
against references from 700-digit decimal arithmetic.

### 7. One bracket of `ln 2` per Ziv step in every power (DONE, measured)

Every power `b^y = exp (y ln b)` computed `ln 2` twice at (nearly) the same precision: inside
the logarithm and again in the reduction of the exponential.  That included the powers of two,
where the logarithm *is* `ln 2`.

* `ExpApprox.lean`: `expReduceBy L`, `expBracketBy L`, `expBracketAtBy F`, `expOfBracketBy F`,
  `expM1BracketBy F` (and `expM1OfBracketBy F` in `Pow2Bracket.lean`) take the bracket of `ln 2`
  (`L`) or a supplier of such brackets by precision (`F`); the old names are the instances at
  `ln2Bracket`.  `ln2Reuse W₀ L` supplies `L` up to `W₀` bits and a fresh bracket above.
* `Equiv`: `Ln2BracketFor`, `Ln2Supplier` (moved to `Equiv/Ln2Bracket.lean`); the specs are
  proven once for a fit bracket or supplier (`expReduceBy_spec`, `expBracketBy_spec`,
  `expBracketAtBy_spec`, `expOfBracketBy_spec`, `expOfBracketBy_spec_width`,
  `expM1BracketBy_spec`, `expM1OfBracketBy_spec_of_bounds`), the old ones are corollaries.
* Powers of two (`pow2Bracket`, `pow2RatBracket`, `pow2M1Bracket`, `pow2M1RatBracket`): one
  `ln2Bracket W`, passed to the product and, through `ln2Reuse`, to the exponential.
* Natural base (`powBaseBracket` and its three variants), `x^y` (`powBracket`,
  `powRatBracket`) and rational base (`ratPowBracket`, `ratPowRatBracket`): one
  `LnConsts` (`powLnConsts W = LnConsts.make (W + 8)`, plus the bit length of the bound on
  `|ln b|` for the generic bases) used by the logarithm (`lnBracketWith`, `lnBaseBracketWith`,
  `lnFloorBracketWith`) and by the exponential (`K.ln2At`).  If the reduction ever needs more
  bits than the constants hold, `ln2At` computes a fresh bracket: correctness does not depend
  on the margin.
* Interpreter timings of one bracket at `x ≈ 7·2^999`, working precision 176 (`ln 2` at 1194
  bits costs 22 ms): `10^x` 116 → 97 ms, `2^x` 50 → 31 ms, `x^y` 116 → 94 ms.

### 8. `exp v − 1` at a hugely negative `v` (DONE, measured)

`u^x − 1`, `2^x − 1`, `exp x − 1` and their rational forms ran the full bracket — the
exponential to about `log₂ |x|` extra bits — for a hugely negative argument, only to learn that
the value is `−1` plus something negligible.

* `expM1NearNegOne? neg N p mode` (`ExpApprox.lean`): for `v < 0` with `N ≤ |v|`,
  `exp v − 1 = −(1 − exp v)` and `1 − exp v = exp v'` with `v' = ln (1 − exp v)`,
  `|v'| < 2^(2 − N)` (`log_one_sub_bound`), so the rounding is `expNearOne? false` at the
  exponent `2 − min N 2^62` in the negated mode, negated (`expM1NearNegOne?_eq`, through
  `roundVal_neg`).  Fires from `N ≥ p + 74`.  `floatAbsFloorN e ≤ |x|`, `ratAbsFloorN q ≤ |q|`
  supply `N` (halved for `x ln b`, `ln b ≥ 1/2`).
* Used by `powBaseM1PrecRound`, `powBaseM1RatPrecRound`, `pow2M1PrecRound` (non-integer `x`),
  `pow2M1RatPrecRound`, `expM1PrecRound`, `expM1RatPrecRound`.
* Found on the way: the tiny path `expM1Tiny?` received the bracket of `ln b` at `p + 72` bits
  (and, for a rational, the two floats around `q`) as arguments, so every ordinary call of the
  four power functions computed them and threw them away.  The callers now test
  `expM1TinyCond E p` first (`guardedBy`).  In the interpreter one such bracket of `ln 10` costs about 5 ms
  where a whole ordinary `10^x − 1` at 53 bits now costs about 12 ms.
* Interpreter timings at `x = −(7·2^1000 + 1)/2`, 53 bits: `10^x − 1` 98 → 1 ms, `2^x − 1`
  29 → 0 ms, `exp x − 1` 28 → 0 ms.
* `pow2M1PrecRound` runs the test before its integer branch: the exact path (`powerOf2` of the
  integer and one subtraction) materializes `x` as an integer, hopeless at `x = −3·2^(2^40)`.
  A huge *positive* integer `x` is inherent: the exponent of the result is `x` itself.
* Tests: the six test files, at a huge and at a moderate (`−2001/2`) negative argument in three
  rounding modes, and the threshold of `expM1NearNegOne?` (`N = 126` no, `127` yes at 53 bits).

### 9. Audit of the fast paths for eagerly built arguments (DONE, measured)

After item 8: every `…Tiny?`, `…NearOne?`, `…Fast?` helper and call site read for arguments
that cost something and are built before the helper's condition is tested.  `guardedBy c f`
and `eq_some_of_guardedBy` now live in `Ziv.lean`.

* `cotPeriodTiny?`, `cscPeriodTiny?`: `periodTinyArg` — a bracket of `π` at `p + 72` bits, a
  reduced fraction and two conversions — on every call of `cot`/`csc` of `2πx/u` (float and
  rational).  Guarded.  Interpreter: 1.3 ms of an 11.5 ms ordinary call saved.
* `cotTinyRat?`, `cscTinyRat?` (also used by `cothRat`), `cschTinyRat?`: two conversions of the
  rational; `sinTinyRat?`, `tanTinyRat?` (used by `sinRat`, `atanRat`, `asinhRat`, `tanhRat`,
  `sinCosRat`, `tanRat`, `asinRat`, `sinhRat`, `atanhRat`, `sinhCoshRat`) and the tiny path of
  `lambertW0RatPrecRound`: one.  Guarded; the saving is below 1 % for an ordinary rational
  (0.1 ms against 10 ms), it matters only for rationals with huge numerators or denominators.
* Clean: the float helpers (`sinTiny?`, `tanTiny?`, `cosTiny?`, `secTiny?`, `cscTiny?`,
  `cotTiny?`, `cschTiny?`, `lnP1Tiny?`, `lambertW0Tiny?` for a float) take only the argument
  itself; `sinPeriodTiny?`, `tanPeriodTiny?` already tested first; `expNearOne?`,
  `tanhNearOne?`, `cothNearOne?`, `ratNearOne?`, `log2P1Pow2Fast?` take exponents and small
  naturals (`tanhRatN`, `ratAbsFloorN` are one integer division).

### 10. `fusedMulRat`: the exponent of `y` kept apart (DONE, measured)

Suggestion: keep `y = m · 2^e` apart from its exponent instead of materializing `y·z` as an
exact rational.  Measured first: `x + y·z` (`addMulRatPrecRound`, 53 bits) took 28 ms at an
exponent of `y` of `±10^5` and 0.73 s at `3·10^6` — linear in the exponent, through
`y.toAzRat?` (a numerator or denominator of `|e|` bits), the reduction of `r · z` and every
step of the float-plus-rational Ziv loop after it.

* `fusedMulRat`: for `y = ±m · 2^k`, `x ± y·z = (x · 2^(−k) ± (±m)·z) · 2^k`: the
  float-plus-rational operation on the shifted `x` and the small rational `±m·z`, the result
  shifted back (both shifts exact, `roundVal_mul_two_zpow`).  Proof: `shift_roundVal_add`,
  `shift_roundVal_sub` (new hypothesis `hS` of `fusedMulRat_eq`).  Covers `addMulRat`,
  `subMulRat`, `mulAddMulRat`, `mulSubMulRat` and the `Float` versions.
* After: 1–2 ms at every exponent tried, up to `−2^40`.
* The float–float fused operations (`addMul`, `subMul`, `mulAddMul`, `mulSubMul`) do **not**
  have the pattern: the product is an exact float of `q₁ + q₂` bits and `addPrecRound` never
  aligns across a huge gap; 0–1 ms at the same exponents, including exact cancellation.
* Tests (`Tests/AddMulRat.lean`): invariance under a common shift by `±2^40`, agreement with
  the float–float operation on a dyadic `z`, negligible terms deciding only the comparison.

### 11. `log_b (1 + x)`: tiny `x`, power-of-two base below `1` (DONE)

Report: `logBaseFloatP1PrecRound` at `x = 2^(1−2^30)`, `b = 1/2`, 17 bits did not finish in
300 s (2.6 GB); bases `2`, `4`, `3/4` were fine.  Cause: the exactness test.  For a tiny
`x = ±o · 2^(−t)` and a base `sb · 2^j`, `onePlusSkip` compares `c^a` (`c` the root of `sb`,
`a/e = −t/j`) with `1 + x` modulo `2^64`.  With `sb = 1`, `j < 0` and `x = +2^(−t)·o`,
`o ≡ 1`, the residues agree (`c^a = 1`), the test was inconclusive, and `onePlusDyadic` built
`2^t + o` in full before `isPow`/`rootInt` ran on it.

* `onePlusSkip`: for `c = 1` the answer is `true` at once: `1 + x = u / 2^t` with `u > 1` odd
  cannot be `c^a = 1` (`hU1` in `onePlusSkip_spec`).  Covers `logBaseFloatP1` and
  `logBaseRatBaseP1` (which share the test); `logBasePow2P1` uses the fixed-precision
  `onePlusPow2Exponent?` and never had the problem.
* Tests (`Tests/LogBaseFloatP1.lean`, `Tests/LogBaseRatBaseP1.lean`): the reported line, and
  `x = ±3·2^(−2^60)`, `2^(−2^60)` with the bases `1/2`, `1/4`, `2`.

### 12. Lambert `W`: the last Halley step taken too early (DONE 2026-11-17)

Found while testing the tree function: `W₀ (1/3)` took 25–42 s in the interpreter at 100,
120 and 150 bits, against 25–60 ms at 53, 99, 101 and 200 bits (same for `W₀ (−1/3)`, for
`W₋₁`, for floats and rationals).  The values were right.  Cause: `halleyRefine` took its last
step, at the full precision `W`, as soon as `W ≤ 2P`, where `P` is the precision of the next
doubling step and the iterate has `P/2` bits.  With `P₀ = ⌊W/2^k⌋`, `k = ⌊lg (W/64)⌋`, that
happens from `W/4` bits exactly when `2^k ∣ W`: every even `W` in `[128, 256)`, every fourth in
`[256, 512)`, and so on (`W = p + 74` away from the branch point).  A cubic step from `W/4`
bits gives `3W/4`, the mean-value rounds miss the target width, and `lambertBracket` falls
back to `3W + 8` bisection steps, each with an exponential.

* `halleyRefine`: the last step is taken once `2W + 32 ≤ 3P`, i.e. `3 (P/2) ≥ W + 16`.
  Nothing is proven about the candidate, so no proof changed.
* After: 41, 45, 49 ms at 100, 120, 150 bits; 25 ms–0.27 s from 53 to 950 bits with no
  outliers among the fourteen precisions tried (interpreter).
* Tests (`Tests/LambertW.lean`): `W₀` and `W₋₁` at seven such precisions, as a guard against
  the slow path coming back (they took minutes before).

## The tree function `T` (DONE 2026-11-17, fuel-free, both real branches)

User request.  `T(x) = −W(−x)` (DLMF §4.13: `T e^(−T) = x`; `Azurite.DLMF.treeT`, `treeTk`).
Files: `AzBigExpFloat/TreeT.lean`, `Equiv/TreeT.lean`, `Tests/TreeT.lean`.

* **Names** follow the branches of `W` (user, 2026-11-17; the principal branch was first
  called `treeT…`): `T₀(x) = −W₀(−x)` for `x ≤ e⁻¹` — `treeT0PrecRound`, `treeT0Float`,
  `treeT0RatPrecRound`, `treeT0Rat`; `T₋₁(x) = −W₋₁(−x)` for `0 < x ≤ e⁻¹` —
  `treeTm1PrecRound`, `treeTm1Float`, `treeTm1RatPrecRound`, `treeTm1Rat`.
* Each is `(−r.1, r.2.swap)` with `r` the corresponding `W` function at `−x` in the mode
  `−mode`.  Everything about `W` carries over: no fuel, the tiny-argument path of `W₀`, the
  certified decision at the branch point.
* Special values.  `T₀`: `NaN` above `e⁻¹` and at `+∞`, `T₀(−∞) = −∞`, `T₀(0) = 0`.  `T₋₁`:
  `NaN` for `x < 0`, above `e⁻¹` and at `±∞`; `T₋₁(0) = +∞` (the limit from the right, as
  `W₋₁(0⁻) = −∞`).
* `Spec.treeT0 a = (Spec.lambertW0 (−a)).map (−·)`, `Spec.treeTm1` likewise;
  `roundVal_map_neg` (the negation rule of `roundVal_neg` for `NaN` and `±∞` too) gives the
  four specifications in a few lines each; `Spec.treeT0_coe_of_le` identifies `T₀` with
  `Azurite.DLMF.treeT` on the domain, `Spec.treeTm1_coe_of_mem` gives `−W₋₁(−x)` on
  `(0, e⁻¹]`.
* Tests: special values, the 53-bit floats on either side of `e⁻¹`, arguments in three modes
  against an independent 120-digit Newton iteration on `T e^(−T) = x` (six for `T₀`, four for
  `T₋₁`), 200 bits, the relation with `W` in all five modes, tiny (`2^(−2^40)`) and huge
  arguments, rationals.
* Cost: that of `W` (about 3.5 exponentials).  Not timed separately.

## The Wright `ω` function (DONE 2026-11-17, fuel-free, TIMED 2026-11-18)

User request.  `ω(x) = W₀(eˣ)`, the positive root of `y + ln y = x` (DLMF 4.13.1_2;
`Azurite.DLMF.wrightOmegaReal`; the complex `wrightOmega` is in `Section13Omega`).  Files:
`Theory/Transcendental/WrightOmega.lean`, `AzBigExpFloat/WrightOmegaBracket.lean` + `Equiv/`,
`AzBigExpFloat/WrightOmega.lean` + `Equiv/`, `Tests/WrightOmega.lean`, `Tests/WrightOmegaRat.lean`.

* **Names**: `wrightOmegaPrecRound x p mode`, `wrightOmegaFloat x`, `wrightOmegaRatPrecRound
  q p mode`, `wrightOmegaRat q p`.
* **Not `W₀` of `eˣ`.**  For a large `x` the exponential is astronomically larger than
  `ω(x) ≈ x − ln x`, so the bracket comes from `y + ln y = x` itself, whose derivative
  `1 + 1/y` is never small: there is no branch point and no loss of bits anywhere.
* **Candidate** (`omegaCandidate`, unverified): a seed — eight Newton steps in `Float` from
  `eˣ` (`x < −1`), the tangent of `ω` at `0` (`−1 ≤ x ≤ 2`) or `x − ln x` (`x > 2`); outside
  the `Float` range `eˣ` or `x − ln x` at 64 bits — refined by Newton's iteration
  (`logSeedStep`, shared with `W`) to **half** the bits wanted.  The schedule is planned
  backwards (`target ← target/2 + 8`): the first, forward version (`a ↦ 2a − 4`) doubled its
  deficit at every step and missed by 14 bits at 20000.
* **Enclosure** (`omegaEncl`): with the residual `d = n + ln n − x` enclosed at full precision
  (one logarithm, `lnOfEncl`), `n − ω = d c` with `c` between `t/(1 + t)` at `min(n, ω)` and
  at `max(n, ω)` (`WrightOmega.exists_factor`: the mean value theorem, here from
  `1 − 1/t ≤ ln t ≤ t − 1` alone).  The crude bounds `n − d⁺ min(1, n) ≤ ω ≤ n + d⁻ k`
  (`k = min(1, 2n)` when `d⁻ ≤ 1/2`, else `1`) enclose `c`, and `ω ∈ n − [d]·[c]` has a width
  of order `d²` — the verification is also the last Newton step.  Both forms of the crude
  bounds are needed: the absolute one for a large `n`, the relative one for a tiny `n`.
  Working precision `w + 24 + 2 lg w` bits beyond the bit length of the exponent of `n` (the
  bracket of `ln` at level `P` is about `2 lg P` bits wider than `2^(−P)`: measured 14 bits
  at 300, 30 at 20000).
* **Fallback** for the termination proof only: when the enclosure is not narrower than
  `2^(−w)` relative, `lambertBracket` at `eˣ`, the exponential entering through its
  `Floor`/`Ceiling` roundings (`expAt`, `expRatAt` — `XEncl` asks for nothing more).  Its
  width is proven to tend to zero; the candidate's is not.  Never taken in the tests.
* **Certificates**: `ω(r)` is irrational for a rational `r ≠ 1` (`ln ω` would be rational:
  `irrational_log_rat`), and no rational `m` has `m eᵐ = eʳ` (the side certificate of the
  fallback).  `ω(1) = 1` is returned exactly.
* **Large arguments** (`wrightOmegaHuge?`): `x − ln x < ω(x) < x` and `x` can be a float, so
  `−ω ∈ (−x, −x + e]` (`x < 2^e`) is rounded by one test with the exact end at the open side.
  Without it `ω(3·2^(2^40))` would need `2^40` bits.  The loop takes over when the test fails
  (`e ≲ p + 72`, or a boundary inside the interval).
* **Special values**: `ω(+∞) = +∞`, `ω(−∞) = 0`, `NaN ↦ NaN`; defined on the whole line.
  `Spec.wrightOmega : EReal → Option EReal`.
* Tests: special values, `ω(0) = 0.56714…` (the omega constant) to 200 bits, five modes,
  next to `1`, very negative arguments against `eˣ`, `10³⁰`, `10³⁰⁰`, `3·2^(2^40)`,
  agreement with `W₀(eˣ)`, 1000 bits; rationals.
* Cost: about two logarithms (one at full precision, the Newton steps up to half), the
  exponential for a very negative `x`.  Rows `wrightOmega`, `wrightOmegaRat` (and `ln`, `exp`
  for reference) in `az_float_families family:misc`.
* **Timings (2026-11-18, compiled, ms at 53 / 200 / 1000 bits; `ln` 0.09 / 0.15 / 0.59,
  `exp` 0.14 / 0.24 / 0.82, `W₀` 1.20 / 1.61 / 3.54).**  `ω(1/3)`: 0.32 / 0.53 / 1.52;
  `ω(−10)`: 0.33 / 0.55 / 1.59; `ω(1000)`: 0.33 / 0.55 / 1.62; `ω(10¹⁶)`: 0.27 / 0.47 / 1.41;
  `ω(−1000)` (seed outside the `Float` range, one exponential): 0.48 / 0.69 / 1.69.  The
  rational function is the same.  So 3.5 logarithms at 53 bits, 2.6 at 1000, and a quarter to
  a half of `W₀`.  The first run was 0.47 ms at 53 bits: `omegaSeed` computed its fallback
  seed (an exponential or a logarithm at 64 bits) eagerly in a `let`; it is a thunk now.

## Gudermannian `gd` (DONE 2026-11-16, fuel-free, interpreter-timed)

`gd x = ∫₀ˣ sech t dt` (DLMF 4.23.39), `gdPrecRound`, `gd` (`AzBigExpFloat/Gd.lean`); special values
`gd (±∞) = ±π/2` correctly rounded, `gd 0 = 0`, odd.

**Irrationality** (`Theory/Transcendental/Gudermannian.lean`, `irrational_gd_rat`): if `gd x = r`
then `cos r cosh x = 1`, i.e. `e^{x+ir} + e^{x−ir} + e^{−x+ir} + e^{−x−ir} = 4`.  For rationals
`x = a/N`, `r = b/N` the four exponents are the roots of `N⁴X⁴ − 2N²(a² − b²)X² + (a² + b²)²`;
Mathlib's `LindemannWeierstrass.exp_polynomial_approx` gives `nₚ`, `gₚ` with
`|nₚ e^α − p gₚ(α)| ≤ c^p/(p−1)!`; the polynomial is not monic, but `N^{4p} ∑ gₚ(α)` is an
integer (power sums of the Gaussian integers `±a ± ib`), so `4 nₚ N^{4p} ≡ 0 (mod p)` for every
large prime `p`, a contradiction.  So the Ziv loop needs no fuel.

**Algorithm** (`AzBigExpFloat/GdBracket.lean`).  Every formula needs one exponential and one
arctangent (`gd` mixes the two families; no shortcut found).  The work went into the
arctangent:

* `gd a = 2 arctan (tanh (a/2)) = π/2 − 2 arctan (e^(−a))`: the two arctangent arguments
  cross at `a = ln (1 + √2)` (both `√2 − 1`), so one of them is always at most `0.42` and small
  for a small or a large `a`.
* `atanAlt`: the alternating series `z − z³/3 + z⁵/5 − ⋯` on enclosures.  The partial sums
  enclose the arctangent whatever the number of terms (`arctan_altSum_bounds`, from
  `∫₀^z t^(2n)/(1+t²)`), so the loop is correct for every fuel; its result is accepted only if
  its **measured** width is small enough (`enclNarrow?`), else the general path runs.  No
  convergence analysis is needed in the proof.
* General path `gdCore`: `tanhBracket` + `atanWiden` (the certified order-5 iteration on
  `sinCosFix`).
* `gdHuge`: `a ≥ N ≥ w + 8` gives `[π/2 − 2^(1−N), π/2]`, nothing but `π`.
* Thresholds from interpreter timings (`gdBracket` against `gdCore`, one Ziv level): the
  series costs about as much as the general arctangent at 32–45 terms, at 53, 300 and 1000
  bits alike; it is tried when `64 (1 − e) ≥ K` (small) or `92 ⌊a⌋ ≥ K` (large).

| `x` | 53 bits: general | 53 bits: bracket | 1000 bits: general | 1000 bits: bracket |
|---|---|---|---|---|
| `1/1024` | 19.0 ms | 12.0 ms (series) | 171 ms | 169 ms (general) |
| `1/3` | 23.2 ms | 18.4 ms (series) | 202 ms | 199 ms (general) |
| `7/8` | 22.5 ms | 23.6 ms (general) | 206 ms | 202 ms (general) |
| `3` | 22.3 ms | 14.8 ms (series) | 187 ms | 187 ms (general) |
| `19` | 22.8 ms | 11.0 ms (series) | 188 ms | 139 ms (series) |
| `150` | 21.9 ms | 1.8 ms (huge) | 188 ms | 92 ms (series) |
| `100000` | 23.9 ms | 1.7 ms (huge) | 194 ms | 19.6 ms (huge) |

(Interpreter, everything interpreted; for scale, `tanh` 11–12 ms, `atan` 10 ms, `sin` 6–10 ms,
`exp` 7 ms, `π` 1.6 ms at 53 bits.)

Not done: the band `1/2 ≤ |x| < 2` at low precision always takes the general path (a series
there needs about 50 terms; a half-angle reduction of the arctangent argument or a
point-arithmetic series would be the next step); `gd⁻¹`.

### `gdRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`gdRatPrecRound`, `gdRat` (`AzBigExpFloat/GdRat.lean`).  The bracket steps were factored out of the
float bracket — `gdSmallOf t K`, `gdLargeOf z w`, `gdCoreOf t K` on an enclosure of
`tanh (a/2)` or `e^(−a)`, with `gdSmallOf_spec`, `gdLargeOf_spec`, `gdCoreOf_spec` — and
`gdRatBracket q w` runs them on the rational brackets `tanhRatBracket (q/2)` and
`expRatBracket (−|q|)`, with `⌊|q|⌋` (`ratAbsFloorN`) and `ratExpBound q` in place of the
float's exponent; `gdHuge` as it is.  Width `gdRatEps q w → 0`, the Ziv certificate from
`irrational_gd_rat`, tiny arguments by `sinTinyRat?`.  `gdRatPrecRound_eq`
(`= roundVal p mode (Spec.gd q)`).  Tests against 400-digit references on every path and
against the float function on dyadic arguments.

## Inverse Gudermannian `gd⁻¹` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`gd⁻¹ x = ∫₀ˣ sec t dt = ln ((1 + sin x)/cos x)` on `(−π/2, π/2)` (DLMF 4.23.41–42):
`gdInvPrecRound`, `gdInv` (`AzBigExpFloat/GdInv.lean`, `GdInvBracket.lean`).  `NaN` outside the domain
(in particular at `±∞`), `gd⁻¹ 0 = 0`, odd.

* **Bracket**: one joint `sinCosBracket`, the quotient `(1 + sin a)/2 / cos a` by the tangent's
  `tanOfSinCos` (dummy bracket `[−1, 1]` while the enclosure of `cos a` contains `0`), doubled,
  then `lnOfEncl`: `lnBracket` at the lower end and the upper end raised by `⌈(hi − lo)/lo⌉`.
  Proven "valid or rejected" at every level (`gdInvApprox_valid_or_none`, with
  `zivLoopCertified_eq_or_none` as for `tan`), and with width `gdInvEps → 0` once the cosine is
  separated from `0` (`gdInvBracket_width`).
* **Domain**: a `q`-bit float is below `π/2` iff it is at most `π/2` rounded down to `q` bits
  (`gdInvInDomain_iff`, from `isGreatest_roundFloor` and the irrationality of `π`); no test for
  `|x| < 1`.
* **Irrationality**: `irrational_gdInv_rat` from `irrational_gd_rat` and `gd (gd⁻¹ x) = x`.
* Small arguments: `leadingZeroBits` more starting bits (as `asinh`), tiny ones by `tanTiny?`
  (`a < gd⁻¹ a ≤ a + a³` for `a ≤ 1/4`, `gdInvPatch`).  Next to `π/2` the loop repeats until
  the precision exceeds the leading zeros of `π/2 − |x|`.
* Tests against 500-digit references, including the doubles on either side of `π/2` and a
  200-bit float next to it; round trips with `gd`.

Not done: no efficiency work beyond the straightforward sine–cosine plus logarithm (the
starting precision next to `π/2` could be raised from a cheap estimate of `π/2 − |x|`).

### `gdInvRat` (DONE 2026-11-16, fuel-free, TIMED 2026-11-17)

`gdInvRatPrecRound`, `gdInvRat` (`AzBigExpFloat/GdInvRat.lean`).  The step of the float bracket was
factored out — `gdInvOfSinCos b w` on enclosures of a sine and a cosine, with
`gdInvOfSinCos_valid_or_dummy`, `gdInvOfSinCos_width` (width `gdInvEpsOf`) — and
`gdInvRatBracket q w` runs it on `sinCosRatBracket q w`.  Domain (`gdInvRatInDomain_iff`):
`|q| ≤ 1` inside, `|q| ≥ 2` outside (the test `1 ≤ |q/2|`), in between `cos q > 0`, decided
by the sign of `cosRatPrecRound q 1 .Floor` (rounding down keeps a positive number nonnegative,
and `cos q` is irrational).  `gdInvRatPrecRound_eq` (`= roundVal p mode (Spec.gdInv q)`).
Tests against 500-digit references, on both sides of `π/2` (`1570796/10^6`, `1570797/10^6`,
`355/226`, `11/7`), and against the float function on dyadic arguments.

## DLMF Chapter 5 (gamma function family): numerics, started 2026-11-17

Survey and order agreed with the user (2026-11-17): (1) Bernoulli numbers, (2) `ln Γ(x)`,
`x > 0` (shift + Stirling with the proven error bound of §5.11(ii)), (3) `Γ` and `1/Γ`
(exact at integers and half-integers, reflection, poles), (4) `ψ` and then its zeros
(`psiZero n`, the extrema of `Γ`, DLMF Table 5.4.1 — existence and uniqueness are in
`Texts/DLMF/Chapter5/Section4Zeros.lean`), (5) Beta, `ln` Beta, Pochhammer for a float argument,
(6) polygamma (zeros between the poles for even order only), (7) the constants `Γ(1/3)`,
`Γ(1/4)`, (8) Barnes `G`, (9) `q`-gamma.  Derivatives of `Γ` are left out (they are `Γ` times
polynomials in polygammas); `Γ′` alone may be reconsidered after `ψ`.  Correct rounding will
mostly need fuel: irrationality at rational arguments is known only in a few cases.
Malachite's table of special values is needed before step 3.

### 1. Bernoulli numbers (DONE 2026-11-17)

`AzRat/Bernoulli.lean` (`bernoulli n`, `bernoulliEvens m`, `bernoulliOfTangent`),
`AzNat/Combinatorics/TangentNumbers.lean` (`tangentNumbers m`), `AzNat/MulNat.lean` (moved out of
`AzInt/SweeneyHorner.lean`), with `Equiv` and `Tests`; benchmark `az_rat_bernoulli`.

* **Algorithm**: MCA §4.7.2, Algorithm 4.3 (TangentNumbers) and (4.62) — the model over `ℕ`
  and both identities were already formalized in `Texts/BrentZimmermann/Chapter4/TangentAlgorithm`
  and `TangentNumbers`, so the work was the array version (`TangentRepr`: the array holds the
  row of the model) and the reduction to lowest terms.  `toRat_bernoulli` is against Mathlib's
  `bernoulli` (`B_1 = −1/2`).
* **Cost** (compiled, ms): `m = 50`: 0.47; 100: 2.3; 200: 15; 400: 116; 800: 936; 1600: 9560 —
  cubic, as MCA's Exercise 4.39 says, with about 2 µs per inner step at 200 limbs.  Stirling's
  series at `w` bits needs on the order of `0.1 w` to `0.2 w` of them (an estimate until
  step 2 fixes the shift), so the table is negligible at 53 bits, comparable to the rest
  around 1000 bits, and dominant beyond: at 20000 bits it would take minutes.
* **Follow-up when step 2 shows the need**: (a) a caller-supplied table, as `LnConsts` does
  for `ln 2`, so that repeated calls share it; (b) each `B_{2k}` from
  `|B_{2k}| = 2 (2k)! ζ(2k) / (2π)^(2k)` evaluated in floats and rounded to the nearest
  multiple of `1/D` for a known multiple `D` of the denominator — `BZ.bernoulli_den_dvd`
  and (4.65) with its bounds on `ζ(2k) − 1` are already proven — which is `O(m)` float
  evaluations instead of `m²/2` long steps.
* Tests: `B_0 … B_20`, `B_30`, `B_50`, `B_100`, `B_120` against the defining recurrence in
  exact arithmetic, odd indices, the table against single values, the first tangent numbers.

### 2. `ln Γ(x)`, `x > 0` (DONE 2026-11-17, fuel-based, TIMED)

Files: `Theory/Transcendental/LogGammaStirling.lean`, `AzBigExpFloat/LnGammaBracket.lean`,
`AzBigExpFloat/LnGamma.lean`, `Equiv/LnGammaBracket.lean`, `Equiv/LnGamma.lean`, `Tests/LnGamma.lean`,
`Benchmark/AzBigExpFloatLnGamma.lean` (`az_float_ln_gamma`); `AzBigExpFloat/LnEncl.lean` + `Equiv` (the
logarithm of an enclosure, moved out of the inverse Gudermannian).

* **Formula**: shift to `y = x + δ ≥ 2^L`, `2^L ∈ (w/2, w]`, then Stirling's series at `y`
  (DLMF 5.11.1), `ln Γ(x) = ln Γ(y) − ln (x (x+1) ⋯ (x+δ−1))`.  For `2^(E−1) ≤ x < 2^E`:
  `δ = 0` if `E > L`, `2^L − 2^(E−1)` if `1 ≤ E ≤ L`, `2^L` if `x < 1` — a function of the
  exponent only, so `y ≥ 1` needs one float comparison (`le one x` when `δ` would be `0`)
  and no reasoning about floors.
* **Coefficients from tangent numbers directly**:
  `B_{2k}/(2k(2k−1)) = (−1)^(k+1) T_k / ((2k−1)(4^(2k) − 2^(2k)))` — a positive integer over a
  positive integer with the sign explicit, so no rational reduction and only nonnegative
  enclosure products (`bernoulli_div_eq_stirlingCoeffT`).  `AzRat.bernoulli` is not used.
* **The remainder is whatever term the loop stops at**: `stirlingMu_eq_sum_add` (from
  `DLMF.dlmf_5_11_ii_real`) holds for every `n ≥ 1`, so `stirlingSumLoop` adds terms until one
  is below `2^(−w−16)` or the table ends and uses that term as the bound, on its own side.
  No statement about convergence, the number of terms or the shift enters the proof:
  `lnGammaBracket_spec` holds for every exponent argument and every `w ≥ 64`.
* **Zeros at `1` and `2`**: exact `0`; near them the result is about `|x − 1|`, `|x − 2|`
  against terms of order `1`, so the loop starts at `p + 32 + lnGammaCancelBits x` (the
  exponent of the exact differences).
* **Contract**: `lnGammaPrecRound_eq_or` — correctly rounded (`liftVal Spec.lnGamma`) or
  `(nan, .eq)` when the ten doublings of fuel run out.  `ln Γ(0) = +∞` (limit from the
  right), `ln Γ(+∞) = +∞`, `NaN` for `x < 0` (provisional: negative arguments wait for the
  reflection formula and for Malachite's table of special values).
* **Tests**: integers against `ln` of the exact factorial in all five modes (3 … 1000, 1 to
  700 bits); seven dyadic non-integers in three modes at 53 bits and five at 200 bits against an
  independent 100-digit evaluation; `1 ± 2^(−100)`, `2 ± 2^(−100)`; `2^(±200)`, `2^(−100000)`,
  `3·2^100000`.  Measured widths in a sanity run: about `2^(−w−19)` at `w = 85`, `200`, `600`
  (`V` has slack to give back).
* **Timings and tuning (2026-11-17, `az_float_ln_gamma`, compiled, ms per call).**  First
  version (`2^L ∈ (w/2, w]`, three logarithms, `V = w + 2L + 32`, table `w/(2(E+3−lg w)) + 4`)
  against the tuned one:

  | bits | `x` | before | after | `tang` | `prod` | shift | `M` | `ln x` |
  |---|---|---|---|---|---|---|---|---|
  | 53 | 3/2 | 0.550 | 0.385 | 0.038 | 0.082 | 31 | 16 | 0.087 |
  | 53 | 1000 | 0.283 | 0.259 | 0.012 | 0 | 0 | 9 | 0.089 |
  | 200 | 3/2 | 1.165 | 0.973 | 0.227 | 0.201 | 63 | 38 | 0.144 |
  | 1000 | 3/2 | 15.4 | 9.24 | 2.41 | 3.57 | 511 | 104 | 0.576 |
  | 2000 | 3/2 | 57.5 | 59.9 | 38.1 | 7.72 | 511 | 278 | 1.54 |
  | 4000 | 3/2 | — | 342 | 226 | 42.4 | 1023 | 510 | 3.82 |

  What changed: (a) `2^L ∈ (w/4, w/2]` — an enclosure step of the rising product costs about
  2.7 µs at 53 bits, more than a term of the series; (b) one logarithm for the constant and
  the product, `½ ln (2π/P²)`; (c) the table size from a small search for the least `m` with
  `2(w + 24) ≤ m (4E + 7 − ⌊lg m⁴⌋)` (`lnGammaTermsGo`) — the first estimate was 1.8× too
  large at 1000 bits, and a too-tight intermediate one made 2000 bits retry at double
  precision (307 ms): the table size is safe to get wrong but expensive either way;
  (d) `V = w + 2L + 8 + 2⌊lg w⌋`.  At 53 bits the cost is about four logarithms: two real
  ones, the product, the series.  From 2000 bits on the tangent table dominates (cubic:
  step 1's follow-ups apply — a shared table, or `B_{2k}` from `ζ(2k)`).
* Open: the rising product on integers instead of enclosures when `x` has a short
  significand; an exact path for small integers (`ln (n−1)!`); the Bernoulli table.

### Perf 13. Lambert `W`: subnormal `Float` range and huge exponents (DONE 2026-11-17)

Report (Malachite, after porting the implementation): (1) `|x| < 2^(−1022)`, mostly `W₋₁`:
`seedFloat` rounds `x` to a subnormal with few bits, the seed has as few, and the Halley
schedule ends short — `W₋₁(−0x6.2dc507e392e14E−268)` at 93 bits; (2) `|W| ≥ 2^(working
precision)`, exponents beyond about `2^70` — `W₀` near exponent `2^78` at 3 bits.  Both end
in the bisection fallback.  Measured here first (`az_float_lambert_extreme`, compiled):
312 ms for the first example (850 ms at 200 bits), 40–210 ms for exponents `±2^70 … ±2^200`,
against 1.1–1.8 ms for neighbours outside the two regimes.

* (1) `seedFloat` returns `none` below the normal range (`|x| < 2^(−1022)`), so `logSeed`
  takes over, as it already did when the conversion underflowed to `0`.
* (2) Three places assumed that the bits of the working precision are bits after the point:
  * `lambertBracket` works at `lambertWork qE w + lambertIntBits I₀` bits (the larger
    exponent of the a priori interval, when positive): an error `ε` in `W` is a relative
    error `ε` in `e^W`.
  * `halleyCandidate` carries those bits in every step of the schedule (`loss + ib`, target
    `W − ib`): a step at fewer bits than `ib` rounds the seed to an integer.  This alone
    fixed `2^(2^70)` and nothing above.
  * `aprioriW0Pos` and `aprioriWm1` take their logarithms at `P + expSize x` bits.  At a
    fixed 64 bits the lower end of the a priori interval, which is within `ln ln x / ln x` of
    `W₀ x`, was off by `2^14` for `x = 2^(2^78)`, and the mean-value rounds start from the
    exponential at that end: a factor `e^(−2^14)` in the derivative bound, no progress.
  Proofs: `lambertBracket_spec` (the width bound uses `(3/4)^(3P+8)` with the larger `P`),
  `aprioriW0Pos_spec`, `aprioriWm1_spec` (the rounding lemmas at the new precision); nothing
  about the candidate is proven, so nothing else moved.
* After (ms): the reported subnormal argument 2.1 at 93 bits (1.75 at 53, 2.3 at 200);
  `−3·2^(−1074)` 1.7; exponents `±2^60 … ±2^200` 1.5–2.7 at 3 and 53 bits.  The regular
  table (`az_float_lambert`) is unchanged or slightly faster: 0.364 / 0.959 / 2.84 for
  `W₀(1/2)` at 53 / 200 / 1000 bits.  `W₀(1/3)` at 100, 120, 150 bits (the schedule fix of
  item 12): 0.61, 0.64, 0.68 ms compiled.
* Tests (`Tests/LambertW.lean`): the reported argument, `−3·2^(−1074)`, exponents `±2^78`,
  `±2^200`, in the directed modes; `expSize`, `lambertIntBits`.

### 2a. `ln Γ(q)` for an `AzRat` `q > 0` (DONE 2026-11-17, fuel-based, TIMED with `az_float_gamma`: = the float one)

Files: `AzBigExpFloat/LnGammaRat.lean`, `Equiv/LnGammaRat.lean`, `Tests/LnGammaRat.lean`.

* The float bracket was already evaluated on enclosures, so it is now
  `lnGammaBracketEncl X e w` for any enclosure `X` of the argument with a positive lower end
  (`lnGammaBracketEncl_spec`); `lnGammaBracket x e w` is the instance at `Encl.exact x`
  (definitionally what it was).  The test "`δ = 0` only when `x ≥ 1`" reads the lower end.
* The rational uses `X` = the roundings of `q` down and up at `w + 32` bits and the exponent
  of the upper one.  For a dyadic `q` the enclosure is exact, so the result is the float
  function's (tested in every mode).
* Zeros: `q = 1`, `q = 2` are detected exactly as `(q − 1).num = 0`, `(q − 1 − 1).num = 0`; the
  bits lost near them come from the exponents of the exact differences
  (`lnGammaRatCancelBits`), with no limit from the precision of a float argument.
* Specification `lnGammaRatPrecRound_eq_or`: the correctly rounded `Spec.lnGamma q`, or
  `(nan, .eq)` if the fuel runs out.  Not attempted: a fuel-free path for integer `q`
  (`ln (q − 1)!` is irrational for `q ≥ 3`), which would need the exact factorial and so only
  pays for small `q`.
* Tests: special values; dyadic arguments against the float function; `1/3`, `1/4`, `2/3`
  against decimal brackets; the recurrence `ln Γ(q + 1) − ln Γ(q) = ln q` at 200 bits against
  `lnRat`; integers against `ln (n − 1)!`; arguments within `10^(−30)` of the zeros; tiny and
  huge arguments.

### 3. `Γ(x)` and `1/Γ(x)` (DONE 2026-11-17, fuel-based, TIMED)

Files: `AzBigExpFloat/GammaBracket.lean`, `AzBigExpFloat/Gamma.lean`, `Equiv/GammaBracket.lean`,
`Equiv/Gamma.lean`, `Tests/Gamma.lean`, `Theory/Transcendental/GammaNearZero.lean`.

* **Conventions** (own choice, no Malachite table was at hand — to be confirmed):
  `Γ(0) = +∞` (no negative zero), `Γ(+∞) = +∞`, `NaN` at the negative integers and at `−∞`;
  `1/Γ` is `0` at `0, −1, −2, …` and at `+∞`, `NaN` at `−∞`.
* **`x > 0`**: `exp (± ln Γ(x))`, the bracket of `ln Γ` taken at `gammaLnBits e` more bits (the
  size of `|ln Γ(x)|`).  **`x < 0`**: reflection, `|Γ(x)| = π / (|sin πx| Γ(1 − x))`, the sign
  that of `sin πx`.  The sine is taken at `π |x − k|` for an integer `k` next to `x`, so it is
  relatively accurate next to the poles and next to `0`; the correctness of the enclosure does
  not depend on which integer `k` is.
* **Valid or rejected.**  The pieces answer `none` when they cannot give a positive enclosure
  (bracket of `ln Γ` wider than `1`, sine not yet positive); the loop then sees the dummy
  bracket `[−1, 1]` (`zivLoop_eq_of_ne_nan_or_none`).  No width is proven anywhere.
* **Exact and near-exact cases.**  Positive integers `n ≤ p + 65` (since Perf 18: `8p + 2048`) by the exact factorial
  (beyond, `(n − 1)!` has an odd part of more than `p + 1` bits and the loop decides — tested
  against the exact factorial up to `n = 1000`).  Tiny `x`: `Γ(x) = 1/x − γ + …` and
  `1/Γ(x) = x + γx² + …` sit within a relative `|x|` of `1/x` and `x`, so one test of
  `roundingPossible` from `1/x − 2 < Γ(x) < 1/x` and `x < 1/Γ(x) < x + x²` (proven from
  convexity of `Γ` and Mathlib's `Γ(3/2) < 1`).  For `x` within `2^(−k)` of a pole see the timings below.
* **Timings (2026-11-17, `az_float_gamma`, compiled, ms per call; `1/Γ` equals `Γ` within
  noise).**

  | bits | `Γ(3/2)` | `Γ(2001/2)` | `Γ(−201/2)` | `ln Γ(3/2)` | `exp` |
  |---|---|---|---|---|---|
  | 53 | 0.52 | 0.40 | 0.66 | 0.39 | 0.13 |
  | 200 | 1.12 | 0.73 | 1.22 | 0.92 | 0.21 |
  | 1000 | 9.5 | 6.2 | 10.6 | 8.8 | 0.70 |
  | 2000 | 59 | — | 61 | 60 | 1.6 |

  So `Γ(x) ≈ ln Γ(x) + exp` for `x > 0`, and the reflection adds one sine and the divisions
  (10–25 %); `ln Γ` dominates from 200 bits on.  `ln Γ` at a rational costs what the float
  one does.  Exact integers (`Γ(150)` at 200 bits) 0.011 ms; tiny arguments 0.005 ms.
* **Next to a pole** (`x = −1 − 2^(−100)`) the first level used to fail — the sine bracket has
  an absolute width while `sin π|x − k| ≈ 2^(−100)` — and one doubling cost 5× at 1000 bits and
  8× at 2000 (54 and 454 ms).  The sine is now taken `sinLostBits` finer (the exponent of
  `π|x − k|` below `1`): 10.6 and 61 ms, the same as away from the poles.  Arguments next to
  `1` and `2` were already at the base cost (the exponential of an absolutely accurate small
  `ln Γ` is relatively accurate).
* `Γ(x)` for `x ≈ 2^k` needs `k + lg k` extra bits of
  `ln Γ` — inherent, the result has `≈ k 2^k` binary digits before the point.

### 3a. `Γ(q)` and `1/Γ(q)` for an `AzRat` `q` (DONE 2026-11-17, fuel-based, TIMED)

Files: `AzBigExpFloat/GammaRat.lean`, `Equiv/GammaRat.lean`, `Tests/GammaRat.lean`.

* **Shared pieces.**  `GammaBracket.lean` was split so that the argument enters only through
  enclosures: `gammaSinOfFrac` (sine from the sign and an enclosure of `|x − k|`),
  `gammaReflect` (reflection from the enclosures of `Γ(1 − x)` and of the sine),
  `gammaApproxOf` (strict bracket or dummy), with `gammaSinOfFrac_spec`, `gammaReflect_spec`,
  `gammaExpEncl_lnGamma`, `gammaApproxOf_valid_or_none`.  The float functions are unchanged.
* **Rational side.**  `ln Γ` on `lnGammaRatEncl q` (or of the exact rational `1 − q` for
  `q < 0`); the sine at `|q − k|`, an exact rational, `k = q.round .Nearest` (any integer is
  valid).  Integers are `den = 1`.
* **Tiny arguments.**  The ends of `(−1/q, −1/q + 2)` and `(q, q + q²)` are rationals, rounded
  outwards at `p + 72` bits.  Unlike for a float, `1/q` can be within `2` of a rounding
  boundary without being one (`q = 1/(2^200 + 1)`); then the one-test path fails and the value
  is needed to about `|e|` bits beyond `p`: `gammaRatStart` starts the loop there instead of
  doubling up to it (which would exhaust the fuel for a large `|e|`).  The proofs use only
  `|q| ≤ 1/2`, read off two 64-bit roundings (`abs_le_half_of_gammaRatIsTiny`).
* **Timings (2026-11-17, column `GammaRat` of `az_float_gamma`, ms per call).**  The same as
  the float function at every argument tried, within noise: `Γ(1/3)` 0.55 / 1.13 / 9.3 / 60 at
  53 / 200 / 1000 / 2000 bits, `Γ(−1/3)` 0.66 / 1.5 / 10.7 / 67, `Γ(−1000/7)` 0.64 / 1.0 /
  9.8 / 63, `Γ(10^6/3)` 0.36 / 0.67 / 3.0 / 8.5; integers 0.009.  Tiny arguments at 53 bits:
  0.006–0.008 by the one-test path; `q = 1/(2^200 + 1)`, where that test fails, 1.4 ms (one
  pass at `p + 32 + 200` bits, the cost of a 285-bit `Γ`).  `q = −1 − 2^(−100)` at 53 bits
  1.6 ms (the loop doubles past the 100 bits lost at the pole; no start hint there).

### 3b. `ln |Γ(x)|` with the sign of `Γ(x)` (DONE 2026-11-17, fuel-based, TIMED)

`lnAbsGammaPrecRound x p mode : (AzBigExpFloat × Ordering) × Bool` (`AzBigExpFloat/LnGamma.lean`), the
specification of MPFR's `mpfr_lgamma` (the specification only — the algorithm is the reflection
formula on the existing enclosures); `lnAbsGamma x` rounds to nearest at the precision of `x`.

* **Special values**: `0` at `1` and `2`; `+∞` at `±∞` and at `0, −1, −2, …`; `NaN` at `NaN`.
  The sign is `true` (positive) wherever MPFR leaves it undefined, and at `0` (no negative
  zero).
* **`x > 0`**: `lnGammaPrecRound`.  **`x < 0`**:
  `ln |Γ(x)| = ln (π / |sin πx|) − ln Γ(1 − x)` from `gammaSinEncl` (relative accuracy next
  to the poles and next to `0`), `lnOfEncl` and `lnGammaBracketEncl` at the enclosure of
  `1 − x`; a Ziv loop with `lnGammaFuel` from `max 64 (p + 32)` bits.  The zeros of
  `ln |Γ|` between the poles below `−2` are left to the loop.
* **Sign**: `gammaSign` — for a negative non-integer, the parity of the truncation.
* **Proofs** (`Equiv/LnGamma.lean`): `Spec.lnAbsGamma`, `lnAbsGammaNegEncl_spec`,
  `Gamma_pos_iff_trunc_odd`, **`lnAbsGammaPrecRound_eq_or`** (correctly rounded, or `NaN`),
  **`lnAbsGammaPrecRound_sign`** (`= true ↔ 0 < Γ(x)` at every finite non-pole).
* **Timings** (`az_float_gamma`, column `lnGamma` at negative arguments, ms): 0.5–0.7 at 53
  bits, 0.9–1.5 at 200, 10–11 at 1000 — a little below `Γ` at the same argument (no
  exponential).
* `lnGammaPrecRound` itself is unchanged (`NaN` for `x < 0`): it is the counterpart of MPFR's
  `mpfr_lngamma`.  The sign `true` where MPFR leaves it undefined is confirmed by the user.

### 3c. `ln |Γ(q)|` with the sign of `Γ(q)` for an `AzRat` (DONE 2026-11-17, fuel-based, TIMED)

`lnAbsGammaRatPrecRound q p mode : (AzBigExpFloat × Ordering) × Bool`, `lnAbsGammaRat q p`,
`gammaRatSign q` (`AzBigExpFloat/LnGammaRat.lean`).  `q > 0`: `lnGammaRatPrecRound`; the poles
(`num = 0`, or `den = 1` with a negative sign): `+∞`; otherwise the shared reflection step
`lnAbsGammaReflect` (now also used by the float function) with `gammaRatSinEncl` and the
bracket of `ln Γ` at the enclosure of the exact rational `1 − q`.  Sign of a negative
non-integer: `(num / den).isOdd`.  Proofs (`Equiv/LnGammaRat.lean`):
`lnAbsGammaRatNegEncl_spec`, `Gamma_pos_iff_floor_odd` (from the shared `Gamma_pos_iff_odd`),
**`lnAbsGammaRatPrecRound_eq_or`**, **`lnAbsGammaRatPrecRound_sign`**.  Timings (column
`lnGammaRat` of `az_float_gamma` at negative arguments): the same as the float function
(0.5–0.7 ms at 53 bits, 0.9–1.6 at 200, 4–12 at 1000).

### 4. The digamma function `ψ(x)` (DONE 2026-11-17, fuel-based, TIMED 2026-11-18)

User request.  `digammaPrecRound x p mode`, `digamma x` (`AzBigExpFloat/Digamma.lean`);
`digammaRatPrecRound q p mode`, `digammaRat q p` (`AzBigExpFloat/DigammaRat.lean`); the pieces in
`AzBigExpFloat/DigammaBracket.lean`, the analysis in `Theory/Transcendental/DigammaStirling.lean`; `Equiv`
and `Tests` for each.

* **`x > 0`**: the shift and the asymptotic series, as for `ln Γ` (whose shift
  `lnGammaShift`, table size `lnGammaTerms` and working precision are reused):
  `ψ(x) = ψ(y) − ∑_{i<δ} 1/(x + i)`, `ψ(y) = ln y − 1/(2y) + ∑ (−1)^k c_k / y^(2k) + r`,
  `c_k = T_k / (4^(2k) − 2^(2k)) = B_{2k}/(2k)` up to sign — a tangent number over an
  integer, no rational reduction.  The remainder is between `0` and the first omitted term
  (`psiNu_eq_sum_add`, from `DLMF.dlmf_5_11_ii_psi_real`, which was already proven), so the
  loop `psiSumLoop` stops where it likes.  It sums `−ν`, whose signs are those of Stirling's
  series: `stirlingClose_spec` is reused as it is.
* **`x < 0`**: `ψ(x) = ψ(1 − x) − π cot (π x)` (`DLMF.psiR_one_sub`).  With `k` the integer
  next to `x` (`gammaNearInt`, `gammaFracEncl` — shared with `Γ`) and `a = |x − k|`,
  `cot (π x) = ± cot (π a)`; `digammaCot` takes sine and cosine of `π a` from one
  `sinCosBracket`, the sine with `sinLostBits` so that it stays relatively accurate next to a
  pole.  The cosine changes sign at the half-integers: new signed operations `Encl.mulPos`,
  `Encl.divPos` (any sign times/over a positive enclosure).
* **Tiny arguments** (`digammaTiny?`, `digammaRatTiny?`): `−1/x − 2 < ψ(x) < −1/x` for
  `0 < |x| ≤ 1/4` (`psiR_near_zero`: three steps of the recurrence, then
  `ln y − 1/(2y) − 1/(12y²) ≤ ψ(y) ≤ ln y − 1/(2y)` at `y ∈ [2.75, 3.25]` with
  `2 − e/y ≤ ln y ≤ y/e`).  `−1/x` is a float when `x` is a power of two, so it sits at the
  open side of the test: `ψ(2^(−2^30))` is immediate.
* **Special values**: `ψ(+∞) = +∞`; `ψ(0) = −∞` (the limit from the right — there is no
  negative zero; MPFR gives `−∞` at `+0`); `NaN` at `−1, −2, …` (as MPFR), at `−∞` and `NaN`.
  `Spec.digamma`.  To confirm with the user if Malachite differs.
* **Contract**: `digammaPrecRound_eq_or`, `digammaRatPrecRound_eq_or` — correctly rounded or
  `(nan, .eq)` when the ten doublings run out.  No irrationality is known, not even for
  `ψ(1) = −γ`.  The zeros (`1.4616…`, one between consecutive poles) need no code: next to
  one the loop doubles until the value separates from `0` (`ψ(1.4616321449683623) ≈
  −9.2·10⁻¹⁷` comes out at 53 bits).
* The proofs went through at the first attempt almost everywhere: the enclosure layer
  (`IsEncl.add/sub/mul/div`, `lnOfEncl_pos`, `gammaFracEncl_spec`,
  `lnAbsGammaApproxOf_valid_or_none`, `zivLoop_eq_of_ne_nan_or_none`) carries a new function of
  this kind with about 350 lines of proof.
* Tests: `ψ(1) = −γ`, `ψ(1/2)`, `ψ(1/4)`, `ψ(1/3)`, `ψ(2/3)` against their closed forms'
  known digits, both sides of the zero, `10³⁰`, `10³⁰⁰`, `3·2^(2^20)` against `ln`, next to
  the pole `−1`, a half-integer, the zero `−0.504…`, `±10⁻⁴⁰`, `2^(−2^30)`, 200 and 1000 bits.
* **Timings (2026-11-18, `az_float_families family:misc`, ms at 53 / 200 / 1000 bits).**
  `ψ(1/3)`: 0.35 / 1.05 / 14.6; `ψ(3/2)`: 0.34 / 1.05 / 13.1; `ψ(150)` (no shift at 53 and
  200 bits): 0.15 / 0.43 / 11.1; `ψ(−201/2)`: 0.36 / 0.77 / 12.3; `ψ(−1099511627777/10)`:
  0.48 / 1.20 / 13.7; `ψ(2^(−100)/3)`: 0.34 / 1.01 / 13.7.  The rational function is the same.
  Against `ln Γ(3/2)` (0.385 / 0.97 / 9.2): equal up to 200 bits, 1.5× at 1000 — the
  harmonic sum is `δ` divisions on enclosures where `ln Γ` has `δ` multiplications.
  Open: the harmonic sum by binary splitting on integers when `x` has a short significand,
  or pairing `1/(x+i) + 1/(x+i+1)`.
* Next in the order: the zeros `psiZero n`, then Beta / `ln` Beta / Pochhammer.

### 4a. The real zeros of `ψ` (DONE 2026-11-17, fuel-based, TIMED 2026-11-18)

User request.  `psiZeroPrecRound n p mode`, `psiZero n p` (`AzBigExpFloat/PsiZero.lean`): the zero
`xₙ` of DLMF Table 5.4.1 — `x₀ = 1.4616…` (the minimum of `Γ` on `(0, ∞)`), and for `n ≥ 1`
the zero in `(−n, −n + 1)`.  Analysis in `Theory/Transcendental/PsiZero.lean`, proofs in
`Equiv/PsiZero.lean`, tests in `Tests/PsiZero.lean`.

* **Specification value** `psiZeroAt n`: `psiZeroPos` (from `DLMF.dlmf_5_3_F1_min`,
  `1 < x₀ < 3/2`) for `n = 0`, `DLMF.psiZero n` for `n ≥ 1` (`DLMF.psiZero 0` is junk `0`
  and was left as it is).
* **Enclosure without `ψ′`.**  The slope of `ψ` is bounded below from the recurrence alone:
  `1/a − 1/b ≤ ψ(b) − ψ(a)` for `0 < a ≤ b` (first term of the series of the difference) and
  `y − x ≤ ψ(y) − ψ(x)` on `(−n, −n + 1)` (the term `k = n − 1`, where `x + k`, `y + k` lie
  in `(−1, 0)`).  So one enclosure `[D]` of `ψ(c)` at a point `c` of the interval gives
  `|xₙ − c| ≤ max |D|` (`4 max |D|` for `n = 0`, `c ∈ (0, 2]`), and the interval membership is
  two float comparisons.  The true slope at the zero is about `π² + ln² n`, so the bound
  costs about 4 bits for small `n`.
* **Candidate** (unverified): seed `−n + π⁻¹ arctan (π / ln n)` (5.4.20; `−1/2` at `n = 1`,
  good to `4·10⁻³`), `x₀` a `Float` constant; secant steps on the midpoints of `digammaEncl`,
  at 64 bits until two iterates agree to `2^(−44)`, then on a plan `t ← 5t/8 + 8`.
  **The value of `ψ` must be taken at `5t/4` bits, not `t`**: in the next step it is the old
  value, the difference of the two values is of the order of the error `2^(−5t/8)` of the
  point, and it has to carry the `3t/5` bits that step gains.  With level `t + 16` the bracket
  was `0.9 w` bits wide at every size (`2^(−1800)` at `w = 2000`), with any ratio.
* **Cost**: about 3.4 evaluations of `ψ` at the final precision (the candidate 2.4, the
  enclosure 1).
* **Contract**: `psiZeroPrecRound_eq_or` — correctly rounded or `(nan, .eq)`; nothing is
  known about the arithmetic nature of the zeros.
* Tests: `x₀, …, x₁₀` against the fifteen digits of DLMF Table 5.4.1, `x₀` and `x₁` to 1000
  bits (the leading 100 digits agree with the literature), `n = 100, 1000, 10⁶, 10²⁹`,
  directed modes, and an independent check that `ψ` changes sign between the zero rounded
  down and rounded up (53 and 300 bits).
* **Timings (2026-11-18, `az_float_families family:misc`, ms at 53 / 200 / 1000 bits).**
  `x₀`: 2.6 / 6.7 / 50.7; `x₁`: 5.0 / 10.1 / 55.9; `x₁₀₀₀`: 2.8 / 4.8 / 18.4.  At 1000 bits
  that is 3.6 to 4 evaluations of `ψ` (14 ms each near `0`, less at `1000`), as designed.
  At 53 bits it is 8 to 14: the 64-bit phase (three evaluations for `x₀`, about six from the
  asymptotic seed for `x₁`) and four planned steps (`133 ← 91 ← 64 ← 48`) cost more than the
  final ones.  Open: start the plan from the accuracy the 64-bit phase really reached; a
  `Float` seed for `x₁`.
* Not done: `Γ(xₙ)`, the other column of Table 5.4.1 (`gammaPrecRound` at the rounded zero is
  accurate to nearly full precision since `Γ′(xₙ) = 0`, but not correctly rounded).

### Perf 15. `ψ` and its zeros (DONE 2026-11-18, measured)

User request after the timings of steps 4 and 4a.  `az_float_families family:misc`, ms at
53 / 200 / 1000 bits, before → after:

| | 53 | 200 | 1000 |
|---|---|---|---|
| `ψ(1/3)` | 0.35 → 0.28 | 1.05 → 0.87 | 14.6 → 9.5 |
| `ψ(3/2)` | 0.34 → 0.28 | 1.05 → 0.84 | 13.1 → 8.9 |
| `ψ(150)` | 0.15 → 0.15 | 0.43 → 0.43 | 11.1 → 7.9 |
| `ψ(−201/2)` | 0.36 → 0.36 | 0.77 → 0.77 | 12.3 → 9.2 |
| `x₀` | 2.6 → 0.72 | 6.7 → 3.6 | 50.7 → 33.0 |
| `x₁` | 5.0 → 1.17 | 10.1 → 5.1 | 55.9 → 37.9 |
| `x₁₀₀₀` | 2.8 → 0.69 | 4.8 → 2.6 | 18.4 → 16.5 |

* **The shift sum of `ψ`** (`harmonicEncl`, `harmonicLoop`).  It was `δ` enclosure divisions,
  i.e. `2δ` float divisions.  Now two consecutive terms share one division,
  `1/y + 1/(y+1) = (2y+1)/(y(y+1))`, and the division is taken once, rounded down, at
  `y = ⌈b + i⌉` for the upper end `b` of the enclosure `[a, b]` of `x`: every quotient is
  below its terms and within `K₀ = (b/a)((1+ε)/(1−ε))³`, `ε = 2^(1−V)`, of them
  (`harmonic_pair`, `harmonic_single`), so the upper end is `⌈up · ⌈b/a⌉(1 + 2^(6−V))⌉` with
  `up` the same quotients summed upwards (`gamma_cube_le`).  Per term: half a division and
  half a multiplication instead of two divisions.  `ψ` now costs what `ln Γ` costs at every
  precision (`ln Γ(3/2)`: 0.385 / 0.97 / 9.2).  Binary splitting further would not help: on
  floats of full precision a merge costs three multiplications.
* **The zeros at low precision.**  (a) A `Float` Newton iteration with `ψ`, `ψ′` from the
  recurrence and five asymptotic terms (`psiFloat`, `psi1Float`, `psiZeroFloatSeed`) replaces
  the 64-bit secant phase (three to six evaluations of `ψ`): seed good to about 48 bits, slope
  to about 44.  (b) One step `x₀ − ψ(x₀)/s` with that slope gives about 90 bits
  (`psiZeroFirst`), and the secant plan is entered above 90 only.  (c) The candidate is asked
  for `w + 4` bits, not `w + 16`: measured widths at `w = 85` are `2^(−90)` to `2^(−101)` for
  `n = 0 … 11`, `10², …, 10²⁹`.  So at 53 bits: one evaluation for the candidate and one for
  the enclosure (was eight to fourteen).  The old seed and 64-bit phase remain as the fallback
  for an `n` outside the `Float` range (`10⁴⁰⁰`: width `2^(−89)`).
* Not done: at 1000 bits a zero still costs 3.6 evaluations of `ψ`; a correction step using
  an enclosure of `ψ′` (the trigamma function, when it exists) would make the verification
  the last Newton step, as for the Wright `ω` function, and bring that to about 2.

### 5. The Beta function `B(a, b)` (DONE 2026-11-18, fuel-based, float arguments, TIMED)

User request ("Beta next, unless it makes sense to do `ln` Beta first").  Beta first: for
positive arguments its bracket *is* the exponential of the enclosure of
`ln B = ln Γ(a) + ln Γ(b) − ln Γ(a + b)`, so `ln` Beta for positive arguments is already a
by-product (`betaCore`, the first branch); what `ln |B|` adds — the sign and the reflection
for negative arguments, the zeros of `ln |B|` — is a separate, smaller step on top.

`betaPrecRound a b p mode`, `beta a b` (`AzBigExpFloat/Beta.lean`), pieces in
`AzBigExpFloat/BetaBracket.lean`, proofs in `Equiv/BetaBracket.lean` and `Equiv/Beta.lean`, tests in
`Tests/Beta.lean`.

* **First version** (replaced the same day, see Perf 16): for `a, b > 0` one exponential of
  `ln Γ(a) + ln Γ(b) − ln Γ(a + b)` from three separate brackets; otherwise
  `Γ(a) · Γ(b) · (1/Γ)(a + b)` as three signed enclosures (`gammaOfEncl`).  The distance of the
  sum to the nearest integer is `(a − k) + b` on enclosures (`betaSumFrac`, `fracOfEncl`); the
  sum itself enters by an enclosure, since it need not be a float at the working precision.
* **Special values** (own choice, following `Γ`'s; to confirm with the user): `NaN` when an
  argument is `NaN`, `−∞` or a negative integer (even where the quotient has a finite
  one-sided limit, like `B(−2, 1)`: the limit depends on the direction in the plane);
  `B(+∞, b) = 0` for `b > 0` or `b = +∞`, `NaN` otherwise; `B(0, b) = +∞` unless `b` is a
  negative integer (`Γ(0) = +∞`, the limit from the right); and **`B(a, b) = 0` exactly when
  `a + b` is a non-positive integer** (`1/Γ` vanishes).  `Spec.beta` is `Γ(a)Γ(b)/Γ(a + b)` with
  Mathlib's `Real.Gamma`, which is `0` at the poles, so the exact zero needs no clause.
* **The exact zero is decided without forming the sum** (`sumIsNonposInt`): the exact sum of
  `2^(−10⁹)` and `3/2` has `10⁹` bits.  Both integers: one comparison.  One integer: no.
  Neither: both are below `2` to their precision in absolute value (`abs_lt_of_not_isInteger`),
  so an integer sum is representable at `qa + qb + 2` bits — the sum is an integer exactly when
  the addition at that precision is exact (`roundVal_of_mem`, `mem_floatSet_mul_zpow`) and
  gives one.
* **Exact values**: `B(a, 1) = 1/a`, `B(1, b) = 1/b` are divisions.  Not treated exactly:
  `B(a, n)` for an integer `n ≥ 2` (a rational number; the loop rounds it unless it is a
  float or a boundary, which needs `a (a+1) ⋯ (a+n−1)` to divide `(n−1)!` times a power of
  two).
* **Contract**: `betaPrecRound_eq_or` — `liftVal₂ Spec.beta`, or `(nan, .eq)` when the fuel
  runs out.  Known way to run out: a tiny `a` whose reciprocal is a float,
  `B(a, b) = 1/a − (ψ(b) + γ) + O(a)`, needs about `|e|` bits beyond the precision; ten
  doublings cover `|e|` up to about `1000 p`.  A tiny-argument path would need a rigorous
  bound on that correction (it changes sign at `b = 1`).
* Tests: `B(1/2, 1/2) = π`, `B(3/2, 5/2) = π/16`, `B(1/4, 3/4) = π√2`, `B(−3/2, 5/2) = π`,
  `B(2, 3) = 1/12`, `B(10, 10) = 9!²/19!`, the exact divisions and zeros (including
  `B(3·2^(−2^30), −3·2^(−2^30)) = 0`), the special values, `10¹⁰`, `10⁻³⁰`, next to a pole,
  200 and 1000 bits, symmetry.
* **Timings (2026-11-18, `az_float_families family:misc`, compiled, ms at 53 / 200 / 1000
  bits; `ln Γ(1/3)` 0.39 / 1.04 / 9.6, `ln Γ(150)` 0.28 / 0.67 / 8.8, `exp` 0.15 / 0.31 /
  0.84).**

  | | 53 | 200 | 1000 |
  |---|---|---|---|
  | `B(1/3, 5/2)` | 1.43 | 3.41 | 30.7 |
  | `B(150, 5/2)` | 1.22 | 2.66 | 27.4 |
  | `B(−7/3, 5/2)` | 1.90 | 4.24 | 32.7 |
  | `B(1/3, −7/3)` | 2.05 | 4.58 | 34.4 |
  | `B(−1/3, −7/3)` | 4.49 | 5.06 | 36.5 |

  Positive arguments: three brackets of `ln Γ` and one exponential, as designed (3.2 `ln Γ`
  at every precision).  A negative argument adds its reflection (sine, `π`, a division) and
  two more exponentials: 1.3 to 1.4 times the positive case at 53 bits, 1.1 at 1000.
  `B(−1/3, −7/3)` at 53 bits costs twice the others: the first Ziv level is rejected (not
  investigated; at 200 and 1000 bits it is in line).
* Where the time could be cut (not done): the three brackets build the same table of tangent
  numbers three times (2.4 ms each at 1000 bits, and it dominates beyond 2000); each takes its
  own logarithm for the rising product and `½ ln 2π`, where the combination
  `ln (P_s / (P_a P_b))` would need one; and for a small integer `b` the rational
  `(b−1)!/(a ⋯ (a+b−1))` needs no `Γ` at all.
* Open: `AzRat` arguments; `ln |B|` with the sign; exact small-integer `n`; the tiny path.

### Perf 16. Beta: one logarithm, one table, exact small integers (DONE 2026-11-18, measured)

User request ("try all three").  `az_float_families family:misc`, ms at 53 / 200 / 1000 bits,
before → after:

| | 53 | 200 | 1000 |
|---|---|---|---|
| `B(1/3, 5/2)` | 1.43 → 1.04 | 3.41 → 2.46 | 30.7 → 22.7 |
| `B(150, 5/2)` | 1.22 → 0.90 | 2.66 → 1.96 | 27.4 → 20.2 |
| `B(−7/3, 5/2)` | 1.90 → 1.27 | 4.24 → 2.85 | 32.7 → 24.2 |
| `B(1/3, −7/3)` | 2.05 → 1.39 | 4.58 → 3.02 | 34.4 → 25.6 |
| `B(−1/3, −7/3)` | 4.49 → 1.67 | 5.06 → 3.51 | 36.5 → 27.0 |
| `B(1/3, 3)` | (1.4) → 0.005 | (3.4) → 0.007 | (31) → 0.035 |
| `B(1/3, 50)` | (1.4) → 0.037 | (3.4) → 0.12 | (31) → 1.65 |
| `B(40, 50)` | (1.2) → 0.019 | (2.7) → 0.018 | (27) → 0.021 |

* **The bracket was rebuilt in the logarithm** (`lnAbsBetaCore`, `lnGammaPiece`).  Each of
  the three arguments contributes a piece `ln |Γ(v)| = t + ½ ln q`: `t` the Stirling value at
  the shifted argument (minus it, at the shifted `1 − v`, for `v < 0`), `q = 2π/P²` or
  `π P²/(2 sin² πv)` with the rising product `P`.  Then
  `ln |B| = t_a + t_b − t_s + ½ ln (q_a q_b / q_s)`: **one logarithm** for all constants,
  products and sines (was two per argument), **one table of tangent numbers**
  (`stirlingEnclWith` takes it as an argument; `stirlingEnclWith_eq` is `rfl`), `π` once, and
  **one exponential** also when an argument is negative (was three, of three separate
  `Γ` enclosures).  `gammaOfEncl` is gone.  The enclosure of `ln |B|` with the sign of `B` is
  now a function of its own: the `ln` Beta function is a driver away.
* **`B(a, n)` for a positive integer `n ≤ 64`** and a short `a` (`betaSmallInt?`,
  `betaIntModerate`: precision plus exponent size at most `2p + 1024`): with `a = N/D`,
  `(n−1)! Dⁿ / ∏_{j<n} (N + jD)` — the product on integers (`risingInt`), then one correctly
  rounded division of two exact floats.  Two earlier versions, for the record: the product
  on `AzRat` (a gcd per factor) took 16 ms at 1000 bits for `n = 50`, slower than the
  enclosure path it replaces; integers with one final `AzRat` quotient still 17 ms (one gcd of
  two 50000-bit numbers, one of them a factorial times a power of two); the float division
  1.65 ms.  The value is exact, so the rounding is certain where the loop could not decide (a
  quotient that is a float).
* The 4.5 ms of `B(−1/3, −7/3)` at 53 bits in the first timing did not reappear (1.7 ms in line
  with the others); it was not reproduced before the rewrite, so its cause stays unknown.
* Still open: the tiny-argument path; `AzRat` arguments; the `ln |B|` driver.

### 5a. The Beta function of two rationals (DONE 2026-11-18, fuel-based, TIMED)

User request.  `betaRatPrecRound a b p mode`, `betaRat a b p` (`AzBigExpFloat/BetaRat.lean`,
`Equiv/BetaRat.lean`, `Tests/BetaRat.lean`).

* The bracket was made generic first: `lnAbsBetaEncl A B S ea eb es Fa Fb Fs w ws` takes the
  three arguments as enclosure functions of the working precision and the three distances to
  an integer as functions of theirs (`lnAbsBetaEncl_spec`, `betaEnclOf_spec`); the float
  function is the instance with point enclosures and `Encl.add` for the sum
  (`lnAbsBetaCore`), the rational one the instance with `lnGammaRatEncl` of `a`, `b` and of
  the exact rational `a + b`, and `gammaRatFrac` (the nearest integer by `AzRat.round`).
* Special values as for floats; **the exact zero is one test on the reduced sum** (`den = 1`
  and `num = 0` or negative; `nonpos_int_iff`).
* Exact values: a positive integer `b ≤ 64` (`b = 1` included) with an `a` whose numerator and
  denominator have at most `2p + 1024` bits together — `betaIntQuot N D n`, factored out of
  the float function (`betaIntQuot_eq`): the integer product and one correctly rounded float
  division, for any denominator `D`.
* **Contract**: `betaRatPrecRound_eq_or`.
* Timings (`az_float_families family:misc`, ms at 53 / 200 / 1000 bits): `B(1/3, 5/2)`
  1.06 / 2.53 / 24.2; `B(150, 5/2)` 0.89 / 2.13 / 22.5; `B(−7/3, 5/2)` 1.28 / 2.83 / 25.9;
  `B(−1/3, −7/3)` 1.65 / 3.54 / 28.0 — the float function's; `B(1/3, 50)` and `B(40, 50)`
  0.017 / 0.017 / 0.020 (exact; the rational `1/3` stays short, where the float `1/3` grows
  with the precision); `B(1/3, −7/3) = 0` in 1 µs.
* Tests: closed forms (`B(1/3, 2/3) = 2π/√3`, …), the exact rationals (`B(1/3, 2) = 9/4`,
  `B(−1/2, 2) = −4`), zeros, poles, symmetry, agreement with the float function.

### 5a′. `B`, `ln |B|`, `ln B` of a float and a rational (DONE 2026-11-20, UNTIMED)

User request: "we have … the beta function for two AzBigExpFloat arguments and two AzRat arguments,
but not for one AzBigExpFloat and one AzRat.  Could you add those, along with lnBeta and lnAbsBeta
versions?"

* **Names** (`AzBigExpFloat/BetaFloatRat.lean`): `betaFloatRatPrecRound a b p mode`,
  `betaFloatRat a b p`; `lnAbsBetaFloatRatPrecRound` (value, comparison, sign of `B`),
  `lnAbsBetaFloatRat`; `lnBetaFloatRatPrecRound`, `lnBetaFloatRat`; each with a `…Fuel`
  variant.  `a : AzBigExpFloat`, `b : AzRat`; `B` is symmetric, so there is one order.
* **How.**  A finite float is a rational, exactly (`toAzRat?`), so the functions are those of
  two rationals at that rational, and the three cases not finite are added (`NaN`; `−∞ ↦ NaN`;
  `B(+∞, b) = 0` for `b > 0`, with `ln |B| = ln B = −∞`).  Everything of the rational
  functions carries over: the exact zeros (`a + b` is formed exactly), `B(a, n)` and `B(n, b)`
  by one division, and **no fuel where `betaRatSpecial` holds** — e.g. a half-integer float
  with a rational of denominator `3` or `6` (Chudnovsky).  Rounding `b` to a float and
  calling `betaPrecRound` would compute `B` of another number.
* **Specification** (`Equiv/BetaFloatRat.lean`): `ZivSpec.floatRat` transfers a `ZivSpec` of a
  function of two rationals to the function of a float and a rational (`hsome`/`hnone` forms,
  so it serves the `.1` of `ln |B|` too); `ZivSpec.mono`.  `betaFloatRatPrecRoundFuel_zivSpec`
  (value `a.toVal.bind fun x => Spec.beta x b`; `D`: the special values in terms of the value
  of `a`; `N`: `betaRatSpecial` at the rational), `lnAbsBetaFloatRatPrecRoundFuel_zivSpec`,
  `lnAbsBetaFloatRatPrecRoundFuel_sign`, `lnBetaFloatRatPrecRoundFuel_zivSpec`, the `…_eq_or`
  corollaries.
* **Limitation, deliberate.**  The rational of `a` has as many bits as the exponent is far
  from the significand: `2^(−10⁵)` is fine (tested at `2^(−3·10⁶)` in the interpreter), an
  `a` below `2^(−10⁸)` is slow, where `betaPrecRound` of two floats is not.  (For a large `a`
  every Beta function needs the bits of the exponent anyway.)  The remedy would be a bracket
  on mixed enclosures — `betaEnclOf` takes them; what is missing is the fractional part of the
  sum `a + b` on enclosures with its convergence (`betaSumFrac`/`betaSumSin_conv` for a float
  and a rational) and the three drivers; not done.
* Tests `Tests/BetaFloatRat.lean`: special values, exact values, signs, a tiny float,
  agreement with the float functions at six pairs where `b` is a float (two precisions, three
  modes, all three functions) and with the rational functions at four pairs.
* Benchmark rows `betaFloatRat x 5/2` (same values as `beta x 5/2`: the cost of the rational
  route), `betaFloatRat x 1/3`, `lnAbsBetaFloatRat x 5/2`, `lnBetaFloatRat x 5/2` in
  `az_float_families family:misc`.
  TIMED 2026-11-23 (ms at 53 / 200 / 1000 / 4000 bits): `betaFloatRat x 5/2` at `1/3`
  1.01 / 2.42 / 22.2 / 474 (`beta`: 1.04 / 2.43 / 21.6 / 470; `betaRat`: 0.95 / 2.40 / 22.4 /
  472), at `150` 0.84 / 1.92 / 20.5 / 463 (`beta`: 0.89 / 1.88 / 19.1 / 437);
  `lnAbsBetaFloatRat` 0.92 / 2.22 / 21.8 / 470.  The rational route costs what `betaRat`
  costs, at most 6 % above the float bracket.

### Perf 17. Wright `ω`: very negative arguments (DONE 2026-11-18, measured)

Suggestion from the port to Malachite, passed on by the user.  There the fallback
(`lambertBracket`) was taken in 4910 of 1.6 million bracket evaluations, all for very negative
arguments (shortest: `q = −316990021309512686572654174207/15` at `p = 1`): `ω(x) ≈ eˣ` is so
small that the residual `n + ln n − x` resolves a candidate only at a working precision of the
order of the *exponent* of `eˣ`, while `omegaWork` adds its bit length.

* **Bounds** (`WrightOmega.bounds_of_nonpos`): for `x ≤ 0`, with `E = eˣ`,
  `E − E² ≤ ω ≤ E − E² + 2E³`.  From `ω e^ω = E`: `1 − ω ≤ e^(−ω)` gives the lower bound;
  `1 + ω ≤ e^ω` gives `ω ≤ E − ω²`, and `ω ≥ E − E² ≥ 0` then `ω ≤ E − (E − E²)²`.  (The
  suggestion had `3/2 E³` from `e^(−ω) < 1 − ω + ω²/2`, rounded up to `2`; this route needs
  the first-order inequality only.)
* **Bracket** (`omegaNegEncl`): `[⌊E₁ − ⌈E₂²⌉⌋, ⌈⌈E₂ − ⌊E₁²⌋⌉ + 2⌈E₂³⌉⌉]` on an enclosure
  `[E₁, E₂]` of `eˣ` at `max(64, w + 16)` bits, taken when the upper 64-bit rounding of `x` is
  at most `−(⌊7(w+8)/20⌋ + 1)` (`omegaNegTest`: then `e^(2x) < 2^(−w−8)`), before any
  candidate.
* **Termination** without a width estimate: the width bound `wrightEps` is the old one or, at
  the levels where the test holds, *the width of the bracket itself* (`omegaNegWidth`); for a
  fixed `x` the test fails from some level on (`exists_omegaNegTest_false`), so that term is
  eventually `0` and the bound still tends to zero (`tendsto_wrightEps`).  The old bracket is
  `wrightBracketMain`.
* **One exponential, not two**: `expAt`, `expRatAt` were the `Floor` and the `Ceiling`
  rounding of `eˣ` — two full evaluations.  They are now `enclOfFloor`: the rounding down at
  `P + 2` bits and `⌈lo (1 + 2^(−P))⌉`, of relative width below `4 · 2^(−P)`
  (`enclOfFloor_spec`), which is what `XEncl` asks.
* Timings (ms at 53 / 200 / 1000 bits; `exp(−1000)` 0.146 / 0.252 / 0.840): `ω(−1000)`
  0.48 → 0.22, 0.69 → 0.34, 1.69 → 0.93; the other rows unchanged (`ω(−10)` is not negative
  enough at these levels and keeps the candidate path, 0.34 / 0.57 / 1.66).  The example
  from Malachite and four more very negative arguments are tests (equal to the rounding of
  `e^q` in the same mode).
* **The oracle item of the same message** (done at the user's request, in
  `Azurite/Oracle/AzBigExpFloat.lean`, left unstaged with the user's own edits there):
  `wrightOmegaInput` replaces a float `x ≤ −2³¹` (negative, exponent at least `32`) by `−2³¹`,
  and `wrightOmegaRatInput` a rational `q ≤ −2³¹` by `−(2³¹ + 2⁻⁷)` — the pattern of
  `expInput` and `ratExpInput`: `0 < ω(x) < eˣ < 2^(−2³¹)` is far below half of Malachite's
  smallest positive value, so every such `x` underflows the same way in every mode.  Checked
  here on `−2^(2³⁰−4)` and `−(10⁴⁰+1)/3`: zero under `Nearest`, `Floor`, `Down`, the smallest
  positive value under `Ceiling`, `Up`, in well under a second.  The Malachite demo itself
  (`demo_float_wright_omega_extreme_debug`) was not run from here.

### 5b. `ln |B(a, b)|` with the sign of `B` (DONE 2026-11-18, fuel-based, TIMED)

User request.  `lnAbsBetaPrecRound a b p mode : (AzBigExpFloat × Ordering) × Bool`, `lnAbsBeta a b`
(`AzBigExpFloat/LnBeta.lean`); `lnAbsBetaRatPrecRound`, `lnAbsBetaRat` for two `AzRat`s
(`AzBigExpFloat/LnBetaRat.lean`); `Equiv` and `Tests` for each.  The shape is that of
`lnAbsGammaPrecRound`.

* **A driver on the existing core.**  `lnAbsBetaCore` / `lnAbsBetaEncl` (Perf 16, 5a) already
  give an enclosure of `ln |B|` and the sign of `B`; `betaCore` is its exponential.  The new
  loop `lnAbsLoop core p mode fuel w` rounds the enclosure of a level when it can and returns
  the sign *of that level* with it (`lnAbsStep`), so value and sign come from one evaluation.
* **Special values through the logarithm of `Spec.beta`**:
  `Spec.lnAbsBeta a b = (Spec.beta a b).map Spec.lnAbsE`, `lnAbsE` being `ln |·|` with `+∞` at
  `±∞` and `−∞` at `0`.  So `NaN` where `B` is, `+∞` at a zero argument, and **`−∞` where
  `B = 0`**: `B(+∞, b)` for `b > 0`, and `a + b` a non-positive integer (`sumIsNonposInt`, or
  the reduced sum for rationals).
* **Exact case**: `ln |B(a, 1)| = −ln |a|` by `lnPrecRound` / `lnRatPrecRound` in the negated
  mode (`negLnAbs`, `negLnAbsRat`) — fuel-free there, and exactly `0` at `a = 1`, where the
  loop could not decide.
* **Contract**: `lnAbsBetaPrecRound_eq_or` (`= liftVal₂ Spec.lnAbsBeta`, or `(nan, .eq)`), and
  `lnAbsBetaPrecRound_sign`: whenever the value is not `NaN`, at finite arguments where `B` is
  finite and nonzero, the sign component is the sign of `Γ(a)Γ(b)/Γ(a + b)`.  Both from one
  statement, `lnAbsBetaReal_main` ("`NaN`, or value and sign").  The sign is *not* claimed when
  the fuel runs out — an unconditional sign would need the parity of `⌊a + b⌋` without the
  exact sum.  Same two theorems for rationals.
* Timings (`az_float_families family:misc`, ms at 53 / 200 / 1000 bits): `ln |B(1/3, 5/2)|`
  0.93 / 2.30 / 22.6; `(150, 5/2)` 0.81 / 1.79 / 20.7; `(−7/3, 5/2)` 1.19 / 2.68 / 23.8 —
  `B` minus its exponential; `ln |B(1/3, 1)|` 0.094 / 0.154 / 0.61 (one logarithm); rationals
  the same.
* **Known cost, inherent to the formula**: for a large `a` and a small `b`,
  `ln B ≈ ln Γ(b) − b ln a` is small while `ln Γ(a)` and `ln Γ(a + b)` are of the order
  `a ln a`: the three pieces are taken with `betaBits ≈ lg a` more bits.
  `ln B(3·2^100, 5/2)`: 1.5 / 2.1 / 13 ms; `3·2^1000`: 11.7 / 15.2 / 67 ms; `3·2^10000`:
  3.3 s at 53 bits.  The same holds for `B` itself.  The remedy is the asymptotic expansion
  of the ratio `Γ(a)/Γ(a + b)` (DLMF 5.11.13), not started.
* **Without the absolute value** (user request, same day): `lnBetaPrecRound a b p mode`,
  `lnBeta a b`, `lnBetaRatPrecRound`, `lnBetaRat` — the first component of the function above
  when its sign is `true`, `(nan, .eq)` otherwise.  `Spec.lnBeta a b = (Spec.beta a b).bind
  Spec.log`: `NaN` where `B < 0`, `−∞` where `B = 0`, `+∞` where `B = +∞`.  So `ln B` is
  defined at negative arguments where `B > 0` (`ln B(−3/2, 5/2) = ln π`), unlike
  `lnGammaPrecRound`, which is `NaN` for every `x < 0`.  `lnBetaPrecRound_eq_or`,
  `lnBetaRatPrecRound_eq_or`, from `Spec.lnAbsBeta_eq_lnBeta` (the two specifications agree
  where `B` is not a negative real) and `Spec.beta_neg_cases` with the sign theorem.
* Tests: `ln B(1/2, 1/2) = ln π`, `ln B(2, 3) = −ln 12`, `ln B(10¹⁰, 10¹⁰) ≈ −1.386·10¹⁰`
  (where `B` has a ten-digit exponent), the exact case, signs at negative arguments, the
  special values, and agreement with `ln` of `betaPrecRound` at 300 bits.

### 5c. Pochhammer's symbol `(x)ₙ` for a float `x` (DONE 2026-11-18, fuel-based, TIMED)

User request.  `pochhammerPrecRound x n p mode`, `pochhammer x n` (`AzBigExpFloat/Pochhammer.lean`,
`Equiv/Pochhammer.lean`, `Tests/Pochhammer.lean`), `n : Nat`.

* **Specification**: Mathlib's `(ascPochhammer ℝ n).eval x`, as in `Texts/DLMF/Chapter5/Section2`
  (`Spec.pochhammer n`, `ascPochhammer_eval_eq_prod`).  A polynomial: no poles.  `(x)₀ = 1`
  for every `x` but `NaN`, the infinities included; for `n ≥ 1`, `(+∞)ₙ = +∞`,
  `(−∞)ₙ = (−1)ⁿ∞`; **`0` exactly when a factor vanishes** (`pochHasZero`: `x` an integer with
  `−n < x ≤ 0`).
* **Exact path** (`pochExact?`), `n ≤ 128` and a short `x = N/D`: `∏ (N + jD) / Dⁿ` by one
  correctly rounded division of exact floats — `risingInt` again.
* **The loop** (`pochCore`), at a cost independent of `n`.  With `k = pochSplit x n` negative
  factors, `(x)ₙ = (−1)^k (1 − x − k)_k (x + k)_{n−k}` — an identity for *every* `k ≤ n`
  (`prod_add_eq_split`), so nothing has to be proven about `k`: the two rising factorials are
  taken as `Γ(y + m)/Γ(y)` only if their arguments come out positive, which the pieces test.
  Each ratio is `exp (St(y+m) − St(y)) · P(y)/P(y+m)` (`lnGammaDiff`, on `stirlingShifted`):
  the constants `½ ln 2π` cancel, the rising products of the shifts enter as a quotient and
  not through a logarithm, and one exponential serves both ratios.  No reflection formula
  and no sine even for negative `x`.
* **Contract**: `pochhammerPrecRound_eq_or`.  The value is a dyadic rational; where it is a
  float of the target precision the loop cannot round it, and the exact path takes those
  cases only up to `n = 128` (beyond, a `p`-bit value would need `x (x+1) ⋯` to lose almost
  all its bits to powers of two).
* Timings (`az_float_families family:misc`, ms at 53 / 200 / 1000 bits; `ln Γ(1/3)` 0.39 /
  1.00 / 9.5): `(1/3)₁₀` 0.009 / 0.014 / 0.10 and `(1/3)₁₀₀` 0.083 / 0.37 / 5.5 (exact; the
  float `1/3` has `max(p, 64)` bits); `(1/3)₂₀₀` 0.59 / 1.45 / 15.3 and `(1/3)_{10⁶}` 0.62 /
  1.43 / 11.2 (one ratio: 1.5 `ln Γ`); `(−301/3)₂₀₀`, straddling zero, 1.08 / 2.49 / 28.5
  (two ratios); `(−901/3)₂₀₀`, all factors negative, 0.51 / 1.16 / 13.8.
* Tests: the loop against exact factorials — `(1)ₙ = n!` for `n = 200, 1000, 20000`,
  `(1/2)ₙ = (2n)!/(4ⁿ n!)` for `n = 200, 3000`, `(−250)₂₀₀ = 250!/50!` and `(−250)₂₀₁` — in
  several modes; `n = 128` / `129` across the bound; the exact zeros; special values.
* Open: `AzRat` argument; the generalized symbol `Γ(x + y)/Γ(x)` for a non-integer `y`; the
  falling factorial.

### 5d. Pochhammer's symbol `(q)ₙ` for an `AzRat` `q` (DONE 2026-11-18, fuel-based, TIMED)

User request.  `pochhammerRatPrecRound q n p mode`, `pochhammerRat q n p`
(`AzBigExpFloat/PochhammerRat.lean`, `Equiv/PochhammerRat.lean`, `Tests/PochhammerRat.lean`).

* The loop of 5c was made generic for this: `pochCoreOf X k n bits w` takes the argument as a
  family of enclosures and the split `k` as a parameter (`pochCoreOf_spec`, for any `k ≤ n`);
  the float `pochCore` and the rational `pochRatCore` (on `lnGammaRatEncl`, split
  `pochRatSplit`) are its two instances.  The exact quotient is shared too (`pochIntQuot`,
  `pochIntQuot_eq`).
* `(q)₀ = 1`; `0` exactly when `q` is an integer with `−n < q ≤ 0` (`pochRatHasZero`, on the
  reduced fraction).
* Exact path (`pochRatExact?`): `n ≤ 128` and numerator and denominator of at most
  `2p + 1024` bits together — the value is the rational `∏ (N + jD)/Dⁿ`, for any denominator.
* Contract: `pochhammerRatPrecRound_eq_or` against the same `Spec.pochhammer n`.  The value is
  rational, so above `n = 128` a value that is exactly a `p`-bit float (or a boundary) would
  exhaust the fuel; that needs `Dⁿ` to cancel against the numerator, impossible for a reduced
  non-dyadic `q` (`D` has an odd prime not dividing any `N + jD`), and for dyadic `q` as in 5c.
  Not proven.
* Tests: the loop against the product in exact `AzRat` arithmetic (`n = 129 … 400`, all sign
  patterns, several modes), agreement with the float function on dyadic arguments.
* Timings (`az_float_families family:misc`, ms at 53 / 200 / 1000 bits): exact path
  `(1/3)₁₀` 0.005 / 0.005 / 0.004, `(1/3)₁₀₀` 0.024 / 0.024 / 0.027 (independent of `p`, and
  3–200× below the float function, whose argument `1/3` carries `max(p, 64)` bits); the loop
  as for floats: `(1/3)₂₀₀` 0.59 / 1.40 / 15.1, `(−301/3)₂₀₀` 1.08 / 2.47 / 28.1,
  `(1/3)_{10⁶}` 0.63 / 1.41 / 11.2.
* Open (tuning; done in Perf 18): the bound `n ≤ 128` of the exact path is too cautious for a short `q` —
  `(1/3)₂₀₀` would cost ≈ 0.06 ms exactly against 0.59 ms in the loop.  A bound on the size of
  the product (`n · bits`) would move the crossover to where it belongs.

### Timings of the Γ family not taken before (2026-11-18)

`az_float_families family:misc`, ms at 53 / 200 / 1000 bits.

| function | argument | 53 | 200 | 1000 |
|---|---|---|---|---|
| `lnGammaRat` | 1/3 | 0.40 | 1.01 | 9.4 |
| `lnAbsGamma` | 1/3 | 0.39 | 0.99 | 9.2 |
| `lnAbsGamma` | −7/3 | 0.70 | 1.51 | 11.2 |
| `lnAbsGamma` | −301/3 | 0.58 | 1.14 | 10.3 |
| `gamma` | 1/3 | 0.53 | 1.25 | 10.3 |
| `gamma` | 301/3 | 0.44 | 1.03 | 9.8 |
| `gamma` | −7/3 | 0.76 | 1.65 | 11.5 |
| `gamma` | 150 | 0.43 | 0.012 | 0.011 |
| `lnBeta x 5/2` | 1/3 | 0.91 | 2.24 | 21.7 |
| `lnBetaRat q 5/2` | 1/3 | 0.90 | 2.26 | 22.5 |

The rational variants agree with the float ones within noise.  **Anomaly**: `Γ(150)` takes
0.43 ms at 53 bits and 0.012 ms at 200 — the exact factorial path is refused at low precision
and the loop runs instead.  Fixed in Perf 18.

### Perf 18. Exact paths chosen by cost: `Γ(n)` and `(x)ₙ` (2026-11-18)

Both exact paths were bounded by what termination needs, not by what is cheap.

* **`Γ(n)`, `1/Γ(n)`** (float and rational): the factorial was taken for `n ≤ p + 65` — the
  least bound that keeps rounding boundaries away from the loop.  Measured: `n!` rounded
  costs 0.010 ms at `n = 150`, 0.07 at 1000, 0.32 at 3000, 2.7 at 10000, 17.7 at 30000,
  independent of `p`; the loop 0.39 / 0.7–0.8 / 4–9 ms at 53 / 200 / 1000 bits.  New bound
  `gammaIntBound p = 8p + 2048`.  `Γ(150)` at 53 bits: 0.43 → 0.015 ms (29×).
* **`(x)ₙ`**: the exact product was taken for `n ≤ 128`.  Measured cost of `pochIntQuot`:
  ≈ `10⁻⁶ (n ℓ)²` ms, `ℓ` the limbs of a factor (`1/3`: 0.052 ms at `n = 200`, 0.46 at 800,
  6.2 at 3200; a 118-bit fraction 0.23 / 2.9 / 45; the float `1/3` at 1000 bits 20 ms at
  `n = 200`).  New extra test `pochExactCheap B n p`: `n ((B + lg n)/64 + 1) ≤ 2p + 512`,
  with `B` the bits of numerator and denominator; the old test is kept as an alternative.
  `pochhammerRat (1/3)₂₀₀`: 0.59 / 1.40 / 15.1 → 0.055 / 0.055 / 0.057 ms (11–260×);
  `(−301/3)₂₀₀`: 1.08 → 0.054.  Float `(1/3)₂₀₀` (130-bit fraction at 53 bits): 0.59 → 0.26;
  at 200 bits 1.39 → 1.25; at 1000 bits the loop stays (15.2).
* No proof depended on either bound.  Tests of the loop moved to larger `n`
  (`(−1001/2)₁₀₀₀` against double factorials, rational `n = 1000` against exact products).
* Left: `risingInt` multiplies one factor at a time (quadratic); a balanced product would
  push the crossover further for long products.  Done in Perf 19.

### Perf 19. Balanced rising product (2026-11-18)

User request.  `risingInt N D n` is now `AzInt.product` (the balanced tree of pairwise
products) of the list of factors; only `toInt_risingInt` had to be reproven, and `B(a, n)`
(`betaIntQuot`) and `(x)ₙ` (`pochIntQuot`) both use it.

* `pochIntQuot`, ms, before → after: `1/3`, `n = 800` 0.46 → 0.19, `n = 3200` 6.2 → 1.26;
  a 118-bit fraction, `n = 800` 2.9 → 1.75, `n = 3200` 45 → 17.5; the float `1/3` at 1000
  bits, `n = 200` 20.4 → 13.8.  What remains is mostly the division of the two long exact
  floats, which grows like `(n ℓ)^{3/2}`.
* Cost model refitted: ≈ `3·10⁻⁵ (n ℓ)^{3/2}` ms; `pochExactCheap` now tests
  `n ℓ ≤ 3p + 512` (was `2p + 512`).
* `pochhammerRat` after: `(1/3)₂₀₀` ≈ 0.05, `(1/3)₆₀₀` 0.17 / 0.14 / 0.15,
  `(−901/3)₆₀₀` 0.14 (the loop would take 0.6–1.1 / 1.4–2.5 / 15–28).  Float
  `(−301/3)₂₀₀` at 1000 bits 28.6 → 16.4 (now exact).
* Possible next step: divide truncated operands with an error bound instead of the full
  exact floats — no longer a one-line proof.

### 5e. The factorial as a float (DONE 2026-11-18, fuel-based above the bound, TIMED)

User request.  `factorialPrecRound (n : AzNat) p mode`, `factorial n p`
(`AzBigExpFloat/Factorial.lean`, `Equiv/Factorial.lean`, `Tests/Factorial.lean`).

* `n ≤ gammaIntBound p = 8p + 2048`: the exact `AzNat.factorial`, rounded once.
* Beyond: `gammaPrecRound` at the exact float `n + 1`.
* Contract `factorialPrecRound_eq_or`: the correct rounding of `n.toNat !`, or `(nan, .eq)`.
* Timings (ms at 53 / 200 / 1000 bits): `20!` 0.003; `150!` 0.011; `2000!` 0.18 (exact);
  `100000!` 0.42 / 0.73 / 3.4; `(10¹⁸)!` 0.49 / 0.74 / 2.8.
* Tests: the loop against the exact factorial at `n = 2473 … 20000`; both sides of the bound.



### 5f. The falling factorial (DONE 2026-11-18, fuel-based)

User request.  `fallingFactorialPrecRound x n p mode`, `fallingFactorial x n` for a float,
`fallingFactorialRatPrecRound q n p mode`, `fallingFactorialRat q n p` for an `AzRat`
(`AzBigExpFloat/FallingFactorial.lean`, `Equiv/FallingFactorial.lean`,
`Tests/FallingFactorial.lean`).

* `x (x − 1) ⋯ (x − n + 1) = (−1)ⁿ (−x)ₙ`: Pochhammer's symbol at `−x` for an even `n`, its
  negation in the opposite rounding mode for an odd `n` (`negResult`, `roundVal_neg`).
  Nothing new is computed: the exact zero (`x` an integer with `0 ≤ x < n`), the exact path
  and the loop are those of 5c/5d.
* Specification: Mathlib's `(descPochhammer ℝ n).eval x` (`Spec.fallingFactorial n`); `1` for
  `n = 0`, `+∞` at `+∞`, `(−1)ⁿ ∞` at `−∞`.  `fallingFactorialPrecRound_eq_or`,
  `fallingFactorialRatPrecRound_eq_or` (originally through `falling_of_rising`; since
  2026-11-19 through `ZivSpec.reflect`, item 15 of the second round below).
* Tests: against exact rational products for even and odd `n` in the directed modes, the
  reflection `= (x − n + 1)ₙ`, agreement of the float and rational functions.
* Cost: that of Pochhammer's symbol (benchmark rows `fallingFactorial…` in `family:misc`).

### 5g. The generalized Pochhammer symbol `Γ(x + y)/Γ(x)` (DONE 2026-11-18, fuel-based, TIMED)

User request.  `genPochhammerPrecRound x y p mode`, `genPochhammer x y` for floats
(`AzBigExpFloat/GenPochhammer.lean`, `Equiv/GenPochhammer.lean`, `Tests/GenPochhammer.lean`).

* **Specification** `Spec.genPochhammerReal x y` — the quotient continued to the poles of
  `Γ(x)` wherever it has a limit:
  * integer `y ≥ 0`: the polynomial `x (x + 1) ⋯ (x + y − 1)`;
  * integer `y < 0`: `1/((x + y) ⋯ (x − 1))`, undefined (`NaN`) at `x = 1, …, −y`;
  * otherwise `Γ(x + y)/Γ(x)`: `0` at `x = 0, −1, …`, undefined at `x + y = 0, −1, …`.
  `Spec.genPochhammerReal_eq_of_not_pole`: off the poles of both it is `Γ(x + y)/Γ(x)`.
  Infinite arguments: `NaN`.  The pole `x + y = 0` is `NaN` (the sign of the infinity
  depends on `Γ(x)`), unlike `Γ(0) = +∞` and `B(0, b) = +∞`.  Both conventions **confirmed
  by the user** (2026-11-18).
* **Integer `y ≥ 0`**: `pochRealFuel` (5c).  **Integer `y < 0`**: `genPochNegIntFuel` — the exact
  quotient `Dⁿ/∏ (N − nD + jD)` under the conditions of `pochExact?`, else the reciprocal of
  the `pochCoreOf` enclosure of `(x − n)ₙ` (`recipPochCore`).
* **Other `y`**: Ziv's loop with fuel on `genPochCore` = `gammaQuotEnclOf`, generic over
  enclosures like `betaEnclOf`: two `lnGammaPiece`s (Stirling + reflection), one table of
  tangent numbers, one `π`, one logarithm `½ ln (q_s/q_x)`, one exponential.
* Contract: `genPochhammerPrecRound_eq_or`.
* Tests: against `Γ(1 + y)` and `Γ(2 + y)` by `gammaPrecRound` (an independent loop), against
  `pochhammerPrecRound`, all sign patterns, zeros and poles.
* Known weakness: a large `x` with a small `y` — the two `ln Γ` cancel (`Γ(10¹⁰ + ½)/Γ(10¹⁰)`
  is fine; `x = 3·2¹⁰⁰⁰` pays 1000 bits).  Remedy as for Beta: DLMF 5.11.13.
* Timings (`az_float_families family:misc`, ms at 53 / 200 / 1000 bits; `Γ(1/3)` 0.53 / 1.20 /
  9.9, `B(1/3, 5/2)` 1.03 / 2.40 / 22.4): `(1/3)_{5/2}` 0.79 / 1.83 / 16.7; `(150)_{5/2}`
  0.59 / 1.21 / 14.0; `(−7/3)_{5/2}` 1.01 / 2.16 / 18.1; `(−1/3)_{−7/3}` 1.14 / 2.45 / 19.1;
  `(3·2¹⁰⁰)_{5/2}` 0.64 / 0.98 / 3.4; integer `y = −200`: 0.20 / 1.07 / 13.5 (the exact
  quotient).  So ≈ 1.5 `Γ`, three quarters of a Beta.
* Also timed: `fallingFactorial x 201` 0.20 / 1.03 / 13.4 (float `1/3`),
  `fallingFactorialRat q 201` 0.04 at every precision, `q 10⁶+1` 1.2 / 3.0 / 23.9 (two
  ratios: `−1/3` has one negative factor) — the costs of Pochhammer's symbol, as expected.
* `AzRat` arguments: 5h.

### 5h. The generalized Pochhammer symbol of two rationals (DONE 2026-11-18, fuel-based, TIMED)

User request.  `genPochhammerRatPrecRound x y p mode`, `genPochhammerRat x y p`
(`AzBigExpFloat/GenPochhammerRat.lean`, `Equiv/GenPochhammerRat.lean`,
`Tests/GenPochhammerRat.lean`).  The cases and the specification (`Spec.genPochhammerReal`) of
5g; the tests on the arguments are those of the reduced fractions (`y.den = 1`, …), the sums
`x + y` and `x − n` are formed exactly, and the cores are the generic ones:
`pochhammerRatPrecRound` for an integer `y ≥ 0`; `recipPochIntQuot` or `recipPochCoreOf`
(factored out of the float `recipPochCore` for this) for an integer `y < 0`;
`gammaQuotEnclOf` on `lnGammaRatEncl`/`gammaRatFrac` otherwise.
`genPochhammerRatPrecRound_eq_or`.  Tests: against `gammaRatPrecRound` (`x = 1, 2`),
`pochhammerRatPrecRound`, exact rational products for negative integer `y` up to
`n = 1001`, and the float function on dyadic arguments.

Timings (`az_float_families family:misc`, ms at 53 / 200 / 1000 bits; `gammaRat 1/3` 0.52 /
1.22 / 10.2): `(1/3)_{5/2}` 0.84 / 1.89 / 17.1; `(150)_{5/2}` 0.58 / 1.24 / 15.1;
`(−7/3)_{5/2}` 0.98 / 2.15 / 18.1; `(−1/3)_{−7/3}` 1.13 / 2.50 / 19.3 — the float figures
within noise.  Integer `y = −200`: 0.042 / 0.042 / 0.048 (exact quotient of short integers;
the float function, whose `1/3` has `max(p, 64)` bits, takes 0.21 / 1.09 / 13.7).  The row
`(1/3)_{−7/3}` is the pole `x + y = −2`: 0.002.


### 6. The polygamma functions `ψ⁽ⁿ⁾(x)` (DONE 2026-11-18, fuel-based, TIMED)

User request ("Should trigamma have a separate implementation or no?" — no: one algorithm
for every `n ≥ 1`, in which `n` only enters the terms of the series; `trigammaPrecRound`,
`trigamma` are the instance `n = 1`).  `polygammaPrecRound n x p mode`, `polygamma n x`
(`AzBigExpFloat/Polygamma.lean`, `AzBigExpFloat/PolygammaBracket.lean`, their `Equiv/` files,
`Theory/Transcendental/PolygammaStirling.lean`, `Tests/Polygamma.lean`).  `n = 0` is `digamma`.

* **Theory** (`Theory/Transcendental/PolygammaStirling.lean`), on DLMF §5.15 as formalized in
  `Texts/DLMF/Chapter5/Section15*.lean`: `polygammaR n x` (real part of `iteratedDeriv n digamma`),
  `polygamma_ofReal`, the series `hasSum_polygammaR` (5.15.1), the recurrence
  `polygammaR_add_nat` (5.15.5), and **the asymptotic series with a remainder bound**
  `polygammaR_eq_sum_add`: for `x > 0`,
  `(−1)ⁿ⁺¹ ψ⁽ⁿ⁾(x) = (n−1)!/xⁿ + n!/(2xⁿ⁺¹) + ∑_{k<N} (−1)^(k+1) c_k (2k)⋯(2k+n−1)/x^(2k+n) + r`
  with `r` of the sign of the first omitted term and at most it — new: the remainder of
  `polygamma_eq_expansion` rewritten with `B̃_{2N} − B_{2N}` (`polyStirRem_eq`), whose sign is
  constant, as in §5.11(ii) for `ψ`.
* **`x > 0`**: shift `y = x + δ` and the series, `polySumLoop` = `psiSumLoop` with the terms
  multiplied by `(2k)⋯(2k+n−1)` (`AzNat.factorialQuotient`).  The term ratio is
  `(2k+n)(2k+n+1)/(2πy)²`, so the shift target is `2^L (1 + n/(2M)) + 1` (`polyShift`); the
  shift sum `∑ (x+j)^{−n−1}` takes one power and one division a term (`polyShiftSum`).
* **`x < 0`: no reflection formula.**  `polygammaR_reflect`:
  `ψ⁽ⁿ⁾(x) = ψ⁽ⁿ⁾(x+m) + (−1)ⁿ (ψ⁽ⁿ⁾(1−x) − ψ⁽ⁿ⁾(1−x−m))` for every `m : ℕ` — the two finite
  sums of the recurrence at `x` and at `1−x−m` agree up to sign.  With `0 < x + m < 1` it is
  three positive arguments at a cost independent of `|x|`, and no `cot`, no `π`, no
  derivative polynomials of the cotangent (which 5.15.6 would need).
* **Special values** (`Spec.polygamma n`), **confirmed by the user** 2026-11-18: `ψ⁽ⁿ⁾(+∞) = 0`;
  `NaN` at `−∞`; at `0` the limit from the right `(−1)ⁿ⁺¹∞`; at the negative integers `+∞`
  for odd `n` (two-sided limit), `NaN` for even `n`.
* **Contract**: `polygammaPrecRound_eq_or`.
* Tests: `π²/6`, `π²/2`, `−2ζ(3)`, `π⁴/15`, `π²/2 + 4`, `16 − 14ζ(3)`, `−100! ζ(101)`,
  60 digits of `π²/6` and `−2ζ(3)` at 200 bits.
* **Tiny arguments** (`polygammaTiny?`, user request): `(−1)ⁿ⁺¹ ψ⁽ⁿ⁾(x) = n!/xⁿ⁺¹ + t`,
  `0 < t ≤ 2ⁿ⁺² (n+1)!` for `0 < |x| ≤ 1/4` (`polygammaR_near_zero`: `t` is the value at
  `x + 1`, bounded by the first terms of its series); one test of `roundingPossible` on an
  enclosure of `n!/|x|ⁿ⁺¹` (signed, widened upwards by the bound), with the leading term —
  a float when `x = ±2^k` — at the open side; for even `n`, negated mode and negated result.
  Tried when `(n+1)(|e|−2) ≥ p + 74 + lg(n+1)`.  `ψ′(2^(−10⁶))` is immediate.
* **Powers by repeated squaring** (`Encl.powBin`, `IsEnclPos.powBin`): `Encl.pow` multiplies
  `n` times; the shift sum takes one power `n + 1` a term.  `ψ⁽¹⁰⁰⁾(1/3)`: 28 → 4.7 ms.
* Timings (`az_float_families family:misc`, ms at 53 / 200 / 1000 bits; `ψ(1/3)` 0.30 / 0.87 /
  9.5):

  | function | argument | 53 | 200 | 1000 |
  |---|---|---|---|---|
  | `trigamma` | 1/3 | 0.45 | 1.33 | 18.7 |
  | `trigamma` | 150 | 0.12 | 0.48 | 14.8 |
  | `trigamma` | −301/3 | 1.00 | 3.16 | 59.0 |
  | `trigamma` | 1/3·2⁻¹⁰⁰ | 0.008 | 3.44 | 26.0 |
  | `trigamma` | 1/3·2⁻¹⁰⁰⁰ | 0.008 | 0.009 | 0.022 |
  | `polygamma 2` | 1/3 | 0.46 | 1.47 | 31.4 |
  | `polygamma 2` | −301/3 | 1.14 | 3.44 | 60.9 |
  | `polygamma 10` | 1/3 | 0.84 | 2.12 | 34.3 |
  | `polygamma 10` | 150 | 0.16 | 0.59 | 24.3 |
  | `polygamma 10` | −301/3 | 1.81 | 4.73 | 99.0 |
  | `polygamma 10` | −201/2 | 5.47 | 18.4 | 521 |
  | `polygamma 100` | 1/3 | 4.71 | 9.68 | 66.0 |
  | `polygamma 100` | 150 | 0.32 | 0.99 | 49.9 |

  So `ψ′` ≈ 1.5 `ψ` for `x > 0` (2 at 1000 bits: the shift sum has a division a term where
  `ψ` has one for two), and a negative argument ≈ 2.3–3 positive ones.  `1/3·2⁻¹⁰⁰` at 200
  and 1000 bits is tiny but not tiny enough for the test (the loop starts `(n+1)|e|` bits
  higher).  `ψ⁽¹⁰⁾(−201/2)`: for even `n`, `ψ⁽ⁿ⁾` has a zero next to every negative
  half-integer, where `H(x+m)` and `H(1−x−m)` cancel — 35 decimal digits here — and Ziv's
  doublings pay for it.
* Open: (a) the three evaluations for `x < 0` repeat the tangent table and could share the
  shift sums of `x + m` and `1 − x − m`; (b) the shift sum could pair terms as `harmonicLoop`
  does; (c) `AzRat` argument; (d) with trigamma enclosures the zeros of `ψ` (4a) could take
  certified Newton steps; (e) at a near-cancellation the loop could add the lost bits
  instead of doubling.

### Perf 20. Polygamma: one-sided shift sum, short negative path, second evaluation (2026-11-18)

User request ("Let's try the first three follow-ups").  Before/after in ms at 53 / 200 / 1000
bits (`az_float_families family:misc`):

| function | argument | before | after |
|---|---|---|---|
| `trigamma` | 1/3 | 0.45 / 1.33 / 18.7 | 0.34 / 1.04 / 12.5 |
| `trigamma` | 150 | 0.12 / 0.48 / 14.8 | 0.12 / 0.47 / 10.5 |
| `trigamma` | −301/3 | 1.00 / 3.16 / 59.0 | 0.80 / 2.55 / 15.5 |
| `polygamma 2` | 1/3 | 0.46 / 1.47 / 31.4 | 0.35 / 1.12 / 15.4 |
| `polygamma 2` | −301/3 | 1.14 / 3.44 / 60.9 | 0.86 / 2.72 / 15.5 |
| `polygamma 10` | 1/3 | 0.84 / 2.12 / 34.3 | 0.60 / 1.54 / 20.6 |
| `polygamma 10` | −301/3 | 1.81 / 4.73 / 99.0 | 1.31 / 3.59 / 23.6 |
| `polygamma 10` | −201/2 | 5.47 / 18.4 / 521 | 2.98 / 6.81 / 44.0 |
| `polygamma 100` | 1/3 | 4.71 / 9.68 / 66.0 | 2.78 / 5.56 / 38.7 |
| `polygamma 100` | 150 | 0.32 / 0.99 / 49.9 | 0.33 / 0.99 / 29.1 |

1. **Shift sum once, rounded down** (`polyShiftLoop`, `polyShiftSum`, `powUp`), as
   `harmonicEncl` does for `ψ`: each quotient `⌊1/⌈⌈b+j⌉^k⌉⌋` is a lower bound of its term
   and within `(b/a)^k (1+ε)^(5k)/(1−ε)` of it (`poly_single`; `powUpAux_spec`: repeated
   squaring rounded up is within `(1+ε)^(2^(fuel+1)−2) ≤ (1+ε)^(4k)`), so the upper end is
   the upward sum times `⌈⌈b/a⌉^k⌉ (1 + 2^(c−V))` (`shift_factor_le`: Bernoulli).  Half the
   operations.  *Pairing* two terms into one division as `harmonicLoop` does was examined
   and not done: with powers it saves one division out of ten operations a pair.
   Also tried: the shift exponent `L − 1`, `L − 2`, `L + 1` — all slower (the series runs
   out of table and Ziv doubles, or the shift doubles); `L` stays.
2. **Short negative path**: for `m ≤ 2^L` (`m` with `0 < x + m < 1`) the recurrence in
   positive terms, `H(x) = H(x+m) + (−1)ⁿ⁺¹ n! ∑_{j<m} (1−x−m+j)^{−n−1}`
   (`polygammaR_neg_sum`): one evaluation and `m` terms in place of three evaluations.
   Sharing between the three evaluations beyond that is not possible in the shift sums
   (different points); the tangent table is a small part.
3. **Second evaluation where digits cancel** (`enclAccuracy`, `polygammaEnclFor`): if the
   enclosure at level `w` excludes `0` but has fewer than `p + 8` bits, one more evaluation
   at `w + missing + 8` in the same Ziv level, instead of a doubling.  When the enclosure
   contains `0` the missing bits are unknown and the loop doubles as before — the case of
   `ψ⁽¹⁰⁾(−201/2)` at 53 bits, where 2 and 3 above still give 5.5 → 3.0 ms.

### 6a. The polygamma functions of an `AzRat` (DONE 2026-11-18, fuel-based, TIMED)

`polygammaRatPrecRound n q p mode`, `polygammaRat n q p`, `trigammaRatPrecRound`,
`trigammaRat` (`AzBigExpFloat/PolygammaRat.lean`, proofs `Equiv/PolygammaRat.lean`, tests
`Tests/PolygammaRat.lean`).  Spec: `Spec.polygamma n q`, the one of the float function;
contract `polygammaRatPrecRound_eq_or` (correctly rounded, or `NaN` when the fuel runs out).

* **No new analysis.**  `polygammaPosEncl` already takes an enclosure, so `q > 0` enters by
  `lnGammaRatEncl q` at `polyWork n w` bits.  For `q < 0` (`polygammaRatNegEncl`):
  `m = −⌊q⌋`, and `u = q + m`, `1 − u`, `1 − q` are exact rationals rounded once — no
  cancellation next to the poles.  The definition checks the signs of `u` and `1 − u` (two
  comparisons), which spares the proof a lemma on the floor; the identities
  `polygammaR_neg_sum` and `polygammaR_reflect` hold for every `m`.
* **Shared with the float function** (refactored out of it): `polygammaTinyOf` (the one test
  of the tiny path from a positive enclosure of `|x|` and the sign; `polygammaTinyOf_eq`),
  now with `Encl.powBin`, and `enclRefine` (the second evaluation with the missing bits, for
  any family of enclosures by level; `enclRefine_spec`).
* **Special values** as for a float: `(−1)ⁿ⁺¹ ∞` at `0`; at the negative integers `+∞` for an
  odd `n`, `NaN` for an even one; `n = 0` is `digammaRatPrecRound`.
* **Tiny arguments** (`polygammaRatIsTiny`): the exponent `gammaRatExp q` with the condition
  of the float function, and `|q| ≤ 1/4` from the 64-bit roundings (what the proof uses).
* **Timings** (2026-11-18, ms at 53 / 200 / 1000 bits; `family:misc`): the rational function
  costs what the float one does, row by row (within 3 %, one row 10 %).

  | function | `q` | 53 | 200 | 1000 |
  |---|---|---|---|---|
  | `trigammaRat` | `1/3` | 0.354 | 1.07 | 12.7 |
  | `trigammaRat` | `150` | 0.121 | 0.49 | 10.9 |
  | `trigammaRat` | `−301/3` | 0.859 | 2.63 | 16.0 |
  | `trigammaRat` | `−(10¹⁸ + 1)/3` (three arguments) | 0.767 | 2.38 | 31.3 |
  | `polygammaRat 2` | `1/3` | 0.366 | 1.15 | 16.0 |
  | `polygammaRat 10` | `1/3` | 0.625 | 1.57 | 21.7 |
  | `polygammaRat 10` | `−201/2` | 3.05 | 7.02 | 45.7 |
  | `polygammaRat 100` | `1/3` | 2.90 | 5.83 | 40.3 |

### 7. The constants `Γ(1/4)` and `Γ(1/3)` (DONE 2026-11-18, fuel-based)

`gammaOneQuarterPrecRound p mode`, `gammaOneQuarter p`, `gammaOneThirdPrecRound p mode`,
`gammaOneThird p` (`AzBigExpFloat/GammaConstants.lean`, proofs `Equiv/GammaConstants.lean`, tests
`Tests/GammaConstants.lean`, theory `Theory/Transcendental/GammaAGM.lean`).

* **Formulas**, both proven from first principles:

    `Γ(1/4)² = 2π √(2π) / AGM(1, √2)`                        (`gamma_one_quarter_sq`),
    `Γ(1/3)³ = 2 ∛2 π² / AGM(√((√3 + 3/2)/2), √√3)`          (`gamma_one_third_cube`).

* **Theory.**  One substitution serves both: in `B(1/2, b) = ∫₀^∞ t^(−1/2)(1 + t)^(−1/2−b) dt`
  (DLMF 5.12.3, already in `Texts/DLMF/Chapter5/Section12.lean`) put `t = (1 + s²)ⁿ − 1`
  (`integral_comp_powSubst`); `n = 2`, `b = 1/4` gives `4 ∫₀^∞ ds/√((s² + 1)(s² + 2))`, which is
  Gauss's `J(1, √2)`; `n = 3`, `b = 1/6` gives `6 ∫₀^∞ ds/√(s⁴ + 3s² + 3)`.  That quartic is
  `(s² + a²)(s² + b²)` only with complex-conjugate `a`, `b`, but the Landen substitution
  `u = (s − d/s)/2` involves only `ab = d` and `((a + b)/2)² = (d + c)/2`:
  `∫₀^∞ ds/√(s⁴ + 2cs² + d²) = J(√((d + c)/2), √d)` for `d > 0`, `d + c > 0`
  (`integral_quarticKernel`, reusing `landen`, `landen_injOn`, `landen_image` of
  `Texts/BrentZimmermann/Chapter4/EllipticIntegrals.lean`).  The Gamma quotients are reduced by
  reflection (`Γ(3/4)`, `Γ(2/3)`) and duplication (`Γ(1/6) Γ(2/3) = 2^(2/3) √π Γ(1/3)`).
  The cube root of `2` is intrinsic to `Γ(1/3)³` (there is no form with square roots only).
* **Algorithm.**  Enclosure arithmetic at `w + 32` bits: `Encl.sqrt`, `Encl.cbrt`, and
  `Encl.agm` (the interval iteration of `Agm.lean` from two enclosures; its lower end falls back
  to the smaller lower end of the arguments if it is not positive, so it is always a positive
  enclosure — `IsEnclPos.agm`, no `Option`).  `Γ(1/4)`: `√2`, one AGM, `π`, two square roots.
  `Γ(1/3)`: three square roots, one AGM (the arguments `1.2712…`, `1.3160…` agree to 3 %), `π`,
  two cube roots.  Bracket made strict by `lnGammaApproxOf`; Ziv loop with `agmFuel p`.
* **Contract**: `gammaOneQuarterPrecRound_eq_or`, `gammaOneThirdPrecRound_eq_or` — correctly
  rounded, or `NaN` when the fuel runs out.
* **Irrationality** (asked 2026-11-18): **proven 2026-11-19.**  Chudnovsky's theorem (1976) is
  formalized in `Azurite/Chudnovsky` (with Fel'dman's measure of `π` in `Azurite/Feldman`;
  ledger `docs/chudnovsky_plan.md`): `irrational_gamma_of_den` — `Γ(q)` is irrational for every
  rational `q` with denominator `2`, `3`, `4` or `6` — and `Γ(1/4)`, `Γ(1/3)` are not algebraic
  over `ℚ(π)` (`not_algOver_gamma_one_quarter`, `not_algOver_gamma_one_third`).
* **No fuel at the denominators `2, 3, 4, 6`** (done 2026-11-19, "option 2": widths for the
  Stirling bracket, code paths unchanged).  The bracket of `ln Γ` converges
  (`lnGammaBracketEncl_eventually`, `Equiv/LnGammaEventually.lean`, from the per-level width
  `lnGammaBracketEncl_width` in `Equiv/LnGammaWidth.lean`, the width calculus of
  `Equiv/EnclWidth.lean` and the term bound `stirlingTerm_le`), hence the cores of `Γ` and
  `1/Γ` (`gammaCore_conv`, `gammaRatCore_conv`: exponential, reflection formula, sine), hence
  the certificates `gammaApprox_cert` (floats `n/4`, not integers: `gammaSpecial`) and
  `gammaRatApprox_cert` (`AzRat`s with denominator `2, 3, 4, 6`: `gammaRatSpecial`).  There
  `gammaPrecRound`, `reciprocalGammaPrecRound`, `gammaRatPrecRound`,
  `reciprocalGammaRatPrecRound` run `zivLoopCertified`, and the specifications are
  unconditional: `gammaPrecRound_eq_of_special`, `reciprocalGammaPrecRound_eq_of_special`,
  `gammaRatPrecRound_eq_of_special`, `reciprocalGammaRatPrecRound_eq_of_special`.  The AGM
  constants keep their fuel and stay the fast path at `1/4` and `1/3`; a `NaN` from them hands
  over to the certified loop (`nanOrElse`).
* **Fuel still in place** in `gammaOneQuarterPrecRound`, `gammaOneThirdPrecRound` themselves
  (`Encl.agm`, `Encl.sqrt`, `Encl.cbrt` have containment proofs only), in `ln Γ` and
  `ln |Γ|` (the widths are there — `lnGammaBracketEncl_eventually` — but the irrationality of
  `ln Γ(q)` is not), and at all other arguments (no irrationality).
* **Timings (2026-11-19, `az_float_families family:misc`, quiet machine, ms at 53 / 200 / 1000
  / 5000 bits).**  The certified loops cost what the fuel loops do (same brackets, same
  starting level): `gamma` at `1/2` 0.52 / 1.21 / 10.1 / 444 and at `3/4` 0.51 / 1.18 / 10.0,
  against `1/3` (fuel) 0.52 / 1.20 / 10.0 / 442; `−5/2` 0.75 / 1.58 / 11.5 against `−7/3`
  0.76 / 1.60 / 11.6; `gammaRat` at `1/2`, `2/3`, `3/4`, `1/6`, `5/6` 0.52–0.55 / 1.17–1.23 /
  9.9–10.2 (5000 bits: 448–450) against `1/5` (fuel) 0.53 / 1.22 / 10.0 / 449; `1/Γ` the
  same.  Old binary (before the change, run alternately): `gamma 1/3` 0.54 / 1.23 / 10.3,
  `−7/3` 0.80 / 1.67 / 11.8 — no change.  **The AGM constants**: `gammaOneQuarter`
  0.13 / 0.19 / 0.55 / 4.2, `gammaOneThird` 0.18 / 0.31 / 1.15 / 13.8; the fast paths cost the
  same (`gamma 1/4` and `gammaRat 1/4` 0.13 / 0.19 / 0.55 / 4.0, `gammaRat 1/3`
  0.18 / 0.30 / 1.13 / 13.3), i.e. 4× / 6× / 18× / 110× faster than Stirling at `1/4` and
  3× / 4× / 9× / 33× at `1/3`.
* **All of the denominators `2, 3, 4, 6` through the constants** (done 2026-11-19, user request
  after these timings; `AzBigExpFloat/GammaSpecial.lean`, proofs `Equiv/GammaSpecial.lean`).
  `gammaBaseEncl r d w` encloses `Γ(r/d)`: `Γ(1/2) = √π`, `Γ(3/4) = π√2/Γ(1/4)`,
  `Γ(2/3) = 2π/(√3 Γ(1/3))`, `Γ(1/6) = √3 Γ(1/3)²/(∛2 √π)`, `Γ(5/6) = 2π/Γ(1/6)`
  (`gamma_three_quarters`, `gamma_two_thirds`, `gamma_one_sixth`, `gamma_five_sixths`).  The
  integer shifts are exact: `Γ(n + r/d) = Γ(r/d) ∏_{j<n}(r + jd)/d^n` and
  `Γ(−(n + r/d)) = (−1)^(n+1) Γ(1 − r/d) d^(n+1)/∏_{j≤n}(r + jd)` (`gamma_shift_pos`,
  `gamma_shift_neg`), the products by `AzNat.product` (`gammaAP`), once per call.
  `gammaSpecialFast?` runs the fuel loop on these brackets when the integer part is at most
  `gammaIntBound p`, and `gammaPrecRound`, `reciprocalGammaPrecRound`, `gammaRatPrecRound`,
  `reciprocalGammaRatPrecRound` call it at `gammaSpecial` / `gammaRatSpecial` arguments, with
  the certified Stirling loop behind it (`nanOrElse`, or directly beyond the bound), so the
  `…_eq_of_special` theorems are unchanged.  `gammaSpecialFast?_eq_or`: correctly rounded or
  `NaN`.  The separate `isQuarter` / `isUnitFraction` fast paths are gone (subsumed).
* **Timings of the constants path (2026-11-19, `az_float_families family:misc`, quiet machine,
  run alternately with the Stirling binary; ms at 53 / 200 / 1000 bits; Stirling before:
  0.50–0.53 / 1.2 / 10 for positive and 0.72–0.75 / 1.55 / 11.4 for negative arguments).**
  Halves (`√π` only): `1/2` 0.035 / 0.051 / 0.166, `−5/2` 0.037 / 0.054 / 0.170, `301/2`
  0.052 / 0.068 / 0.19 — 14× / 23× / 60× faster.  Quarters: `1/4` 0.13 / 0.20 / 0.55
  (unchanged), `3/4` 0.16 / 0.24 / 0.72 — 3× / 5× / 14×.  Thirds: `1/3` 0.18 / 0.31 / 1.13
  (unchanged), `2/3`, `−1/3`, `−7/3`, `±301/3` 0.21–0.22 / 0.35–0.37 / 1.3 — 2.4× / 3.4× / 8×
  (3.4× / 4.4× / 9× at the negative ones).  Sixths: `1/6` 0.26 / 0.42 / 1.6, `5/6`
  0.28 / 0.46 / 1.77, `−301/6` 0.29 / 0.48 / 1.8 — 2× / 2.8× / 6×.  `1/Γ` the same.  A long
  shift: `4001/2` 0.41 / 0.44 / 0.60 (the product of 2000 factors is 0.4 ms), so at 53 bits
  the bound `gammaIntBound p` (2472 there) is about where Stirling (0.5 ms) catches up.
  A first version computed `π` and `√3` in every branch of `gammaBaseEncl` (strict `let`s)
  and cost 15–25 % more at `1/4` and `1/3`; the branches now compute only what they use.
* **`ZivSpec`: the specification of a fuel-bound function** (2026-11-19, user request;
  `Equiv/ZivSpec.lean`).  "Correctly rounded, or `NaN`" is satisfied by a function that always
  gives up.  `ZivSpec val f D N`, for `f fuel x p mode` with the fuel as an argument:
  `sound` (at every fuel: correctly rounded or `(nan, .eq)`), `complete` (when the value is no
  rounding boundary at precision `p`, every large enough fuel gives the correctly rounded
  value — the convergence of the bracket, `BracketConv`, seen from outside), `dyadic` /
  `nondyadic` (the values on `D` are dyadic or not real; those on `N` are not dyadic), and
  `correct` (correctly rounded at every fuel on `D ∪ N`).  The sets are parameters, so each
  theorem shows what is known; `D ∪ N = univ` is the unconditional specification
  (`ZivSpec.eq_of_univ`).  Generic lemmas: `BracketConv.exists_isSome`,
  `zivLoop_some_of_isSome`, `zivLoop_eventually_eq`, `not_mem_floatSet_of_not_isDyadic`.
  Decisions (user, 2026-11-19): fuel explicit; "dyadic / non-dyadic" rather than "rational /
  irrational" (a non-dyadic rational is never a boundary either); certified loops wherever
  the value is provably no boundary.  **Prototype: `gammaPrecRoundFuel_zivSpec`**
  (`Equiv/Gamma.lean`) with `D` = the arguments that are not finite or are integers and
  `N` = `gammaSpecial`; `gammaPrecRound = gammaPrecRoundFuel (gammaFuel p)`.  For it the
  positive integers beyond `gammaIntBound p` got a certified loop (`gammaApprox_cert_int`:
  the odd part of `(n − 1)!` has more than `p + 1` bits, `factorial_not_boundary`), so
  `gammaPrecRound_eq_of_isInteger` is unconditional.  TO DO: the same for `1/Γ`, the rational
  functions, `ln Γ` and the other fuel-bound functions (each needs its `BracketConv`; the
  `Γ`/`ln Γ` families have it, the AGM family and `e^π`, `2^√2`, `e^(π√163)`, `γ` do not);
  width lemmas per operation (`Equiv/EnclWidth.lean`) with an eye to ball arithmetic: state
  them as "output radius ≤ L · input radius + ε(precision)" on real bounds.
* **One fuel convention** (2026-11-19): `zivDefaultFuel p = zivFuel (16 (p + 64))`
  (`AzBigExpFloat/Ziv.lean`) for every fuel-bound loop; `gammaFuel` and `lnGammaFuel` were the
  constant 10 and are now `gammaFuel p = lnGammaFuel p = zivDefaultFuel p` (11 doublings at
  53 bits), like `agmFuel`, `gelfondFuel`, `gelfondSchneiderFuel`, `ramanujanFuel`,
  `eulerGammaFuel`.
* **Fast paths** (2026-11-18): originally `gammaPrecRound` at the float `1/4` (`isQuarter`) and
  `gammaRatPrecRound` at `1/4`, `1/3` (`isUnitFraction`); since 2026-11-19 every argument with
  denominator `2, 3, 4, 6` (see "All of the denominators" below).  Not done: `ln Γ`.
* `lnGammaApproxOf_spec` moved from `Equiv/LnGamma.lean` to `Equiv/GammaConstants.lean`
  (`Equiv/LnGamma` imports `Equiv/Gamma`, which now uses the constants).
* Benchmark rows `gammaOneQuarter`, `gammaOneThird`, `gammaRat` at `1/4`, `2/3`, `3/4`
  (`family:misc`); UNTIMED.

### The specification of the fuel-bound functions, second round (2026-11-19)

User: go down the list (the remaining `ZivSpec` instances), and for the constants whose
irrationality is known, prove it.

**1. `1/Γ` and the rational `Γ`.**  `reciprocalGammaPrecRoundFuel`, `gammaRatPrecRoundFuel`,
`reciprocalGammaRatPrecRoundFuel` (explicit fuel; the public functions are these at
`gammaFuel p`), with `…_eq_or_loop`, `…_eq_or`, `…_zivSpec`.  `1/Γ(n) = 1/(n − 1)!` is not
dyadic for `n ≥ 4` (`not_isDyadic_inv_factorial`), so the integers beyond the factorial bound
run a certified loop there too (`gammaApprox_cert_int_recip`, `gammaRatApprox_cert_int`) and
are in the non-dyadic set; `1/Γ(n)` for `n ≤ 3` is `0`, `1` or `1/2`.  New unconditional
specifications: `reciprocalGammaPrecRound_eq_of_isInteger`, `gammaRatPrecRound_eq_of_den_one`,
`reciprocalGammaRatPrecRound_eq_of_den_one`.

**2. The `ln Γ` family.**  `lnGammaPrecRoundFuel`, `lnAbsGammaPrecRoundFuel`,
`lnGammaRatPrecRoundFuel`, `lnAbsGammaRatPrecRoundFuel` and their `…_zivSpec`.
* Convergence (`Equiv/LnGammaCertificate.lean`): `lnGammaApproxOf_bracketConv` (any enclosure
  of width `→ 0` through `lnGammaApproxOf`), `lnGammaApprox_bracketConv`,
  `lnGammaRatApprox_bracketConv` (the exponent handed to the bracket is that of the rounded
  argument: one of two values, so the two width functions are joined by a maximum).  For a
  negative argument (`Equiv/LnGamma.lean`): `lnAbsGammaReflect_width`,
  `lnAbsGammaReflect_conv`, `lnAbsGammaApprox_bracketConv`, `lnAbsGammaRatApprox_bracketConv`,
  from the convergence of the sine of the reflection formula (`SinConv`) and `tendsto_lnW_add`.
* Known values: `0` at `1` and `2`; **`ln Γ(n) = ln (n − 1)!` is irrational for an integer
  `n ≥ 3`** (`irrational_log_gamma_nat`, from `irrational_log_rat`), so the integers run a
  certified loop (`lnGammaApprox_cert_int`, `lnGammaRatApprox_cert_int`):
  `lnGammaPrecRound_eq_of_isInteger`, `lnGammaRatPrecRound_eq_of_den_one`.  (`ln Γ(1/2) =
  ln √π`: the irrationality of `ln π` is an open problem, so the half-integers stay on fuel.)
* A value `0` is a rounding boundary of every precision (`zero_mem_floatSet`), so `complete`
  needs no separate statement about the zeros of `ln Γ`.

**3. The AGM.**  `Equiv/AgmWidth.lean`: the interval iteration keeps a relative enclosure of
the exact iterates (`RelEnc`; one step adds `9 · 2^(−w)`: `relEnc_agmStep`, from `LEncl.add'`,
`LEncl.mul`, `lencl_sqrt`, `lencl_half`); the iteration either stops by its test, which bounds
the width directly (`agmConverged_spec`), or makes all its steps, and then the exact gap is at
most `M/2^fuel` (`agm_gap_le_half_pow`): `agm_bracket_width`, with the bound `agmEps`,
`tendsto_agmEps`, and `agmApprox_bracketConv`, `agmRatApprox_bracketConv`,
`agmFloatRatApprox_bracketConv`.  `agmPrecRoundFuel`, `agmRatPrecRoundFuel`,
`agmFloatRatPrecRoundFuel` and their `…_zivSpec` (`Equiv/AgmSpec.lean`): exact when an
argument is not positive or the two are equal; no pair of distinct positive arguments is known
to have a non-dyadic value (that is the transcendence of the AGM), so the non-dyadic sets are
empty — except `AGM(q, q) = q` for a rational `q` that is not dyadic.  (`ZivSpec.dyadic` is
about dyadic values, so an exactly produced non-dyadic rational belongs to the set `N`.)
(2026-12-02: superseded — the AGM of distinct positive rationals is proven irrational, the three
functions are correctly rounded unconditionally, and the variants with fuel and these three
`ZivSpec`s are removed; see the AGM section above and `docs/schneider_plan.md`.)

**4. Convergent enclosures** (`Equiv/EnclConv.lean`): `LConv b x` — the relative widths of the
enclosures `b w` of `x > 0` tend to `0` — is closed under the operations at precision `w + c`
(`LConv.const`, `.nat`, `.pi`, `.mul`, `.div`, `.add`, `.half`, `.sqrt`, `.cbrt`, `.agm`,
`.agmRaw`), and gives `BracketConv` in both shapes in use (`LConv.lnGammaApproxOf_bracketConv`,
`LConv.bracketConv`).  A convergence proof is then the formula of the constant written once
more: `gammaOneQuarterEncl_conv` is five lines.

**5. The constants computed with the AGM** are irrational and now free of fuel:
* `Γ(1/4)`, `Γ(1/3)`: `gammaOneQuarterPrecRound_eq`, `gammaOneThirdPrecRound_eq`.
* Gauss's constant `G = Γ(1/4)²/(2π √(2π))` and the lemniscate constant `ϖ = π G`:
  `not_algOver_gauss`, **`irrational_gauss`**, **`irrational_lemniscate`** (from
  `not_algOver_gamma_one_quarter`), `gaussConstantPrecRound_eq_liftVal₀`,
  `lemniscateConstantPrecRound_eq_liftVal₀`.
* Layout: the enclosures moved to `AzBigExpFloat/AgmConstants.lean` (so that the certificates,
  `Equiv/AgmConstants.lean`, can come before the rounded functions); the correctness of the
  `Γ` enclosures is `Equiv/GammaConstantsEncl.lean`; `Equiv/DirectedRounding.lean` imported
  `Equiv/GaussConstant.lean` for five lemmas about rounding above a float, which made Gauss's
  constant an ancestor of every enclosure lemma — they are now `Equiv/FloorGe.lean`.

**6. The Gelfond–Schneider theorem** (`Theory/Transcendental/GelfondSchneider.lean`): for a quadratic
irrational integer `β` (`β² = uβ + v`) and `ℓ ≠ 0`, `e^ℓ` and `e^{βℓ}` are not both rational
(`GelfondSchneider.not_rational_exp_pair`), hence **`irrational_exp_pi`**,
**`irrational_two_rpow_sqrt_two`**, **`irrational_exp_pi_sqrt`** (`e^{π√n}`, every `n ≥ 1`).
Gelfond's proof: the auxiliary function `F(z) = ∑_{i,j<q} c_{ij} e^{(i+jβ)z}` with integer
coefficients from Siegel's lemma (Mathlib) vanishing to order `T` at the seven points `kℓ`
(`q² = 28 T` unknowns, `14 T` equations: each value lies in `d^{−2qk} ℤ[β]`, two integer
equations); a nonzero element of `ℤ[β]` times its conjugate is a nonzero integer (the only
algebraic number theory needed); Schwarz's lemma with zeros (`Theory/Feldman/Hermite.lean`) and
Cauchy's estimate bound the first derivative that does not vanish; the two bounds contradict
each other for every order `s ≥ T` once `κ` is large (`final_ineq`, with `R = ⌊√s⌋` so that no
real square root appears), so all derivatives vanish at `0` and a Vandermonde determinant
gives `c = 0`.  The three constants: `gelfondPrecRound_eq_liftVal₀`,
`gelfondSchneiderPrecRound_eq_liftVal₀`, `ramanujanPrecRound_eq_liftVal₀`; convergence of the
brackets by `expOfBracket_bracketConv` (`Equiv/GelfondBracket.lean`; the brackets themselves in
`AzBigExpFloat/GelfondBracket.lean`).

**7. `zivLoopBacked`** (`AzBigExpFloat/Ziv.lean`): the loop with fuel in front of the certified loop.
The kernel evaluates the first (structural recursion) and never looks at the second, so
`Theory/Transcendental/Ramanujan.lean` still evaluates `ramanujanPrecRound 110` by `decide +kernel`;
`zivLoopBacked_eq` is the unconditional specification.  The seven constants above use it.
`nanOrElse` moved to `AzBigExpFloat/Ziv.lean`.

**8. Euler's `γ`: the width of the bracket** (2026-11-19, user request).
`eulerGammaBracket_width`: at most `1000 · 2^(−w)` for `w ≥ 64`; `eulerGammaApprox_bracketConv`;
`eulerGammaPrecRoundFuel` (explicit fuel) and `eulerGammaPrecRoundFuel_zivSpec`, a `ZivSpec`
over `Unit` with empty sets of known values — sound, and complete in the limit of the fuel at
every precision at which `γ` is no rounding boundary; nothing more can be said while the
irrationality of `γ` is open.
* *The truncated recurrence* (`AzInt/Equiv/SweeneyHornerWidth.lean`).  The radius was carried
  exactly and never bounded.  Weight the relative radius `rn/dn` of a state standing for the
  range `[l, N)` by `n^l/l!`, the factor by which the remaining blocks multiply it
  (`SweeneyState.Rad`): a block leaves the weighted radius unchanged
  (`SweeneyState.Rad.apply`), and a truncation multiplies it by at most `1 + 17 · 2^(1−V)` and
  adds at most `11 e^n · 2^(1−V)` (`sweeneyTrim_rad`: the denominator keeps `V` bits, and
  `n^l/l!` and `n^l/l!` times the value of the range are both at most `e^n`).  At most `N + 1`
  truncations: `sweeneyHorner_radius`, `sweeneyHornerEncl_width`, with the bound `sweeneyU`.
  At the working size `V = w + 16 + ⌊13n/9⌋ + 2⌊lg n⌋` it is at most `204 · 2^(−w)`
  (`sweeneyU_eulerGamma_le`; `e^n ≤ 2^(12 + ⌊13n/9⌋)` from `e^9 ≤ 2^13`, which is why the
  constant `13/9` of the implementation works).
* *The logarithm* (`Equiv/LnSmoothWidth.lean`).  `lnSmoothBracket_width`: width `2^(−k)`
  whatever the exponents, by the absolute-width calculus (`AEncl.add`, `AEncl.sub`,
  `AEncl.natMul`) on `atanhInvBracket_width`.  And the argument of the series really is smooth:
  `divOut_spec`, `smoothExps_spec`, `isSmooth_spec`, `isSmooth_two_pow`,
  `isSmooth_nextSmooth` (a power of two lies within the fuel of the search), so only the
  four-series branch of `lnNatBracket` occurs.
* Lean: with `set n := eulerGammaArg w` the tactics `nlinarith`/`linarith` ran out of
  heartbeats in `whnf` — they unfold the let-bound value, a computation; `obtain ⟨n, hn⟩ : ∃ n,
  n = …` makes it opaque.

**9. The factorial as a float is unconditional** (2026-11-19).  `factorialPrecRound_eq`: beyond
the exact bound it is `Γ(n + 1)` at an integer float, where the loop is certified
(`gammaPrecRound_eq_of_isInteger`), so nothing but the proof changed.  The falling factorial
is Pochhammer's symbol reflected and waits for that family.

**10. The Beta function, floats and rationals (2026-11-19).**  User: the full set of
arguments where irrationality is reachable by Chudnovsky's theorem, not only the `π` cases.

* *Irrational values* (`Azurite/Theory/Chudnovsky/BetaValues.lean`,
  `irrational_beta_of_den`): for rational `a`, `b` that are not integers, `B(a, b)` is
  irrational when `a + b` is a positive integer (`irrational_beta_of_add_eq_nat`: a rational
  multiple of `π / sin (π a)`; Niven's algebraicity of the sine from Mathlib and the
  transcendence of `π`), and when `a + b` is not an integer and the denominators of `a`, `b`
  both divide `4` or both divide `6` (`irrational_beta_div_four`, `irrational_beta_div_six`).
  The second uses a degree: `GDeg ϖ g x d` says `x` is `g^d` times a nonzero number algebraic
  over `ℤ[ϖ]`; `Γ(N/4)` has degree `1, 0, −1` in `g = Γ(1/4)` for `N ≡ 1, 2, 3 (mod 4)`, and
  `Γ(N/6)` degree `2, 1, 0, −1, −2` in `g = Γ(1/3)` (`gamma_third_sq`: the duplication
  formula at `1/6`); the degree of `B(a, b)` is `±2`, resp. `±3`, whenever `a + b` is not an
  integer, and a number of nonzero degree is irrational (`GDeg.irrational`).  Denominators
  `4` and `3` mixed (`Γ(7/12)`) are not reachable.
* *Convergence* (`Equiv/BetaWidth.lean`): the width of `lnAbsBetaEncl` tends to `0`
  (`lnAbsBetaEncl_conv`) at arguments that converge (`ArgConv`: enclosures of width
  `O(2^(−V))` and, for a negative argument, a convergent sine).  Per piece:
  `stirlingShifted_width` (Stirling's series on a number of terms that is the largest of the
  three, `pcEps`), `lnGammaPiece_pos_width`, `lnGammaPiece_neg_width`; then
  `betaCombine_width` for the two additions and the one logarithm, and
  `betaEnclOf_coreConv`.  Float arguments: `argConv_float`, `argConv_sum`
  (`betaSumSin_conv`), `betaApprox_bracketConv`; rationals: `argConv_rat`,
  `betaRatApprox_bracketConv` (`Equiv/BetaRatCertificate.lean`).
* **A bug found by the completeness proof**: `betaSumFrac` took the integer next to `a + b`
  from the sum rounded at 64 bits.  For a negative sum beyond `2^64` in size that integer can
  be many units away, the sine `sin (π |s − k|)` comes out with the wrong sign at every
  level, and `B` was `NaN` after the whole fuel (`B(−2^70 − 1/2, −31.25)`).  The sum is now
  rounded at `betaSumPrec a b` bits (66 beyond the binary point); `betaSumNear_spec` proves
  `|s − k| < 1` for a negative sum (`gammaNearInt_spec_nonpos`: within `3/4` for `x ≤ 0`).
  Two guards in `Tests/Beta.lean`.
* *Functions*: `betaPrecRoundFuel`, `betaRatPrecRoundFuel` (explicit fuel; the public
  functions are these at `gammaFuel p`).  At the arguments recognized by `betaSpecial`
  (floats: not integers, and `a + b` a positive integer — `sumIsPosInt` — or both
  quarter-integers) and `betaRatSpecial` (rationals: not integers, and `a + b` an integer or
  denominators both in `{2, 4}` or both in `{2, 3, 6}`), off the zeros of `B`, the loop is
  `zivLoopBacked` with the certificates `betaApprox_cert` (`Equiv/BetaCertificate.lean`) and
  `betaRatApprox_cert`.
* *Specifications*: `betaPrecRoundFuel_zivSpec`, `betaRatPrecRoundFuel_zivSpec` — sound;
  complete at every pair of arguments; correct at every fuel on the special values (`NaN`,
  `+∞`, the zeros) and on the arguments above.  `…_eq_or_loop`, `…_eq_or`; the old
  `betaPrecRound_eq_or`, `betaRatPrecRound_eq_or` are corollaries.
* *Layout*: the bracket definitions a certificate needs sit below the functions —
  `betaApprox`, `sumIsNonposInt`, `sumIsPosInt`, `betaSpecial` in `AzBigExpFloat/BetaBracket.lean`;
  `gammaRatFrac`, `betaRatApprox`, `betaRatSpecial` in the new `AzBigExpFloat/BetaRatBracket.lean`;
  `sumIsNonposInt_iff`, `gammaRatFrac_spec`, `nonpos_int_iff` in the certificate files.

* **2026-12-30: no fuel anywhere for `B`** (from the notes of the Malachite port).  At an integer
  argument the value is rational, and `Theory/Transcendental/BetaIntDyadic.lean` lists the dyadic
  ones, so both certificates now hold at every argument that reaches the loop
  (`betaPrecRound_eq`, `betaRatPrecRound_eq`, `betaFloatRatPrecRound_eq`).  Two exact values were
  missed for long inputs and gave `NaN`: `B(−1/2, 2)` with `−1/2` at a high precision, and
  `B(1, 2^k)` of rationals.  The exponent of `a + b` is that of the rounded sum (`betaSumExp`).
  The complex `B` had the same kind of gap: a part that is `0` by symmetry was found only for
  integers up to `64`.  `betaZeroPart`, `betaZeroPartQ` (`AzComplexBigExpFloat/BetaExact.lean`)
  now test `b = conj a`, `a + b = 1` and `a + 2 Re b = 1` at any size.  Where an argument is a
  positive integer the loop hands over to the exact rational value after `betaIntFuel` doublings
  (an estimate, not tuned), so complex `B` needs no fuel there either
  (`AzComplexBigExpFloat.betaPrecRound_eq_of_int`).

**11. `ln |B|` and `ln B`, floats and rationals (2026-11-19).**  Their loop carries a sign
(`lnAbsLoop`); its value component is Ziv's loop on the brackets of the enclosures
(`lnAbsLoop_fst`: `(lnAbsLoop core …).1 = zivLoop (lnAbsGammaApproxOf ((core w).map snd))`),
so a convergent core gives the correct rounding for every large enough fuel
(`lnAbsLoop_eventually`), and the convergence is `lnAbsBetaEncl_conv_log`
(`Equiv/BetaWidth.lean`).  Functions with explicit fuel: `lnAbsBetaPrecRoundFuel`,
`lnBetaPrecRoundFuel`, `lnAbsBetaRatPrecRoundFuel`, `lnBetaRatPrecRoundFuel` (the public
ones are these at `gammaFuel p`; every existing theorem is now stated at any fuel,
`…Fuel_eq_or`, `…Fuel_sign`, with the old names as corollaries).  Specifications
`lnAbsBetaPrecRoundFuel_zivSpec` (the value component), `lnBetaPrecRoundFuel_zivSpec`,
`lnAbsBetaRatPrecRoundFuel_zivSpec`, `lnBetaRatPrecRoundFuel_zivSpec`: sound and complete;
the sets of known values are empty (no value of `ln |B|` is known to be irrational — even
`ln π = ln B(1/2, 1/2)` is open — and the special values are not real numbers).  Where
`B < 0`, `ln B` is `NaN` at every fuel.  `…_eq_or_gen`: at the special values the result is
the pair of the exact value and the sign `true`.

**12. The polygamma functions `ψ⁽ⁿ⁾`, `n ≥ 1`, floats and rationals (2026-11-19).**

* *Convergence* (`Equiv/PolygammaWidth.lean`).  The asymptotic series is an instance of a
  generic loop: `altSumLoop` with its width `altSumLoop_width`
  (`Equiv/AltSeries.lean` since 2027-01-01, the loop of `ln Γ` with the term as a parameter).  New pieces: `LEncl.powBin` (powers by repeated squaring),
  `AEncl.mulPos` (the signed product), `polyTermEncl_width`, `polyStirlingEncl_width`;
  the shift sum, computed once rounded down and scaled, by a ratio invariant between its
  lower and upper sums (`polyShiftLoop_ratio`, `polyShiftSum_width`); the sizes at level `w`
  as explicit polynomially bounded functions (`pgT`, `pgB`, `pgEpsS`, `pgWS`, `pgE`,
  `tendsto_pgE`; the closing term by `polyT_le`, `tendsto_polyTail`).
  `polygammaPosEncl_conv` (uniform in the enclosure of `x > 0`), `polyNegCore_conv` and
  `polygammaNegEncl_conv` (for a fixed `x < 0` every large level takes the recurrence in
  positive terms), `polygammaEncl_conv`; `enclRefine_conv` (the second evaluation answers
  from a higher level: the bound is the supremum of the tail, `exists_tail_bound`);
  `polygammaApprox_bracketConv`.  Rationals: `polygammaRatNegEncl_conv`,
  `polygammaRatApprox_bracketConv` (`Equiv/PolygammaRatCertificate.lean`).
* *Irrational values* (`Azurite/Theory/Transcendental/PolygammaValues.lean`): for an odd `n`,
  `ψ⁽ⁿ⁾(1) = n! ζ(n + 1)` is a nonzero rational multiple of `π^(n+1)` (DLMF 5.15.2 and the
  even zeta values of Mathlib), `ψ⁽ⁿ⁾(1/2) = (2^(n+1) − 1) ψ⁽ⁿ⁾(1)` (`polygammaR_half`, the
  series over the odd and the even integers), and the recurrence shifts by rationals:
  `irrational_polygammaR_nat`, `irrational_polygammaR_half`,
  `irrational_polygammaR_div_two`.
* *Functions*: `polygammaPrecRoundFuel`, `polygammaRatPrecRoundFuel` (explicit fuel; the
  public functions at `lnGammaFuel p`; for `n = 0` they are the digamma functions, which
  keep their own fuel for now).  At `polygammaSpecial n x` (odd `n`; `x` a positive integer
  or a half-integer) and `polygammaRatSpecial n q` (odd `n`; denominator `1` or `2`) the
  loop is `zivLoopBacked` with `polygammaApprox_cert`, `polygammaRatApprox_cert`.
* *Specifications*: `polygammaPrecRoundFuel_zivSpec`, `polygammaRatPrecRoundFuel_zivSpec`
  (for a fixed `n ≠ 0`): sound; complete at every argument; correct at every fuel at `0`,
  the poles and the arguments above.
* *Layout*: `AzBigExpFloat/PolygammaRatBracket.lean` (new) holds `polygammaRatNegEncl`,
  `polygammaRatEncl`, `polygammaRatApprox`, `polygammaRatSpecial`.
* A lesson for long width proofs: plain `linarith` times out once the context is large (the
  error is a `whnf` timeout at the declaration); `linarith only [...]` throughout.

**13. The digamma function `ψ`, floats and rationals (2026-11-19).**
`Equiv/DigammaWidth.lean`: the series is an `altSumLoop` (`psiSumLoop_eq`,
`digammaStirlingEncl_width`); the harmonic shift sum, one division for two terms, by the
ratio of its two sums (`harmonicLoop_ratio`, `harmonicEncl_width`); the sizes `dgEpsS`,
`dgWS`, `dgE` (`tendsto_dgE`) and `digammaPosEncl_conv`; for the reflection formula the
signed quotient (`AEncl.divPos`), the cotangent from the sine–cosine bracket
(`digammaCot_width`, `cotW`) and `digammaReflect_conv`; `digammaEncl_conv`,
`digammaApprox_bracketConv`; rationals `digammaRatEncl_conv`,
`digammaRatApprox_bracketConv` (`Equiv/DigammaRat.lean`).  Functions with explicit fuel
`digammaPrecRoundFuel`, `digammaRatPrecRoundFuel`; specifications
`digammaPrecRoundFuel_zivSpec`, `digammaRatPrecRoundFuel_zivSpec` (sound, complete; correct at
every fuel at `0`, the poles and the infinities; no value of `ψ` is known to be
irrational).  The polygamma functions with `n = 0` now pass their fuel on.

**14. The zeros of `ψ`, with a verified fallback (2026-11-19).**
The fast enclosure (`psiZeroFast`) sits around a candidate from `Float` arithmetic, about
which nothing is proved — so nothing was provable about its width.  Now `psiZeroEncl` keeps
it only when it is narrower than `2^(−⌊w/2⌋)` (`psiZeroNarrow`), and otherwise takes
`psiZeroFallback`: `w + 8` steps of bisection (`psiZeroBisect`) on the unit interval of the
zero, by the sign of the enclosure of `ψ` at the exact middle `psiZeroMid`, then the usual
enclosure around the last middle.  Proofs (`Equiv/PsiZero.lean`): `psiZeroBisect_sound`,
`psiZeroFallback_spec`; `psiZeroBisect_complete` (the bisection follows the zero and ends
after all its steps or at an enclosure containing `0`), `psiZeroMid_digamma_unif` (one
width for `ψ` at all the middles), `psiZeroAround_width`, `psiZeroFallback_conv`,
`psiZeroEncl_conv`, `exists_width_of_forall_eps`, `psiZeroApprox_bracketConv`;
`psiZeroPrecRoundFuel`, **`psiZeroPrecRoundFuel_zivSpec`** (sound and complete; no known
values).  For this the convergence of `ψ`'s bracket was made uniform:
`digammaPosEncl_conv_unif` on `[α, β]` (`dgEU`, `tendsto_dgEU`), `cotW_anti`,
`digammaReflect_unif` (`Equiv/DigammaWidth.lean`).  The fast path is unchanged, so the
values and (expected) timings are; the fallback costs `w + 8` evaluations of `ψ` and is
UNTIMED.

**15. The Pochhammer family (2026-11-19).**  Seven functions: `pochhammer`,
`pochhammerRat`, the falling factorial (float, rational), the generalized Pochhammer symbol
(float, rational; each with three loops).  All have explicit-fuel variants (`…Fuel`, the
public function at `gammaFuel p`) and a `ZivSpec`.
* `Equiv/PochhammerWidth.lean`: `pochCoreOf_coreConv`.  The pieces `Γ(u)/Γ(v) = eᵗ q` have
  no fixed `t`, `q` (both move with the shift), so the widths are relative: `lnGammaDiff_conv`
  (`stirlingShifted_width` twice; the exponent `expOf U.2` is bounded,
  `expOf_abs_le_of_lencl`), the exponential (`expOfBracketEps` is `exp v` times a small
  number), `LEncl.mul`, and the value at the end from `pochCoreOf_spec`
  (`LEncl.toA_of_isEnclPos`).  The splits are right off the zeros: `pochSplit_facts`,
  `pochRatSplit_facts`, `recipPochSplit_facts`.
* `ZivCases` (exact at every fuel, or one loop on a convergent valid bracket of a nonzero
  value) and `ZivSpec.of_zivCases`: for the functions with several loops.  The known set is
  "the value is undefined or `0`".
* Reciprocal `1/(x − n)ₙ`: `CoreConv.recip`.  Quotient `Γ(x + y)/Γ(x)`:
  `quotCombine_width`, `lnAbsGammaQuotEncl_conv` (on `pieceAt_conv` of the Beta bracket),
  `gammaQuotEnclOf_coreConv`.
* Falling factorial: no new analysis — `ZivSpec.reflect` (negated value, result negated in
  the opposite mode) and `ZivSpec.comap` carry Pochhammer's specification over
  (`fallingFactorialPrecRoundFuel_eq`, `Spec.fallingFactorial_eq`).
* Specifications: `pochhammerPrecRoundFuel_zivSpec`, `pochhammerRatPrecRoundFuel_zivSpec`,
  `fallingFactorialPrecRoundFuel_zivSpec`, `fallingFactorialRatPrecRoundFuel_zivSpec`,
  `genPochhammerPrecRoundFuel_zivSpec`, `genPochhammerRatPrecRoundFuel_zivSpec`.  All with
  an empty set of known non-dyadic values.

**16. Timings of the second round (2026-11-19).**  `az_float_families family:misc`, the
binary of the morning of 2026-11-19 (before any of the work of this section and of the first
round) against the final one, run alternately three times (old–new, old–new, new–old) on a
quiet machine; ms per call at 53 / 200 / 1000 bits.
* **No measurable change.**  Over the 300 timings of at least 0.1 ms of the functions
  touched (`ψ`, the Beta and
  `ln` Beta families, the factorial, the Pochhammer family, the polygamma functions, the
  zeros of `ψ`) the median ratio new/old is 1.015, 1.011, 1.004 in the three runs — and
  1.011, 1.012, 1.005 over the 196 such timings of functions that were not touched (the Gamma
  functions, `ln Γ`, the tree function, …), so the shift is one of the run, not of the code.
  Largest single ratios (minimum of three): 1.07 for `ψ(−201/2)` at 200 bits, 1.085 for
  `psiZero 1000` at 53 bits; the latter did not reproduce in five more alternating runs
  (old 0.68–0.73 ms, new 0.69–0.70 ms).
* Examples (old → new): `ψ(1/3)` 0.279 / 0.841 / 9.56 → 0.284 / 0.873 / 9.58; `B(1/3, 5/2)`
  1.009 / 2.384 / 22.04 → 1.021 / 2.416 / 22.44; `(1/3)₂₀₀` 0.191 / 1.024 / 12.89 → 0.193 /
  1.031 / 12.94; `Γ(1/3 + 5/2)/Γ(1/3)` 0.784 / 1.841 / 16.78 → 0.795 / 1.870 / 16.98;
  `ψ′(1/3)` 0.338 / 1.040 / 12.45 → 0.344 / 1.049 / 12.60; `x₀` 0.716 / 3.554 / 32.92 →
  0.727 / 3.574 / 33.12.
* **New rows.**  `eulerGamma` 0.092 / 0.234 / 1.483.  Beta at the arguments of the certified
  loop: `B(1/4, 1/4)` 0.967 / 2.384 / 22.29, `B(3/4, 1/4)` 0.981 / 2.345 / 22.14 (floats),
  `B(1/3, 1/3)` 1.008 / 2.451 / 23.51, `B(2/3, 1/3)` 1.009 / 2.419 / 23.29, `B(1/6, 1/3)`
  1.010 / 2.415 / 23.49 (rationals) — the cost of the general case: the fuel loop answers,
  the certificate is not run.
* **The verified fallback of the zeros of `ψ`** (`psiZeroFallback` at the first Ziv level,
  against `psiZeroFast` there): `n = 0`: 33.2 / 243.7 / 10296 against 0.72 / 3.58 / 33.6;
  `n = 1`: 56.2 / 339.9 / 11617; `n = 1000`: 33.0 / 153.5 / 4950 against 0.69 / 2.63 /
  16.5.  A factor 45–300: `w + 8` evaluations of `ψ` at full precision.  It never runs in
  the tests or the benchmark (the fast enclosure is narrow); the narrowness test itself
  costs nothing measurable (`psiZero 1000` 0.691 against `psiZeroFast 1000` 0.688 at 53
  bits).  If the fallback ever matters, the bisection could run at increasing precision —
  the first steps need only a few bits of `ψ`.

**17. No fuel for the rational Pochhammer functions at non-dyadic values (2026-11-19).**
(Superseded 2026-12-31: see "The Pochhammer family revisited" at the end of this file.)
* `Equiv/PochhammerDyadic.lean` (number theory, on `ℚ`): for `q = a/d` in lowest terms with
  `d` not a power of two, `not_isDyadic_prod_rat` — `(q)ₙ = ∏ (a + j d)/dⁿ` has a negative
  valuation at an odd prime of `d` (`n ≥ 1`) — and `not_isDyadic_inv_prod_rat` — `1/(q)ₙ`
  is not dyadic for `n ≥ 4`: one of `a, a + d, a + 2d, a + 3d` has an odd prime factor
  (`exists_odd_prime_dvd_num_add`; two of them of the same index parity are odd, and two odd
  `±` powers of two differ by at most `2 < 2d`), which gives a negative valuation of the
  reciprocal.  `n = 3` is not enough: `(−2/3)(1/3)(4/3) = −8/27`.
* Tests on the arguments: `pochRatSpecial q` (the denominator is not a power of two),
  `recipPochRatSpecial x n` (and `n ≥ 4`).  Certificates `pochRatApprox_cert`
  (`Equiv/PochhammerRatCertificate.lean`), `recipPochRatApprox_cert`
  (`Equiv/GenPochhammerRatCertificate.lean`); the bracket definitions moved to
  `AzBigExpFloat/PochhammerRatBracket.lean`, `AzBigExpFloat/GenPochhammerRatBracket.lean` so that the
  certificates do not import the functions.
* `pochhammerRatPrecRoundFuel` and the reciprocal branch `genPochRatNegIntFuel` run
  `zivLoopBacked` there: the same fuel loop first, the certified loop if it gives up.  The
  falling factorial of a rational and `genPochhammerRat` with an integer `y ≥ 0` inherit it.
* Specifications, now with a set of known non-dyadic values (`ZivSpec.withN`):
  `pochhammerRatPrecRoundFuel_zivSpec` and `fallingFactorialRatPrecRoundFuel_zivSpec`
  (`n ≠ 0 ∧ pochRatSpecial q`), `genPochhammerRatPrecRoundFuel_zivSpec`
  (`genPochRatSpecial x y`: an integer `y ≠ 0`, `y ≤ −4` when negative).  Unconditional
  statements: `pochhammerRatPrecRoundFuel_eq_of_special`,
  `genPochRatNegIntFuel_eq_of_special`, `genPochhammerRat_of_special`.
* Timed 2026-11-20 (`az_float_families family:misc`, the binary of 2026-11-19 against the
  final one, three alternating runs): no change — median ratio new/old 0.986, 0.978, 0.989
  over the 33 timings of the rational Pochhammer rows, 0.992, 0.987, 0.988 over the 495
  others.

**Not done.**
* `Γ(x + y)/Γ(x)` for a `y` that is not an integer keeps its fuel: irrationality is known
  only at the arguments of Chudnovsky's theorem (as for `B`), and nothing was done there.
* With a power of two for a denominator (and for all floats) the values of the family are
  dyadic, so a rounding boundary is possible and the fuel stays.

### 8. The local extrema of `Γ` (DONE 2026-11-19, fuel-based, TIMED 2026-11-20)

User request: "a function to get local extrema of the Gamma function, by evaluating gamma at
psi zeros".  `gammaExtremumPrecRound n p mode`, `gammaExtremum n p`
(`AzBigExpFloat/GammaExtremum.lean`): `Γ(xₙ)` at the `n`-th real zero `xₙ` of `ψ`
(`psiZeroAt n`) — the minimum `0.8856…` of `Γ` on `(0, ∞)` for `n = 0`, the extremum between
the poles `−n` and `−n + 1` for `n ≥ 1` (DLMF Table 5.4.1; the test values agree with its
fifteen digits for `n = 0, …, 10`).

* **Replaced 2026-12-30**: the zero is found to half the working precision, as a float `c`, and
  `Γ(c)` is one call of `gammaPrecRound` (`gamma_near_psiZeroAt`: `|Γ(xₙ)|` is between
  `(1 − r²) |Γ(c)|` and `|Γ(c)|` when `|ψ(c)|` and `|c − xₙ|` are at most `r`); see
  `AzBigExpFloat/GammaExtremum.lean`.  The next three points and the timings describe the
  first version.
* **The argument is an enclosure, not a float.**  The pieces of `Γ` at a rational already
  work on enclosures (`coreConv_pos`, `coreConv_reflect`), but they want an enclosure of
  relative width `6 · 2^(−w−32)` at *every* level, and the convergence of `psiZeroEncl` has
  no rate (the verified fallback converges by continuity).  So `psiZeroEnclAt n V` *searches*:
  `psiZeroEncl` at the first of the levels `max 64 V · 2^f` whose enclosure is narrower than
  `2^(−V)` (`psiZeroTightAt`, the test `psiZeroNarrow`).  The search has a certificate
  instead of fuel — `searchCertified` (the recursion of `zivLoopCertified` for an arbitrary
  answer), `psiZeroTightAt_exists` from `psiZeroEncl_conv`.  In practice the first level
  answers (the fast enclosure at level `w` is `2^(−w−11)` or narrower).
* **The core** `gammaExtremumCore`: `n = 0`: `exp (lnGammaBracketEncl Z)`; `n ≥ 1`:
  `gammaReflect` with `ln Γ` on `1 − Z ⊂ (n, n + 1)` and `gammaSinOfFrac` on `Z + n ⊂ (0, 1)`
  (the integer next to `xₙ` is taken to be `−n`; the sign of `Γ(xₙ)` is `(−1)ⁿ`).
* **Proofs** (`Equiv/GammaExtremum.lean`): `psiZeroEnclAt_spec`, the widths of the three
  arguments (`gammaExtremum_lencl_zero`, `gammaExtremum_lencl_one_sub`,
  `gammaExtremum_aencl_frac`), `gammaExtremumCore_spec`, `gammaExtremumCore_coreConv`,
  `gammaExtremumPrecRoundFuel_zivSpec` (sound, complete; by `ZivSpec.of_zivCases`),
  `gammaExtremumPrecRound_eq_or`, `gamma_psiZeroAt_ne_zero`.
* **Fuel.**  Nothing is known about the arithmetic nature of the extrema.
* **Timings (2026-11-20, `az_float_families family:misc`, ms at 53 / 200 / 1000 bits,
  minimum of three runs).**  `Γ(x₀)` 1.87 / 5.27 / 45.2, `Γ(x₁)` 2.86 / 7.30 / 51.2,
  `Γ(x₁₀₀₀)` 2.20 / 3.99 / 23.6.  For comparison: the zero alone (`psiZero`) 0.72 / 3.56 /
  32.6, 1.17 / 5.03 / 37.4, 0.68 / 2.60 / 16.1, and `Γ(1/3)` 0.50 / 1.18 / 9.9, `Γ(−7/3)`
  0.74 / 1.57 / 11.4 — so an extremum costs the zero plus one `Γ`, plus what the zero costs
  more at the working precision of `Γ` (`w + 32` bits and the bits of `ln Γ`, against `p`);
  that surplus is most of the time at 53 bits and a few percent at 1000.
* **Not done.**  (b) The zero is computed to the full working precision.
  At an extremum the value depends on the argument to second order only, so half the
  precision would do; interval arithmetic does not see that, and a rigorous version needs a
  bound on `Γ″` near `xₙ` (or on `ψ′`, as `Γ″ = Γ ψ′` there).  (c) DLMF Table 5.4.1 as
  kernel-checked numerics (the BACKFILL noted in `dlmf_plan` §5.4).

### 9. The Glaisher–Kinkelin constant (DONE 2026-11-20, fuel-based, TIMED)

User request: "implement Glaisher's constant, but call it the Glaisher–Kinkelin constant to
match Wikipedia".  `glaisherKinkelinPrecRound p mode`, `glaisherKinkelin p`
(`AzBigExpFloat/GlaisherKinkelin.lean`): `A = 1.2824271291006226368753…`, `ln A = 1/12 − ζ′(−1)`;
the specification is against `DLMF.glaisherA` (§5.17, where it is Glaisher's constant).

* **Mathematics** (`Theory/Transcendental/GlaisherKinkelin.lean`): `abs_glaisherC_sub_le` — for
  `n ≥ 1`, `j ≥ 1`, `|C − (glaisherSeq n + ∑_{k=1}^{j} t_k)| ≤ |t_j|`,
  `t_k = B_{2k+2}/(2k(2k+1)(2k+2) n^{2k})` — from the expansion 5.17.5 with its integral
  remainder (`glaisherR_sub_sum`) and `|B̃_{2m}| ≤ |B_{2m}|`; `abs_glaisherTerm_le`
  (`|t_j| ≤ 16(j+1)²/4^j` for `n ≥ 4j + 4`, from `|B_{2k}| ≤ 4(2k)^{2k}`);
  `sum_mul_log_eq_log_hyper`; `glaisherA_eq_exp_zeta`.
* **Algorithm.**  At level `w`: `j = ⌊w/12⌋ + 3` terms at `n = 8j` (twelve bits a term).
  `∑_{k≤n} k ln k = ln ((n!)ⁿ/∏_{k<n} k!)`: one loop of `2n` enclosure multiplications
  (`glaisherProd`), one `Encl.powBin`, one division, one logarithm; `(6n²+6n+1)/12 · ln n`
  with `Encl.mulPos`; the terms `t_k` on enclosures (first version: exact rationals, see
  Perf 1); then `gammaExpEncl` and Ziv's loop with fuel.
* **Proofs** (`Equiv/GlaisherKinkelin.lean`): one theorem for soundness and completeness,
  `glaisherKinkelinLnEncl_aencl` — at every `w ≥ 64` the enclosure contains `C` with width
  at most `glaisherDelta w = 2|t_j| + (polynomial in w)·2^(−w)` — and
  `tendsto_glaisherDelta`; then `glaisherKinkelinCore_coreConv`,
  `glaisherKinkelinPrecRoundFuel_zivSpec`, `glaisherKinkelinPrecRound_eq_or`.
* **Timings (2026-11-20, `az_float_families family:misc,only:glaisherKinkelin`, ms).**

  | bits | 53 | 200 | 1000 | 4000 | 10000 |
  |---|---|---|---|---|---|
  | `glaisherKinkelin` | 0.74 | 1.59 | 14.2 | 350 | 4245 |
  | the products and their logarithm | 0.34 | 0.73 | 5.7 | 124 | 1204 |
  | the table of Bernoulli numbers | 0.02 | 0.10 | 2.0 | 74 | 1126 |
  | table and rational sum | 0.09 | 0.35 | 6.5 | 217 | 2996 |

  For scale: `Γ(1/3)` 0.52 / 1.24 / 10.5 / 384 / 3446, `eulerGamma` 0.09 / 0.23 / 1.46 / 12.0 /
  55.3.  The cost is that of a `Γ` at an ordinary argument, with the same bottleneck at high
  precision (the table of tangent numbers, cubic in the number of terms).
* **The ratio `n/j = 8` stays.**  From the parts at 10000 bits: `n/j = 32` (16 bits a term)
  would triple the products and save a quarter of the terms, about 5.4 s; `n/j = 4` (10 bits a
  term) about 4.7 s.  The optimum will move once the rational sum is cheaper.
* **Perf 1 (2026-11-20, user request, TIMED).**
  The exact rational sum is gone.  The terms alternate and envelop the remainder — DLMF
  2.10.4–2.10.5, already formalized (`dlmf_2_10_5_bound`), connected to `C` by
  `glaisherSeq_sub_eq` — so they are summed by `altSumLoop`, the loop of Stirling's series,
  with its width theorem `altSumLoop_width` reused as it is.  A term is
  `glaisherTermEncl`: `psiTermEncl` (the coefficient `c_{k+1} = T_{k+1}/(4^{2k+2} − 2^{2k+2})`
  of the series of `ψ`, straight from the tangent numbers) times `n²/(2k(2k+1))`
  (`glaisherTau`, `glaisherTerm_eq_tau`, `glaisherTermEncl_lencl`, `glaisher_alt`).  One
  division and three multiplications a term; no reduction of Bernoulli numbers, no powers of
  `n`, no gcd; the loop stops at the first term below `2^(−w−16)`.  Removed:
  `glaisherTermRat`, `glaisherSumRat`, `aencl_rat_pm`.  `glaisherDelta` has the same shape
  (`2|t_j|` + polynomial · `2^(−w)`).  Benchmark rows: `glaisherKinkelin`, `: products`,
  `: table`, `: terms`.

  Timings after Perf 1 (2026-11-20, `az_float_families family:misc,only:glaisherKinkelin`,
  ms):

  | bits | 53 | 200 | 1000 | 4000 | 10000 |
  |---|---|---|---|---|---|
  | `glaisherKinkelin` (before) | 0.74 | 1.59 | 14.2 | 350 | 4245 |
  | `glaisherKinkelin` (after) | 0.73 | 1.56 | 10.9 | 242 | 2740 |
  | the products and their logarithm | 0.35 | 0.73 | 5.7 | 125 | 1221 |
  | the table of tangent numbers | 0.02 | 0.08 | 1.7 | 67 | 1073 |
  | table and terms | 0.10 | 0.30 | 3.9 | 111 | 1479 |

  −23 % at 1000 bits, −31 % at 4000, −35 % at 10000; nothing at 53 and 200, where the
  products are half the time.  The sum itself went from about 1.9 s to 0.4 s at 10000 bits.
  The table was mis-read before: the 1.1 s of "the table of Bernoulli numbers" is the table
  of tangent numbers itself, not the reductions — it is still there, and it is now 39 % of
  the time at 10000 bits (the products 45 %).
* **The ratio `n/j = 8` stays** (re-examined with the new parts): at 10000 bits `n/j = 16`
  gives about 3.1 s and `n/j = 4` about 3.05 s against 2.74 s; at 1000 bits `n/j = 4` to `6`
  would gain 5 % at most, at 53 bits perhaps 15 % (and `n/j < 5` breaks the hypothesis
  `n ≥ 4j + 4` of the bound of the terms).  Estimates from the parts, not runs.
* **Perf 2 (2026-11-20, TIMED).**  The products.  Before:
  `2n` enclosure multiplications, each two rounded products.  Now `glaisherProdLo` keeps only
  lower bounds, every product rounded *down* — `f ← ⌊f · (i + 1)⌋` (a small factor),
  `w ← ⌊w · f⌋` (the one full multiplication of a step) — and the upper bounds come from the
  count of the roundings: a rounding down loses a factor of at most `e^(3u)`, so after `K/3`
  of them the number is below `f · (1 + 2Ku)`, and `glaisherUpper` is
  `⌈f · ⌈1 + 2K · 2^(−V)⌉⌉` (`K = 3n` for `n!`, `3n²` for `∏_{k<n} k!`).  Proofs: `LLow`
  (a positive lower bound within `e^lam`), `LLow.mulFloor`, `glaisherProdLo_llow`,
  `LLow.toEncl`, `glaisherProd_lencl` — the relative widths are the old ones plus `4u`, so the
  rest of `glaisherKinkelinLnEncl_aencl` stands.  The values at all the tested precisions
  are unchanged.

  Timings after Perf 2 (2026-11-20, same benchmark, ms):

  | bits | 53 | 200 | 1000 | 4000 | 10000 |
  |---|---|---|---|---|---|
  | `glaisherKinkelin` (first version) | 0.74 | 1.59 | 14.2 | 350 | 4245 |
  | `glaisherKinkelin` (after Perf 1) | 0.73 | 1.56 | 10.9 | 242 | 2740 |
  | `glaisherKinkelin` (after Perf 2) | 0.63 | 1.27 | 8.8 | 176 | 2076 |
  | the products and their logarithm | 0.23 | 0.46 | 3.2 | 63 | 605 |
  | the table of tangent numbers | 0.02 | 0.08 | 1.7 | 65 | 1049 |
  | table and terms | 0.09 | 0.29 | 3.8 | 106 | 1406 |

  The products row is halved at every precision (0.35 → 0.23, 5.7 → 3.2, 1221 → 605); the
  constant is 14–27 % faster than after Perf 1 and 15–51 % faster than the first version
  (−38 % at 1000 bits, −51 % at 10000).  `Γ(1/3)` for scale: 0.52 / 1.24 / 10.5 / 384 / 3446.
  The ratio `n/j = 8` stays: at 10000 bits `n/j = 16` comes out equal by the parts (2.08 s),
  at 1000 bits worse.
* **Perf 3 (2026-11-20, TIMED): the table of tangent numbers.**  The step of the table,
  `T_j ← (j − k) T_{j−1} + (j − k + 2) T_j`, was two products by a small number and a sum:
  three passes over the limbs and three arrays.  It is now `AzNat.linComb` (`AzNat/LinComb`):
  one fused pass, the one the half-binary GCD already had with its proof (`linCombLimbs`,
  `linCombLimbs_add`).  The table is the same array, so `Γ`, `ψ`, the polygamma functions and
  the Bernoulli numbers gain too.  The table alone (`az_rat_bernoulli`, ms):

  | `m` | 100 | 200 | 400 | 837 | 1700 |
  |---|---|---|---|---|---|
  | before | 2.13 | 13.6 | 104 | 1030 | 10124 |
  | after | 1.74 | 9.7 | 66.6 | 592 | 5359 |

  and the constant (ms):

  | bits | 53 | 200 | 1000 | 4000 | 10000 |
  |---|---|---|---|---|---|
  | `glaisherKinkelin` (after Perf 2) | 0.63 | 1.27 | 8.8 | 176 | 2076 |
  | `glaisherKinkelin` (after Perf 3) | 0.57 | 1.19 | 8.0 | 157 | 1670 |
  | the products and their logarithm | 0.25 | 0.48 | 3.2 | 65 | 622 |
  | the table of tangent numbers | 0.02 | 0.06 | 1.2 | 41 | 602 |
  | table and terms | 0.09 | 0.30 | 3.3 | 84 | 1008 |

* **Perf 4 (DONE 2027-01-01, from a note of the Malachite project): one exponential, no logarithm.**
  The expansion is taken at `n = 2^m` (`hyperLog`), so `ln n = m ln 2`.  With `H = ∏_{k<n} k^k` and
  `H / 2^e` in `[1, 2)`, `A = (H / 2^e) exp v`, `v = n²/4 − (6m(n² − n) + m − 12e)/12 · ln 2 − S`, and
  `|v| < 1/2` (`glaisherKinkelinParts`, `hyper_mul_exp`).  The note has `exp (n²/4 − S)` and a root of a
  power of `2`; here both are in `v`, so the exponential is of a small number.
  - **The product** (`hyperLow`): `∏_a L_a^a = (∏_a (L_{2a}L_{2a+1})^a)² ∏_a L_{2a+1}`, `2n` products,
    nearly all short: exact natural numbers in the first levels, then floats, exact up to `V` bits and
    rounded down above (`mulLow`).  Tried first: the product of the `P_i` (the `k` with bit `i` set) as
    exact integers, as in the note; it is a little faster at 53 bits but it grows like `n²`
    (211 ms against 43 ms at `n = 32768`, 10000 bits).
  - **The parameters**: `n` the least power of `2` above `w`, above `4w` from `w = 2048` on; `w/13 + 3`,
    resp. `w/18 + 3` terms.  Measured totals at `n > cw`, `c = 1, 2, 4, 8, 16`: 3.98 / 4.29 / 5.42 / 8.35 /
    14.4 ms at 1000 bits, 803 / 617 / 503 / 537 / 707 ms at 10000.
  - **Proofs** (`Equiv/GlaisherKinkelin.lean`): `hyperLow_llow`, `hyperSum_aencl`, `hyper_scaling`,
    `hyper_identity`; the widths by the calculus of `Equiv/EnclGeom.lean` (`hyperFst_lw`, `hyperSnd_tw`),
    in place of the explicit `glaisherDelta`.  Removed: `glaisherProdLo`, `glaisherProd`, `glaisherDelta` and
    what belonged to them.
  - The Barnes `G`-function takes `ln A = ln (H / 2^e) + v` from the same parts
    (`glaisherKinkelinLnEnclWith`), on its own table.
  - Checked against mpmath: 16 precisions from 1 to 1500 bits, `Floor`, `Ceiling`, `Nearest`, with the
    comparison tags.
  - Timings (2027-01-01, ms at 53 / 200 / 1000 / 4000 / 10000 bits; the machine was busy, so they are rough):

  | | 53 | 200 | 1000 | 4000 | 10000 |
  |---|---|---|---|---|---|
  | `glaisherKinkelin` (before) | 0.59 | 1.19 | 7.9 | 154 | 1657 |
  | `glaisherKinkelin` (after) | 0.31 | 0.62 | 4.0 | 59 | 582 |
  | `: products` (after) | 0.05 | 0.08 | 0.7 | 11 | 110 |
  | `: table` (after) | 0.01 | 0.05 | 0.9 | 13 | 210 |
  | `: terms`, with the table (after) | 0.08 | 0.27 | 2.4 | 51 | 457 |

  The note also suggests a smaller cutoff for `gammaSpecialFast?` at low precision; not changed, ours
  (`8p + 2048`) was measured.

  From the first version: −22 % at 53 bits, −44 % at 1000, −61 % at 10000.
* **Not done.**  (a) The table is still 36 % at 10000 bits.  The fused pass is at one boxed
  limb and two wide products a limb, so what is left is less work, not a faster pass: (i) a
  *truncated* table — the recurrence has non-negative coefficients, so lower bounds rounded
  down with a counted error (as in Perf 2) are stable, and the term `k` of an asymptotic series
  needs `T_k` only to about `w (1 − k/j)` bits; by the sizes that is about a third of the limb
  work at 10000 bits, but the table becomes a table of enclosures, a new interface for every
  series that reads it; (ii) several passes of the recurrence in one (coefficients below `2^64`
  for four passes at these `m`): exact, the same interface, perhaps a factor of two, a new
  proof of the merged recurrence.  (b) Whether `A` is irrational is open, so the fuel stays.
* **DLMF.**  The decimals of 5.17.6 are backfilled with this function:
  `dlmf_5_17_6_numerics` (`Texts/DLMF/Chapter5/Section17Numerics.lean`), the enclosure at level 72
  evaluated in the kernel in about a minute.
* The benchmark `az_float_families` takes `only:<text>` to run the rows whose name contains
  the text.

### File layout of the logarithms of `Γ` and `B` (2026-11-18)

User request, for consistency: one file per function family.  `AzBigExpFloat/LnBeta.lean` and
`LnBetaRat.lean` (with `Equiv/`, `Tests/`) hold both `lnBeta…` and `lnAbsBeta…` (they were
first named `LnAbsBeta…`), and `AzBigExpFloat/LnGamma.lean`, `LnGammaRat.lean` now hold `lnGamma…`
and `lnAbsGamma…` — the former `LnAbsGamma…` files are appended as a second section (in the
test files as namespaces `LnAbsGammaTests`, `LnAbsGammaRatTests`, since both halves have their
own private helpers).  No function or theorem was renamed.  One declaration moved to break a
cycle: `lnGammaRatEncl` and `lnGammaRatEncl_spec` are now in `LnGammaBracket` (and its
`Equiv`), so that `GammaRat` no longer imports `LnGammaRat`, which imports `GammaRat` for the
sine of the reflection formula.  Mentions of `LnAbsGamma`/`LnAbsBeta` files in older sections
of this document were rewritten to the new names.

### Perf 14. Lambert `W₀`: the top of the `Float` range (DONE 2026-11-17)

Reported from the Malachite port.  `seedFloat` rejected only arguments whose `Float`
conversion overflows; but in `halleyFloat` the product `(w + 2) f` overflows earlier, the
denominator is infinite, every step is `0`, and the start value `ln x − ln (1 + ln x)` came
back as the seed.  Measured (seed error against the 200-bit result): `2^(−44)` up to
`2^1021`, `2^(−6)` at `2^1022` and `2^1023` — so the affected range is about
`[2^1021.5, 2^1024)`, narrower than reported, but there the candidate missed and the bisection
fallback ran: `W₀ (3·2^1021)` took 224 ms at 53 bits and 854 ms at 200 (0.7 and 1.3 ms just
below).

* **Fix**: `seedFloat` answers `none` above `2^1000` (the cutoff of the port, which makes the
  two implementations identical), so `logSeed` serves those arguments: 1.6 ms at 53 bits,
  2.2 ms at 200.  The price: `logSeed` costs about 0.7 ms more than the `Float` seed, now also
  on `(2^1000, 2^1021]` where the `Float` seed was still good (0.7 → 1.6 ms at 53 bits).
  Reordering the step to avoid the overflow would keep the cheap seed there; not done, for
  the sake of the identity with the port.
* Rows `W0 3*2^k` in `az_float_lambert_extreme`; tests in `Tests/LambertW.lean`.

## The omega constant `Ω = W₀(1)` (DONE 2026-11-20, fuel-free, TIMED)

User request: "add the omega constant, W(1)?  Is there any faster way of evaluating that just
using the general Lambert W implementation?"

* `omegaConstantPrecRound p mode`, `omegaConstant p` (`AzBigExpFloat/OmegaConstant.lean`);
  `omegaConstantPrecRound_eq`: `= roundVal p mode (W₀ 1)`, every precision and mode, no fuel
  (`Equiv/OmegaConstant.lean`, with `Ω e^Ω = 1`, `e^(−Ω) = Ω`, `Ω + ln Ω = 0`, `Ω > 0`,
  `irrational_lambertW0_one`).
* **The faster way is already in the library**: `Ω = ω(0)`, the Wright function at `0`.
  `lambertW0PrecRound` runs Halley's iteration on `w e^w = x` and verifies by the mean value
  theorem — about 3.5 exponentials; `wrightOmegaPrecRound` solves `y + ln y = x` by Newton
  steps up to half the bits and one enclosure of the residual at full precision, which is
  also the last Newton step — about two logarithms.  Earlier timings (different days, same
  machine): `W₀(1)` 0.43 / 1.03 / 3.13 ms at 53 / 200 / 1000 bits, `ω` at an ordinary argument
  0.32 / 0.53 / 1.52.  So the constant is `wrightOmegaPrecRound zero`, nothing new to prove
  but `ω(0) = W₀(1)`.
* **Nothing faster is known.**  `Ω` has no series of the hypergeometric kind (it is not a
  period; nothing to split binarily), so every method is an iteration on `Ω = e^(−Ω)` whose
  last step needs one exponential or logarithm at full precision; the present scheme is that
  step plus the steps below half precision.  A dedicated version could save only constants
  (the seed is the fixed number, the enclosure of the argument `0` is trivial) — not done.
* Transcendence (Lindemann: `Ω` algebraic would make `e^Ω = 1/Ω` algebraic) is not formalized:
  the library has `e^q` transcendental for a rational `q ≠ 0` only.
* Tests `Tests/OmegaConstant.lean`: decimals to 300 bits, five modes, agreement with
  `lambertW0PrecRound one` at eight precisions and three modes.
* **Timings (2026-11-20, compiled, `az_float_families family:misc,only:omegaConstant`, ms per
  call, median of 3).**

  | bits | 53 | 200 | 1000 | 4000 | 10000 |
  |---|---|---|---|---|---|
  | `omegaConstant` | 0.39 | 0.54 | 1.51 | 7.03 | 25.2 |
  | `lambertW0PrecRound` at `1` | 0.63 | 1.19 | 3.05 | 11.9 | 43.0 |

  So 0.62 / 0.46 / 0.49 / 0.59 / 0.59 of the general `W₀`; the same as `ω` at any ordinary
  argument (`ω(1/3)`: 0.33 / 0.56 / 1.62 / 7.49 / 25.5 in the same run).

## The Barnes `G`-function (DONE 2026-11-20, fuel-based, TIMED)

User request: "implement the Barnes G function".  `barnesGPrecRound x p mode`, `barnesG x`,
`barnesGPrecRoundFuel` (`AzBigExpFloat/BarnesG.lean`); bracket `AzBigExpFloat/BarnesGBracket.lean`.

* **Method.**  Shift `x` to `Y = x + N > n + 1` (`n = 8j`, `j = w/12 + 3`: the parameters of
  the Glaisher–Kinkelin constant) by `G(x) = G(Y) ∏_{j<N} (x + j)^(j+1) / Γ(Y)^N`, and use
  DLMF 5.17.5 at `y = Y − 1`:

    `ln |G(x)| = y²/4 + (x − 1) ln Γ(Y) − (y (y + 1)/2 + 1/12) ln y − ln A − μ(y) + ln P`.

  The form of 5.17.5 with `z Ln Γ(z + 1)` was chosen because its series is the one of the
  constant (`glaisherTermEncl`, `altSumLoop`), and `y − N = x − 1` makes the two `ln Γ` one.
  `ln Γ(Y)`: Stirling (`stirlingEnclWith`) on the same table of tangent numbers; `ln A`:
  `glaisherKinkelinLnEncl w`; `P`: `barnesProd`, `2N` enclosure products (suffix products),
  with the parity of the negative factors = the sign of `G(x)`.  `V = w + 3 eb + 64`.
* **Special values**: `NaN`; `G(+∞) = +∞`; `G(−∞) = NaN`; **zeros at `0, −1, −2, …` exactly**;
  positive integers `n ≤ max 64 ⌊√(4p + 64)⌋` exactly (`barnesGNat`, `∏_{k ≤ n−2} k!`).
* **Theory** (`Theory/Transcendental/BarnesG.lean`).  `barnesGR x = (barnesG x).re`; `G` is real on the
  reals (`barnesG_ofReal`), positive for `x > 0`, `0` at `−m` (`tprod` with a zero factor),
  `barnesGR_add_one`, `barnesGR_eq_shift`, `log_barnesGR_add_one`.  **New: the expansion with
  its remainder at a real `y > 0`.**  The constant had it at the integers only (through
  Euler–Maclaurin, DLMF 2.10.5).  Here from `glaisherR_sub_sum`:
  `ρ_j(y) = −∫₀^∞ B̃_{2j+2}(t)/(y + t)^{2j+1} dt / ((2j+1)(2j+2))`; since the term `t_j` is the
  same integral with `B_{2j+2}` for `B̃`, `ρ_{j−1} = ∫ (B_{2j+2} − B̃_{2j+2})/(y + t)^{2j+1} /
  ((2j+1)(2j+2))` has one sign (`periodicBernoulli_sub_sign`): `barnesRho_pred_eq`,
  `barnesRho_sign`, `barnesRho_enveloping`.
* **Soundness at every level** (`Equiv/BarnesGBracket.lean`): `barnesGLnEncl_spec`,
  `barnesGCore_spec`; with `altSumLoop_isEncl` (the alternating loop encloses — generic; the
  constant had only the width theorem), `barnesProd_spec`, `barnesShift_spec`.
* **Convergence** (`Equiv/BarnesGWidth.lean`): `barnesGCore_coreConv`.  The intermediate values
  grow with the level (`Y ~ w`, `P` a product of `~w` factors), and the widths of Stirling's
  tail `(9/10)^(2M−1)` and of the last term `4^(−j)` are not `poly · 2^(−w)`.  So a **calculus
  of geometrically small widths** was written once (`Equiv/EnclGeom.lean`): `GS f`
  (`|f w| ≤ P(w) ρ^w`, `P` polynomially bounded, `ρ < 1`), `AW`/`LW`/`TW` (enclosures of
  level-dependent values with `GS` absolute / relative widths, or widths only tending to `0`)
  and their operations at a precision `V w ≥ w + 64` (`AW.add`, `AW.mulPosClamp`, `LW.mul`,
  `LW.ln`, …).  With it the three pieces with content — `barnesProd_lencl`,
  `barnesStirling_aw` (from `lnGammaStirlingEncl_width'`), `barnesSum_aw` (from
  `altSumLoop_width`) — are short, and the assembly `bgL_tw` is a dozen lines.  The value of
  the enclosure is never matched against `ln |G|` in the width proof: `AEncl.of_isEncl` takes
  it from the soundness theorem.  (The constant's width proof, done by hand, is 400 lines.)
* **Specification** (`Equiv/BarnesG.lean`): `Spec.barnesG`, `barnesGPrecRoundFuel_zivSpec`
  (`D`: the arguments that are not finite and the integers `≤ 64`; `N = ∅`),
  `barnesGPrecRound_eq_or`.  The arithmetic nature of `G` at non-integers is unknown (even
  `G(1/2)`, which is `A^(−3/2)` times known numbers), so the fuel stays.
* **Limits.**  (a) Negative `x`: `N ≈ |x| + n`, cost linear in `|x|`; no reflection formula in
  elementary functions (it needs the Clausen integral) — but see Perf 2 below.  (b) Cost: `ln A` is recomputed at
  every call (its products and series), plus `2N` enclosure products and two series — about
  2.5 constants by the count of operations; to be measured.  Sharing the products with the
  constant (anchor at an integer) and one-sided products as in Perf 2 of the constant are the
  obvious improvements; not done.  (c) No `ln G`, no rational argument yet.
* Tests `Tests/BarnesG.lean`: special values, zeros, exact integers up to `64`, `65` and `70`
  through the loop, half-integers with their signs, 200 bits of `G(1/2)`, tiny arguments,
  `G(201/2)`, `G(−41/2)`.
* **Timings (2026-11-20, compiled, `az_float_families family:misc,only:barnesG`, ms per call,
  median of 3).**

  | bits | 53 | 200 | 1000 | 4000 |
  |---|---|---|---|---|
  | `G(1/2)` | 1.91 | 3.68 | 25.4 | 526 |
  | `G(−5/2)` | 1.60 | 3.42 | 25.2 | 527 |
  | `G(201/2)` | 1.19 | 2.79 | 23.4 | 519 |
  | `G(−41/2)` | 1.78 | 3.40 | 25.0 | 528 |
  | `G(5001/2)` | 1.13 | 2.16 | 14.6 | 324 |
  | `glaisherKinkelin` (same run) | 0.58 | 1.18 | 7.9 | 156 |

  So about 3.2–3.4 constants at 1000 and 4000 bits (estimated 2.5).  `G(5001/2)` needs no
  shift up to about 4000 bits (`x > n + 1`, `n = 8j`): the difference to `G(1/2)`, about
  11 ms at 1000 bits and 200 ms at 4000, is the shift — the `2N` enclosure products of
  `barnesProd` and their logarithm.  The rest is `ln A` (one constant) plus Stirling and the
  series at `Y`.  The negative arguments cost the same as the positive ones of the same size.
* **Perf 1 (2026-11-20, user request "try both speedups", TIMED).**  (a) **The shift products
  rounded down** (`barnesProdLo`): lower bounds of `S ← S |x + j|`, `W ← W S`, each product
  rounded down, the upper bound of `P` from the count of the roundings (`glaisherUpper` with
  `K = 14 N²`; proofs `barnesFrac_spec`, `barnesProdLo_llow`, `barnesProdLo_lencl`,
  `sq_mul_half_pow_le`).  `|x + j|` is the exact sum when it has at most `2V` bits
  (`barnesFrac`; `exactAdd`), so `S |x + j|` is a short multiplication: one full
  multiplication a step instead of four.  (b) **Sharing with `ln A`.**  The products of the
  constant (`n!`, `∏ k!`) and those of the shift (`∏ (x + j)^(j+1)`) are different numbers for a
  non-integer `x`, so there is nothing to share there (my suggestion was wrong); what the two
  share is the **table of tangent numbers** (`glaisherKinkelinLnEnclWith w T`: the constant on a
  given table; `glaisherKinkelinLnEncl w` is it on its own table), now computed once for the
  three series.  (c) **No level guard, more fuel for a negative argument** (user: "I prefer
  hanging to a spurious NaN").  The guard `N ≤ 64 w` is gone — it also forced a level of about
  `|x|/64` bits for a negative `x` (`G(−10⁴)` at 53 bits needed `w ≈ 160`), though the
  precision `V = w + 3 eb + 64` already covers the products at every level (`bgN_sq_le`) —
  and `barnesGFuel x p` gives a negative argument `64` more doublings.  A test at `−2001/2`
  (shift ≈ 1000).
* **Timings after Perf 1** (same benchmark, ms; before in parentheses):

  | bits | 53 | 200 | 1000 | 4000 |
  |---|---|---|---|---|
  | `G(1/2)` | 1.60 (1.91) | 3.05 (3.68) | 19.8 (25.4) | 387 (526) |
  | `G(−5/2)` | 1.48 (1.60) | 2.98 (3.42) | 20.3 (25.2) | 387 (527) |
  | `G(201/2)` | 1.20 (1.19) | 2.64 (2.79) | 19.2 (23.4) | 383 (519) |
  | `G(−41/2)` | 1.53 (1.78) | 3.01 (3.40) | 20.5 (25.0) | 391 (528) |
  | `G(5001/2)` (no shift) | 1.15 (1.13) | 2.16 (2.16) | 13.7 (14.6) | 282 (324) |
  | `glaisherKinkelin` (same run) | 0.61 | 1.21 | 8.2 | 161 |

  `G(1/2)`: −22 % at 1000 bits, −26 % at 4000.  The shift (`G(1/2) − G(5001/2)`) went from
  11 to 6.2 ms at 1000 bits and from 200 to 105 at 4000 — halved, not quartered: the
  logarithm of `P` and the additions stay, and `W S` is a full product.  The shared table
  saved 0.9 ms at 1000 bits and 42 ms at 4000 (`G(5001/2)`).  Now about 2.4 constants.
* **Perf 2 (DONE 2027-01-01, from a note of the Malachite project).**  Supersedes the limits (a)–(c)
  above.  (a) **Series combined**: Stirling's series is put into the expansion at `y = x + N − 1`
  (`log_barnesGR_shift`), and the two sums `μ(y)`, `ν(y)` share the list of the terms `q_k`
  (`barnesQList`; `ν` has `q_{k+1}/(2k)`).  Three logarithms in place of five: `ln y`, `ln 2π`, and
  `ln (P / (H/2^e))` with the constant in its parts.  (The note has two, with `P` and `A` outside the
  exponential; the third one is the price of a bracket in the logarithm, which the `ln G` functions
  need.)  (b) **The product of a short argument** `x = a/D` by pairs, as for the constant
  (`barnesProdNum`), with a larger shift (`hyperLog`, `hyperTerms`).  A float counts as short by its
  value, not by its precision.  (c) **Reflection** for `x = u − m`, `m > w + 200`:
  `|G(x)| = G(2 − x) G(u)/G(2 − u) (sin(πu)/π)^m` (`barnesGR_reflect`, `barnesGR_sign`).  At a fixed `x` it
  is used at small levels only, so the proof of convergence concerns the direct bracket.  (d) **Tiny
  arguments** by the test of `1/Γ` (`barnesGR_near_zero`: `x < G(x) < x + x²`).
  The convergence proof has one new generic piece, `altTable_aw` (an alternating sum on a table of
  terms).  Checked against mpmath: 675 results, 15 arguments, precisions 1–300, three modes, `G` and
  `ln |G|`, floats and rationals.
* **Timings after Perf 2** (2027-01-01, ms; busy machine, rough.  Before: 2026-11-20, 2026-11-23):

  | bits | 53 | 200 | 1000 | 4000 |
  |---|---|---|---|---|
  | `G(1/2)` | 0.94 (1.60) | 1.70 (3.05) | 9.4 (19.8) | 112 (387) |
  | `G(1/3)`, float of full precision | 1.01 | 2.22 | 14.0 | 260 |
  | `G(1/3)`, rational | 0.92 (1.54) | 1.70 (3.20) | 9.4 (20.9) | 127 (388) |
  | `G(−41/2)` | 1.05 (1.53) | 1.91 (3.01) | 10.1 (20.5) | 112 (391) |
  | `G(−1000000000001/2)` | 2.7 | 4.4 | 23 | 216 |
  | `G(3·2^−1000000)` | 0.004 | 0.003 | 0.005 | 0.011 |
  | `ln |G(1/2)|` | 1.5 | 4.7 | 12.8 | 119 |

  Lower precision for the smaller terms of the series: done the same day, see “The series and the
  rising product of the `Γ` family” at the end of this file.
* **The rational argument (2026-11-22, user request, TIMED 2026-11-23).**
  `barnesGRatPrecRound q p mode`,
  `barnesGRat q p`, `barnesGRatPrecRoundFuel` (`AzBigExpFloat/BarnesGRat.lean`).  The bracket was
  made generic first: it takes a `BarnesIn` (the enclosures `X V` of the argument, the shift,
  the factors `frac V k`, the bits `eb`) — `barnesGLnEnclOf`, `barnesGCoreOf`,
  `barnesGApproxOf` — and the proofs a `BarnesArg A xv` (width of `X V` at most `2^(−V)`; the
  shift beyond `n + 1` and at most `n + C`; the factors within `e^(10u)` with their signs):
  `barnesGLnEnclOf_spec`, `barnesGCoreOf_spec`, `barnesGCoreOf_coreConv`.  A float is one
  instance (`barnesIn`, `barnesArg_float`; the float theorems are corollaries, the values are
  unchanged), a rational the other (`barnesRatIn`, `barnesArg_rat`): enclosures by the
  roundings at `V + eb + 32` bits; shift from `⌊|q|⌋`; **the factors `|q + k| = |N + kD| / D`
  with the integer exact and short and one lower bound of `1/D`** for all `k`
  (`barnesRatFrac`), so a step is still one short and one full multiplication.  (The count
  constant of the upper bound went from `14 N²` to `16 N²` for the `10u` of the factors.)
  Zeros and integers as for floats; `barnesGRatPrecRoundFuel_zivSpec`
  (`Equiv/BarnesGRat.lean`).  Tests `Tests/BarnesGRat.lean`; benchmark row `barnesGRat`.

  Timings (2026-11-23, same benchmark, one run, ms):

  | bits | 53 | 200 | 1000 | 4000 |
  |---|---|---|---|---|
  | `barnesG 1/2` | 1.51 | 2.91 | 19.5 | 375 |
  | `barnesG 5001/2` (no shift) | 1.12 | 2.14 | 13.3 | 273 |
  | `barnesGRat 1/2` | 1.52 | 3.09 | 20.9 | 411 |
  | `barnesGRat 1/3` | 1.54 | 3.20 | 20.9 | 388 |
  | `barnesGRat −7/3` | 1.55 | 3.12 | 20.9 | 388 |
  | `barnesGRat 301/3` | 1.18 | 2.69 | 20.1 | 384 |
  | `barnesGRat 15001/3` (no shift) | 1.13 | 2.09 | 12.8 | 249 |

  The rational function costs 4–7 % more than the float one at an argument of the same size
  (the factor `|N + kD| · ⌊1/D⌋` is long where the float's exact `x + k` is short), nothing
  more where there is no shift.  The float rows are 2–3 % below the run of 2026-11-20: the
  generic bracket and the constant `16 N²` cost nothing.
* **`ln |G|` and `ln G` (2026-11-23, user decision, TIMED 2026-11-23).**
  Measured (ms at 53 / 200 / 1000 / 4000 bits): `lnAbsBarnesG 1/2` 1.43 / 2.84 / 18.8 / 370
  (`barnesG`: 1.46 / 2.89 / 19.6 / 376),
  `5001/2` 0.99 / 1.88 / 12.4 / 269, `lnAbsBarnesGRat 1/3` 1.42 / 2.91 / 20.2 / 387 — the
  bracket without the final exponential, 2–9 % below `barnesG`.  `lnAbsBarnesGPrecRound`
  (value, comparison, sign of `G`), `lnAbsBarnesG`, `lnBarnesGPrecRound`, `lnBarnesG`, and the
  same for a rational (`…Rat…`), each with a `…Fuel` variant (`AzBigExpFloat/LnBarnesG.lean`).  The
  enclosure of `ln |G|` of the bracket is rounded directly by `lnAbsLoop` (the loop of
  `ln |B|`).  One driver for both argument types, `lnAbsBarnesGKind`, on a class of the
  argument (`barnesKind`, `barnesRatKind`): a zero of `G` (`−∞`), a positive integer `≤ 64`
  (`lnPrecRound` of the exact integer `G(n)`: `0` at `1, 2, 3`, no fuel), or general (the
  loop).  `ln G` is `NaN` where `G < 0`.  Proofs (`Equiv/LnBarnesG.lean`): pointwise
  `lnAbsBarnesGKind_exact/_main/_complete`, `lnBarnesGKind_main/_complete`
  (`barnesGLnEnclOf_conv` gives the convergence), then the generic
  `lnAbsBarnesG_zivSpec_of` / `lnBarnesG_zivSpec_of` and the four specifications
  `lnAbsBarnesGPrecRoundFuel_zivSpec`, `lnBarnesGPrecRoundFuel_zivSpec`,
  `lnAbsBarnesGRatPrecRoundFuel_zivSpec`, `lnBarnesGRatPrecRoundFuel_zivSpec` — `D`: not
  finite, or an integer `≤ 3`; **`N`: the integers `4, …, 64`, where `ln G(n)` is irrational**
  (`irrational_log_barnesGR_int`) — and the sign theorems.  Where `|G(x)| = 1` at a
  non-integer the value `0` is a boundary and the fuel ends the loop.  Tests
  `Tests/LnBarnesG.lean`; rows `lnAbsBarnesG`, `lnAbsBarnesGRat`.
  Policy agreed with the user: `ln` forms where the function is computed as the exponential
  of a log enclosure (Γ, Beta, Barnes `G`; Pochhammer still open), not elsewhere.
* Not done: computing the shift products with a product tree (they are a sequential
  recurrence); a reflection formula (Clausen integral) for very negative `x`.

## The `q`-gamma function (DONE 2026-11-23, fuel-based, TIMED)

User request (2026-11-23): `Γ_q(x)`, with the four combinations of a float or a rational for
the base and for the argument.

* **The function.**  For `0 < q < 1` (DLMF 5.18.4)
  `Γ_q(x) = (1 − q)^(1−x) ∏_{k ≥ 0} (1 − q^(k+1))/(1 − q^(x+k))`; `Γ_1 = Γ`; for `q > 1`
  `Γ_q(x) = Γ_{1/q}(x) q^((x−1)(x−2)/2)` — the usual continuation in the base, which keeps
  `Γ_q(x + 1) = (q^x − 1)/(q − 1) Γ_q(x)` and `Γ_q(n + 1) = ∏_{k ≤ n} (1 + q + ⋯ + q^(k−1))`.
  The real function is `DLMF.qGammaReal` (`Theory/Transcendental/QGamma.lean`), with
  `qGamma_ofReal_eq` (it is DLMF's `qGamma` at a real argument for `q < 1`),
  `qGammaR_eq_trunc` (the product of `K` factors and the two tails), `qPochR_bounds`
  (`1 − a/(1 − p) ≤ (a; p)_∞ ≤ 1`) and `qGammaReal_nat` (the `q`-factorial, every base).
* **Names** (`AzBigExpFloat/QGamma.lean`): `qGammaPrecRound q x p mode`, `qGamma q x` (floats);
  `qGammaFloatRatPrecRound`, `qGammaFloatRat` (float base, rational argument);
  `qGammaRatFloatPrecRound`, `qGammaRatFloat` (rational base, float argument);
  `qGammaRatPrecRound`, `qGammaRat` (rationals); each with a `…Fuel` variant.  One function
  `qGammaOf` on a `QBase` and a `QArg` (enclosures, the padding of the precision, the class
  of the argument) carries the four.
* **Special values.**  `NaN` for a base that is `NaN`, `≤ 0` or `+∞`; at the base `1` the
  function is `gammaPrecRoundFuel` / `gammaRatPrecRoundFuel`.  Otherwise as for `Γ`:
  `Γ_q(+∞) = +∞`, `Γ_q(−∞) = NaN`, `Γ_q(0) = +∞`, `NaN` at `−1, −2, …`.
* **Exact values** (`qGammaExact?`): at a positive integer `n` the value is a rational
  number, formed (`qFactorialRat`) and rounded (`ofAzRatRound`) for `n ≤ 2` and, for
  `n ≤ 2^20`, when `(n−1)(n−2)/2 · (bits of the numerator and the denominator of q)` is at
  most `4p + 2^17` (a float base: exponent at most `2^17` in absolute value).  Above that the
  value has far more than `p` bits and goes through the loop.  Without this a value such as
  `Γ_{1/2}(5) = 315/64` would be a rounding boundary the loop cannot leave.
* **The bracket** (`AzBigExpFloat/QGammaBracket.lean`, `qGammaCoreOf` on a `QGammaIn`): with
  `p = q` or `1/q` below `1`, the loop `qProdLoop` multiplies `K` factors as enclosures (the
  powers `p^(k+1)`, `p^(x+k)` from `p` and `p^x = exp(x ln p)`, the numerator, the absolute
  value of the denominator and the parity of its negative factors — the sign); the tails by
  `1 − a/(1 − p) ≤ (a; p)_∞ ≤ 1`; then
  `ln |Γ_q(x)| = (x − 1)(−ln(1 − p)) + ln(quotient) [+ ((x−1)(x−2)/2) ln q]` and
  `gammaExpEncl`, as for `Γ` and `G`.  `K = shift + ⌈(0.7 (w + 64) − ln(1 − p))/ln(1/p)⌉`
  (`qGammaTerms`), precision `V = w + eb + 2 log₂ w + 64` with `eb` from the bits of `x`, of
  `1/(1 − p)` (three times: cancellation in `1 − p^k` and the number of factors) and of
  `ln(1/p)`.
* **Proofs.**  `Equiv/QGammaBracket.lean`: `qGammaVal`, `QGammaArg`, `qProdLoop_spec`,
  `qGammaLnEnclOf_spec`, `qGammaCoreOf_spec` (no hypothesis on the poles: there the bracket
  answers nothing).  `Equiv/QGammaWidth.lean` in the calculus of `Equiv/EnclGeom.lean`
  (additions `PB.of_eventually_le`, `AW.neg`, `AW.toLW_of_pos`, `LW.congr'`, `AW.of_level`,
  `GS.congr`): the factors `|1 − p^(x+i)|` are bounded below off the poles
  (`exists_pos_le_abs_one_sub_rpow`), which controls the cancellation (`qFactor_lencl`,
  `qProdLoop_lencl`); `K` is polynomially bounded and `p^K ≤ e^(−0.7 w)` (`qgK_bounds`,
  `gs_pow_qgK`); `qGammaLnEnclOf_conv`, `qGammaCoreOf_coreConv`.  `Equiv/QGamma.lean`:
  `Spec.qGamma`, `QBaseSpec`, `QArgSpec`, `QExact`, `qGammaOf_eq_or_loop`, `qGammaOf_main`,
  `qGammaOf_complete`, **`qGammaOf_exact`** (correct at every fuel on the exact class, dyadic
  value or not), `qGamma_zivSpec_of`, `qGamma_zivSpec_sides` (one proof for the four), and
  **`qGammaPrecRoundFuel_zivSpec`**, **`qGammaFloatRatPrecRoundFuel_zivSpec`**,
  **`qGammaRatFloatPrecRoundFuel_zivSpec`**, **`qGammaRatPrecRoundFuel_zivSpec`**: `D` is the
  trivial class (`QTrivial`) and the exact class at a dyadic base, `N = ∅`.  Also
  `IsDyadic.add`, `IsDyadic.mul`, `IsDyadic.pow`, `isDyadic_qFactorial`.
* **Fuel** (`qGammaFuel`): that of `Γ`, and `64` more doublings for a negative argument.
* **Cost and limits.**  `K ≈ 0.7 w/|ln q|` steps of six interval multiplications: fast away
  from the base `1`, slow near it (`K ∼ 1/|q − 1|`; a base within `2^(−40)` of `1` does not
  finish) — an expansion in `1 − q` (Moak's asymptotic series, or Euler–Maclaurin on
  `∑ ln(1 − q^(x+k))`) would be the way there.  A negative `x` adds `|x|` steps.  Possible
  speed-up, not done: lower bounds with a counted upper bound (as `barnesProdLo`) in place of
  enclosures, about half the multiplications.
* **`ln` forms (DONE 2026-11-23, TIMED)**: `AzBigExpFloat/LnQGamma.lean`, eight functions —
  `lnAbsQGamma…` (the rounding of `ln |Γ_q(x)|` and the sign of `Γ_q(x)`) and `lnQGamma…`,
  each for the four float/rational combinations (`…`, `…FloatRat`, `…RatFloat`, `…Rat`), with
  `…PrecRound`, `…PrecRoundFuel` and to-nearest forms.
  * One driver `lnAbsQGammaOf` on a `QBase` and a `QArg`: `+∞` at `0` and the poles,
    `lnRatPrecRound` of the exact `q`-factorial where `qGammaExact?` forms it (no fuel),
    else `lnAbsLoop` on `qGammaLnEnclOf` — the enclosure whose exponential is the bracket of
    `Γ_q`, so no new bracket and no new width proof.
  * **Conventions are those of `ln Γ`**, which the functions are at the base `1`
    (`lnAbsGammaPrecRoundFuel`, `lnGammaPrecRoundFuel`, rational versions): `ln |Γ_q|` is
    `+∞` at `x = ±∞`, `0` and the poles, with the sign `true`; `ln Γ_q` is `ln |Γ_q|` for
    `x ≥ 0` and `NaN` for every `x < 0` (also where `Γ_q(x) > 0`), defined as such
    (`if x < 0 then NaN else (lnAbs…).1`).  This differs from `lnBarnesG`, which is the
    logarithm wherever `G ≥ 0`; here agreement with `lnGamma` across `q = 1` decided.
  * Specifications (`Equiv/LnQGamma.lean`): eight `ZivSpec`s.  The four `lnAbs` ones are
    instances of `lnAbsQGamma_zivSpec_sides`, an instance of the new generic
    `qBaseLift_zivSpec` (a function of a base and an argument: `NaN` on a bad base, a given
    function at the base `1`, a given function on the real class, with its exact sets); the
    four `ln` ones follow by the new `ZivSpec.restrict` from `Spec.lnQGamma_eq`
    (`ln Γ_q = ln |Γ_q|` off the negative arguments, in every base).  Dyadic set: the
    trivial class, `0`, the poles, `n = 1, 2` (values `+∞`, `0`).  **Non-dyadic set, not
    empty this time**: the integers `n ≥ 3` whose `q`-factorial is formed — `ln` of a
    rational above `1` is irrational (`irrational_log_rat`, `one_lt_qFactorial`), in every
    base, rational or float.  Sign theorems `lnAbsQGamma…PrecRoundFuel_sign`.
  * Mathematics added (`Theory/Transcendental/QGamma.lean`): `qPochR_pos`, `qGammaR_pos`,
    `qGammaReal_pos` (`Γ_q(x) > 0` for `x > 0`, every base), `one_lt_qFactorial`.
  * Tests `Tests/LnQGamma.lean` (values checked against an independent 90-digit product).
    Benchmark rows `lnAbsQGamma 1/2 x`, `lnAbsQGamma 2 x`, `lnQGamma 1/2 x`,
    `lnAbsQGammaRat 1/3 x` in `az_float_families family:misc`.
  * **Timings (2026-11-23, ms at 53 / 200 / 1000 / 4000 bits).**

    | function | argument | @53 | @200 | @1000 | @4000 |
    |---|---|---|---|---|---|
    | `lnAbsQGamma 1/2 x` | `1/3` | 1.68 | 3.57 | 24.0 | 428 |
    | `lnAbsQGamma 1/2 x` | `−7/3` | 1.78 | 3.64 | 24.1 | 425 |
    | `lnAbsQGamma 1/2 x` | `301/3` | 1.75 | 3.57 | 24.0 | 427 |
    | `lnAbsQGamma 1/2 x` | `20` (exact) | 0.115 | 0.173 | 0.582 | 3.66 |
    | `lnAbsQGamma 2 x` | `1/3` | 1.83 | 3.89 | 30.3 | 701 |
    | `lnQGamma 1/2 x` | `1/3` | 1.75 | 3.61 | 23.8 | 426 |
    | `lnAbsQGammaRat 1/3 x` | `1/3` | 1.44 | 2.89 | 20.8 | 454 |
    | `lnAbsQGammaRat 1/3 x` | `−7/3` | 1.48 | 2.92 | 20.9 | 455 |
    | `lnAbsQGammaRat 1/3 x` | `20` (exact) | 0.116 | 0.172 | 0.597 | 3.75 |

    Reading: the cost of `Γ_q` itself, 0–13 % below it (the final exponential is saved; the
    product dominates), as for `lnAbsBarnesG` against `barnesG`.  At an exact integer the
    cost is one `ln` of a rational, 0.1–4 ms.
* Tests `Tests/QGamma.lean` (values checked against an independent 60-digit product).
  Benchmark rows `qGamma 1/2 x`, `qGamma 2 x`, `qGamma 15/16 x`, `qGamma 1/1024 x`,
  `qGamma 1/3 x`, `qGammaRat 1/3 x`, `qGammaFloatRat 1/2 x`, `qGammaRatFloat 1/3 x` in
  `az_float_families family:misc`.
* **Timings (2026-11-23, `az_float_families family:misc`, compiled, ms at 53 / 200 / 1000 /
  4000 bits).**

  | function | argument | @53 | @200 | @1000 | @4000 |
  |---|---|---|---|---|---|
  | `qGamma 1/2 x` | `1/3` | 1.92 | 3.88 | 24.9 | 428 |
  | `qGamma 1/2 x` | `−7/3` | 1.92 | 3.88 | 24.8 | 427 |
  | `qGamma 1/2 x` | `301/3` | 1.87 | 3.79 | 24.8 | 439 |
  | `qGamma 1/2 x` | `20` (exact) | 0.030 | 0.027 | 0.027 | 0.033 |
  | `qGamma 2 x` | `1/3` | 2.07 | 4.12 | 31.7 | 731 |
  | `qGamma 2 x` | `−7/3` | 2.00 | 4.14 | 30.8 | 697 |
  | `qGamma 15/16 x` | `1/3` | 14.2 | 31.1 | 233 | 4326 |
  | `qGamma 1/1024 x` | `1/3` | 0.77 | 1.27 | 5.32 | 60.6 |
  | `qGamma 1/3 x` (64-bit base) | `1/3` | 1.46 | 2.87 | 17.3 | 278 |
  | `qGammaRat 1/3 x` | `1/3` | 1.54 | 3.09 | 21.5 | 453 |
  | `qGammaRat 1/3 x` | `−7/3` | 1.59 | 3.13 | 21.7 | 453 |
  | `qGammaRat 1/3 x` | `20` (exact) | 0.033 | 0.029 | 0.031 | 0.038 |
  | `qGammaFloatRat 1/2 x` | `1/3` | 1.92 | 3.84 | 24.6 | 425 |
  | `qGammaRatFloat 1/3 x` | `1/3` | 1.53 | 3.07 | 20.8 | 453 |

  Reading: at base `1/2` about 1.25 Barnes `G` at 1000 bits (19.8 ms).  The cost follows
  `1/|ln q|` as expected: `15/16` is 9–10 times `1/2`, `1/1024` is 5–7 times faster.  The
  kind of the argument does not matter (float or rational `x`, positive or negative, large).
  A base above `1` costs 1.3–1.7 times its reciprocal at 1000–4000 bits.  A rational base
  with a long binary expansion (`1/3`) costs 1.2–1.6 times the 64-bit float base there: the
  powers of the base are full-width from the first step.  The exact `q`-factorials take
  about 0.03 ms.

## The `q`-beta function (DONE 2026-11-23, fuel-based, TIMED)

User request: "implement the q-beta function.  There should be 6 variants (not 8, since it's
symmetric in the last 2 arguments)".  `B_q(a, b) = Γ_q(a) Γ_q(b) / Γ_q(a + b)` (DLMF 5.18.11),
`Γ_q` as in the section above (so `B` at `q = 1`, and for `q > 1`
`B_q(a, b) = B_{1/q}(a, b) q^(1 − ab)`).

* **Six functions** (`AzBigExpFloat/QBeta.lean`), named by the kinds of `(q; a, b)`: `qBeta`
  (all floats), `qBetaFloatFloatRat`, `qBetaFloatRatRat`, `qBetaRatFloatFloat`,
  `qBetaRatFloatRat`, `qBetaRat` (all rationals); each `…PrecRound`, `…PrecRoundFuel`.
* **One driver** `qBetaOf Q Sa Sb Ss` on a `QBase` and three `QArg`s (the arguments and
  their sum): `NaN` at a pole of `a` or `b`, `+∞` at `a = 0` or `b = 0`, **`0` where
  `a + b` is a non-positive integer**, the exact rational `Γ_q(m) Γ_q(n) / Γ_q(m + n)` at
  positive integers where the three `q`-factorials are formed (`qBetaExact?`), else the loop.
* **The bracket is a composition**, no new width proof: `qBetaLnEnclOf` adds the three
  enclosures of `ln |Γ_q|` (`qGammaLnEnclOf`) with the signs, and the generic `lnCoreExp`
  takes the exponential (`lnCoreExp_spec`, `lnCoreExp_coreConv`; `qGammaCoreOf` is the same
  construction).  Cost: three `Γ_q`.  **Not done**: a bracket of its own, one product
  `∏ (1 − p^(k+1)) (1 − p^(a+b+k)) / ((1 − p^(a+k)) (1 − p^(b+k)))` in which the powers of
  `1 − p` cancel to `(1 − p)` — about 8 multiplications a step against 18, so twice as fast,
  for a second width proof.
* **The sum `a + b`** as an argument: for two floats `qArgSumFloat` (the enclosures are the
  rounded sums; a non-positive integer is recognized exactly by `sumIsNonposInt` of `B`);
  for two rationals the rational sum; **a float and a rational: the float as the rational it
  is** (`toAzRat?`, as `betaFloatRat`) — the same limitation: an argument below `2^(−10⁸)`
  is a long rational.
* **At `+∞`**: for `q > 1`, `B_q(+∞, b) = 0` for `b > 0`, as for `B`.  **For `q < 1` the
  limit is not `0`**: `Γ_q(a)/Γ_q(a + b) → (1 − q)^b`, so `B_q(a, b) → Γ_q(b) (1 − q)^b`;
  the function answers `NaN` there (the value is computable — one `Γ_q` — and could be
  added).
* Specifications (`Equiv/QBeta.lean`): six `ZivSpec`s, instances of `qBeta_zivSpec_sides`;
  dyadic set `QBetaD` (a base that is no positive real, arguments that are not both real,
  `a`, `b` or `a + b` a non-positive integer), non-dyadic set empty; `qBetaOf_exact`:
  correct at every fuel at positive integers whose value is formed, in every base.
  `Spec.qBeta` through `Spec.qBaseLift` (now over any argument type).
* **Known rounding boundaries off the integers**: `B_q(1, b) = (1 − q)/(1 − q^b)` is
  rational where `q^b` is — `3/2` at `q = 1/4`, `b = 1/2` — and more generally `B_q(n, b)`
  for a positive integer `n` is `Γ_q(n) (1 − q)^n / ∏_{k<n} (1 − q^(b+k))`, algebraic in
  `q^b`.  Such values end with the fuel (`NaN`).  A closed-form path for an integer argument
  (powers and one division, certified where `q^b` is rational) would close this; not done.
* **`ln` forms (DONE 2026-11-23, TIMED)**: `AzBigExpFloat/LnQBeta.lean`, twelve functions —
  `lnAbsQBeta…` (the rounding of `ln |B_q(a, b)|` and the sign of `B_q(a, b)`) and
  `lnQBeta…`, for the six kinds of `(q; a, b)`.
  * One driver `lnAbsQBetaOf`: `NaN` at a pole, `+∞` at `a = 0` or `b = 0`, **`−∞` at the
    zeros** (`a + b` a non-positive integer), `lnRatPrecRound` of the exact rational at
    positive integers, else `lnAbsLoop` on `qBetaLnEnclOf` — the enclosure behind the
    bracket of `B_q`.  `ln B_q` is `lnOfSigned` of it (`NaN` where `B_q < 0`).
  * **Conventions are those of `ln |B|`, `ln B`**, which the functions are at the base `1`:
    the logarithm of the value of `B_q` (`Spec.lnAbsQBeta_eq`, `Spec.lnQBeta_eq`).  So at
    `+∞`: `−∞` for `q > 1`, `NaN` for `q < 1`.  (Unlike `lnQGamma`, which follows `lnGamma`
    and is `NaN` for every negative argument: here `ln B` itself is defined where `B > 0`.)
  * Arguments that are not real: the logarithm of what `qBetaFloatArgs`/`qBetaMixedArgs`
    answers (`lnOfZeroOrNan`), so the case analysis of `B_q` is reused, not repeated.
  * Specifications (`Equiv/LnQBeta.lean`): twelve `ZivSpec`s and six sign theorems, all
    through the new generic **`qBase2_zivSpec`** (a function of a base and two arguments:
    `NaN` on a bad base, a given function at the base `1`, a given function on the real
    class, with properties `PD`, `PN` for its exact sets — `QBase2D`, `QBase2N`).  Dyadic
    set: the trivial classes, the poles and zeros, and `B_q(1, 1) = 1`.  **Non-dyadic set**:
    positive integers whose value is formed and is not `1` (`ln` of a positive rational
    `≠ 1` is irrational), in every base.
  * Tests `Tests/LnQBeta.lean` (logarithms of the values checked for `B_q`).  Benchmark rows
    `lnAbsQBeta 1/2 x 1/2`, `lnAbsQBeta 1/2 x 3`, `lnQBeta 1/2 x 1/2`,
    `lnAbsQBetaRat 1/3 x 1/2`.
  * **Timings (2026-11-23, second of two runs, ms at 53 / 200 / 1000 / 4000 bits).**

    | function | argument | @53 | @200 | @1000 | @4000 |
    |---|---|---|---|---|---|
    | `lnAbsQBeta 1/2 x 1/2` | `1/3` | 5.30 | 11.0 | 71.8 | 1300 |
    | `lnAbsQBeta 1/2 x 1/2` | `−7/3` | 5.38 | 10.6 | 72.5 | 1289 |
    | `lnAbsQBeta 1/2 x 3` | `20` (exact) | 0.155 | 0.211 | 0.641 | 3.80 |
    | `lnQBeta 1/2 x 1/2` | `1/3` | 5.27 | 10.9 | 73.7 | 1280 |
    | `lnAbsQBetaRat 1/3 x 1/2` | `1/3` | 4.28 | 8.69 | 62.6 | 1363 |

    Reading: the cost of `B_q` (5.41 / 11.4 / 72.9 / 1283 and 4.38 / 8.91 / 63.5 / 1360),
    within 3 % either way — the three products dominate and the final exponential is
    nothing against them.  The two runs agree within 4 %.  At exact integers: one `ln` of a
    rational, 0.15–3.8 ms.
* **This closes the list of Chapter 5 functions** (the order of 2026-11-17: Bernoulli
  numbers, `ln Γ`, `Γ` and `1/Γ`, `ψ` and its zeros, Beta and Pochhammer, polygamma,
  `Γ(1/3)`, `Γ(1/4)`, Barnes `G`, `q`-gamma — and `q`-beta), each with its `ln` forms where
  the bracket is the exponential of a log enclosure.  Still open in the DLMF ledger for
  Chapter 5, not functions: the decimals of §5.4 (5.4.6–5.4.10, Table 5.4.1) and of the
  caption of Figure 5.3.1 are marked BACKFILL there and can now be done with `psiZero`,
  `gammaExtremum` and the constants; 5.13.5 is deferred to Chapter 16.
* Tests `Tests/QBeta.lean` (values checked against an independent 90-digit product).
  Benchmark rows `qBeta 1/2 x 1/2`, `qBeta 2 x 1/2`, `qBeta 1/2 x 3`, `qBetaRat 1/3 x 1/2`,
  `qBetaFloatFloatRat 1/2 1/2 x` in `az_float_families family:misc`.
* **Timings (2026-11-23, ms at 53 / 200 / 1000 / 4000 bits).**

  | function | argument | @53 | @200 | @1000 | @4000 |
  |---|---|---|---|---|---|
  | `qBeta 1/2 x 1/2` | `1/3` | 5.41 | 11.4 | 72.9 | 1283 |
  | `qBeta 1/2 x 1/2` | `−7/3` | 5.53 | 10.7 | 72.9 | 1283 |
  | `qBeta 1/2 x 1/2` | `301/3` | 5.35 | 11.1 | 73.1 | 1283 |
  | `qBeta 1/2 x 1/2` | `20` | 5.44 | 11.0 | 73.1 | 1282 |
  | `qBeta 2 x 1/2` | `1/3` | 5.88 | 12.9 | 94.3 | 2209 |
  | `qBeta 1/2 x 3` | `20` (exact) | 0.066 | 0.060 | 0.061 | 0.064 |
  | `qBetaRat 1/3 x 1/2` | `1/3` | 4.38 | 8.91 | 63.5 | 1360 |
  | `qBetaRat 1/3 x 1/2` | `−7/3` | 4.47 | 9.01 | 63.3 | 1393 |
  | `qBetaFloatFloatRat 1/2 1/2 x` | `1/3` | 5.41 | 11.2 | 72.1 | 1274 |

  Reading: three `Γ_q` as built — 2.8–3.0 times `qGamma` at the same base (1.92 / 3.88 /
  24.9 / 428 at base `1/2`).  The kind and the sign of the arguments do not matter; an
  integer argument that is not paired with another integer goes through the loop at full
  cost (`B_{1/2}(20, 1/2)`); the exact values take 0.06 ms.  (The `qBeta 1/2 x 1/2` rows
  are from a second run: in the first, the first row of the run read 8.2 / 12.7 / 106 /
  1383, a warm-up effect.)

## Timings of the elementary families (2026-11-17)

Benchmark `az_float_families` (`Azurite/Benchmark/AzBigExpFloatFamilies.lean`): one table per family
(`family:` one of `hyperbolic`, `inv_hyperbolic`, `gd`, `inv_trig`, `inv_recip_trig`,
`recip_trig`, `trig_variants`, `misc`), one row per function and argument, ms per call at 53,
200 and 1000 bits (median of three passes, nearest).  Typical arguments:

| family | @53 | @200 | @1000 | reference |
|---|---|---|---|---|
| `sinh` … `coth`, `sinhCosh`, rational versions | 0.14–0.17 | 0.23–0.26 | 0.77–0.87 | `exp` 0.17 / 0.28 / 0.92 |
| `asinh` … `acoth`, rational versions | 0.09–0.14 | 0.15–0.19 | 0.60–0.66 | `ln` 0.10 / 0.16 / 0.62 |
| `gd`, `gdRat` | 0.31–0.38 | 0.62 | 1.7 | `atan` + `exp` |
| `gdInv`, `gdInvRat` | 0.20–0.45 | 0.30–0.58 | 1.0–1.7 | |
| `asin`, `acos`, `asec`, `acsc`, `acot` and rational versions | 0.19–0.21 | 0.34–0.39 | 0.87–1.0 | `atan` 0.17 / 0.33 / 0.84 |
| their with-period and `π` versions, `atan` and `atan2` variants | 0.20–0.25 | 0.37–0.43 | 0.97–1.1 | |
| `sec`, `csc`, `cot` and rational versions | 0.15–0.21 | 0.20–0.30 | 0.70–0.93 | `sin` 0.14 / 0.22 / 0.71 |
| with-period and `π` versions of all six trigonometric functions | 0.18–0.24 | 0.27–0.35 | 0.89–1.1 | |
| `sinRat`, `cosRat`, `tanRat`, `sinCosRat` | 0.16–0.21 | 0.24–0.32 | 0.75–0.93 | |
| tree `T` (both branches, rational versions) | 0.6–1.2 | 1.1–1.7 | 2.8–3.6 | `W₀` 1.2 / 1.5 / 3.5 |
| Dottie number | 0.57 | 1.35 | 4.0 | |
| `logBaseExactCore? x 3`, `x = 3^1000` or `3^1000 + 2` | 0.02 | | | skipped inputs: 0.001 |

Every function costs about what its underlying primitive costs; no argument hung.  Exact cases
(`asinPi (1/2)`, `cotWithPeriod 45 360`, …) and the tiny and near-one fast paths cost 1–15 µs,
also at `2^(±10000)`.

Slow spots found, and their fixes (2026-11-17, re-timed with the same benchmark):

1. **`tanh` of a float just above the near-one threshold** (`tanh 1000` at 1000 bits: 6.7 ms,
   8 × the typical call).  `tanhFloatN` bounded `2|x|` from below by `2^e` (here `1024`), so
   the near-one test failed for `p + guard > 2^e` although `1 − tanh x ≈ 2^(−2885)`, and the
   loop then needed about `2.9 |x| + p` bits.  Now `tanhFloatN x e = ⌊2|x|⌋` for `e ≤ 62`
   (`truncToAzInt (x <<< 1)`), as in the rational version: **6.7 ms → 5 µs**.
2. **Small arguments just outside the tiny test** (`|x| ≈ 2^(−100)`, `p ≥ 200`): `sin`, `tan`,
   `csc`, `cot`, their rational, joint and with-period versions took about twice the typical
   call, because the first Ziv level always failed — the brackets have absolute width
   `2^(−w)` while the value is about `2^e` (or `2^(−e)`), and the value lies within a relative
   `2^(2e)` of the float `x` (or `1/x`).  The loops now start at
   `p + 64 + tinyExtra e` (`tinyExtra e = |e|` for `e < 0`; `ratTinyExtra q`
   `= size den − size num` for a rational or a period fraction; `SinCosBracket.lean`).  The
   with-period cosines share the starting precision of the sines, since the joint function is
   proven equal to the pair.  At 1000 bits: `csc`/`cot` **1.6 → 0.6 ms**, `sinRat`/`tanRat`
   **1.7 → 0.55 ms**, `sinPi`/`tanPi`/`cscPi`/`cotPi` **2.2 → 0.75 ms**.
3. **Rational `csch`, `coth`, `csc`, `cot` at a tiny argument** (0.4 ms at 53 bits, the float
   versions 4 µs): the rational tiny paths bracketed `1/|q|` by dividing the two roundings of
   `|q|`, so for `q = 1/(3·2^100)` the lower end was just below the float `1/q` and the test
   always failed.  They now round `1/|q|` from the rational `q⁻¹` itself (`tinyRecipOf?`,
   `CscBracket.lean`), exact when it is a float: **0.4 ms → 4 µs**.
4. **`asecRat` at `3·2^10000`** (1.0 ms at 53 bits; in fact `acosRat` at any `q` of many bits):
   0.8 ms went into forming the reduced rational `(1 − a)/(1 + a)` (gcds of 10000-bit
   numbers).  `acosRatBracket` now passes the unreduced `den − num` and `den + num` to
   `sqrtRatCore`: **1.0 → 0.22 ms**.
5. `sinPi`, `cosPi`, `secPi`, … at the float nearest `1/3` or `1/6`: 1.4 ms at 1000 bits against
   1.0 ms elsewhere — the value is within `2^(−p)` of the rational `±1/2` (or `±2`), so the
   loop needs one more doubling.  Inherent, not changed.

## Kernel evaluation of the certified loops (2026-12-03)

Goal (user): proofs that use AzBigExpFloat for numerics, without `native_decide` — that is kernel
evaluation (`decide +kernel`), which needs structural recursion.  Survey: 100 definition files
(131 uses) called `zivLoopCertified`, 6 (9 uses) `zivLoopCertified₂`, both by well-founded
recursion on `Nat.find`; only the 13 files on `zivLoopBacked` and the 25 on the plain fuel loop
were kernel-evaluable at the top level.  Fix in one place: `zivLoopCertified` is now
`match zivLoopOpt … (zivDefaultFuel p) w₀ with | some r => r | none => zivLoopWF …`
(`zivLoopOpt`: the fuel loop with an `Option` result; `zivLoopWF`: the former definition), and
likewise `zivLoopCertified₂` (`zivLoopOpt₂`, `zivLoopWF₂`).  Both stages return the first
success, so the function is unchanged (`zivLoopCertified_eq_wf`, `zivLoopCertified₂_eq_wf`); the
generic correctness theorems rewrite with these, and no call site or specification changed.
Checked in the kernel, three standard axioms only (`AzBigExpFloat/Tests/KernelEval.lean` and a scratch
run): `exp 2`, `ln 3`, `sin 2`, `acos (1/2)`, `3^(1/2)`, `AGM(2, 3)`, `π`, `sinCos 2` at 53
bits — 3–14 s each including about 3 s of imports.  `zivLoopBacked` now differs from
`zivLoopCertified` only in its explicit fuel and could be merged into it; `const_eq_zivLoop`
(`Equiv/ConstantKernel`) is no longer needed for evaluation.  Run time: unchanged on the normal
path (same attempts), UNTIMED.

**The public helper (2026-12-03).**  `AzBigExpFloat/RatData.lean`: `ratData r` (moved out of
`Theory/Transcendental/Ramanujan`).  `AzBigExpFloat/Equiv/RatData.lean`: `ratDataVal s n d` (`n/d` or
`−(n/d)`), `toVal_of_ratData` (any sign), `ratData_floor_le`, `le_ratData_ceiling` (from
`r = roundVal p mode (some v)` — the specification of a correctly rounded function, `liftVal₀`
being `roundVal` by definition — to a bound on `v`).  A numerical proof is three steps: the
kernel fact (`decide +kernel`, `set_option maxRecDepth 100000`), the specification of the
function at the argument, the bridge lemma; the example `3.141592653 < π < 3.141592654` is in
`AzBigExpFloat/Tests/KernelEval.lean`.  Not yet: a bound for `.Nearest` (half an ulp), and the value
lemmas that turn a literal float argument (`ofAzNat …`) into its real value inside a
specification with an argument.

* 2026-12-03: **`B(a, b)` without fuel at all pairs of non-integers.**  With Schneider's theorem
  formalized (`Azurite.Fermat.transcendental_beta`, `docs/schneider_beta_plan.md`),
  `betaSpecial a b` (floats) is `a`, `b` finite and not integers, and `betaRatSpecial a b`
  (rationals; the third argument is gone) is `a`, `b` not integers.
  `irrational_beta_of_special` / `irrational_beta_of_ratSpecial`: Chudnovsky's file for
  `a + b ∈ ℤ` (`π / sin (π a)`), `irrational_beta_of_den_ne_one` otherwise.  `sumIsPosInt` and
  `sumIsPosInt_iff` removed.  The `ZivSpec`s (`betaPrecRoundFuel_zivSpec`,
  `betaRatPrecRoundFuel_zivSpec`, `betaFloatRatPrecRoundFuel_zivSpec`) are unchanged in form;
  their `N` sets grew with the predicates.  Fuel remains for `B(a, n)` at integers beyond the
  exact values, and for the `ln` forms (the nature of `ln |B|` is not settled by the
  transcendence of `B`).  Tests at fuel `0`: `B(1/5, 1/7)`, `B(2/3, 3/4)`, `B(−7/5, 22/9)`,
  `B(0.125, 0.25)`, `B(0.1, 0.3)`, `B(−1.5, 0.3125)`.  UNTIMED (the certified loop runs the
  same bracket; no change expected).

## Planned: the functions of DLMF Chapter 7 (design note, 2026-12-13, NOT STARTED)

DLMF §7.22 only points to methods (§6.18 analogues, trapezoidal rule, continued fractions,
recursions). This note records how the Chapter 7 functions would be built on `AzBigExpFloat`
with the usual `…Bracket` + Ziv loop + `Equiv/…` + `ZivSpec` pattern. Algorithms are derived from
first principles, the user-supplied MCA §4.5, and our own DLMF formalization, not from
MPFR/Malachite code.

### Order and targets

| Step | Function | Spec target (already in Lean) | Main method |
|---|---|---|---|
| 1 | `erf`, `erfc` (real) | `BZ.erf`, `BZ.erfc` (= DLMF `erf`/`erfc` by `erf_ofReal`, `erfc_ofReal`) | MCA Algorithm 4.2: series / asymptotic switch |
| 2 | `erfcx x = e^{x²} erfc x` | same, times `exp` | asymptotic without `exp` for large `x`; series branch otherwise |
| 3 | probability functions `P`, `Q` (§7.1) | `gaussP`, `gaussQ` (Section20) | `erfc(∓x/√2)/2`; the argument is not dyadic, so it needs a `…Rat`/scaled variant or an enclosure of `x/√2` |
| 4 | Dawson `F` | `dawson` (Section2) | series 7.6 by binary splitting; asymptotic for large `x` (needs remainder bounds with sign, not yet formalized) |
| 5 | `inverf`, `inverfc` | `inverf`, `inverfc` (Section17) | monotone inverse: bracket by evaluating `erf` at two dyadics (pattern of `LambertW`, `PsiZero`); starting values from 7.17.2 near 0 and 7.17.3 near ±1 |
| 6 | Fresnel `C`, `S`; aux `f`, `g` | `fresnelCR`, `fresnelSR`; `fresnelAuxF/G` | series for small `x`; for large `x`, 7.5.3–7.5.4 with the 7.12.2–7.12.3 remainder bounds (Section12Fresnel/Rem) and exact `x² mod 4` reduction into `SinCosPi` |
| 7 | `iⁿerfc` | `ierfc` (Section18) | `x < 0`: forward recursion 7.18.7 (stable); `x ≥ 0`: the minimal solution, via backward recursion or the continued fraction 7.18.13 for the ratios, times `erfc` |
| 8 | Voigt `U`, `V`, Faddeeva `w`, complex `erf`/`erfc` | `voigtU`/`voigtV`, `faddeeva`, `erfc` | needs complex `exp` in `AzComplexBigExpFloat` first (MPC/rug conventions); then Laplace CF 7.9.3 for large `ℑ`, series otherwise; `U + iV` by 7.19.3 |
| 9 | Goodwin–Staton `G` | `goodwinStaton` | after the Chapter 6 functions (`Ei`/`E₁`), which have no AzFloat implementation yet |

### `erf`/`erfc`, the first step, in detail

- **Small and moderate `|x|`:** the positive-term series 7.6.2 (MCA 4.23), `erf x = (2/√π) e^{−x²} ∑ 2ⁿx^{2n+1}/(2n+1)!!`.
  - It has no cancellation, and the term ratio `2x²/(2n+3)` is rational for dyadic `x`.
  - So the sum is exact binary splitting with `AzNat/HypSplit` (as for Catalan).
  - Then one `exp` of the exact dyadic `−x²`, and `√π` from `SqrtPiBracket`.
  - The truncation bound is a geometric tail once `2x²/(2n+3) < 1/2`. It needs a small new Lean lemma; `erfSeriesTerm_le_two_pow` covers the alternating series 4.22, not 4.23.
- **Large `x`:** the asymptotic 4.37 with the bounds formalized in BZ Chapter 4.
  - `erfc_eq_sum_add_rem`, `abs_erfcRem_le_abs_term` and `sign_erfcRem` give a two-sided bracket.
  - `asymptotic_gives_bits` gives the switch point `(m + 4) ln 2 < x²`, with `m` the bits needed after the `erfc ≈ 2^{−λ}` saving.
- **Signs and complements:**
  - `erf(−x) = −erf x`.
  - `erfc(−x) = 2 − erfc x`: no cancellation, since the value is ≥ 1.
  - `erf x = 1 − erfc x` for large `x`: correct rounding only needs a bracket for `erfc`.
  - `erfc x` for moderate `x > 0` from the series loses about `x²/ln 2` bits. Raise the working precision by that amount, as MCA does.
  - Optional performance path: the continued fraction 7.9.1/7.9.2 (proven in Section9). It would still need a proof that consecutive convergents bracket the value for real `x > 0`.
- **Exact cases:** `erf 0 = 0`, `erfc 0 = 1`, the limits at `±∞`, and NaN.
- **Fuel:** every nonzero dyadic argument stays on fuel. Proving `erf r ∉ ℤ[1/2]` for rational `r ≠ 0` is not available, and (checked 2026-12-13, `docs/open_problems.md` 1.16/2.7) it does **not** follow from Siegel–Shidlovskii: that theorem gives the algebraic independence of `∫₀^α e^{−t²}dt` and `e^{−α²}` for algebraic `α ≠ 0` (through the E-function `M(½, 3/2, −w)` at `w = α²`; `e^{−z²}` itself is of exponential order 2 and is not an E-function), but `erf α = (2/√π)∫₀^α e^{−t²}dt`, and the independence of that integral from `π` is a Schanuel-type question, open to my knowledge. The same `√π` blocks `erfc`, `P`, `Q`, `iⁿerfc`, `inverf`, and `π` in the argument blocks `C`, `S`. Only Dawson's `F(α) = e^{−α²}∫₀^α e^{t²}dt` is `π`-free and would be fuel-free given a formalization of Siegel–Shidlovskii (not done anywhere, to my knowledge). So all specs follow the fuel-based `ZivSpec` pattern (sound / complete in the fuel limit / exact cases), like `eulerGamma`.

### Formalization still needed before implementation

- ~~The series 4.23 tail bound~~ DONE 2026-12-13: `Texts/BrentZimmermann/Chapter4/ErrorFunctionSeriesTail.lean` (`erfExpSum_bracket`, `erf_bracket`: for `x ≥ 0` and `r = 2x²/(2N+3) < 1`, `∑_{j<N} t_j ≤ S(x) ≤ ∑_{j<N} t_j + t_N/(1 − r)`; `erfExpSum_tail_le_two_pow`: the `j₀` criterion of `erfSeriesTerm_le_two_pow` applies via `(2N+1)‼ ≥ 2^N N!`).
- Dawson asymptotic remainder bounds with sign (from 7.12 / `faddeeva`).
- If `iⁿerfc` uses backward recursion: a proof that `iⁿerfc x` is the minimal solution of 7.18.7 for `x > 0`. The tail convergence `cfZ_tendsto_inner` and `ierfc_ne_zero` from Section18CF are the starting points.
- For complex arguments: `AzComplexBigExpFloat` `exp` and its `Equiv`.

## Planned: the functions of DLMF Chapter 8 (design note, 2026-12-15, NOT STARTED)

DLMF §8.25 only points to methods: series, quadrature, the uniform expansions of §8.12
(DiDonato–Morris), continued fractions, recurrences. This note records how the Chapter 8 functions
would be built on `AzBigExpFloat` with the usual pattern: `…Bracket` + Ziv loop + `Equiv/…` +
`ZivSpec`. Bounded `AzFloat` gets thin `fitRange` wrappers as for the Γ family. Algorithms are
derived from first principles and our own DLMF formalization, not from MPFR/Malachite code (MPFR has
`gamma_inc` and `eint`; do not look at them).

### Targets and their Lean specifications

| Step | Function | Spec target (already in Lean) | Domain first implemented |
|---|---|---|---|
| 1 | `P(a, x)`, `Q(a, x)`, `γ(a, x)`, `Γ(a, x)` | `incGammaLowerR`, `incGammaUpperR` (Section10), `/ Real.Gamma a` | real `a > 0`, `x ≥ 0`; float and rational arguments |
| 2 | `Γ(a, x)` for `a ≤ 0`; `E_p(x)`, `E_n(x)`, `E₁(x)` | `incGammaUpperR`; `genExpIntR` (Section19Real), `= x^{p−1}Γ(1 − p, x)` (`genExpIntR_eq_incGamma`) | real `x > 0` |
| 3 | `I_x(a, b)` | `regIncBeta` (Section17) | real `a, b > 0`, `0 ≤ x ≤ 1` |
| 4 | Inverses `x ↦ P⁻¹`, `I⁻¹` | monotone inverse of 1 and 3 | as for `inverf` (Chapter 7 note, step 5) |
| 5 | `si(a, x)`, `ci(a, x)`, `Si(a, x)`, `Ci(a, x)` | `gensi`, `genci`, `genSi`, `genCi` (Section21, real `x > 0`) | real `a`, `x > 0` |
| 6 | Complex arguments | `incGammaUpper`, `genExpIntE`, … | after `AzComplexBigExpFloat` has `exp`, `ln`, `Γ` |

Chapter 6 falls out: `E₁ = E_1` (step 2) and `Si`, `si`, `Ci` are the `a = 0` cases of step 5
(8.21.10, 8.21.11). `Ei` is not covered; it is `γ + ln x + ∑ xᵏ/(k·k!)`, a positive series (6.6.1).

### Step 1 in detail: `P`, `Q` for `a > 0`, `x > 0`

Two brackets, both already proven, cover every `(a, x)`:

- **Series regime** (`incGammaP_bracket`, Section25). `P(a, x) = x^a e^{−x} ∑ x^k/Γ(a + k + 1)`.
  - All terms are positive, so there is no cancellation for any `x`.
  - With `r = x/(a + N + 1) < 1` the value lies between `x^a e^{−x} S_N` and
    `x^a e^{−x}(S_N + t_N/(1 − r))`.
  - For dyadic or rational `a`, `x` the term ratio `x/(a + k + 1)` is rational. So
    `∑_{k<N} x^k/(a + 1)_k` is exact binary splitting with `AzNat/HypSplit`, as for Catalan and
    the erf plan.
  - The prefactor `x^a e^{−x}/Γ(a + 1) = exp(a ln x − x − ln Γ(a + 1))` is one `exp` of a log
    enclosure. This is the Beta pattern (`lnAbsBetaEncl`), reusing the `ln` and `ln Γ` brackets.
  - The number of terms is `N ≈ max(2x − a, 0)` + `O(w)`.
- **Asymptotic regime** (`incGammaRemR_bound`, Section11, §8.11(i)).
  - For real `a`, `x > 0` and `n ≥ a − 1`:
    `Γ(a, x) = x^{a−1}e^{−x}(∑_{k<n} u_k/x^k + θ u_n/x^n)` with `θ ∈ (0, 1]` and
    `u_k = (a − 1)⋯(a − k)` (`incGammaUR`).
  - So the remainder is the first neglected term times a factor in `(0, 1]`: a two-sided
    bracket.
  - The terms are rational with ratio `(a − k)/x`, so the same exact splitting applies.
  - The smallest term sits at `k ≈ x + a`, with relative size about `√(2πx) e^{−x}`. So this
    regime alone reaches `w` bits once `x ≳ w ln 2` (plus a margin depending on `a`).
- **Which regime, and the complements.**
  - Compute `P` from the series and `Q` from the asymptotic regime; the other is `1 −` it.
  - `Q = 1 − P` from the series loses about `log₂(P/Q)` bits when `Q` is small. The Ziv loop
    absorbs this automatically by raising the working precision, as MCA does for `erfc` from the
    erf series. The regime choice is therefore only a cost decision, not a correctness one.
  - Simple rule: the asymptotic regime for `Q` when `x > a + 1` and the smallest asymptotic term
    is below `2^{−w}`; the series otherwise.
- **Large `a` with `x ≈ a`** (both `≫ w`).
  - The series still works, but needs about `√(2a·w ln 2)` terms (the terms decay like
    `exp(−k²/2a)`). Binary splitting keeps this quasi-linear, so it is acceptable up to large `a`.
  - The uniform expansion of §8.12 (Temme; DiDonato–Morris) would be a later **Perf** item. It
    needs explicit remainder bounds, whereas `dlmf_8_12_*` gives `O(·)` only.
  - Do not use the continued fraction 8.9.2 as a bracket. It is proven convergent only for real
    `a < 1` (`dlmf_8_9_2`), and for the incomplete beta the analogous convergent-ordering claim is
    false (erratum `dlmf_8_17_23_order_fails`).
- **Exact cases.**
  - `P(a, 0) = 0`, `Q(a, 0) = 1`, the limits at `x = +∞`, NaN.
  - Integer `a = n`: `Q(n, x) = e^{−x} e_{n−1}(x)` (`dlmf_8_4_10`). This is a finite exact sum
    plus one `exp`, a fast path for `n` up to a size bound (as for `Γ(n)`).
- **Fuel.**
  - For integer `a = n ≥ 1` and rational `x ≠ 0`, `Q(n, x)`, `P(n, x)`, `γ(n, x)`, `Γ(n, x)` are
    `e^{−x}·(nonzero rational)` up to an added rational. So they are irrational by
    `transcendental_exp_rat` (Theory/Transcendental/Exp). A certified loop then makes them
    **fuel-free** (set `N` of the `ZivSpec`).
  - `a = 1/2` is `erfc(√x)`, open (open problems 1.16). Every other non-integer rational `a` is
    open too (new entry 1.17). These stay on fuel with `sound`/`complete`, like `erf`.
- **ZivSpec `complete`**: needs width lemmas for both brackets (`BracketConv`). Series: the tail
  `t_N/(1 − r) → 0` and the splitting is exact. Asymptotic: at fixed `x` the bracket width is the
  smallest term, which does **not** go to 0. So for each `x`, completeness must come from the
  series regime, and the loop must fall back to the series when the asymptotic bracket is too wide.

### Steps 2–5 in brief

- **`Γ(a, x)`, `a ≤ 0`.**
  - Large `x`: the asymptotic regime above, valid for every real `a`.
  - Small `x`: 8.7.3, `Γ(a, x) = Γ(a) − ∑ (−1)^k x^{a+k}/(k!(a + k))` for `a ∉ −ℕ`.
  - At `a = −n`: 8.4.15 (`E₁` and a finite sum), or the limit form with `ψ(n + 1)`, which needs
    the fuel-based Euler `γ` bracket.
  - 8.7.3 alternates, losing about `x/ln 2` bits, which is acceptable for small `x`. A Leibniz
    bracket for the tail is needed (below).
- **`E_p(x)`**: reduce to `Γ(1 − p, x)`.
  - For large `x` use the exact expansion `dlmf_8_20_1`. With `0 < E_q(x) ≤ e^{−x}/x` for
    `q ≥ 0` (from `genExpIntR_rec` and `genExpIntR_pos`), the remainder is again the first
    neglected term times `θ ∈ (0, 1]`: the same bracket as `incGammaRemR_bound`.
  - `E₁` for small `x`: 6.6.2 (`−γ − ln x − ∑ (−x)^k/(k·k!)`), fuel-based through `γ`.
- **`I_x(a, b)`**: the positive series 8.17.8 (`dlmf_8_17_8`).
  - `I_x(a, b) = x^a(1 − x)^b/(a B(a, b)) · ∑ (a + b)_k/(a + 1)_k x^k`. Its term ratio
    `x(a + b + k)/(a + 1 + k)` is rational and eventually below `x·max(1, (a + b + N)/(a + 1 + N))`.
  - So `tsum_bracket_of_ratio` gives the bracket directly.
  - Use symmetry 8.17.4 (`I_x(a, b) = 1 − I_{1−x}(b, a)`) when
    `x > (a + 1)/(a + b + 2)`, so that the ratio stays well below 1.
  - The prefactor is one `exp` of a log enclosure with the existing `ln B` bracket.
  - **Dyadic values occur at non-integer arguments**: `I_{1/2}(a, a) = 1/2`, `I_x(a, 1) = x^a`,
    `I_x(1, b) = 1 − (1 − x)^b`. Integer `a`, `b` give a polynomial, exact at dyadic `x`.
  - These must be detected before the Ziv loop (set `D` of the `ZivSpec`), or the loop hangs on
    them.
  - `I_x(½, ½) = (2/π) arcsin √x` can be a non-dyadic rational (`1/3` at `x = 1/4`). That is
    harmless: only dyadic values are rounding boundaries.
- **`P⁻¹`, `I⁻¹`**: monotone, so bracket by two evaluations (the `LambertW`/`PsiZero` pattern).
  Starting values from 8.12 / the normal approximation; DiDonato–Morris's Newton step is only a
  speed-up.
- **`si`, `ci`, `Si`, `Ci` (real `x > 0`).**
  - Small and moderate `x`: the series 8.21.14–15. They alternate, losing about `x log₂ e` bits.
  - Then `si = Γ(a) sin(πa/2) − Si`, with existing `gamma` and `sinPi`.
  - Large `x`: `f`, `g` through 8.21.26–27 and 8.21.20–21, with `x mod 2π` reduction through the
    existing `SinCos`. The brackets are `dlmf_8_21_26_real`, `dlmf_8_21_27_real` (2026-12-15):
    for real `a`, `x > 0`, the remainder is the first neglected term (index `s > a − 1`) times
    `θ ∈ (0, 1)`. As for `Γ(a, x)`, the bracket width at fixed `x` is the smallest term
    (index `≈ x`), so completeness must come from the series branch.
  - The recurrences `gensi_rec`, `genci_rec` (`si(a) = (a − 1)ci(a − 1) + x^{a−1}cos x`,
    `ci(a) = −(a − 1)si(a − 1) − x^{a−1}sin x`) shift `a` by integers. Downward (towards
    `a < 1`) they divide by `a − 1`, upward they multiply; stability to be analysed before use.

### Bounded `AzFloat`

Each function is the `AzBigExpFloat` one followed by `fitRange` (Malachite's overflow/underflow
table, decided on the rounded value). `Q(a, x)` and `E_p(x)` underflow the bounded range once
`x ≳ 2^30 ln 2`. A cheap provable a-priori bound (`Q(a, x) ≤ x^{a−1}e^{−x}` for `a ≤ 1`, and the
first asymptotic term otherwise) can return the underflow result without the full evaluation; that
is optimization only. Signed zeros: `P(a, ±0) = ±0`, `γ(a, ±0) = ±0`, and `Q(a, ±0) = 1`, by the
odd/even rule used for the Γ family.

### Formalization still needed before implementation

- ~~The series bracket for `P`~~ DONE 2026-12-15: `incGammaP_eq_series`, `incGammaP_bracket`,
  generic `tsum_bracket_of_ratio` (`Texts/DLMF/Chapter8/Section25.lean`).
- The `E_p` form of the asymptotic bracket (two lines from `dlmf_8_20_1`, `genExpIntR_pos`,
  `genExpIntR_rec`).
- A Leibniz (alternating) tail bracket for 8.7.3 and 6.6.2 once the terms decrease (`k > x`).
- The real form of 8.17.8 with the `tsum_bracket_of_ratio` instance.
- ~~Real-variable remainder bounds with sign for 8.21.26–27~~ DONE 2026-12-15:
  `dlmf_8_21_26_real`, `dlmf_8_21_27_real` (`Texts/DLMF/Chapter8/Section21Real.lean`).
- Irrationality: `Q(n, x)` for integer `n ≥ 1`, rational `x ≠ 0`, from `transcendental_exp_rat`.
- Width lemmas (`BracketConv`) for each bracket, for `ZivSpec.complete`.

## Planned: the functions of DLMF Chapter 9 (design note, 2026-12-16, NOT STARTED)

DLMF §9.17 lists five methods:
1. Maclaurin series near `0` plus asymptotic expansions (the exponentially improved forms of §9.7(v)
   for more accuracy).
2. Numerical integration of the ODE along stable directions.
3. Integral representations: the Stieltjes transform 9.10.18, steepest-descent trapezoidal rule,
   Gauss–Laguerre on 9.5.8.
4. Bessel-function algorithms (§9.6).
5. Newton/Halley for the zeros, started from the §9.9 expansions.

This note records how the Chapter 9 functions would be built on `AzBigExpFloat` with the house
pattern: `…Bracket` + Ziv loop + `Equiv/…` + `ZivSpec`, `…Rat` variants, then thin `fitRange`
wrappers for bounded `AzFloat`. Algorithms come from first principles and our own DLMF
formalization, not from MPFR/Malachite code. MPFR's `mpfr_ai` (Taylor series only, no `Bi`) is not
to be read; its special-value conventions may be consulted.

### Which §9.17 methods, and why

- **(i) series + asymptotics — chosen.**
  - Both halves now have *proven, explicit* error bounds in Lean (table below).
  - The series sums can be formed *exactly* as rationals for dyadic arguments.
  - This gives correct rounding with ordinary Ziv brackets and quasi-linear cost at every `x`.
- **(ii) ODE integration — not used for real arguments.**
  - A rigorous enclosure needs a validated ODE solver (Taylor models), a separate project.
  - The one place it would help, the oscillatory region `x ≪ 0`, is covered by the proven `P`/`Q`
    bounds below.
  - Possible later use: a "bit-burst"/Taylor-stepping continuation for complex `z` between the
    series and asymptotic regions. Each step is an exact-rational Taylor series of the ODE at a
    dyadic centre, with Cauchy-type tail bounds.
- **(iii) quadrature — not used for evaluation.**
  - Quadrature error bounds are weaker than the series/asymptotic ones.
  - The integral representations already did their job as *proof tools*: the Stieltjes forms behind
    9.7.17, Nemes's phase bounds, and 9.12.20.
- **(iv) via Bessel — blocked and unnecessary.**
  - Chapter 10 is deferred.
  - Bessel algorithms for order `±1/3` would use the same series and expansions anyway.
- **(v) zeros — Newton from §9.9, with a certified index (below).**

### Targets and their Lean specifications

| Step | Function | Spec target (already in Lean) | Domain first implemented |
|---|---|---|---|
| 1 | `Ai`, `Ai′`, `Bi`, `Bi′` | `Airy.Ai`, `Airy.AiD`, `Airy.Bi`, `Airy.BiD` (`Theory/Airy/Series`), `= airyAi x` etc. by `airyAi_ofReal`, … | real; float and rational arguments |
| 2 | `Gi`, `Gi′`, `Hi`, `Hi′` | `scorerGi`, `scorerGiD`, `scorerHi`, `scorerHiD` (`Chapter9/Section10Scorer`, `Section12`); real forms `giR`, `giDR`, `hiR`, `hiDR` (`Section12ZerosGi`) | real |
| 3 | real zeros `a_k`, `a′_k`, `b_k`, `b′_k`; values `Ai′(a_k)`, `Ai(a′_k)`, … | `airyZeroA`, `airyZeroAD`, `airyZeroB`, `airyZeroBD` (`Section9Real`) | `k : ℕ`, `k ≥ 1` |
| 4 | the nonnegative zero of `Gi′` (`0.60907 54170 7…`, deferred DLMF item) and the negative zeros of `Gi`, `Gi′` | `dlmf_9_12_ix_GiD` (existence, uniqueness, `(0, 4)`), `dlmf_9_12_ix_interlace` | real |
| 5 | `∫₀ˣ Ai`, `∫₀ˣ Bi` (§9.10) | Section10 | real |
| 6 | modulus/phase `M`, `N`, `θ`, `φ` (§9.8) | `airyM`, `airyN`, `airyTheta`, `airyPhi` | real `x ≤ 0` |
| 7 | complex `Ai`, `Bi`, …; Reid `A_k(z, p)`, incomplete Airy | `airyAi` etc., `reidA1`, `airyIncLower` | after `AzComplexBigExpFloat` has `exp`, `sqrt`, `cpow`, `sin/cos` |

Steps 1–2 are the core; 3–4 reuse them; 5–6 are cheap add-ons; 7 waits for `AzComplexBigExpFloat`.

### Step 1: `Ai`, `Ai′`, `Bi`, `Bi′` for real `x`

Notation: `ζ = (2/3)|x|^{3/2}`; `w` is the working precision; `X(w) = ((3/4) w ln 2)^{2/3}` is the
crossover (where the optimal asymptotic remainder `≈ e^{−2ζ}` reaches `2^{−w}`).

- **Series region `|x| ≤ X(w)`: as in the 2026-10-18 note (unchanged).**
  - `Ai = c₁f − c₂g` and `Bi = √3(c₁f + c₂g)`; `f`, `g` are summed exactly by binary splitting with
    `AzNat/HypSplit`.
    - Term ratios are `x³/((3k+2)(3k+3))` and `x³/((3k+3)(3k+4))`, rational for dyadic `x`.
    - Truncation uses `abs_f_sub_sum_le` and `abs_g_sub_sum_le`.
    - `Ai′`, `Bi′` use the derivative series `fD`, `gD`. Their tail bounds still need writing (T7);
      the term recurrences are there.
  - Constants: `c₁ = 3^{−2/3}/Γ(2/3)`, `c₂ = 3^{−1/3}/Γ(1/3)`.
    - `Γ(1/3)` is now fuel-free (`GammaSpecial`), and `Γ(2/3) = 2π/(√3 Γ(1/3))`.
    - `cbrt` and `π` exist.
    - So the old dependency list is empty.
  - Cancellation:
    - It occurs only in `Ai`, `Ai′` at `x > 0` (both `c₁f` and `c₂g` are about `e^{ζ}`, the result
      about `e^{−ζ}`).
    - It needs `⌈2ζ lg e⌉` guard bits, which is `≤ w` at the crossover. So the series region never
      works at more than about `2w` bits.
    - `Bi`, `Bi′` at `x ≥ 0` have all terms positive.
    - At `x < 0` amplitudes are `≍ |x|^{∓1/4}`; only zeros of the function cost extra (Ziv).
- **`x ≥ X(w)`: asymptotic, with brackets taken straight from proven theorems.**

  | Function | Expansion | Remainder bound (Lean) |
  |---|---|---|
  | `Ai` | 9.7.5 | `dlmf_9_7_5_real`: `0 ≤ (−1)ⁿεₙ ≤` first neglected term, so consecutive partial sums bracket the value |
  | `Ai′` | 9.7.6 | `dlmf_9_7_6_real`, same form (`n ≥ 1`) |
  | `Bi` | 9.7.7 | `dlmf_9_7_7_bound` (factor `χ(n+1/6) + 1`, with `airyChi_bounds`) |
  | `Bi′` | 9.7.8 | `dlmf_9_7_8_bound` (factor `χ(n) + 1`) |

  - Ingredients: `exp(±ζ)`, `x^{1/4} = √√x`, `√π`, and `ζ = (2/3)x√x`.
    - `ζ` is not dyadic. Carry an enclosure of `ζ` (the `LConv` calculus, `Equiv/EnclConv`) and
      evaluate `exp` on it; the `…Rat`-style "enclosed argument" path from the Γ family does this.
  - The sum `∑ uₖ ζ^{−k}` has rational `uₖ` (`airyU`, recurrence in `dlmf_9_7_2`). Evaluate it by
    Horner in interval arithmetic, or by rectangular splitting (MCA §4.4.3) for large `n`.
- **`x ≤ −X(w)`: the oscillatory region (old item T6 is now DONE).**
  - Representation: `√π x^{1/4} Ai(−x) = cos θ · P + sin θ · Q`, and the `Bi` analogue
    (`airyAi_neg_eq_PQ`, `airyBi_neg_eq_PQ`), with `θ = ζ + π/4`.
  - `P`, `Q` have explicit sign-and-first-neglected-term remainders (`dlmf_9_7_iii_P`,
    `dlmf_9_7_iii_Q`, every `n`), so again partial sums bracket the value.
  - `Ai′`, `Bi′`: `airyAiD_neg_eq_PQ`, `airyBiD_neg_eq_PQ` with `dlmf_9_7_iii_PD` (`n ≥ 1`) and
    `dlmf_9_7_iii_QD`.
  - Cost driver: `cos θ`, `sin θ` for `θ` up to `≈ x^{3/2}`.
    - `SinCos` does one exact argument reduction, so it needs `π` to `w + lg θ` bits.
    - `θ` itself is an enclosure, not a dyadic. Feed `SinCos` an interval and widen the bracket by
      its width (the Lipschitz constant of `sin`, `cos` is `1`).
  - Alternative near the zeros: the modulus/phase form `Ai = M sin θ`, `Bi = M cos θ` (9.8.1–2)
    with Nemes's bounds on `M²` (9.8.20) and `θ` (`dlmf_9_8_22_bound`).
    - It gives relative accuracy for `Ai(−x)` *near its zeros* (`θ − kπ` small) without the
      cancellation of `cos θ P + sin θ Q`.
    - It is worth a second code path only if Ziv retries near zeros show up in timings.
- **Exponentially improved expansions (9.7.20–9.7.23, `dlmf_9_7_23_Ai`/`AiD`, `airyGp_bound`):**
  optional later.
  - They would lower the crossover `X(w)`.
  - They need the terminant `G_p` to precision, i.e. incomplete Γ (Chapter 8 plan), so they come
    after that.
- **Exact cases and conventions (approved by the user 2026-12-17):**
  - `f(−0) = f(+0)`; NaN gives NaN.
  - `Ai(±∞) = +0` (as `mpfr_ai`); `Bi(+∞) = +∞`, `Bi(−∞) = +0`.
  - `Ai′(+∞) = −0`, `Bi′(+∞) = +∞`.
  - `Ai′(−∞)` and `Bi′(−∞)` are NaN: the amplitude `|x|^{1/4}` is unbounded and oscillating.
  - Malachite has no Airy functions; these are our extension of the `mpfr_ai` convention.
  - Checked 2026-12-16 against the MPFR 4.2.2 manual (documentation only, no code read). `mpfr_ai`
    is the only Airy function: no `Bi`, `Ai′`, `Bi′`, Scorer functions or zeros. It documents NaN →
    NaN and ±Inf → +0, nothing about zero inputs (the general rules apply: `Ai(±0) = Ai(0) > 0`,
    no signed-zero question). MPFR's own note: "not intended to be used with large arguments",
    "works with abs(x) typically smaller than 500"; the manual lists it as "incomplete,
    experimental" since 3.0. Our conventions agree with its two documented special values; the
    rest are ours.
- **Bounded `AzFloat`:** decide overflow and underflow early from proven inequalities.
  - `Bi(x) ≥ e^{ζ}/(√π x^{1/4}) · (1 − (χ(7/6) + 1)u₁/ζ)` (`dlmf_9_7_7_bound`, `n = 1`) for large
    `x`, so `ζ > (2^{30}+2) ln 2` means certain overflow.
  - `0 < Ai(x) ≤ e^{−ζ}/(2√π x^{1/4})` (`dlmf_9_7_5_real` with `n = 0`) gives certain underflow.
  - So `fitRange` never has to see `exp` of a `2^{30}`-scale argument.

### Step 2: Scorer functions

- **`Hi` series region.**
  - 9.12.17 gives `Hi(x) = (3^{−2/3}/π) ∑ Γ((k+1)/3)(3^{1/3}x)^k/k!`.
  - Splitting `k mod 3` gives `Γ((k+1)/3) = (rational) · {Γ(1/3), Γ(2/3), 1}`.
  - So `Hi` is three exact binary-splitting series (rational term ratios) times known constants.
  - All terms are positive for `x > 0`: no cancellation.
  - The new lemma needed is the `k mod 3` split as a `HasSum` statement (from `scorerHi_hasSum`,
    `Section12Series`, and `Γ(n + a) = (a)ₙ Γ(a)`).
  - `Hi′` is analogous (9.12.18).
- **`Hi(−x)`, `x > 0` large.**
  - The series cancels badly: the terms are about `e^{ζ}`, the value about `1/(πx)`.
  - Use 9.12.27 at `ph(−z) = 0`: `dlmf_9_12_27` with `δ = 2π/3` gives a remainder
    `≤ (3n)!/(π 3ⁿ n! x^{3n+1})`.
  - The optimal `n ≈ x³/9` makes the error superexponentially small, so the crossover is only
    `x ≈ (3 w ln 2)^{1/3}`.
  - `Hi′(−x)`: `dlmf_9_12_28`.
- **`Gi`.**
  - For `x ≤ 0`: `Gi = Bi − Hi` (9.12.11). There is no cancellation beyond the zeros of `Gi` (Ziv),
    because `Hi(x) → 0` for `x → −∞`.
  - For `0 ≤ x ≤` crossover: `Gi = Bi − Hi` cancels about `2ζ lg e` bits, exactly like `Ai`.
    Alternatively use the Maclaurin series of `Gi` (9.12.15), which has the same cancellation.
  - For large `x > 0`: 9.12.25 (`dlmf_9_12_25`, `δ = π/3`) with remainder
    `≤ (3n)!/(π 3ⁿ n! (x sin(π/4))^{3n+1})`.
  - `Gi′`: 9.12.16 and 9.12.26.
- Conventions (approved by the user 2026-12-17):
  - `Gi(+∞) = +0`, `Gi(−∞) = +0`, `Gi′(+∞) = −0`, `Gi′(−∞)` NaN.
  - `Hi(+∞) = Hi′(+∞) = +∞`, `Hi(−∞) = Hi′(−∞) = +0`.

### Steps 3–4: zeros

- **Certified index.** By definition `a_k = θ⁻¹(kπ)` on `(−∞, 0]` (`airyZeroA`, `θ` strictly
  decreasing).
  - If rigorous bounds give `θ(lo) > kπ > θ(hi)`, then `a_k ∈ (lo, hi)`, and it is the *k*-th zero.
  - The bounds on `θ` come from Nemes's `dlmf_9_8_22_bound` (explicit, every `n`).
  - Near the origin, where that expansion is weak, count sign changes of `Ai` from `0` using the
    interlacing `a′_k` / `a_k` and the Wronskian 9.9.3.
- **Refinement.**
  - Start from 9.9.6 (`T(t)` through `t^{−10}`, `dlmf_9_9_6_t10`).
  - Then run interval Newton with enclosures of `Ai`, `Ai′` from step 1 (one evaluation of each per
    step; `Ai″ = x Ai` is free for Halley).
  - Ziv bracket: `[lo, hi]` with `Ai(lo)`, `Ai(hi)` of opposite strict signs inside the certified
    index interval.
- `a′_k`, `b_k`, `b′_k` work the same way with `φ`, `θ − π/2`, `φ − π/2` (`dlmf_9_8_23_bound`).
- `Ai′(a_k)` and the other values at zeros: evaluate step 1 on the enclosure of `a_k`; the
  `Lipschitz × width` widening is proven-style, as in `LConv`.
- **Gi′ zero `0.60907 54170 7…`.**
  - Bracket by bisection on the sign of `Gi′ = Bi′ − Hi′` in `(0, 4)`.
  - Uniqueness and simplicity are already proven (`dlmf_9_12_ix_GiD`), so a sign change certifies
    the zero.
  - Then reproduce DLMF's decimals in the kernel (`decide +kernel` on an `Encl`, as for the 9.2.5
    constants). This closes the last deferred numeric item of §9.12.
  - Negative zeros of `Gi`, `Gi′`: the index comes from the interlacing (`dlmf_9_12_ix_interlace`)
    plus counting from `0`.

### Fuel and the `ZivSpec` sets

- **Fuel-free at `x = 0` (new, cheap).** The values are `Ai(0) = 3^{−1/6}Γ(1/3)/(2π)`,
  `Ai′(0) = −3^{−1/3}/Γ(1/3)`, `Bi(0) = √3 Ai(0)`, `Bi′(0) = −√3 Ai′(0)`, and
  `Gi(0) = ½Hi(0) = Bi(0)/3`, `Gi′(0) = ½Hi′(0) = Bi′(0)/3`.
  - Each is algebraic times `π^a Γ(1/3)^b` with `b ≠ 0`.
  - The algebraic independence of `π` and `Γ(1/3)` (Chudnovsky, formalized: `GDeg`, `AlgOver ϖ`,
    `irrational_gamma_frac`) makes all of them non-dyadic.
  - So `x = 0` goes into the `N` set with a certified loop.
  - New lemma: the `GDeg` degree count for these eight monomials (the `3^{±1/6}`, `√3` factors are
    algebraic).
- **Every dyadic `x ≠ 0`: fuel.** Nothing is known, and it is *not* a Siegel–Shidlovskii
  consequence; see `docs/open_problems.md` 1.18.
  - `f`, `g` are E-functions, so `f(x)`, `g(x)` are algebraically independent over `ℚ̄` for algebraic
    `x ≠ 0`.
  - But `Ai(x) = c₁f(x) − c₂g(x)` with `c₁c₂ = 1/(2√3π)`, so "not dyadic" needs independence of
    `{π, Γ(1/3)}` from `{f(x), g(x)}`.
  - The same holds for `Gi`, `Hi`, and for the zeros `a_k` (also open).
- **`complete` needs `BracketConv`.**
  - Series region: exact sums plus one rounding per constant, so the widths are `O(2^{−w})` by the
    `EnclConv` rules.
  - Asymptotic regions: the bracket is two consecutive partial sums, width ≈ the first neglected
    term, which is `≤ 2^{−w}` once `x ≥ X(w)` and `n` is near optimal.
  - Zeros: interval-Newton contraction (a width lemma of the `LambertW`/`PsiZero` kind).

### Theory still to write (all small; the analysis is done)

| Item | Content |
|---|---|
| T7 | tail bounds for the derivative series `fD`, `gD` (as `abs_f_sub_sum_le`) |
| T8 | implementation equivalences: binary-splitting recurrences = partial sums; bracket correctness in each region; `ZivSpec` |
| T9 | `Hi`, `Hi′` series split by `k mod 3` into exact-rational series × `{Γ(1/3), Γ(2/3), 1}` |
| T10 | `GDeg` non-dyadicity of the eight values at `0` |
| T11 | zero index certificate: `θ(lo) > kπ > θ(hi) → airyZeroA k ∈ (lo, hi)` (from `invIic` and `airyTheta_strictAnti`), and the `φ` analogue |
| T12 | interval-Newton contraction lemma for Ziv convergence of the zeros |

### Order and size

1. Steps 1a (series region, `Ai`/`Bi` and derivatives) and 1b (`x ≥ X`) and T7, T8, T10.
2. Step 1c (`x ≤ −X`).
3. Step 2 (Scorer) and T9.
4. Steps 3–4 (zeros) and T11, T12; this closes the Gi′ decimals.
5. Steps 5–6.
6. Bounded `AzFloat` wrappers.
7. Timings (pause for the user first).
8. Step 7 (complex) after `AzComplexBigExpFloat` grows `exp`/`cpow`/`sin`/`cos`.

## Planned: the functions of DLMF Chapter 10 (design note, 2026-12-30, NOT STARTED)

DLMF §10.74 lists the methods: power series, asymptotic expansions, integration of the differential equation, quadrature, recurrence
relations, continued fractions, Newton or Halley iteration for zeros. This note says which of them fit the house pattern
(`…Bracket` + Ziv loop + `Equiv/…` + `ZivSpec`), and which bounds with **computable constants** exist in Lean. A theorem of the form
"there are `C`, `X` such that …" is of no use for a bracket.

### What can be used in a bracket

| Method | Lean | Range |
|---|---|---|
| power series, `J_ν`, `I_ν` | `besselJ_series_tail`, `besselI_series_tail` (complex `ν`, `z`), `besselJr_series_tail` (consecutive partial sums bracket `J_ν(x)`), all `Chapter10/Section74` | everywhere |
| power series, `Y_n`, `K_n` (10.8.1, 10.31.1) | `digammaSeries_tail` (`Section74`), with `ψ(k+1) + ψ(n+k+1) = H_k + H_{n+k} − 2γ` | everywhere |
| Hankel expansion, `J_ν`, `Y_ν` | `besselJ_eq_PQ`, `besselY_eq_PQ` with `dlmf_10_17_iii_even`, `dlmf_10_17_iii_odd` (`Section17Real`): the remainder is `θ` times the first neglected term, `0 ≤ θ ≤ 1` | real `ν > −½`, `x > 0`, `ℓ` large enough against `ν` |
| `K_ν` | `dlmf_10_40_ii` (`Section40Real`), same form | real `ν`, `x > 0` |
| `I_ν` | `besselIr_asymptotic` (`Section74`): explicit, `χ(ℓ) ≤ ℓ + 1` by `olverChi_le_add_one` | real `ν`, `x > 0`, `ℓ ≥ 1` |
| complex `z` | `dlmf_10_17_14` + `dlmf_10_17_15_row1/2/3`, `dlmf_10_40_11` + `dlmf_10_40_12` | complex `ν`, `z` |
| spherical Bessel functions | §10.49: finite sums, no error term | everywhere |
| recurrence relations | 10.6.1, 10.29.1 (exact); Miller's algorithm converges: `dlmf_10_74_iv_J`, `dlmf_10_74_iv_I` | integer orders |

**Not usable as they stand:** the expansions for large order. The constants in §10.19 (Debye), §10.20 (Airy type) and §10.41 (uniform,
modified functions; also 10.41.12–13) are existential, and so are those of the Kelvin expansions of §10.67–10.69. For Kelvin functions
explicit constants follow easily (T7); for large order they are real work (T9).

### Methods not planned

- **Integration of the differential equation (§10.74(ii)).** As for the Airy functions: it needs a validated ODE solver.
- **Quadrature (iii).** Its error bounds are weaker than those of the series and expansions.
- **Continued fractions (v)** give only ratios (`dlmf_10_10_1`, `dlmf_10_10_2`, `dlmf_10_33_1`, `dlmf_10_33_2`), and the theorems are convergence
  statements without a rate. The ratios are the same as those from Miller's algorithm.

### Step 1: `J_n`, `Y_n`, `I_n`, `K_n`, integer order `n`, real `x`

`w` is the working precision. The number of bits which the Hankel expansion can give is about `2x/ln 2 ≈ 2.885x` (smallest term near
`ℓ = 2x`, measured with mpmath at `n = 0`: 60.7 bits at `x = 20`, 581.7 at `x = 200`).

- **Series region.** For a dyadic `x` the sums are formed exactly by binary splitting (`AzNat/HypSplit`), term ratio
  `∓x²/(4(k+1)(n+k+1))`; the prefactor `(x/2)ⁿ/n!` is rational.
  - Cancellation: none for `I_n`; at most about `x/ln 2` bits for `J_n` (measured: 68 bits at `n = 0`, `x = 50`; less for larger `n`);
    at most about `2x/ln 2` bits for `K_n`. With `x < w/2.885` this is at most `w/2`, resp. `w`, guard bits.
  - `Y_n`, `K_n` need `ln(x/2)`, `γ`, `π` and a second sum with `H_k + H_{n+k}`. The harmonic numbers can be carried in the binary splitting
    (T2). For negative `n`: `J_{−n} = (−1)ⁿJ_n`, `K_{−n} = K_n`.
- **Hankel region.** Ingredients: `sin`, `cos` of `x − (½n + ¼)π`, `exp`, `√`, `π`; the coefficients `a_k(n)` are rational, with a two-term
  recurrence, so the sums can again be formed exactly. `ω = x − (½n + ¼)π` reduces to `sinCos x` and signs with `√2`; no reduction of an
  enclosure is needed.
  - The sum itself cancels when `x` is not large against `n²`: for `n = 50`, `x = 50` the largest term has 30 bits and only 114 of the
    144 bits are attainable; for `n = 50`, `x = 20` the expansion is useless.
- **The gap: large `n` and `x` larger than about `w/2.885` but smaller than about `n²`.** The series still works, with up to `x/ln 2` guard
  bits. The alternative costs `O(n)` operations at precision `w + O(log n)`:
  - `x > n`: `J`, `Y` by forward recurrence from the orders `0`, `1` (Hankel region); it is stable there;
  - `x < n`: `Y_n`, `K_n` forward; `J_n`, `I_n` backward (Miller, normalized by 10.12.4 or 10.35.5, or by one known value).
  - `J_n = R·J_0 + S·J_1` with exact rational `R`, `S` (Lommel polynomials) is exact but cancels for `n > x`.
  - Which one is faster must be measured. For very large `n` only expansions for large order remain (T9).
- **Columns.** `J_0, …, J_n` together (`besselJSeq`): Miller's algorithm, `O(n)`. This is the use case of the section "Future: Olver's algorithm".
  For a certified version the exact formula of `millerZ` gives the error: the computed column before normalization is a multiple of
  `J_k − (J_{N+1}/Y_{N+1})Y_k`.
- **Zeros of `J_n`, `Y_n` near `x`:** only the relative precision suffers; the Ziv loop raises `w`.

### Step 2: other orders

- **Rational or float order `ν`.** `J_ν`, `I_ν`: the same series with the prefactor `(x/2)^ν/Γ(ν + 1)` (`powRat`, `gammaRat`, `1/Γ` exist); `x > 0` only.
  Hankel region: the same theorems (`ν > −½`; other `ν` by the recurrence relations or 10.4.6).
- `Y_ν`, `K_ν` for non-integer `ν` near an integer: 10.2.3 and 10.27.4 divide by `sin(νπ)` and lose about `−lg|ν − n|` bits. The distance is known exactly, so the
  guard bits can be chosen in advance.
- **Half odd integers**: closed forms (§10.49), so the exact finite sum should be used, not the series.
- `H^{(1)}_ν`, `H^{(2)}_ν` of real arguments: the pair `(J_ν, Y_ν)`, one complex result.
- Derivatives: 10.6.2, 10.29.2 (two evaluations).

### Step 3: spherical Bessel functions, Kelvin functions

- `𝗃_n`, `𝗒_n`, `𝗂⁽¹⁾_n`, `𝗂⁽²⁾_n`, `𝗄_n`: `sin x`, `cos x` or `e^{±x}` times exact rational functions. For small `x` the closed form of `𝗃_n`, `𝗂⁽¹⁾_n` cancels
  (they are of order `xⁿ`); use the series there.
- `ber_n`, `bei_n`: real and imaginary part of the series at `z² = ∓ix²`, exact over Gaussian rationals; `ker_n`, `kei_n` as `K_n`. For large `x`:
  10.67.1–8 with explicit constants (T7).

### Step 4: zeros

- `j_{ν,m}`, `y_{ν,m}` are the points where `θ_ν = (m − ½)π`, `(m − 1)π` (`dlmf_10_21_i_J`, `dlmf_10_21_i_Y`).
- **Certified index without the deferred remainder claims of §10.18(iii).** If `P > 0` on `[x, ∞)` then `θ_ν(x) = x − (½ν + ¼)π + arctan(Q/P)`, because the
  right side is a continuous phase with the right limit at `∞` (the argument of `isPhaseAt_arg`, `Section68Phase`). `P > 0` follows from
  `dlmf_10_17_iii_even`, and `P`, `Q` have brackets. For small `x`: count sign changes using the interlacing 10.21.2–3.
- Start from McMahon's expansions (10.21.19) or 10.21.41; then interval Newton as for `psiZero`. DLMF's advice, "to ensure that no zeros are
  overlooked … the phase principle", is exactly this index.
- Zeros of the Kelvin functions: `kelvin_zeros_ber`, … give the index (`ν ≥ 0`).

### Step 5: complex arguments

The brackets for complex `z` are in the table; `AzComplexBigExpFloat` has `exp`, `ln`, powers and `Γ`. The new difficulty is the choice of the
sector in 10.17.15 and 10.40.12, and the Stokes phenomenon near the negative axis. DLMF's remark on §10.69 is a warning: the exponentially
small terms must be included only where they belong (`docs/dlmf_errata.md`).

### Fuel and the `ZivSpec` sets

See `docs/open_problems.md`, 1.20 and 2.8.

- `𝗃_n(x)`, `𝗒_n(x)`, `𝗂_n(x)`, `𝗄_n(x)` at rational `x ≠ 0`: fuel-free, by Lindemann–Weierstrass (a short proof, T5). `J_{n+½}(x)` etc. contain `√(2/(πx))` in addition:
  from the vendored Schanuel theorem.
- `J_n(x)`, `I_n(x)`, the ratios `J_{ν+1}/J_ν`, and the zeros `j_{ν,m}` for rational `ν`: transcendental by Siegel's theorem, **not formalized** (2.8). This is the
  most useful theorem to formalize for this chapter.
- `Y_n(x)`, `K_n(x)`, and `J_ν(x)` for other rational `ν`: open to our knowledge; fuel.

### Special values (to be confirmed by the user before step 1)

Proposed: NaN for NaN; `J_0(0) = I_0(0) = 1` exactly, `J_n(0) = I_n(0) = 0`, `n ≠ 0`; `Y_n(+0) = −∞`, `K_n(+0) = +∞`; `J_n(±∞) = Y_n(+∞) = K_n(+∞) = 0`,
`I_n(+∞) = +∞`; `x < 0`: parity for `J_n`, `I_n`, NaN for `Y_n`, `K_n` and for non-integer orders.

### Theory still to write

| Item | Content |
|---|---|
| T1 | implementation equivalences of the series: binary splitting = partial sum |
| T2 | binary splitting with harmonic numbers for `∑ (H_k + H_{n+k})u^k/(k!(n+k)!)`, and its equivalence |
| T3 | rational recurrence for `a_k(ν)`; `P`, `Q` brackets from `dlmf_10_17_iii_even/odd` for an implementation |
| T4 | propagation of enclosures through the recurrence relations (both directions), and an explicit error bound for Miller's algorithm |
| T5 | non-dyadicity of the spherical Bessel functions at rational arguments |
| T6 | the index certificate for zeros: `P > 0` on `[x, ∞)` gives `θ_ν(x)` |
| T7 | explicit constants for the Kelvin expansions, from `dlmf_10_40_11`, `dlmf_10_40_12` at `ph z = ¼π`, `−¾π` |
| T8 | Siegel's theorem for the Bessel functions (large; optional) |
| T9 | explicit constants for one expansion for large order (large; only if timings ask for it). First candidate: 10.41.4 (`K_ν`), whose proof has no matching of constants |

### Order

1. `J_n`, `I_n`: series, Hankel region (T1, T3). 2. `Y_n`, `K_n` (T2). 3. Spherical functions (T5). 4. Large `n` (T4), after timings.
5. Rational and float orders. 6. Zeros (T6). 7. Kelvin functions (T7). 8. Complex arguments. Wrappers for bounded `AzFloat` with each step; pause before
timings.

## Planned: the functions of DLMF Chapter 11 (design note, 2026-12-31, NOT STARTED)

DLMF §11.13 names the same methods as §10.74 (series, asymptotic expansions, quadrature, differential and difference equations) and gives no formulas.
Its two concrete remarks: `𝐇_ν`, `𝐋_ν` should be obtained from `𝐊_ν`, `𝐌_ν` for large `x` (11.2.5, 11.2.6), and Lommel and Anger–Weber functions are "similar".
House pattern and conventions as in the note on Chapter 10, which this one presupposes.

### Dependencies

- `𝐇_n`, `𝐋_n`, integer `n`, by the series: **only `π`**. `𝐇_n(x) = (2/π)·x^{n+1}/(2n+1)!!·∑`, term ratio `∓x²/((2k+3)(2k+2n+3))`: exact with `AzNat/HypSplit`. This does
  not wait for Chapter 10.
- Large `x`: `𝐇_ν = 𝐊_ν + Y_ν`, `𝐋_ν = 𝐌_ν + I_ν` need the Hankel regions of `Y_ν`, `I_ν` (Chapter 10, step 1 and `Y_n`).
- `𝐊_n` for small `x` needs the series of `Y_n` (log term, `γ`, harmonic numbers: T2 there). `𝐌_n` for small `x` needs `I_n` only.

### What can be used in a bracket

| Method | Lean | Range |
|---|---|---|
| series, tail | `struveH_series_tail`, `struveL_series_tail` (complex `ν`, `z`), `struveHr_series_tail` (partial sums bracket `𝐇_ν(x)`, real `ν > −3/2`), `Chapter11/Section13` | everywhere |
| `𝐊_ν`, large `x` | `dlmf_11_6_1_remainder` (`Chapter11/Section6`): `θ` times the first neglected term, `0 < θ ≤ 1` | real `ν`, `x > 0`, `m ≥ ν − ½` |
| `𝐌_ν`, large `x` | **existential only** (`dlmf_11_6_2`) (S2) | |
| all of them, large `z` | `lommelS_remainder_le`, `struveK_remainder_le`, `angerAc_remainder_le` (`Chapter11/Section13`), from `\|S_{μ,ν}(z)\| ≤ lommelBd μ ν z`, `ℜμ < −½`; for real `x > 0`, `μ`: `lommelBd = e^{\|ν²−¼\|/(2x)}x^μ/(−μ − ½)` | complex `μ`, `ν`, `z`; `𝐊_ν` is `μ = ν`, `𝐀_ν` is `μ = 0, −1` |
| `ν = n + ½` | closed forms 11.4.1–11.4.3, 11.4.5–11.4.12 | everywhere |
| `𝐄_n`, `𝐉_n`, integer `n` | `dlmf_11_10_22`, `dlmf_11_10_23` (`𝐇_n` and a polynomial in `x^{±1}`), `dlmf_11_10_29` (`J_n`) | everywhere |
| `𝐉_ν`, `𝐄_ν`, other `ν` | 11.10.8–11.10.11 (series), 11.10.15–16 + S3 (large `x`) | |
| Lommel `s_{μ,ν}` | 11.9.3 (rational coefficients for rational `μ`, `ν`) | everywhere |

Not usable (existential constants): 11.6(ii)–(iii), §11.11, i.e. everything for large order.

### Regions, measured (mpmath, 2026-12-31)

`w` = working precision, `x/ln 2 ≈ 1.443x`. Bits, relative to the result:

| `ν`, `x` | best accuracy of 11.6.1 for `𝐊_ν` (at term) | cancellation in the series of `𝐇_ν` | cancellation in `𝐋_ν − I_ν` for `𝐌_ν` |
|---|---|---|---|
| 0, 50 | 71 (25) | 68 | 74 |
| 0, 200 | 288 (100) | 284 | 292 |
| 5, 50 | 89 (28) | 52 | 56 |
| 20, 50 | 100 (37) | 31 | 34 |
| 50, 50 | 59 (60) | 16 | 19 |
| 50, 200 | 400 (128) | 157 | 161 |

- The expansion of `𝐊_ν` gives about `1.44x` bits, **half** of what Hankel's expansion gives for `J`, `Y` (`2.885x`). So the switch is at `x ≈ w/1.44`, and at that point the
  series of `𝐇_ν` needs up to about `w` guard bits: twice the precision, no gap.
- `𝐋_ν`: no cancellation at any `x`. For large `x`, `𝐌_ν/𝐋_ν = O(e^{−x})`: only `w − 1.44x` bits of `𝐌_ν` are needed, none beyond `x ≈ w/1.44`, where a crude bound suffices.
  Hence `𝐋_ν` needs S2 only for speed.
- `𝐊_ν` as `𝐇_ν − Y_ν`: at most a few bits more than the cancellation inside the two series.
- `𝐌_ν` as `𝐋_ν − I_ν`: one series with coefficients `1/(Γ(k+3/2)Γ(k+n+3/2))` minus another; about `1.44x` guard bits.
- Unlike `J_n`, larger `n` is harmless for `x` large against `n`: the terms of 11.6.1 beyond `m ≥ n − ½` alternate and the first ones do not cancel.
  Large `n` with `x < n`: series.

### Methods not planned

- **Quadrature (§11.13(iii))**, **differential equations (iv)**: reasons as for Chapter 10. The stability remarks of (iv) (no stable direction for `𝐌_ν`) do not concern us.
- **Difference equations (v)**: 11.4.23, 11.4.25 only for columns `𝐇_0, …, 𝐇_n`; the inhomogeneous case is Olver's algorithm (3.6(v), example 3.6(vi): `𝐄_n(1)`).

### Theory still to write

| Item | Content | Size |
|---|---|---|
| S1 (DONE 2026-12-31) | tail of 11.2.1, 11.2.2: ratio bound; for real `ν > −3/2` consecutive partial sums bracket `𝐇_ν(x)` | small |
| S2 | `𝐌_ν(x)`, `ν > −½`: 11.6.2 with explicit constants, from 11.5.4 (`(1 − t²)^{ν−½}` expanded on `[0, 1]`, tails `O(e^{−x})`) | medium |
| S3 (DONE 2026-12-31) | the bound of `S_{μ,ν}` with its constant, and from it explicit remainders of 11.9.9, 11.6.1 (every `m`), 11.11.2–4 | small |
| S4 | binary splitting = partial sum for the new ratios (instances of `HypSpec`) | small |
| S5 | non-dyadicity at `ν = n + ½` and rational `x > 0`: `𝐊_{n+½}(x)` is a nonzero rational times `1/√(πx)`, from the transcendence of `π`; `𝐇_{n+½}`, `𝐋_{n+½}`, `𝐌_{n+½}` from the vendored Schanuel theorem | small to medium |

### Fuel

Integer orders need fuel at every `x ≠ 0` (`docs/open_problems.md`, 1.21): `𝐇_n(x)` is `1/π` times the value of a series with rational coefficients. Fuel-free: S5; `𝐄_n(0)`.

### Special values (to be confirmed by the user before step 1; deferred by the user 2026-12-31)

Proposed, `x` real: NaN for NaN. `𝐇_n(−x) = (−1)^{n+1}𝐇_n(x)`, the same for `𝐋_n`; NaN for `x < 0` with non-integer `ν`, and for `𝐊`, `𝐌` with `x < 0`.
`𝐇_n(0) = 𝐋_n(0) = 0` for `n ≥ 0`, `𝐇_{−1}(0) = 𝐋_{−1}(0) = 2/π` (correctly rounded), infinite for `n ≤ −2`. `𝐊_n(+0) = +∞`; `𝐌_0(0) = −1`, `𝐌_n(0) = 0`, `n ≥ 1`.
At `+∞`: `𝐋_n → +∞`; `𝐇_n` and `𝐊_n → 0, 2/π, +∞` for `n < 1`, `n = 1`, `n > 1`; `𝐌_n` the negatives of these.

### Order

1. `𝐇_n`, `𝐋_n` by series (S1, S4): independent of Chapter 10, correct for all `x`, slow for large `x`. 2. `𝐄_n` (exact combination with 1). 3. After `Y_n`, `I_n` exist:
large `x` for `𝐇_n`, `𝐋_n`; `𝐊_n`, `𝐌_n` (S2). 4. Rational and float orders; half odd integers in closed form (S5). 5. `𝐉_ν`, `𝐄_ν`, `𝐀_ν`, Lommel functions (S3): these are
wanted eventually (user, 2026-12-31). 6. Complex arguments (S3 covers the large-`z` side for `|ph z| < π`, with a constant that grows near the negative axis).
Pause before timings.

## Planned: the functions of DLMF Chapter 12 (design note, 2027-01-01, NOT STARTED)

DLMF §12.18 is one paragraph: the functions are confluent hypergeometric functions, so the methods of §13.29 apply (series, recursion, integrals, differential equations, asymptotic expansions, series of
Bessel functions). It cites Temme (2000) and the papers of Gil, Segura and Temme (2004, 2006, 2011). Our algorithms come from the formulas of the chapter, not from that software. §12.21 knows of no research software for
complex arguments. House pattern as in the notes on Chapters 10 and 11.

### Functions

`U(a, x)`, `V(a, x)`, `W(a, x)`, real `a`, `x`, and their derivatives; `D_ν(x) = U(−½ − ν, x)` as a wrapper. `erf`, `erfc` and Dawson's integral are the cases `a = ±½` (12.7.4, 12.7.5); we do not have them yet, and they need the
same two methods with one parameter less (see the plan for Chapter 7).

### Dependencies

- `U`, `V`: `exp`, `√`, `π`, `2^y`, the real `1/Γ` (`reciprocalGammaRat`, all there). **Nothing from Chapters 10 or 11.** The entire `1/Γ` in 12.2.6–12.2.9 has no poles, so no value of `a` is exceptional.
- `W`: `W(a, 0)`, `W′(a, 0)` need `|Γ(¼ + ½ia)/Γ(¾ + ½ia)|` (12.14.1, 12.14.2): the complex `ln Γ`, also there.

### What can be used in a bracket

| Method | Lean | Range |
|---|---|---|
| series of `U`, `V` | `dlmf_12_4_1`, `dlmf_12_4_2`: `u₁`, `u₂` are `e^{−¼x²}M(·, ½ or 3/2, ½x²)`; **no tail bound yet** (P1) | everywhere |
| series of `W` | `dlmf_12_14_8` with `dlmf_12_14_15_16`: `M(¼ − ½ia, ½, ½ix²)` | everywhere |
| `U`, large `x > 0` | `dlmf_12_9_ii`: at most the first neglected term | real `a > −½`, every `N` |
| `U`, complex `a`, `z` | `pcfUN_sub_le`, explicit | `ℜa > −½`, `\|ph z\| < ¾π` |
| `U`, `a ≤ −½`, large `x` | existential only (`dlmf_12_9_1`) (P2) | |
| `W`, large `x` | `pcfUN_sub_le` at `ph z = ∓¼π`, `ℜ(ia) = 0`, with `θ → ±¼π`: explicit; `dlmf_12_14_17` itself is existential (P4) | real `a` |
| `V`, large `x` | existential only (`dlmf_12_9_2`) (P3) | |
| recurrences, derivatives | `dlmf_12_8_1` – `dlmf_12_8_8` | everywhere |
| `x < 0` | series, or `dlmf_12_2_15`, `dlmf_12_2_16` | everywhere |
| half odd integers | `dlmf_12_7_1` – `dlmf_12_7_3`: Hermite polynomials | everywhere |

Not usable (existential constants): §12.10, §12.14(ix), i.e. everything uniform in large `|a|`.

### Regions, measured (mpmath, 2027-01-01)

`x²/(2 ln 2) ≈ 0.72x²`; `w` = working precision. Digits grow with the *square* of `x`, so the switch comes early: about `x = 1.18√w`, that is 13 at 128 bits and 38 at 1024.

Bits lost in the series (largest term against the result):

| | `x = 5` | 10 | 20 | `−5` | `−20` |
|---|---|---|---|---|---|
| `U`, `a = 0.3` | 16 | 70 | 286 | 0 | 0 |
| `U`, `a = −10.3` | 5 | 20 | 213 | 6 | 0 |
| `U`, `a = −60.3` | 35 | 43 | 46 | 35 | 0 |
| `U`, `a = 200.3` | 200 | 411 | 874 | 0 | 0 |
| `V`, `a ≥ 0.3` | 0 | 0 | 0 | 0 | 0 |
| `V`, `a = −60.3` | 35 | 47 | 0 | 38 | 0 |
| `W`, `a = 0.3` | 14 | 68 | 284 | 19 | 281 |
| `W`, `a = 60.3` | 108 | 227 | 483 | 0 | 211 |

Best accuracy of the asymptotic expansion of `U` (bits): `a = 0`: 20, 293, 1809 at `x = 5, 20, 50`; `a = −10.25`: 51, 362, 1905; `a = 30`: none at 5, 139 at 20, 1575 at 50; `a = 200`: none below about 30, 805 at 50. That of `W`:
75, 292, 1809 at `x = 10, 20, 50` for `a = 0.3`; 0, 163, 1674 for `a = 60.3`.

- **`V(a, x)` and `U(a, −x)` for `x > 0`, `a > −½`: all terms have one sign.** The series gives them at every `x` without guard bits; large `x` only costs terms (about `x²`). An expansion is needed for speed only.
- `U(a, x)`, `x > 0`, moderate `a`: at the switch the series needs up to `w` guard bits, twice the precision, and there is no gap, as for Struve. The loss is a cancellation of `U(a, 0)u₁` against `U′(a, 0)u₂`, so it can be predicted.
- **Large `a > 0` is the bad case of `U`**: the loss grows like `x√a` and the expansion starts late. The series stays correct. Remedies, after timings: recurrence 12.8.1 from a smaller `a`? No: `U` is the recessive solution as `a → +∞`, so that is
  Miller's algorithm (T4 of Chapter 10); or 12.10.3 with explicit constants.
- Large `−a`: the loss is moderate (oscillation for `x < 2√(−a)`).
- `W` has no good direction for small `a`: a loss of `0.72x²` on both sides, then 12.14.17.

### Method for the series

For a rational `a` and `x` the term ratio `(c + k)/((b + k)(k + 1))·½x²` is rational: exact with `AzNat/HypSplit`, two sums (`u₁`, `u₂`) with the same factors. For `W` the same over the Gaussian rationals, one new engine; or the
real three-term recurrence of 12.14.11, 12.14.12, which splits into 2×2 matrices and is slower. A full-precision float `x` makes the numbers in the splitting long; then the plain loop in fixed point, as for `exp`.
`e^{−¼x²}` and the gamma factors multiply outside.

### Exact values

- `U(−n − ½, x) = e^{−¼x²}Heₙ(x)`: compute it this way, with the exact `Heₙ(x)`. It is `0` at the rational zeros of `Heₙ`, which are integers: `U(−5/2, ±1) = 0`. Ziv's loop alone would not end there.
- `x = 0`: `U(−½, 0) = 1`, `U(−2m − ½, 0) = (−1)ᵐ(2m − 1)!!`, `U(−2m − 3/2, 0) = 0`, `U′(−2m − ½, 0) = 0`; `V(a, 0) = 0` at `a = 2m + 3/2` and `a = −2m − ½`,
  `V′(a, 0) = 0` at `a = 2m + ½` and `a = −2m − 3/2`.
- `V(n + ½, x) = √(2/π)e^{¼x²}qₙ(x)`, `qₙ` the Hermite polynomial with positive signs.
- Near paths: `x` tiny, where the value is next to that at `0`, and `a` next to a half odd integer. At `x = 1`, `a = −5/2 + ε` the value is tiny, of size `ε`: guard bits by `ε`, or an expansion in `a`.

### Methods not planned

- **Quadrature** (12.5.1, 12.5.6; Gil et al. 2004) and **differential equations** (Taylor steps): reasons as for Chapter 10.
- **Series of Bessel functions**: would need `I_ν` of many orders; no gain over the series above.
- Chebyshev expansions (§12.20): fixed precision only.

### Theory still to write

| Item | Content | Size |
|---|---|---|
| P1 | tail of `M(c, b, z)` by the ratio bound, complex `c`, `z`; brackets of `u₁`, `u₂`. Serves Chapter 13 as well | small |
| P2 | 12.9.1 with explicit constants for `a ≤ −½`: by 12.8.1 from two values `a + n`, `a + n + 1` (no new theory), or directly for `2N ≥ −a − ½` | small to medium |
| P3 | 12.9.2 (`V`) with explicit constants, from 12.2.20 and `pcfUN_sub_le` at `ph z = ½π`. There `cos(·) ≥ 2^{−½}` at best, so each term of the expansion costs a bit: accuracy about `0.2x²` bits in place of `0.72x²`, unless the bound is refined. Speed only | small to medium |
| P4 | 12.14.17 (`W`) with explicit constants: the limit `θ → ±¼π` in `pcfUN_sub_le` gives `Γ(½ + 2N)/(\|Γ(½ + ia)\| 2ᴺN! x^{2N})`, no loss for small `a`; then real and imaginary parts | small |
| P5 | binary splitting over `AzGaussianInt` and its equivalence | small to medium |
| P6 | `Heₙ` at a rational, exact, and its rational zeros | small |
| P7 | no fuel at half odd integers, below | small |
| P8 | index of the zeros: `pcfTheta` and `dlmf_12_11_i_count` count them; then interval Newton, as in step 4 of Chapter 10 | medium |
| P9 | explicit constants for one expansion uniform in `a` (large; only if timings ask for it) | large |

### Fuel

`docs/open_problems.md`, 1.22. Fuel-free: `U(−n − ½, r)`, rational `r ≠ 0`, by Lindemann–Weierstrass; `V(n + ½, r)` by the vendored Schanuel theorem (`π`, `e^{½r²}`). Otherwise fuel, including `U(½, r)`, i.e. `erfc`.

### Special values (to be confirmed by the user before step 1)

Proposed: NaN for NaN and for `a = ±∞`. All three functions are entire in `x`, so there is no domain question for finite arguments. `U(a, +∞) = 0`; `V(a, +∞) = +∞`, also where `V(a, ·)` has zeros. `U(a, −∞)`: by 12.2.15 `+∞` or `−∞`
with the sign of `1/Γ(½ + a)`, and `0` at `a = −n − ½`. `V(a, −∞)`: the sign of `sin πa`, by 12.2.16; at an integer `a` the leading term vanishes and the limit is `0`. `W(a, ±∞) = 0` (oscillation with amplitude `|x|^{−½}`).

### Order

1. `erf`, `erfc`, Dawson: P1 for one parameter, the bound of `dlmf_12_9_ii` at `a = ½`. 2. `U` at rational `a`, `x` for `a > −½`, `U(a, −x)`, `V` (P1). 3. Half odd integers (P6, P7). 4. `a ≤ −½` (P2), derivatives. 5. Floats, near paths.
6. `W` (P5, P4). 7. Speed for large `x` (P3) and large `a`, after timings. 8. Zeros (P8). 9. Complex arguments: the series and `pcfUN_sub_le` are already stated for them. Wrappers for bounded `AzFloat` with each step; pause before timings.

## The Pochhammer family revisited (2026-12-31)

An exception to the pause of AzFloat work, at the user's request, after two notes from Malachite (its
`azurite-pochhammer-note.md` and `azurite-generalized-pochhammer-note.md`).

**The problem.** Ziv's loop on two values of `ln Γ` needs about as many bits as the exponents are large where the value is
close to a simple one. Before (interpreted, 20 bits): `x = 4^k`, `y = 1/2` 3.9 s at `k = 1000`, 51 s at `k = 4000`; `x = y = 2^(−k)` 1.3 s and 46 s.

**Near paths** (`PochhammerNear`, `GenPochhammerNear`): huge `x`, tiny `x`, tiny `y`, `x` and `y` both tiny. Each is an `Option` in front
of the loop, needs only a proof of soundness, and costs the same at the exponent `10^30` as at `1000`.

**No fuel.**
* `pochhammer`, `pochhammerRat`, `fallingFactorial`, `fallingFactorialRat`: everywhere. `Γ(x + y)/Γ(x)`, floats and rationals: where `x`, `y` or `x + y` is an
  integer. For an integer `y` the value is rational, and the exact quotient stands behind the loop; for a positive integer `x` or `x + y` it is irrational.
* `pochLoopFuel`: the loop stops where the exact product is the cheaper one. Without it `1/(x − 1)` at `x = 1 + 2^(−K)`, a power of two, used up the whole fuel
  before the exact quotient was formed.
* The certificates `pochRatApprox_cert` and `recipPochRatApprox_cert` and the test `recipPochRatSpecial` are gone: the exact quotient replaces them.

**A difference from the notes.** The cancellation-free form of `ln Γ(x + y) − ln Γ(x)` was not adopted: the path for a huge `x` covers its range except for `|y|`
between about `√x` and `x`, where the cancellation is at most about half of the digits of `ln Γ`.

**Tests.** 280 random arguments in all the regimes, at 12 and 53 bits in three modes, agree with mpmath; the guards have the exponents `±10^30`.

**Left.**
* (Done, same day.) A tiny negative `x` with an ordinary `y`, and any argument next to a pole: the sine of the reflection formula was taken finer by the lost bits (`sinLostBits`), 1.3 s
  interpreted at `2^(−16000)`. `gammaSinOfFrac`, shared by `Γ`, `1/Γ`, `ln Γ`, Beta and the quotients, now uses `sinOfEnclNear`: `y − y³/4 < sin y ≤ y` (`sinOfEnclSmall`) once `y²` is
  below `2^(−w−16)`. Below 50 ms at `2^(−10^30)`. The width bound is unchanged (`sinOfEnclNear_width`), and with it the certificates. `digammaCot` (sine and cosine) still takes the lost bits.
* `x < 0` tiny with `|x|` within a factor of about `2^8` of `y²`: `|x/y|` and `|y|` nearly cancel, and the loop remains.
* Rational arguments with other denominators have no near paths; their size is then at least the exponent.
* Untimed in compiled code.

### The `Γ` family next to an integer (2026-12-31)

Where `Γ`, `1/Γ`, `ψ` or `ψ⁽ᵐ⁾` is next to a short number, the loop needed about as many bits as the distance `d` to the integer is small: `1/Γ ≈ ±n! d` at every pole, `ψ ≈ −1/d` and the low
polygammas at a power of two `d`, `Γ` at `−1`, `−2` and at the positive integers. Now `GammaNear`, `PolygammaNear` (the test of `NearRound`, moved out of `PochhammerNear`).
Interpreted, `d = 2^(−800)`, 53 bits, on a busy machine: `Γ`, `1/Γ` 1.6–2.4 s → at most 12 ms; `ψ` 1.4 s → 2 ms; `ψ′` 11 s → 2 ms; `ψ″` 16 s → 3 ms; at `2^(−16000)` `ψ` 4 ms, `ψ″` 8 ms.

### Beta next to integer arguments (2026-12-31)

`BetaNear`, for floats and rationals (`betaFloatRat` inherits it). With one argument next to an integer the correction is of first order, `d(θ₁ − θ₂)`, and the side is that of a difference of two
values of `ψ`, taken once at 64 bits; with both, the first-order terms cancel and `½ ≤ ξ ≤ 3` in `e^(−xyξ)`. Interpreted, on a busy machine, `ε = 2^(−500)`, 53 bits: `B(ε, ½)` 842 → 36 ms,
`B(−1 + ε, ½)` 872 → 41 ms, `B(1 + ε, 2 + ε)` 763 → 3 ms, `B(ε, ε)` 3961 → 1 ms; `B(2^(−10^30), ½)` 39 ms. `B(−1 + ε, 3)`, where the two values of `ψ` are equal, by the exact quotient:
20.7 s → 33 ms at `2^(−1200)`.

**Rationals: the leading term must be exact.** The first version enclosed `d` and `b` and formed the leading term from the enclosures. With `b = 1/3`, `B(1 + ε, b) ≈ 3`, or with `d = ε/3`,
`1/d = 3/ε`, the leading term is a short number that the enclosures never show exactly, and the loop ran anyway. The `…Of` functions now take the leading term as an argument, for rationals formed
exactly and rounded once (`ratNearEncl`, `gammaRatLead`, `betaRatLead`, `betaRatLead2`). This concerned `Γ`, `1/Γ`, `ψ`, `ψ⁽ᵐ⁾` of a rational as well, and, at `0`, the older `polygammaRatTiny?`
(`polygammaNearOf` now covers the pole at `0`).

**Competing corrections (2027-01-01).** The leading term can itself be as close to a short number as the correction is small, on the other side: `B(2 + 3u, 1 − u) = ½(1 − 2u² + …)(1 + 3ξu² + …)`, 18–28 s at
`u = 2^(−260)`. Then the size of the correction decides, not its side: `nearExp?`, with `ξ = π²/6` up to `4(|x| + |y|)` (`psiR_slope`) and the enclosure of the difference of the values of `ψ`.
15 ms at `2^(−260)`, 0.9 s at `2^(−16000)`.

**Left.** Cases where the two values of `ψ` are equal or too close for 64 bits and no argument is an integer (none known that matter). Polygammas of high order at a moderate distance from a pole.

**The complex functions next to integers (fixed 2027-01-01, interpreted times on a busy machine, both parts at 53 bits, distance `2^(−300)`).**
* `ψ`: at most 0.13 s everywhere tried (`DigammaNear` covered the poles in every direction already).
* `Γ`, `1/Γ` (`GammaTaylor`, tried before the loops, floats and Gaussian rationals): `Γ(k + x)` is an exact rational function of `x` times `Γ(1 + x)`, whose Maclaurin polynomial of degree `2` has a proven
  remainder (`CGamma.gamma_expansion`; the one of the imaginary part is proportional to `Im x`). `Γ(−1 + ε(1 + i))` 6.9 → 0.25 s, `1/Γ(−3 + ε(1 + i))` 7.1 → 0.29 s, `Γ(3 + ε(1 + i))` 1.3 → 0.08 s.
* `B` (`BetaTaylor`): both arguments next to integers through `1 − ζ(2)xy + ζ(3)xy(x + y)`, one of them through `1 + (ψ(1) − ψ(c))x + …`. `B(ε(1 + i), ½)` 14 → 0.7 s, `B(ε(1 + i), ½ + i)` 8 → 0.7 s,
  `B(1 + iε, ½)` 10.5 → 0.14 s, `B(iε, iε)` 32 → under 2 s. The cubic term decides where both distances are imaginary.
* `B`, `ln B` with exponents far apart, like `2^(−10^30)` (`BetaGap`, `SumGamma`): forming `a + b` ran out of memory. Now `a + b` stays a list of terms: `1/Γ` and `ln Γ` are enclosed at such a sum (`crgamSum`, `clgamSum`), the tests
  for zeros and poles are exact without forming it (`isZeroSum`, `isPoleSum`, `axisKSum`), an integer argument up to 16 (64 on an axis) is rounded from the exact rational value, and next to integers the parts are quotients of exact
  sums plus the enclosure of a correction (`gapOne?`, `gapBoth?`). All cases tried take 0.01–0.9 s. At ordinary exponents 207 results of these paths agreed with the older ones.
* `ln Γ`, `ln B`: at most about 1 s where tried, except `ln B` next to `(1, 1)`, where the value itself is tiny (11 s).
* The real `B` of two tiny arguments (`betaPoles?` in `BetaNear`): between `1/x + 1/y − 4(x + y)` and `1/x + 1/y − (x + y)/4`, as quotients of exact sums, from `B(x, y) = (1/x + 1/y) e^(−xyξ)`. `B(2^(−10^30), 2^(−3·10^29))` did
  not end before.

**Left.** `ln B` next to `(1, 1)`. With exponents near `−10^30`: the complex `B` of a tiny argument and a complex one that has a tiny part itself, like
`2^(−10^30)(1 + i)` and `½ + 2^(−10^30)i` (needs the second-order term for a complex `c`).

## The series and the rising product of the `Γ` family (2027-01-01, user request)

**Where the time went** (`ln Γ(1/3)`, prototype measurements, ms at levels `w = 1024` / `4096`): the rising product
`x (x + 1) ⋯ (x + δ − 1)` 4.3 / 100, Stirling's series 1.9 / 45, the tangent numbers 1.4 / 67, all 9.0 / 234.

* **Terms of decreasing precision** (an idea of the Malachite project).  A term of size `2^(−e)` needs `e` bits less than
  the sum for the same absolute error.  `altSumLoop` makes the term `k + 1`, and the power of `1/y` in it, at
  `V + 8 − e` bits (at least `lg V + 32`), `e` from the exponent of the term `k` (`seriesPrec`): no estimate of the
  next term is needed, as the terms decrease.  The loops of `ln Γ`, `ψ`, `ψ⁽ⁿ⁾` and the Glaisher–Kinkelin constant are now this
  one loop; the Barnes `G` makes the same terms as a list (`barnesQList`) and sums it twice (`altTableLoop`).
  Proof (`Equiv/AltSeries.lean`): soundness does not depend on the precisions.  For the width, the relative width `λ_k`
  of the power grows, but `t_k λ_k` stays below what it would be at precision `V` (`SeriesState`), because
  `t_{k+1} ≤ t_k`.  That is `36 a_{k+1} ≤ 2k (2k − 1) a_k`, from `ζ(2k + 2) ≤ ζ(2k)` (`stirlingCoeffT_succ_le`), for
  `k ≤ 2.7 y` (`stirlingTerm_succ_le`, `polyT_succ_le`, `glaisherTau_succ_le`).  The bounds of the widths, and so
  everything after them, did not change.
* **The rising product in groups** (`risingEncl`, `Equiv/RisingEncl.lean`).  `(x + j)(x + δ − 1 − j) = z + j (δ − 1 − j)` with one
  `z = x (x + δ − 1)`; the product of `m` such factors is a polynomial of degree `m` in `z` with short integer coefficients.
  With the powers `z, …, z^m` kept, a group costs one multiplication of two long numbers and `m` of a long by a short one,
  in place of `2m` long ones.  `m = 4`, `8`, `16` (`risingGroupSize`, from 600 and 3000 bits).  All the terms are positive, so the
  relative widths do not grow.  One more bit of precision keeps the old bound of the width, `i (λ₀ + 12u)`.
* What is left at high precision is the table of tangent numbers (67 of about 113 ms at `w = 4096`).

**Timings** (`az_float_families`, the two programs in turn, twice; ms, before → after; other work on the machine):

| bits | 200 | 1000 | 4000 |
|---|---|---|---|
| `lnGamma 1/3` | 0.97 → 0.87 | 8.5 → 5.7 | 242 → 175 |
| `beta (1/3) (5/2)` | 2.5 → 2.2 | 21.3 → 13.7 | 454 → 254 |
| `digamma 1/3` | 0.81 → 0.80 | 8.1 → 7.4 | 227 → 195 |
| `barnesG 1/2` | 1.69 → 1.64 | 9.4 → 8.2 | 110 → 79 |
| `barnesG 1/3` (full precision) | 2.2 → 2.1 | 13.9 → 12.7 | 256 → 216 |
| `glaisherKinkelin` | 0.63 → 0.61 | 4.1 → 3.7 | 54 → 40 |

At 53 bits there is no clear difference.  `ψ` and `ψ⁽ⁿ⁾` have a sum of reciprocals in place of the rising product, and gain
from the series only.  Checked against mpmath: 505 results (`ln Γ`, `Γ`, `ψ`, `ψ‴`, `B` at ten arguments, `A`; 1–3000 bits).

**The shift (2027-01-02, user request).**  The threshold `2^L ∈ (w/4, w/2]` (`lnGammaShiftExp`) was measured when the product was
slow.  Now, and for large `w` in any case, a larger one pays: the series and the tangent numbers grow faster with `w` than the
shift does.  `gammaShiftExp k w` takes `2^L ∈ (m, 2m]`, `m = min (w/4 + w²/k) (w/2)`, so that `2^L ≤ w`.  `k` from measurements of
both choices at 25 levels from 88 to 8190: `8192` for `ln Γ` (and `Γ`), `32768` for `ψ` (its shift takes
divisions), `B` and the Pochhammer functions (several values share a table).  The polygamma functions (`n = 2` measured) gain
nothing and keep `lnGammaShiftExp`; so do the complex functions, whose convergence proof has `3^δ 2^(−w) → 0` and needs `δ ≤ w/2`.
At `w = 8190`: `ln Γ` 1532 → 685 ms, `ψ` 1708 → 997, `B` 1926 → 1051.  For `ln Γ` a shift `2^L` up to `2w` would gain 10–20 % more
from `w ≈ 4000` on; not done, as the proofs use `δ ≤ w`.

| bits | 440 | 1000 | 2000 | 4000 |
|---|---|---|---|---|
| `lnGamma 1/3` | 1.94 → 1.78 | 5.7 → 5.6 | 33.5 → 20.8 | 172 → 102 |
| `gamma 1/3` | 2.16 → 2.12 | 6.3 → 6.3 | 34.6 → 22.4 | 174 → 106 |
| `beta (1/3) (5/2)` | 4.4 → 4.4 | 13.2 → 13.3 | 53.7 → 43.6 | 247 → 183 |
| `digamma 1/3` | 1.92 → 1.88 | 7.4 → 7.2 | 36.1 → 28.7 | 189 → 148 |
