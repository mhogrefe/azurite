# Short products for `AzBigExpFloat` multiplication — plan (deferred)

Status: **scoped 2026-12-01, not started.**  Follows `AzNat.mulShrRound` (DONE, TIMED).

## Goal

`AzBigExpFloat.mulPrecRound x y p mode` multiplies the significands exactly (`coreSignificand p₁ m₁ *
coreSignificand p₂ m₂`) and rounds the product to `p` bits (`roundScaled`).  When `p` is about
the operands' precision, the low half of the product only decides the rounding.  Compute the high
part with a short product instead, falling back to the full product when the short product cannot
decide.  The result must be the same pair `(AzBigExpFloat, Ordering)`, so every existing theorem about
`mulPrecRound` still holds without change.

Source: MCA §3.3 (Algorithm 3.3 FPmultiply, Algorithm 3.4 ShortProduct, Theorem 3.5, and the
remark on truncated operands), in `~/azurite-sources/modern-computer-arithmetic-float.txt`.  MCA
expects 10–20 % in the Karatsuba and Toom–Cook ranges and nothing in the FFT range, and warns that
the carries make the floating-point use "tricky".  `mulShrRound` measured 1.14–1.43×.

## What exists

* `AzNat.mulHigh n₀ A B n` (`Mul/ShortProduct.lean`): for `A, B < β^n`,
  `C' ≤ ⌊AB/β^n⌋ ≤ C' + 3(n−1)` (`mulHigh_spec`, MCA Theorem 3.5).  It drops exactly `n` limbs.
* `AzNat.mulShrRound` (`MulShrRound.lean`): `= (a * b).shiftRightRound mode k` (`mulShrRound_eq`).
  The short product is used only when `k ≥ 64n + 64` (`n` the larger limb count).  Building blocks
  to reuse: `roundingSafe` / `roundingSafe_spec` and `shiftRightRound_of_cell`.
* `AzInt.shiftRightRound` is `AzNat.shiftRightRound` on the magnitude, with the mode negated for
  negative numbers.  So the signed case reduces to the `AzNat` one.

## The two obstacles

1. **Dropping fewer than `n` limbs.**  A float product of two `n`-limb significands rounded to
   about `64n` bits keeps the top `n` limbs plus a few.  The shift is `k ≈ 64n`, below the current
   threshold `64n + 64`.
   *Fix:* pad both operands with `c` zero limbs.  Then `mulHigh (A <<< 64c) (B <<< 64c) (n + c)`
   approximates `⌊AB / β^(n−c)⌋` within `3(n + c − 1)`, so it drops `n − c` limbs at the cost of a
   short product on `n + c` limbs.  Take `c = max 0 ⌈(64n + 64 − k)/64⌉`, use this path only when
   `c ≤ 2` (cost about `(1 + 2/n)²`), and use the full product otherwise.
2. **The shift depends on the exact product size.**  `roundScaled` shifts by `S.size − p`.
   `S.size` is `L` or `L − 1`, with `L = size m₁ + size m₂`, so rounding with the wrong one rounds
   at the wrong bit.
   *Fix:* read `S.size` from the approximation `C'` (dropping `d` limbs):
   `C'·β^d ≤ S < (C' + E + 1)·β^d`.  When `C' + E + 1 ≤ 2^(size C')`, `S.size = size C' + 64d`.
   Otherwise (when `C'` is within `E` of a power of two) fall back.

## Design

* **`AzNat.mulShrRound`, generalized:** add the padding `c ≤ 2` (obstacle 1).  The statement is
  unchanged (`mulShrRound_eq`).  Only the branch condition and the proof's use of `mulHigh_spec`
  change: the padded bounds follow from the existing spec by algebra.
* **New `AzNat.mulRoundTop a b p mode : AzNat × Ordering × Nat`:** `a · b` rounded to its top `p`
  bits, the `Ordering`, and the bit length `L` of `a · b`.  Specification:
  `mulRoundTop a b p mode = let S := a * b; (S.shiftRightRound mode (S.size − p).1, …, S.size)`
  when `S.size > p`.  The short path computes `C'`, settles `S.size` (obstacle 2), checks
  `roundingSafe`, and rounds `C'`.  Otherwise it uses the full product.
* **`AzBigExpFloat.mulPrecRound`:** in the `finite × finite` case, replace
  `roundScaled (s == t) (c₁ * c₂) w p mode` with `roundScaledMul (s == t) c₁ c₂ w p mode`.  This
  keeps `roundScaled`'s structure (the `S.size ≤ p` exact case, the carry to `2^p` normalized by
  halving) but takes `S.size` and the rounded magnitude from `mulRoundTop`.
  Key lemma: `roundScaledMul s c₁ c₂ w p mode = roundScaled s (c₁ * c₂) w p mode`.  With it, the
  existing `mulPrecRound` proofs need one `rw`.

## Proof obligations

1. Padded short product: from `mulHigh_spec` on `A·β^c, B·β^c`, bounds for `⌊AB/β^(n−c)⌋`.
2. Size from the approximation: `C'β^d ≤ S < (C' + E + 1)β^d` and `C' + E + 1 ≤ 2^(size C')` give
   `S.size = size C' + 64d` (`Nat.size` bounds, `AzNat.size_toNat`).
3. `mulRoundTop` equivalence: obligation 2 plus `roundingSafe_spec` and `shiftRightRound_of_cell`
   at shift `S.size − p − 64d`.
4. `AzInt.shiftRightRound (mkNorm s S)` in terms of `S.shiftRightRound` with the mode negated
   (from the definition; check for an existing lemma).
5. `roundScaledMul = roundScaled`.  Then `mulPrecRound` and everything downstream are unchanged.

None of this needs new mathematics beyond MCA Theorem 3.5.  Every step reduces to existing
lemmas, and the fallback branches are `rfl`.

## Boundaries and cutoffs

* Short path only for `shortProductBase < n` (32 limbs, about 2048 bits) and below the FFT
  multiplication cutoff (24576 limbs).  MCA: no gain in the FFT range; measured 1.14× at 4096
  limbs.  Re-tune both with the benchmark.
* Kernel evaluation (`decide +kernel` in the DLMF numerics) runs at small precision, so it takes
  the full-product branch.  `mulHigh` is structurally recursive with fuel, so the branch is also
  kernel-safe.
* Squaring (`x * x`): Azurite has no short square.  Use `mulHigh` with equal operands, or keep
  the dedicated `square` below some size; measure.

## Phase 3 (optional): operands longer than the target

MCA advice: truncate the operands to `p + g` bits when they are longer.  Truncating to
`m = ⌈p/64⌉ + 2` limbs adds one unit to the short product's error bound (MCA remark after Theorem
3.5) and makes multiplying long values to a low precision much cheaper.  It affects few call
sites today (two in `LambertWBracket.lean`, multiplying to 64 bits), so do it only if the
benchmarks show a need.

## Benchmarks (when implemented; needs a quiet machine)

* `mulShrRound` with padding: `k = 64n − 64 … 64n + 64`, sizes 32–4096 limbs, against the full
  product.
* `AzBigExpFloat.mulPrecRound` at 1 000 to 200 000 bits, old binary against new, alternately.
* End to end: functions doing many float multiplications at high precision (AGM constants, ψ/Γ at
  10 000 bits).  Expect 0–10 %, because much of Azurite's high-precision work is exact `AzNat`
  binary splitting.

## Effort

* Obstacles 1 and 2 with `mulRoundTop` and its proofs: about the size of the `mulShrRound` work.
* AzBigExpFloat integration: small, given the `roundScaledMul = roundScaled` design.
* Phase 3: medium.  Deferred.
