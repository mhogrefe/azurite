/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzNat.Pow

@[expose] public section

/-!
# Integer powers of a finite `AzComplexBigExpFloat` by binomial sums

`powIntSumPrecRound z n` is `z ^ n` with each part rounded once, for a finite `z` and an integer `n`.

* For `n > 0`, `(a + bi)^n = ∑ C(n, k) a^(n−k) (bi)^k`.  The terms are exact floats, and each part is one
  correctly rounded sum: the sum is never formed, so the gaps between the exponents of the terms cost
  nothing.  For example, the real part of `(3 + bi)^3` is `27 − 9b²`, however small `b` is.
* For `n < 0`, `z^n = conj(z)^|n| / |z|^(2|n|)`, where the divisor is the sum of the
  `C(|n|, k) a^(2(|n|−k)) b^(2k)`: one correctly rounded quotient of two sums.  `0^n` is `NaN` in both parts.

There is no Ziv loop.  The cost grows with `n`, as that of the exact power does.
-/

namespace Azurite

/-- `x ^ k`, exactly: the odd part of the significand is raised to the power as an integer.  (The precision of a product of floats is the sum
of the precisions, so that of `1 ^ k` would grow with `k`.) -/
def AzBigExpFloat.exactPowBin (x : AzBigExpFloat) (k : Nat) : AzBigExpFloat :=
  if k = 0 then .one
  else match x with
    | .finite s e _ m _ =>
      let c := m.trailingZeros.getD 0
      let r := AzBigExpFloat.ofAzNat ((m.shiftRight c).pow k)
        <<< ((e - (AzNat.ofNat m.size).toAzInt + (AzNat.ofNat c).toAzInt) * (AzNat.ofNat k).toAzInt)
      if s || k % 2 = 0 then r else -r
    | x => x

namespace AzComplexBigExpFloat

/-- The terms `σ(k) C(n, k) a^(n−k) b^k` for `f` consecutive `k`, exactly, given `c = C(n, k)` and `B = b^k` for
the first one; `σ(k)` is `0`, `1` or `−1`. -/
def binomialTermsFrom (σ : Nat → Int) (a b : AzBigExpFloat) (n : Nat) :
    Nat → Nat → AzNat → AzBigExpFloat → List AzBigExpFloat
  | 0, _, _, _ => []
  | f + 1, k, c, B =>
    (if σ k = 0 then .zero
      else
        let t := AzBigExpFloat.exactMul (AzBigExpFloat.ofAzNat c)
          (AzBigExpFloat.exactMul (a.exactPowBin (n - k)) B)
        if σ k < 0 then -t else t)
      :: binomialTermsFrom σ a b n f (k + 1) (c * AzNat.ofNat (n - k) / AzNat.ofNat (k + 1))
        (AzBigExpFloat.exactMul B b)

/-- The real part (or the imaginary part, for `im`) of `i ^ k`. -/
def iPowSign (im : Bool) (k : Nat) : Int :=
  if k % 2 = im.toNat then (if k % 4 = im.toNat then 1 else -1) else 0

/-- The terms of the real part (or the imaginary part, for `im`) of `(a + bi)^n`. -/
def powTerms (im : Bool) (a b : AzBigExpFloat) (n : Nat) : List AzBigExpFloat :=
  binomialTermsFrom (iPowSign im) a b n (n + 1) 0 1 .one

/-- The terms of `(a² + b²)^n`. -/
def normPowTerms (a b : AzBigExpFloat) (n : Nat) : List AzBigExpFloat :=
  binomialTermsFrom (fun _ => 1) (AzBigExpFloat.exactMul a a) (AzBigExpFloat.exactMul b b) n (n + 1) 0 1 .one

/-- `z ^ n` for a finite `z` and an integer `n`, each part rounded once. -/
def powIntSumPrecRound (z : AzComplexBigExpFloat) (n : AzInt) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  let m := n.abs.toNat
  if n.sign then
    pair (AzBigExpFloat.sumPrecRound (powTerms false z.re z.im m) pRe mRe)
      (AzBigExpFloat.sumPrecRound (powTerms true z.re z.im m) pIm mIm)
  else if z.isZero then (nan, .eq, .eq)
  else
    let d := normPowTerms z.re z.im m
    pair (AzBigExpFloat.sumQuotPrecRound (powTerms false z.re (-z.im) m) d pRe mRe)
      (AzBigExpFloat.sumQuotPrecRound (powTerms true z.re (-z.im) m) d pIm mIm)

end AzComplexBigExpFloat

end Azurite
