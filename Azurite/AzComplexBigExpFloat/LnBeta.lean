/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnBetaBracket
public import Azurite.AzComplexBigExpFloat.Beta
public import Azurite.AzBigExpFloat.LnBeta

@[expose] public section

/-!
# The logarithm of the complex Beta function on `AzComplexBigExpFloat`

`lnBetaPrecRound a b pRe pIm mRe mIm` is `ln B(a, b) = ln Γ(a) + ln Γ(b) − ln Γ(a + b)` with the **principal branch of `ln Γ`**
(`lnGammaPrecRound`; not the principal logarithm of `B(a, b)`), the real part rounded to `(pRe, mRe)` and the imaginary part to
`(pIm, mIm)`, each once.  `lnAbsBetaPrecRound a b p mode` is its real part `ln |B(a, b)|`, a real float.

**Method.**  Ziv's loop (`boxLoop`) on the parts of the enclosure `clbetaBox` of `LnBetaBracket.lean`, the sum of the enclosures of the
three logarithms; the sum `a + b` is formed exactly.  The parts that are known exactly are not left to the loop:

* two real arguments: the real part is the real function `AzBigExpFloat.lnAbsBetaPrecRound`, and the imaginary part is a multiple of
  `π` (`axisK`: `⌊x⌋` for each negative one of `a`, `b`, less that of `a + b`), correctly rounded by `piIntPrecRound`;
* `b = conj a`: the imaginary part is `−π ⌊2 Re a⌋` for `Re a < 0`, else `0`;
* an argument that is a positive integer `n ≤ 64` with `|B(n, z)| = 1` (as `B(1, i) = −i`): the real part is `0` (`lnBetaUnit`).

**Fuel.**  As for `B` the loops have fuel (`lnBetaPrecRoundFuel`, `lnAbsBetaPrecRoundFuel`), and a part whose fuel runs out is `NaN`;
enough fuel gives the correctly rounded value unless a part of the exact value is a rounding boundary (`Equiv/LnBeta.lean`).

**Special values.**

* A part that is `NaN` or infinite gives `NaN + NaN i`, and `a` or `b` at a pole `0, −1, −2, …` of `Γ` too.
* `a + b` at a pole of `Γ`, neither `a` nor `b` at one: `B(a, b) = 0`, so the real part is `−∞` and the imaginary part `NaN`.
* On the real axis the imaginary part is the limit from above of each `ln Γ`, as for `lnGammaPrecRound`.
-/

namespace Azurite.AzBigExpFloat

/-- Is `(n − 1)!² = |∏_{j<n} (u + j + iv)|²`, that is `|B(n, u + iv)| = 1`? -/
def unitQ (n : ℕ) (u v : AzRat) : Bool :=
  decide ((((n - 1).factorial : ℕ) : AzRat) * (((n - 1).factorial : ℕ) : AzRat)
    = (risingQ u v n).1 * (risingQ u v n).1 + (risingQ u v n).2 * (risingQ u v n).2)

/-- Is one of `x + iy`, `u + iv` a positive integer `n ≤ 64` with `|B(n, ·)| = 1` at the other one? -/
def lnBetaUnitQ (x y u v : AzRat) : Bool :=
  (decide (y.num = 0) && isPosIntQ x && unitQ x.num.toNat u v) || (decide (v.num = 0) && isPosIntQ u && unitQ u.num.toNat x y)

/-- `lnBetaUnitQ` for floats with small exponents. -/
def lnBetaUnit (ar ai br bi : AzBigExpFloat) : Bool :=
  smallExp ar && smallExp ai && smallExp br && smallExp bi &&
    match ar.toAzRat?, ai.toAzRat?, br.toAzRat?, bi.toAzRat? with
    | some x, some y, some u, some v => lnBetaUnitQ x y u v
    | _, _, _, _ => false

/-- The multiple of `π` that is the imaginary part of `ln Γ` at a real float that is no pole: `0` for `x > 0`, else `⌊x⌋`. -/
def axisK (x : AzBigExpFloat) : AzInt := if lt zero x then 0 else truncToAzInt x - 1

/-- `clbetaBox` without forming `a + b`. -/
def clbetaSum (ar ai br bi : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  clbetaSub (w + 64) (clgamAny ar ai w) (clgamAny br bi w) (clgamSum [ar, br] [ai, bi] (axisKSum ar br) w)

theorem clbetaSum_spec {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (h1 : b = 0 → 0 < a ∨ (a < 0 ∧ ∀ k : ℤ, a ≠ k)) (h2 : d = 0 → 0 < c ∨ (c < 0 ∧ ∀ k : ℤ, c ≠ k))
    (h3 : b + d = 0 → 0 < a + c ∨ (a + c < 0 ∧ ∀ k : ℤ, a + c ≠ k)) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : clbetaSum ar ai br bi w = some q) : IsC q (lnBetaC ⟨a, b⟩ ⟨c, d⟩) := by
  have e : (⟨a, b⟩ + ⟨c, d⟩ : ℂ) = ⟨a + c, b + d⟩ := rfl
  unfold lnBetaC
  rw [e]
  exact clbetaSub_spec (by omega) (fun _ hp => clgamAny_spec har hai h1 hw hp) (fun _ hp => clgamAny_spec hbr hbi h2 hw hp)
    (fun _ hp => clgamSum_isC (listV_pair har hbr) (listV_pair hai hbi) (fun h0 => ⟨h3 h0, axisKSum_spec har hbr (h3 h0)⟩) hw hp) h

/-- **A part of `ln B` for exponents far apart**, from `clbetaSum`. -/
def lnBetaGap? (im : Bool) (x y u v : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if isGap x y u v then boxAttempt im (clbetaSum x y u v) p mode else none

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `ln B(a, b)`** with the fuel of its loop. -/
def lnBetaPart (im : Bool) (fuel : ℕ) (a b : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if !(a.isFinite && b.isFinite) then (.nan, .eq)
  else if (a.im.isZero && isPoleF a.re) || (b.im.isZero && isPoleF b.re) then (.nan, .eq)
  else if isZeroSum [a.im, b.im] && isPoleSum a.re b.re then (if im then (.nan, .eq) else (.infinity false, .eq))
  else if a.im.isZero && b.im.isZero then
    if im then piIntPrecRound (axisK a.re + axisK b.re - axisKSum a.re b.re) p mode
    else (AzBigExpFloat.lnAbsBetaPrecRoundFuel fuel a.re b.re p mode).1
  else if im && isZeroSum [a.im, b.im] && !lt a.re b.re && !lt b.re a.re then
    piIntPrecRound (-axisKSum a.re b.re) p mode
  else if !im && lnBetaUnit a.re a.im b.re b.im then (.zero, .eq)
  else tryOr (lnBetaGap? im a.re a.im b.re b.im p mode) fun _ => boxLoop im (clbetaBox a.re a.im b.re b.im) fuel p mode

/-- `ln B(a, b)` with the fuel of the loops of the two parts explicit. -/
def lnBetaPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (lnBetaPart false fuel.1 a b pRe mRe) (lnBetaPart true fuel.2 a b pIm mIm)

/-- **`ln B(a, b)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision, or in a
part whose fuel runs out). -/
def lnBetaPrecRound (a b : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnBetaPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) a b pRe pIm mRe mIm

/-- `ln |B(a, b)|` with the fuel of its loop explicit. -/
def lnAbsBetaPrecRoundFuel (fuel : ℕ) (a b : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if p = 0 then (.nan, .eq) else lnBetaPart false fuel a b p mode

/-- **`ln |B(a, b)|`**, the real part of `ln B(a, b)`, rounded to precision `p` with `mode` (`NaN` for a zero precision, or if the fuel
runs out). -/
def lnAbsBetaPrecRound (a b : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  lnAbsBetaPrecRoundFuel (zivDefaultFuel p) a b p mode

end Azurite.AzComplexBigExpFloat
