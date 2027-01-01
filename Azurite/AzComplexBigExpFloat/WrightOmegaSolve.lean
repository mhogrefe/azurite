/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LambertWSolve
public import Azurite.AzComplexBigExpFloat.WrightOmegaParts
public import Azurite.AzBigExpFloat.Exp

@[expose] public section

/-!
# Approximations of the Wright `ω` function

`omPropose` proposes bounds of one of the three unknowns of `WrightOmegaParts.lean`, the smallest one: `Im w`, `arg w` or `π − arg w`, for
`w = ω(A + βi)`, `β > 0`.  Nothing is proven about them here: `omCertified` tests them.

* The start (`omStart`), for `z = A + βi`: for `β < π` and `A < 3/2`, where `ω(z) = W₀(e^z)`, that of the Lambert `W` function
  (`lamStart`); for `π < β < 5` and `A < 0`, next to the line where `ω` jumps, that of the branch `W₁` close to the branch point, and otherwise
  `l − ln (−l)` with `l = z − πi`; for all other `z` the number `z − ln z + (ln z)/z`.
* Next to the line `β = π` with `A > −0.6`, where `ω` is not almost real, the start is always `z − ln z + (ln z)/z`.
* Newton's iteration for the unknown, with `H′ = |1 + w|²/Im w`, first with a fixed precision inside bounds, then with increasing precisions.
* The precision accounts for the condition of the equation, by the exponents of the numbers that occur, and for a `β` next to `π`.
-/

namespace Azurite.AzBigExpFloat

/-- The exponent of a number, very small for `0`. -/
def expInt (x : AzBigExpFloat) : AzInt := if x.isNormal then expOf x else -(AzInt.ofInt 1 <<< 200)

/-- The nonnegative part of an exponent, as a number of bits. -/
def bitsOf (e : AzInt) : ℕ := if e.sign then e.abs.toNat else 0

/-! ### The start -/

/-- A number close to `ω(A + βi)`. -/
def omStart (A β : AzBigExpFloat) (ez : AzComplexBigExpFloat) (P : ℕ) : AzComplexBigExpFloat :=
  let π := (piPrecRound (P + β.precision?.getD 1) .Nearest).1
  let z : Unit → AzComplexBigExpFloat := fun _ =>
    let r := (expPrecRound A P .Nearest).1
    ⟨nMul P r (cosPrecRound β P .Nearest).1, nMul P r (sinPrecRound β P .Nearest).1⟩
  let half := powerOf2 (AzInt.ofInt (-1))
  -- next to the line `β = π`, to the right of the branch point, the first two starts can be almost real, unlike `ω`
  let nearLine := le ez.re (-half) && lt ez.im.abs half
  if lt β π && lt A (powerOf2 0 + half) && !nearLine then lamStart (z ()) ez 0 P
  else if lt π β && lt β (lamNat 5) && A.isNegative && !nearLine then
    if lt ez.re.abs half && lt ez.im.abs half then lamStart (z ()) ez 1 P
    else
      let l : AzComplexBigExpFloat := ⟨A, nSub P β π⟩
      zSub P l (zLn P ⟨-l.re, -l.im⟩)
  else
    let l : AzComplexBigExpFloat := ⟨A, β⟩
    let q := zLn P l
    zAdd P (zSub P l q) (zDiv P q l)

/-- `e · e^(A + βi) + 1`, which is small next to the branch point `−1 + πi`; `1` for `|A| ≥ 4` or `β ≥ 5`. -/
def omBranchDist (A β : AzBigExpFloat) (P : ℕ) : AzComplexBigExpFloat :=
  if lt A.abs (lamNat 4) && lt β (lamNat 5) then
    let r := (expPrecRound (nAdd (P + 8) A one) P .Nearest).1
    ⟨nAdd P (nMul P r (cosPrecRound β P .Nearest).1) one, nMul P r (sinPrecRound β P .Nearest).1⟩
  else zNat 1

/-! ### Newton's iteration -/

/-- What an evaluation of `H` gives. -/
structure OmEval where
  v : AzBigExpFloat
  u : AzBigExpFloat
  h : AzBigExpFloat
  /-- The largest exponent of the terms of `H`. -/
  top : AzInt
  /-- Bits lost in the sine and in `v`. -/
  loss : ℕ

/-- `H` for the value `t` of the unknown; otherwise whether `t` is too small. -/
def omEval (a b d β : AzBigExpFloat) (k : OmKind) (t : AzBigExpFloat) (P : ℕ) : Except Bool OmEval :=
  let A := nDiv P a d
  -- `β − t` without rounding `β`
  let sub := fun x => nDiv P (nSub P b (exactMul x d)) d
  let (v, δ, c, s) := match k with
    | .im => let δ := sub t; (t, δ, (cosPrecRound δ P .Nearest).1, (sinPrecRound δ P .Nearest).1)
    | .arg => (sub t, t, (cosPrecRound t P .Nearest).1, (sinPrecRound t P .Nearest).1)
    | .coarg => (sub (nSub P (piPrecRound P .Nearest).1 t), t, -(cosPrecRound t P .Nearest).1, (sinPrecRound t P .Nearest).1)
  if !lt zero v then .error (match k with | .arg => false | _ => true)
  else if !lt zero s || lt (lamNat 4) δ then
    .error (match k with | .im => lt one δ | _ => false)
  else
    let u := nDiv P (nMul P v c) s
    let L := (lnPrecRound (nDiv P v s) P .Nearest).1
    let h := nSub P (nAdd P u L) A
    let top := max (max (expInt u) (expInt L)) (max (expInt A) 1)
    let loss := match k with
      | .im => if lt one δ then downBits s else 0
      | .arg => bitsOf (expInt β - expInt v)
      | .coarg => bitsOf (max (expInt β) (AzInt.ofInt 3) - expInt v)
    -- for a huge `v` the cosine is close to `0`, and `u = A − ln |w|` is more accurate
    .ok ⟨v, if max (expInt L) (expInt A) < expInt v then nSub P A L else u, h, top, loss⟩

/-- The change of the unknown in a step of Newton's iteration, to be subtracted. -/
def omStep (k : OmKind) (r : OmEval) (P L : ℕ) : AzBigExpFloat :=
  let s := nDiv L (nMul L r.h r.v) (lamNormSq r.u r.v P)
  match k with | .arg => -s | _ => s

/-- The first iteration, with the precision `P`, until a step is relatively smaller than `2^(−20)`. -/
def omNewton (a b d β : AzBigExpFloat) (k : OmKind) (P : ℕ) : ℕ → AzBigExpFloat → AzBigExpFloat → AzBigExpFloat → Option AzBigExpFloat
  | 0, _, _, _ => none
  | fuel + 1, t, lo, hi =>
    if !lt zero t then omNewton a b d β k P fuel (lamMid P lo hi) lo hi
    else match omEval a b d β k t P with
    | .error small => if small then omNewton a b d β k P fuel (lamMid P t hi) t hi else omNewton a b d β k P fuel (lamMid P lo t) lo t
    | .ok r =>
      let step := omStep k r P P
      let t' := nSub P t step
      if step.isZero || lt step.abs (t <<< AzInt.ofInt (-20)) then some t'
      else
        let small := step.isNegative
        let lo := if small then t else lo
        let hi := if small then hi else t
        if lt lo t' && lt t' hi then omNewton a b d β k P fuel t' lo hi else omNewton a b d β k P fuel (lamMid P lo hi) lo hi

/-- Newton steps with increasing precisions, until the last step shows `T` correct bits. -/
def omRefine (a b d β : AzBigExpFloat) (k : OmKind) (T extra slack : ℕ) : ℕ → ℕ → AzBigExpFloat → Option AzBigExpFloat
  | 0, _, _ => none
  | fuel + 1, bits, t =>
    let P := min T (2 * bits) + extra
    match omEval a b d β k t P with
    | .error _ => none
    | .ok r =>
      let step := omStep k r P (min P (bits + 64))
      let t' := nSub P t step
      let square := if step.isZero then T else 2 * downBits (nDiv 2 step t) - 8 - slack
      let bits' := min square (min T (2 * bits))
      if T ≤ bits' then some t' else omRefine a b d β k T extra slack fuel (max bits' 8) t'

/-- Bounds of an unknown with enough correct bits for parts with about `w` bits, and the precision for the tests. -/
def omPropose (a b d : AzBigExpFloat) (w : ℕ) : Option (OmKind × Encl × ℕ) :=
  let sizes := (expOf a).abs.size + (expOf b).abs.size + (expOf d).abs.size
  let Q := 64 + a.precision?.getD 1 + b.precision?.getD 1 + d.precision?.getD 1
  let ez := omBranchDist (nDiv Q a d) (nDiv Q b d) Q
  let near := min (downBits ez.re) (downBits ez.im)
  -- the bits lost in `β − π`, and so in the sine, for `β` next to `π`
  let nearPi := downBits (nSub Q (nDiv Q b d) (piPrecRound Q .Nearest).1)
  let P := 64 + sizes + 2 * near + nearPi
  let β := nDiv P b d
  let w₀ := omStart (nDiv (P + Q) a d) (nDiv (P + Q) b d) ez P
  let α := (atan2PrecRound w₀.im w₀.re P .Nearest).1
  let γ := (atan2PrecRound w₀.im (-w₀.re) P .Nearest).1
  let (k, t) : OmKind × AzBigExpFloat :=
    if le w₀.im α && le w₀.im γ then (.im, w₀.im) else if le α γ then (.arg, α) else (.coarg, γ)
  let hi := match k with | .im => β | .arg => minOf β (lamNat 4) | .coarg => lamNat 4
  match omNewton a b d β k P 200 t zero hi with
  | none => none
  | some t =>
    match omEval a b d β k t P with
    | .error _ => none
    | .ok r =>
      let en := expInt (lamNormSq r.u r.v P)
      let (ev, eu, et) := (expInt r.v, expInt r.u, expInt t)
      let cond := bitsOf (r.top + ev - en - et)
      -- the bits lost from the unknown to the parts
      let condIm := match k with | .im => 0 | _ => bitsOf (et - ev)
      let ew := max (max (ev + ev) (eu + eu)) eu
      let condRe := min (bitsOf (ew - ev + et - eu)) (bitsOf (max eu 0 + max (et - ev) 0 - eu))
      let extra := cond + r.loss + sizes + 24
      let T := w + max condIm condRe + 8
      let slack := bitsOf (-en)
      match omRefine a b d β k T extra slack 100 20 t with
      | none => none
      | some t =>
        let W := T + extra
        let e := t <<< AzInt.ofInt (-(T - 4 : ℕ))
        some (k, ((subPrecRound t e W .Floor).1, (addPrecRound t e W .Ceiling).1), W)

end Azurite.AzBigExpFloat
