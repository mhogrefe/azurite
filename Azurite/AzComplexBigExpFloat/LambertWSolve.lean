/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LambertWParts
public import Azurite.AzComplexBigExpFloat.Ln
public import Azurite.AzComplexBigExpFloat.Sqrt
public import Azurite.AzBigExpFloat.ExpConstants
public import Azurite.AzBigExpFloat.Cos

@[expose] public section

/-!
# Approximations of the Lambert `W` function

`lamPropose` proposes bounds of the imaginary part `v` of a value of `W` in the upper half-plane.  Nothing is proven about them here:
`lamCertified` tests them.

* The start (`lamStart`) is one of: `−1 ± p − p²/3 ± 11p³/72`, `p = √(2(ez + 1))`, near the branch point `−1/e`; a quotient of
  polynomials for the principal branch if `|z| < 3/2`; `l − ln (−l)` for `l = ln (−z)` and small `z` below the negative axis on the
  branch `1`, where `v` may be tiny; otherwise `l − ln l + (ln l)/l` for `l = ln z + 2πik`.  These keep the relative accuracy of a tiny `v`.
* Newton's iteration on the real equation `H(v) = 0` with `H′(v) = |1 + w|²/v`, first with a fixed precision, inside bounds that are
  updated by the signs of `H` and are halved if a step leaves them, then with increasing precisions.
* The precision accounts for the condition of the equation and for the loss of digits in `S` and `C`, by the exponents of the numbers
  that occur.
-/

namespace Azurite.AzBigExpFloat

/-! ### Rounded operations -/

/-- `x + y` to nearest. -/
def nAdd (P : ℕ) (x y : AzBigExpFloat) : AzBigExpFloat := (addPrecRound x y P .Nearest).1
/-- `x − y` to nearest. -/
def nSub (P : ℕ) (x y : AzBigExpFloat) : AzBigExpFloat := (subPrecRound x y P .Nearest).1
/-- `x y` to nearest. -/
def nMul (P : ℕ) (x y : AzBigExpFloat) : AzBigExpFloat := (mulPrecRound x y P .Nearest).1
/-- `x/y` to nearest. -/
def nDiv (P : ℕ) (x y : AzBigExpFloat) : AzBigExpFloat := (divPrecRound x y P .Nearest).1

/-- `z + w` to nearest. -/
def zAdd (P : ℕ) (z w : AzComplexBigExpFloat) : AzComplexBigExpFloat := (AzComplexBigExpFloat.addPrecRound z w P P .Nearest .Nearest).1
/-- `z − w` to nearest. -/
def zSub (P : ℕ) (z w : AzComplexBigExpFloat) : AzComplexBigExpFloat := (AzComplexBigExpFloat.subPrecRound z w P P .Nearest .Nearest).1
/-- `z w` to nearest. -/
def zMul (P : ℕ) (z w : AzComplexBigExpFloat) : AzComplexBigExpFloat := (AzComplexBigExpFloat.mulPrecRound z w P P .Nearest .Nearest).1
/-- `z/w` to nearest. -/
def zDiv (P : ℕ) (z w : AzComplexBigExpFloat) : AzComplexBigExpFloat := (AzComplexBigExpFloat.divPrecRound z w P P .Nearest .Nearest).1
/-- `ln z` to nearest. -/
def zLn (P : ℕ) (z : AzComplexBigExpFloat) : AzComplexBigExpFloat := (AzComplexBigExpFloat.lnPrecRound z P P .Nearest .Nearest).1
/-- `x z` to nearest. -/
def zScale (P : ℕ) (x : AzBigExpFloat) (z : AzComplexBigExpFloat) : AzComplexBigExpFloat := ⟨nMul P x z.re, nMul P x z.im⟩
/-- A natural number as a complex float. -/
def zNat (n : ℕ) : AzComplexBigExpFloat := ⟨lamNat n, .zero⟩

/-- The bits of a number above its binary point (`0` for a number below `1`). -/
def upBits (x : AzBigExpFloat) : ℕ := if (expOf x).sign then (expOf x).abs.toNat else 0

/-- The bits between the binary point and the first bit of a number (`0` for a number above `1`, and for `0`). -/
def downBits (x : AzBigExpFloat) : ℕ := if x.isNormal then tinyExtra (expOf x) else 0

/-! ### The start -/

/-- `ez + 1` for `z = (a + bi)/d`, without cancellation. -/
def lamBranchDist (a b d : AzBigExpFloat) (P : ℕ) : AzComplexBigExpFloat :=
  let e := (ePrecRound (P + a.precision?.getD 1 + d.precision?.getD 1) .Nearest).1
  ⟨nDiv P (nAdd P (exactMul e a) d) d, nDiv P (nMul P e b) d⟩

/-- A number close to `W_k(z)`, for `z` with an argument `β = arg z + 2πk > 0`; `ez` is `ez + 1`. -/
def lamStart (z ez : AzComplexBigExpFloat) (k : AzInt) (P : ℕ) : AzComplexBigExpFloat :=
  let half := powerOf2 (AzInt.ofInt (-1))
  let zUp := nAdd P z.re.abs z.im.abs
  if (k = 0 || (k = 1 && z.im.isNegative)) && lt ez.re.abs half && lt ez.im.abs half then
    let p := (AzComplexBigExpFloat.sqrtPrecRound (zScale P (lamNat 2) ez) P P .Nearest .Nearest).1
    let p := if k = 0 then p else ⟨-p.re, -p.im⟩
    let p2 := zMul P p p
    let p3 := zMul P p2 p
    zAdd P (zSub P p (zNat 1)) (zSub P (zScale P (nDiv P (lamNat 11) (lamNat 72)) p3) (zScale P (nDiv P one (lamNat 3)) p2))
  else if k = 0 && lt zUp (lamNat 2) then
    -- `z (1 + 4z/3)/(1 + 7z/3 + 5z²/6)`
    let n := zMul P z (zAdd P (zNat 1) (zScale P (nDiv P (lamNat 4) (lamNat 3)) z))
    let m := zAdd P (zNat 1) (zMul P z (zAdd P ⟨nDiv P (lamNat 7) (lamNat 3), .zero⟩ (zScale P (nDiv P (lamNat 5) (lamNat 6)) z)))
    zDiv P n m
  else if k = 1 && z.im.isNegative && z.re.isNegative && lt zUp one then
    let l := zLn P ⟨-z.re, -z.im⟩
    zSub P l (zLn P ⟨-l.re, -l.im⟩)
  else
    let t := zLn P z
    let l : AzComplexBigExpFloat := ⟨t.re, nAdd P t.im (nMul P (ofAzInt (k + k)) (piPrecRound (P + k.abs.size) .Nearest).1)⟩
    let q := zLn P l
    zAdd P (zSub P l q) (zDiv P q l)

/-! ### Newton's iteration -/

/-- What an evaluation of `H` gives: the real part `u`, `H`, and the products in `S` and `C` with their sums. -/
structure LamEval where
  u : AzBigExpFloat
  h : AzBigExpFloat
  /-- Bits lost in `S` and `C`. -/
  lossS : ℕ
  lossC : ℕ

/-- `H(v)`; `none` if `S ≤ 0`. -/
def lamEval (a b d v : AzBigExpFloat) (P : ℕ) : Option LamEval :=
  let c := (cosPrecRound v P .Nearest).1
  let s := (sinPrecRound v P .Nearest).1
  let bc := nMul P b c
  let as := nMul P a s
  let ac := nMul P a c
  let bs := nMul P b s
  let S := nSub P bc as
  let C := nAdd P ac bs
  if lt zero S then
    let u := nDiv P (nMul P v C) S
    let h := nAdd P u (lnPrecRound (nDiv P (nMul P v d) S) P .Nearest).1
    let loss := fun x y t : AzBigExpFloat => if t.isZero then P else downBits (nDiv 2 t (maxOf x.abs y.abs))
    some ⟨u, h, loss bc as S, loss ac bs C⟩
  else none

/-- `|1 + w|²`. -/
def lamNormSq (u v : AzBigExpFloat) (P : ℕ) : AzBigExpFloat :=
  let t := nAdd P one u
  nAdd P (nMul P t t) (nMul P v v)

/-- The midpoint. -/
def lamMid (P : ℕ) (lo hi : AzBigExpFloat) : AzBigExpFloat := nAdd P lo hi <<< AzInt.ofInt (-1)

/-- The first iteration, with the precision `P`, until a step is relatively smaller than `2^(−20)`: `v` with the number of bits that the
last step left unchanged. -/
def lamNewton (a b d β : AzBigExpFloat) (P : ℕ) : ℕ → AzBigExpFloat → AzBigExpFloat → AzBigExpFloat → Option AzBigExpFloat
  | 0, _, _, _ => none
  | fuel + 1, v, lo, hi =>
    if !lt zero v then lamNewton a b d β P fuel (lamMid P lo hi) lo hi
    else
      let δ := nSub P β v
      if lt (lamNat 5) δ then lamNewton a b d β P fuel (lamMid P v hi) v hi
      else if lt δ (-one) then lamNewton a b d β P fuel (lamMid P lo v) lo v
      else match lamEval a b d v P with
      | none => if lt one δ then lamNewton a b d β P fuel (lamMid P v hi) v hi else lamNewton a b d β P fuel (lamMid P lo v) lo v
      | some r =>
        let step := nDiv P (nMul P r.h v) (lamNormSq r.u v P)
        let v' := nSub P v step
        if step.isZero || lt step.abs (v <<< AzInt.ofInt (-20)) then some v'
        else
          let lo := if r.h.isNegative then v else lo
          let hi := if r.h.isNegative then hi else v
          if lt lo v' && lt v' hi then lamNewton a b d β P fuel v' lo hi else lamNewton a b d β P fuel (lamMid P lo hi) lo hi

/-- Newton steps with increasing precisions, until the last step shows `T` correct bits; `extra` bits are added to the precisions. -/
def lamRefine (a b d : AzBigExpFloat) (T extra : ℕ) : ℕ → ℕ → AzBigExpFloat → Option AzBigExpFloat
  | 0, _, _ => none
  | fuel + 1, bits, v =>
    let P := min T (2 * bits) + extra
    match lamEval a b d v P with
    | none => none
    | some r =>
      let L := min P (bits + 64)
      let step := nDiv L (nMul L r.h v) (lamNormSq r.u v P)
      let v' := nSub P v step
      -- the error after the step is about the square of the relative step, and at least that of the precision
      let square := if step.isZero then T else 2 * downBits (nDiv 2 step v) - 8 - upBits r.u
      let bits' := min square (min T (2 * bits))
      if T ≤ bits' then some v' else lamRefine a b d T extra fuel (max bits' 8) v'

/-- Bounds of `v` with about `w` correct bits, and the precision for the tests; `β` is an approximation of `arg z + 2πk > 0`. -/
def lamPropose (a b d β : AzBigExpFloat) (k : AzInt) (w : ℕ) : Option (Encl × ℕ) :=
  let sizes := k.abs.size + (expOf a).abs.size + (expOf b).abs.size + (expOf d).abs.size
  let ez := lamBranchDist a b d 64
  let near := min (downBits ez.re) (if b.isZero then downBits ez.re else downBits ez.im)
  let P := 64 + sizes + 2 * near
  let z : AzComplexBigExpFloat := ⟨nDiv P a d, nDiv P b d⟩
  let v₀ := (lamStart z (lamBranchDist a b d P) k P).im
  match lamNewton a b d β P 200 v₀ zero (nMul P β one) with
  | none => none
  | some v =>
    match lamEval a b d v P with
    | none => none
    | some r =>
      let n := lamNormSq r.u v P
      -- the condition of `v`, and that of `u` as a function of `v`
      let cond := downBits n + 2 * upBits r.u
      let condU := upBits r.u + upBits (nDiv P (nMul P v v) r.u.abs) + 2
      let extra := r.lossS + r.lossC + cond + sizes + 16
      let T := w + condU + 8
      match lamRefine a b d T extra 100 20 v with
      | none => none
      | some v =>
        let W := T + extra
        let e := v <<< AzInt.ofInt (-(T - 4 : ℕ))
        some (((subPrecRound v e W .Floor).1, (addPrecRound v e W .Ceiling).1), W)

end Azurite.AzBigExpFloat
