/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowComplex
public import Azurite.AzComplexBigExpFloat.Ln
public import Azurite.AzComplexBigExpFloat.Polar

@[expose] public section

/-!
# `z ^ w`

`powPrecRound z w` is the principal value `e^(w ln z)`, each part rounded once, independently.

For finite `z ≠ 0` and `w` the parts are computed by `cpowNonrealPart` and `cpowRealPart` (`powFinitePart`).  All other
operands follow one rule: with `L = ln |z|`, `θ = arg z` and `w = u + vi`,

  `r = e^(uL − vθ)`, `φ = uθ + vL`, `z ^ w = r cos φ + (r sin φ) i`

in extended real numbers, where a product with a zero factor is `0`, even if the other factor is infinite or `NaN`, and
`r` and `φ` are combined as in `fromPolarForm`.  So `z ^ 0 = 1` for every `z` and `1 ^ w = 1` for every `w`.  Only the
signs and the kinds of `u`, `v`, `L`, `θ` matter (`Cls`), and, if `φ` is finite, the signs of its cosine and sine.  These
are those of the parts of a finite power (`powDirPart`).

There is one exception: the zero has no sign, so `0 ^ w` is `NaN` in both parts for `u < 0`, as the reciprocal of `0` is.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat (fval)

/-! ### Kinds of extended real numbers -/

/-- The kind of an extended real number that may be undefined, with its sign (`true` for a positive number). -/
inductive Cls
  | nan
  | inf (s : Bool)
  | zero
  | fin (s : Bool)
  deriving DecidableEq

/-- The kind of a sum: the sign of a finite sum is not known. -/
inductive SumCls
  | nan
  | inf (s : Bool)
  | fin
  deriving DecidableEq

/-- The kind of a product in which a zero factor wins. -/
def Cls.mul : Cls → Cls → Cls
  | .zero, _ => .zero
  | _, .zero => .zero
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => .inf (s == t)
  | .inf s, .fin t => .inf (s == t)
  | .fin s, .inf t => .inf (s == t)
  | .fin s, .fin t => .fin (s == t)

/-- The kind of a sum. -/
def Cls.add : Cls → Cls → SumCls
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => if s = t then .inf s else .nan
  | .inf s, _ => .inf s
  | _, .inf t => .inf t
  | _, _ => .fin

/-- The kind of the negative. -/
def Cls.neg : Cls → Cls
  | .inf s => .inf !s
  | .fin s => .fin !s
  | c => c

/-- The kind of a float. -/
def cls : AzBigExpFloat → Cls
  | .nan => .nan
  | .infinity s => .inf s
  | .zero => .zero
  | .finite s _ _ _ _ => .fin s

/-! ### Finite powers -/

/-- A part of `z ^ w` for finite `z ≠ 0` and `w`; `NaN` for other operands. -/
def powFinitePart (sn : Bool) (z w : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if ha : z.re.isFinite = true then
    if hb : z.im.isFinite = true then
      if h0 : z.re.isNormal = true ∨ z.im.isNormal = true then
        have h0' := h0.imp AzBigExpFloat.fval_normal_ne_zero AzBigExpFloat.fval_normal_ne_zero
        if hu : w.re.isFinite = true then
          if hv : w.im.isNormal = true then
            AzBigExpFloat.cpowNonrealPart sn z.re z.im w.re w.im ha hb hu hv h0' p mode
          else if hu' : w.re.isNormal = true then
            AzBigExpFloat.cpowRealPart sn z.re z.im w.re ha hb hu' h0' p mode
          else if sn then (.zero, .eq) else AzBigExpFloat.setPrecRound .one p mode
        else (.nan, .eq)
      else (.nan, .eq)
    else (.nan, .eq)
  else (.nan, .eq)

/-! ### The other powers -/

/-- `±1`. -/
def unitOf (s : Bool) : AzBigExpFloat := if s then .one else -.one

/-- A finite number whose argument is `θ`, or `−θ` if the second component is set.  `zn` is for a zero with
the argument `π`. -/
def powDirBase (zn : Bool) (z : AzComplexBigExpFloat) : AzComplexBigExpFloat × Bool :=
  match z.im with
  | .infinity t => (⟨match z.re with | .infinity s => unitOf s | _ => .zero, unitOf t⟩, false)
  | _ =>
    match z.re with
    | .infinity s => (⟨unitOf s, .zero⟩, !s && z.im.isNegative)
    | _ =>
      if z.isZero then (⟨unitOf !zn, .zero⟩, false)
      else if z.isFinite then (z, false) else (one, false)

/-- `x` if it is finite, `0` otherwise. -/
def finiteOrZero (x : AzBigExpFloat) : AzBigExpFloat := if x.isFinite then x else .zero

/-- A float with the sign of `cos φ`, or of `sin φ` for `sn`, if `φ = uθ + vL` is finite although an operand is not, or `z = 0`. -/
def powDirPart (zn sn : Bool) (z w : AzComplexBigExpFloat) : AzBigExpFloat :=
  let b := powDirBase zn z
  let r := (powFinitePart sn b.1 ⟨finiteOrZero w.re,
    if z.isFinite && !z.isZero then finiteOrZero w.im else .zero⟩ 2 .Nearest).1
  if b.2 && sn then -r else r

/-- The kinds of `uL − vθ` and `uθ + vL`. -/
def powKinds (zn : Bool) (z w : AzComplexBigExpFloat) : SumCls × SumCls :=
  let L := cls (lnAbsPrecRound false z 2 .Nearest).1
  let θ := if zn && z.isZero then Cls.fin true else cls (AzBigExpFloat.atan2PrecRound z.im z.re 2 .Nearest).1
  let u := cls w.re
  let v := cls w.im
  ((u.mul L).add (v.mul θ).neg, (u.mul θ).add (v.mul L))

/-- A special part, given the kinds of `uL − vθ` and `uθ + vL` and the direction, which is only needed if the second is
finite. -/
def powSpecialOf (sn : Bool) (d : Unit → AzBigExpFloat) : SumCls × SumCls → AzBigExpFloat
  | (.inf false, _) => .zero
  | (.inf true, .fin) => polarSpecial (.infinity true) (d ())
  | (.inf true, _) => if sn then .nan else .infinity true
  | (_, .fin) => polarSpecial .nan (d ())
  | (_, _) => .nan

/-- A part of `z ^ w` if `z = 0` or an operand is not finite, `w ≠ 0` and `z ≠ 1`.  These parts are exact. -/
def powSpecialPart (zn sn : Bool) (z w : AzComplexBigExpFloat) : AzBigExpFloat :=
  powSpecialOf sn (fun _ => powDirPart zn sn z w) (powKinds zn z w)

/-- Is `z = 1`? -/
def isOne (z : AzComplexBigExpFloat) : Bool := AzBigExpFloat.eqIEEE z.re .one && z.im.isZero

/-- A part of `z ^ w`, by the rule. -/
def powPart (zn sn : Bool) (z w : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if w.isZero || isOne z then (if sn then (.zero, .eq) else AzBigExpFloat.setPrecRound .one p mode)
  else if z.isFinite && !z.isZero && w.isFinite then powFinitePart sn z w p mode
  else (powSpecialPart zn sn z w, .eq)

/-- `z ^ w`, by the rule, for the argument `π` of a zero `z` if `zn`, and `0` otherwise. -/
def powRulePrecRound (zn : Bool) (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (powPart zn false z w pRe mRe) (powPart zn true z w pIm mIm)

/-- `z ^ w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision). -/
def powPrecRound (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if z.isZero && w.re.isNegative then (nan, .eq, .eq) else powRulePrecRound false z w pRe pIm mRe mIm

/-- `z ^ n` for a Gaussian integer `n`. -/
def powGaussianIntPrecRound (z : AzComplexBigExpFloat) (n : AzGaussianInt) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded := powPrecRound z (ofAzGaussianInt n) pRe pIm mRe mIm

/-- `n ^ w` for a Gaussian integer `n`. -/
def gaussianIntPowPrecRound (n : AzGaussianInt) (w : AzComplexBigExpFloat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded := powPrecRound (ofAzGaussianInt n) w pRe pIm mRe mIm

/-- `m ^ n` for Gaussian integers `m` and `n`. -/
def gaussianIntPowGaussianIntPrecRound (m n : AzGaussianInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded := powPrecRound (ofAzGaussianInt m) (ofAzGaussianInt n) pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
