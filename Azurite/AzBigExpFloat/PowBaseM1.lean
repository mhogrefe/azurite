/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.ExpM1Tiny
public import Azurite.AzBigExpFloat.Equiv.PowBaseBracket
public import Azurite.AzBigExpFloat.Equiv.PowBracket
public import Azurite.AzBigExpFloat.Pow

@[expose] public section

/-!
## `u^x − 1` for a natural base `u`

`powBaseM1PrecRound u x p mode` is `u^x − 1` for a 64-bit natural `u` and a float `x`,
correctly rounded to precision `p` in `mode`, with the comparison against the exact value;
`powBaseM1 u x` rounds to nearest at the precision of `x`.  A rational `u^x` (`powBaseExact?`,
`u^x = r^n`) gives the exact `r^n − 1` by one correctly rounded subtraction, or
`(1 − r^|n|) / r^|n|` by one division for `n < 0`; otherwise the certified Ziv loop (no fuel)
runs over `powBaseM1Approx` (the bracket of `x ln u` at the compensated precision, through
`expM1OfBracketBy`), total because `u^x − 1` is irrational.  A hugely negative `x`
(`|x| ≥ 2 (p + 76)` or so) is rounded by one test, `u^x − 1` being within `2^(−|x|/2)` above
`−1` (`expM1NearNegOne?`), instead of a bracket at about `log₂ |x|` more bits.  Special
values: `1^x − 1 = 0` for every `x`, even
`NaN` and `±∞` (MPFR's `1^x = 1`); otherwise `NaN` for `NaN`; `0^x − 1 = −1` for `x > 0`, `+∞`
for `x < 0` except `NaN` for a negative odd integer `x`, where `0^x` is `NaN` (`powBasePrecRound`;
`powBaseM1LimPrecRound` gives `+∞`); `u^0 − 1 = 0`;
`u^(+∞) − 1 = +∞`, `u^(−∞) − 1 = −1` for `u ≥ 2`, swapped for `u = 0`.  The specification
`powBaseM1PrecRound_eq` is in `Equiv/PowBaseM1.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `−1` rounded to precision `p` (`(nan, .eq)` for `p = 0`). -/
def negOneRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if p = 0 then (nan, .eq) else setPrecRound (-one) p mode

/-- `u^x − 1` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` unless the value is `0` or `+∞`), with `0^x − 1 = +∞` for every `x < 0`. -/
def powBaseM1LimPrecRound (u : UInt64) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => if u.toNat = 1 then (zero, .eq) else (nan, .eq)
  | infinity s =>
    if u.toNat = 0 then (if s then negOneRound p mode else (infinity true, .eq))
    else if u.toNat = 1 then (zero, .eq)
    else if s then (infinity true, .eq) else negOneRound p mode
  | zero => (zero, .eq)
  | finite s e q m hv =>
    if h0 : u.toNat = 0 then (if s then negOneRound p mode else (infinity true, .eq))
    else if h1 : u.toNat = 1 then (zero, .eq)
    else if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      match guardedBy (expM1TinyCond (nearOneExp e 64) p) (fun _ =>
          expM1Tiny? s (finite s e q m hv) (finite s e q m hv)
            (lnBaseBracket u (p + zivGuardBits + 8)) (nearOneExp e 64) p mode) with
      | some r => r
      | none =>
      match expM1NearNegOne? (!s) (floatAbsFloorN e / 2) p mode with
      | some r => r
      | none =>
      match hx : powBaseExact? (finite s e q m hv) (AzNat.ofNat u.toNat) with
      | some (r, n) =>
        if hc : natPowM1Cheap r n p = true then
          if n.sign then subPrecRound (ofAzNat (r.pow n.abs.toNat)) one p mode
          else
            divPrecRound (ofAzInt (1 - (r.pow n.abs.toNat).toAzInt))
              (ofAzNat (r.pow n.abs.toNat)) p mode
        else
          zivLoopCertified (powBaseM1Approx (finite s e q m hv) e u) p mode
            (powBaseM1Start e u p)
            (powBaseM1Approx_isSome_exists_of_not_cheap p mode s e hv u (by omega) hx
              (Bool.eq_false_iff.mpr hc) (powBaseM1Start e u p)
              (by unfold powBaseM1Start zivGuardBits; omega))
      | none =>
        zivLoopCertified (powBaseM1Approx (finite s e q m hv) e u) p mode
          (powBaseM1Start e u p)
          (powBaseM1Approx_isSome_exists p mode s e hv u (by omega)
            (AzNat.toNat_ofNat u.toNat ▸
              irrational_sub_one_of_powBaseExact?_none s e hv (AzNat.ofNat u.toNat)
                (by rw [AzNat.toNat_ofNat]; omega)
                (by rw [AzNat.toNat_ofNat]; exact u.toBitVec.isLt) hx)
            (powBaseM1Start e u p) (by unfold powBaseM1Start zivGuardBits; omega))

/-- `u^x − 1` rounded to precision `p` with `mode`, and the comparison with the exact value:
`0^x − 1 = NaN` for a negative odd integer `x`, as `0^x` is (`powBasePrecRound`), and
`powBaseM1LimPrecRound` otherwise. -/
def powBaseM1PrecRound (u : UInt64) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if (u.toNat == 0 && isNegOddInteger x) = true then (nan, .eq) else powBaseM1LimPrecRound u x p mode

/-- `u^x − 1` rounded to nearest at the precision of `x`. -/
def powBaseM1 (u : UInt64) (x : AzBigExpFloat) : AzBigExpFloat :=
  (powBaseM1PrecRound u x (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
