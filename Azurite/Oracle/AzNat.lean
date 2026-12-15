/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.ProbablePrime
import Azurite.AzNat.SumOfSquaresCount
import Azurite.Oracle.Parse
import Azurite.AzNat.Digits
import Azurite.AzNat.ParseBase
import Azurite.AzNat.Bitwise
import Azurite.AzNat.AssignBit
import Azurite.AzNat.AssignBits
import Azurite.AzNat.Bits
import Azurite.AzNat.BitScan
import Azurite.AzNat.CountOnes
import Azurite.AzNat.HammingDistance
import Azurite.AzNat.RemovePower
import Azurite.AzNat.ConversionChecked
import Azurite.AzNat.Add
import Azurite.AzNat.Sub
import Azurite.AzNat.Mul
import Azurite.AzNat.Div
import Azurite.AzNat.DivRound
import Azurite.AzNat.CompareDouble
import Azurite.AzNat.ShiftLeft
import Azurite.AzNat.ShiftRight
import Azurite.AzNat.ShiftRightRound
import Azurite.AzNat.ShiftRoundWithOrdering
import Azurite.AzNat.Square
import Azurite.AzNat.Pow
import Azurite.AzNat.Gcd
import Azurite.AzNat.Lcm
import Azurite.AzNat.SqrtRem
import Azurite.AzNat.RootInt
import Azurite.AzNat.JacobiSym
import Azurite.AzNat.InvMod
import Azurite.AzNat.Garner
import Azurite.AzNat.KroneckerSymbol
import Azurite.AzNat.ModPow2
import Azurite.AzNat.AddModPow2
import Azurite.AzNat.SubModPow2
import Azurite.AzNat.MulModPow2.Dispatch
import Azurite.AzNat.SquareModPow2.Dispatch
import Azurite.AzNat.Pow2
import Azurite.AzNat.IsMultipleOfPow2
import Azurite.AzNat.Size
import Azurite.AzNat.TrailingZeros
import Azurite.AzNat.MantissaExponent
import Azurite.AzNat.IsInteger
import Azurite.AzNat.Factoradic
import Azurite.AzNat.LowMask
import Azurite.AzNat.Parity
import Azurite.AzNat.OfLimbs
import Azurite.AzNat.ToStringBase
import Azurite.AzNat.LimbDigits
import Azurite.AzNat.OfLimbDigits
import Azurite.AzNat.LimbDigitsPow2
import Azurite.AzNat.OfLimbDigitsPow2
import Azurite.AzNat.Compare
import Azurite.AzNat.NormalizedCompare
import Azurite.AzNat.Conversion
import Azurite.AzNat.TestBit
import Azurite.AzNat.SetBit
import Azurite.AzNat.ClearBit
import Azurite.AzNat.GetBits
import Azurite.AzNat.IsSquare
import Azurite.AzNat.Prime.IsPrime
import Azurite.AzNat.PerfectPower
import Azurite.AzNat.CompareProduct
import Azurite.AzNat.CompareProducts
import Azurite.AzNat.Instances
import Azurite.AzNat.AddMul
import Azurite.AzNat.SubMul
import Azurite.AzNat.MulAddMul
import Azurite.AzNat.Average
import Azurite.AzNat.MulShrRound
import Azurite.AzNat.RoundToMultiple
import Azurite.AzNat.DivVariants
import Azurite.AzNat.DivExact
import Azurite.AzNat.DivPrecomputed
import Azurite.AzInt.BalancedMod
import Azurite.AzNat.RingUnits
import Azurite.AzNat.Factor
import Azurite.AzNat.Factor.PollardRho

/-!
# Checks for Malachite's `Natural` against `AzNat`

One check per line shape that a `Natural` demo prints. Each takes a line, parses it, recomputes
the operation with `AzNat`, and reports agreement or the two values. The correspondence between
the two libraries' operations, and the conventions that make some of these checks adjust an input
(reduced residues, `Exact` rounding, Malachite's base-62 digits), are documented on Malachite's
"Malachite for Azurite Users: Naturals" page.
-/

namespace Azurite.Oracle

open Azurite

/-! ### Constants -/

/-- `NAME = n`, for Malachite's constants `ZERO`, `ONE`, `TWO` and `MIN`, and `default() = n`:
the numerals `0`, `1` and `2`, `⊥` (`OrderBot`), and `default` (`Inhabited`). -/
def checkConstants (line : String) : Verdict := do
  let (name, n) ← match line.splitOn " = " with
    | [name, n] => pure (name, n)
    | _ => fail "not a `NAME = n` line"
  let n ← expect "n" (parseAzNat n)
  let c : AzNat ← match name with
    | "ZERO" => pure 0
    | "ONE" => pure 1
    | "TWO" => pure 2
    | "MIN" => pure ⊥
    | "default()" => pure default
    | _ => fail s!"unknown constant {name}"
  expectEq name c n

/-! ### Operators -/

/-- `x op y = z` for an infix operator on two naturals. -/
def checkBinaryOp (op : String) (f : AzNat → AzNat → AzNat) (line : String) : Verdict := do
  let (x, y, z) ← expect s!"an `x {op} y = z` line" (binaryOp line op)
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let z ← expect "z" (parseAzNat z)
  expectEq s!"x {op} y" (f x y) z

/-- `recv.method(arg) = result`, with one natural argument and a natural result. -/
def checkMethod (method : String) (f : AzNat → AzNat → AzNat) (line : String) : Verdict := do
  let (x, args, res) ← expect s!"an `x.{method}(y) = z` line" (methodCall line method)
  let y ← match args with
    | [y] => pure y
    | _ => fail s!"{method} takes one argument"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let z ← expect "result" (parseAzNat res)
  expectEq method (f x y) z

/-- `recv.method(k) = result`, with one `Nat` argument and a natural result. -/
def checkMethodNat (method : String) (f : AzNat → Nat → AzNat) (line : String) : Verdict := do
  let (x, args, res) ← expect s!"an `x.{method}(k) = z` line" (methodCall line method)
  let k ← match args with
    | [k] => pure k
    | _ => fail s!"{method} takes one argument"
  let x ← expect "x" (parseAzNat x)
  let k ← expect "k" (parseNat k)
  let z ← expect "result" (parseAzNat res)
  expectEq method (f x k) z

def checkAdd : String → Verdict := checkBinaryOp "+" AzNat.add

/-- `x & y = z`: `AzNat.land`. -/
def checkAnd : String → Verdict := checkBinaryOp "&" AzNat.land

/-- `x | y = z`: `AzNat.lor`. -/
def checkOr : String → Verdict := checkBinaryOp "|" AzNat.lor

/-- `x ^ y = z`: `AzNat.xor`. -/
def checkXor : String → Verdict := checkBinaryOp "^" AzNat.xor

/-- `!n = z` (or `!&n = z`): `AzNat.lnot`, the `AzInt` `-(n + 1)`, which is Malachite's `Not` for
`Natural`, whose result is an `Integer`. -/
def checkNot (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `!n = z` line" (splitEquals line)
  if !lhs.startsWith "!" then fail "not a `!n = z` line"
  let n ← expect "n" (parseAzNat (stripRef (dropChars lhs 1)))
  let z ← expect "z" (parseAzInt rhs)
  expectEq "!n" (toString (AzNat.lnot n)) (toString z)

/-- Malachite's `-` panics when the difference would be negative, so every printed line is a
difference `AzNat.sub` computes exactly. -/
def checkSub : String → Verdict := checkBinaryOp "-" AzNat.sub

/-- `saturating_sub` is the truncated subtraction `AzNat.sub` always performs. -/
def checkSaturatingSub : String → Verdict := checkMethod "saturating_sub" AzNat.sub

/-- `x.checked_sub(y) = Some(z)` or `None`: `AzNat.checkedSub`, `none` exactly when `y > x`. -/
def checkCheckedSub (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.checked_sub(y) = r` line" (methodCall line "checked_sub")
  let y ← match args with
    | [y] => pure y
    | _ => fail "checked_sub takes one argument"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let res ← expect "result" (parseOption res)
  let res ← match res with
    | some z => do pure (some (← expect "z" (parseAzNat z)))
    | none => pure none
  expectEq "checked_sub" (optionString (AzNat.checkedSub x y)) (optionString res)

/-- `x.method(y, z) = r` for a fused operation of three naturals, with the result read by
`parseResult` and compared as a string. -/
def checkFused {α : Type} [ToString α] (method : String) (f : AzNat → AzNat → AzNat → α)
    (parseResult : String → Option α) (line : String) : Verdict := do
  let (x, args, res) ← expect s!"an `x.{method}(y, z) = r` line" (methodCall line method)
  let (y, z) ← match args with
    | [y, z] => pure (y, z)
    | _ => fail s!"{method} takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let z ← expect "z" (parseAzNat z)
  let r ← expect "result" (parseResult res)
  expectEq method (toString (f x y z)) (toString r)

/-- `x.add_mul(y, z) = x + yz`: `AzNat.addMul`. -/
def checkAddMul : String → Verdict := checkFused "add_mul" AzNat.addMul parseAzNat

/-- `x.sub_mul(y, z) = x - yz`: `AzNat.subMul`. Malachite's `sub_mul` panics when `yz > x`, so
its lines are the cases where `subMul` does not truncate. -/
def checkSubMul : String → Verdict := checkFused "sub_mul" AzNat.subMul parseAzNat

/-- `x.saturating_sub_mul(y, z) = r`: `AzNat.subMul`, which truncates at zero. -/
def checkSaturatingSubMul : String → Verdict :=
  checkFused "saturating_sub_mul" AzNat.subMul parseAzNat

/-- `x.checked_sub_mul(y, z) = Some(r)` or `None`: `AzNat.checkedSubMul`. -/
def checkCheckedSubMul : String → Verdict :=
  checkFused "checked_sub_mul" (fun x y z => optionString (AzNat.checkedSubMul x y z))
    (fun s => do
      match ← parseOption s with
      | some r => pure (optionString (some (← parseAzNat r)))
      | none => pure "None")

/-- `x.method(y, z, w) = r` for a fused operation of four naturals, with the result read by
`parseResult` and compared as a string. -/
def checkFused4 {α : Type} [ToString α] (method : String) (f : AzNat → AzNat → AzNat → AzNat → α)
    (parseResult : String → Option α) (line : String) : Verdict := do
  let (x, args, res) ← expect s!"an `x.{method}(y, z, w) = r` line" (methodCall line method)
  let (y, z, w) ← match args with
    | [y, z, w] => pure (y, z, w)
    | _ => fail s!"{method} takes three arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let z ← expect "z" (parseAzNat z)
  let w ← expect "w" (parseAzNat w)
  let r ← expect "result" (parseResult res)
  expectEq method (toString (f x y z w)) (toString r)

/-- `x.mul_add_mul(y, z, w) = xy + zw`: `AzNat.mulAddMul`. -/
def checkMulAddMul : String → Verdict := checkFused4 "mul_add_mul" AzNat.mulAddMul parseAzNat

/-- `x.mul_sub_mul(y, z, w) = xy - zw`: `AzNat.mulSubMul`. Malachite's `mul_sub_mul` panics when
`zw > xy`, so its lines are the cases where `mulSubMul` does not truncate. -/
def checkMulSubMul : String → Verdict := checkFused4 "mul_sub_mul" AzNat.mulSubMul parseAzNat

/-- `x.saturating_mul_sub_mul(y, z, w) = r`: `AzNat.mulSubMul`, which truncates at zero. -/
def checkSaturatingMulSubMul : String → Verdict :=
  checkFused4 "saturating_mul_sub_mul" AzNat.mulSubMul parseAzNat

/-- `x.checked_mul_sub_mul(y, z, w) = Some(r)` or `None`: `AzNat.checkedMulSubMul`. -/
def checkCheckedMulSubMul : String → Verdict :=
  checkFused4 "checked_mul_sub_mul" (fun x y z w => optionString (AzNat.checkedMulSubMul x y z w))
    (fun s => do
      match ← parseOption s with
      | some r => pure (optionString (some (← parseAzNat r)))
      | none => pure "None")

/-- `x.average(y) = z`: `AzNat.average [x, y]`, the mean rounded to nearest, ties to even. -/
def checkAverage (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.average(y) = z` line" (methodCall line "average")
  let y ← match args with
    | [y] => pure y
    | _ => fail "average takes one argument"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let z ← expect "z" (parseAzNat res)
  expectEq "average" (optionString (AzNat.average [x, y])) (optionString (some z))

/-- `x.average_round(y, rm) = (z, o)`: `AzNat.averageRound [x, y] rm`. Under `Exact`, Malachite
only prints a line when the mean is an integer. -/
def checkAverageRound (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.average_round(y, rm) = (z, o)` line"
    (methodCall line "average_round")
  let (y, rm) ← match args with
    | [y, rm] => pure (y, rm)
    | _ => fail "average_round takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (z, o) ← expect "(mean, ordering)" (parseTuple2 res)
  let z ← expect "mean" (parseAzNat z)
  let o ← expect "ordering" (parseOrdering o)
  let (az, ao) ← match rm, AzNat.averageRound [x, y] (match rm with
      | .mode m => m
      | .exact => .Floor) with
    | _, none => disagree "Azurite has no mean of two values"
    | .exact, some (az, ao) =>
      if ao == .eq then pure (az, ao)
      else disagree "Malachite printed an Exact average that is not exact"
    | .mode _, some r => pure r
  expectEq "average_round" (pairString az ao) (pairString z o)

/-- `x.add_mul_shl(y, z, k) = x + yz·2^k`: `AzNat.addMulShl`. -/
def checkAddMulShl (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.add_mul_shl(y, z, k) = r` line" (methodCall line "add_mul_shl")
  let (y, z, k) ← match args with
    | [y, z, k] => pure (y, z, k)
    | _ => fail "add_mul_shl takes three arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let z ← expect "z" (parseAzNat z)
  let k ← expect "k" (parseNat k)
  let r ← expect "result" (parseAzNat res)
  expectEq "add_mul_shl" (AzNat.addMulShl x y z k) r

/-- `|x|^2 = y`, or `(x).abs_squared() = y`, the form `withOwnershipForms` gives the in-place
demo's line: the `AbsSquared AzNat AzNat` instance, which is `square`. -/
def checkAbsSquared (line : String) : Verdict := do
  let (x, y) ← match splitEquals line with
    | some (lhs, y) =>
      if lhs.startsWith "|" && lhs.endsWith "|^2" then pure (dropRightChars (dropChars lhs 1) 3, y)
      else match methodCall line "abs_squared" with
        | some (x, [], y) => pure (x, y)
        | _ => fail "not an `|x|^2 = y` line"
    | none => fail "not an `|x|^2 = y` line"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  expectEq "abs_squared" (AbsSquared.absSquared x) y

def checkMul : String → Verdict := checkBinaryOp "*" AzNat.mul

def checkDiv : String → Verdict := checkBinaryOp "/" AzNat.div

/-- `%` (the `rem` demos) and `mod_op` (the `mod` demos) coincide on naturals. -/
def checkMod (line : String) : Verdict :=
  match binaryOp line "%" with
  | some _ => checkBinaryOp "%" AzNat.mod line
  | none => checkMethod "mod_op" AzNat.mod line

/-- `x ^ 2 = z`. -/
def checkSquare (line : String) : Verdict := do
  let (x, two, z) ← expect "an `x ^ 2 = z` line" (binaryOp line "^")
  if two != "2" then fail "the exponent is not 2"
  let x ← expect "x" (parseAzNat x)
  let z ← expect "z" (parseAzNat z)
  expectEq "square" (AzNat.square x) z

def checkPow : String → Verdict := checkMethodNat "pow" AzNat.pow

/-! ### Division with remainder and rounding -/

/-- `div_mod` and `div_rem`, which coincide on naturals; the result is a `(quotient, remainder)`
pair. -/
def checkDivMod (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.div_mod(y) = (q, r)` line"
    ((methodCall line "div_mod").orElse fun _ => methodCall line "div_rem")
  let y ← match args with
    | [y] => pure y
    | _ => fail "div_mod takes one argument"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let (q, r) ← expect "(quotient, remainder)" (parseTuple2 res)
  let q ← expect "quotient" (parseAzNat q)
  let r ← expect "remainder" (parseAzNat r)
  let (aq, ar) := AzNat.divMod x y
  expectEq "div_mod" s!"({aq}, {ar})" s!"({q}, {r})"

/-- The division `x / y` rounded with `rm`, with its ordering against the exact quotient. Under
`Exact`, Malachite only prints a line when the division is exact. -/
def roundedDiv (x y : AzNat) : Rounding → Except Failure (AzNat × Ordering)
  | .mode m => pure (AzNat.divRound x y m)
  | .exact =>
    if AzNat.mod x y == (0 : AzNat) then pure (AzNat.div x y, .eq)
    else disagree "Malachite printed an Exact division that is not exact"

def checkDivRound (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.div_round(y, rm) = (q, o)` line"
    (methodCall line "div_round")
  let (y, rm) ← match args with
    | [y, rm] => pure (y, rm)
    | _ => fail "div_round takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (q, o) ← expect "(quotient, ordering)" (parseTuple2 res)
  let q ← expect "quotient" (parseAzNat q)
  let o ← expect "ordering" (parseOrdering o)
  let (aq, ao) ← roundedDiv x y rm
  expectEq "div_round" (pairString aq ao) (pairString q o)

/-- The shift `x >> sh` rounded with `rm`: `AzNat.shiftRightRoundInt` (a negative `sh`, from the
signed demos, shifts left exactly), and `AzNat.shiftRightExactWithOrdering?` under `Exact`. -/
def roundedShr (x : AzNat) (sh : Int) : Rounding → Except Failure (AzNat × Ordering)
  | .mode m => pure (AzNat.shiftRightRoundInt x sh m)
  | .exact =>
    if sh < 0 then pure (AzNat.shiftLeftInt x (-sh), .eq)
    else match AzNat.shiftRightExactWithOrdering? x sh.toNat .eq with
      | some v => pure (v, .eq)
      | none => disagree "Malachite printed an Exact shift that is not exact"

/-- `x.mul_shr_round(y, k, rm) = (v, o)`: `AzNat.mulShrRound x y k`, `xy / 2^k` rounded. Under
`Exact`, Malachite only prints a line when the quotient is exact. -/
def checkMulShrRound (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.mul_shr_round(y, k, rm) = (v, o)` line"
    (methodCall line "mul_shr_round")
  let (y, k, rm) ← match args with
    | [y, k, rm] => pure (y, k, rm)
    | _ => fail "mul_shr_round takes three arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let k ← expect "k" (parseNat k)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (v, o) ← expect "(value, ordering)" (parseTuple2 res)
  let v ← expect "value" (parseAzNat v)
  let o ← expect "ordering" (parseOrdering o)
  let (av, ao) ← match rm with
    | .mode m => pure (AzNat.mulShrRound x y k m)
    | .exact =>
      let r := AzNat.mulShrRound x y k .Floor
      if r.2 == .eq then pure r
      else disagree "Malachite printed an Exact quotient that is not exact"
  expectEq "mul_shr_round" (pairString av ao) (pairString v o)

/-- `r` from `f mode`, or under `Exact` the result in `Floor` if it is exact: Malachite only prints
an `Exact` line when no rounding is needed. -/
def roundedOrExact (what : String) (f : RoundingMode → AzNat × Ordering) :
    Rounding → Except Failure (AzNat × Ordering)
  | .mode m => pure (f m)
  | .exact =>
    let r := f .Floor
    if r.2 == .eq then pure r else disagree s!"Malachite printed an Exact {what} that is not exact"

/-- `x.round_to_multiple(y, rm) = (v, o)`: `AzNat.roundToMultiple x y rm`. For `y = 0`, Azurite
gives `(0, Less)` for a nonzero `x` in every mode; Malachite panics where `rm` rounds away from
zero, and agrees in the other modes. -/
def checkRoundToMultiple (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.round_to_multiple(y, rm) = (v, o)` line"
    (methodCall line "round_to_multiple")
  let (y, rm) ← match args with
    | [y, rm] => pure (y, rm)
    | _ => fail "round_to_multiple takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (v, o) ← expect "(value, ordering)" (parseTuple2 res)
  let v ← expect "value" (parseAzNat v)
  let o ← expect "ordering" (parseOrdering o)
  let (av, ao) ← roundedOrExact "multiple" (AzNat.roundToMultiple x y) rm
  expectEq "round_to_multiple" (pairString av ao) (pairString v o)

/-- `x.round_to_multiple_of_power_of_2(k, rm) = (v, o)`: `AzNat.roundToMultipleOfPowerOf2`. -/
def checkRoundToMultipleOfPowerOf2 (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.round_to_multiple_of_power_of_2(k, rm) = (v, o)` line"
    (methodCall line "round_to_multiple_of_power_of_2")
  let (k, rm) ← match args with
    | [k, rm] => pure (k, rm)
    | _ => fail "round_to_multiple_of_power_of_2 takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let k ← expect "k" (parseNat k)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (v, o) ← expect "(value, ordering)" (parseTuple2 res)
  let v ← expect "value" (parseAzNat v)
  let o ← expect "ordering" (parseOrdering o)
  let (av, ao) ← roundedOrExact "multiple" (AzNat.roundToMultipleOfPowerOf2 x k) rm
  expectEq "round_to_multiple_of_power_of_2" (pairString av ao) (pairString v o)

/-- `x.method(y) = r` with two natural operands, the result read by `parseResult` and compared as
a string; the method is any of `methods` (the first is the name used in messages). -/
def checkDivLike {α : Type} [ToString α] (methods : List String) (f : AzNat → AzNat → α)
    (parseResult : String → Option α) (line : String) : Verdict := do
  let method := methods.headD ""
  let (x, args, res) ← expect s!"an `x.{method}(y) = r` line"
    (methods.findSome? (methodCall line ·))
  let y ← match args with
    | [y] => pure y
    | _ => fail s!"{method} takes one argument"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let r ← expect "result" (parseResult res)
  expectEq method (toString (f x y)) (toString r)

/-- A `(a, b)` pair of naturals, rendered as Rust's `Debug` prints it. -/
def parseNatPairString (s : String) : Option String := do
  let (a, b) ← parseTuple2 s
  pure s!"({← parseAzNat a}, {← parseAzNat b})"

/-- `x.checked_div(y) = Some(q)` or `None`: `AzNat.checkedDiv`. -/
def checkCheckedDiv : String → Verdict :=
  checkDivLike ["checked_div"] (fun x y => optionString (AzNat.checkedDiv x y))
    (fun s => do
      match ← parseOption s with
      | some q => pure (optionString (some (← parseAzNat q)))
      | none => pure "None")

/-- `x.ceiling_div_neg_mod(y) = (q, r)`, with `q = ⌈x/y⌉` and `r = qy - x`:
`AzNat.ceilingDivNegMod`. The in-place demo's method is `ceiling_div_assign_neg_mod`, whose
line `withOwnershipForms` rewrites to the same pair. -/
def checkCeilingDivNegMod : String → Verdict :=
  checkDivLike ["ceiling_div_neg_mod", "ceiling_div_assign_neg_mod"]
    (fun x y => let (q, r) := AzNat.ceilingDivNegMod x y; s!"({q}, {r})") parseNatPairString

/-- `x.neg_mod(y) = r`, `r = y⌈x/y⌉ - x`: `AzNat.negMod`. -/
def checkNegMod : String → Verdict :=
  checkDivLike ["neg_mod"] (fun x y => toString (AzNat.negMod x y))
    (fun s => (parseAzNat s).map toString)

/-- `x.div_exact(y) = q`, for `y` dividing `x`: `AzNat.divExact`. -/
def checkDivExact : String → Verdict :=
  checkDivLike ["div_exact"] (fun x y => toString (AzNat.divExact x y))
    (fun s => (parseAzNat s).map toString)

/-- `x.div_mod_precomputed(y) = (q, r)` (rows recorded by Malachite's unit tests, which check it
against `div_mod`): `AzNat.DivPrecomputed.make y`, then its `divMod`. -/
def checkDivModPrecomputed : String → Verdict :=
  checkDivLike ["div_mod_precomputed"]
    (fun x y => let (q, r) := (AzNat.DivPrecomputed.make y).divMod x; s!"({q}, {r})")
    parseNatPairString

/-- `x.balanced_mod(y) = r` (rows recorded by Malachite's unit tests), `r` in `(-y/2, y/2]`:
`AzNat.balancedMod`, an `AzInt`. Malachite panics for `y = 0`, so no row has it. -/
def checkBalancedMod : String → Verdict :=
  checkDivLike ["balanced_mod"] (fun x y => toString (AzNat.balancedMod x y))
    (fun s => (parseAzInt s).map toString)

/-- `n is negative`, `n is zero`, or `n is positive`: `AzNat.sign`, `eq` for zero and `gt`
otherwise (a natural is never negative). -/
def checkNatSign (line : String) : Verdict := do
  let (n, o) ← match line.splitOn " is " with
    | [n, "negative"] => pure (n, Ordering.lt)
    | [n, "zero"] => pure (n, Ordering.eq)
    | [n, "positive"] => pure (n, Ordering.gt)
    | _ => fail "not an `n is negative/zero/positive` line"
  let n ← expect "n" (parseAzNat n)
  expectEq "sign" (orderingName (AzNat.sign n)) (orderingName o)

/-- `x is a unit` or `x is not a unit`: `AzNat.isUnit`, true only for 1. -/
def checkNatIsUnit (line : String) : Verdict := do
  let (n, e) ← if line.endsWith " is not a unit" then pure (dropRightChars line 14, false)
    else if line.endsWith " is a unit" then pure (dropRightChars line 10, true)
    else fail "not an `x is a unit` or `x is not a unit` line"
  let n ← expect "x" (parseAzNat n)
  expectEq "is_unit" (AzNat.isUnit n) e

/-- `conjugate(x) = y`, or `(x).conjugate() = y` (the in-place demo's line, rewritten):
`AzNat.conjugate`, the identity. -/
def checkNatConjugate (line : String) : Verdict := do
  let (x, y) ← match functionCall line "conjugate", methodCall line "conjugate" with
    | some ([x], y), _ => pure (x, y)
    | _, some (x, [], y) => pure (x, y)
    | _, _ => fail "not a `conjugate(x) = y` line"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  expectEq "conjugate" (AzNat.conjugate x) y

/-- `(x).canonicalize_unit() = y`: `AzNat.canonicalizeUnit`, the identity on naturals. -/
def checkNatCanonicalizeUnit (line : String) : Verdict := do
  let (x, y) ← match methodCall line "canonicalize_unit" with
    | some (x, [], y) => pure (x, y)
    | _ => fail "not an `(x).canonicalize_unit() = y` line"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  expectEq "canonicalize_unit" (AzNat.canonicalizeUnit x) y

/-- `(x).canonicalize_gaussian_unit() = y`: `AzNat.canonicalizeGaussianUnit`, the identity on
naturals. -/
def checkNatCanonicalizeGaussianUnit (line : String) : Verdict := do
  let (x, y) ← match methodCall line "canonicalize_gaussian_unit" with
    | some (x, [], y) => pure (x, y)
    | _ => fail "not an `(x).canonicalize_gaussian_unit() = y` line"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  expectEq "canonicalize_gaussian_unit" (AzNat.canonicalizeGaussianUnit x) y

/-- `(x).canonical_unit_i_pow() = k`: `AzNat.canonicalUnitIPow`, the `k` with `x / i^k` canonical,
which is 0 for every natural. -/
def checkNatCanonicalUnitIPow (line : String) : Verdict := do
  let (x, k) ← match methodCall line "canonical_unit_i_pow" with
    | some (x, [], k) => pure (x, k)
    | _ => fail "not an `(x).canonical_unit_i_pow() = k` line"
  let x ← expect "x" (parseAzNat x)
  let k ← expect "k" (parseNat k)
  expectEq "canonical_unit_i_pow" (AzNat.canonicalUnitIPow x).val k

/-- `|x - y| = z`, or `(x).abs_diff(y) = z` (the in-place demo's line, rewritten):
`AzNat.absDiff`. -/
def checkNatAbsDiff (line : String) : Verdict := do
  let (x, y, z) ← match splitEquals line with
    | some (lhs, z) =>
      if lhs.startsWith "|" && lhs.endsWith "|" then
        match (dropRightChars (dropChars lhs 1) 1).splitOn " - " with
        | [x, y] => pure (stripRef x, stripRef y, z)
        | _ => fail "not an `|x - y| = z` line"
      else match methodCall line "abs_diff" with
        | some (x, [y], z) => pure (x, y, z)
        | _ => fail "not an `|x - y| = z` line"
    | none => fail "not an `|x - y| = z` line"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let z ← expect "z" (parseAzNat z)
  expectEq "abs_diff" (AzNat.absDiff x y) z

def checkShrRound (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.shr_round(sh, rm) = (v, o)` line"
    (methodCall line "shr_round")
  let (sh, rm) ← match args with
    | [sh, rm] => pure (sh, rm)
    | _ => fail "shr_round takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let sh ← expect "shift" (parseInt sh)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (v, o) ← expect "(value, ordering)" (parseTuple2 res)
  let v ← expect "value" (parseAzNat v)
  let o ← expect "ordering" (parseOrdering o)
  let (av, ao) ← roundedShr x sh rm
  expectEq "shr_round" (pairString av ao) (pairString v o)

/-- `x.shl_round(i, rm) = (v, o)`: `AzNat.shiftLeftRound` (Malachite's `shl_round` by `i` is
`shr_round` by `-i`); under `Exact`, `roundedShr` with the shift negated. -/
def checkShlRound (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.shl_round(i, rm) = (v, o)` line"
    (methodCall line "shl_round")
  let (sh, rm) ← match args with
    | [sh, rm] => pure (sh, rm)
    | _ => fail "shl_round takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let sh ← expect "shift" (parseInt sh)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (v, o) ← expect "(value, ordering)" (parseTuple2 res)
  let v ← expect "value" (parseAzNat v)
  let o ← expect "ordering" (parseOrdering o)
  let (av, ao) ← match rm with
    | .mode m => pure (AzNat.shiftLeftRound x sh m)
    | .exact => roundedShr x (-sh) rm
  expectEq "shl_round" (pairString av ao) (pairString v o)

/-! ### GCD and modular arithmetic -/

def checkGcd : String → Verdict := checkMethod "gcd" AzNat.gcd

/-- `x.lcm(y) = z`, for Malachite's `Natural::lcm`. -/
def checkNatLcm : String → Verdict := checkMethod "lcm" AzNat.lcm

/-- A relation printed as `x <pos> y` or `x <neg> y`. -/
def checkRelation (pos neg : String) (f : AzNat → AzNat → Bool) (line : String) : Verdict := do
  let (x, y, expected) ← match line.splitOn neg, line.splitOn pos with
    | [x, y], _ => pure (x, y, false)
    | _, [x, y] => pure (x, y, true)
    | _, _ => fail s!"not an `x{pos}y` or `x{neg}y` line"
  let x ← expect "x" (parseAzNat (stripRef x))
  let y ← expect "y" (parseAzNat (stripRef y))
  expectEq (trim pos) (f x y) expected

def checkCoprimeWith : String → Verdict :=
  checkRelation " is coprime with " " is not coprime with " AzNat.coprime

/-- `n⁻¹ ≡ i mod m`, or `n is not invertible mod m`. Malachite requires `n` reduced modulo `m`,
so `invMod`'s coprimality precondition is the only one to check. -/
def checkModInverse (line : String) : Verdict := do
  match line.splitOn "⁻¹ ≡ " with
  | [n, rest] =>
    let (i, m) ← match rest.splitOn " mod " with
      | [i, m] => pure (i, m)
      | _ => fail "not an `n⁻¹ ≡ i mod m` line"
    let n ← expect "n" (parseAzNat n)
    let i ← expect "inverse" (parseAzNat i)
    let m ← expect "modulus" (parseAzNat m)
    if !AzNat.coprime n m then disagree "Malachite inverted a non-coprime pair"
    expectEq "mod_inverse" (AzNat.invMod n m) i
  | _ =>
    match line.splitOn " is not invertible mod " with
    | [n, m] =>
      let n ← expect "n" (parseAzNat n)
      let m ← expect "modulus" (parseAzNat m)
      expectEq "coprime" (AzNat.coprime n m) false
    | _ => fail "not a mod_inverse line"

/-- `x.jacobi_symbol(n) = s`, for odd `n`. -/
def checkJacobiSymbol (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.jacobi_symbol(n) = s` line" (methodCall line "jacobi_symbol")
  let n ← match args with
    | [n] => pure n
    | _ => fail "jacobi_symbol takes one argument"
  let x ← expect "x" (parseAzNat x)
  let n ← expect "n" (parseAzNat n)
  let s ← expect "symbol" (parseInt res)
  expectEq "jacobi_symbol" (AzNat.jacobi x n) s

/-- `x.legendre_symbol(n) = s`, for odd `n`. Malachite's Legendre symbol accepts any odd `n` and
returns the Jacobi symbol, so it is checked against `AzNat.jacobi`. -/
def checkLegendreSymbol (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.legendre_symbol(n) = s` line"
    (methodCall line "legendre_symbol")
  let n ← match args with
    | [n] => pure n
    | _ => fail "legendre_symbol takes one argument"
  let x ← expect "x" (parseAzNat x)
  let n ← expect "n" (parseAzNat n)
  let s ← expect "symbol" (parseInt res)
  expectEq "legendre_symbol" (AzNat.jacobi x n) s

/-- `x.kronecker_symbol(y) = s`, for any `y`: `AzNat.kroneckerSymbol`. -/
def checkKroneckerSymbol (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.kronecker_symbol(y) = s` line"
    (methodCall line "kronecker_symbol")
  let y ← match args with
    | [y] => pure y
    | _ => fail "kronecker_symbol takes one argument"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let s ← expect "symbol" (parseInt res)
  expectEq "kronecker_symbol" (AzNat.kroneckerSymbol x y) s

/-- Whether every pair of moduli is coprime. -/
def pairwiseCoprime : List AzNat → Bool
  | [] => true
  | m :: ms => ms.all (AzNat.coprime m) && pairwiseCoprime ms

/-- `multi_crt([m, …], [v, …]) = Some(n)` or `None`. Malachite returns `None` when the moduli
are unusable: not pairwise coprime, a residue not reduced, or (as in FLINT's `fmpz_multi_CRT`) a
modulus of 0 or 1 among two or more moduli, a single modulus of 1 being allowed. Garner's
algorithm has no defined answer for the first two; otherwise the two must agree. -/
def checkMultiCrt (line : String) : Verdict := do
  let (args, res) ← expect "a `multi_crt(ms, vs) = r` line" (functionCall line "multi_crt")
  let (ms, vs) ← match args with
    | [ms, vs] => pure (ms, vs)
    | _ => fail "multi_crt takes two arguments"
  let ms ← expect "moduli" (parseList ms >>= parseAzNats)
  let vs ← expect "values" (parseList vs >>= parseAzNats)
  let res ← expect "result" (parseOption res)
  let reduced := ms.length == vs.length && (ms.zip vs).all fun (m, v) => v < m
  let usable :=
    reduced && pairwiseCoprime ms && (ms.length ≤ 1 || ms.all fun m => m ≥ (2 : AzNat))
  match res with
  | some n =>
    let n ← expect "n" (parseAzNat n)
    if !usable then disagree "Malachite combined moduli it documents as unusable"
    expectEq "multi_crt" (AzNat.garner ms vs) n
  | none =>
    if usable then
      disagree s!"multi_crt: Malachite printed None, but Azurite computes {AzNat.garner ms vs}"
    else pure ()

/-! ### Arithmetic modulo a power of 2 -/

/-- `x op y ≡ z mod 2^k`. -/
def checkModPow2Op (op : String) (f : AzNat → AzNat → Nat → AzNat) (line : String) :
    Verdict := do
  let (lhs, rhs) ← match line.splitOn " ≡ " with
    | [lhs, rhs] => pure (lhs, rhs)
    | _ => fail s!"not an `x {op} y ≡ z mod 2^k` line"
  let (x, y) ← match lhs.splitOn s!" {op} " with
    | [x, y] => pure (x, y)
    | _ => fail s!"not an `x {op} y` left-hand side"
  let (z, k) ← match rhs.splitOn " mod 2^" with
    | [z, k] => pure (z, k)
    | _ => fail "not a `z mod 2^k` right-hand side"
  let x ← expect "x" (parseAzNat (stripRef x))
  let y ← expect "y" (parseAzNat (stripRef y))
  let z ← expect "z" (parseAzNat z)
  let k ← expect "k" (parseNat k)
  expectEq s!"{op} mod 2^k" (f x y k) z

def checkModPowerOf2Add : String → Verdict := checkModPow2Op "+" AzNat.addModPow2

def checkModPowerOf2Sub : String → Verdict := checkModPow2Op "-" AzNat.subModPow2

def checkModPowerOf2Mul : String → Verdict := checkModPow2Op "*" AzNat.mulDispatchModPow2

/-- `x.square() ≡ z mod 2^k`. -/
def checkModPowerOf2Square (line : String) : Verdict := do
  let (lhs, rhs) ← match line.splitOn " ≡ " with
    | [lhs, rhs] => pure (lhs, rhs)
    | _ => fail "not an `x.square() ≡ z mod 2^k` line"
  if !lhs.endsWith ".square()" then fail "not an `x.square()` left-hand side"
  let (z, k) ← match rhs.splitOn " mod 2^" with
    | [z, k] => pure (z, k)
    | _ => fail "not a `z mod 2^k` right-hand side"
  let x ← expect "x" (parseAzNat (stripRef (dropRightChars lhs 9)))
  let z ← expect "z" (parseAzNat z)
  let k ← expect "k" (parseNat k)
  expectEq "square mod 2^k" (AzNat.squareDispatchModPow2 x k) z

def checkModPowerOf2 : String → Verdict := checkMethodNat "mod_power_of_2" AzNat.modPow2

/-! ### Powers and roots -/

/-- `x.floor_sqrt() = s`. -/
def checkFloorSqrt (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.floor_sqrt() = s` line" (methodCall line "floor_sqrt")
  if !args.isEmpty then fail "floor_sqrt takes no arguments"
  let x ← expect "x" (parseAzNat x)
  let s ← expect "root" (parseAzNat res)
  expectEq "floor_sqrt" (AzNat.sqrt x) s

/-- `x.sqrt_rem() = (s, r)`. -/
def checkSqrtRem (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.sqrt_rem() = (s, r)` line" (methodCall line "sqrt_rem")
  if !args.isEmpty then fail "sqrt_rem takes no arguments"
  let x ← expect "x" (parseAzNat x)
  let (s, r) ← expect "(root, remainder)" (parseTuple2 res)
  let s ← expect "root" (parseAzNat s)
  let r ← expect "remainder" (parseAzNat r)
  let (as_, ar) := AzNat.sqrtRem x
  expectEq "sqrt_rem" s!"({as_}, {ar})" s!"({s}, {r})"

def checkFloorRoot : String → Verdict := checkMethodNat "floor_root" AzNat.rootInt

/-- `x.checked_root(k) = Some(r)` or `None`: `AzNat.checkedRoot` (= `kthRoot?`), `some` exactly
when `x` is a perfect `k`-th power. -/
def checkCheckedRoot (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.checked_root(k) = r` line" (methodCall line "checked_root")
  let k ← match args with
    | [k] => pure k
    | _ => fail "checked_root takes one argument"
  let x ← expect "x" (parseAzNat x)
  let k ← expect "k" (parseNat k)
  let res ← expect "result" (parseOption res)
  expectEq "checked_root" (optionString (AzNat.checkedRoot x k)) (optionString res)

/-- `x.ceiling_root(k) = r`: `AzNat.ceilingRoot`, the least `r` with `x ≤ r^k`. -/
def checkCeilingRoot : String → Verdict := checkMethodNat "ceiling_root" AzNat.ceilingRoot

/-- `x.root_rem(k) = (r, s)`, and the in-place demo's `(x).root_assign_rem(k) = (r, s)`, as the
ownership forms rewrite it: `AzNat.rootRem`, the floor root and the remainder `x - r^k`. -/
def checkRootRem (line : String) : Verdict := do
  let (x, args, res) ← match methodCall line "root_rem", methodCall line "root_assign_rem" with
    | some c, _ => pure c
    | _, some c => pure c
    | none, none => fail "not an `x.root_rem(k) = (r, s)` line"
  let k ← match args with
    | [k] => expect "k" (parseNat k)
    | _ => fail "root_rem takes one argument"
  let x ← expect "x" (parseAzNat x)
  let (r, rem) ← expect "(r, s)" (parseTuple2 res)
  let r ← expect "r" (parseAzNat r)
  let rem ← expect "s" (parseAzNat rem)
  let (er, es) := AzNat.rootRem x k
  expectEq "root_rem" s!"({er}, {es})" s!"({r}, {rem})"

/-- `factor(n) = p^e×q×...`: `AzNat.factor`, proven to give the primes of `n` in increasing order
with their exact multiplicities. Exponents of 1 are omitted, and `n = 1` prints as `1`. -/
def checkFactor (line : String) : Verdict := do
  let (args, res) ← expect "a `factor(n) = ...` line" (functionCall line "factor")
  let n ← match args with
    | [n] => expect "n" (parseAzNat n)
    | _ => fail "factor takes one argument"
  if n.size = 0 then fail "factor(0) is undefined"
  let shown := (AzNat.factor n).map fun (p, e) => if e = 1 then s!"{p}" else s!"{p}^{e}"
  let expected := if shown.isEmpty then "1" else "×".intercalate shown
  expectEq "factor" expected res

/-- `2^k = n`. -/
def checkPowerOf2 (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `2^k = n` line" (splitEquals line)
  if !lhs.startsWith "2^" then fail "not a `2^k` left-hand side"
  let k ← expect "k" (parseNat (dropChars lhs 2))
  let n ← expect "n" (parseAzNat rhs)
  expectEq "power_of_2" (AzNat.pow2 k) n

/-! ### Bits and predicates -/

/-- A predicate printed as `n<pos>` or `n<neg>`. -/
def checkPredicate (pos neg : String) (f : AzNat → Bool) (line : String) : Verdict := do
  let (n, expected) ←
    if line.endsWith neg then pure (dropRightChars line neg.length, false)
    else if line.endsWith pos then pure (dropRightChars line pos.length, true)
    else fail s!"not an `n{pos}` or `n{neg}` line"
  let n ← expect "n" (parseAzNat n)
  expectEq (trim pos) (f n) expected

def checkIsPowerOf2 : String → Verdict :=
  checkPredicate " is a power of 2" " is not a power of 2" AzNat.isPowerOfTwo

/-- The `even` and `odd` demos. -/
def checkParity (line : String) : Verdict :=
  if line.endsWith " even" then checkPredicate " is even" " is not even" AzNat.isEven line
  else checkPredicate " is odd" " is not odd" AzNat.isOdd line

/-- `n is divisible by 2^k` or `n is not divisible by 2^k`. -/
def checkDivisibleByPowerOf2 (line : String) : Verdict := do
  let (n, k, expected) ←
    match line.splitOn " is not divisible by 2^", line.splitOn " is divisible by 2^" with
    | [n, k], _ => pure (n, k, false)
    | _, [n, k] => pure (n, k, true)
    | _, _ => fail "not a divisible-by-2^k line"
  let n ← expect "n" (parseAzNat n)
  let k ← expect "k" (parseNat k)
  expectEq "divisible_by_power_of_2" (AzNat.isMultipleOfPow2 n k) expected

/-- `name(n) = result` with a natural argument. -/
def unaryFunction (line name : String) : Except Failure (AzNat × String) := do
  let (args, res) ← expect s!"a `{name}(n) = r` line" (functionCall line name)
  let n ← match args with
    | [n] => pure n
    | _ => fail s!"{name} takes one argument"
  let n ← expect "n" (parseAzNat n)
  pure (n, res)

def checkSignificantBits (line : String) : Verdict := do
  let (n, res) ← unaryFunction line "significant_bits"
  let bits ← expect "bits" (parseNat res)
  expectEq "significant_bits" (AzNat.size n) bits

/-- `x.to_factoradic_digits_asc() = [d, ...]` (or `_desc`), or
`Natural::from_factoradic_digits_asc([d, ...]) = Some(x)` or `None` (or `_desc`):
`AzNat.toFactoradicDigitsAsc`, `toFactoradicDigitsDesc`, `fromFactoradicDigitsAsc`, and
`fromFactoradicDigitsDesc`, the last two `none` exactly when a digit exceeds its bound. -/
def checkFactoradicDigits (line : String) : Verdict := do
  for (method, f) in [("to_factoradic_digits_asc", AzNat.toFactoradicDigitsAsc),
      ("to_factoradic_digits_desc", AzNat.toFactoradicDigitsDesc)] do
    if let some (x, [], res) := methodCall line method then
      let x ← expect "x" (parseAzNat x)
      return ← expectEq method (toString (f x)) res
  for (name, f) in [("Natural::from_factoradic_digits_asc", AzNat.fromFactoradicDigitsAsc),
      ("Natural::from_factoradic_digits_desc", AzNat.fromFactoradicDigitsDesc)] do
    if let some (_, res) := functionCall line name then
      -- the digit list is one argument, but contains commas, so take it from the line itself
      let lhs := (line.splitOn " = ").head!
      let inner := dropRightChars (dropChars lhs (name.length + 1)) 1
      let ds ← expect "[d, ...]" ((parseList inner).bind fun ss => ss.mapM String.toNat?)
      let computed := match f ds with
        | some x => s!"Some({x})"
        | none => "None"
      return ← expectEq name computed res
  fail "not a factoradic digits line"

/-- `n is (not) an integer`, `n is (not) a real number`, or `n is (not) a Gaussian integer`:
`AzNat.isInteger`, `isReal`, and `isGaussianInteger`, each true for every natural number. -/
def checkNumberKind (line : String) : Verdict := do
  let kinds : List (String × (AzNat → Bool)) :=
    [("an integer", AzNat.isInteger), ("a real number", AzNat.isReal),
      ("a Gaussian integer", AzNat.isGaussianInteger)]
  for (kind, f) in kinds do
    for (phrase, printed) in [(s!" is not {kind}", false), (s!" is {kind}", true)] do
      if let [n, ""] := line.splitOn phrase then
        let n ← expect "n" (parseAzNat n)
        return ← expectEq s!"is {kind}" (f n) printed
  fail "not an `n is (not) an integer`, `… a real number`, or `… a Gaussian integer` line"

/-- `n.integer_mantissa_and_exponent() = (m, e)`, `n.integer_mantissa() = m`, or
`n.integer_exponent() = e`, for a positive `n` (Malachite panics at 0, where Azurite gives `none`):
`AzNat.integerMantissaAndExponent`, `integerMantissa`, and `integerExponent`, with `e` the number
of trailing zero bits and `m = n >>> e`. -/
def checkIntegerMantissaAndExponent (line : String) : Verdict := do
  if let some (n, [], res) := methodCall line "integer_mantissa_and_exponent" then
    let n ← expect "n" (parseAzNat n)
    let some (m, e) := n.integerMantissaAndExponent | fail "Azurite gives none, for n = 0"
    expectEq "integer_mantissa_and_exponent" s!"({m}, {e})" res
  else if let some (n, [], res) := methodCall line "integer_mantissa" then
    let n ← expect "n" (parseAzNat n)
    let some m := n.integerMantissa | fail "Azurite gives none, for n = 0"
    expectEq "integer_mantissa" (toString m) res
  else if let some (n, [], res) := methodCall line "integer_exponent" then
    let n ← expect "n" (parseAzNat n)
    let some e := n.integerExponent | fail "Azurite gives none, for n = 0"
    expectEq "integer_exponent" (toString e) res
  else fail "not an integer mantissa or exponent line"

def checkTrailingZeros (line : String) : Verdict := do
  let (n, res) ← unaryFunction line "trailing_zeros"
  let zeros ← expect "zeros" (parseOption res)
  let zeros ← match zeros with
    | some z => expect "zeros" ((parseNat z).map some)
    | none => pure none
  expectEq "trailing_zeros" (optionString (AzNat.trailingZeros n)) (optionString zeros)

/-- `Natural::low_mask(k) = n`. -/
def checkLowMask (line : String) : Verdict := do
  let (args, res) ← expect "a `Natural::low_mask(k) = n` line"
    (functionCall line "Natural::low_mask")
  let k ← match args with
    | [k] => pure k
    | _ => fail "low_mask takes one argument"
  let k ← expect "k" (parseNat k)
  let n ← expect "n" (parseAzNat res)
  expectEq "low_mask" (AzNat.lowMask k) n

/-! ### Shifts -/

/-- `x << s = z` or `x >> s = z` for a primitive shift count `s`, the left operand possibly
printed as `&x`; a negative count reverses the direction, and a right shift floors. -/
def checkNatShift (op : String) (left : Bool) (line : String) : Verdict := do
  let (x, s, z) ← expect s!"an `x {op} s = z` line" (binaryOp line op)
  let x ← expect "x" (parseAzNat x)
  let s ← expect "shift" (parseInt s)
  let z ← expect "z" (parseAzNat z)
  let shifted := if left then AzNat.shiftLeftInt x s else AzNat.shiftRightInt x s
  expectEq op shifted z

def checkShl : String → Verdict := checkNatShift "<<" true

def checkShr : String → Verdict := checkNatShift ">>" false

/-! ### Bit access -/

/-- `n.get_bit(i) = b`. -/
def checkGetBit (line : String) : Verdict := do
  let (n, args, res) ← expect "an `n.get_bit(i) = b` line" (methodCall line "get_bit")
  let i ← match args with
    | [i] => expect "index" (parseNat i)
    | _ => fail "get_bit takes one argument"
  let n ← expect "n" (parseAzNat n)
  let b ← expect "bit" (parseBool res)
  expectEq "get_bit" (AzNat.testBit n i) b

/-- `x := n; x.op(i); x = m`, for an in-place single-bit operation. -/
def checkBitUpdate (method : String) (f : AzNat → Nat → AzNat) (line : String) : Verdict := do
  let (n, call, m) ← match line.splitOn "; " with
    | [n, call, m] => pure (n, call, m)
    | _ => fail s!"not an `x := n; x.{method}(i); x = m` line"
  if !(n.startsWith "x := " && m.startsWith "x = ") then fail "not an `x := n … x = m` line"
  if !(call.startsWith s!"x.{method}(" && call.endsWith ")") then fail s!"not a {method} call"
  let i ← expect "index" (parseNat (dropRightChars (dropChars call (method.length + 3)) 1))
  let n ← expect "n" (parseAzNat (dropChars n 5))
  let m ← expect "m" (parseAzNat (dropChars m 4))
  expectEq method (f n i) m

def checkSetBit : String → Verdict := checkBitUpdate "set_bit" AzNat.setBit

def checkClearBit : String → Verdict := checkBitUpdate "clear_bit" AzNat.clearBit

/-- `x := n; x.flip_bit(i); x = m`: `AzNat.flipBit`. -/
def checkFlipBit : String → Verdict := checkBitUpdate "flip_bit" AzNat.flipBit

/-- `x := n; x.assign_bit(i, b); x = m`: `AzNat.assignBit`, which sets bit `i` to `b`. -/
def checkAssignBit (line : String) : Verdict := do
  let (n, call, m) ← match line.splitOn "; " with
    | [n, call, m] => pure (n, call, m)
    | _ => fail "not an `x := n; x.assign_bit(i, b); x = m` line"
  if !(n.startsWith "x := " && m.startsWith "x = ") then fail "not an `x := n … x = m` line"
  if !(call.startsWith "x.assign_bit(" && call.endsWith ")") then fail "not an assign_bit call"
  let (i, b) ← match (dropRightChars (dropChars call 13) 1).splitOn ", " with
    | [i, "true"] => pure (i, true)
    | [i, "false"] => pure (i, false)
    | _ => fail "assign_bit takes an index and a bool"
  let i ← expect "index" (parseNat i)
  let n ← expect "n" (parseAzNat (dropChars n 5))
  let m ← expect "m" (parseAzNat (dropChars m 4))
  expectEq "assign_bit" (AzNat.assignBit n i b) m

/-- `n.get_bits(start, end) = m` (also `get_bits_owned`): the bits in `[start, end)`. -/
def checkGetBits (line : String) : Verdict := do
  let (n, args, res) ← expect "an `n.get_bits(start, end) = m` line"
    ((methodCall line "get_bits").orElse fun _ => methodCall line "get_bits_owned")
  let (i, j) ← match args with
    | [i, j] => pure (i, j)
    | _ => fail "get_bits takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let i ← expect "start" (parseNat i)
  let j ← expect "end" (parseNat j)
  let m ← expect "m" (parseAzNat res)
  expectEq "get_bits" (AzNat.getBits n i j) m

/-- `n := a; n.assign_bits(start, end, &bits); n = m`: `AzNat.assignBits`, which replaces bits
`[start, end)` of `a` with the low bits of `bits`. Malachite panics when `start > end`, so lines
only ever have `start ≤ end`. -/
def checkAssignBits (line : String) : Verdict := do
  let (a, call, m) ← match line.splitOn "; " with
    | [a, call, m] => pure (a, call, m)
    | _ => fail "not an `n := a; n.assign_bits(start, end, &bits); n = m` line"
  if !(a.startsWith "n := " && m.startsWith "n = ") then fail "not an `n := a … n = m` line"
  if !(call.startsWith "n.assign_bits(" && call.endsWith ")") then fail "not an assign_bits call"
  let (i, j, bits) ← match (dropRightChars (dropChars call 14) 1).splitOn ", " with
    | [i, j, bits] => pure (i, j, bits)
    | _ => fail "assign_bits takes three arguments"
  let i ← expect "start" (parseNat i)
  let j ← expect "end" (parseNat j)
  if j < i then fail "start > end"
  let bits ← expect "bits" (parseAzNat (stripRef bits))
  let a ← expect "a" (parseAzNat (dropChars a 5))
  let m ← expect "m" (parseAzNat (dropChars m 4))
  expectEq "assign_bits" (AzNat.assignBits a i j bits) m

/-- `to_bits_asc(n) = [b, ...]` or `to_bits_desc(n) = [b, ...]`: `AzNat.toBitsAsc` and
`toBitsDesc`, with no trailing (or leading) `false`. -/
def checkToBits (line : String) : Verdict := do
  for (name, f) in [("to_bits_asc", AzNat.toBitsAsc), ("to_bits_desc", AzNat.toBitsDesc)] do
    if let some ([n], res) := functionCall line name then
      let n ← expect "n" (parseAzNat n)
      return ← expectEq name (toString (f n)) res
  fail "not a `to_bits_asc(n) = …` or `to_bits_desc(n) = …` line"

/-- Malachite's `BitIterable`: `bits(n) = [b, …]`, `bits(n).rev() = [b, …]`, and
`bits(n).size_hint() = (k, Some(k))`, by `AzNat.toBitsAsc`, `toBitsDesc`, and `size`. -/
def checkBits (line : String) : Verdict := do
  let some (lhs, rhs) := splitEquals line | fail "not an equation"
  if !lhs.startsWith "bits(" then fail "not a `bits(n)` line"
  let (arg, suffix) ← match (dropChars lhs "bits(".length).splitOn ")." with
    | [a, s] => pure (a, s)
    | [a] => if a.endsWith ")" then pure (dropRightChars a 1, "") else fail "unbalanced call"
    | _ => fail "unexpected call shape"
  let n ← expect "n" (parseAzNat arg)
  match suffix with
  | "" => expectEq "bits" (toString n.toBitsAsc) (trim rhs)
  | "rev()" => expectEq "bits().rev()" (toString n.toBitsDesc) (trim rhs)
  | "size_hint()" => expectEq "bits().size_hint()" s!"({n.size}, Some({n.size}))" (trim rhs)
  | _ => fail s!"unknown method {suffix}"

/-- `from_bits_asc([b, ...]) = n` or `from_bits_desc([b, ...]) = n`: `AzNat.fromBitsAsc` and
`fromBitsDesc`, which accept trailing (or leading) `false`s. -/
def checkFromBits (line : String) : Verdict := do
  for (name, f) in [("from_bits_asc", AzNat.fromBitsAsc), ("from_bits_desc", AzNat.fromBitsDesc)] do
    if let some (_, res) := functionCall line name then
      -- the bit list is one argument, but contains commas, so take it from the line itself
      let lhs := (line.splitOn " = ").head!
      let inner := dropRightChars (dropChars lhs (name.length + 1)) 1
      let bs ← expect "[b, ...]" ((parseList inner).bind fun ss => ss.mapM parseBool)
      let n ← expect "n" (parseAzNat res)
      return ← expectEq name (f bs) n
  fail "not a `from_bits_asc([…]) = n` or `from_bits_desc([…]) = n` line"

/-- `index_of_next_true_bit(n, i) = Some(k)` (or `None`) and `index_of_next_false_bit(n, i) =
Some(k)`: `AzNat.indexOfNextTrueBit` and `indexOfNextFalseBit`. A natural number always has a
next false bit, so Azurite's `indexOfNextFalseBit` returns a plain `Nat`, and Malachite's `None`
never occurs for it. -/
def checkBitScan (line : String) : Verdict := do
  let printOpt : Option Nat → String
    | some k => s!"Some({k})"
    | none => "None"
  let scans : List (String × (AzNat → Nat → Option Nat)) :=
    [("index_of_next_true_bit", AzNat.indexOfNextTrueBit),
      ("index_of_next_false_bit", fun n i => some (AzNat.indexOfNextFalseBit n i))]
  for (name, f) in scans do
    if let some ([n, i], res) := functionCall line name then
      let n ← expect "n" (parseAzNat n)
      let i ← expect "i" (parseNat i)
      return ← expectEq name (printOpt (f n i)) res
  fail "not an `index_of_next_true_bit(n, i) = …` or `index_of_next_false_bit(n, i) = …` line"

/-- `count_ones(n) = k`: `AzNat.countOnes`, the number of set bits. -/
def checkCountOnes (line : String) : Verdict := do
  let ([n], res) ← expect "a `count_ones(n) = k` line" (functionCall line "count_ones")
    | fail "count_ones takes one argument"
  let n ← expect "n" (parseAzNat n)
  let k ← expect "k" (parseNat res)
  expectEq "count_ones" (AzNat.countOnes n) k

/-- `hamming_distance(a, b) = k`: `AzNat.hammingDistance`, the number of bit positions where `a`
and `b` differ. -/
def checkHammingDistance (line : String) : Verdict := do
  let ([a, b], res) ← expect "a `hamming_distance(a, b) = k` line"
      (functionCall line "hamming_distance")
    | fail "hamming_distance takes two arguments"
  let a ← expect "a" (parseAzNat a)
  let b ← expect "b" (parseAzNat b)
  let k ← expect "k" (parseNat res)
  expectEq "hamming_distance" (AzNat.hammingDistance a b) k

/-- `(n).remove_power(f) = (q, k)` or `x := n; x.remove_power_assign(&f) = k; x = q`:
`AzNat.removePower`, which gives `some (q, k)` with `f^k` the largest power of `f` dividing `n`.
Malachite panics for `f ≤ 1`, where Azurite returns `none`, so lines only have `f ≥ 2`. -/
def checkRemovePower (line : String) : Verdict := do
  let removePower (n f : AzNat) : Except Failure (AzNat × Nat) :=
    match AzNat.removePower n f with
    | some r => pure r
    | none => disagree s!"removePower {n} {f} is none, but Malachite printed a result"
  if let some (n, [f], res) := methodCall line "remove_power" then
    let n ← expect "n" (parseAzNat n)
    let f ← expect "f" (parseAzNat f)
    let (q, k) ← removePower n f
    return ← expectEq "remove_power" s!"({q}, {k})" res
  match line.splitOn "; " with
  | [n, call, q] =>
    if !(n.startsWith "x := " && q.startsWith "x = ") then fail "not an `x := n … x = q` line"
    let (f, k) ← match call.splitOn ") = " with
      | [lhs, k] =>
        if lhs.startsWith "x.remove_power_assign(" then pure (dropChars lhs 22, k)
        else fail "not a remove_power_assign call"
      | _ => fail "not a remove_power_assign call"
    let n ← expect "n" (parseAzNat (dropChars n 5))
    let f ← expect "f" (parseAzNat (stripRef f))
    let k ← expect "k" (parseNat k)
    let q ← expect "q" (parseAzNat (dropChars q 4))
    let (q', k') ← removePower n f
    expectEq "remove_power_assign" (q', k') (q, k)
  | _ => fail "not a remove_power or remove_power_assign line"

/-! ### Limbs and digits -/

/-- `limbs(n) = [l, …]`, least significant first. -/
def checkLimbs (line : String) : Verdict := do
  let (n, res) ← unaryFunction line "limbs"
  let limbs ← expect "limbs" (parseList res >>= parseLimbs)
  expectEq "limbs" n.limbs limbs

/-- `from_limbs_asc([l, …]) = n`. -/
def checkFromLimbsAsc (line : String) : Verdict := do
  let (args, res) ← expect "a `from_limbs_asc(ls) = n` line" (functionCall line "from_limbs_asc")
  let ls ← match args with
    | [ls] => pure ls
    | _ => fail "from_limbs_asc takes one argument"
  let ls ← expect "limbs" (parseList ls >>= parseLimbs)
  let n ← expect "n" (parseAzNat res)
  expectEq "from_limbs_asc" (AzNat.ofLimbs ls) n

/-- `to_digits_asc(n, b) = [d, …]`, least significant first, for a base below `2^64`. -/
def checkToDigitsAsc (line : String) : Verdict := do
  let (args, res) ← expect "a `to_digits_asc(n, b) = ds` line" (functionCall line "to_digits_asc")
  let (n, b) ← match args with
    | [n, b] => pure (n, b)
    | _ => fail "to_digits_asc takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let b ← expect "base" (parseNat b)
  if b < 2 || b ≥ 2 ^ 64 then fail "the base is outside [2, 2^64)"
  let ds ← expect "digits" (parseList res >>= parseLimbs)
  expectEq "to_digits_asc" (AzNat.limbDigits (UInt64.ofNat b) n) ds

/-! ### Strings -/

/-- Malachite's `from_string_base` (`AzNat.fromStringBase`), with a `Nat` base. -/
def malachiteParseBase (base : Nat) (s : String) : Option AzNat :=
  if base ≤ 62 then AzNat.fromStringBase (UInt64.ofNat base) s else none

/-- Malachite's `to_string_base` (`AzNat.toStringBase`), with a `Nat` base. -/
def malachiteToStringBase (base : Nat) (n : AzNat) : String :=
  n.toStringBase (UInt64.ofNat base)

/-- The result of a parsing demo: `Some(n)`/`None` (`from_string_base`), `Ok(n)`/`Err(())`
(`from_str`), or a bare `n` from the `_targeted` demos, whose inputs always parse. -/
def parsedNatural (rhs : String) : Except Failure (Option AzNat) := do
  let res ← match parseOption rhs, parseResult rhs with
    | some r, _ => pure r
    | _, some r => pure r
    | none, none => pure (some rhs)
  match res with
  | some n => expect "n" ((parseAzNat n).map some)
  | none => pure none

/-- `Natural::from_string_base(b, s) = Some(n)` or `None`. The string is printed bare, so it is
everything after the first comma; it never contains ` = `. -/
def checkFromStringBase (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `Natural::from_string_base(b, s) = r` line" (splitEquals line)
  let prefix_ := "Natural::from_string_base("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a from_string_base call"
  let inner := dropRightChars (dropChars lhs prefix_.length) 1
  let (b, s) ← match inner.splitOn ", " with
    | b :: rest@(_ :: _) => pure (b, ", ".intercalate rest)
    | _ => fail "from_string_base takes two arguments"
  let b ← expect "base" (parseNat b)
  let res ← parsedNatural rhs
  expectEq "from_string_base" (optionString (malachiteParseBase b s)) (optionString res)

/-- `Natural::from_str(s) = Ok(n)` or `Err(())`: `from_string_base` in base 10. -/
def checkFromStr (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `Natural::from_str(s) = r` line" (splitEquals line)
  let prefix_ := "Natural::from_str("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a from_str call"
  let s := dropRightChars (dropChars lhs prefix_.length) 1
  let res ← parsedNatural rhs
  expectEq "from_str" (resultString (malachiteParseBase 10 s)) (resultString res)

/-- `n.to_string_base(b) = s`, for any base up to 62. -/
def checkToStringBase (line : String) : Verdict := do
  let (n, args, res) ← expect "an `n.to_string_base(b) = s` line"
    (methodCall line "to_string_base")
  let b ← match args with
    | [b] => pure b
    | _ => fail "to_string_base takes one argument"
  let n ← expect "n" (parseAzNat n)
  let b ← expect "base" (parseNat b)
  if b < 2 || b > 62 then fail "the base is outside [2, 62]"
  expectEq "to_string_base" (malachiteToStringBase b n) res

/-! ### Factorization -/

def checkIsSquare : String → Verdict :=
  checkPredicate " is a perfect square" " is not a perfect square" AzNat.isSquare

/-- `n is a perfect power` or `n is not a perfect power`: some exponent greater than 1. -/
def checkIsPower : String → Verdict :=
  checkPredicate " is a perfect power" " is not a perfect power" AzNat.isPerfectPower

/-- `x.express_as_power() = Some((r, k))` or `None`, compared exactly with the proven
`expressAsPower`: both give the largest exponent, and `(x, 2)` for `x ≤ 1`. -/
def checkExpressAsPower (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.express_as_power() = r` line"
    (methodCall line "express_as_power")
  if !args.isEmpty then fail "express_as_power takes no arguments"
  let x ← expect "x" (parseAzNat x)
  let res ← expect "result" (parseOption res)
  match AzNat.expressAsPower x, res with
  | none, none => .ok ()
  | none, some pair => disagree s!"Azurite computed none, Malachite printed Some({pair})"
  | some (r', k'), none => disagree s!"Azurite computed ({r'}, {k'}), Malachite printed None"
  | some (r', k'), some pair =>
    let (r, k) ← expect "(root, exponent)" (parseTuple2 pair)
    let r ← expect "root" (parseAzNat r)
    let k ← expect "exponent" (parseNat k)
    expectEq "root" r' r
    expectEq "exponent" k' k

/-- `n is prime` or `n is not prime`, decided by the proven `isPrime`. -/
def checkIsPrime : String → Verdict :=
  checkPredicate " is prime" " is not prime" AzNat.isPrime

/-- `n is proven prime` or `n is proven composite`, the output of a primality proof such as
APR-CL, decided by the proven `isPrime`. -/
def checkIsPrimeProven : String → Verdict :=
  checkPredicate " is proven prime" " is proven composite" AzNat.isPrime

/-- `n is a probable prime` or `n is not a probable prime`, decided by `isProbablePrime`, which
has Malachite's Baillie–PSW definition (`isProbablePrime_of_prime`, `isProbablePrime_mid`,
`isProbablePrime_large`). -/
def checkIsProbablePrime : String → Verdict :=
  checkPredicate " is a probable prime" " is not a probable prime" AzNat.isProbablePrime

/-- `primes_less_than(n) = [p, …]` or `primes_less_than_or_equal_to(n) = [p, …]`, compared with
`primesLessThan` / `primesLessThanOrEqualTo` (proven to be the primes in range, increasing). -/
def checkPrimesLessThan (line : String) : Verdict := do
  let (inclusive, call) ←
    match functionCall line "primes_less_than",
        functionCall line "primes_less_than_or_equal_to" with
    | some c, _ => pure (false, c)
    | _, some c => pure (true, c)
    | _, _ => fail "not a primes_less_than line"
  let (args, res) := call
  let n ← match args with
    | [n] => expect "n" (parseNat n)
    | _ => fail "primes_less_than takes one argument"
  let ps ← expect "primes" (parseList res >>= parseAzNats)
  let computed := if inclusive then AzNat.primesLessThanOrEqualTo (AzNat.ofNat n)
    else AzNat.primesLessThan (AzNat.ofNat n)
  expectEq "primes_less_than" (toString computed) (toString ps)

/-- `x.method() = y`, with no arguments and a natural result. -/
def checkNullaryMethod (method : String) (f : AzNat → AzNat) (line : String) : Verdict := do
  let (x, args, res) ← expect s!"an `x.{method}() = y` line" (methodCall line method)
  unless args.isEmpty || args == [""] do fail s!"{method} takes no arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "result" (parseAzNat res)
  expectEq method (f x) y

/-- `n.next_prime() = p`: `AzNat.nextPrime`, proven to be the least prime `> n`. -/
def checkNextPrime : String → Verdict := checkNullaryMethod "next_prime" AzNat.nextPrime

/-- `n.next_probable_prime() = p`: `AzNat.nextProbablePrime`, proven to be the least `m > n`
with `isProbablePrime m`. -/
def checkNextProbablePrime : String → Verdict :=
  checkNullaryMethod "next_probable_prime" AzNat.nextProbablePrime

/-- `primes().take(n) = [p, …]`: the first `n` outputs of the stream `AzNat.exhaustivePrimes`,
proven to be the first `n` primes. -/
def checkPrimesTake (line : String) : Verdict := do
  let (args, res) ← expect "a `primes().take(n) = [p, …]` line" (functionCall line "primes().take")
  let n ← match args with
    | [n] => expect "n" (parseNat n)
    | _ => fail "take takes one argument"
  let ps ← expect "primes" (parseList res >>= parseAzNats)
  expectEq "primes().take" (toString (AzNat.exhaustivePrimes.take n)) (toString ps)

/-- `sum_of_squares_count(n, k) = r`: `AzNat.sumOfSquaresCount`, proven to count the
`x ∈ ℤ^k` with `x₁² + ⋯ + x_k² = n`. -/
def checkSumOfSquaresCount (line : String) : Verdict := do
  let (args, res) ← expect "a `sum_of_squares_count(n, k) = r` line"
    (functionCall line "sum_of_squares_count")
  let (n, k) ← match args with
    | [n, k] => pure (n, k)
    | _ => fail "sum_of_squares_count takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let k ← expect "k" (parseNat k)
  let r ← expect "result" (parseAzNat res)
  expectEq "sum_of_squares_count" (AzNat.sumOfSquaresCount n k) r

/-! ### Digits in any base -/

/-- `to_digits_asc(n, b) = [d, …]` or `to_digits_desc(n, b) = [d, …]`, for a primitive or a natural
base and digits of the same type. -/
def checkToDigits (line : String) : Verdict := do
  let (desc, call) ←
    match functionCall line "to_digits_asc", functionCall line "to_digits_desc" with
    | some c, _ => pure (false, c)
    | _, some c => pure (true, c)
    | _, _ => fail "not a to_digits line"
  let (args, res) := call
  let (n, b) ← match args with
    | [n, b] => pure (n, b)
    | _ => fail "to_digits takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let b ← expect "base" (parseAzNat b)
  if AzNat.compare b 2 == .lt then fail "the base is below 2"
  let ds ← expect "digits" (parseList res >>= parseAzNats)
  let computed := if desc then AzNat.toDigitsDesc b n else AzNat.toDigitsAsc b n
  expectEq "to_digits" (toString computed) (toString ds)

/-- `Natural::from_digits_asc(b, &[d, …]) = Some(n)` or `None` (or a bare `n` from a targeted
demo), and the same for `from_digits_desc`. -/
def checkFromDigits (line : String) : Verdict := do
  let (desc, call) ←
    match functionCall line "Natural::from_digits_asc",
        functionCall line "Natural::from_digits_desc" with
    | some c, _ => pure (false, c)
    | _, some c => pure (true, c)
    | _, _ => fail "not a from_digits line"
  let (args, res) := call
  let (b, ds) ← match args with
    | [b, ds] => pure (b, ds)
    | _ => fail "from_digits takes two arguments"
  let b ← expect "base" (parseAzNat b)
  if AzNat.compare b 2 == .lt then fail "the base is below 2"
  let ds ← expect "digits" (parseList ds >>= parseAzNats)
  let printed ← parsedNatural res
  let computed := if desc then AzNat.ofDigitsDesc b ds else AzNat.ofDigitsAsc b ds
  expectEq "from_digits" (optionString computed) (optionString printed)

/-- `n.to_power_of_2_digits_asc(k) = [d, …]` or `n.to_power_of_2_digits_desc(k) = [d, …]`. -/
def checkToPowerOf2Digits (line : String) : Verdict := do
  let (desc, call) ← match methodCall line "to_power_of_2_digits_asc",
      methodCall line "to_power_of_2_digits_desc" with
    | some c, _ => pure (false, c)
    | _, some c => pure (true, c)
    | _, _ => fail "not a to_power_of_2_digits line"
  let (n, args, res) := call
  let k ← match args with
    | [k] => expect "log base" (parseNat k)
    | _ => fail "to_power_of_2_digits takes one argument"
  if k == 0 then fail "the log base is zero"
  let n ← expect "n" (parseAzNat n)
  let ds ← expect "digits" (parseList res >>= parseAzNats)
  let computed := if desc then AzNat.toPowerOf2DigitsDesc k n else AzNat.toPowerOf2DigitsAsc k n
  expectEq "to_power_of_2_digits" (toString computed) (toString ds)

/-- Malachite's `PowerOf2DigitIterable`, for primitive or natural digits:
`power_of_2_digits(n, k) = [d, …]`, `….rev() = [d, …]`, `….size_hint() = (m, Some(m))`, and
`….get_digit(i) = d`. The iteration is checked by `toPowerOf2DigitsAsc`, and `get_digit` by
`getDigitPow2`, which is 0 past the last digit, as `get_digit` is. -/
def checkPowerOf2DigitIterable (line : String) : Verdict := do
  let some (lhs, rhs) := splitEquals line | fail "not an equation"
  if !lhs.startsWith "power_of_2_digits(" then fail "not a power_of_2_digits line"
  let inner := dropChars lhs "power_of_2_digits(".length
  let (args, suffix) ← match inner.splitOn ")." with
    | [a, s] => pure (a, s)
    | [a] => if a.endsWith ")" then pure (dropRightChars a 1, "") else fail "unbalanced call"
    | _ => fail "unexpected call shape"
  let (n, k) ← match splitArgs args with
    | [n, k] => pure (← expect "n" (parseAzNat n), ← expect "log base" (parseNat k))
    | _ => fail "power_of_2_digits takes two arguments"
  if k == 0 then fail "the log base is zero"
  let ds := AzNat.toPowerOf2DigitsAsc k n
  if suffix == "" || suffix == "rev()" then
    let printed ← expect "digits" (parseList rhs >>= parseAzNats)
    let computed := if suffix == "" then ds else ds.reverse
    expectEq "power_of_2_digits" (toString computed) (toString printed)
  else if suffix == "size_hint()" then
    expectEq "size_hint" s!"({ds.length}, Some({ds.length}))" (trim rhs)
  else if suffix.startsWith "get_digit(" && suffix.endsWith ")" then
    let i ← expect "index" (parseNat (dropRightChars (dropChars suffix "get_digit(".length) 1))
    let d ← expect "digit" (parseAzNat rhs)
    expectEq "get_digit" (AzNat.getDigitPow2 k i n) d
  else fail s!"unknown method {suffix}"

/-- `Natural::from_power_of_2_digits_asc(k, [d, …]) = Some(n)` or `None` (or a bare `n`), and
the `_desc` form; the natural-digit demo prints `Natural.` for `Natural::`. -/
def checkFromPowerOf2Digits (line : String) : Verdict := do
  let line := if line.startsWith "Natural.from_" then "Natural::" ++ dropChars line 8 else line
  let (desc, call) ←
    match functionCall line "Natural::from_power_of_2_digits_asc",
        functionCall line "Natural::from_power_of_2_digits_desc" with
    | some c, _ => pure (false, c)
    | _, some c => pure (true, c)
    | _, _ => fail "not a from_power_of_2_digits line"
  let (args, res) := call
  let (k, ds) ← match args with
    | [k, ds] => pure (k, ds)
    | _ => fail "from_power_of_2_digits takes two arguments"
  let k ← expect "log base" (parseNat k)
  if k == 0 then fail "the log base is zero"
  let ds ← expect "digits" (parseList ds >>= parseAzNats)
  let printed ← parsedNatural res
  let computed :=
    if desc then AzNat.ofPowerOf2DigitsDesc k ds else AzNat.ofPowerOf2DigitsAsc k ds
  expectEq "from_power_of_2_digits" (optionString computed) (optionString printed)

/-! ### Comparison -/

/-- `x < y`, `x = y`, or `x > y`. -/
def checkCmp (line : String) : Verdict := do
  let (x, y, o) ← match line.splitOn " < ", line.splitOn " > ", line.splitOn " = " with
    | [x, y], _, _ => pure (x, y, Ordering.lt)
    | _, [x, y], _ => pure (x, y, Ordering.gt)
    | _, _, [x, y] => pure (x, y, Ordering.eq)
    | _, _, _ => fail "not a comparison line"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  expectEq "cmp" (orderingName (AzNat.compare x y)) (orderingName o)

/-- `cmp_normalized(x, y) = o`. -/
def checkCmpNormalized (line : String) : Verdict := do
  let (args, res) ← expect "a `cmp_normalized(x, y) = o` line"
    (functionCall line "cmp_normalized")
  let (x, y) ← match args with
    | [x, y] => pure (x, y)
    | _ => fail "cmp_normalized takes two arguments"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let o ← expect "ordering" (parseOrdering res)
  expectEq "cmp_normalized" (orderingName (AzNat.normalizedCompare x y)) (orderingName o)

/-- `x.cmp_double(&y) = o`, comparing `x` with `2 y`. -/
def checkCmpDouble (line : String) : Verdict := do
  let (x, args, res) ← expect "a `x.cmp_double(&y) = o` line" (methodCall line "cmp_double")
  let y ← match args with
    | [y] => pure (stripRef y)
    | _ => fail "cmp_double takes one argument"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  let o ← expect "ordering" (parseOrdering res)
  expectEq "cmp_double" (orderingName (AzNat.cmpDouble x y)) (orderingName o)

/-- `Natural::cmp_product(&a, &b, &c) = o`, for Malachite's `OrdProduct::cmp_product`, which
compares `a · b` with `c`. -/
def checkCmpProduct (line : String) : Verdict := do
  let (args, res) ← expect "a `Natural::cmp_product(&a, &b, &c) = o` line"
    (functionCall line "Natural::cmp_product")
  let (a, b, c) ← match args with
    | [a, b, c] => pure (a, b, c)
    | _ => fail "cmp_product takes three arguments"
  let a ← expect "a" (parseAzNat a)
  let b ← expect "b" (parseAzNat b)
  let c ← expect "c" (parseAzNat c)
  let o ← expect "ordering" (parseOrdering res)
  expectEq "cmp_product" (orderingName (AzNat.compareProduct a b c)) (orderingName o)

/-- `Natural::cmp_products(&a, &b, &c, &d) = o`, for Malachite's `OrdProducts::cmp_products`,
which compares `a · b` with `c · d`. -/
def checkCmpProducts (line : String) : Verdict := do
  let (args, res) ← expect "a `Natural::cmp_products(&a, &b, &c, &d) = o` line"
    (functionCall line "Natural::cmp_products")
  let (a, b, c, d) ← match args with
    | [a, b, c, d] => pure (a, b, c, d)
    | _ => fail "cmp_products takes four arguments"
  let a ← expect "a" (parseAzNat a)
  let b ← expect "b" (parseAzNat b)
  let c ← expect "c" (parseAzNat c)
  let d ← expect "d" (parseAzNat d)
  let o ← expect "ordering" (parseOrdering res)
  expectEq "cmp_products" (orderingName (AzNat.compareProducts a b c d)) (orderingName o)

/-! ### Conversion -/

/-- `Natural::from(u) = n`, for an unsigned machine integer. -/
def checkFromUnsigned (line : String) : Verdict := do
  let (args, res) ← expect "a `Natural::from(u) = n` line" (functionCall line "Natural::from")
  let u ← match args with
    | [u] => pure u
    | _ => fail "Natural::from takes one argument"
  let u ← expect "u" (parseNat u)
  if u ≥ 2 ^ 64 then fail "the input does not fit in a limb"
  let n ← expect "n" (parseAzNat res)
  expectEq "from" (UInt64.ofNat u).toAzNat n

/-- `Natural::from(b) = n`, for a `bool` `b`: `Bool.toAzNat`, 1 for `true` and 0 for `false`. -/
def checkFromBool (line : String) : Verdict := do
  let (args, res) ← expect "a `Natural::from(b) = n` line" (functionCall line "Natural::from")
  let b ← match args with
    | ["true"] => pure true
    | ["false"] => pure false
    | _ => fail "Natural::from takes one bool argument"
  let n ← expect "n" (parseAzNat res)
  expectEq "from" (Bool.toAzNat b) n

/-- `Natural::saturating_from(i) = n`, for a signed machine integer; a negative input gives 0. -/
def checkSaturatingFromSigned (line : String) : Verdict := do
  let (args, res) ← expect "a `Natural::saturating_from(i) = n` line"
    (functionCall line "Natural::saturating_from")
  let i ← match args with
    | [i] => pure i
    | _ => fail "Natural::saturating_from takes one argument"
  let i ← expect "i" (parseInt i)
  if i < -(2 ^ 63) || i ≥ 2 ^ 63 then fail "the input does not fit in an Int64"
  let n ← expect "n" (parseAzNat res)
  expectEq "saturating_from" (Int64.ofInt i).toAzNatClampNeg n

/-- `Natural::try_from(i) = Ok(n)` or `Err(NaturalFromSignedError)`, for a signed machine integer
`i`: `Int64.toAzNat?`, which is `none` exactly for a negative `i`. -/
def checkTryFromSigned (line : String) : Verdict := do
  let (args, res) ← expect "a `Natural::try_from(i) = Ok(n)` line"
    (functionCall line "Natural::try_from")
  let i ← match args with
    | [i] => pure i
    | _ => fail "Natural::try_from takes one argument"
  let i ← expect "i" (parseInt i)
  if i < -(2 ^ 63) || i ≥ 2 ^ 63 then fail "the input does not fit in an Int64"
  let printed ← if res == "Err(NaturalFromSignedError)" then pure none
    else if res.startsWith "Ok(" && res.endsWith ")" then
      some <$> expect "n" (parseAzNat (dropRightChars (res.drop 3).toString 1))
    else fail "expected `Ok(n)` or `Err(NaturalFromSignedError)`"
  expectEq "try_from" ((Int64.ofInt i).toAzNat?.map toString) (printed.map toString)

/-- `i is convertible to a Natural` or `i is not convertible to a Natural`, for a signed machine
integer `i`: `Int64.convertibleToAzNat`. -/
def checkConvertibleFromSigned (line : String) : Verdict := do
  let (i, printed) ← match line.splitOn " is not convertible to a Natural",
      line.splitOn " is convertible to a Natural" with
    | [i, ""], _ => pure (i, false)
    | _, [i, ""] => pure (i, true)
    | _, _ => fail "not an `i is (not) convertible to a Natural` line"
  let i ← expect "i" (parseInt i)
  if i < -(2 ^ 63) || i ≥ 2 ^ 63 then fail "the input does not fit in an Int64"
  expectEq "convertible_from" (Int64.ofInt i).convertibleToAzNat printed

/-- `T::wrapping_from(&n) = v`, for a machine integer type `T`: the low bits of `n`, reinterpreted
for the signed types. -/
def checkWrappingFrom (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `T::wrapping_from(&n) = v` line" (splitEquals line)
  let (t, rest) ← match lhs.splitOn "::wrapping_from(" with
    | [t, rest] => pure (t, rest)
    | _ => fail "not a wrapping_from call"
  if !rest.endsWith ")" then fail "not a wrapping_from call"
  let n ← expect "n" (parseAzNat (stripRef (dropRightChars rest 1)))
  let computed ← match t with
    | "u8" => pure (toString n.toUInt8)
    | "u16" => pure (toString n.toUInt16)
    | "u32" => pure (toString n.toUInt32)
    | "u64" => pure (toString n.toUInt64)
    | "usize" => pure (toString n.toUSize)
    | "i8" => pure (toString n.toInt8)
    | "i16" => pure (toString n.toInt16)
    | "i32" => pure (toString n.toInt32)
    | "i64" => pure (toString n.toInt64)
    | "isize" => pure (toString n.toISize)
    | _ => fail s!"no AzNat conversion to {t}"
  expectEq s!"{t}::wrapping_from" computed rhs

/-- `T::try_from(&n) = Ok(v)` or `Err(UnsignedFromNaturalError)` (`Err(SignedFromNaturalError)` for
a signed `T`), for a machine integer type `T` other than the 128-bit ones: `toUInt64?` and the rest,
which are `none` exactly when `n` does not fit in `T`. -/
def checkTryFromNatural (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `T::try_from(&n) = Ok(v)` line" (splitEquals line)
  let (t, rest) ← match lhs.splitOn "::try_from(" with
    | [t, rest] => pure (t, rest)
    | _ => fail "not a try_from call"
  if !rest.endsWith ")" then fail "not a try_from call"
  let n ← expect "n" (parseAzNat (stripRef (dropRightChars rest 1)))
  let (computed, signed) ← match t with
    | "u8" => pure (n.toUInt8?.map toString, false)
    | "u16" => pure (n.toUInt16?.map toString, false)
    | "u32" => pure (n.toUInt32?.map toString, false)
    | "u64" => pure (n.toUInt64?.map toString, false)
    | "usize" => pure (n.toUSize?.map toString, false)
    | "i8" => pure (n.toInt8?.map toString, true)
    | "i16" => pure (n.toInt16?.map toString, true)
    | "i32" => pure (n.toInt32?.map toString, true)
    | "i64" => pure (n.toInt64?.map toString, true)
    | "isize" => pure (n.toISize?.map toString, true)
    | _ => fail s!"no checked AzNat conversion to {t}"
  let err := if signed then "Err(SignedFromNaturalError)" else "Err(UnsignedFromNaturalError)"
  let printed ← if rhs == err then pure none
    else if rhs.startsWith "Ok(" && rhs.endsWith ")" then
      pure (some (dropRightChars (rhs.drop 3).toString 1))
    else fail s!"expected `Ok(v)` or `{err}`"
  expectEq s!"{t}::try_from" computed printed

/-- Splits `T::f(&n) = rhs` into `T`, `n`, and `rhs`, for the function name `f`. -/
def machineCall (line f : String) : Except Failure (String × AzNat × String) := do
  let (lhs, rhs) ← expect s!"a `T::{f}(&n) = v` line" (splitEquals line)
  let (t, rest) ← match lhs.splitOn s!"::{f}(" with
    | [t, rest] => pure (t, rest)
    | _ => fail s!"not a {f} call"
  if !rest.endsWith ")" then fail s!"not a {f} call"
  let n ← expect "n" (parseAzNat (stripRef (dropRightChars rest 1)))
  pure (t, n, rhs)

/-- `T::saturating_from(&n) = v`, for a machine integer type `T` other than the 128-bit ones:
`toUInt64Saturating` and the rest, which give `n` if it fits and the type's largest value
otherwise. -/
def checkSaturatingToMachine (line : String) : Verdict := do
  let (t, n, rhs) ← machineCall line "saturating_from"
  let computed ← match t with
    | "u8" => pure (toString n.toUInt8Saturating)
    | "u16" => pure (toString n.toUInt16Saturating)
    | "u32" => pure (toString n.toUInt32Saturating)
    | "u64" => pure (toString n.toUInt64Saturating)
    | "usize" => pure (toString n.toUSizeSaturating)
    | "i8" => pure (toString n.toInt8Saturating)
    | "i16" => pure (toString n.toInt16Saturating)
    | "i32" => pure (toString n.toInt32Saturating)
    | "i64" => pure (toString n.toInt64Saturating)
    | "isize" => pure (toString n.toISizeSaturating)
    | _ => fail s!"no saturating AzNat conversion to {t}"
  expectEq s!"{t}::saturating_from" computed rhs

/-- `T::overflowing_from(&n) = (v, b)`, for a machine integer type `T` other than the 128-bit
ones: `toUInt64Overflowing` and the rest, the wrapping conversion paired with whether `n` did not
fit. -/
def checkOverflowingToMachine (line : String) : Verdict := do
  let (t, n, rhs) ← machineCall line "overflowing_from"
  let computed ← match t with
    | "u8" => pure (let (v, b) := n.toUInt8Overflowing; s!"({v}, {b})")
    | "u16" => pure (let (v, b) := n.toUInt16Overflowing; s!"({v}, {b})")
    | "u32" => pure (let (v, b) := n.toUInt32Overflowing; s!"({v}, {b})")
    | "u64" => pure (let (v, b) := n.toUInt64Overflowing; s!"({v}, {b})")
    | "usize" => pure (let (v, b) := n.toUSizeOverflowing; s!"({v}, {b})")
    | "i8" => pure (let (v, b) := n.toInt8Overflowing; s!"({v}, {b})")
    | "i16" => pure (let (v, b) := n.toInt16Overflowing; s!"({v}, {b})")
    | "i32" => pure (let (v, b) := n.toInt32Overflowing; s!"({v}, {b})")
    | "i64" => pure (let (v, b) := n.toInt64Overflowing; s!"({v}, {b})")
    | "isize" => pure (let (v, b) := n.toISizeOverflowing; s!"({v}, {b})")
    | _ => fail s!"no overflowing AzNat conversion to {t}"
  expectEq s!"{t}::overflowing_from" computed rhs

/-- `n is convertible to a T` or `n is not convertible to a T`, for a machine integer type `T`
other than the 128-bit ones: `convertibleToUInt64` and the rest. -/
def checkConvertibleToMachine (line : String) : Verdict := do
  let (n, printed, t) ← match line.splitOn " is not convertible to a ",
      line.splitOn " is convertible to a " with
    | [n, t], _ => pure (n, false, t)
    | _, [n, t] => pure (n, true, t)
    | _, _ => fail "not an `n is (not) convertible to a T` line"
  let n ← expect "n" (parseAzNat n)
  let computed ← match t with
    | "u8" => pure n.convertibleToUInt8
    | "u16" => pure n.convertibleToUInt16
    | "u32" => pure n.convertibleToUInt32
    | "u64" => pure n.convertibleToUInt64
    | "usize" => pure n.convertibleToUSize
    | "i8" => pure n.convertibleToInt8
    | "i16" => pure n.convertibleToInt16
    | "i32" => pure n.convertibleToInt32
    | "i64" => pure n.convertibleToInt64
    | "isize" => pure n.convertibleToISize
    | _ => fail s!"no AzNat convertibility test for {t}"
  expectEq s!"convertible to a {t}" computed printed

end Azurite.Oracle
