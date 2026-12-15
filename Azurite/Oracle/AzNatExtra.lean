/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzRat
import Azurite.AzNat.LogBase2
import Azurite.AzNat.Combinatorics.StirlingSecond
import Azurite.AzNat.Combinatorics.StirlingFirst
import Azurite.AzNat.BernoulliDenominator
import Azurite.AzNat.LogBase
import Azurite.Oracle.AzZModPow2
import Azurite.AzNat.ToStringBase
import Azurite.AzNat.SqrtRem
import Azurite.AzNat.CeilingSqrt
import Azurite.AzNat.DivisibleBy
import Azurite.AzNat.Crt
import Azurite.AzInt.BalancedMod
import Azurite.ExhaustiveGenerator.Basic
import Azurite.ExhaustiveGenerator.PositiveNaturals
import Azurite.ExhaustiveGenerator.AzRanges
import Azurite.AzNat.Combinatorics.Factorial
import Azurite.AzNat.Combinatorics.DoubleFactorial
import Azurite.AzNat.Combinatorics.MultiFactorial
import Azurite.AzNat.Combinatorics.Subfactorial
import Azurite.AzNat.SumProduct
import Azurite.AzNat.Combinatorics.RisingFallingFactorial
import Azurite.AzNat.Combinatorics.Binomial
import Azurite.AzNat.Combinatorics.Fibonacci
import Azurite.AzNat.Combinatorics.Lucas
import Azurite.AzNat.Combinatorics.Primorial
import Azurite.AzNat.Combinatorics.Bell
import Azurite.AzNat.Combinatorics.Landau
import Azurite.AzNat.Combinatorics.TangentNumbers
import Azurite.AzVector.DotSign
import Azurite.AzNat.Sci
import Azurite.AzNat.DigitsDesc
import Azurite.AzVector.DotSignInt
import Azurite.AzVector.DotSignRat

/-!
# More checks for Malachite's `Natural`

The `Natural` functions that `AzNat` (or `AzRat`, for scientific notation) already computes but
`Azurite.Oracle.AzNat` did not yet check: equality and the comparisons with primitive integers,
formatting in the power-of-2 bases with widths and prefixes, the limb functions in both orders, the
Euclidean division functions, remainders modulo a power of 2, two-modulus Chinese remaindering,
logarithms, the ceiling and checked square roots, negation, scientific notation, and the
exhaustive generators. Each is the existing Azurite function applied to the printed inputs; the
correspondence is documented on Malachite's "Malachite for Azurite Users: Naturals" page and the
check-by-check record is Malachite's "How Malachite Is Tested: Naturals".
-/

namespace Azurite.Oracle

open Azurite

/-! ### Equality and comparison with primitive integers -/

/-- `x = y` or `x ≠ y` for two naturals: structural equality. -/
def checkNatEq (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  expectEq "eq" (x == y) e

/-! ### Comparison with primitive integers -/

/-- The primitive integer types that Azurite compares naturals with: Malachite's `u8` through
`u64`, `usize`, and their signed counterparts (`usize` and `isize` are 64 bits on both sides). -/
inductive PrimTy
  | u8 | u16 | u32 | u64 | usize | i8 | i16 | i32 | i64 | isize

namespace PrimTy

def all : List PrimTy := [u8, u16, u32, u64, usize, i8, i16, i32, i64, isize]

/-- The name Malachite's demos use for the type. -/
def name : PrimTy → String
  | u8 => "u8" | u16 => "u16" | u32 => "u32" | u64 => "u64" | usize => "usize"
  | i8 => "i8" | i16 => "i16" | i32 => "i32" | i64 => "i64" | isize => "isize"

/-- The least and greatest values of the type. -/
def bounds : PrimTy → Int × Int
  | u8 => (0, 2 ^ 8 - 1) | u16 => (0, 2 ^ 16 - 1) | u32 => (0, 2 ^ 32 - 1)
  | u64 | usize => (0, 2 ^ 64 - 1)
  | i8 => (-(2 ^ 7), 2 ^ 7 - 1) | i16 => (-(2 ^ 15), 2 ^ 15 - 1)
  | i32 => (-(2 ^ 31), 2 ^ 31 - 1) | i64 | isize => (-(2 ^ 63), 2 ^ 63 - 1)

end PrimTy

/-- A primitive integer of type `t` printed in decimal, checked to be in the type's range. -/
def parsePrim (t : PrimTy) (s : String) : Except Failure Int := do
  let i ← expect "a primitive integer" (parseInt s)
  if i < t.bounds.1 || i > t.bounds.2 then fail s!"the value does not fit in a {t.name}"
  pure i

/-- `n == p` with Azurite's function for the type of `p`: `beqUInt8`, …, `beqISize`. -/
def natBeqPrim (n : AzNat) (t : PrimTy) (i : Int) : Bool :=
  match t with
  | .u8 => n.beqUInt8 (UInt8.ofNat i.toNat) | .u16 => n.beqUInt16 (UInt16.ofNat i.toNat)
  | .u32 => n.beqUInt32 (UInt32.ofNat i.toNat) | .u64 => n.beqUInt64 (UInt64.ofNat i.toNat)
  | .usize => n.beqUSize (USize.ofNat i.toNat)
  | .i8 => n.beqInt8 (Int8.ofInt i) | .i16 => n.beqInt16 (Int16.ofInt i)
  | .i32 => n.beqInt32 (Int32.ofInt i) | .i64 => n.beqInt64 (Int64.ofInt i)
  | .isize => n.beqISize (ISize.ofInt i)

/-- `n` compared with `p`: `compareUInt8`, …, `compareISize`. -/
def natComparePrim (n : AzNat) (t : PrimTy) (i : Int) : Ordering :=
  match t with
  | .u8 => n.compareUInt8 (UInt8.ofNat i.toNat) | .u16 => n.compareUInt16 (UInt16.ofNat i.toNat)
  | .u32 => n.compareUInt32 (UInt32.ofNat i.toNat)
  | .u64 => n.compareUInt64 (UInt64.ofNat i.toNat)
  | .usize => n.compareUSize (USize.ofNat i.toNat)
  | .i8 => n.compareInt8 (Int8.ofInt i) | .i16 => n.compareInt16 (Int16.ofInt i)
  | .i32 => n.compareInt32 (Int32.ofInt i) | .i64 => n.compareInt64 (Int64.ofInt i)
  | .isize => n.compareISize (ISize.ofInt i)

/-- Whether `n = |p|`: `eqAbsUInt8`, …, `eqAbsISize`. -/
def natEqAbsPrim (n : AzNat) (t : PrimTy) (i : Int) : Bool :=
  match t with
  | .u8 => n.eqAbsUInt8 (UInt8.ofNat i.toNat) | .u16 => n.eqAbsUInt16 (UInt16.ofNat i.toNat)
  | .u32 => n.eqAbsUInt32 (UInt32.ofNat i.toNat)
  | .u64 => n.eqAbsUInt64 (UInt64.ofNat i.toNat)
  | .usize => n.eqAbsUSize (USize.ofNat i.toNat)
  | .i8 => n.eqAbsInt8 (Int8.ofInt i) | .i16 => n.eqAbsInt16 (Int16.ofInt i)
  | .i32 => n.eqAbsInt32 (Int32.ofInt i) | .i64 => n.eqAbsInt64 (Int64.ofInt i)
  | .isize => n.eqAbsISize (ISize.ofInt i)

/-- `n` compared with `|p|`: `compareAbsUInt8`, …, `compareAbsISize`. -/
def natCompareAbsPrim (n : AzNat) (t : PrimTy) (i : Int) : Ordering :=
  match t with
  | .u8 => n.compareAbsUInt8 (UInt8.ofNat i.toNat)
  | .u16 => n.compareAbsUInt16 (UInt16.ofNat i.toNat)
  | .u32 => n.compareAbsUInt32 (UInt32.ofNat i.toNat)
  | .u64 => n.compareAbsUInt64 (UInt64.ofNat i.toNat)
  | .usize => n.compareAbsUSize (USize.ofNat i.toNat)
  | .i8 => n.compareAbsInt8 (Int8.ofInt i) | .i16 => n.compareAbsInt16 (Int16.ofInt i)
  | .i32 => n.compareAbsInt32 (Int32.ofInt i) | .i64 => n.compareAbsInt64 (Int64.ofInt i)
  | .isize => n.compareAbsISize (ISize.ofInt i)

/-- `n < p`, `n = p`, or `n > p` with the natural first (`first := true`), or `p < n` and so on
with the primitive first, for a primitive of type `t`. -/
def checkNatCmpPrimitive (t : PrimTy) (first : Bool) (line : String) : Verdict := do
  let (x, y, o) ← comparisonLine line
  let (n, p) := if first then (x, y) else (y, x)
  let n ← expect "n" (parseAzNat n)
  let c := natComparePrim n t (← parsePrim t p)
  let c := if first then c else c.swap
  expectEq "partial_cmp" (orderingName c) (orderingName o)

/-- `n = p` or `n ≠ p`, natural first or primitive first, for a primitive of type `t`. -/
def checkNatEqPrimitive (t : PrimTy) (first : Bool) (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let (n, p) := if first then (x, y) else (y, x)
  let n ← expect "n" (parseAzNat n)
  expectEq "partial_eq" (natBeqPrim n t (← parsePrim t p)) e

/-- The order relations that the `partial_cmp_abs` demos print between `|a|` and `|b|`, each with
the test it makes of the comparison of `|a|` with `|b|`. (`=` and `≠` are read separately.) -/
def absRelations : List (String × (Ordering → Bool)) :=
  [(" < ", (· == .lt)), (" ≮ ", (· != .lt)), (" > ", (· == .gt)), (" ≯ ", (· != .gt)),
    (" ≤ ", (· != .gt)), (" ≰ ", (· == .gt)), (" ≥ ", (· != .lt)), (" ≱ ", (· == .lt))]

/-- `|n| op |p|` with the natural first (`first := true`), or `|p| op |n|`, where `op` is `=`,
`≠`, `<`, `>`, `≤`, `≥`, or the negation of one of the last four, and `p` is a primitive of type
`t`. `=` and `≠` are checked with `eqAbs…` for the type, the others with `compareAbs…`. -/
def checkNatAbsPrimitive (t : PrimTy) (first : Bool) (line : String) : Verdict := do
  let bars (s : String) : Except Failure String :=
    let s := trim s
    if s.startsWith "|" && s.endsWith "|" && s.length ≥ 2 then
      pure (dropRightChars (dropChars s 1) 1)
    else fail "an operand is not between bars"
  let split (sep : String) : Option (String × String) :=
    match line.splitOn sep with
    | [x, y] => some (x, y)
    | _ => none
  let operands (x y : String) : Except Failure (AzNat × Int) := do
    let (n, p) := if first then (x, y) else (y, x)
    let n ← expect "n" (parseAzNat (← bars n))
    pure (n, ← parsePrim t (← bars p))
  match split " = ", split " ≠ " with
  | some (x, y), _ | _, some (x, y) =>
    let (n, i) ← operands x y
    expectEq "eq_abs" (natEqAbsPrim n t i) (split " = ").isSome
  | none, none =>
    match absRelations.findSome? (fun (op, holds) => (split op).map (op, holds, ·)) with
    | none => fail "not an `|a| op |b|` line"
    | some (op, holds, x, y) =>
      let (n, i) ← operands x y
      let c := natCompareAbsPrim n t i
      let c := if first then c else c.swap
      if holds c then pure ()
      else disagree s!"partial_cmp_abs: Azurite computed {orderingName c}, so not{op}"

/-- The checks of naturals against primitive integers, six per type `t`:
`az_nat_cmp_primitive_t`, `az_nat_eq_primitive_t`, and `az_nat_abs_t` with the natural first, and
each with `_rev` with the primitive first. -/
def natPrimitiveChecks : List (String × (String → Verdict)) :=
  PrimTy.all.flatMap fun t =>
    [(s!"az_nat_cmp_primitive_{t.name}", checkNatCmpPrimitive t true),
      (s!"az_nat_cmp_primitive_{t.name}_rev", checkNatCmpPrimitive t false),
      (s!"az_nat_eq_primitive_{t.name}", checkNatEqPrimitive t true),
      (s!"az_nat_eq_primitive_{t.name}_rev", checkNatEqPrimitive t false),
      (s!"az_nat_abs_{t.name}", checkNatAbsPrimitive t true),
      (s!"az_nat_abs_{t.name}_rev", checkNatAbsPrimitive t false)]

/-! ### Formatting -/

/-- Rust's zero padding of a formatted number to width `w`: zeros go after the base prefix. -/
def padToWidth (pre body : String) (w : Nat) : String :=
  let len := pre.length + body.length
  if len ≥ w then pre ++ body else pre ++ String.ofList (List.replicate (w - len) '0') ++ body

/-- The rendering of `n` for a Rust format specifier ending in `b`, `o`, `x`, `X`, or nothing
(decimal), with the `#` flag adding the prefix. -/
def formatNatural (n : AzNat) (alt : Bool) (kind : Char) (w : Nat) : Option String :=
  let spec : Option (UInt64 × Bool) := match kind with
    | 'b' => some (2, false)
    | 'o' => some (8, false)
    | 'x' => some (16, false)
    | 'X' => some (16, true)
    | 'd' => some (10, false)
    | _ => none
  match spec with
  | none => none
  | some (b, upper) =>
    let body := AzNat.toStringBaseWith b upper false n
    let pre := if alt && b != 10 then (if b == 2 then "0b" else if b == 8 then "0o" else "0x")
      else ""
    some (padToWidth pre body w)

/-- `format!("{:0W}", n) = s`, `format!("{:#0Wx}", n) = s`, and the other zero-padded forms that
the `_with_width` demos print: the specifier is between the quotes, the number after them. -/
def checkNatFormat (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `format!(spec, n) = s` line" (splitEquals line)
  if !(lhs.startsWith "format!(\"{:" && lhs.endsWith ")") then fail "not a format! call"
  -- drop `format!("{:` (11 characters) and the closing `)`
  let inner := dropRightChars (dropChars lhs 11) 1
  let (spec, n) ← match inner.splitOn "}\", " with
    | [spec, n] => pure (spec, n)
    | _ => fail "not a `{:spec}\", n` argument list"
  let n ← expect "n" (parseAzNat n)
  let alt := spec.startsWith "#"
  let spec := if alt then dropChars spec 1 else spec
  if !spec.startsWith "0" then fail "not a zero-padded specifier"
  let spec := dropChars spec 1
  let (digits, kind) :=
    match spec.toList.getLast? with
    | some c => if c.isDigit then (spec, 'd') else (dropRightChars spec 1, c)
    | none => (spec, 'd')
  let w ← expect "width" (parseNat digits)
  let s ← expect "format" (formatNatural n alt kind w)
  expectEq "format" s rhs

/-- `n.to_string_base_upper(b) = s`: digit letters in upper case, for a base up to 36. -/
def checkNatToStringBaseUpper (line : String) : Verdict := do
  let (n, args, res) ← expect "an `n.to_string_base_upper(b) = s` line"
    (methodCall line "to_string_base_upper")
  let b ← match args with
    | [b] => expect "base" (parseNat b)
    | _ => fail "to_string_base_upper takes one argument"
  if b < 2 || b > 62 then fail "the base is outside [2, 62]"
  let n ← expect "n" (parseAzNat n)
  expectEq "to_string_base_upper" (AzNat.toStringBaseWith (UInt64.ofNat b) true false n) res

/-! ### Limbs -/

/-- `from_limbs_asc([l, …]) = n`, `from_limbs_desc`, and the `from_owned_limbs_*` forms. -/
def checkNatFromLimbs (line : String) : Verdict := do
  let names := [("from_limbs_asc", false), ("from_limbs_desc", true),
    ("from_owned_limbs_asc", false), ("from_owned_limbs_desc", true)]
  let (name, desc) ← match names.find? fun (n, _) => line.startsWith s!"{n}(" with
    | some nd => pure nd
    | none => fail "not a from_limbs line"
  let (args, res) ← expect s!"a `{name}(ls) = n` line" (functionCall line name)
  let ls ← match args with
    | [ls] => expect "limbs" (parseList ls >>= parseLimbs)
    | _ => fail s!"{name} takes one argument"
  let n ← expect "n" (parseAzNat res)
  expectEq name (if desc then AzNat.ofLimbsDesc ls else AzNat.ofLimbs ls) n

/-- `to_limbs_asc(n) = [l, …]`, `to_limbs_desc`, `into_limbs_*`, `as_limbs_asc`,
`limbs(n).rev()`, and `limb_count(n) = k`. -/
def checkNatToLimbs (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a limbs line" (splitEquals line)
  if lhs.startsWith "limb_count(" then
    let (n, res) ← unaryFunction line "limb_count"
    let k ← expect "count" (parseNat res)
    expectEq "limb_count" n.limbs.size k
  else
    let (lhs, desc) :=
      if lhs.endsWith ".rev()" then (dropRightChars lhs 6, true) else (lhs, false)
    let names := [("to_limbs_asc", false), ("to_limbs_desc", true), ("into_limbs_asc", false),
      ("into_limbs_desc", true), ("as_limbs_asc", false), ("limbs", false)]
    let (name, d) ← match names.find? fun (n, _) => lhs.startsWith s!"{n}(" with
      | some nd => pure nd
      | none => fail "not a to_limbs line"
    let (args, _) ← expect s!"a `{name}(n)` call" (functionCall (lhs ++ " = x") name)
    let n ← match args with
      | [n] => expect "n" (parseAzNat n)
      | _ => fail s!"{name} takes one argument"
    let ls ← expect "limbs" (parseList rhs >>= parseLimbs)
    let computed := if d != desc then n.limbsDesc else n.limbs
    expectEq name computed ls

/-! ### Division -/

/-- `x.div_euclidean(y) = q`, `x.mod_euclidean(y) = r`, or `x.div_mod_euclidean(y) = (q, r)`,
which on naturals are the truncating `divMod`. -/
def checkNatEuclidean (line : String) : Verdict := do
  match methodCall line "div_mod_euclidean", methodCall line "div_euclidean",
      methodCall line "mod_euclidean" with
  | some (x, [y], res), _, _ =>
    let x ← expect "x" (parseAzNat x)
    let y ← expect "y" (parseAzNat y)
    let (q, r) ← expect "(q, r)" (parseTuple2 res)
    let q ← expect "q" (parseAzNat q)
    let r ← expect "r" (parseAzNat r)
    let (aq, ar) := AzNat.divMod x y
    expectEq "div_mod_euclidean" s!"({aq}, {ar})" s!"({q}, {r})"
  | _, some (x, [y], res), _ =>
    let x ← expect "x" (parseAzNat x)
    let y ← expect "y" (parseAzNat y)
    let q ← expect "q" (parseAzNat res)
    expectEq "div_euclidean" (AzNat.divMod x y).1 q
  | _, _, some (x, [y], res) =>
    let x ← expect "x" (parseAzNat x)
    let y ← expect "y" (parseAzNat y)
    let r ← expect "r" (parseAzNat res)
    expectEq "mod_euclidean" (AzNat.divMod x y).2 r
  | _, _, _ => fail "not a Euclidean division line"

/-- `x is divisible by y` or `x is not divisible by y`: `AzNat.divisibleBy` (a zero divisor divides
only `0`). -/
def checkNatDivisibleBy (line : String) : Verdict := do
  let (x, y, expected) ←
    match line.splitOn " is not divisible by ", line.splitOn " is divisible by " with
    | [x, y], _ => pure (x, y, false)
    | _, [x, y] => pure (x, y, true)
    | _, _ => fail "not a divisibility line"
  let x ← expect "x" (parseAzNat x)
  let y ← expect "y" (parseAzNat y)
  expectEq "divisible_by" (AzNat.divisibleBy x y) expected

/-- `x.balanced_mod_power_of_2(k) = r`: `AzNat.balancedModPow2`, `r ≡ x (mod 2^k)` in
`(−2^(k−1), 2^(k−1)]`. -/
def checkNatBalancedModPowerOf2 (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.balanced_mod_power_of_2(k) = r` line"
    (methodCall line "balanced_mod_power_of_2")
  let k ← match args with
    | [k] => expect "k" (parseNat k)
    | _ => fail "balanced_mod_power_of_2 takes one argument"
  let x ← expect "x" (parseAzNat (stripRef x))
  let r ← expect "r" (parseAzInt res)
  expectEq "balanced_mod_power_of_2" (AzNat.balancedModPow2 x k) r

/-- `n.rem_power_of_2(k) = r` (`modPow2`) or `n.neg_mod_power_of_2(k) = r` (the negation of `n`'s
residue in `AzZModPow2 k`). -/
def checkNatRemPowerOf2 (line : String) : Verdict := do
  match methodCall line "rem_power_of_2", methodCall line "neg_mod_power_of_2" with
  | some (n, [k], res), _ =>
    let n ← expect "n" (parseAzNat (stripRef n))
    let k ← expect "k" (parseNat k)
    let r ← expect "r" (parseAzNat res)
    expectEq "rem_power_of_2" (AzNat.modPow2 n k) r
  | _, some (n, [k], res) =>
    let n ← expect "n" (parseAzNat (stripRef n))
    let k ← expect "k" (parseNat k)
    let r ← expect "r" (parseAzNat res)
    expectEq "neg_mod_power_of_2" (AzZModPow2.neg (AzZModPow2.ofAzNat k n)).val r
  | _, _ => fail "not a remainder-modulo-a-power-of-2 line"

/-- `r1.crt(m1, r2, m2) = Some(x)` or `None`: `AzNat.crt`. -/
def checkNatCrt (line : String) : Verdict := do
  let (r1, args, res) ← expect "an `r1.crt(m1, r2, m2) = r` line" (methodCall line "crt")
  let (m1, r2, m2) ← match args with
    | [m1, r2, m2] => pure (m1, r2, m2)
    | _ => fail "crt takes three arguments"
  let r1 ← expect "r1" (parseAzNat r1)
  let m1 ← expect "m1" (parseAzNat m1)
  let r2 ← expect "r2" (parseAzNat r2)
  let m2 ← expect "m2" (parseAzNat m2)
  let res ← expect "result" (parseOption res)
  let res ← match res with
    | some x => do pure (some (← expect "x" (parseAzNat x)))
    | none => pure none
  expectEq "crt" (optionString (AzNat.crt r1 m1 r2 m2)) (optionString res)

/-! ### Logarithms and square roots -/

/-- `name(n) = e` or `name(n) = Some(e)`/`None` for the base-2 logarithms: `AzNat.floorLogBase2`,
`ceilingLogBase2`, and `checkedLogBase2`. Malachite's floor and ceiling panic on zero, where
Azurite's return `none`, so their demos never print a zero argument. -/
def checkNatLogBase2 (line : String) : Verdict := do
  let names := ["floor_log_base_2", "ceiling_log_base_2", "checked_log_base_2"]
  let name ← match names.find? fun n => line.startsWith s!"{n}(" with
    | some n => pure n
    | none => fail "not a base-2 logarithm line"
  let (n, res) ← unaryFunction line name
  let total (r : Option Nat) : Except Failure Nat := match r with
    | some e => pure e
    | none => disagree "Malachite printed a logarithm of zero"
  match name with
  | "floor_log_base_2" =>
    expectEq name (← total n.floorLogBase2) (← expect "e" (parseNat res))
  | "ceiling_log_base_2" =>
    expectEq name (← total n.ceilingLogBase2) (← expect "e" (parseNat res))
  | _ =>
    let printed ← expect "result" (parseOption res)
    let printed ← match printed with
      | some e => expect "e" ((parseNat e).map some)
      | none => pure none
    expectEq name (optionString n.checkedLogBase2) (optionString printed)

/-- `name(n, k) = e` (or `Some(e)`/`None`) for the logarithms in base `2^k`:
`AzNat.floorLogBasePowerOf2`, `ceilingLogBasePowerOf2`, and `checkedLogBasePowerOf2`. Malachite
panics when `n` or `k` is zero, where Azurite returns `none`, so its demos never print either. -/
def checkNatLogBasePowerOf2 (line : String) : Verdict := do
  let names := ["floor_log_base_power_of_2", "ceiling_log_base_power_of_2",
    "checked_log_base_power_of_2"]
  let name ← match names.find? fun n => line.startsWith s!"{n}(" with
    | some n => pure n
    | none => fail "not a base-2^k logarithm line"
  let (args, res) ← expect s!"a `{name}(n, k) = e` line" (functionCall line name)
  let (n, k) ← match args with
    | [n, k] => pure (n, k)
    | _ => fail s!"{name} takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let k ← expect "k" (parseNat k)
  if n == (0 : AzNat) || k == 0 then disagree "Malachite printed an undefined logarithm"
  let total (r : Option Nat) : Except Failure Nat := match r with
    | some e => pure e
    | none => disagree "Azurite found the logarithm undefined"
  match name with
  | "floor_log_base_power_of_2" =>
    expectEq name (← total (n.floorLogBasePowerOf2 k)) (← expect "e" (parseNat res))
  | "ceiling_log_base_power_of_2" =>
    expectEq name (← total (n.ceilingLogBasePowerOf2 k)) (← expect "e" (parseNat res))
  | _ =>
    let printed ← expect "result" (parseOption res)
    let printed ← match printed with
      | some e => expect "e" ((parseNat e).map some)
      | none => pure none
    expectEq name (optionString (n.checkedLogBasePowerOf2 k)) (optionString printed)

/-- `floor_log_base(n, b) = e`, `ceiling_log_base(n, b) = e`, or `checked_log_base(n, b) = …`:
`AzNat.floorLogBase`, `ceilingLogBase`, and `checkedLogBase`. Malachite panics when `n` is zero or
`b < 2`, where Azurite returns `none`, so its demos never print either. -/
def checkNatLogBase (line : String) : Verdict := do
  let names := ["floor_log_base", "ceiling_log_base", "checked_log_base"]
  let name ← match names.find? fun n => line.startsWith s!"{n}(" with
    | some n => pure n
    | none => fail "not a logarithm line"
  let (args, res) ← expect s!"a `{name}(n, b) = e` line" (functionCall line name)
  let (n, b) ← match args with
    | [n, b] => pure (n, b)
    | _ => fail s!"{name} takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let b ← expect "base" (parseAzNat b)
  if n == (0 : AzNat) || AzNat.compare b 2 == .lt then
    disagree "Malachite printed an undefined logarithm"
  let total (r : Option Nat) : Except Failure Nat := match r with
    | some e => pure e
    | none => disagree "Azurite found the logarithm undefined"
  match name with
  | "floor_log_base" =>
    expectEq name (← total (AzNat.floorLogBase b n)) (← expect "e" (parseNat res))
  | "ceiling_log_base" =>
    expectEq name (← total (AzNat.ceilingLogBase b n)) (← expect "e" (parseNat res))
  | _ =>
    let printed ← expect "result" (parseOption res)
    let printed ← match printed with
      | some e => expect "e" ((parseNat e).map some)
      | none => pure none
    expectEq name (optionString (AzNat.checkedLogBase b n)) (optionString printed)

/-- `x.ceiling_sqrt() = r` or `x.checked_sqrt() = Some(r)`/`None`: `AzNat.ceilingSqrt` and
`AzNat.checkedSqrt`. -/
def checkNatSqrtVariants (line : String) : Verdict := do
  match methodCall line "ceiling_sqrt", methodCall line "checked_sqrt" with
  | some (x, [], res), _ =>
    let x ← expect "x" (parseAzNat x)
    let r ← expect "r" (parseAzNat res)
    expectEq "ceiling_sqrt" (AzNat.ceilingSqrt x) r
  | _, some (x, [], res) =>
    let x ← expect "x" (parseAzNat x)
    let printed ← expect "result" (parseOption res)
    let printed ← match printed with
      | some r => expect "r" ((parseAzNat r).map some)
      | none => pure none
    expectEq "checked_sqrt" (optionString (AzNat.checkedSqrt x))
      (optionString printed)
  | _, _ => fail "not a square-root line"

/-! ### Negation -/

/-- `-n = z` or `-(&n) = z`: `AzNat.neg`, the integer `-n`. -/
def checkNatNeg (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `-n = z` line" (splitEquals line)
  if !lhs.startsWith "-" then fail "not a negation"
  let n ← expect "n" (parseAzNat (stripRef (dropChars lhs 1)))
  let z ← expect "z" (parseAzInt rhs)
  expectEq "neg" (AzNat.neg n) z

/-! ### Scientific notation -/

/-- Malachite's `FromSciStringOptions`, as `Debug` prints it:
`FromSciStringOptions { base: 10, rounding_mode: Nearest }`. -/
def parseFromSciStringOptions (s : String) : Except Failure (UInt64 × Rounding) := do
  let s := trim s
  let prefix_ := "FromSciStringOptions { "
  if !(s.startsWith prefix_ && s.endsWith " }") then fail "not a FromSciStringOptions value"
  let fields := (splitTopLevel (dropRightChars (dropChars s prefix_.length) 2) ',').map fun f =>
    match (trim f).splitOn ": " with
    | [k, v] => (k, trim v)
    | _ => (trim f, "")
  let base ← match fields.lookup "base" with
    | some v => expect "base" (parseNat v)
    | none => fail "FromSciStringOptions has no base"
  let rm ← match fields.lookup "rounding_mode" with
    | some v => expect "rounding mode" (parseRounding v)
    | none => fail "FromSciStringOptions has no rounding_mode"
  if base < 2 || base > 36 then fail "the base is outside [2, 36]"
  pure (UInt64.ofNat base, rm)

/-- Malachite's `Natural::from_sci_string_with_options`: `AzNat.fromSciRound`, or
`AzNat.fromSciExact` under `Exact`. -/
def naturalFromSci (s : String) (b : UInt64) (rm : Rounding) : Option AzNat :=
  match rm with
  | .mode m => AzNat.fromSciRound s b m
  | .exact => AzNat.fromSciExact s b

/-- `Natural::from_sci_string(s) = r` or `Natural::from_sci_string_with_options(s, options) = r`,
the string printed bare. -/
def checkNatFromSciString (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `Natural::from_sci_string…(s) = r` line" (splitEquals line)
  let (s, b, rm) ←
    if lhs.startsWith "Natural::from_sci_string_with_options(" && lhs.endsWith " })" then
      let inner := dropRightChars (dropChars lhs 38) 1
      match inner.splitOn ", FromSciStringOptions { " with
      | [s, rest] =>
        let (b, rm) ← parseFromSciStringOptions ("FromSciStringOptions { " ++ rest)
        pure (s, b, rm)
      | _ => fail "from_sci_string_with_options takes a string and options"
    else if lhs.startsWith "Natural::from_sci_string(" && lhs.endsWith ")" then
      pure (dropRightChars (dropChars lhs 25) 1, (10 : UInt64), Rounding.mode .Nearest)
    else fail "not a from_sci_string call"
  let res ← parsedNatural rhs
  expectEq "from_sci_string" (optionString (naturalFromSci s b rm)) (optionString res)

/-- `x.to_sci() = s`: `AzRat.toSci` with the default options. -/
def checkNatToSci (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.to_sci() = s` line" (methodCall line "to_sci")
  if !args.isEmpty then fail "to_sci takes no arguments"
  let x ← expect "x" (parseAzNat x)
  expectEq "to_sci" (AzNat.toSciString x) res

/-- `to_sci_with_options(x, ToSciOptions { … }) = s`: `AzRat.toSci` on the integer `x`, `Exact`
being `toSciExact`. -/
def checkNatToSciWithOptions (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `to_sci_with_options(x, options) = s` line" (splitEquals line)
  let prefix_ := "to_sci_with_options("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a to_sci_with_options call"
  let inner := dropRightChars (dropChars lhs prefix_.length) 1
  let (x, options) ← match inner.splitOn ", ToSciOptions { " with
    | [x, rest] => pure (x, "ToSciOptions { " ++ rest)
    | _ => fail "to_sci_with_options takes a natural and options"
  let x ← expect "x" (parseAzNat x)
  let (o, rm) ← parseToSciOptions options
  if rm matches .exact then
    if !AzNat.toSciExact x o then
      disagree "Malachite printed an Exact conversion that rounds"
  match AzNat.toSci x o with
  | some s => expectEq "to_sci_with_options" s rhs
  | none => disagree "Azurite cannot meet the request these options make"

/-- `x can be converted to sci using ToSciOptions { … }`, or `cannot be`. -/
def checkNatFmtSciValid (line : String) : Verdict := do
  let (x, options, expected) ←
    match line.splitOn " cannot be converted to sci using ",
        line.splitOn " can be converted to sci using " with
    | [x, o], _ => pure (x, o, false)
    | _, [x, o] => pure (x, o, true)
    | _, _ => fail "not a fmt_sci_valid line"
  let x ← expect "x" (parseAzNat x)
  let (o, rm) ← parseToSciOptions options
  let valid := match rm with
    | .exact => AzNat.toSciExact x o
    | .mode _ => (AzNat.toSciNumber x o).isSome
  expectEq "fmt_sci_valid" valid expected

/-! ### Exhaustive generation -/

/-- The first `k` values of an exhaustive generator, as naturals. -/
def generatorPrefix {T : Type} [g : ExhaustiveGenerator T] (val : T → AzNat) (k : Nat) :
    List AzNat :=
  (List.range k).filterMap fun i => (g.gen i).map val

/-- `exhaustive_naturals()[i] = n` or `exhaustive_positive_naturals()[i] = n`: the `i`-th value of
Azurite's generator. -/
def checkExhaustiveIndexed (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `generator()[i] = n` line" (splitEquals line)
  let (name, idx) ← match lhs.splitOn "()[" with
    | [name, idx] =>
      if idx.endsWith "]" then pure (name, dropRightChars idx 1)
      else fail "not an indexed generator line"
    | _ => fail "not an indexed generator line"
  let i ← expect "index" (parseNat idx)
  let n ← expect "n" (parseAzNat rhs)
  let computed : Option AzNat ← match name with
    | "exhaustive_naturals" => pure (naturalsGen.gen i)
    | "exhaustive_positive_naturals" => pure ((positiveNaturalsGen.gen i).map (·.val))
    | _ => fail s!"unknown generator {name}"
  expectEq name (optionString computed) (optionString (some n))

/-- `exhaustive_natural_range(a, b) = [x, …]`, the inclusive and to-infinity forms likewise: the
printed prefix (up to twenty values) must be the same prefix of Azurite's generator. A bounded range
followed by `.rev()` is checked against the descending generators `azNatRangeRevGen` and
`azNatRangeInclusiveRevGen`. -/
def checkExhaustiveRange (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `generator(args) = [x, …]` line" (splitEquals line)
  let printed ← expect "values" (parseList rhs >>= parseAzNats)
  let k := printed.length
  let rev := lhs.endsWith ".rev()"
  let call := if rev then dropRightChars lhs ".rev()".length ++ " = " ++ rhs else line
  let computed ←
    match functionCall call "exhaustive_natural_range",
        functionCall call "exhaustive_natural_inclusive_range",
        functionCall call "exhaustive_natural_range_to_infinity" with
    | some ([a, b], _), _, _ => do
      let a ← expect "a" (parseAzNat a)
      let b ← expect "b" (parseAzNat b)
      pure <| if rev then @generatorPrefix _ (azNatRangeRevGen a b) (·.val) (k + 1)
        else @generatorPrefix _ (azNatRangeGen a b) (·.val) (k + 1)
    | _, some ([a, b], _), _ => do
      let a ← expect "a" (parseAzNat a)
      let b ← expect "b" (parseAzNat b)
      pure <| if rev then @generatorPrefix _ (azNatRangeInclusiveRevGen a b) (·.val) (k + 1)
        else @generatorPrefix _ (azNatRangeInclusiveGen a b) (·.val) (k + 1)
    | _, _, some ([a], _) => do
      if rev then fail "a range to infinity has no reverse"
      let a ← expect "a" (parseAzNat a)
      pure (@generatorPrefix _ (azNatRangeToInfinityGen a) (·.val) k)
    | _, _, _ => fail "not a range-generator line"
  -- Malachite prints the whole range when it has fewer than twenty values, so a shorter prefix
  -- must be the whole of Azurite's range too; `computed` holds one value more than was printed
  if k < 20 && computed.length > k then
    disagree s!"{lhs}: Azurite's generator has more than the {k} values Malachite printed"
  expectEq lhs (toString (computed.take k)) (toString printed)

/-! ### Combinatorics -/

/-- `n! = f`, for Malachite's `Natural::factorial(n)`. -/
def checkFactorial (line : String) : Verdict := do
  let (n, f) ← match line.splitOn "! = " with
    | [n, f] => pure (n, f)
    | _ => fail "not an `n! = f` line"
  let n ← expect "n" (parseNat n)
  let f ← expect "factorial" (parseAzNat f)
  expectEq "factorial" (AzNat.factorial n) f

/-- `n!! = f`, for Malachite's `Natural::double_factorial(n)`. -/
def checkDoubleFactorial (line : String) : Verdict := do
  let (n, f) ← match line.splitOn "!! = " with
    | [n, f] => pure (n, f)
    | _ => fail "not an `n!! = f` line"
  let n ← expect "n" (parseNat n)
  let f ← expect "double factorial" (parseAzNat f)
  expectEq "double_factorial" (AzNat.doubleFactorial n) f

/-- `n` followed by `m` exclamation marks (`m ≤ 5`), or `n[!^m]`, then ` = f`, for Malachite's
`Natural::multifactorial(n, m)`. -/
def checkMultifactorial (line : String) : Verdict := do
  let (lhs, f) ← match line.splitOn " = " with
    | [lhs, f] => pure (lhs, f)
    | _ => fail "not an `lhs = f` line"
  let (n, m) ← match lhs.splitOn "[!^" with
    | [n, rest] =>
      if rest.endsWith "]" then
        let m ← expect "m" (parseNat (dropRightChars rest 1))
        pure (n, m)
      else fail "not an `n[!^m]` left-hand side"
    | _ =>
      let cs := lhs.toList
      let bangs := cs.dropWhile Char.isDigit
      if bangs.isEmpty || !bangs.all (· == '!') then fail "not an `n!…!` left-hand side"
      pure (String.ofList (cs.takeWhile Char.isDigit), bangs.length)
  let n ← expect "n" (parseNat n)
  let f ← expect "multifactorial" (parseAzNat f)
  expectEq "multifactorial" (AzNat.multiFactorial n m) f

/-- `!n = f`, for Malachite's `Natural::subfactorial(n)`. -/
def checkSubfactorial (line : String) : Verdict := do
  let (lhs, f) ← match line.splitOn " = " with
    | [lhs, f] => pure (lhs, f)
    | _ => fail "not a `!n = f` line"
  if !lhs.startsWith "!" then fail "not a `!n = f` line"
  let n ← expect "n" (parseNat (String.ofList (lhs.toList.drop 1)))
  let f ← expect "subfactorial" (parseAzNat f)
  expectEq "subfactorial" (AzNat.subfactorial n) f

/-- `x.rising_factorial(k) = r`, for Malachite's `Natural::rising_factorial`. -/
def checkRisingFactorial : String → Verdict :=
  checkMethodNat "rising_factorial" AzNat.risingFactorial

/-- `x.falling_factorial(k) = r`, for Malachite's `Natural::falling_factorial`. -/
def checkFallingFactorial : String → Verdict :=
  checkMethodNat "falling_factorial" AzNat.fallingFactorial

/-- `C(n, k) = r`, for Malachite's `Natural::binomial_coefficient(n, k)`. The second argument is a
`Natural` in Malachite and a `Nat` here; both are printed in decimal. `AzNat.binomial` uses the
symmetry `C(n, k) = C(n, n - k)` only when `n` fits in one limb, so the check applies it first:
otherwise a row like `C(10^24, 10^24 - 10)` would build a falling factorial of `10^24` factors. -/
def checkBinomial (line : String) : Verdict := do
  let (args, res) ← expect "a `C(n, k) = r` line" (functionCall line "C")
  let (n, k) ← match args with
    | [n, k] => pure (n, k)
    | _ => fail "C takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let k ← expect "k" (parseNat k)
  let r ← expect "result" (parseAzNat res)
  let k := if k ≤ n.toNat then min k (n.toNat - k) else k
  expectEq "binomial_coefficient" (AzNat.binomial n k) r

/-- `name(n) = r`, for a function of a `u64` index with a natural result. -/
def checkIndexed (name : String) (f : Nat → AzNat) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}(n) = r` line" (functionCall line name)
  let n ← match args with
    | [n] => pure n
    | _ => fail s!"{name} takes one argument"
  let n ← expect "n" (parseNat n)
  let r ← expect "result" (parseAzNat res)
  expectEq name (f n) r

/-- `name(n) = (a, b)`, for a function of a `u64` index with a pair of naturals as its result. -/
def checkIndexedPair (name : String) (f : Nat → AzNat × AzNat) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}(n) = (a, b)` line" (functionCall line name)
  let n ← match args with
    | [n] => pure n
    | _ => fail s!"{name} takes one argument"
  let n ← expect "n" (parseNat n)
  let (a, b) ← expect "pair" (parseTuple2 res)
  let a ← expect "first" (parseAzNat a)
  let b ← expect "second" (parseAzNat b)
  expectEq name (f n) (a, b)

/-- `name(n) = [x, …]`, for a function of a `u64` length with a list of naturals as its result. -/
def checkIndexedList (name : String) (f : Nat → List AzNat) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}(n) = [x, …]` line" (functionCall line name)
  let n ← match args with
    | [n] => pure n
    | _ => fail s!"{name} takes one argument"
  let n ← expect "n" (parseNat n)
  let xs ← expect "list" (parseList res >>= parseAzNats)
  expectEq name (f n) xs

/-- `F(n) = f`, for Malachite's `Natural::fibonacci(n)`. -/
def checkFibonacci : String → Verdict := checkIndexed "F" AzNat.fibonacci

/-- `fibonacci_pair(n) = (F(n), F(n - 1))`, for Malachite's `Natural::fibonacci_pair(n)`. -/
def checkFibonacciPair : String → Verdict := checkIndexedPair "fibonacci_pair" AzNat.fibonacciPair

/-- `L(n) = l`, for Malachite's `Natural::lucas_number(n)`. -/
def checkLucasNumber : String → Verdict := checkIndexed "L" AzNat.lucasNumber

/-- `lucas_number_pair(n) = (L(n), L(n - 1))`, for Malachite's `Natural::lucas_number_pair(n)`.
Malachite panics at `n = 0`, so its demo never prints that line; Azurite's pair there is
`(2, 0)`. -/
def checkLucasNumberPair : String → Verdict :=
  checkIndexedPair "lucas_number_pair" AzNat.lucasNumberPair

/-- `n# = p`, for Malachite's `Natural::primorial(n)`. -/
def checkPrimorial (line : String) : Verdict := do
  let (n, p) ← match line.splitOn "# = " with
    | [n, p] => pure (n, p)
    | _ => fail "not an `n# = p` line"
  let n ← expect "n" (parseNat n)
  let p ← expect "primorial" (parseAzNat p)
  expectEq "primorial" (AzNat.primorial n) p

/-- `p_n# = p`, for Malachite's `Natural::product_of_first_n_primes(n)`. -/
def checkProductOfFirstNPrimes (line : String) : Verdict := do
  let (n, p) ← match line.splitOn "# = " with
    | [n, p] => pure (n, p)
    | _ => fail "not a `p_n# = p` line"
  if !n.startsWith "p_" then fail "not a `p_n# = p` line"
  let n ← expect "n" (parseNat (dropChars n 2))
  let p ← expect "product" (parseAzNat p)
  expectEq "product_of_first_n_primes" (AzNat.productOfFirstNPrimes n) p

/-- `bell_number(n) = b`, for Malachite's `Natural::bell_number(n)`. -/
def checkBellNumber : String → Verdict := checkIndexed "bell_number" AzNat.bellNumber

/-- `bell_numbers_prefix(n) = [B(0), …, B(n - 1)]`, for Malachite's `bell_numbers_prefix(n)`. -/
def checkBellNumbersPrefix : String → Verdict :=
  checkIndexedList "bell_numbers_prefix" AzNat.bellNumbersPrefix

/-- `exhaustive_bell_numbers().take(n) = [B(0), …, B(n - 1)]`, for the first `n` outputs of
Malachite's `exhaustive_bell_numbers()` iterator: `AzNat.exhaustiveBellNumbers`, the stream. -/
def checkExhaustiveBellNumbers : String → Verdict :=
  checkIndexedList "exhaustive_bell_numbers().take" fun n => AzNat.exhaustiveBellNumbers.take n

/-- `landau_function_prefix(n) = [g(0), …, g(n - 1)]`, for Malachite's
`landau_function_prefix(n)`. -/
def checkLandauFunctionPrefix : String → Verdict :=
  checkIndexedList "landau_function_prefix" AzNat.landauFunctionPrefix

/-- `tangent_numbers_prefix(n) = [T(1), …, T(n)]`, for Malachite's `tangent_numbers_prefix(n)`. -/
def checkTangentNumbersPrefix : String → Verdict :=
  checkIndexedList "tangent_numbers_prefix" fun n => (AzNat.tangentNumbers n).toList

/-! ### Vectors -/

/-- The elements of a vector of naturals as `stripRef` leaves Malachite's `(a, b, …)`: `a, b, …`,
or the empty string for the 0-dimensional vector. -/
def parseNatVectorBody (s : String) : Option (List AzNat) :=
  if (trim s).isEmpty then some [] else (splitTopLevel s ',').mapM fun x => parseAzNat (trim x)

/-- `v.dot_sign(w) = o`, for Malachite's `NaturalVector::dot_sign`. -/
def checkNatDotSign (line : String) : Verdict := do
  let (v, args, res) ← expect "a `v.dot_sign(w) = o` line" (methodCall line "dot_sign")
  let w ← match args with
    | [w] => pure w
    | _ => fail "dot_sign takes one argument"
  let vs ← expect "v" (parseNatVectorBody v)
  let ws ← expect "w" (parseNatVectorBody w)
  let o ← expect "ordering" (parseOrdering res)
  if h : ws.length = vs.length then
    let vv : AzVector AzNat vs.length := AzVector.ofList vs rfl
    let wv : AzVector AzNat vs.length := AzVector.ofList ws h
    expectEq "dot_sign" (orderingName (AzNat.dotSign vv wv)) (orderingName o)
  else
    disagree "the vectors have different dimensions"

/-- The elements of a vector of integers as `stripRef` leaves Malachite's `(a, b, …)`. -/
def parseIntVectorBody (s : String) : Option (List AzInt) :=
  if (trim s).isEmpty then some [] else (splitTopLevel s ',').mapM fun x => parseAzInt (trim x)

/-- `v.dot_sign(w) = o`, for Malachite's `IntegerVector::dot_sign`. -/
def checkIntDotSign (line : String) : Verdict := do
  let (v, args, res) ← expect "a `v.dot_sign(w) = o` line" (methodCall line "dot_sign")
  let w ← match args with
    | [w] => pure w
    | _ => fail "dot_sign takes one argument"
  let vs ← expect "v" (parseIntVectorBody v)
  let ws ← expect "w" (parseIntVectorBody w)
  let o ← expect "ordering" (parseOrdering res)
  if h : ws.length = vs.length then
    let vv : AzVector AzInt vs.length := AzVector.ofList vs rfl
    let wv : AzVector AzInt vs.length := AzVector.ofList ws h
    expectEq "dot_sign" (orderingName (AzInt.dotSign vv wv)) (orderingName o)
  else
    disagree "the vectors have different dimensions"

/-- The elements of a vector of rationals as `stripRef` leaves Malachite's `(a, b, …)`. -/
def parseRatVectorBody (s : String) : Option (List AzRat) :=
  if (trim s).isEmpty then some [] else (splitTopLevel s ',').mapM fun x => parseAzRat (trim x)

/-- `v.dot_sign(w) = o`, for Malachite's `RationalVector::dot_sign`. -/
def checkRatDotSign (line : String) : Verdict := do
  let (v, args, res) ← expect "a `v.dot_sign(w) = o` line" (methodCall line "dot_sign")
  let w ← match args with
    | [w] => pure w
    | _ => fail "dot_sign takes one argument"
  let vs ← expect "v" (parseRatVectorBody v)
  let ws ← expect "w" (parseRatVectorBody w)
  let o ← expect "ordering" (parseOrdering res)
  if h : ws.length = vs.length then
    let vv : AzVector AzRat vs.length := AzVector.ofList vs rfl
    let wv : AzVector AzRat vs.length := AzVector.ofList ws h
    expectEq "dot_sign" (orderingName (AzRat.dotSign vv wv)) (orderingName o)
  else
    disagree "the vectors have different dimensions"

/-! ### Sums and products -/

/-- `name([x, …]) = r` for a fold `f` over a list of naturals: Malachite's `Natural::sum` and
`Natural::product`, which take iterators and are printed with the list they consumed. -/
def checkListFold (name : String) (f : List AzNat → AzNat) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}([x, …]) = r` line" (functionCall line name)
  let xs ← match args with
    | [xs] => pure xs
    | _ => fail s!"{name} takes one list"
  let xs ← expect "list" (parseList xs >>= parseAzNats)
  let r ← expect "result" (parseAzNat res)
  expectEq name (f xs) r

def checkSum : String → Verdict := checkListFold "sum" AzNat.sum

def checkProduct : String → Verdict := checkListFold "product" AzNat.product

/-! ### More combinatorics and powers of 2 -/

/-- `x.next_power_of_2() = p`: `AzNat.nextPowerOf2`, the least power of 2 at least `x`, with
`0 ↦ 1`. -/
def checkNextPowerOf2 (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.next_power_of_2() = p` line"
    (methodCall line "next_power_of_2")
  if !args.isEmpty then fail "next_power_of_2 takes no arguments"
  let x ← expect "x" (parseAzNat x)
  let p ← expect "p" (parseAzNat res)
  expectEq "next_power_of_2" (AzNat.nextPowerOf2 x) p

/-- `bernoulli_number_denominator(n) = d`: `AzNat.bernoulliNumberDenominator`, proven equal to the
denominator of Mathlib's `bernoulli n`. -/
def checkBernoulliNumberDenominator (line : String) : Verdict := do
  let (args, res) ← expect "a `bernoulli_number_denominator(n) = d` line"
    (functionCall line "bernoulli_number_denominator")
  let n ← match args with
    | [n] => expect "n" (parseNat n)
    | _ => fail "bernoulli_number_denominator takes one argument"
  let d ← expect "d" (parseAzNat res)
  expectEq "bernoulli_number_denominator" (AzNat.bernoulliNumberDenominator n) d

/-- `[n, k] = c`: `AzNat.unsignedStirlingFirst`, proven equal to Mathlib's
`Nat.stirlingFirst`. -/
def checkUnsignedStirlingFirst (line : String) : Verdict := do
  let (lhs, res) ← expect "an `[n, k] = c` line" (splitEquals line)
  let (n, k) ← match parseList lhs with
    | some [n, k] => pure (n, k)
    | _ => fail "not an `[n, k]` left-hand side"
  let n ← expect "n" (parseNat n)
  let k ← expect "k" (parseNat k)
  let c ← expect "c" (parseAzNat res)
  expectEq "unsigned_stirling_number_of_the_first_kind" (AzNat.unsignedStirlingFirst n k) c

/-- `S(n, k) = s`: `AzNat.stirlingSecond`, proven equal to Mathlib's `Nat.stirlingSecond`. -/
def checkStirlingSecond (line : String) : Verdict := do
  let (args, res) ← expect "an `S(n, k) = s` line" (functionCall line "S")
  let (n, k) ← match args with
    | [n, k] => pure (n, k)
    | _ => fail "S takes two arguments"
  let n ← expect "n" (parseNat n)
  let k ← expect "k" (parseNat k)
  let s ← expect "s" (parseAzNat res)
  expectEq "stirling_number_of_the_second_kind" (AzNat.stirlingSecond n k) s

end Azurite.Oracle
