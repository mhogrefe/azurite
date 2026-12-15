/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzFloat
import Azurite.AzBigExpFloat.Float64
import Azurite.AzBigExpFloat.Float32
import Azurite.AzBigExpFloat.NatFloat
import Azurite.AzBigExpFloat.NatPrimitiveFloat
import Azurite.AzRat.LogBase
import Azurite.AzRat.Shift
import Azurite.AzBigExpFloat.Sum
import Azurite.AzBigExpFloat.Product
import Azurite.AzBigExpFloat.AddMul
import Azurite.AzBigExpFloat.AddMulRat
import Azurite.AzBigExpFloat.MulAddMul
import Azurite.AzBigExpFloat.MulAddMulRat

/-!
# Checks for the conversions between Malachite's `Natural` and the primitive floats

Malachite prints an `f32` or `f64` as the shortest decimal that reads back to it (Rust's `Display`,
through `NiceFloat`). The oracle reads such a decimal back exactly: the decimal is an exact rational
(`AzRat.fromSci`), and the float it denotes is the IEEE 754 binary format's nearest value to that
rational, ties to even, subnormals included (`ieeeNearest`). Values are then compared as values,
so the precision an `AzBigExpFloat` happens to carry does not matter.

The conversions themselves are computed with Azurite: a natural becomes an exact `AzBigExpFloat`
(`ofAzNat`) and is rounded to the format with `AzBigExpFloat.toFloat64` (for `f64`, with its proven
IEEE rounding) or `setPrecRound` (for `f32`, where a natural can never be subnormal), and a float
becomes a natural through its exact rational value and `AzRat.round`. Overflow follows IEEE 754:
the natural is rounded to the format's precision first, and only a rounded value above the largest
finite float overflows, to `∞` under `Nearest`, `Ceiling`, and `Up` and to the largest finite float
under `Floor` and `Down`.

A negative float, `-∞` included, converts to the natural 0, above the input, under `Down`,
`Ceiling`, and `Nearest`, as Malachite documents; under the other modes it panics.

The demos for the two float types print the same lines, so each type has its own modes, the
format being part of the mode.
-/

namespace Azurite.Oracle

open Azurite

/-- An IEEE 754 binary format: precision `p`, the largest `AzBigExpFloat` exponent of a finite value
`emax` (`1024` for `f64`, so that values are below `2^1024`), and the exponent of the smallest
subnormal, `2^qmin`. -/
structure BinaryFormat where
  p : Nat
  emax : Int
  qmin : Int
  name : String

def binary64 : BinaryFormat := { p := 53, emax := 1024, qmin := -1074, name := "f64" }

def binary32 : BinaryFormat := { p := 24, emax := 128, qmin := -149, name := "f32" }

/-- The largest finite value of the format, `(1 - 2^-p) · 2^emax`. -/
def BinaryFormat.maxFinite (fmt : BinaryFormat) : AzBigExpFloat :=
  AzBigExpFloat.mkFinite true (AzInt.ofInt fmt.emax) fmt.p (AzNat.lowMask fmt.p)

/-- The value of the format nearest to `q`, ties to even, with subnormals: `q` is rounded to `p`
bits in the normal range and to a multiple of `2^qmin` below it. Overflow does not arise for the
decimals the demos print, which all denote finite floats. -/
def ieeeNearest (fmt : BinaryFormat) (q : AzRat) : AzBigExpFloat :=
  if q.num == (0 : AzNat) then .zero
  else
    let e2 := AzRat.floorLogBaseAbs 2 q
    -- bits from the leading one down to the `2^qmin` place
    let bitsAboveQuantum := e2 - fmt.qmin + 1
    if bitsAboveQuantum ≥ fmt.p then (AzBigExpFloat.ofAzRatRound q fmt.p .Nearest).1
    else if bitsAboveQuantum ≥ 1 then
      (AzBigExpFloat.ofAzRatRound q bitsAboveQuantum.toNat .Nearest).1
    else
      -- below the smallest subnormal: it, or zero (a tie at half of it goes to zero, the even
      -- one); the comparison with the halfway point `2^(qmin - 1)` is exact
      let half : AzRat := (1 : AzRat) >>> (1 - fmt.qmin).toNat
      if AzRat.cmp (AzRat.abs q) half == .gt then
        AzBigExpFloat.mkFinite q.sign (AzInt.ofInt (fmt.qmin + 1)) 1 1
      else .zero

/-- A float as Malachite prints it, read as the value of the format it denotes. -/
def parsePrimitiveFloat (fmt : BinaryFormat) (s : String) : Option AzBigExpFloat :=
  match trim s with
  | "NaN" => some .nan
  | "Infinity" => some (.infinity true)
  | "-Infinity" => some (.infinity false)
  | s => (AzRat.fromSci s 10).map (ieeeNearest fmt)

/-- Equality of values (not of representations): `NaN` equals itself here, since both sides print
it the same way. -/
def sameValue (a b : AzBigExpFloat) : Bool :=
  (a.isNaN && b.isNaN) || AzBigExpFloat.partialCompare a b == some .eq

def expectSameFloat (what : String) (computed printed : AzBigExpFloat) : Verdict :=
  if sameValue computed printed then .ok ()
  else
    disagree s!"{what}: Azurite computed {AzBigExpFloat.toHexString computed}, Malachite \
      printed {AzBigExpFloat.toHexString printed}"

/-! ### Natural to float -/

/-- `n` rounded to the format in mode `m` (`AzNat.toFloatRound` / `toFloat32Round`), read back
exactly, with how it compares with `n`. -/
def naturalToFloat (fmt : BinaryFormat) (n : AzNat) (m : RoundingMode) : AzBigExpFloat × Ordering :=
  if fmt.p == 24 then
    let r := AzNat.toFloat32Round n m
    (AzBigExpFloat.ofFloat32 r.1, r.2)
  else
    let r := AzNat.toFloatRound n m
    (AzBigExpFloat.ofFloat64 r.1, r.2)

/-- Whether the natural is exactly a value of the format (`AzNat.convertibleToFloat`). -/
def naturalFitsFloat (fmt : BinaryFormat) (n : AzNat) : Bool :=
  if fmt.p == 24 then AzNat.convertibleToFloat32 n else AzNat.convertibleToFloat n

/-- A float of the format rounded to a natural (`AzNat.ofFloatRound` / `ofFloat32Round`); the
parsed `AzBigExpFloat` is a value of the format, so the conversion to it is exact. -/
def naturalFromFloat (fmt : BinaryFormat) (f : AzBigExpFloat) (m : RoundingMode) :
    Option (AzNat × Ordering) :=
  if fmt.p == 24 then AzNat.ofFloat32Round (AzBigExpFloat.toFloat32 f) m
  else AzNat.ofFloatRound (AzBigExpFloat.toFloat64 f) m

/-- A float of the format as a natural, exactly (`AzNat.ofFloat?` / `ofFloat32?`). -/
def naturalFromFloat? (fmt : BinaryFormat) (f : AzBigExpFloat) : Option AzNat :=
  if fmt.p == 24 then AzNat.ofFloat32? (AzBigExpFloat.toFloat32 f)
  else AzNat.ofFloat? (AzBigExpFloat.toFloat64 f)

/-- The format named at the start of a line (`f32::…`) or at its end (`… an f32`). -/
def formatOfName : String → Option BinaryFormat
  | "f32" => some binary32
  | "f64" => some binary64
  | _ => none

/-- `T::rounding_from(&n, rm) = (f, o)`, `T::try_from(&n) = Ok(f)`/`Err(…)`,
`T::exact_from(&n) = f`, or `n is convertible to an T`/`is not convertible`, for `T` either float
type. -/
def checkNatToFloat (line : String) : Verdict := do
  if line.endsWith " f32" || line.endsWith " f64" then
    let (n, t, expected) ←
      match line.splitOn " is not convertible to an ", line.splitOn " is convertible to an " with
      | [n, t], _ => pure (n, t, false)
      | _, [n, t] => pure (n, t, true)
      | _, _ => fail "not a convertibility line"
    let fmt ← expect "float type" (formatOfName t)
    let n ← expect "n" (parseAzNat n)
    expectEq "convertible_from" (naturalFitsFloat fmt n) expected
  else
    let (lhs, rhs) ← expect "a `T::…(&n) = r` line" (splitEquals line)
    let (t, rest) ← match lhs.splitOn "::" with
      | [t, rest] => pure (t, rest)
      | _ => fail "not a `T::…` call"
    let fmt ← expect "float type" (formatOfName t)
    let call := s!"{rest} = {rhs}"
    match functionCall call "rounding_from", functionCall call "try_from",
        functionCall call "exact_from" with
    | some ([n, rm], res), _, _ =>
      let n ← expect "n" (parseAzNat n)
      let rm ← expect "rounding mode" (parseRounding rm)
      let (f, o) ← expect "(float, ordering)" (parseTuple2 res)
      let f ← expect "float" (parsePrimitiveFloat fmt f)
      let o ← expect "ordering" (parseOrdering o)
      let (r, ro) ← match rm with
        | .mode m => pure (naturalToFloat fmt n m)
        | .exact =>
          let (r, ro) := naturalToFloat fmt n .Nearest
          if ro != .eq then disagree "Malachite printed an Exact conversion that rounds"
          pure (r, ro)
      expectSameFloat s!"{t}::rounding_from" r f
      expectEq s!"{t}::rounding_from ordering" (orderingName ro) (orderingName o)
    | _, some ([n], res), _ =>
      let n ← expect "n" (parseAzNat n)
      if trim res == "Err(PrimitiveFloatFromNaturalError)" then
        expectEq s!"{t}::try_from" (naturalFitsFloat fmt n) false
      else
        let res ← expect "Ok(f)" (if res.startsWith "Ok(" && res.endsWith ")" then
          some (dropRightChars (dropChars res 3) 1) else none)
        let f ← expect "float" (parsePrimitiveFloat fmt res)
        if !naturalFitsFloat fmt n then disagree s!"{t}::try_from: {n} is not exactly a float"
        expectSameFloat s!"{t}::try_from" (naturalToFloat fmt n .Nearest).1 f
    | _, _, some ([n], res) =>
      let n ← expect "n" (parseAzNat n)
      let f ← expect "float" (parsePrimitiveFloat fmt res)
      if !naturalFitsFloat fmt n then disagree s!"{t}::exact_from: {n} is not exactly a float"
      expectSameFloat s!"{t}::exact_from" (naturalToFloat fmt n .Nearest).1 f
    | _, _, _ => fail "not a natural-to-float line"

/-! ### Float to natural -/

/-- `Natural::rounding_from(f, rm) = (n, o)`, `Natural::try_from(f) = Ok(n)`/`Err(…)`,
`Natural::exact_from(f) = n`, or `f is convertible to a Natural`/`is not`, for floats of the
format `fmt` (the lines do not name the type, so the mode does). -/
def checkNatFromFloat (fmt : BinaryFormat) (line : String) : Verdict := do
  if line.endsWith " convertible to a Natural" then
    let (f, expected) ←
      match line.splitOn " is not convertible to a Natural",
          line.splitOn " is convertible to a Natural" with
      | [f, ""], _ => pure (f, false)
      | _, [f, ""] => pure (f, true)
      | _, _ => fail "not a convertibility line"
    let f ← expect "float" (parsePrimitiveFloat fmt f)
    expectEq "convertible_from" (naturalFromFloat? fmt f).isSome expected
  else
    match functionCall line "Natural::rounding_from", functionCall line "Natural::try_from",
        functionCall line "Natural::exact_from" with
    | some ([f, rm], res), _, _ =>
      let f ← expect "float" (parsePrimitiveFloat fmt f)
      let rm ← expect "rounding mode" (parseRounding rm)
      let (n, o) ← expect "(natural, ordering)" (parseTuple2 res)
      let n ← expect "n" (parseAzNat n)
      let o ← expect "ordering" (parseOrdering o)
      -- a negative value, `-∞` included, is 0 (above it) under `Down`, `Ceiling`, and `Nearest`;
      -- Malachite documents a panic under the other modes (and under `Exact` for a non-integer),
      -- which is `none` here, so such a line is a disagreement
      let computed := match rm with
        | .mode m => naturalFromFloat fmt f m
        | .exact => (naturalFromFloat? fmt f).map (·, Ordering.eq)
      match computed with
      | some (z, zo) => expectEq "rounding_from" (pairString z zo) (pairString n o)
      | none => disagree "rounding_from: Malachite printed an input that should panic"
    | _, some ([f], res), _ =>
      let f ← expect "float" (parsePrimitiveFloat fmt f)
      let computed : String := match f.toAzRat? with
        | none => "Err(FloatInfiniteOrNan)"
        | some q =>
          if !q.sign then "Err(FloatNegative)"
          else match naturalFromFloat? fmt f with
            | some n => s!"Ok({n})"
            | none => "Err(FloatNonIntegerOrOutOfRange)"
      expectEq "try_from" computed (trim res)
    | _, _, some ([f], res) =>
      let f ← expect "float" (parsePrimitiveFloat fmt f)
      let n ← expect "n" (parseAzNat res)
      match naturalFromFloat? fmt f with
      | some c => expectEq "exact_from" c n
      | none => disagree "exact_from of a non-natural float"
    | _, _, _ => fail "not a float-to-natural line"

def checkNatFromF32 : String → Verdict := checkNatFromFloat binary32

def checkNatFromF64 : String → Verdict := checkNatFromFloat binary64

/-! ### Scientific mantissa and exponent -/

/-- `AzNat.sciMantissaAndExponentRound` / `…32`, the mantissa read back exactly. -/
def sciMantissaAndExponent (fmt : BinaryFormat) (n : AzNat) (m : RoundingMode) :
    Option (AzBigExpFloat × Int × Ordering) :=
  if fmt.p == 24 then
    (AzNat.sciMantissaAndExponentRound32 n m).map fun r =>
      (AzBigExpFloat.ofFloat32 r.1, (r.2.1 : Int), r.2.2)
  else
    (AzNat.sciMantissaAndExponentRound n m).map fun r =>
      (AzBigExpFloat.ofFloat64 r.1, (r.2.1 : Int), r.2.2)

/-- `AzNat.ofSciMantissaAndExponentRound` / `…32` for a mantissa of the format. -/
def ofSciRound (fmt : BinaryFormat) (m : AzBigExpFloat) (e : Nat) (md : RoundingMode) :
    Option (AzNat × Ordering) :=
  if fmt.p == 24 then AzNat.ofSciMantissaAndExponentRound32 (AzBigExpFloat.toFloat32 m) e md
  else AzNat.ofSciMantissaAndExponentRound (AzBigExpFloat.toFloat64 m) e md

/-- `AzNat.ofSciMantissaAndExponentExact` / `…32`. -/
def ofSciExact (fmt : BinaryFormat) (m : AzBigExpFloat) (e : Nat) : Option AzNat :=
  if fmt.p == 24 then AzNat.ofSciMantissaAndExponentExact32 (AzBigExpFloat.toFloat32 m) e
  else AzNat.ofSciMantissaAndExponentExact (AzBigExpFloat.toFloat64 m) e

/-- The lines of the `sci_mantissa_and_exponent` family for floats of the format `fmt`. -/
def checkNatSci (fmt : BinaryFormat) (line : String) : Verdict := do
  match functionCall line "sci_mantissa_and_exponent_round",
      functionCall line "sci_mantissa_and_exponent", functionCall line "sci_mantissa",
      functionCall line "sci_exponent" with
  | some ([n, rm], res), _, _, _ =>
    let n ← expect "n" (parseAzNat n)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← expect "result" (parseOption res)
    let computed := match rm with
      | .mode m => sciMantissaAndExponent fmt n m
      | .exact => (sciMantissaAndExponent fmt n .Nearest).filter (·.2.2 == .eq)
    match computed, printed with
    | none, none => pure ()
    | some (cm, ce, co), some t =>
      let (pm, pe, po) ← expect "(m, e, o)" (parseTuple3 t)
      let pm ← expect "mantissa" (parsePrimitiveFloat fmt pm)
      let pe ← expect "exponent" (parseInt pe)
      let po ← expect "ordering" (parseOrdering po)
      expectSameFloat "sci_mantissa_and_exponent_round" cm pm
      expectEq "sci exponent" ce pe
      expectEq "sci ordering" (orderingName co) (orderingName po)
    | c, _ => disagree s!"sci_mantissa_and_exponent_round: Azurite has \
        {if c.isSome then "a result" else "none"}, Malachite printed {res}"
  | _, some ([n], res), _, _ =>
    let n ← expect "n" (parseAzNat n)
    let (pm, pe) ← expect "(m, e)" (parseTuple2 res)
    let pm ← expect "mantissa" (parsePrimitiveFloat fmt pm)
    let pe ← expect "exponent" (parseInt pe)
    let (cm, ce, _) ← expect "a positive n" (sciMantissaAndExponent fmt n .Nearest)
    expectSameFloat "sci_mantissa_and_exponent" cm pm
    expectEq "sci exponent" ce pe
  | _, _, some ([n], res), _ =>
    let n ← expect "n" (parseAzNat n)
    let pm ← expect "mantissa" (parsePrimitiveFloat fmt res)
    let (cm, _, _) ← expect "a positive n" (sciMantissaAndExponent fmt n .Nearest)
    expectSameFloat "sci_mantissa" cm pm
  | _, _, _, some ([n], res) =>
    let n ← expect "n" (parseAzNat n)
    let pe ← expect "exponent" (parseInt res)
    let (_, ce, _) ← expect "a positive n" (sciMantissaAndExponent fmt n .Nearest)
    expectEq "sci_exponent" ce pe
  | _, _, _, _ =>
    match functionCall line "Natural::from_sci_mantissa_and_exponent_round",
        functionCall line "Natural::from_sci_mantissa_and_exponent" with
    | some ([m, e, rm], res), _ =>
      let m ← expect "mantissa" (parsePrimitiveFloat fmt m)
      let e ← expect "exponent" (parseNat e)
      let rm ← expect "rounding mode" (parseRounding rm)
      let printed ← expect "result" (parseOption res)
      let computed : Option (AzNat × Ordering) := match rm with
        | .mode md => ofSciRound fmt m e md
        | .exact => (ofSciExact fmt m e).map (·, Ordering.eq)
      let computedStr := match computed with
        | some (n, o) => s!"Some({pairString n o})"
        | none => "None"
      let printedStr ← match printed with
        | some t => do
          let (n, o) ← expect "(n, o)" (parseTuple2 t)
          let n ← expect "n" (parseAzNat n)
          let o ← expect "o" (parseOrdering o)
          pure s!"Some({pairString n o})"
        | none => pure "None"
      expectEq "from_sci_mantissa_and_exponent_round" computedStr printedStr
    | _, some ([m, e], res) =>
      let m ← expect "mantissa" (parsePrimitiveFloat fmt m)
      let e ← expect "exponent" (parseNat e)
      let printed ← expect "result" (parseOption res)
      let printed ← match printed with
        | some n => expect "n" ((parseAzNat n).map some)
        | none => pure none
      let computed := (ofSciRound fmt m e .Nearest).map (·.1)
      expectEq "from_sci_mantissa_and_exponent" (optionString computed) (optionString printed)
    | _, _ => fail "not a sci-mantissa line"

def checkNatSciF32 : String → Verdict := checkNatSci binary32

def checkNatSciF64 : String → Verdict := checkNatSci binary64

/-! ### Correctly rounded `f64` sums and products -/

/-- Whether a printed primitive float is `-0.0`, a sign the values do not carry. -/
def isNegativeZeroString (s : String) : Bool := trim s == "-0.0" || trim s == "-0"

/-- Whether a Lean `Float` is a zero with the sign bit set. -/
def isNegZeroFloat (r : Float) : Bool := r == 0 && 1 / r < 0

/-- A printed `f64` as a Lean `Float`, keeping the sign of a zero, which `v`, an `AzBigExpFloat`,
does not carry. -/
def signedFloat64 (v : AzBigExpFloat) (s : String) : Float :=
  if isNegativeZeroString s then -0.0 else AzBigExpFloat.toFloat64 v

/-- Azurite's `f64` result `r` against the printed one: the value, and the sign of a zero. -/
def expectSameF64 (name : String) (r : Float) (printed : AzBigExpFloat) (res : String) :
    Verdict := do
  expectSameFloat name (AzBigExpFloat.ofFloat64 r) printed
  if r == 0 && isNegZeroFloat r != isNegativeZeroString res then
    disagree s!"{name}: Azurite computed {if isNegZeroFloat r then "-0.0" else "0.0"}, Malachite \
      printed {trim res}"

/-- `name([x, …]) = z` for Malachite's `primitive_float_sum` and `primitive_float_product` on
`f64`s, against Azurite's `sumFloat64` or `productFloat64`, which round the exact result once to
binary64 with IEEE 754's rules, subnormals and overflow included, and give a zero the sign
Malachite documents. -/
def checkF64ListFold (name : String) (f : List Float → Float) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}([…]) = z` line" (functionCall line name)
  let xs ← match args with
    | [xs] => expect "list" (parseList xs)
    | _ => fail s!"{name} takes one argument"
  let xs ← xs.mapM fun x => do
    pure (signedFloat64 (← expect "x" (parsePrimitiveFloat binary64 x)) x)
  let printed ← expect "z" (parsePrimitiveFloat binary64 res)
  expectSameF64 name (f xs) printed res

def checkF64Sum : String → Verdict :=
  checkF64ListFold "primitive_float_sum" AzBigExpFloat.sumFloat64

def checkF64Product : String → Verdict :=
  checkF64ListFold "primitive_float_product" AzBigExpFloat.productFloat64

/-! ### Correctly rounded `f64` fused multiply-add and multiply-subtract -/

/-- `name(x, y, z) = r` for Malachite's `primitive_float_add_mul` and `primitive_float_sub_mul` on
`f64`s (and their forms with a rational `z`, parsed by `parseZ`): against Azurite's `addMulFloat64`,
`subMulFloat64`, and the rational forms, IEEE 754's correctly rounded `fma` and its subtracting
form, with the signs of zeros as Malachite documents them. -/
def checkF64FusedWith {β : Type} (name : String) (parseZ : String → Option β)
    (f : Float → Float → β → Float) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}(x, y, z) = r` line" (functionCall line name)
  let (xs, ys, zs) ← match args with
    | [x, y, z] => pure (x, y, z)
    | _ => fail s!"{name} takes three arguments"
  let x ← expect "x" (parsePrimitiveFloat binary64 xs)
  let y ← expect "y" (parsePrimitiveFloat binary64 ys)
  let z ← expect "z" (parseZ zs)
  let printed ← expect "r" (parsePrimitiveFloat binary64 res)
  expectSameF64 name (f (signedFloat64 x xs) (signedFloat64 y ys) z) printed res

/-- A printed `f64` operand as a signed Lean `Float`. -/
def parseSignedF64 (s : String) : Option Float :=
  (parsePrimitiveFloat binary64 s).map fun v => signedFloat64 v s

def checkF64AddMul : String → Verdict :=
  checkF64FusedWith "primitive_float_add_mul" parseSignedF64 AzBigExpFloat.addMulFloat64

def checkF64SubMul : String → Verdict :=
  checkF64FusedWith "primitive_float_sub_mul" parseSignedF64 AzBigExpFloat.subMulFloat64

def checkF64AddMulRational : String → Verdict :=
  checkF64FusedWith "primitive_float_add_mul_rational" parseAzRat AzBigExpFloat.addMulRatFloat64

def checkF64SubMulRational : String → Verdict :=
  checkF64FusedWith "primitive_float_sub_mul_rational" parseAzRat AzBigExpFloat.subMulRatFloat64

/-- `name(x, y, z, w) = r` for Malachite's `primitive_float_mul_add_mul` and
`primitive_float_mul_sub_mul` on `f64`s (and their forms with a rational `w`, parsed by `parseW`),
against Azurite's `mulAddMulFloat64`, `mulSubMulFloat64`, and the rational forms. -/
def checkF64Fused4With {β : Type} (name : String) (parseW : String → Option β)
    (f : Float → Float → Float → β → Float) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}(x, y, z, w) = r` line" (functionCall line name)
  let (xs, ys, zs, ws) ← match args with
    | [x, y, z, w] => pure (x, y, z, w)
    | _ => fail s!"{name} takes four arguments"
  let x ← expect "x" (parsePrimitiveFloat binary64 xs)
  let y ← expect "y" (parsePrimitiveFloat binary64 ys)
  let z ← expect "z" (parsePrimitiveFloat binary64 zs)
  let w ← expect "w" (parseW ws)
  let printed ← expect "r" (parsePrimitiveFloat binary64 res)
  expectSameF64 name (f (signedFloat64 x xs) (signedFloat64 y ys) (signedFloat64 z zs) w) printed
    res

def checkF64MulAddMul : String → Verdict :=
  checkF64Fused4With "primitive_float_mul_add_mul" parseSignedF64 AzBigExpFloat.mulAddMulFloat64

def checkF64MulSubMul : String → Verdict :=
  checkF64Fused4With "primitive_float_mul_sub_mul" parseSignedF64 AzBigExpFloat.mulSubMulFloat64

def checkF64MulAddMulRational : String → Verdict :=
  checkF64Fused4With "primitive_float_mul_add_mul_rational" parseAzRat
    AzBigExpFloat.mulAddMulRatFloat64

def checkF64MulSubMulRational : String → Verdict :=
  checkF64Fused4With "primitive_float_mul_sub_mul_rational" parseAzRat
    AzBigExpFloat.mulSubMulRatFloat64


/-! ### Comparison of a natural with a primitive float -/

/-- `n` compared with the printed float `s` (value `v`), with Azurite's function for the float's
type: `partialCompareFloat` for an `f64`, `partialCompareFloat32` for an `f32`, or their `Abs`
forms (`abs := true`). A printed `-0.0` is passed as a negative zero. -/
def natComparePrimFloat (fmt : BinaryFormat) (abs : Bool) (n : AzNat) (v : AzBigExpFloat)
    (s : String) : Option Ordering :=
  if fmt.name == "f32" then
    let f : Float32 := if isNegativeZeroString s then -0.0 else AzBigExpFloat.toFloat32 v
    if abs then n.partialCompareAbsFloat32 f else n.partialCompareFloat32 f
  else
    let f := signedFloat64 v s
    if abs then n.partialCompareAbsFloat f else n.partialCompareFloat f

/-- Whether `n` equals the printed float `s`: `beqFloat`, `beqFloat32`, or their `eqAbs` forms. -/
def natEqPrimFloat (fmt : BinaryFormat) (abs : Bool) (n : AzNat) (v : AzBigExpFloat)
    (s : String) : Bool :=
  if fmt.name == "f32" then
    let f : Float32 := if isNegativeZeroString s then -0.0 else AzBigExpFloat.toFloat32 v
    if abs then n.eqAbsFloat32 f else n.beqFloat32 f
  else
    let f := signedFloat64 v s
    if abs then n.eqAbsFloat f else n.beqFloat f

/-- Strips the bars of `|x|` when `abs` is set. -/
def unbar (abs : Bool) (s : String) : Except Failure String :=
  let s := trim s
  if !abs then pure s
  else if s.startsWith "|" && s.endsWith "|" && s.length ≥ 2 then
    pure (dropRightChars (dropChars s 1) 1)
  else fail "an operand is not between bars"

/-- A comparison line of the `partial_cmp` demos (`abs := false`: `n < f`, `n = f`, `n > f`) or
the `partial_cmp_abs` demos (`|n| < |f|` and so on), with the natural first (`first := true`) or
the float first; or `n is not comparable with f` (no bars), for a `NaN`. -/
def checkNatCmpPrimFloat (fmt : BinaryFormat) (abs first : Bool) (line : String) : Verdict := do
  let (x, y, o) ← match line.splitOn " is not comparable with " with
    | [x, y] => pure (x, y, (none : Option Ordering))
    | _ => do
      let (x, y, o) ← comparisonLine line
      pure ((← unbar abs x), (← unbar abs y), some o)
  let (n, f) := if first then (x, y) else (y, x)
  let n ← expect "n" (parseAzNat n)
  let v ← expect s!"an {fmt.name}" (parsePrimitiveFloat fmt f)
  let c := natComparePrimFloat fmt abs n v f
  let c := if first then c else c.map Ordering.swap
  let name := fun (c : Option Ordering) => c.elim "none" orderingName
  expectEq (if abs then "partial_cmp_abs" else "partial_cmp") (name c) (name o)

/-- An equality line of the `partial_eq` demos (`n = f`, `n ≠ f`) or the `eq_abs` demos
(`|n| = |f|`, `|n| ≠ |f|`), natural first or float first. -/
def checkNatEqPrimFloat (fmt : BinaryFormat) (abs first : Bool) (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← unbar abs x
  let y ← unbar abs y
  let (n, f) := if first then (x, y) else (y, x)
  let n ← expect "n" (parseAzNat n)
  let v ← expect s!"an {fmt.name}" (parsePrimitiveFloat fmt f)
  expectEq (if abs then "eq_abs" else "partial_eq") (natEqPrimFloat fmt abs n v f) e

/-- The checks of naturals against primitive floats, eight per format `t` (`f32`, `f64`):
`az_nat_cmp_float_t`, `az_nat_eq_float_t`, `az_nat_cmp_abs_float_t`, and `az_nat_eq_abs_float_t`
with the natural first, and each with `_rev` with the float first. -/
def natPrimFloatChecks : List (String × (String → Verdict)) :=
  [binary32, binary64].flatMap fun fmt =>
    [(s!"az_nat_cmp_float_{fmt.name}", checkNatCmpPrimFloat fmt false true),
      (s!"az_nat_cmp_float_{fmt.name}_rev", checkNatCmpPrimFloat fmt false false),
      (s!"az_nat_eq_float_{fmt.name}", checkNatEqPrimFloat fmt false true),
      (s!"az_nat_eq_float_{fmt.name}_rev", checkNatEqPrimFloat fmt false false),
      (s!"az_nat_cmp_abs_float_{fmt.name}", checkNatCmpPrimFloat fmt true true),
      (s!"az_nat_cmp_abs_float_{fmt.name}_rev", checkNatCmpPrimFloat fmt true false),
      (s!"az_nat_eq_abs_float_{fmt.name}", checkNatEqPrimFloat fmt true true),
      (s!"az_nat_eq_abs_float_{fmt.name}_rev", checkNatEqPrimFloat fmt true false)]

end Azurite.Oracle
