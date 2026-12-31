/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzBigExponentFloat
import Azurite.Oracle.AzGaussianRat
import Azurite.AzComplexBigExpFloat.SinhCosh
import Azurite.AzComplexFloat.Agm
import Azurite.AzComplexFloat.Arith
import Azurite.AzComplexFloat.Beta
import Azurite.AzComplexFloat.LnBeta
import Azurite.AzComplexFloat.Cis
import Azurite.AzComplexFloat.Compound
import Azurite.AzComplexFloat.Digamma
import Azurite.AzComplexFloat.Exp
import Azurite.AzComplexFloat.Fused
import Azurite.AzComplexFloat.Gamma
import Azurite.AzComplexFloat.GaussianRat
import Azurite.AzComplexFloat.GaussianRatPow
import Azurite.AzComplexFloat.Gudermannian
import Azurite.AzComplexFloat.InvHyp
import Azurite.AzComplexFloat.InvRecip
import Azurite.AzComplexFloat.InvTrig
import Azurite.AzComplexFloat.LambertW
import Azurite.AzComplexFloat.Ln
import Azurite.AzComplexFloat.LnGamma
import Azurite.AzComplexFloat.LogBase
import Azurite.AzComplexFloat.Polar
import Azurite.AzComplexFloat.Pow
import Azurite.AzComplexFloat.PowBase
import Azurite.AzComplexFloat.PowFloatGaussianRat
import Azurite.AzComplexFloat.PowGaussianRat
import Azurite.AzComplexFloat.Product
import Azurite.AzComplexFloat.Recip
import Azurite.AzComplexFloat.RecipHyp
import Azurite.AzComplexFloat.RecipTrig
import Azurite.AzComplexFloat.ReciprocalGamma
import Azurite.AzComplexFloat.Root
import Azurite.AzComplexFloat.SinCos
import Azurite.AzComplexFloat.SinhCosh
import Azurite.AzComplexFloat.Sqrt
import Azurite.AzComplexFloat.Tan
import Azurite.AzComplexFloat.TreeT
import Azurite.AzComplexFloat.TrigGaussianRat
import Azurite.AzComplexFloat.WrightOmega

/-!
# Checks for Malachite's `ComplexFloat` and `ComplexBigExponentFloat`

The demos of the two complex types print lines of a few shapes, for hundreds of operations and
their variants. So there is one reader for the shapes, and a table for each type that gives, for
each operation, the types of its arguments, the shape of its result, and Azurite's function.

A line is read in these steps:

* An in-place line is rewritten as the out-of-place line it stands for (`assignmentAsCall`, and
  `pairAssignmentAsCall` for the functions that write a second result through a `&mut` argument),
  and the suffixes that name an ownership variant are dropped.
* `x op y`, `-(x)`, `(x).f(…)`, and `Type::f(…)` all become a name and a list of arguments. The
  receiver is the first argument.
* The suffix `_prec_round`, `_prec`, or `_round` says which of the precisions and rounding modes
  follow the operation's own arguments. Without a suffix the rounding is to the nearest value.
* The operation is the first one in the table with that name whose arguments can be read.

A `ComplexFloat` prints the precisions of its parts, and a plain or `_round` line has the precision
that Malachite documents (`PrecisionRule`). A plain operation of a `ComplexBigExponentFloat` is exact:
it is checked by rounding Azurite's result to the precision of Malachite's, which must be exact.

Every part of every result is compared, with its `Ordering`, including the sign of a zero.
-/

namespace Azurite.Oracle

open Azurite

/-- One of the two complex types: its parts, and how they are printed. -/
structure ComplexKind where
  /-- The type of a part. -/
  F : Type
  /-- The complex type. -/
  C : Type
  typeName : String
  make : F → F → C
  re : C → F
  im : C → F
  zero : F
  parse : String → Option F
  render : F → String
  same : F → F → Bool
  isZero : F → Bool
  precision : F → Option Nat
  /-- Whether the operators and the other plain forms of the arithmetic operations are exact. -/
  exactPlain : Bool

/-- The parts of a printed complex number, as strings: `a`, `bi`, or `a+bi`, where the `i` follows
a `*` if `b` is `NaN` or infinite. A part that is a positive zero is omitted, unless both are. -/
def splitComplex (s : String) : Option (Option String × Option String) := do
  let s := trim s
  if !s.endsWith "i" then return (some s, none)
  let body := dropRightChars s 1
  let body := if body.endsWith "*" then dropRightChars body 1 else body
  let cs := body.toList.toArray
  -- the last sign that is neither at the start nor in an exponent
  let mut cut := 0
  for i in [1:cs.size] do
    if (cs[i]! == '+' || cs[i]! == '-') && cs[i - 1]! != 'E' then cut := i
  if cut == 0 then return (none, some body)
  let a := String.ofList (cs.extract 0 cut).toList
  let b := String.ofList (cs.extract cut cs.size).toList
  return (some a, some (if b.startsWith "+" then dropChars b 1 else b))

/-- A printed complex number. A written `0x0.0` next to another part is rejected, since Malachite
omits it. -/
def ComplexKind.parseC (K : ComplexKind) (s : String) : Option K.C := do
  let part (s : String) : Option K.F := do
    guard (s != "0x0.0")
    K.parse s
  match ← splitComplex s with
  | (some a, none) => pure (K.make (← K.parse a) K.zero)
  | (none, some b) => pure (K.make K.zero (← part b))
  | (some a, some b) => pure (K.make (← part a) (← part b))
  | (none, none) => none

/-- The types of an operation's own arguments. -/
inductive ArgType where
  /-- the complex type -/
  | complex
  | gaussianRational
  /-- the real type of the parts -/
  | float
  | rational
  | integer
  /-- a `u64`: a period, or the base of a logarithm -/
  | period
  /-- a list of numbers of the complex type, possibly as an iterator -/
  | complexList

/-- An argument that has been read. -/
inductive Arg (K : ComplexKind) where
  | complex (z : K.C)
  | gaussianRational (q : AzGaussianRat)
  | float (x : K.F)
  | rational (q : AzRat)
  | integer (n : AzInt)
  | period (u : UInt64)
  | complexList (zs : List K.C)

def ComplexKind.parseArg (K : ComplexKind) (s : String) : ArgType → Option (Arg K)
  | .complex => .complex <$> K.parseC s
  | .gaussianRational => .gaussianRational <$> parseAzGaussianRat s
  | .float => .float <$> K.parse s
  | .rational => .rational <$> parseAzRat s
  | .integer => .integer <$> parseAzInt s
  | .period => do
    let n ← parseNat s
    guard (n < 2 ^ 64)
    pure (.period (UInt64.ofNat n))
  | .complexList => do
    let s := trim (stripRef s)
    let s := [".into_iter()", ".iter()"].foldl (init := s) fun s e =>
      if s.endsWith e then dropRightChars s e.length else s
    let l ← parseList s
    .complexList <$> l.mapM K.parseC

/-- The shape of a result: `z`, a real `x`, the real pair of a polar form `(r, t)`, or a pair of
complex numbers. With orderings, these are `(z, o, o)`, `(x, o)`, `(r, t, o, o)`, and
`(z, w, (o, o), (o, o))`. -/
inductive ResultShape where
  | complex
  | real
  | polar
  | complexPair
deriving BEq

/-- Azurite's results: each real number with its ordering, in the order of printing. -/
abbrev Parts (K : ComplexKind) : Type := List (K.F × Ordering)

/-- A function of two precisions and two rounding modes; if the result is real, the second ones are
ignored. -/
abbrev Evaluator (K : ComplexKind) : Type :=
  Nat → Nat → RoundingMode → RoundingMode → Parts K

/-- The precision of each part of a plain or `_round` result: the largest one of all the arguments'
parts; the largest one of their corresponding parts; or that of the corresponding part of the only
complex argument, where a part without a precision uses that of the other; or the largest one of the
complex arguments' parts, for a function whose real argument is a base. -/
inductive PrecisionRule where
  | largest
  | partwise
  | borrowed
  | complexOnly

structure ComplexOp (K : ComplexKind) where
  names : List String
  args : List ArgType
  shape : ResultShape := .complex
  precisions : PrecisionRule := .largest
  /-- `none` if the arguments don't have the types in `args`. -/
  eval : List (Arg K) → Option (Evaluator K)

/-- `x := X; x.f_assign(&mut w, a, …) = o; x = Z, w = W`, or the same without orderings, as
`(X).f(a, …) = (Z, W, o)` or `(X).f(a, …) = (Z, W)`. -/
def pairAssignmentAsCall (line : String) : Option String := do
  let [a, b, c] := (line.splitOn "; ").map trim | none
  guard (a.startsWith "x := " && b.startsWith "x." && c.startsWith "x = ")
  let [name, rest] := b.splitOn "(&mut " | none
  let (call, o) := match splitEquals b with
    | some (_, o) => (((splitEquals rest).map Prod.fst).getD rest, some o)
    | none => (rest, none)
  guard (call.endsWith ")")
  let w :: args := splitArgs (dropRightChars call 1) | none
  let [z, w'] := (dropChars c 4).splitOn s!", {w} = " | none
  let o := match o with
    | some o => s!", {dropRightChars (dropChars (trim o) 1) 1}"
    | none => ""
  pure s!"({dropChars a 5}).{dropChars name 2}({", ".intercalate args}) = ({z}, {w'}{o})"

/-- A line as the name of an operation, its arguments, and the printed result. -/
def readCall (typeName line : String) : Option (String × List String × String) := do
  let line := (pairAssignmentAsCall line <|> assignmentAsCall line).getD line
  let line := stripCalledOwnershipSuffixes line
  let (lhs, res) ← splitEquals line
  let lhs := trim lhs
  if lhs.startsWith s!"{typeName}::" then
    let call := dropChars lhs (typeName.length + 2)
    let name := (call.splitOn "(").headD ""
    guard (call.endsWith ")")
    return (name, splitArgs (dropRightChars (dropChars call (name.length + 1)) 1), res)
  if lhs.startsWith "-(" && isWrapped (dropChars lhs 1) '(' ')' then
    return ("neg", [stripRef (dropChars lhs 1)], res)
  if lhs.startsWith "|" && lhs.endsWith "|" then
    return ("abs", [dropRightChars (dropChars lhs 1) 1], res)
  for (op, name) in [(" + ", "add"), (" - ", "sub"), (" * ", "mul"), (" / ", "div"),
      (" << ", "shl"), (" >> ", "shr")] do
    if let [x, y] := lhs.splitOn op then return (name, [stripRef x, stripRef y], res)
  -- `(x).f(a, …)`, where x may be `&x`
  let some k := (lhs.splitOn ").").head? | none
  let recv := k ++ ")"
  let call := dropChars lhs (recv.length + 1)
  let name := (call.splitOn "(").headD ""
  guard (!name.isEmpty && name.toList.all isIdentChar && call.endsWith ")")
  return (name, stripRef recv :: splitArgs (dropRightChars (dropChars call (name.length + 1)) 1), res)

/-- Which precisions and rounding modes a name's suffix announces. -/
inductive Suffix where
  | precRound
  | prec
  | round
  | plain

def splitSuffix (name : String) : List (String × Suffix) :=
  let suffixes := [("_prec_round", Suffix.precRound), ("_prec", .prec), ("_round", .round)]
  let split := suffixes.filterMap fun (s, k) =>
    if name.endsWith s then some (dropRightChars name s.length, k) else none
  split.take 1 ++ [(name, .plain)]

/-- The printed parts of a result, and its orderings unless the line is plain. -/
def ComplexKind.parseResult (K : ComplexKind) (shape : ResultShape) (plain : Bool) (s : String) :
    Except Failure (List K.F × Option (List Ordering)) := do
  let complex (s : String) : Except Failure (List K.F) := do
    let z ← expect "a complex result" (K.parseC s)
    pure [K.re z, K.im z]
  let real (s : String) : Except Failure K.F := expect "a real result" (K.parse s)
  let ord (s : String) : Except Failure Ordering := expect "an ordering" (parseOrdering s)
  let items ← if plain && (shape == .complex || shape == .real) then pure [s] else do
    if !isWrapped (trim s) '(' ')' then fail "the result is not a tuple"
    pure ((splitTopLevel (dropRightChars (dropChars (trim s) 1) 1) ',').map trim)
  -- an in-place line's orderings are a pair of their own
  let items := match shape, items with
    | .complex, [z, os] => z :: (match parseTuple2 os with | some (o, o') => [o, o'] | none => [os])
    | _, _ => items
  match shape, plain, items with
  | .complex, true, [z] => return (← complex z, none)
  | .complex, false, [z, o, o'] => return (← complex z, some [← ord o, ← ord o'])
  | .real, true, [x] => return ([← real x], none)
  | .real, false, [x, o] => return ([← real x], some [← ord o])
  | .polar, true, [r, t] => return ([← real r, ← real t], none)
  | .polar, false, [r, t, o, o'] => return ([← real r, ← real t], some [← ord o, ← ord o'])
  | .complexPair, true, [z, w] => return ((← complex z) ++ (← complex w), none)
  | .complexPair, false, [z, w, os, os'] =>
    let (a, b) ← expect "orderings" (parseTuple2 os)
    let (c, d) ← expect "orderings" (parseTuple2 os')
    return ((← complex z) ++ (← complex w), some [← ord a, ← ord b, ← ord c, ← ord d])
  | _, _, _ => fail "the result does not have the expected number of parts"

/-- The precisions of a plain or `_round` result. -/
def ComplexKind.plainPrecisions (K : ComplexKind) (rule : PrecisionRule) (args : List (Arg K)) :
    Nat × Nat :=
  let largest (ps : List (Option Nat)) : Nat := max 1 ((ps.filterMap id).foldl max 0)
  let res := args.flatMap fun
    | .complex z => [K.precision (K.re z)]
    | .complexList zs => zs.map fun z => K.precision (K.re z)
    | .float x => [K.precision x]
    | _ => []
  let ims := args.flatMap fun
    | .complex z => [K.precision (K.im z)]
    | .complexList zs => zs.map fun z => K.precision (K.im z)
    | _ => []
  match rule with
  | .largest => let p := largest (res ++ ims); (p, p)
  | .complexOnly =>
    let p := largest (ims ++ args.flatMap fun | .complex z => [K.precision (K.re z)] | _ => [])
    (p, p)
  | .partwise => (largest res, largest ims)
  | .borrowed =>
    let (a, b) := (largest res, largest ims)
    (if res.all (·.isNone) then b else a, if ims.all (·.isNone) then a else b)

/-- Checks a line of any operation in the table. -/
def ComplexKind.check (K : ComplexKind) (table : List (ComplexOp K)) (line : String) : Verdict := do
  let (fullName, args, res) ← expect "a complex-float line" (readCall K.typeName line)
  -- the first reading of the name and arguments that the table has
  let readings := (splitSuffix fullName).flatMap fun (name, suffix) =>
    (table.filter (·.names.contains name)).filterMap fun op => do
      let n := op.args.length
      guard (args.length ≥ n)
      let own ← ((args.take n).zip op.args).mapM fun (s, t) => K.parseArg s t
      let f ← op.eval own
      pure (name, suffix, op, own, f, args.drop n)
  let some (name, suffix, op, own, f, rest) := readings.head?
    | fail s!"no operation `{fullName}` takes these arguments"
  let isReal := op.shape == .real
  let nat (s : String) : Except Failure Nat := do
    let p ← expect "a precision" (parseNat s)
    if p == 0 then fail "a zero precision"
    pure p
  let mode (s : String) : Except Failure Rounding := expect "a rounding mode" (parseRounding s)
  let nearest := Rounding.mode .Nearest
  let isPlain := suffix matches .plain
  let (printed, orderings) ← K.parseResult op.shape isPlain res
  let (p, q) := K.plainPrecisions op.precisions own
  let (p, q, m, n) ← match suffix, isReal, rest with
    | .precRound, false, [p, q, m, n] => pure (← nat p, ← nat q, ← mode m, ← mode n)
    | .precRound, true, [p, m] => pure (← nat p, 1, ← mode m, nearest)
    | .prec, false, [p, q] => pure (← nat p, ← nat q, nearest, nearest)
    | .prec, true, [p] => pure (← nat p, 1, nearest, nearest)
    | .round, false, [m, n] => pure (p, q, ← mode m, ← mode n)
    | .round, true, [m] => pure (p, 1, ← mode m, nearest)
    | .plain, _, [] => pure (p, q, nearest, nearest)
    | _, _, _ => fail "unexpected precisions or rounding modes"
  let isExact := isPlain && K.exactPlain
  -- An exact result is exact when rounded to its own precision.
  let own (i : Nat) := ((printed[i]?.bind K.precision).getD 1)
  let (p, q) := if isExact then (own 0, own 1) else (p, q)
  let computed := f p q (roundingModeOf m) (roundingModeOf n)
  if computed.length != printed.length then fail "Azurite's result has another number of parts"
  for ((x, o), i) in computed.zipIdx do
    let z ← expect "a part" printed[i]?
    let what := s!"{name}, part {i}"
    let rm := if i % 2 == 0 then m else n
    if (rm matches .exact) || isExact then
      if o != .eq then disagree s!"{what}: Malachite printed an exact result that rounds"
    if !K.same x z then
      disagree s!"{what}: Azurite computed {K.render x}, Malachite printed {K.render z}"
    if let some os := orderings then
      let o' ← expect "an ordering" os[i]?
      if o != o' then
        disagree s!"{what}: Azurite's ordering is {orderingName o}, Malachite's {orderingName o'}"

/-! ### The tables -/

section

variable {K : ComplexKind}

/-- A rounded complex number as a list of parts. -/
def cparts (r : K.C × Ordering × Ordering) : Parts K :=
  [(K.re r.1, r.2.1), (K.im r.1, r.2.2)]

def unaryOp (names : List String) (f : K.C → Nat → Nat → RoundingMode → RoundingMode →
    K.C × Ordering × Ordering) (precisions : PrecisionRule := .largest) : ComplexOp K :=
  { names, args := [.complex], precisions,
    eval := fun | [.complex z] => some fun p q m n => cparts (f z p q m n) | _ => none }

def binaryOpC (names : List String) (f : K.C → K.C → Nat → Nat → RoundingMode → RoundingMode →
    K.C × Ordering × Ordering) (precisions : PrecisionRule := .largest) : ComplexOp K :=
  { names, args := [.complex, .complex], precisions,
    eval := fun | [.complex z, .complex w] => some fun p q m n => cparts (f z w p q m n) | _ => none }

def complexRatOp (names : List String) (f : K.C → AzGaussianRat → Nat → Nat → RoundingMode →
    RoundingMode → K.C × Ordering × Ordering) (precisions : PrecisionRule := .largest) : ComplexOp K :=
  { names, args := [.complex, .gaussianRational], precisions,
    eval := fun
      | [.complex z, .gaussianRational w] => some fun p q m n => cparts (f z w p q m n)
      | _ => none }

def ratComplexOp (names : List String) (f : AzGaussianRat → K.C → Nat → Nat → RoundingMode →
    RoundingMode → K.C × Ordering × Ordering) (precisions : PrecisionRule := .largest) : ComplexOp K :=
  { names, args := [.gaussianRational, .complex], precisions,
    eval := fun
      | [.gaussianRational w, .complex z] => some fun p q m n => cparts (f w z p q m n)
      | _ => none }

def ratOp (names : List String) (f : AzGaussianRat → Nat → Nat → RoundingMode → RoundingMode →
    K.C × Ordering × Ordering) : ComplexOp K :=
  { names, args := [.gaussianRational],
    eval := fun
      | [.gaussianRational w] => some fun p q m n => cparts (f w p q m n)
      | _ => none }

def fusedRatOp (names : List String) (f : K.C → K.C → AzGaussianRat → Nat → Nat → RoundingMode →
    RoundingMode → K.C × Ordering × Ordering) : ComplexOp K :=
  { names, args := [.complex, .complex, .gaussianRational],
    eval := fun
      | [.complex x, .complex z, .gaussianRational w] =>
        some fun p q m n => cparts (f x z w p q m n)
      | _ => none }

/-- An operation with a real result. -/
def realOp (names : List String) (args : List ArgType)
    (f : List (Arg K) → Option (Nat → RoundingMode → K.F × Ordering)) : ComplexOp K :=
  { names, args, shape := .real, eval := fun as => (f as).map fun g p _ m _ => [g p m] }

/-- An operation with the shape of a polar form. -/
def polarOp (names : List String) (args : List ArgType)
    (f : List (Arg K) → Option (Nat → Nat → RoundingMode → RoundingMode →
      K.F × K.F × Ordering × Ordering)) : ComplexOp K :=
  { names, args, shape := .polar,
    eval := fun as => (f as).map fun g p q m n =>
      let (r, t, o, o') := g p q m n
      [(r, o), (t, o')] }

/-- An operation with a complex result and other arguments than the ones above. -/
def complexOp (names : List String) (args : List ArgType)
    (f : List (Arg K) → Option (Nat → Nat → RoundingMode → RoundingMode →
      K.C × Ordering × Ordering)) : ComplexOp K :=
  { names, args, eval := fun as => (f as).map fun g p q m n => cparts (g p q m n) }

/-- A shift, by `k` if `sign` is the identity. `f x k p m` is `x * 2 ^ k`, rounded. -/
def shiftOp (names : List String) (sign : AzInt → AzInt)
    (f : K.F → AzInt → Nat → RoundingMode → K.F × Ordering) : ComplexOp K :=
  { names, args := [.complex, .integer], precisions := .partwise,
    eval := fun
      | [.complex z, .integer k] =>
        some fun p q m n => [f (K.re z) (sign k) p m, f (K.im z) (sign k) q n]
      | _ => none }

/-- Rounding to other precisions. -/
def roundOp (names : List String)
    (f : K.F → AzInt → Nat → RoundingMode → K.F × Ordering) : ComplexOp K :=
  { names, args := [.complex],
    eval := fun
      | [.complex z] => some fun p q m n => [f (K.re z) 0 p m, f (K.im z) 0 q n]
      | _ => none }

/-- A pair of functions computed together. -/
def pairOp (names : List String) (f : K.C → Nat → Nat → RoundingMode → RoundingMode →
    (K.C × Ordering × Ordering) × (K.C × Ordering × Ordering)) : ComplexOp K :=
  { names, args := [.complex], shape := .complexPair,
    eval := fun
      | [.complex z] => some fun p q m n => let (r, s) := f z p q m n; cparts r ++ cparts s
      | _ => none }

/-- A pair of functions of a Gaussian rational computed together. -/
def pairRatOp (names : List String) (f : AzGaussianRat → Nat → Nat → RoundingMode → RoundingMode →
    (K.C × Ordering × Ordering) × (K.C × Ordering × Ordering)) : ComplexOp K :=
  { names, args := [.gaussianRational], shape := .complexPair,
    eval := fun
      | [.gaussianRational w] =>
        some fun p q m n => let (r, s) := f w p q m n; cparts r ++ cparts s
      | _ => none }

end

/-- `ComplexFloat`, whose parts are `AzFloat`s: with precisions, signed zeros, and a limited range
of exponents. -/
@[reducible] def complexFloatKind : ComplexKind where
  F := AzFloat
  C := AzComplexFloat
  typeName := "ComplexFloat"
  make := fun a b => ⟨a, b⟩
  re := (·.re)
  im := (·.im)
  zero := .posZero
  parse := parseFloatHex
  render := azFloatHexString
  same := (· == ·)
  isZero := (·.isZero)
  precision := (·.precision?)
  exactPlain := false

/-- `ComplexBigExponentFloat`, whose parts are `AzBigExpFloat`s: compared by value. -/
@[reducible] def complexBigExponentFloatKind : ComplexKind where
  F := AzBigExpFloat
  C := AzComplexBigExpFloat
  typeName := "ComplexBigExponentFloat"
  make := fun a b => ⟨a, b⟩
  re := (·.re)
  im := (·.im)
  zero := .zero
  parse := parseBigExponentFloatHex
  render := AzBigExpFloat.toHexString
  same := sameFloatValue
  isZero := (·.isZero)
  precision := (·.precision?)
  exactPlain := true

/-- `x * 2 ^ k`, rounded. -/
def shiftFloat (x : AzFloat) (k : AzInt) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzBigExpFloat.setPrecRound (x.big <<< k) p m) p m (!x.negZero)

/-- `x * 2 ^ k`, rounded. -/
def shiftBigExpFloat (x : AzBigExpFloat) (k : AzInt) (p : Nat) (m : RoundingMode) :
    AzBigExpFloat × Ordering :=
  AzBigExpFloat.setPrecRound (x <<< k) p m

/-- `1 / z`. Malachite documents the parts as `a / |z|²` and `-b / |z|²`, so an exact zero has the
sign of `a` or of `-b`, where a NaN is positive; that of `AzComplexFloat.gaussianRatDivPrecRound 1 z` is positive. -/
def reciprocalComplexFloat (z : AzComplexFloat) (p q : Nat) (m n : RoundingMode) :
    AzComplexFloat × Ordering × Ordering :=
  let (r, o, o') := AzComplexFloat.gaussianRatDivPrecRound 1 z p q m n
  let signed (x : AzFloat) (o : Ordering) (positive : Bool) : AzFloat :=
    if x.isZero && o == .eq then (if positive then .posZero else .negZero') else x
  (⟨signed r.re o z.re.signBit, signed r.im o' (!z.im.signBit)⟩, o, o')

def complexFloatTable : List (ComplexOp complexFloatKind) := [
  complexOp ["neg"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (AzComplexFloat.neg z, .eq, .eq) | _ => none,
  complexOp ["conjugate"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (AzComplexFloat.conj z, .eq, .eq) | _ => none,
  complexOp ["mul_i"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (⟨-z.im, z.re⟩, .eq, .eq) | _ => none,
  complexOp ["div_i"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (⟨z.im, -z.re⟩, .eq, .eq) | _ => none,
  binaryOpC ["add"] AzComplexFloat.addPrecRound (precisions := .partwise),
  binaryOpC ["sub"] AzComplexFloat.subPrecRound (precisions := .partwise),
  binaryOpC ["mul"] AzComplexFloat.mulPrecRound,
  binaryOpC ["div"] AzComplexFloat.divPrecRound,
  complexRatOp ["add_gaussian_rational", "add"] AzComplexFloat.addGaussianRatPrecRound
    (precisions := .borrowed),
  complexRatOp ["sub_gaussian_rational", "sub"] AzComplexFloat.subGaussianRatPrecRound
    (precisions := .borrowed),
  complexRatOp ["mul_gaussian_rational", "mul"] AzComplexFloat.mulGaussianRatPrecRound,
  complexRatOp ["div_gaussian_rational", "div"] AzComplexFloat.divGaussianRatPrecRound,
  ratComplexOp ["gaussian_rational_div", "div"] AzComplexFloat.gaussianRatDivPrecRound,
  ratComplexOp ["add"] (fun w z => AzComplexFloat.addGaussianRatPrecRound z w) (precisions := .borrowed),
  ratComplexOp ["mul"] (fun w z => AzComplexFloat.mulGaussianRatPrecRound z w),
  -- w - z = w + (-z)
  ratComplexOp ["sub"] (fun w z => AzComplexFloat.addGaussianRatPrecRound (AzComplexFloat.neg z) w)
    (precisions := .borrowed),
  complexOp ["mul_i_pow"] [.complex, .integer] fun
    | [.complex z, .integer n] => some fun _ _ _ _ => (match (n.toInt % 4).toNat with
      | 0 => z
      | 1 => ⟨-z.im, z.re⟩
      | 2 => AzComplexFloat.neg z
      | _ => ⟨z.im, -z.re⟩, .eq, .eq)
    | _ => none,
  shiftOp ["shl"] id shiftFloat,
  shiftOp ["shr"] AzInt.neg shiftFloat,
  roundOp ["set", "from_complex_float"] shiftFloat,
  fusedRatOp ["add_mul_gaussian_rational", "add_mul"] AzComplexFloat.addMulGaussianRatPrecRound,
  fusedRatOp ["sub_mul_gaussian_rational", "sub_mul"] AzComplexFloat.subMulGaussianRatPrecRound,
  unaryOp ["square"] AzComplexFloat.sqrPrecRound,
  unaryOp ["reciprocal"] reciprocalComplexFloat,
  unaryOp ["sqrt"] AzComplexFloat.sqrtPrecRound,
  ratOp ["sqrt_gaussian_rational"] AzComplexFloat.sqrtGaussianRatPrecRound,
  ratOp ["from_gaussian_rational"] AzComplexFloat.ofAzGaussianRatRound,
  complexOp ["from_gaussian_integer"] [.gaussianRational] fun
    | [.gaussianRational w] =>
      if w.den == 1 then some (AzComplexFloat.ofAzGaussianIntRound w.num) else none
    | _ => none,
  realOp ["abs"] [.complex] fun | [.complex z] => some (AzComplexFloat.absPrecRound z) | _ => none,
  realOp ["abs_squared"] [.complex] fun
    | [.complex z] => some (AzComplexFloat.absSquaredPrecRound z) | _ => none,
  realOp ["abs_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexFloat.absGaussianRatPrecRound w) | _ => none,
  realOp ["ln_abs_gamma"] [.complex] fun
    | [.complex z] => some (AzComplexFloat.lnAbsGammaPrecRound z) | _ => none,
  realOp ["ln_abs_gamma_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexFloat.lnAbsGammaGaussianRatPrecRound w) | _ => none,
  realOp ["arg"] [.complex] fun | [.complex z] => some (AzComplexFloat.argPrecRound z) | _ => none,
  realOp ["arg_pi"] [.complex] fun | [.complex z] => some (AzComplexFloat.argPiPrecRound z) | _ => none,
  realOp ["arg_with_period"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexFloat.argWithPeriodPrecRound z u) | _ => none,
  realOp ["arg_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexFloat.argGaussianRatPrecRound w) | _ => none,
  realOp ["arg_pi_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexFloat.argPiGaussianRatPrecRound w) | _ => none,
  realOp ["arg_with_period_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] => some (AzComplexFloat.argWithPeriodGaussianRatPrecRound w u)
    | _ => none,
  polarOp ["polar_form"] [.complex] fun
    | [.complex z] => some (AzComplexFloat.polarFormPrecRound z) | _ => none,
  polarOp ["polar_form_pi"] [.complex] fun
    | [.complex z] => some (AzComplexFloat.polarFormPiPrecRound z) | _ => none,
  polarOp ["polar_form_with_period"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexFloat.polarFormWithPeriodPrecRound z u) | _ => none,
  polarOp ["polar_form_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexFloat.polarFormGaussianRatPrecRound w) | _ => none,
  polarOp ["polar_form_pi_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexFloat.polarFormPiGaussianRatPrecRound w) | _ => none,
  polarOp ["polar_form_with_period_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] =>
      some (AzComplexFloat.polarFormWithPeriodGaussianRatPrecRound w u)
    | _ => none,
  complexOp ["from_polar_form"] [.float, .float] fun
    | [.float r, .float t] => some (AzComplexFloat.fromPolarFormPrecRound r t) | _ => none,
  complexOp ["from_polar_form_pi"] [.float, .float] fun
    | [.float r, .float t] => some (AzComplexFloat.fromPolarFormPiPrecRound r t) | _ => none,
  complexOp ["from_polar_form_with_period"] [.float, .float, .period] fun
    | [.float r, .float t, .period u] => some (AzComplexFloat.fromPolarFormWithPeriodPrecRound r t u)
    | _ => none,
  complexOp ["from_polar_form_rational"] [.rational, .rational] fun
    | [.rational r, .rational t] => some (AzComplexFloat.fromPolarFormRatPrecRound r t) | _ => none,
  complexOp ["from_polar_form_pi_rational"] [.rational, .rational] fun
    | [.rational r, .rational t] => some (AzComplexFloat.fromPolarFormPiRatPrecRound r t) | _ => none,
  complexOp ["from_polar_form_with_period_rational"] [.rational, .rational, .period] fun
    | [.rational r, .rational t, .period u] =>
      some (AzComplexFloat.fromPolarFormWithPeriodRatPrecRound r t u)
    | _ => none,
  complexOp ["add_mul"] [.complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z] => some (AzComplexFloat.addMulPrecRound x y z) | _ => none,
  complexOp ["sub_mul"] [.complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z] => some (AzComplexFloat.subMulPrecRound x y z) | _ => none,
  complexOp ["mul_add_mul"] [.complex, .complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z, .complex w] => some (AzComplexFloat.mulAddMulPrecRound x y z w) | _ => none,
  complexOp ["mul_add_mul_gaussian_rational", "mul_add_mul"] [.complex, .complex, .complex, .gaussianRational] fun
    | [.complex x, .complex y, .complex z, .gaussianRational w] => some (AzComplexFloat.mulAddMulGaussianRatPrecRound x y z w) | _ => none,
  complexOp ["mul_sub_mul"] [.complex, .complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z, .complex w] => some (AzComplexFloat.mulSubMulPrecRound x y z w) | _ => none,
  complexOp ["mul_sub_mul_gaussian_rational", "mul_sub_mul"] [.complex, .complex, .complex, .gaussianRational] fun
    | [.complex x, .complex y, .complex z, .gaussianRational w] => some (AzComplexFloat.mulSubMulGaussianRatPrecRound x y z w) | _ => none,
  { complexOp ["sum"] [.complexList] fun
    | [.complexList xs] => some (AzComplexFloat.sumPrecRound xs) | _ => none with precisions := .partwise },
  complexOp ["product"] [.complexList] fun
    | [.complexList xs] => some (AzComplexFloat.productPrecRound xs) | _ => none,
  complexOp ["dot"] [.complexList, .complexList] fun
    | [.complexList xs, .complexList ys] => some (AzComplexFloat.dotPrecRound xs ys) | _ => none,
  unaryOp ["reciprocal_sqrt"] AzComplexFloat.rsqrtPrecRound,
  ratOp ["reciprocal_sqrt_gaussian_rational"] AzComplexFloat.rsqrtGaussianRatPrecRound]

/-- The rest of the operations of `complexFloatTable`, starting with the logarithms: a single list would be too long
to elaborate. -/
def complexFloatExponentialTable : List (ComplexOp complexFloatKind) := [
  unaryOp ["log_base_2"] AzComplexFloat.log2PrecRound,
  ratOp ["log_base_2_gaussian_rational"] AzComplexFloat.log2GaussianRatPrecRound,
  unaryOp ["log_base_10"] AzComplexFloat.log10PrecRound,
  ratOp ["log_base_10_gaussian_rational"] AzComplexFloat.log10GaussianRatPrecRound,
  complexOp ["log_base"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexFloat.logBasePrecRound z u) | _ => none,
  complexOp ["log_base_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] => some (AzComplexFloat.logBaseGaussianRatPrecRound w u) | _ => none,
  complexOp ["log_base_power_of_2"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexFloat.logBasePow2PrecRound z k) | _ => none,
  complexOp ["log_base_power_of_2_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexFloat.logBasePow2GaussianRatPrecRound w k) | _ => none,
  complexOp ["log_base", "log_base_rational_base"] [.complex, .rational] fun
    | [.complex z, .rational b] => some (AzComplexFloat.logBaseRatBasePrecRound z b) | _ => none,
  complexOp ["log_base_gaussian_rational_rational_base"] [.gaussianRational, .rational] fun
    | [.gaussianRational w, .rational b] => some (AzComplexFloat.logBaseRatBaseGaussianRatPrecRound w b)
    | _ => none,
  { complexOp ["log_base", "log_base_float_base"] [.complex, .float] fun
    | [.complex z, .float b] => some (AzComplexFloat.logBaseFloatPrecRound z b)
    | _ => none with precisions := .complexOnly },
  complexOp ["log_base_gaussian_rational_float_base"] [.gaussianRational, .float] fun
    | [.gaussianRational w, .float b] => some (AzComplexFloat.logBaseFloatGaussianRatPrecRound w b)
    | _ => none,
  complexOp ["log_base_1_plus_x", "log_base_rational_base_1_plus_x"] [.complex, .rational] fun
    | [.complex z, .rational b] => some (AzComplexFloat.logBaseRatBaseP1PrecRound z b) | _ => none,
  complexOp ["log_base_rational_base_1_plus_x_gaussian_rational"] [.gaussianRational, .rational] fun
    | [.gaussianRational w, .rational b] => some (AzComplexFloat.logBaseRatBaseP1GaussianRatPrecRound w b)
    | _ => none,
  { complexOp ["log_base_1_plus_x", "log_base_float_base_1_plus_x"] [.complex, .float] fun
    | [.complex z, .float b] => some (AzComplexFloat.logBaseFloatP1PrecRound z b)
    | _ => none with precisions := .complexOnly },
  complexOp ["log_base_float_base_1_plus_x_gaussian_rational"] [.gaussianRational, .float] fun
    | [.gaussianRational w, .float b] => some (AzComplexFloat.logBaseFloatP1GaussianRatPrecRound w b)
    | _ => none,
  complexOp ["unsigned_pow"] [.period, .complex] fun
    | [.period u, .complex z] => some (AzComplexFloat.powBasePrecRound u z) | _ => none,
  complexOp ["unsigned_pow_gaussian_rational"] [.period, .gaussianRational] fun
    | [.period u, .gaussianRational w] => some (AzComplexFloat.powBaseGaussianRatPrecRound u w) | _ => none,
  complexOp ["unsigned_pow_x_minus_1"] [.period, .complex] fun
    | [.period u, .complex z] => some (AzComplexFloat.powBaseM1PrecRound u z) | _ => none,
  complexOp ["unsigned_pow_x_minus_1_gaussian_rational"] [.period, .gaussianRational] fun
    | [.period u, .gaussianRational w] => some (AzComplexFloat.powBaseM1GaussianRatPrecRound u w) | _ => none,
  unaryOp ["log_base_2_1_plus_x"] AzComplexFloat.log2P1PrecRound,
  ratOp ["log_base_2_1_plus_x_gaussian_rational"] AzComplexFloat.log2P1GaussianRatPrecRound,
  unaryOp ["log_base_10_1_plus_x"] AzComplexFloat.log10P1PrecRound,
  ratOp ["log_base_10_1_plus_x_gaussian_rational"] AzComplexFloat.log10P1GaussianRatPrecRound,
  complexOp ["log_base_1_plus_x"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexFloat.logBaseP1PrecRound z u) | _ => none,
  complexOp ["log_base_1_plus_x_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] => some (AzComplexFloat.logBaseP1GaussianRatPrecRound w u) | _ => none,
  complexOp ["log_base_power_of_2_1_plus_x"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexFloat.logBasePow2P1PrecRound z k) | _ => none,
  complexOp ["log_base_power_of_2_1_plus_x_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexFloat.logBasePow2P1GaussianRatPrecRound w k) | _ => none,
  unaryOp ["power_of_2_of_complex_float", "power_of_2"] AzComplexFloat.pow2PrecRound,
  ratOp ["power_of_2_gaussian_rational"] AzComplexFloat.pow2GaussianRatPrecRound,
  unaryOp ["power_of_2_x_minus_1"] AzComplexFloat.pow2M1PrecRound,
  ratOp ["power_of_2_x_minus_1_gaussian_rational"] AzComplexFloat.pow2M1GaussianRatPrecRound,
  unaryOp ["power_of_10_of_complex_float", "power_of_10"] AzComplexFloat.pow10PrecRound,
  ratOp ["power_of_10_gaussian_rational"] AzComplexFloat.pow10GaussianRatPrecRound,
  unaryOp ["power_of_10_x_minus_1"] AzComplexFloat.pow10M1PrecRound,
  ratOp ["power_of_10_x_minus_1_gaussian_rational"] AzComplexFloat.pow10M1GaussianRatPrecRound,
  unaryOp ["exp"] AzComplexFloat.expPrecRound,
  unaryOp ["exp_x_minus_1"] AzComplexFloat.expM1PrecRound,
  ratOp ["exp_gaussian_rational"] AzComplexFloat.expGaussianRatPrecRound,
  ratOp ["exp_x_minus_1_gaussian_rational"] AzComplexFloat.expM1GaussianRatPrecRound,
  unaryOp ["ln"] AzComplexFloat.lnPrecRound,
  unaryOp ["ln_1_plus_x"] AzComplexFloat.lnP1PrecRound,
  ratOp ["ln_gaussian_rational"] AzComplexFloat.lnGaussianRatPrecRound,
  ratOp ["ln_1_plus_x_gaussian_rational"] AzComplexFloat.lnP1GaussianRatPrecRound,
  binaryOpC ["pow"] AzComplexFloat.powPrecRound,
  complexOp ["pow_u", "pow_s", "pow_integer", "pow"] [.complex, .integer] fun
    | [.complex z, .integer n] => some (AzComplexFloat.powGaussianIntPrecRound z ⟨n, 0⟩) | _ => none,
  complexRatOp ["pow_gaussian_rational", "pow"] AzComplexFloat.powGaussianRatPrecRound,
  ratComplexOp ["gaussian_rational_pow"] AzComplexFloat.gaussianRatPowPrecRound,
  complexOp ["gaussian_rational_pow_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] =>
      some (AzComplexFloat.gaussianRatPowGaussianRatPrecRound z w)
    | _ => none,
  binaryOpC ["agm"] AzComplexFloat.agmPrecRound,
  complexOp ["agm_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexFloat.agmGaussianRatPrecRound z w) | _ => none,
  unaryOp ["cbrt"] AzComplexFloat.cbrtPrecRound,
  ratOp ["cbrt_gaussian_rational"] AzComplexFloat.cbrtGaussianRatPrecRound,
  complexOp ["root_u", "root_s", "root"] [.complex, .integer] fun
    | [.complex z, .integer n] => some (AzComplexFloat.rootPrecRound z n) | _ => none,
  complexOp ["root_u_gaussian_rational", "root_s_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer n] => some (AzComplexFloat.rootGaussianRatPrecRound w n) | _ => none,
  complexOp ["lambert_w"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexFloat.lambertWPrecRound z k) | _ => none,
  complexOp ["lambert_w_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexFloat.lambertWGaussianRatPrecRound w k) | _ => none,
  complexOp ["tree_t"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexFloat.treeTPrecRound z k) | _ => none,
  complexOp ["tree_t_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexFloat.treeTGaussianRatPrecRound w k) | _ => none,
  unaryOp ["wright_omega"] AzComplexFloat.wrightOmegaPrecRound,
  ratOp ["wright_omega_gaussian_rational"] AzComplexFloat.wrightOmegaGaussianRatPrecRound,
  unaryOp ["gamma"] AzComplexFloat.gammaPrecRound,
  ratOp ["gamma_gaussian_rational"] AzComplexFloat.gammaGaussianRatPrecRound,
  unaryOp ["reciprocal_gamma"] AzComplexFloat.reciprocalGammaPrecRound,
  ratOp ["reciprocal_gamma_gaussian_rational"] AzComplexFloat.reciprocalGammaGaussianRatPrecRound,
  unaryOp ["ln_gamma"] AzComplexFloat.lnGammaPrecRound,
  ratOp ["ln_gamma_gaussian_rational"] AzComplexFloat.lnGammaGaussianRatPrecRound,
  binaryOpC ["beta"] AzComplexFloat.betaPrecRound,
  complexRatOp ["beta_complex_float_gaussian_rational"] AzComplexFloat.betaFloatGaussianRatPrecRound,
  complexOp ["beta_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexFloat.betaGaussianRatPrecRound z w) | _ => none,
  binaryOpC ["ln_beta"] AzComplexFloat.lnBetaPrecRound,
  complexRatOp ["ln_beta_complex_float_gaussian_rational"]
    AzComplexFloat.lnBetaFloatGaussianRatPrecRound,
  complexOp ["ln_beta_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexFloat.lnBetaGaussianRatPrecRound z w)
    | _ => none,
  realOp ["ln_abs_beta"] [.complex, .complex] fun
    | [.complex z, .complex w] => some (AzComplexFloat.lnAbsBetaPrecRound z w) | _ => none,
  realOp ["ln_abs_beta_complex_float_gaussian_rational"] [.complex, .gaussianRational] fun
    | [.complex z, .gaussianRational w] => some (AzComplexFloat.lnAbsBetaFloatGaussianRatPrecRound z w)
    | _ => none,
  realOp ["ln_abs_beta_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexFloat.lnAbsBetaGaussianRatPrecRound z w)
    | _ => none,
  unaryOp ["digamma"] AzComplexFloat.digammaPrecRound,
  ratOp ["digamma_gaussian_rational"] AzComplexFloat.digammaGaussianRatPrecRound,
  unaryOp ["gudermannian"] AzComplexFloat.gdPrecRound,
  ratOp ["gudermannian_gaussian_rational"] AzComplexFloat.gdGaussianRatPrecRound,
  unaryOp ["inverse_gudermannian"] AzComplexFloat.gdInvPrecRound,
  ratOp ["inverse_gudermannian_gaussian_rational"] AzComplexFloat.gdInvGaussianRatPrecRound,
  complexOp ["compound"] [.complex, .integer] fun
    | [.complex z, .integer n] => some (AzComplexFloat.compoundPrecRound z n) | _ => none,
  complexOp ["compound_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer n] => some (AzComplexFloat.compoundGaussianRatPrecRound w n) | _ => none,
  unaryOp ["sin"] AzComplexFloat.sinPrecRound,
  unaryOp ["cos"] AzComplexFloat.cosPrecRound,
  unaryOp ["tan"] AzComplexFloat.tanPrecRound,
  unaryOp ["tanh"] AzComplexFloat.tanhPrecRound,
  unaryOp ["sec"] AzComplexFloat.secPrecRound,
  unaryOp ["csc"] AzComplexFloat.cscPrecRound,
  unaryOp ["cot"] AzComplexFloat.cotPrecRound,
  unaryOp ["sech"] AzComplexFloat.sechPrecRound,
  unaryOp ["csch"] AzComplexFloat.cschPrecRound,
  unaryOp ["coth"] AzComplexFloat.cothPrecRound,
  unaryOp ["asin"] AzComplexFloat.asinPrecRound,
  ratOp ["asin_gaussian_rational"] AzComplexFloat.asinGaussianRatPrecRound,
  unaryOp ["acos"] AzComplexFloat.acosPrecRound,
  ratOp ["acos_gaussian_rational"] AzComplexFloat.acosGaussianRatPrecRound,
  unaryOp ["atan"] AzComplexFloat.atanPrecRound,
  ratOp ["atan_gaussian_rational"] AzComplexFloat.atanGaussianRatPrecRound,
  unaryOp ["asinh"] AzComplexFloat.asinhPrecRound,
  ratOp ["asinh_gaussian_rational"] AzComplexFloat.asinhGaussianRatPrecRound,
  unaryOp ["acosh"] AzComplexFloat.acoshPrecRound,
  ratOp ["acosh_gaussian_rational"] AzComplexFloat.acoshGaussianRatPrecRound,
  unaryOp ["atanh"] AzComplexFloat.atanhPrecRound,
  ratOp ["atanh_gaussian_rational"] AzComplexFloat.atanhGaussianRatPrecRound,
  unaryOp ["acsc"] AzComplexFloat.acscPrecRound,
  ratOp ["acsc_gaussian_rational"] AzComplexFloat.acscGaussianRatPrecRound,
  unaryOp ["asec"] AzComplexFloat.asecPrecRound,
  ratOp ["asec_gaussian_rational"] AzComplexFloat.asecGaussianRatPrecRound,
  unaryOp ["acot"] AzComplexFloat.acotPrecRound,
  ratOp ["acot_gaussian_rational"] AzComplexFloat.acotGaussianRatPrecRound,
  unaryOp ["acsch"] AzComplexFloat.acschPrecRound,
  ratOp ["acsch_gaussian_rational"] AzComplexFloat.acschGaussianRatPrecRound,
  unaryOp ["asech"] AzComplexFloat.asechPrecRound,
  ratOp ["asech_gaussian_rational"] AzComplexFloat.asechGaussianRatPrecRound,
  unaryOp ["acoth"] AzComplexFloat.acothPrecRound,
  ratOp ["acoth_gaussian_rational"] AzComplexFloat.acothGaussianRatPrecRound,
  complexOp ["cis"] [.float] fun
    | [.float x] => some (AzComplexFloat.cisPrecRound x) | _ => none,
  complexOp ["cis_rational"] [.rational] fun
    | [.rational x] => some (AzComplexFloat.cisRatPrecRound x) | _ => none,
  complexOp ["cis_pi"] [.float] fun
    | [.float x] => some (AzComplexFloat.cisPiPrecRound x) | _ => none,
  complexOp ["cis_pi_rational"] [.rational] fun
    | [.rational x] => some (AzComplexFloat.cisPiRatPrecRound x) | _ => none,
  complexOp ["cis_with_period"] [.float, .period] fun
    | [.float x, .period u] => some (AzComplexFloat.cisWithPeriodPrecRound x u) | _ => none,
  complexOp ["cis_with_period_rational"] [.rational, .period] fun
    | [.rational x, .period u] => some (AzComplexFloat.cisRatWithPeriodPrecRound x u) | _ => none,
  unaryOp ["sinh"] AzComplexFloat.sinhPrecRound,
  unaryOp ["cosh"] AzComplexFloat.coshPrecRound,
  pairOp ["sin_cos"] AzComplexFloat.sinCosPrecRound,
  pairOp ["sinh_cosh"] AzComplexFloat.sinhCoshPrecRound,
  ratOp ["sin_gaussian_rational"] AzComplexFloat.sinGaussianRatPrecRound,
  ratOp ["cos_gaussian_rational"] AzComplexFloat.cosGaussianRatPrecRound,
  ratOp ["tan_gaussian_rational"] AzComplexFloat.tanGaussianRatPrecRound,
  ratOp ["sinh_gaussian_rational"] AzComplexFloat.sinhGaussianRatPrecRound,
  ratOp ["cosh_gaussian_rational"] AzComplexFloat.coshGaussianRatPrecRound,
  ratOp ["tanh_gaussian_rational"] AzComplexFloat.tanhGaussianRatPrecRound,
  ratOp ["sec_gaussian_rational"] AzComplexFloat.secGaussianRatPrecRound,
  ratOp ["csc_gaussian_rational"] AzComplexFloat.cscGaussianRatPrecRound,
  ratOp ["cot_gaussian_rational"] AzComplexFloat.cotGaussianRatPrecRound,
  ratOp ["sech_gaussian_rational"] AzComplexFloat.sechGaussianRatPrecRound,
  ratOp ["csch_gaussian_rational"] AzComplexFloat.cschGaussianRatPrecRound,
  ratOp ["coth_gaussian_rational"] AzComplexFloat.cothGaussianRatPrecRound,
  pairRatOp ["sin_cos_gaussian_rational"] AzComplexFloat.sinCosGaussianRatPrecRound,
  pairRatOp ["sinh_cosh_gaussian_rational"] AzComplexFloat.sinhCoshGaussianRatPrecRound]

def complexBigExponentFloatTable : List (ComplexOp complexBigExponentFloatKind) := [
  complexOp ["neg"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (AzComplexBigExpFloat.neg z, .eq, .eq) | _ => none,
  complexOp ["conjugate"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (AzComplexBigExpFloat.conj z, .eq, .eq) | _ => none,
  complexOp ["mul_i"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (⟨-z.im, z.re⟩, .eq, .eq) | _ => none,
  complexOp ["div_i"] [.complex] fun
    | [.complex z] => some fun _ _ _ _ => (⟨z.im, -z.re⟩, .eq, .eq) | _ => none,
  binaryOpC ["add"] AzComplexBigExpFloat.addPrecRound (precisions := .partwise),
  binaryOpC ["sub"] AzComplexBigExpFloat.subPrecRound (precisions := .partwise),
  binaryOpC ["mul"] AzComplexBigExpFloat.mulPrecRound,
  binaryOpC ["div"] AzComplexBigExpFloat.divPrecRound,
  complexRatOp ["add_gaussian_rational", "add"] AzComplexBigExpFloat.addGaussianRatPrecRound
    (precisions := .borrowed),
  complexRatOp ["sub_gaussian_rational", "sub"] AzComplexBigExpFloat.subGaussianRatPrecRound
    (precisions := .borrowed),
  complexRatOp ["mul_gaussian_rational", "mul"] AzComplexBigExpFloat.mulGaussianRatPrecRound,
  complexRatOp ["div_gaussian_rational", "div"] AzComplexBigExpFloat.divGaussianRatPrecRound,
  ratComplexOp ["gaussian_rational_div", "div"] AzComplexBigExpFloat.gaussianRatDivPrecRound,
  ratComplexOp ["add"] (fun w z => AzComplexBigExpFloat.addGaussianRatPrecRound z w) (precisions := .borrowed),
  ratComplexOp ["mul"] (fun w z => AzComplexBigExpFloat.mulGaussianRatPrecRound z w),
  -- w - z = w + (-z)
  ratComplexOp ["sub"] (fun w z => AzComplexBigExpFloat.addGaussianRatPrecRound (AzComplexBigExpFloat.neg z) w)
    (precisions := .borrowed),
  complexOp ["mul_i_pow"] [.complex, .integer] fun
    | [.complex z, .integer n] => some fun _ _ _ _ => (match (n.toInt % 4).toNat with
      | 0 => z
      | 1 => ⟨-z.im, z.re⟩
      | 2 => AzComplexBigExpFloat.neg z
      | _ => ⟨z.im, -z.re⟩, .eq, .eq)
    | _ => none,
  shiftOp ["shl"] id shiftBigExpFloat,
  shiftOp ["shr"] AzInt.neg shiftBigExpFloat,
  roundOp ["set", "round_to"] shiftBigExpFloat,
  fusedRatOp ["add_mul_gaussian_rational", "add_mul"] AzComplexBigExpFloat.addMulGaussianRatPrecRound,
  fusedRatOp ["sub_mul_gaussian_rational", "sub_mul"] AzComplexBigExpFloat.subMulGaussianRatPrecRound,
  unaryOp ["square"] AzComplexBigExpFloat.sqrPrecRound,
  unaryOp ["reciprocal"] (AzComplexBigExpFloat.gaussianRatDivPrecRound 1),
  unaryOp ["sqrt"] AzComplexBigExpFloat.sqrtPrecRound,
  ratOp ["sqrt_gaussian_rational"] AzComplexBigExpFloat.sqrtGaussianRatPrecRound,
  ratOp ["from_gaussian_rational"] AzComplexBigExpFloat.ofAzGaussianRatRound,
  complexOp ["from_gaussian_integer"] [.gaussianRational] fun
    | [.gaussianRational w] =>
      if w.den == 1 then some (AzComplexBigExpFloat.ofAzGaussianIntRound w.num) else none
    | _ => none,
  realOp ["abs"] [.complex] fun | [.complex z] => some (AzComplexBigExpFloat.absPrecRound z) | _ => none,
  realOp ["abs_squared"] [.complex] fun
    | [.complex z] => some (AzComplexBigExpFloat.absSquaredPrecRound z) | _ => none,
  realOp ["abs_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexBigExpFloat.absGaussianRatPrecRound w) | _ => none,
  realOp ["ln_abs_gamma"] [.complex] fun
    | [.complex z] => some (AzComplexBigExpFloat.lnAbsGammaPrecRound z) | _ => none,
  realOp ["ln_abs_gamma_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexBigExpFloat.lnAbsGammaGaussianRatPrecRound w) | _ => none,
  realOp ["arg"] [.complex] fun | [.complex z] => some (AzComplexBigExpFloat.argPrecRound z) | _ => none,
  realOp ["arg_pi"] [.complex] fun | [.complex z] => some (AzComplexBigExpFloat.argPiPrecRound z) | _ => none,
  realOp ["arg_with_period"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexBigExpFloat.argWithPeriodPrecRound z u) | _ => none,
  realOp ["arg_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexBigExpFloat.argGaussianRatPrecRound w) | _ => none,
  realOp ["arg_pi_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexBigExpFloat.argPiGaussianRatPrecRound w) | _ => none,
  realOp ["arg_with_period_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] => some (AzComplexBigExpFloat.argWithPeriodGaussianRatPrecRound w u)
    | _ => none,
  polarOp ["polar_form"] [.complex] fun
    | [.complex z] => some (AzComplexBigExpFloat.polarFormPrecRound z) | _ => none,
  polarOp ["polar_form_pi"] [.complex] fun
    | [.complex z] => some (AzComplexBigExpFloat.polarFormPiPrecRound z) | _ => none,
  polarOp ["polar_form_with_period"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexBigExpFloat.polarFormWithPeriodPrecRound z u) | _ => none,
  polarOp ["polar_form_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexBigExpFloat.polarFormGaussianRatPrecRound w) | _ => none,
  polarOp ["polar_form_pi_gaussian_rational"] [.gaussianRational] fun
    | [.gaussianRational w] => some (AzComplexBigExpFloat.polarFormPiGaussianRatPrecRound w) | _ => none,
  polarOp ["polar_form_with_period_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] =>
      some (AzComplexBigExpFloat.polarFormWithPeriodGaussianRatPrecRound w u)
    | _ => none,
  complexOp ["from_polar_form"] [.float, .float] fun
    | [.float r, .float t] => some (AzComplexBigExpFloat.fromPolarFormPrecRound r t) | _ => none,
  complexOp ["from_polar_form_pi"] [.float, .float] fun
    | [.float r, .float t] => some (AzComplexBigExpFloat.fromPolarFormPiPrecRound r t) | _ => none,
  complexOp ["from_polar_form_with_period"] [.float, .float, .period] fun
    | [.float r, .float t, .period u] => some (AzComplexBigExpFloat.fromPolarFormWithPeriodPrecRound r t u)
    | _ => none,
  complexOp ["from_polar_form_rational"] [.rational, .rational] fun
    | [.rational r, .rational t] => some (AzComplexBigExpFloat.fromPolarFormRatPrecRound r t) | _ => none,
  complexOp ["from_polar_form_pi_rational"] [.rational, .rational] fun
    | [.rational r, .rational t] => some (AzComplexBigExpFloat.fromPolarFormPiRatPrecRound r t) | _ => none,
  complexOp ["from_polar_form_with_period_rational"] [.rational, .rational, .period] fun
    | [.rational r, .rational t, .period u] =>
      some (AzComplexBigExpFloat.fromPolarFormWithPeriodRatPrecRound r t u)
    | _ => none,
  complexOp ["add_mul"] [.complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z] => some (AzComplexBigExpFloat.addMulPrecRound x y z) | _ => none,
  complexOp ["sub_mul"] [.complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z] => some (AzComplexBigExpFloat.subMulPrecRound x y z) | _ => none,
  complexOp ["mul_add_mul"] [.complex, .complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z, .complex w] => some (AzComplexBigExpFloat.mulAddMulPrecRound x y z w) | _ => none,
  complexOp ["mul_add_mul_gaussian_rational", "mul_add_mul"] [.complex, .complex, .complex, .gaussianRational] fun
    | [.complex x, .complex y, .complex z, .gaussianRational w] => some (AzComplexBigExpFloat.mulAddMulGaussianRatPrecRound x y z w) | _ => none,
  complexOp ["mul_sub_mul"] [.complex, .complex, .complex, .complex] fun
    | [.complex x, .complex y, .complex z, .complex w] => some (AzComplexBigExpFloat.mulSubMulPrecRound x y z w) | _ => none,
  complexOp ["mul_sub_mul_gaussian_rational", "mul_sub_mul"] [.complex, .complex, .complex, .gaussianRational] fun
    | [.complex x, .complex y, .complex z, .gaussianRational w] => some (AzComplexBigExpFloat.mulSubMulGaussianRatPrecRound x y z w) | _ => none,
  { complexOp ["sum"] [.complexList] fun
    | [.complexList xs] => some (AzComplexBigExpFloat.sumPrecRound xs) | _ => none with precisions := .partwise },
  complexOp ["product"] [.complexList] fun
    | [.complexList xs] => some (AzComplexBigExpFloat.productPrecRound xs) | _ => none,
  complexOp ["dot"] [.complexList, .complexList] fun
    | [.complexList xs, .complexList ys] => some (AzComplexBigExpFloat.dotPrecRound xs ys) | _ => none,
  unaryOp ["reciprocal_sqrt"] AzComplexBigExpFloat.rsqrtPrecRound,
  ratOp ["reciprocal_sqrt_gaussian_rational"] AzComplexBigExpFloat.rsqrtGaussianRatPrecRound]

/-- The rest of the operations of `complexBigExponentFloatTable`, starting with the logarithms: a single list would be too long
to elaborate. -/
def complexBigExponentFloatExponentialTable : List (ComplexOp complexBigExponentFloatKind) := [
  unaryOp ["log_base_2"] AzComplexBigExpFloat.log2PrecRound,
  ratOp ["log_base_2_gaussian_rational"] AzComplexBigExpFloat.log2GaussianRatPrecRound,
  unaryOp ["log_base_10"] AzComplexBigExpFloat.log10PrecRound,
  ratOp ["log_base_10_gaussian_rational"] AzComplexBigExpFloat.log10GaussianRatPrecRound,
  complexOp ["log_base"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexBigExpFloat.logBasePrecRound z u) | _ => none,
  complexOp ["log_base_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] => some (AzComplexBigExpFloat.logBaseGaussianRatPrecRound w u) | _ => none,
  complexOp ["log_base_power_of_2"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexBigExpFloat.logBasePow2PrecRound z k) | _ => none,
  complexOp ["log_base_power_of_2_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexBigExpFloat.logBasePow2GaussianRatPrecRound w k) | _ => none,
  complexOp ["log_base", "log_base_rational_base"] [.complex, .rational] fun
    | [.complex z, .rational b] => some (AzComplexBigExpFloat.logBaseRatBasePrecRound z b) | _ => none,
  complexOp ["log_base_gaussian_rational_rational_base"] [.gaussianRational, .rational] fun
    | [.gaussianRational w, .rational b] => some (AzComplexBigExpFloat.logBaseRatBaseGaussianRatPrecRound w b)
    | _ => none,
  { complexOp ["log_base", "log_base_big_exponent_float_base"] [.complex, .float] fun
    | [.complex z, .float b] => some (AzComplexBigExpFloat.logBaseFloatPrecRound z b)
    | _ => none with precisions := .complexOnly },
  complexOp ["log_base_gaussian_rational_big_exponent_float_base"] [.gaussianRational, .float] fun
    | [.gaussianRational w, .float b] => some (AzComplexBigExpFloat.logBaseFloatGaussianRatPrecRound w b)
    | _ => none,
  complexOp ["log_base_1_plus_x", "log_base_rational_base_1_plus_x"] [.complex, .rational] fun
    | [.complex z, .rational b] => some (AzComplexBigExpFloat.logBaseRatBaseP1PrecRound z b) | _ => none,
  complexOp ["log_base_rational_base_1_plus_x_gaussian_rational"] [.gaussianRational, .rational] fun
    | [.gaussianRational w, .rational b] => some (AzComplexBigExpFloat.logBaseRatBaseP1GaussianRatPrecRound w b)
    | _ => none,
  { complexOp ["log_base_1_plus_x", "log_base_big_exponent_float_base_1_plus_x"] [.complex, .float] fun
    | [.complex z, .float b] => some (AzComplexBigExpFloat.logBaseFloatP1PrecRound z b)
    | _ => none with precisions := .complexOnly },
  complexOp ["log_base_big_exponent_float_base_1_plus_x_gaussian_rational"] [.gaussianRational, .float] fun
    | [.gaussianRational w, .float b] => some (AzComplexBigExpFloat.logBaseFloatP1GaussianRatPrecRound w b)
    | _ => none,
  complexOp ["unsigned_pow"] [.period, .complex] fun
    | [.period u, .complex z] => some (AzComplexBigExpFloat.powBasePrecRound u z) | _ => none,
  complexOp ["unsigned_pow_gaussian_rational"] [.period, .gaussianRational] fun
    | [.period u, .gaussianRational w] => some (AzComplexBigExpFloat.powBaseGaussianRatPrecRound u w) | _ => none,
  complexOp ["unsigned_pow_x_minus_1"] [.period, .complex] fun
    | [.period u, .complex z] => some (AzComplexBigExpFloat.powBaseM1PrecRound u z) | _ => none,
  complexOp ["unsigned_pow_x_minus_1_gaussian_rational"] [.period, .gaussianRational] fun
    | [.period u, .gaussianRational w] => some (AzComplexBigExpFloat.powBaseM1GaussianRatPrecRound u w) | _ => none,
  unaryOp ["log_base_2_1_plus_x"] AzComplexBigExpFloat.log2P1PrecRound,
  ratOp ["log_base_2_1_plus_x_gaussian_rational"] AzComplexBigExpFloat.log2P1GaussianRatPrecRound,
  unaryOp ["log_base_10_1_plus_x"] AzComplexBigExpFloat.log10P1PrecRound,
  ratOp ["log_base_10_1_plus_x_gaussian_rational"] AzComplexBigExpFloat.log10P1GaussianRatPrecRound,
  complexOp ["log_base_1_plus_x"] [.complex, .period] fun
    | [.complex z, .period u] => some (AzComplexBigExpFloat.logBaseP1PrecRound z u) | _ => none,
  complexOp ["log_base_1_plus_x_gaussian_rational"] [.gaussianRational, .period] fun
    | [.gaussianRational w, .period u] => some (AzComplexBigExpFloat.logBaseP1GaussianRatPrecRound w u) | _ => none,
  complexOp ["log_base_power_of_2_1_plus_x"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexBigExpFloat.logBasePow2P1PrecRound z k) | _ => none,
  complexOp ["log_base_power_of_2_1_plus_x_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexBigExpFloat.logBasePow2P1GaussianRatPrecRound w k) | _ => none,
  unaryOp ["power_of_2_of_complex_big_exponent_float", "power_of_2"] AzComplexBigExpFloat.pow2PrecRound,
  ratOp ["power_of_2_gaussian_rational"] AzComplexBigExpFloat.pow2GaussianRatPrecRound,
  unaryOp ["power_of_2_x_minus_1"] AzComplexBigExpFloat.pow2M1PrecRound,
  ratOp ["power_of_2_x_minus_1_gaussian_rational"] AzComplexBigExpFloat.pow2M1GaussianRatPrecRound,
  unaryOp ["power_of_10_of_complex_big_exponent_float", "power_of_10"] AzComplexBigExpFloat.pow10PrecRound,
  ratOp ["power_of_10_gaussian_rational"] AzComplexBigExpFloat.pow10GaussianRatPrecRound,
  unaryOp ["power_of_10_x_minus_1"] AzComplexBigExpFloat.pow10M1PrecRound,
  ratOp ["power_of_10_x_minus_1_gaussian_rational"] AzComplexBigExpFloat.pow10M1GaussianRatPrecRound,
  unaryOp ["exp"] AzComplexBigExpFloat.expPrecRound,
  unaryOp ["exp_x_minus_1"] AzComplexBigExpFloat.expM1PrecRound,
  ratOp ["exp_gaussian_rational"] AzComplexBigExpFloat.expGaussianRatPrecRound,
  ratOp ["exp_x_minus_1_gaussian_rational"] AzComplexBigExpFloat.expM1GaussianRatPrecRound,
  unaryOp ["ln"] AzComplexBigExpFloat.lnPrecRound,
  unaryOp ["ln_1_plus_x"] AzComplexBigExpFloat.lnP1PrecRound,
  ratOp ["ln_gaussian_rational"] AzComplexBigExpFloat.lnGaussianRatPrecRound,
  ratOp ["ln_1_plus_x_gaussian_rational"] AzComplexBigExpFloat.lnP1GaussianRatPrecRound,
  binaryOpC ["pow"] AzComplexBigExpFloat.powPrecRound,
  complexOp ["pow_u", "pow_s", "pow_integer", "pow"] [.complex, .integer] fun
    | [.complex z, .integer n] => some (AzComplexBigExpFloat.powGaussianIntPrecRound z ⟨n, 0⟩) | _ => none,
  complexRatOp ["pow_gaussian_rational", "pow"] AzComplexBigExpFloat.powGaussianRatPrecRound,
  ratComplexOp ["gaussian_rational_pow"] AzComplexBigExpFloat.gaussianRatPowPrecRound,
  complexOp ["gaussian_rational_pow_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] =>
      some (AzComplexBigExpFloat.gaussianRatPowGaussianRatPrecRound z w)
    | _ => none,
  binaryOpC ["agm"] AzComplexBigExpFloat.agmPrecRound,
  complexOp ["agm_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexBigExpFloat.agmGaussianRatPrecRound z w) | _ => none,
  unaryOp ["cbrt"] AzComplexBigExpFloat.cbrtPrecRound,
  ratOp ["cbrt_gaussian_rational"] AzComplexBigExpFloat.cbrtGaussianRatPrecRound,
  complexOp ["root_u", "root_s", "root"] [.complex, .integer] fun
    | [.complex z, .integer n] => some (AzComplexBigExpFloat.rootPrecRound z n) | _ => none,
  complexOp ["root_u_gaussian_rational", "root_s_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer n] => some (AzComplexBigExpFloat.rootGaussianRatPrecRound w n) | _ => none,
  complexOp ["lambert_w"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexBigExpFloat.lambertWPrecRound z k) | _ => none,
  complexOp ["lambert_w_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexBigExpFloat.lambertWGaussianRatPrecRound w k) | _ => none,
  complexOp ["tree_t"] [.complex, .integer] fun
    | [.complex z, .integer k] => some (AzComplexBigExpFloat.treeTPrecRound z k) | _ => none,
  complexOp ["tree_t_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer k] => some (AzComplexBigExpFloat.treeTGaussianRatPrecRound w k) | _ => none,
  unaryOp ["wright_omega"] AzComplexBigExpFloat.wrightOmegaPrecRound,
  ratOp ["wright_omega_gaussian_rational"] AzComplexBigExpFloat.wrightOmegaGaussianRatPrecRound,
  unaryOp ["gamma"] AzComplexBigExpFloat.gammaPrecRound,
  ratOp ["gamma_gaussian_rational"] AzComplexBigExpFloat.gammaGaussianRatPrecRound,
  unaryOp ["reciprocal_gamma"] AzComplexBigExpFloat.reciprocalGammaPrecRound,
  ratOp ["reciprocal_gamma_gaussian_rational"] AzComplexBigExpFloat.reciprocalGammaGaussianRatPrecRound,
  unaryOp ["ln_gamma"] AzComplexBigExpFloat.lnGammaPrecRound,
  ratOp ["ln_gamma_gaussian_rational"] AzComplexBigExpFloat.lnGammaGaussianRatPrecRound,
  binaryOpC ["beta"] AzComplexBigExpFloat.betaPrecRound,
  complexRatOp ["beta_complex_big_exponent_float_gaussian_rational"] AzComplexBigExpFloat.betaFloatGaussianRatPrecRound,
  complexOp ["beta_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexBigExpFloat.betaGaussianRatPrecRound z w) | _ => none,
  binaryOpC ["ln_beta"] AzComplexBigExpFloat.lnBetaPrecRound,
  complexRatOp ["ln_beta_complex_big_exponent_float_gaussian_rational"]
    AzComplexBigExpFloat.lnBetaFloatGaussianRatPrecRound,
  complexOp ["ln_beta_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexBigExpFloat.lnBetaGaussianRatPrecRound z w)
    | _ => none,
  realOp ["ln_abs_beta"] [.complex, .complex] fun
    | [.complex z, .complex w] => some (AzComplexBigExpFloat.lnAbsBetaPrecRound z w) | _ => none,
  realOp ["ln_abs_beta_complex_big_exponent_float_gaussian_rational"] [.complex, .gaussianRational] fun
    | [.complex z, .gaussianRational w] => some (AzComplexBigExpFloat.lnAbsBetaFloatGaussianRatPrecRound z w)
    | _ => none,
  realOp ["ln_abs_beta_gaussian_rational"] [.gaussianRational, .gaussianRational] fun
    | [.gaussianRational z, .gaussianRational w] => some (AzComplexBigExpFloat.lnAbsBetaGaussianRatPrecRound z w)
    | _ => none,
  unaryOp ["digamma"] AzComplexBigExpFloat.digammaPrecRound,
  ratOp ["digamma_gaussian_rational"] AzComplexBigExpFloat.digammaGaussianRatPrecRound,
  unaryOp ["gudermannian"] AzComplexBigExpFloat.gdPrecRound,
  ratOp ["gudermannian_gaussian_rational"] AzComplexBigExpFloat.gdGaussianRatPrecRound,
  unaryOp ["inverse_gudermannian"] AzComplexBigExpFloat.gdInvPrecRound,
  ratOp ["inverse_gudermannian_gaussian_rational"] AzComplexBigExpFloat.gdInvGaussianRatPrecRound,
  complexOp ["compound"] [.complex, .integer] fun
    | [.complex z, .integer n] => some (AzComplexBigExpFloat.compoundPrecRound z n) | _ => none,
  complexOp ["compound_gaussian_rational"] [.gaussianRational, .integer] fun
    | [.gaussianRational w, .integer n] => some (AzComplexBigExpFloat.compoundGaussianRatPrecRound w n) | _ => none,
  unaryOp ["sin"] AzComplexBigExpFloat.sinPrecRound,
  unaryOp ["cos"] AzComplexBigExpFloat.cosPrecRound,
  unaryOp ["tan"] AzComplexBigExpFloat.tanPrecRound,
  unaryOp ["tanh"] AzComplexBigExpFloat.tanhPrecRound,
  unaryOp ["sec"] AzComplexBigExpFloat.secPrecRound,
  unaryOp ["csc"] AzComplexBigExpFloat.cscPrecRound,
  unaryOp ["cot"] AzComplexBigExpFloat.cotPrecRound,
  unaryOp ["sech"] AzComplexBigExpFloat.sechPrecRound,
  unaryOp ["csch"] AzComplexBigExpFloat.cschPrecRound,
  unaryOp ["coth"] AzComplexBigExpFloat.cothPrecRound,
  unaryOp ["asin"] AzComplexBigExpFloat.asinPrecRound,
  ratOp ["asin_gaussian_rational"] AzComplexBigExpFloat.asinGaussianRatPrecRound,
  unaryOp ["acos"] AzComplexBigExpFloat.acosPrecRound,
  ratOp ["acos_gaussian_rational"] AzComplexBigExpFloat.acosGaussianRatPrecRound,
  unaryOp ["atan"] AzComplexBigExpFloat.atanPrecRound,
  ratOp ["atan_gaussian_rational"] AzComplexBigExpFloat.atanGaussianRatPrecRound,
  unaryOp ["asinh"] AzComplexBigExpFloat.asinhPrecRound,
  ratOp ["asinh_gaussian_rational"] AzComplexBigExpFloat.asinhGaussianRatPrecRound,
  unaryOp ["acosh"] AzComplexBigExpFloat.acoshPrecRound,
  ratOp ["acosh_gaussian_rational"] AzComplexBigExpFloat.acoshGaussianRatPrecRound,
  unaryOp ["atanh"] AzComplexBigExpFloat.atanhPrecRound,
  ratOp ["atanh_gaussian_rational"] AzComplexBigExpFloat.atanhGaussianRatPrecRound,
  unaryOp ["acsc"] AzComplexBigExpFloat.acscPrecRound,
  ratOp ["acsc_gaussian_rational"] AzComplexBigExpFloat.acscGaussianRatPrecRound,
  unaryOp ["asec"] AzComplexBigExpFloat.asecPrecRound,
  ratOp ["asec_gaussian_rational"] AzComplexBigExpFloat.asecGaussianRatPrecRound,
  unaryOp ["acot"] AzComplexBigExpFloat.acotPrecRound,
  ratOp ["acot_gaussian_rational"] AzComplexBigExpFloat.acotGaussianRatPrecRound,
  unaryOp ["acsch"] AzComplexBigExpFloat.acschPrecRound,
  ratOp ["acsch_gaussian_rational"] AzComplexBigExpFloat.acschGaussianRatPrecRound,
  unaryOp ["asech"] AzComplexBigExpFloat.asechPrecRound,
  ratOp ["asech_gaussian_rational"] AzComplexBigExpFloat.asechGaussianRatPrecRound,
  unaryOp ["acoth"] AzComplexBigExpFloat.acothPrecRound,
  ratOp ["acoth_gaussian_rational"] AzComplexBigExpFloat.acothGaussianRatPrecRound,
  complexOp ["cis"] [.float] fun
    | [.float x] => some (AzComplexBigExpFloat.cisPrecRound x) | _ => none,
  complexOp ["cis_rational"] [.rational] fun
    | [.rational x] => some (AzComplexBigExpFloat.cisRatPrecRound x) | _ => none,
  complexOp ["cis_pi"] [.float] fun
    | [.float x] => some (AzComplexBigExpFloat.cisPiPrecRound x) | _ => none,
  complexOp ["cis_pi_rational"] [.rational] fun
    | [.rational x] => some (AzComplexBigExpFloat.cisPiRatPrecRound x) | _ => none,
  complexOp ["cis_with_period"] [.float, .period] fun
    | [.float x, .period u] => some (AzComplexBigExpFloat.cisWithPeriodPrecRound x u) | _ => none,
  complexOp ["cis_with_period_rational"] [.rational, .period] fun
    | [.rational x, .period u] => some (AzComplexBigExpFloat.cisRatWithPeriodPrecRound x u) | _ => none,
  unaryOp ["sinh"] AzComplexBigExpFloat.sinhPrecRound,
  unaryOp ["cosh"] AzComplexBigExpFloat.coshPrecRound,
  pairOp ["sin_cos"] AzComplexBigExpFloat.sinCosPrecRound,
  pairOp ["sinh_cosh"] AzComplexBigExpFloat.sinhCoshPrecRound,
  ratOp ["sin_gaussian_rational"] AzComplexBigExpFloat.sinGaussianRatPrecRound,
  ratOp ["cos_gaussian_rational"] AzComplexBigExpFloat.cosGaussianRatPrecRound,
  ratOp ["tan_gaussian_rational"] AzComplexBigExpFloat.tanGaussianRatPrecRound,
  ratOp ["sinh_gaussian_rational"] AzComplexBigExpFloat.sinhGaussianRatPrecRound,
  ratOp ["cosh_gaussian_rational"] AzComplexBigExpFloat.coshGaussianRatPrecRound,
  ratOp ["tanh_gaussian_rational"] AzComplexBigExpFloat.tanhGaussianRatPrecRound,
  ratOp ["sec_gaussian_rational"] AzComplexBigExpFloat.secGaussianRatPrecRound,
  ratOp ["csc_gaussian_rational"] AzComplexBigExpFloat.cscGaussianRatPrecRound,
  ratOp ["cot_gaussian_rational"] AzComplexBigExpFloat.cotGaussianRatPrecRound,
  ratOp ["sech_gaussian_rational"] AzComplexBigExpFloat.sechGaussianRatPrecRound,
  ratOp ["csch_gaussian_rational"] AzComplexBigExpFloat.cschGaussianRatPrecRound,
  ratOp ["coth_gaussian_rational"] AzComplexBigExpFloat.cothGaussianRatPrecRound,
  pairRatOp ["sin_cos_gaussian_rational"] AzComplexBigExpFloat.sinCosGaussianRatPrecRound,
  pairRatOp ["sinh_cosh_gaussian_rational"] AzComplexBigExpFloat.sinhCoshGaussianRatPrecRound]

/-! ### Comparisons -/

/-- `z = w`, `z ≠ w`, `z = q`, `|z| < |q|`, and `|z| and |q| are incomparable`, where `z` and `w` are complex and `q` is a
Gaussian rational, which may also be on the left. `eq`, `eqRat`, `eqAbs`, and `cmpAbs` are
Azurite's functions. -/
def ComplexKind.checkComparison (K : ComplexKind) (eq : K.C → K.C → Bool)
    (eqRat eqAbs : K.C → AzGaussianRat → Bool) (cmpAbs : K.C → AzGaussianRat → Option Ordering)
    (line : String) : Verdict := do
  let line := match line.splitOn " are incomparable" with
    | [xy, ""] => xy.replace "| and |" "| ? |"
    | _ => line
  let (x, op, y) ← expect "a comparison" <| [" ? ", " = ", " ≠ ", " < ", " > "].findSome? fun op =>
    match line.splitOn op with
    | [x, y] => some (trim x, trim op, trim y)
    | _ => none
  let isAbs := x.startsWith "|" && x.endsWith "|" && y.startsWith "|" && y.endsWith "|"
  let inner (s : String) := if isAbs then dropRightChars (dropChars s 1) 1 else s
  let (x, y) := (inner x, inner y)
  let expectOp (holds : Bool) : Verdict :=
    if holds then .ok () else disagree s!"Azurite says that `{op}` does not hold"
  match K.parseC x, K.parseC y, parseAzGaussianRat x, parseAzGaussianRat y with
  | some z, some w, _, _ =>
    if isAbs then fail "no check for two absolute values"
    match op with
    | "=" => expectOp (eq z w)
    | "≠" => expectOp (!eq z w)
    | _ => fail "complex numbers are not ordered"
  | some z, none, _, some q => compare z q op isAbs expectOp
  | none, some z, some q, _ =>
    compare z q (match op with | "<" => ">" | ">" => "<" | op => op) isAbs expectOp
  | _, _, _, _ => fail "could not parse the operands"
where
  compare (z : K.C) (q : AzGaussianRat) (op : String) (isAbs : Bool)
      (expectOp : Bool → Verdict) : Verdict :=
    let same := if isAbs then eqAbs z q else eqRat z q
    match op, isAbs with
    | "=", _ => expectOp same
    | "≠", _ => expectOp !same
    | "<", true => expectOp (cmpAbs z q == some .lt)
    | ">", true => expectOp (cmpAbs z q == some .gt)
    | "?", true => expectOp (cmpAbs z q == none)
    | _, _ => fail "complex numbers are not ordered"

def checkComplexFloatComparison : String → Verdict :=
  complexFloatKind.checkComparison AzComplexFloat.eqIEEE AzComplexFloat.eqGaussianRat
    AzComplexFloat.eqAbsGaussianRat AzComplexFloat.partialCompareAbsGaussianRat

def checkComplexBigExponentFloatComparison : String → Verdict :=
  complexBigExponentFloatKind.checkComparison
    (fun z w => z.re.eqIEEE w.re && z.im.eqIEEE w.im) AzComplexBigExpFloat.eqGaussianRat
    AzComplexBigExpFloat.eqAbsGaussianRat AzComplexBigExpFloat.partialCompareAbsGaussianRat

/-- Any line of a `ComplexFloat` demo whose operation is in the table. -/
def checkComplexFloat : String → Verdict :=
  complexFloatKind.check (complexFloatTable ++ complexFloatExponentialTable)

/-- Any line of a `ComplexBigExponentFloat` demo whose operation is in the table. -/
def checkComplexBigExponentFloat : String → Verdict :=
  complexBigExponentFloatKind.check (complexBigExponentFloatTable ++ complexBigExponentFloatExponentialTable)

end Azurite.Oracle
