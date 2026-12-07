/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Primality.ECPP.Check
public import Azurite.Primality.ECPP.Gen.Modular
public import Azurite.AzNat.Gcd
public import Azurite.AzNat.SqrtRem
public import Azurite.AzInt.Add
public import Azurite.AzInt.ToString
public import Azurite.AzInt.Conversion
import all Init.Data.List.SplitOn.Basic
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Elliptic curve primality proving: certificates for exchange

The checker's `StepCert` carries a point of order `q`.  The certificates other programs
write and read carry instead the order `m = c q` of the curve and a point `P` that has not
yet been multiplied by the cofactor `c`.  An `ExportStep` is that record:

* `n`: the number the step proves prime; `D`: the discriminant of the curve's complex
  multiplication, an integer (for information only: nothing reads it, neither `toStepCert`
  nor `checkExport`; `0` when unknown). Azurite's search writes it as a positive `|D|`; FLINT
  writes it negative;
* the curve `y² = x³ + ax + b` over `ℤ/n`; its order `m`; the next number `q`, a divisor of
  `m` with `m/q > 1`; the point `P = (x, y)`.

A certificate is a list of steps in a chain: the first `n` is the number to be proven prime,
and the `n` of every later step is the `q` of the step before it.

`toStepCert` multiplies `P` by `m/q` and gives the `StepCert` with the affine result;
`checkExport` checks the chain and runs the proven `check` on the converted steps (an empty
certificate is for an `n` of at most 64 bits, settled by `AzNat.isPrimeAprcl`).  Soundness
(`Equiv/Export.lean`): `checkExport n cert = true → Nat.Prime n.toNat`.

Two text formats, each with a printer and a parser that skips white space:

* **multi-line** (`printFlint`, `parseFlint`):

      ecpp certificate, <k> steps
      [0] n = <n>
          D = <D>
          a = <a>
          b = <b>
          m = <m>
          q = <q>
          x = <x>
          y = <y>
      [1] n = …

* **one line** (`printPari`, `parsePari`): `[[N, t, s, a, [x, y]], …]` with `N = n`,
  `t = n + 1 − m` (signed) and `s = m/q`; `[]` for the empty certificate.  `b` is not
  written: the parser takes `b = y² − x³ − ax mod N`, `m = N + 1 − t`, `q = m/s` (which must
  be exact) and `D = 0`.

Numbers are decimal without leading zeros.

`parseCertificate` reads either format exactly as Malachite's `EcppCertificate::from_str` does
(and FLINT's `ecpp_cert_set_str`): it is laxer than `parseFlint` in the multi-line format (the
labels are found by search, a negative `D` is accepted) and stricter than `parsePari` in the
one-line format (no white space inside a number); see the section at the end.
-/

namespace Azurite.ECPP

open AzZMod

/-- **One step of a certificate for exchange**: see the file header. -/
structure ExportStep where
  n : AzNat
  D : AzInt
  a : AzNat
  b : AzNat
  m : AzNat
  q : AzNat
  x : AzNat
  y : AzNat
  deriving DecidableEq

/-- **The checker's step from an exchange step** for `n`: the point `(m/q) · (x, y)` in
affine coordinates.  `none` if `q` does not divide `m`, if `m/q ≤ 1`, or if the multiple is
not an affine point modulo `n` (the point at infinity, or a `Z` that is not invertible). -/
def toStepCert (n : AzNat) (e : ExportStep) : Option StepCert :=
  if h : 1 < n.toNat then
    haveI : NeZero n.toNat := ⟨by omega⟩
    if e.q = 0 then none
    else
      let c := e.m / e.q
      if e.m % e.q ≠ 0 ∨ c ≤ 1 then none
      else
        let a := ofAzNat n e.a
        match jacMul a (ofAzNat n e.x) (ofAzNat n e.y) (c.size + 1) c with
        | none => none
        | some V =>
          match V.2.2.inv? with
          | none => none
          | some zi =>
            let zi2 := Square.square zi
            some ⟨a.val, (ofAzNat n e.b).val, (V.1 * zi2).val, (V.2.1 * (zi2 * zi)).val, e.q⟩
  else none

/-- The steps form a chain from `n`. -/
def chainFrom : AzNat → List ExportStep → Bool
  | _, [] => true
  | n, e :: es => decide (e.n = n) && chainFrom e.q es

/-- **The checker of a certificate for exchange**: the chain, the conversion of every step,
and the proven `check`; the empty certificate is accepted for a prime `n` of at most 64
bits. -/
def checkExport (n : AzNat) (cert : List ExportStep) : Bool :=
  if cert.isEmpty then decide (n.size ≤ 64) && n.isPrimeAprcl
  else
    chainFrom n cert &&
      match cert.mapM fun e => toStepCert e.n e with
      | some cs => check n cs
      | none => false

/-! ## The conditions of other verifiers

Other verifiers ask of a step `(⌊√q⌋ − 1)⁴ > n` where `checkStep` asks, with `s = ⌊√n⌋`,
`s + 1 < q` and `4s < (q − s − 1)²`.  The first implies the second
(`strictBound_nat`, `Equiv/Export.lean`), and the search only takes steps that satisfy it, so
that its certificates are accepted elsewhere too. -/

/-- **The bound of other verifiers**: `(⌊√q⌋ − 1)⁴ > n`. -/
def strictBound (n q : AzNat) : Bool :=
  let r := AzNat.sqrt q - AzNat.ofNat 1
  let r2 := r * r
  decide (n < r2 * r2)

/-- The conditions of other verifiers on one step: `q ∣ m` with `m/q > 1`; `strictBound`;
`n > 3` and `gcd(n, 6) = 1`; the point lies on the curve. -/
def strictStep (e : ExportStep) : Bool :=
  decide (e.q ≠ 0) && decide (e.m % e.q = 0) && decide (1 < e.m / e.q)
    && strictBound e.n e.q
    && decide (3 < e.n) && decide (AzNat.gcd e.n (AzNat.ofNat 6) = 1)
    && decide (e.y * e.y % e.n = (e.x * e.x * e.x + e.a * e.x + e.b) % e.n)

/-- The conditions of other verifiers on a certificate for `n`: those on every step, and at
most 64 bits in the last `q` (in `n` for the empty certificate). -/
def strictCert (n : AzNat) (cert : List ExportStep) : Bool :=
  cert.all strictStep && decide (((cert.getLast?.map (·.q)).getD n).size ≤ 64)

/-! ## The multi-line format -/

/-- A decimal number without sign or leading zeros. -/
def parseDecimal (cs : List Char) : Option AzNat :=
  if cs.isEmpty || !cs.all Char.isDigit || (cs.length > 1 && cs.head? == some '0') then none
  else AzNat.parse (String.ofList cs)

/-- The names of the fields of a step, in the order of the multi-line format. -/
def fieldNames : List String := ["n", "D", "a", "b", "m", "q", "x", "y"]

/-- **Print a certificate in the multi-line format.** -/
def printFlint (cert : List ExportStep) : String :=
  s!"ecpp certificate, {cert.length} steps\n" ++
    String.join (cert.zipIdx.map fun (e, i) =>
      s!"[{i}] n = {e.n}\n    D = {e.D}\n    a = {e.a}\n    b = {e.b}\n    m = {e.m}\n" ++
        s!"    q = {e.q}\n    x = {e.x}\n    y = {e.y}\n")

/-- `name = value` for each of the names, from a list of words: the values and the rest. -/
def parseFields : List String → List String → Option (List AzNat × List String)
  | [], ts => some ([], ts)
  | f :: fs, t :: eq :: v :: ts =>
    if t = f ∧ eq = "=" then do
      let x ← parseDecimal v.toList
      let (xs, rest) ← parseFields fs ts
      pure (x :: xs, rest)
    else none
  | _, _ => none

/-- `k` steps numbered from `i`, from a list of words that they must use up. -/
def parseFlintSteps : Nat → Nat → List String → Option (List ExportStep)
  | 0, _, ts => if ts.isEmpty then some [] else none
  | k + 1, i, t :: ts =>
    if t = s!"[{i}]" then
      match parseFields fieldNames ts with
      | some ([n, D, a, b, m, q, x, y], rest) =>
        (parseFlintSteps k (i + 1) rest).map (⟨n, D.toAzInt, a, b, m, q, x, y⟩ :: ·)
      | _ => none
    else none
  | _, _, _ => none

/-- **Parse the multi-line format** (any white space between the words). -/
def parseFlint (s : String) : Option (List ExportStep) :=
  let words := ((s.toList.splitOnP Char.isWhitespace).filter (!·.isEmpty)).map String.ofList
  match words with
  | "ecpp" :: "certificate," :: k :: "steps" :: rest =>
    (parseDecimal k.toList).bind fun k => parseFlintSteps k.toNat 0 rest
  | _ => none

/-! ## The one-line format -/

/-- `n + 1 − m` in decimal, with a sign when negative. -/
def traceString (n m : AzNat) : String :=
  if m ≤ n + 1 then s!"{n + 1 - m}" else s!"-{m - n - 1}"

/-- **Print a certificate in the one-line format.** -/
def printPari (cert : List ExportStep) : String :=
  "[" ++ ", ".intercalate (cert.map fun e =>
    s!"[{e.n}, {traceString e.n e.m}, {e.m / e.q}, {e.a}, [{e.x}, {e.y}]]") ++ "]"

/-- A step from the six numbers of the one-line format (the fifth still with its opening
bracket). -/
def parsePariStep (fields : List (List Char)) : Option ExportStep :=
  match fields with
  | [N, t, s, a, '[' :: x, y] => do
    let N ← parseDecimal N
    let s ← parseDecimal s
    let a ← parseDecimal a
    let x ← parseDecimal x
    let y ← parseDecimal y
    let m ← match t with
      | '-' :: t' => (parseDecimal t').bind fun v => if v = 0 then none else some (N + 1 + v)
      | _ => (parseDecimal t).bind fun v => if v ≤ N + 1 then some (N + 1 - v) else none
    if N = 0 ∨ s = 0 ∨ m % s ≠ 0 then none
    else
      let b := (y * y % N + N - (x * x * x + a * x) % N) % N
      pure ⟨N, 0, a, b, m, m / s, x, y⟩
  | _ => none

/-- **Parse the one-line format** (white space anywhere is skipped). -/
def parsePari (s : String) : Option (List ExportStep) :=
  let cs := s.toList.filter (!·.isWhitespace)
  if cs = ['[', ']'] then some []
  else
    match cs with
    | '[' :: '[' :: body =>
      match body.reverse with
      | ']' :: ']' :: ']' :: inner =>
        let steps := (String.ofList inner.reverse).splitOn "]],["
        steps.mapM fun st => parsePariStep (st.toList.splitOnP (· == ','))
      | _ => none
    | _ => none

/-! ## Reading certificates as Malachite's `FromStr` does

`parseCertificate` accepts exactly the strings that Malachite's `EcppCertificate::from_str`
accepts and returns the same certificate.

* **White space** is space, `\n`, `\t` and `\r`. **An integer** is read after skipping white
  space: an optional `-`, then one or more ASCII digits (a `+` is rejected, and a space ends the
  integer).
* After leading white space, a `[` starts the one-line format; anything else is the multi-line
  format. The result is `none` unless at least one step is read.
* **One line**, `[[N, t, s, a, [x, y]], …]`: steps separated by `,` until a `]` (after which
  anything is ignored); each needs `N ≥ 3`, `s > 0`, `m = N + 1 − t ≥ 0` and `s ∣ m`, and gives
  `⟨N, 0, a, b, m, m/s, x, y⟩` with `a`, `x`, `y` reduced into `[0, N)` (also when negative) and
  `b = y² − x³ − ax mod N`.
* **Multi-line**: from the first `[0]`, the labels `n =`, `D =`, `a =`, …, `y =` are found by
  search, each followed by an integer; all but `D` must be nonnegative and `D` must lie in
  `[−2^63, 2^63)`, and nothing else is checked. The next step starts at the next `\n[` after `y`.
-/

/-- The white space of the certificate formats: space, `\n`, `\t`, `\r`. -/
def isCertWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- Skip white space. -/
def skipCertWs : List Char → List Char
  | [] => []
  | c :: cs => if isCertWs c then skipCertWs cs else c :: cs

/-- **An integer** after white space: an optional `-` and one or more digits. The sign (`true`
for a `-`), the magnitude, and the rest. -/
def readCertInt (cs : List Char) : Option (Bool × AzNat × List Char) :=
  let cs := skipCertWs cs
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none
  else (AzNat.parse (String.ofList ds)).map fun v => (neg, v, cs.dropWhile Char.isDigit)

/-- Skip white space, then require the character `c`. -/
def expectCertChar (c : Char) (cs : List Char) : Option (List Char) :=
  match skipCertWs cs with
  | d :: r => if d = c then some r else none
  | [] => none

/-- A signed integer `±v` reduced into `[0, N)`. -/
def reduceSigned (neg : Bool) (v N : AzNat) : AzNat :=
  let r := v % N
  if neg && r != 0 then N - r else r

/-- One step `[N, t, s, a, [x, y]]` of the one-line format, and the rest. -/
def readPariStep (cs : List Char) : Option (ExportStep × List Char) := do
  let cs ← expectCertChar '[' cs
  let (nN, N, cs) ← readCertInt cs
  let cs ← expectCertChar ',' cs
  let (nt, t, cs) ← readCertInt cs
  let cs ← expectCertChar ',' cs
  let (ns, s, cs) ← readCertInt cs
  let cs ← expectCertChar ',' cs
  let (na, a, cs) ← readCertInt cs
  let cs ← expectCertChar ',' cs
  let cs ← expectCertChar '[' cs
  let (nx, x, cs) ← readCertInt cs
  let cs ← expectCertChar ',' cs
  let (ny, y, cs) ← readCertInt cs
  let cs ← expectCertChar ']' cs
  let cs ← expectCertChar ']' cs
  if nN || N < AzNat.ofNat 3 || ns || s = 0 then none
  else
    let m? : Option AzNat :=
      if nt then some (N + 1 + t) else if t ≤ N + 1 then some (N + 1 - t) else none
    let m ← m?
    if m % s ≠ 0 then none
    else
      let a := reduceSigned na a N
      let x := reduceSigned nx x N
      let y := reduceSigned ny y N
      let b := (y * y % N + N - (x * x * x + a * x) % N) % N
      pure (⟨N, 0, a, b, m, m / s, x, y⟩, cs)

/-- The steps of the one-line format after the opening `[`, until the closing `]`. -/
def readPariSteps : Nat → Bool → List Char → List ExportStep → Option (List ExportStep)
  | 0, _, _, _ => none
  | fuel + 1, first, cs, acc =>
    match skipCertWs cs with
    | [] => none
    | ']' :: _ => some acc.reverse
    | cs => do
      let cs ← if first then some cs else expectCertChar ',' cs
      let (e, rest) ← readPariStep cs
      readPariSteps fuel false rest (e :: acc)

/-- The suffix starting at the first occurrence of `pat`. -/
def findCertText (pat : List Char) : List Char → Option (List Char)
  | [] => if pat.isEmpty then some [] else none
  | c :: cs => if pat.isPrefixOf (c :: cs) then some (c :: cs) else findCertText pat cs

/-- Find `label` and read the integer after it. -/
def readCertLabel (label : String) (cs : List Char) : Option (Bool × AzNat × List Char) := do
  let r ← findCertText label.toList cs
  readCertInt (r.drop label.length)

/-- One step of the multi-line format, its labels found by search, and the rest. -/
def readFlintStep (cs : List Char) : Option (ExportStep × List Char) := do
  let (nn, n, cs) ← readCertLabel "n =" cs
  let (nD, D, cs) ← readCertLabel "D =" cs
  let (na, a, cs) ← readCertLabel "a =" cs
  let (nb, b, cs) ← readCertLabel "b =" cs
  let (nm, m, cs) ← readCertLabel "m =" cs
  let (nq, q, cs) ← readCertLabel "q =" cs
  let (nx, x, cs) ← readCertLabel "x =" cs
  let (ny, y, cs) ← readCertLabel "y =" cs
  let neg (s : Bool) (v : AzNat) : Bool := s && v != 0
  let bound := AzNat.ofNat (2 ^ 63)
  if neg nn n || neg na a || neg nb b || neg nm m || neg nq q || neg nx x || neg ny y then none
  else if (if nD then bound < D else bound ≤ D) then none
  else pure (⟨n, if nD then -D.toAzInt else D.toAzInt, a, b, m, q, x, y⟩, cs)

/-- The steps of the multi-line format: one step, then another from the next `\n[`. -/
def readFlintSteps : Nat → List Char → List ExportStep → Option (List ExportStep)
  | 0, _, _ => none
  | fuel + 1, cs, acc => do
    let (e, rest) ← readFlintStep cs
    match findCertText ['\n', '['] rest with
    | some r => readFlintSteps fuel r (e :: acc)
    | none => some (e :: acc).reverse

/-- **Read a certificate in either format, as Malachite's `EcppCertificate::from_str` does.**
`none` unless at least one step is read. -/
def parseCertificate (s : String) : Option (List ExportStep) :=
  match skipCertWs s.toList with
  | '[' :: rest =>
    match readPariSteps (rest.length + 1) true rest [] with
    | some (e :: es) => some (e :: es)
    | _ => none
  | cs =>
    match findCertText "[0]".toList cs with
    | none => none
    | some r => readFlintSteps (r.length + 1) r []

end Azurite.ECPP
