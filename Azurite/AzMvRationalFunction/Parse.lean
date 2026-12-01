/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvRationalFunction.ToString
public import Azurite.AzMvPolynomial.Parse

@[expose] public section

/-!
# Parsing an `AzMvRationalFunction`

Liberal, Var-parametrized parser: `num/den` or just `num`, where each component
may be unnormalized (any integer-polynomial fraction — the normalizing
constructor reduces it) and may carry one level of unnecessary parentheses. A
zero denominator does not parse. Mirrors the univariate `AzRationalFunction`.
-/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

variable {n : ℕ} {ord : MonomialOrder}

/-- Split at the first `/`. (Valid components never contain a `/`, so the first
slash is the separator; on invalid input the component parse fails anyway.) -/
def splitSlashAux : List Char → List Char →
    Option (List Char × List Char)
  | [], _ => none
  | '/' :: t, acc => some (acc.reverse, t)
  | c :: t, acc => splitSlashAux t (c :: acc)

/-- Split a candidate `num/den` at the first `/`, if any. -/
def splitSlash (cs : List Char) : Option (List Char × List Char) :=
  splitSlashAux cs []

/-- Strip one level of enclosing parentheses, if present. -/
def stripParens (cs : List Char) : List Char :=
  match cs with
  | '(' :: t =>
    match t.getLast? with
    | some ')' => t.dropLast
    | _ => cs
  | _ => cs

section Display

variable (F : Type _) [LinearOrder F] [ParsableVar F n]

/-- **Parse** a rational function: `num/den` or `num`, components possibly
unnormalized and possibly wrapped in one level of parentheses. -/
def parseWith (cs : List Char) : Option (AzMvRationalFunction n ord) :=
  match splitSlash cs with
  | none =>
    (AzMvPolynomial.parseWith (R := AzInt) (ord := ord) F (stripParens cs)).map ofMvPolynomial
  | some (l, rr) => do
    let nm ← AzMvPolynomial.parseWith (R := AzInt) (ord := ord) F (stripParens l)
    let dm ← AzMvPolynomial.parseWith (R := AzInt) (ord := ord) F (stripParens rr)
    if dm = 0 then none else some (ofNumDen nm dm)

/-- **Parse** a rational function from a string. -/
@[inline] def parseStrWith (s : String) : Option (AzMvRationalFunction n ord) :=
  parseWith F s.toList

end Display

-- ═══════════════════════════════════════════════════════════════════
-- Tests (string in via `parseStrWith`, string out via `toStrWith`)

end Azurite.AzMvRationalFunction
