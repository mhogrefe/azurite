/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzRationalFunction.ToString

@[expose] public section

/-!
# Parsing an `AzRationalFunction`

Liberal parser: `num/den` or just `num`, where each component may be
unnormalized (any integer-polynomial fraction — the normalizing constructor
reduces it) and may carry one level of unnecessary parentheses. A zero
denominator does not parse.
-/

namespace Azurite.AzRationalFunction

open Azurite.AzPolynomial

/-- Split at the first `/`. (No parenthesis-depth tracking needed: valid
components never contain a `/`, so the first slash is the separator, and on
invalid input the component parse fails regardless.) -/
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

/-- **Parse** a rational function: `num/den` or `num`, components possibly
unnormalized and possibly wrapped in one level of parentheses. -/
def parse (s : String) : Option AzRationalFunction :=
  let cs := s.toList
  match splitSlash cs with
  | none =>
    (parseAzPolynomial (String.ofList (stripParens cs))).map ofPolynomial
  | some (l, rr) => do
    let n ← parseAzPolynomial (String.ofList (stripParens l))
    let d ← parseAzPolynomial (String.ofList (stripParens rr))
    if d = 0 then none else some (ofNumDen n d)

-- ═══════════════════════════════════════════════════════════════════
-- Tests (string in via `parse`, string out via `toString`)

end Azurite.AzRationalFunction
