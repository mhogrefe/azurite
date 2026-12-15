/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzNat
import Azurite.Algorithm.PrimeSieve
import Azurite.AzNat.Factor.Totient
import Azurite.AzNat.Factor.Moebius
import Azurite.AzNat.Factor.Squarefree
import Azurite.AzNat.Factor.DivisorSigma
import Azurite.AzNat.Factor.Divisors
import Azurite.AzNat.Factor.RamanujanTau
import Azurite.AzNat.Factor.Radical
import Azurite.AzNat.Factor.InverseTotient
import Azurite.AzPolynomial.ToString
import Azurite.AzMvPolynomial.ParsableCoeff.AzInt

/-!
# Checks for Malachite's partial factoring functions

The partial factoring functions of Malachite's `Natural` (trial division, and later Pollard rho,
ECM, and the factoring front end) are checked by validating their output rather than recomputing
it: a factorization is correct when every factor is prime (by the proven `AzNat.isPrime`), the
primes are strictly increasing, and the product of the prime powers is the input. A partial result
is checked against the contract of the function that produced it: the primes listed are validated
in the same way, the unfactored part is coprime to them and to the primes that were tried, and the
completeness flag says whether anything is left.

The arithmetic functions computed from a factorization (Euler's totient, the Möbius function, the
divisor sums, the divisor list, and Ramanujan's tau function and its series) are recomputed with
Azurite's proven counterparts and compared exactly.
-/

namespace Azurite.Oracle

open Azurite

/-- A factor list printed as `p^e×q×...` (exponents of 1 omitted), or `1` for the empty list. -/
def parseFactorList (s : String) : Option (List (AzNat × Nat)) :=
  let s := trim s
  if s == "1" then some []
  else (s.splitOn "×").mapM fun term =>
    match term.splitOn "^" with
    | [p] => do pure (← parseAzNat p, 1)
    | [p, e] => do
      let e ← parseNat e
      if e = 0 then none else pure (← parseAzNat p, e)
    | _ => none

/-- The product of the prime powers of a factor list. -/
def factorListProduct (fs : List (AzNat × Nat)) : AzNat :=
  fs.foldl (fun acc (p, e) => acc * AzNat.pow p e) 1

/-- Checks that each base is prime and that the bases are strictly increasing. -/
def checkPrimesIncreasing (what : String) (fs : List (AzNat × Nat)) : Verdict := do
  for (p, _) in fs do
    unless AzNat.isPrime p do disagree s!"{what}: {p} is not prime"
  let ps := fs.map (·.1)
  for (a, b) in ps.zip ps.tail do
    unless compare a b == .lt do disagree s!"{what}: {a} is not less than {b}"

/-- The primes up to 50000: more than the 5100 the demos try. -/
def oraclePrimes : Array Nat := AzNat.primesUpTo 50000

/-- The product of the primes with indices in `[lo, hi)` (2 has index 0), as a balanced product
tree. -/
partial def primeRangeProduct (lo hi : Nat) : AzNat :=
  if hi ≤ lo then 1
  else if hi = lo + 1 then AzNat.ofNat oraclePrimes[lo]!
  else
    let mid := (lo + hi) / 2
    primeRangeProduct lo mid * primeRangeProduct mid hi

/-- Checks that `c` is coprime to each prime of `fs` and to the primes with indices in `[lo, hi)`. -/
def checkCoprimeCofactor (what : String) (c : AzNat) (fs : List (AzNat × Nat)) (lo hi : Nat) :
    Verdict := do
  if hi > oraclePrimes.size then fail s!"{what}: prime index {hi} is beyond the table"
  for (p, _) in fs do
    unless AzNat.gcd c p == 1 do disagree s!"{what}: the cofactor {c} is divisible by {p}"
  unless AzNat.gcd c (primeRangeProduct lo hi) == 1 do
    disagree s!"{what}: the cofactor {c} has a prime factor with index in [{lo}, {hi})"

/-- Reads `name(args) = (list, complete)`, returning the arguments, the list, and the flag. -/
def factorResultLine (line name : String) :
    Except Failure (List String × List (AzNat × Nat) × Bool) := do
  let (args, res) ← expect s!"a `{name}(...) = (list, complete)` line" (functionCall line name)
  let (list, complete) ← expect "(list, complete)" (parseTuple2 res)
  let fs ← expect "the factor list" (parseFactorList list)
  let complete ← expect "complete" (parseBool complete)
  pure (args, fs, complete)

/-- `natural_factor_trial(n, k) = (list, complete)`: trial division by the first `k` primes (or a
few more: Malachite tries the primes in groups). If `complete`, the list is the prime
factorization of `n`. Otherwise its last entry is a cofactor `c > 1` with exponent 1, the others
are increasing primes, the product is `n`, and `c` is coprime to the listed primes and to the
first `max(k, 1)` primes (factors of 2 are always removed). -/
def checkFactorTrial (line : String) : Verdict := do
  let (args, fs, complete) ← factorResultLine line "natural_factor_trial"
  let (n, k) ← match args with
    | [n, k] => pure (← expect "n" (parseAzNat n), ← expect "k" (parseNat k))
    | _ => fail "natural_factor_trial takes two arguments"
  if n.size = 0 then fail "natural_factor_trial(0, k) is undefined"
  unless factorListProduct fs == n do disagree "natural_factor_trial: the product is not n"
  if complete then
    checkPrimesIncreasing "natural_factor_trial" fs
  else
    match fs.reverse with
    | [] => disagree "natural_factor_trial: an incomplete result has no cofactor"
    | (c, e) :: rest =>
      let primes := rest.reverse
      unless e = 1 do disagree "natural_factor_trial: the cofactor has an exponent"
      unless compare c 1 == .gt do disagree "natural_factor_trial: the cofactor is 1"
      checkPrimesIncreasing "natural_factor_trial" primes
      -- factors of 2 are removed whatever k is
      checkCoprimeCofactor "natural_factor_trial" c primes 0 (max k 1)

/-- `natural_factor_trial_range(n, start, k) = (list, complete)`: trial division by the `k` primes
from the one with index `start` on (2 has index 0; factors of 2 are removed only when `start` is
0). The list holds increasing primes whose product divides `n`, the remaining cofactor `c` is
coprime to them and to the primes tried, and `complete` says whether `c` is 1. -/
def checkFactorTrialRange (line : String) : Verdict := do
  let (args, fs, complete) ← factorResultLine line "natural_factor_trial_range"
  let (n, start, k) ← match args with
    | [n, start, k] =>
      pure (← expect "n" (parseAzNat n), ← expect "start" (parseNat start), ← expect "k" (parseNat k))
    | _ => fail "natural_factor_trial_range takes three arguments"
  if n.size = 0 then fail "natural_factor_trial_range(0, start, k) is undefined"
  checkPrimesIncreasing "natural_factor_trial_range" fs
  let prod := factorListProduct fs
  unless n % prod == 0 do disagree "natural_factor_trial_range: the product does not divide n"
  let c := n / prod
  expectEq "natural_factor_trial_range complete" (c == 1) complete
  unless complete do
    -- factors of 2 are removed whenever start is 0, whatever k is
    let hi := if start = 0 then max k 1 else start + k
    checkCoprimeCofactor "natural_factor_trial_range" c fs start hi

/-- Checks a factor found for `n` by a method that may fail: `none` passes, and a found `f` must
satisfy `1 < f < n` and divide `n`; with `evenIsTwo` (Pollard rho's convention), it must be 2 for
even `n`. -/
def checkFoundFactor (what : String) (n : AzNat) (found : Option String) (evenIsTwo := true) :
    Verdict := do
  match found with
  | none => pure ()
  | some f =>
    let f ← expect "the factor" (parseAzNat f)
    if evenIsTwo && n % AzNat.ofNat 2 == 0 then
      expectEq what (AzNat.ofNat 2) f
    else
      unless compare f 1 == .gt && compare f n == .lt do
        disagree s!"{what}: {f} is not a proper factor size for {n}"
      unless n % f == 0 do disagree s!"{what}: {f} does not divide {n}"

/-- `natural_factor_pollard_brent_single(n, y, a, iters) = r` and
`natural_factor_pollard_brent(n, tries, iters) = r`, where `r` is `Some(f)` or `None`: Pollard rho
may fail, so only a found factor is checked (see `checkFoundFactor`). -/
def checkFactorPollardBrent (line : String) : Verdict := do
  let (args, res) ← match functionCall line "natural_factor_pollard_brent_single",
      functionCall line "natural_factor_pollard_brent" with
    | some (args, res), _ =>
      if args.length = 4 then pure (args, res) else fail "the single version takes four arguments"
    | none, some (args, res) =>
      if args.length = 3 then pure (args, res) else fail "the driver takes three arguments"
    | none, none => fail "not a `natural_factor_pollard_brent(...) = r` line"
  let n ← expect "n" (args.head?.bind parseAzNat)
  if compare n (AzNat.ofNat 5) == .lt then fail "n must be at least 5"
  let found ← expect "Some(f) or None" (parseOption res)
  checkFoundFactor "natural_factor_pollard_brent" n found

/-- Divides `b` by `p` as long as `p` divides it; `p` must be greater than 1. -/
partial def removeAll (b p : AzNat) : AzNat :=
  if compare b 1 == .gt && b % p == 0 then removeAll (b / p) p else b

/-- `natural_factor_refine([(b, e), ...]) = r`: factor refinement. `r` is `None` exactly when some
base 0 has a positive exponent (the product is 0); otherwise it is `Some(list)`, where the list's
bases are greater than 1, strictly increasing, and pairwise coprime, its product is the input's
product (with 0^0 = 1), and every input base with a positive exponent is a product of powers of
the list's bases. -/
def checkFactorRefine (line : String) : Verdict := do
  let (lhs, res) ← expect "a `natural_factor_refine([...]) = r` line" (splitEquals line)
  unless lhs.startsWith "natural_factor_refine([" && lhs.endsWith "])" do
    fail "not a `natural_factor_refine([...]) = r` line"
  let inner := dropRightChars (dropChars lhs "natural_factor_refine([".length) 2
  let pairs ← if (trim inner).isEmpty then pure [] else
    (splitTopLevel inner ',').mapM fun p => do
      let (b, e) ← expect "a pair" (parseTuple2 p)
      pure (← expect "b" (parseAzNat b), ← expect "e" (parseNat e))
  let zero := pairs.any fun (b, e) => e != 0 && b.size = 0
  let found ← expect "Some(list) or None" (parseOption res)
  match found with
  | none => unless zero do disagree "natural_factor_refine: None for a nonzero product"
  | some list =>
    if zero then disagree "natural_factor_refine: Some for a zero product"
    let fs ← expect "the factor list" (parseFactorList list)
    let inputs := pairs.filter fun (_, e) => e != 0
    unless factorListProduct fs == factorListProduct inputs do
      disagree "natural_factor_refine: the product changed"
    let bs := fs.map (·.1)
    for (a, b) in bs.zip bs.tail do
      unless compare a b == .lt do disagree s!"natural_factor_refine: {a} is not less than {b}"
    for b in bs do
      unless compare b 1 == .gt do disagree "natural_factor_refine: a base is not greater than 1"
    for (b, i) in bs.zipIdx do
      for c in bs.drop (i + 1) do
        unless AzNat.gcd b c == 1 do
          disagree s!"natural_factor_refine: {b} and {c} are not coprime"
    for (b, _) in inputs do
      unless bs.foldl removeAll b == 1 do
        disagree s!"natural_factor_refine: {b} is not a product of the refined bases"

/-- `u64_factor_ecm(n, curves, B1, B2) = r` and `natural_factor_ecm(n, curves, B1, B2) = r`, where
`r` is `Some((f, s))` or `None`, and `u128_factor_ecm(n, curves, B1, B2) = r`, where `r` is
`Some(f)` or `None`: ECM may fail, so only a found factor is checked (see `checkFoundFactor`),
with the stage `s` that found it 0, 1, or 2. -/
def checkFactorEcm (line : String) : Verdict := do
  let (args, res) ← match functionCall line "u64_factor_ecm", functionCall line "u128_factor_ecm",
      functionCall line "natural_factor_ecm" with
    | some c, _, _ => pure c
    | none, some c, _ => pure c
    | none, none, some c => pure c
    | none, none, none => fail "not a `natural_factor_ecm(...) = r` line"
  unless args.length = 4 do fail "ECM takes four arguments"
  let n ← expect "n" (args.head?.bind parseAzNat)
  let found ← expect "Some((f, s)) or None" (parseOption res)
  match found with
  | none => pure ()
  | some found =>
    -- u128_factor_ecm reports the factor alone
    let f ← match parseTuple2 found with
      | some (f, stage) => do
        let stage ← expect "s" (parseNat stage)
        unless stage ≤ 2 do disagree s!"factor_ecm: stage {stage} is not 0, 1, or 2"
        pure f
      | none => pure found
    checkFoundFactor "factor_ecm" n (some f) (evenIsTwo := false)

/-! ### Arithmetic functions -/

/-- The widths of Malachite's primitive unsigned type names (`usize` is 64 bits). -/
def unsignedTypeWidths : List (String × Nat) :=
  [("u8", 8), ("u16", 16), ("u32", 32), ("u64", 64), ("u128", 128), ("usize", 64)]

/-- Takes apart `name(args) = r` or `name::<T>(args) = r`, returning the width of `T` (`none` for
the first form), the arguments, and the result. -/
def callWithOptionalType (line name : String) :
    Option (Option Nat × List String × String) :=
  match functionCall line name with
  | some (args, res) => some (none, args, res)
  | none => unsignedTypeWidths.firstM fun (t, w) =>
    (functionCall line s!"{name}::<{t}>").map fun (args, res) => (some w, args, res)

/-- The one argument of a unary call. -/
def onlyArg (what : String) : List String → Except Failure AzNat
  | [n] => expect "n" (parseAzNat n)
  | _ => fail s!"{what} takes one argument"

/-- `totient(n) = r`: `AzNat.totient`, proven to be Mathlib's `Nat.totient`. -/
def checkTotient (line : String) : Verdict := do
  let (args, res) ← expect "an `totient(n) = r` line" (functionCall line "totient")
  let n ← onlyArg "totient" args
  let r ← expect "r" (parseAzNat res)
  expectEq "totient" (AzNat.totient n) r

/-- `radical(n) = r`: `AzNat.radical`, proven to be Mathlib's `UniqueFactorizationMonoid.radical`
(with `radical 0 = 1`). -/
def checkRadical (line : String) : Verdict := do
  let (args, res) ← expect "a `radical(n) = r` line" (functionCall line "radical")
  let n ← onlyArg "radical" args
  let r ← expect "r" (parseAzNat res)
  expectEq "radical" (AzNat.radical n) r

/-- `squarefree_part(n) = r`: `AzNat.squarefreePart`, proven to be the squarefree `s` with
`n = s m²` (`0` for `n = 0`). -/
def checkSquarefreePart (line : String) : Verdict := do
  let (args, res) ← expect "a `squarefree_part(n) = r` line" (functionCall line "squarefree_part")
  let n ← onlyArg "squarefree_part" args
  let r ← expect "r" (parseAzNat res)
  expectEq "squarefree_part" (AzNat.squarefreePart n) r

/-- `moebius_mu(n) = r`: `AzNat.moebius`, proven to be Mathlib's `ArithmeticFunction.moebius`. -/
def checkMoebiusMu (line : String) : Verdict := do
  let (args, res) ← expect "a `moebius_mu(n) = r` line" (functionCall line "moebius_mu")
  let n ← onlyArg "moebius_mu" args
  let r ← expect "r" (parseInt res)
  expectEq "moebius_mu" (AzNat.moebius n) r

/-- `is_squarefree(n) = b`: `AzNat.isSquarefree`, proven to be Mathlib's `Squarefree` (false at
`0`, true at `1`). -/
def checkIsSquarefree (line : String) : Verdict := do
  let (args, res) ← expect "an `is_squarefree(n) = b` line" (functionCall line "is_squarefree")
  let n ← onlyArg "is_squarefree" args
  let b ← expect "true or false" (parseBool res)
  expectEq "is_squarefree" (AzNat.isSquarefree n) b

/-- `divisor_sigma(n, k) = r`, or `checked_divisor_sigma::<T>(n, k) = Some(r)` or `None`:
`AzNat.divisorSigma`, proven to be Mathlib's `ArithmeticFunction.sigma`; the checked form is
`None` exactly when the sum does not fit in `T`. -/
def checkDivisorSigma (line : String) : Verdict := do
  let (width, args, res) ← match callWithOptionalType line "divisor_sigma",
      callWithOptionalType line "checked_divisor_sigma" with
    | some (none, args, res), _ => pure (none, args, res)
    | _, some (some w, args, res) => pure (some w, args, res)
    | _, _ => fail "not a `divisor_sigma(n, k) = r` line"
  let (n, k) ← match args with
    | [n, k] => pure (← expect "n" (parseAzNat n), ← expect "k" (parseNat k))
    | _ => fail "divisor_sigma takes two arguments"
  let sigma := AzNat.divisorSigma n k
  match width with
  | none => expectEq "divisor_sigma" sigma (← expect "r" (parseAzNat res))
  | some w =>
    let expected := if compare sigma (AzNat.pow2 w) == .lt then some sigma else none
    let printed ← expect "Some(r) or None" (parseOption res)
    let printed ← match printed with
      | none => pure none
      | some r => pure (some (← expect "r" (parseAzNat r)))
    expectEq "checked_divisor_sigma" (optionString expected) (optionString printed)

/-- A list of naturals as Malachite prints it, `[a, b, ...]`. -/
def natListString (xs : List AzNat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

/-- `divisors(n) = [d, ...]`: `AzNat.divisors`, proven to be Mathlib's `Nat.divisors` in increasing
order. `unordered_divisors(n) = [d, ...]` may list them in any order, so it is sorted first; the
comparison with the sorted list also rules out repeats. -/
def checkDivisors (line : String) : Verdict := do
  let (sorted, args, res) ← match functionCall line "divisors",
      functionCall line "unordered_divisors" with
    | some (args, res), _ => pure (true, args, res)
    | none, some (args, res) => pure (false, args, res)
    | none, none => fail "not a `divisors(n) = [d, ...]` line"
  let n ← onlyArg "divisors" args
  let ds ← expect "[d, ...]" ((parseList res).bind parseAzNats)
  let ds := if sorted then ds else ds.mergeSort (fun a b => compare a b != .gt)
  expectEq "divisors" (natListString (AzNat.divisors n)) (natListString ds)

/-- `inverse_totient(n) = [m, ...]`: `AzNat.inverseTotient`, proven to list every `m` with
`φ(m) = n` (Mathlib's `Nat.totient`), in increasing order. -/
def checkInverseTotientWith (f : AzNat → List AzNat) (line : String) : Verdict := do
  let (args, res) ← expect "an `inverse_totient(n) = [m, ...]` line"
    (functionCall line "inverse_totient")
  let n ← onlyArg "inverse_totient" args
  let ms ← expect "[m, ...]" ((parseList res).bind parseAzNats)
  expectEq "inverse_totient" (natListString (f n)) (natListString ms)

def checkInverseTotient : String → Verdict := checkInverseTotientWith AzNat.inverseTotient

/-- `inverse_totient(n) = [m, ...]` as printed by the `n.factor().inverse_totient()` demo, for
`n ≠ 0`: `AzNat.inverseTotientOfFactor` of `AzNat.factor n`. -/
def checkInverseTotientOfFactor (line : String) : Verdict := do
  if line.startsWith "inverse_totient(0)" then fail "the factorization of 0 is not used"
  checkInverseTotientWith (fun n => AzNat.inverseTotientOfFactor (AzNat.factor n)) line

/-- `ramanujan_tau(n) = t`, or `checked_ramanujan_tau::<T>(n) = Some(t)` or `None`, where the
result has the signed type of `T`'s width: `AzNat.ramanujanTau`, proven to be the `n`th
coefficient of `Δ`; the checked form is `None` exactly when `τ(n)` does not fit. -/
def checkRamanujanTau (line : String) : Verdict := do
  let (width, args, res) ← match callWithOptionalType line "ramanujan_tau",
      callWithOptionalType line "checked_ramanujan_tau" with
    | some (none, args, res), _ => pure (none, args, res)
    | _, some (some w, args, res) => pure (some w, args, res)
    | _, _ => fail "not a `ramanujan_tau(n) = t` line"
  let n ← onlyArg "ramanujan_tau" args
  let tau := toString (AzNat.ramanujanTau n)
  match width with
  | none =>
    let t ← expect "t" (parseAzInt res)
    expectEq "ramanujan_tau" tau (toString t)
  | some w =>
    let bound : Int := 2 ^ (w - 1)
    let value := tau.toInt!
    let expected := if -bound ≤ value && value < bound then some tau else none
    let printed ← expect "Some(t) or None" (parseOption res)
    let printed ← match printed with
      | none => pure none
      | some t => pure (some (toString (← expect "t" (parseAzInt t))))
    expectEq "checked_ramanujan_tau" (optionString expected) (optionString printed)

/-- `ramanujan_tau_series(len) = p`: `AzNat.ramanujanTauSeries`, proven to have `τ(n)` as its
coefficients below `len`, printed in the syntax Malachite's `IntegerPolynomial` shares. -/
def checkRamanujanTauSeries (line : String) : Verdict := do
  let (args, res) ←
    expect "a `ramanujan_tau_series(len) = p` line" (functionCall line "ramanujan_tau_series")
  let len ← match args with
    | [len] => expect "len" (parseNat len)
    | _ => fail "ramanujan_tau_series takes one argument"
  expectEq "ramanujan_tau_series" (toString (AzNat.ramanujanTauSeries len)) (trim res)

end Azurite.Oracle
