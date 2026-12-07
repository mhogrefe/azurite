/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.Parse
import Azurite.Primality.ECPP.Export
import Azurite.AzNat.Prime.IsPrime
import Azurite.Oracle.AzVector

/-!
# Oracle modes for elliptic curve primality certificates

Certificates are read in the one-line format of `Azurite/Primality/ECPP/Export.lean`
(`[[N, t, s, a, [x, y]], …]`).

* `az_ecpp_cert_check`: lines `ecpp_verify(<n>, <certificate>) = true` or `= false`.  A
  certificate Malachite accepts must be accepted by the proven `ECPP.checkExport` and
  satisfy `ECPP.strictCert`.  One that
  Malachite rejects and Azurite accepts is a disagreement only if every step also satisfies
  the conditions of Malachite's verifier that `checkExport` does not impose
  (`strictCert`); otherwise the two verdicts differ because the rules differ, and the line
  passes.
* `az_ecpp_cert_roundtrip`: lines `<certificate>`; parsing and printing must give the line
  back unchanged.
-/

namespace Azurite.Oracle

open Azurite Azurite.ECPP

/-- `ecpp_verify(n, cert) = true` or `= false`. -/
def checkEcppCertCheck (line : String) : Verdict := do
  let (args, result) ← expect "an ecpp_verify line" (functionCall line "ecpp_verify")
  let (n, cert) ← match args with
    | [n, cert] => pure (n, cert)
    | _ => fail "ecpp_verify takes a number and a certificate"
  let n ← expect "n" (parseAzNat n)
  let cert ← expect "the certificate" (parsePari cert)
  let expected ← expect "the verdict" (parseBool result)
  let accepted := checkExport n cert
  if expected then
    if !accepted then
      disagree "ecpp_verify: Malachite accepted a certificate that Azurite's checker rejects"
    else if !strictCert n cert then
      disagree "ecpp_verify: Malachite accepted a certificate that fails its own conditions"
    else .ok ()
  else if accepted && strictCert n cert then
    disagree "ecpp_verify: Malachite rejected a certificate that Azurite's checker accepts \
      and that satisfies Malachite's own conditions"
  else .ok ()

/-- `ecpp_prove(n) = Prime(cert)`, `= Composite`, or `= GaveUp`, for the certificates Malachite
generates. A certificate must pass Azurite's checker, whose acceptance proves that `n` is prime
(`checkExport_prime`), and the stricter conditions of FLINT's verifier, which Malachite's own
`verify` follows. `Composite` is checked with the proven `isPrime`; `GaveUp` claims nothing. -/
def checkEcppProve (line : String) : Verdict := do
  let (args, result) ← expect "an ecpp_prove line" (functionCall line "ecpp_prove")
  let n ← match args with
    | [n] => expect "n" (parseAzNat n)
    | _ => fail "ecpp_prove takes one number"
  let result := trim result
  if result == "Composite" then
    if AzNat.isPrime n then
      disagree s!"ecpp_prove: Malachite says {n} is composite, but it is prime"
    else .ok ()
  else if result == "GaveUp" then .ok ()
  else if result.startsWith "Prime(" && result.endsWith ")" then
    let cert ← expect "the certificate" (parsePari (dropRightChars (dropChars result 6) 1))
    if !checkExport n cert then
      disagree "ecpp_prove: Malachite generated a certificate that Azurite's checker rejects"
    else if !strictCert n cert then
      disagree "ecpp_prove: Malachite generated a certificate that fails the stricter conditions"
    else .ok ()
  else fail "not a Prime(…), Composite, or GaveUp result"

/-- `ecpp_cert_get_str(cert, Flint) = "text"`, Malachite's `Display` of a certificate given in
the one-line format: the text, unescaped, must be `printFlint` of the certificate. -/
def checkEcppCertGetStr (line : String) : Verdict := do
  -- The text contains ` = ` itself, so the line is split at the end of the call.
  let pre := "ecpp_cert_get_str("
  if !line.startsWith pre then fail "not an ecpp_cert_get_str line"
  let (cert, result) ← match (dropChars line pre.length).splitOn ", Flint) = " with
    | [cert, result] => pure (cert, result)
    | _ => fail "not an `ecpp_cert_get_str(cert, Flint) = text` line"
  let cert ← expect "the certificate" (parsePari cert)
  let text ← expect "the string" (parseRustString result)
  expectEq "Display" (printFlint cert) text

/-- A certificate as Rust's `Debug` prints Malachite's `EcppCertificate`. -/
def debugCertificate (cert : List ExportStep) : String :=
  let step (e : ExportStep) : String :=
    s!"EcppStep \{ n: {e.n}, d: {e.D}, a: {e.a}, b: {e.b}, m: {e.m}, q: {e.q}, x: {e.x}, \
      y: {e.y} }"
  s!"EcppCertificate \{ steps: [{", ".intercalate (cert.map step)}] }"

/-- `ecpp_cert_set_str("s") = Some(cert)` or `= None`, Malachite's `FromStr`: the string is read
with `parseCertificate`, which implements the grammar Malachite documents (FLINT's format found by
its labels, or PARI/GP's), and the outcome must be the same certificate or `None`. -/
def checkEcppCertSetStr (line : String) : Verdict := do
  let pre := "ecpp_cert_set_str("
  if !line.startsWith pre then fail "not an ecpp_cert_set_str line"
  let body := dropChars line pre.length
  let (arg, printed) ← if body.endsWith ") = None" then
      pure (dropRightChars body ") = None".length, "None")
    else match body.splitOn ") = Some(EcppCertificate " with
      | [arg, rest] => pure (arg, s!"Some(EcppCertificate {rest}")
      | _ => fail "not a `= Some(…)` or `= None` result"
  let s ← expect "the input string" (parseRustString arg)
  let parsed := parseCertificate s
  let computed := match parsed with
    | some cert => s!"Some({debugCertificate cert})"
    | none => "None"
  expectEq "FromStr" computed printed

/-- A certificate in the one-line format: parsing and printing gives the line back. -/
def checkEcppCertRoundtrip (line : String) : Verdict := do
  let cert ← expect "a certificate" (parsePari line)
  expectEq "certificate round trip" (printPari cert) (trim line)

end Azurite.Oracle
