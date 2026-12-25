/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
import Azurite.Oracle.AzVector
import Azurite.AzNat.Format

/-!
# Oracle checks for GMP-style formatted output

`gmp_format!("fmt", x) = Some("s")` (or `None`), as Malachite's demo prints it, against
`AzNat.formatNatural`. The format string and the result are Rust `Debug` string literals.
-/

namespace Azurite.Oracle

open Azurite

/-- `gmp_format!("fmt", x) = Some("s")` or `= None`, against `AzNat.formatNatural x fmt`. -/
def checkNatFormatNatural (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `gmp_format!(fmt, x) = r` line" (splitEquals line)
  let pre := "gmp_format!("
  if !lhs.startsWith pre || !lhs.endsWith ")" then fail "not a gmp_format! line"
  -- The natural has no `,`, so it follows the last `, `; the format string is everything before.
  let inner := dropRightChars (dropChars lhs pre.length) 1
  let (fmt, x) ← match (inner.splitOn ", ").reverse with
    | x :: rest@(_ :: _) => pure (", ".intercalate rest.reverse, x)
    | _ => fail "not a gmp_format! line"
  let x ← expect "x" (parseAzNat x)
  let fmt ← expect "format string" (parseRustString fmt)
  let printed ← match ← expect "an option" (parseOption rhs) with
    | none => pure none
    | some s => some <$> expect "result string" (parseRustString s)
  let computed := AzNat.formatNatural x fmt
  if computed != printed then
    disagree s!"gmp_format!: Azurite computed {repr computed}, Malachite printed \
      {repr printed}"

end Azurite.Oracle
