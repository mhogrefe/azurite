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

`format_natural_str(x, "fmt") = Some("s")` (or `None`), as Malachite's demo prints it, against
`AzNat.formatNatural`. The format string and the result are Rust `Debug` string literals.
-/

namespace Azurite.Oracle

open Azurite

/-- `format_natural_str(x, "fmt") = Some("s")` or `= None`, against `AzNat.formatNatural x fmt`. -/
def checkNatFormatNatural (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `format_natural_str(x, fmt) = r` line" (splitEquals line)
  let pre := "format_natural_str("
  if !(lhs.startsWith pre && lhs.endsWith ")") then fail "not a format_natural_str line"
  let inner := dropRightChars (dropChars lhs pre.length) 1
  -- The natural has no comma, and the format string follows the first `, `.
  let (x, fmt) ← match inner.splitOn ", " with
    | x :: rest => pure (x, ", ".intercalate rest)
    | [] => fail "no arguments"
  let x ← expect "x" (parseAzNat x)
  let fmt ← expect "format string" (parseRustString fmt)
  let printed ← match ← expect "an option" (parseOption rhs) with
    | none => pure none
    | some s => some <$> expect "result string" (parseRustString s)
  let computed := AzNat.formatNatural x fmt
  if computed != printed then
    disagree s!"format_natural_str: Azurite computed {repr computed}, Malachite printed \
      {repr printed}"

end Azurite.Oracle
