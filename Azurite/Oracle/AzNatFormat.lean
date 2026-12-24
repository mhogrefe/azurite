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

`x.gmp_format_str("fmt") = Some("s")` (or `None`), as Malachite's demo prints it, against
`AzNat.formatNatural`. The format string and the result are Rust `Debug` string literals.
-/

namespace Azurite.Oracle

open Azurite

/-- `x.gmp_format_str("fmt") = Some("s")` or `= None`, against `AzNat.formatNatural x fmt`. -/
def checkNatFormatNatural (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `x.gmp_format_str(fmt) = r` line" (splitEquals line)
  let mid := ".gmp_format_str("
  if !lhs.endsWith ")" then fail "not a gmp_format_str line"
  -- The natural has no `.`, and the format string follows the first `.gmp_format_str(`.
  let (x, fmt) ← match (dropRightChars lhs 1).splitOn mid with
    | x :: rest@(_ :: _) => pure (x, mid.intercalate rest)
    | _ => fail "not a gmp_format_str line"
  let x ← expect "x" (parseAzNat x)
  let fmt ← expect "format string" (parseRustString fmt)
  let printed ← match ← expect "an option" (parseOption rhs) with
    | none => pure none
    | some s => some <$> expect "result string" (parseRustString s)
  let computed := AzNat.formatNatural x fmt
  if computed != printed then
    disagree s!"gmp_format_str: Azurite computed {repr computed}, Malachite printed \
      {repr printed}"

end Azurite.Oracle
