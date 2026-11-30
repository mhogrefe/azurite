/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Lake
open Lake DSL

package «azurite» where
  -- Settings applied to both builds and interactive editing
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`pp.proofs.withType, false⟩
  ]
  -- Azurite's files do not use the module system (no `module` header); Mathlib does, so Lake
  -- would warn on every Mathlib import without this opt-out.
  allowNonModules := true
  -- add any additional package configuration options here

@[default_target]
lean_lib «Azurite» where
  -- add any library configuration options here

/-- `Examples.lean` and `Examples/`: a guided tour whose `#guard`s run at build time. -/
@[default_target]
lean_lib «Examples» where
  -- add any library configuration options here

/-- `lake exe examples`: the tour's large inputs (a 247-digit prime, …) at compiled speed. -/
lean_exe «examples» where
  root := `Examples.Main

/-- `#guard`-based test suites. Kept out of the `Azurite` library target;
built (and thereby run, since `#guard` checks at elaboration time) by
`lake test`. -/
@[test_driver]
lean_lib «AzuriteTests» where
  -- add any library configuration options here

-- Build the nanosecond timer C shim as a static library.
extern_lib timerLib pkg := do
  let leanInclude := (← getLeanIncludeDir).toString
  let cFile  := pkg.dir / "Azurite" / "Benchmark" / "timer.c"
  let oFile  := pkg.buildDir / "timer.o"
  let aFile  := pkg.buildDir / "lib" / "libtimer.a"
  let srcJob ← inputBinFile cFile
  let oJob   ← buildO oFile srcJob #[s!"-I{leanInclude}"] #["-O2"] "cc"
  buildStaticLib aFile #[oJob]

lean_exe «benchmark» where
  root := `Azurite.Benchmark.Main

/-- `lake exe oracle <mode> <file>`: rechecks the output of a Malachite demo against Azurite, the
Azurite backend of Malachite's differential-testing driver. -/
lean_exe «oracle» where
  root := `Azurite.Oracle.Main

/-- `lake exe ecpp_cert <pari|flint> <file>`: elliptic curve primality certificates for the
numbers in `<file>`, in the formats for exchange (`Azurite/Primality/ECPP/CertTool.lean`). -/
lean_exe «ecpp_cert» where
  root := `EcppCert

require checkdecls from git "https://github.com/PatrickMassot/checkdecls.git"

-- Local documentation builds only (`lake -R -Kenv=dev build Azurite:docs`); the published docs
-- are built by .github/workflows/docs.yml, which picks the doc-gen4 tag from lean-toolchain.
meta if get_config? env = some "dev" then
require «doc-gen4» from git
  "https://github.com/leanprover/doc-gen4" @ "v4.35.0"

-- Mathlib goes last so its transitive dependency pins (e.g. plausible)
-- take precedence over doc-gen4's, keeping `lake exe cache get` valid.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"