# Guidelines for AI Agents Working on Azurite

Welcome! When working on the Azurite project, please adhere to the following guidelines to ensure high-performance compilation and idiomatic Lean 4 code.

## Project Orientation

**Start with `README.md`** for the overview, build instructions and directory layout, then
**`docs/module_map.md`** for the detailed catalog:
- A module map describing every directory and its purpose
- A table of all equivalence proofs (the `Equiv/` subdirectories)
- A catalog of implemented algorithms with textbook cross-references

**Keep the module map updated.** When you add a new module, algorithm, equivalence proof, or
textbook formalization, update the relevant section of `docs/module_map.md` so that future
contributors can discover it.

## Mathlib Usage

You are encouraged to make free and extensive use of Mathlib lemmas, definitions, and theorems to prove properties about `Azurite`.

When implementing new functions, keep provability in mind. For example, avoid legacy for loops, since there aren't many available theorems about them.

### Finding Mathlib Relevant Code
You can search the Mathlib source code locally in the project workspace at:
`.lake/packages/mathlib`

or (preferred) through a Lean language-server integration such as the lean-lsp MCP server.

### ⚠️ IMPORTANT: Avoid Blanket Imports
**NEVER** do a blanket `import Mathlib` at the top of a file.
Importing all of Mathlib adds immense overhead to compile times and significantly slows down the build process.

Instead:
1. Find the specific file in Mathlib that contains the theorem or definition you need.
2. Import only that specific module (e.g., `import Mathlib.Algebra.Polynomial.Basic` or `import Mathlib.Data.List.Basic`).
3. If a theorem is available natively in Lean 4 Core (e.g., in `Init.Data`), you do not need to import anything from Mathlib or Batteries at all! Always check if Core has what you need first.

### Library files are modules
Every library file (everything under `Azurite/` except `Tests/`, `Benchmark/`, `Oracle/`, `*/Tune.lean` and a few example files that nothing imports) is a Lean *module*:

```lean
module

public import Azurite.AzNat.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
```

Mathlib hides the bodies of several hundred definitions (real arithmetic, `tsum`, `nhds`, `fderiv`, the Bochner integral, …) from importing modules; a file that is not a module sees them all, and then the elaborator unfolds them and proofs time out. What this means in practice:

1. **Import what you use.** Mathlib files import what they need only for proofs privately, so lemmas, instances and tactics are not inherited through Mathlib's import chains: import `Mathlib.Tactic.Ring` to use `ring`, the file that states a lemma to use the lemma.
2. **`private` is strict.** A public definition, instance or theorem statement cannot mention a private declaration. Private *lemmas used only inside proofs* are fine.
3. **No `#guard` in library files.** A module cannot evaluate imported functions at elaboration time. Tests go in the `Tests/` directory of the top-level directory (`Azurite/AzNat/Tests/Foo.lean` for `Azurite/AzNat/Foo.lean`), which are ordinary files.
4. **Unfolding a definition that its library does not expose** (`UInt64.log2`, `Nat.isPowerOfTwo`, `List.splitOn`, `Polynomial.coeffList`, …) needs `import all <its module>` in the file that unfolds it. The same holds for kernel evaluation: `decide` and `decide +kernel` on `Az*` arithmetic need `import all Init.Data.UInt.Log2`, `Init.Data.Fin.Log2` and `Init.Data.BitVec.BasicAux`, and for decimal output the `Init.Data.Repr` and `Init.Data.String.*` modules (copy the list from a file that does it, e.g. `Azurite/Texts/DLMF/Chapter3/Section12.lean`). Do not `import all Init.Data.Array.Basic` widely: it slows elaboration.
5. **Proofs inside a statement** (an index bound `a[i]'(by …)`) are stored as separate constants, so `unfold f` followed by `rw` may be rejected; use `simp only [f, …]` instead.
6. `theorem foo : a = b := rfl` requires everything unfolded to be exposed; write `:= by rfl` when it is not.

# Conventions

Where Azurite has no rule of its own, **follow the Lean core and Mathlib conventions**
(the [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html) and
[naming conventions](https://leanprover-community.github.io/contribute/naming.html)). In
particular:

- **Namespaces** follow the type of the main argument, as in Mathlib: lemmas about `AzNat` live
  in `Azurite.AzNat`, and lemmas about core types such as `UInt64` live in that type's own
  namespace (`UInt64.toNat_add`), not under `Azurite`.
- **Lemma names** use Mathlib's `snake_case` grammar (`toNat_add`, `mul_comm`, `_iff`, `_of_`);
  file and directory names are `UpperCamelCase`. Textbook chapters keep their
  `Theorem_4_33.lean`-style statement files.
- **Layout**: computable code at the top level of a type directory, its correctness proofs (the
  equivalences with the Mathlib objects) in the `Equiv/` subdirectory next to it.
- **Tests**: `#guard` tests for a new module go in the `AzuriteTests` library (`Azurite/*/Tests/`)
  rather than inline in library files; existing inline guards are being moved there over time.
- **Whitespace**: no trailing whitespace (CI rejects it; `scripts/check_and_build.sh` strips it),
  lines at most 100 characters as in Mathlib, LF line endings.
- **License header**: every source file (`.lean`, `.rs`, `.c`, `.sh`) starts with the Azurite
  copyright header, as in Malachite (`/- Copyright © <year> Mikhail Hogrefe … -/`). CI checks it
  (`scripts/check_headers.py`); `scripts/check_and_build.sh` inserts it where missing.

# Lean 4 Tips

## Avoid Panicking (`!`) Functions
Never use panicking operations like `a[i]!`, `a.get!`, `a.head!`, `a.back!`, etc. in Azurite code. The `!` suffix in Lean 4 denotes functions that call `panic!` when a precondition fails at runtime.

Instead, use proof-bounded variants (e.g., `a[i]` with a proof `h : i < a.size`). Lean's compiler erases `Prop` proofs at runtime, so there is zero performance cost — but the result is a function that is *structurally* panic-free: no `panic!` call site exists in the compiled code. Thread bound proofs through function parameters where needed (see `compareLoop` for an example).

## Visibility: Always Allowed to Make `private` Public
If you encounter a `private` definition, theorem, or lemma that you need to reference from another file, you are **always allowed** to remove the `private` modifier. Do not ask for permission — just do it.

## Infrastructural Improvements
When working on a proof or feature, if you identify an opportunity to build reusable infrastructure that would benefit the project long-term (e.g., a bridge between Azurite's data types and Mathlib's abstractions, or shared lemma libraries), **take the time to do it**. Well-designed infrastructure pays for itself many times over. Prefer investing in solid foundations over ad-hoc workarounds.

## Visibility: Avoid `private` for Provable Functions
When implementing pipeline internals (e.g., `collapseAux`, `collapseMonics`) that will need equivalence proofs later, do **not** mark them `private`. Private declarations are invisible outside their file, which forces you to put all related proofs in the same file. Instead, leave them as plain namespace-scoped definitions.

## `omit` Placement
`omit [Instance] in` must come **before** any doc comment, not between the doc comment and the declaration:
```lean
-- ✅ Correct
omit [DecidableEq R] in
/-- My theorem. -/
theorem foo ...

-- ❌ Wrong (causes "unexpected token 'omit'; expected 'lemma'")
/-- My theorem. -/
omit [DecidableEq R] in
theorem foo ...
```

## `Function.comp_def` for Beta-Reducing Compositions
When `rfl` fails on goals like `(f ∘ g) x = f (g x)`, or `map (f ∘ g) l = map (fun x => f (g x)) l`, use:
```lean
simp only [Function.comp_def]
```
This beta-reduces `(f ∘ g)` to `fun x => f (g x)`.

## Avoid `#check` and `#eval` in Committed Code
`#check` and `#eval` produce info-level output that pollutes the build log. **Do not leave them in committed files.**

- **For tests/assertions:** Use `#guard` (for decidable equalities) or `example` (for proofs).
  ```lean
  -- ✅ Silent
  #guard rootBound p == 5
  #guard toString poly == "x^2+1"
  example : 0 ≤ |a| := abs_nonneg a

  -- ❌ Noisy
  #eval rootBound p          -- prints to build log
  #check @abs_nonneg         -- prints type to build log
  ```
- **For documenting Mathlib API references:** Put the reference in a `/-! ... -/` doc block instead of a `#check`. The doc block is silent and more readable.
- **During development:** `#check` and `#eval` are fine in scratch work and `lean_run_code` snippets. Just remove them before finalizing.
