# Documentation

## Reference (the current state)

- [`module_map.md`](module_map.md): the per-module catalog, one line a module: the modules,
  the tables of equivalence proofs (`Equiv/` directories) and the list of implemented
  algorithms with textbook cross-references.  The full entries are in
  [`module_map/`](module_map/).
- [`bibliography.md`](bibliography.md): the textbooks, papers and software the library
  formalizes, implements or builds on, with pointers to where each is used.
- [`factoring.md`](factoring.md): integer factorization, the totient function and its
  inverse: what exists, the theorems, where the code is, current timings.
- [`open_problems.md`](open_problems.md): open or unformalized statements that would remove
  the fuel of some float functions.

## Plans and ledgers (chronological records)

Each arc keeps a dated ledger of decisions, measurements and dead ends: `azfloat_plan.md`,
`dlmf_plan.md` (errata in `dlmf_errata.md`), `ecpp_plan.md`, `factor_plan.md`,
`fft_plan.md`, `gcd_plan.md`, `chudnovsky_plan.md`, `to_sci_plan.md` and others.

- [`aprcl_implementation_plan.md`](aprcl_implementation_plan.md): the plan and
  status log of the APR-CL primality-test implementation.
- [`toom_cook_plan.md`](toom_cook_plan.md): the plan for the full Toom–Cook ladder
  (Toom-4, unbalanced variants, Toom-6.5/8.5) toward FFT multiplication, with the
  interpolation data derived by `scripts/ToomInterpolation.lean`.
- [`formula-simplification.md`](formula-simplification.md): design notes on
  simplifying computable first-order formulas (`AzFormula`).
- `archive/`: completed design plans, kept as a record of the decisions
  taken (Karatsuba correctness, Theorem 2.91, virtual multiplicity, the
  Burnikel–Ziegler `bodyStep` approaches).
